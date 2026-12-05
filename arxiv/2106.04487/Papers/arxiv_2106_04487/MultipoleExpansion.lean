module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Paul Ryan, Sebastian Ament, Carla P.
   Gomes, Anil Damle, "The Fast Kernel Transform", arXiv:2106.04487 (v1),
   https://arxiv.org/abs/2106.04487. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_04487.MultipoleSeries
public import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-!
# Generalized Multipole Expansion and Truncation Error Bound

Formalizes Theorem 3.1 / Theorem A.3 (`\label{thm:main}`, Eq. (7)), the truncated FKT expansion
(Eq. (8)), Lemma 4.1 (`\label{lem:error}`, Eq. (9)), and analytic-ball instantiation of the
infinite-series Tonelli-Fubini interchange from Section A.2 (`\label{sec:derivation}`) of Ryan,
Ament, Gomes, and Damle, *The Fast Kernel Transform* (`arXiv:2106.04487v1`).

## Main declarations

* `Papers.arxiv_2106_04487.multipole_gegenbauer_summable_and_eq`: absolute convergence and
  Gegenbauer radial multipole identity under the majorant and Taylor convergence hypotheses.
* `Papers.arxiv_2106_04487.multipoleExpansion_harmonics`: Theorem 3.1 / Theorem A.3
  (`\label{thm:main}`, Eq. (7)) in orthonormal hyperspherical harmonics.
* `Papers.arxiv_2106_04487.multipoleExpansion_of_analytic_ball`: Theorem 3.1 instantiated from a
  real-analytic power series `HasFPowerSeriesOnBall (fun ε ↦ K (‖v‖ √(1 + ε))) p 0 R` when
  `(‖u‖ / ‖v‖) * (‖u‖ / ‖v‖ + 2) < R`.
* `Papers.arxiv_2106_04487.fktTruncatedKernel`,
  `Papers.arxiv_2106_04487.fktTruncatedKernel_eq_gegenbauer`: truncated FKT expansion Eq. (8).
* `Papers.arxiv_2106_04487.truncation_error_le`: Lemma 4.1 (`\label{lem:error}`, Eq. (9)).

## Source notes

* In Section A.2 lines 928 & 973, `\varepsilon_{\gamma=0} = r'^2/r^2` is misdefined and used as
  the convergence criterion in place of `\sup_\gamma |\varepsilon(\gamma)| = (r'/r)(r'/r + 2) < R`;
  here `multipole_gegenbauer_summable_and_eq` and `multipoleExpansion_of_analytic_ball` use the
  exact upper bound `(r'/r)(r'/r + 2)`.
* Lemma 4.1 Eq. (9) (lines 375–377) starts the inner sum at `m = 1` (omitting `K(r)` at `j = 0`)
  and writes `\mathcal{T}_{jkm}^{(\alpha)}` alongside `|C_k^{(\alpha)}(\cos\gamma)| \le
  \binom{k+d-3}{k}`, missing the factor `1/Z_k^{(\alpha)}`; `truncation_error_le` uses
  `radialGegenbauerTerm` (i.e. `\overline{\mathcal{T}}`).
-/

public section

open Finset
open scoped RealInnerProductSpace Nat

namespace Papers.arxiv_2106_04487

section InfiniteSeriesAndMainTheorem

private lemma reindexed_abs_summable_of_maj {K : ℝ → ℝ} {d : ℕ} (hd : 3 ≤ d)
    {r' r x : ℝ} (hr : 0 < r) (hx : x ∈ Set.Icc (-1 : ℝ) 1)
    (hK : ContDiffOn ℝ ⊤ K {y | y ≠ 0})
    (hMaj : Summable (fun n : ℕ ↦
      |iteratedDeriv n (fun ε : ℝ ↦ K (r * Real.sqrt (1 + ε))) 0 / (n.factorial : ℝ)| *
        ((|r'| / r) * (|r'| / r + 2)) ^ n)) :
    Summable (fun p : ℕ × (ℕ × ℕ) ↦ |taylorTripleAtom K d r' r x p.1 p.2.1 p.2.2|) ∧
    Summable (fun q : ℕ × (ℕ × ℕ) ↦ |reindexedAtom K d r' r x q.1 q.2.1 q.2.2|) := by
  have hK_nat : ∀ n : ℕ, ContDiffOn ℝ n K {y | y ≠ 0} :=
    fun n ↦ hK.of_le le_top
  let F : ℕ × ℕ × ℕ → ℝ := fun p ↦ taylorTripleAtom K d r' r x p.1 p.2.1 p.2.2
  let G : ℕ × (ℕ × ℕ) → ℝ := fun q ↦ reindexedAtom K d r' r x q.1 q.2.1 q.2.2
  have hF_abs_n : ∀ n : ℕ,
      (Summable fun q : ℕ × ℕ ↦ |F (n, q.1, q.2)|) ∧
      (∑' q : ℕ × ℕ, |F (n, q.1, q.2)|) ≤
        |iteratedDeriv n (fun ε : ℝ ↦ K (r * Real.sqrt (1 + ε))) 0 / (n.factorial : ℝ)| *
          ((|r'| / r) * (|r'| / r + 2)) ^ n := by
    intro n
    have hfin : ∀ q : ℕ × ℕ, q ∉ (Finset.range (n + 1)) ×ˢ (Finset.range (n + 1)) →
        |F (n, q.1, q.2)| = 0 := by
      rintro ⟨i, k⟩ hq
      simp only [Finset.mem_product, Finset.mem_range, not_and, not_lt] at hq
      dsimp only [F]
      rw [taylorTripleAtom_of_not (by omega), abs_zero]
    have hs : Summable (fun q : ℕ × ℕ ↦ |F (n, q.1, q.2)|) :=
      summable_of_ne_finset_zero (s := (Finset.range (n + 1)) ×ˢ (Finset.range (n + 1))) hfin
    refine ⟨hs, ?_⟩
    rw [tsum_eq_sum hfin, Finset.sum_product' (f := fun i k ↦ |F (n, i, k)|)]
    rcases eq_or_ne n 0 with rfl | hn0
    · have h0 : ∑ i ∈ Finset.range 1, ∑ k ∈ Finset.range 1, |F (0, i, k)| = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun k _ ↦ ?_
        dsimp only [F]; simp
      rw [h0]
      positivity
    · have hsub :
          (∑ i ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n + 1), |F (n, i, k)|) =
          ∑ i ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (i + 1),
            |taylorTripleAtom K d r' r x n i k| := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hi_le : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        refine (Finset.sum_subset (Finset.range_mono (by omega)) fun k _ hk_not ↦ ?_).symm
        rw [Finset.mem_range] at hk_not
        dsimp only [F]
        rw [taylorTripleAtom_of_not (by omega), abs_zero]
      rw [hsub]
      exact sum_abs_taylorTripleAtom_le hd hr hx (Nat.pos_of_ne_zero hn0) (hK_nat n)
  have hF_abs_prod : Summable (fun p : ℕ × (ℕ × ℕ) ↦ |F p|) := by
    rw [summable_prod_of_nonneg (fun _ ↦ abs_nonneg _)]
    refine ⟨fun n ↦ (hF_abs_n n).1, ?_⟩
    exact Summable.of_nonneg_of_le (fun _ ↦ tsum_nonneg (fun _ ↦ abs_nonneg _))
      (fun n ↦ (hF_abs_n n).2) hMaj
  let D₁ : Set (ℕ × ℕ × ℕ) :=
    {p | 1 ≤ p.1 ∧ p.2.1 ≤ p.1 ∧ p.2.2 ≤ p.2.1 ∧ (p.2.1 - p.2.2) % 2 = 0}
  let D₂ : Set (ℕ × ℕ × ℕ) :=
    {q | 1 ≤ q.2.1 ∧ q.1 ≤ q.2.1 ∧ (q.2.1 - q.1) % 2 = 0 ∧
      (q.2.1 + q.1) / 2 ≤ q.2.2 ∧ q.2.2 ≤ q.2.1}
  let e : D₁ ≃ D₂ :=
    { toFun := fun ⟨p, hp⟩ ↦ ⟨(p.2.2, 2 * p.1 - p.2.1, p.1), by
        dsimp [D₁, D₂] at hp ⊢; omega⟩
      invFun := fun ⟨q, hq⟩ ↦ ⟨(q.2.2, 2 * q.2.2 - q.2.1, q.1), by
        dsimp [D₁, D₂] at hq ⊢; omega⟩
      left_inv := fun ⟨⟨n, i, k⟩, hp⟩ ↦ by
        dsimp [D₁] at hp; ext <;> dsimp; omega
      right_inv := fun ⟨⟨k, j, n⟩, hq⟩ ↦ by
        dsimp [D₂] at hq; ext <;> dsimp; omega }
  have hG_out : ∀ q ∉ D₂, G q = 0 := by
    rintro ⟨k, j, n⟩ hq
    dsimp [D₂] at hq
    dsimp only [G]; exact reindexedAtom_of_not hq
  have hFG_eq : ∀ p : D₁, G (e p) = F p.1 := by
    rintro ⟨⟨n, i, k⟩, hp⟩
    dsimp [D₁, e, F, G] at hp ⊢
    rw [taylorTripleAtom_def, reindexedAtom_def]
    have h2 : 1 ≤ 2 * n - i ∧ k ≤ 2 * n - i ∧ (2 * n - i - k) % 2 = 0 ∧
        (2 * n - i + k) / 2 ≤ n ∧ n ≤ 2 * n - i := by
      have hk_le_i : k ≤ i := hp.2.2.1
      have hi_le_n : i ≤ n := hp.2.1
      have h2t : 2 ∣ i - k := Nat.dvd_of_mod_eq_zero hp.2.2.2
      obtain ⟨t, ht⟩ := h2t
      have hik : i = k + 2 * t := by omega
      refine ⟨by omega, by omega, ?_, by omega, by omega⟩
      rw [show 2 * n - i - k = 2 * (n - k - t) by omega]
      omega
    simp only [hp.1, hp.2.1, hp.2.2.1, and_self, ↓reduceIte, h2.1, h2.2.1, h2.2.2.1,
      h2.2.2.2.1, h2.2.2.2.2, show 2 * n - (2 * n - i) = i by omega]
  have hF_out : ∀ p ∉ D₁, F p = 0 := by
    rintro ⟨n, i, k⟩ hp
    dsimp [D₁] at hp
    by_cases h1 : 1 ≤ n ∧ i ≤ n ∧ k ≤ i
    · have hodd : (i - k) % 2 ≠ 0 := fun hev ↦ hp ⟨h1.1, h1.2.1, h1.2.2, hev⟩
      exact taylorTripleAtom_eq_zero_of_odd hodd
    · dsimp only [F]; exact taylorTripleAtom_of_not h1
  have hG_tsum : ∑' q : ℕ × (ℕ × ℕ), G q = ∑' p : ℕ × (ℕ × ℕ), F p := by
    have h1 : ∑' p : ℕ × (ℕ × ℕ), F p = ∑' p : D₁, F p.1 := by
      rw [← tsum_subtype_eq_of_support_subset (f := F) (s := D₁)]
      intro p hp; by_contra hnot; exact hp (hF_out p hnot)
    have h2 : ∑' q : ℕ × (ℕ × ℕ), G q = ∑' q : D₂, G q.1 := by
      rw [← tsum_subtype_eq_of_support_subset (f := G) (s := D₂)]
      intro q hq; by_contra hnot; exact hq (hG_out q hnot)
    rw [h1, h2, ← e.tsum_eq (fun q : D₂ ↦ G q.1)]
    exact tsum_congr hFG_eq
  have hG_abs_summable : Summable (fun q : ℕ × (ℕ × ℕ) ↦ |G q|) := by
    have hD₁ : Summable (fun p : D₁ ↦ |F p.1|) := hF_abs_prod.comp_injective Subtype.val_injective
    have hD₂ : Summable (fun q : D₂ ↦ |G q.1|) := by
      have h1 : (fun q : D₂ ↦ |G q.1|) ∘ e = fun p : D₁ ↦ |F p.1| := by
        ext p; exact congrArg abs (hFG_eq p)
      rw [← Equiv.summable_iff e, h1]
      exact hD₁
    have hind : D₂.indicator (fun q ↦ |G q|) = fun q ↦ |G q| := by
      ext q
      by_cases hq : q ∈ D₂
      · simp [hq]
      · simp [hq, hG_out q hq]
    rw [← hind, ← summable_subtype_iff_indicator]
    exact hD₂
  exact ⟨hF_abs_prod, hG_abs_summable⟩

/-- **Infinite-series Tonelli-Fubini interchange (Section A.2 Eqs. (26)–(29))**:
for `d ≥ 3`, `r > 0`, `x ∈ [-1, 1]`, `K ∈ C^∞({y | y ≠ 0})`, if the Taylor coefficients
satisfy `Summable (fun n ↦ |∂^n(K(r √(1+ε)))_0 / n!| * ((|r'|/r)(|r'|/r + 2))^n)` and
the Taylor series converges to `K(r √(1 + epsOfAngle r' r x))`, then
1. Every `k`-indexed radial Gegenbauer series `∑' n, radialGegenbauerTerm K d k (k + n) r' r`
   is absolutely summable;
2. `Summable (fun k ↦ |gegenbauerEval d k x| * ∑' j, |radialGegenbauerTerm K d k j r' r|)`;
3. `Summable (fun k ↦ gegenbauerEval d k x * radialGegenbauerSeries K d k r' r)`;
4. `K(r √(1 + epsOfAngle r' r x)) = ∑' k, gegenbauerEval d k x * radialGegenbauerSeries K d k r' r`.
-/
theorem multipole_gegenbauer_summable_and_eq {K : ℝ → ℝ} {d : ℕ} (hd : 3 ≤ d)
    {r' r x : ℝ} (hr : 0 < r) (hx : x ∈ Set.Icc (-1 : ℝ) 1)
    (hK : ContDiffOn ℝ ⊤ K {y | y ≠ 0})
    (hMaj : Summable (fun n : ℕ ↦
      |iteratedDeriv n (fun ε : ℝ ↦ K (r * Real.sqrt (1 + ε))) 0 / (n.factorial : ℝ)| *
        ((|r'| / r) * (|r'| / r + 2)) ^ n))
    (hTaylor : HasSum (fun n : ℕ ↦
      (epsOfAngle r' r x) ^ n / (n.factorial : ℝ) *
        iteratedDeriv n (fun ε : ℝ ↦ K (r * Real.sqrt (1 + ε))) 0)
      (K (r * Real.sqrt (1 + epsOfAngle r' r x)))) :
    (∀ k : ℕ, Summable (fun j : ℕ ↦ |radialGegenbauerTerm K d k j r' r|)) ∧
    (Summable (fun k : ℕ ↦
      |gegenbauerEval d k x| * ∑' j : ℕ, |radialGegenbauerTerm K d k j r' r|)) ∧
    (Summable (fun k : ℕ ↦ gegenbauerEval d k x * radialGegenbauerSeries K d k r' r)) ∧
    K (r * Real.sqrt (1 + epsOfAngle r' r x)) =
      ∑' k : ℕ, gegenbauerEval d k x * radialGegenbauerSeries K d k r' r := by
  have hK_nat : ∀ n : ℕ, ContDiffOn ℝ n K {y | y ≠ 0} :=
    fun n ↦ hK.of_le le_top
  let F : ℕ × (ℕ × ℕ) → ℝ := fun p ↦ taylorTripleAtom K d r' r x p.1 p.2.1 p.2.2
  let G : ℕ × (ℕ × ℕ) → ℝ := fun q ↦ reindexedAtom K d r' r x q.1 q.2.1 q.2.2
  let G₁ : ℕ × (ℕ × ℕ) → ℝ := fun q ↦ reindexedAtom K d r' r 1 q.1 q.2.1 q.2.2
  have hFG := reindexed_abs_summable_of_maj hd hr hx hK hMaj
  have hF_abs_prod : Summable (fun p : ℕ × (ℕ × ℕ) ↦ |F p|) := hFG.1
  have hG_abs_summable : Summable (fun q : ℕ × (ℕ × ℕ) ↦ |G q|) := hFG.2
  have hG1_abs_summable : Summable (fun q : ℕ × (ℕ × ℕ) ↦ |G₁ q|) :=
    (reindexed_abs_summable_of_maj hd hr (Set.right_mem_Icc.mpr (by norm_num)) hK hMaj).2
  have hF_prod : Summable F :=
    Summable.of_norm (hF_abs_prod.congr fun _ ↦ (Real.norm_eq_abs _).symm)
  have hG_summable : Summable G :=
    Summable.of_norm (hG_abs_summable.congr fun _ ↦ (Real.norm_eq_abs _).symm)
  have hF_tsum :
      K (r * Real.sqrt (1 + epsOfAngle r' r x)) =
        K r + ∑' p : ℕ × (ℕ × ℕ), F p := by
    have h0 := hTaylor.tsum_eq.symm
    have hsplit0 := hTaylor.summable.tsum_eq_zero_add
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul, iteratedDeriv_zero]
      at hsplit0
    rw [show (1 : ℝ) + 0 = 1 by ring, Real.sqrt_one, mul_one] at hsplit0
    have hsucc :
        (∑' n : ℕ, (epsOfAngle r' r x) ^ (n + 1) / ((n + 1).factorial : ℝ) *
          iteratedDeriv (n + 1) (fun ε : ℝ ↦ K (r * Real.sqrt (1 + ε))) 0) =
        ∑' p : ℕ × (ℕ × ℕ), F p := by
      have hFp : ∑' p : ℕ × (ℕ × ℕ), F p = ∑' n : ℕ, ∑' q : ℕ × ℕ, F (n, q.1, q.2) :=
        hF_prod.tsum_prod
      rw [hFp, hF_prod.prod.tsum_eq_zero_add]
      have hf0 : (∑' q : ℕ × ℕ, F (0, q.1, q.2)) = 0 := by
        calc (∑' q : ℕ × ℕ, F (0, q.1, q.2))
            = ∑' _ : ℕ × ℕ, (0 : ℝ) := tsum_congr fun ⟨i, k⟩ ↦ taylorTripleAtom_zero K d r' r x i k
          _ = 0 := tsum_zero
      rw [hf0, zero_add]
      refine tsum_congr fun n ↦ ?_
      have hterm_n :
          (∑' q : ℕ × ℕ, F (n + 1, q.1, q.2)) =
          ∑ i ∈ Finset.range (n + 2), ∑ k ∈ Finset.range (i + 1),
            taylorTripleAtom K d r' r x (n + 1) i k := by
        have hfin : ∀ q : ℕ × ℕ, q ∉ (Finset.range (n + 2)) ×ˢ (Finset.range (n + 2)) →
            F (n + 1, q.1, q.2) = 0 := by
          rintro ⟨i, k⟩ hq
          simp only [Finset.mem_product, Finset.mem_range, not_and, not_lt] at hq
          dsimp only [F]; exact taylorTripleAtom_of_not (by omega)
        rw [tsum_eq_sum hfin, Finset.sum_product' (f := fun i k ↦ F (n + 1, i, k))]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hi_le : i ≤ n + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        refine (Finset.sum_subset (Finset.range_mono (by omega)) fun k _ hk_not ↦ ?_).symm
        rw [Finset.mem_range] at hk_not
        dsimp only [F]; exact taylorTripleAtom_of_not (by omega)
      rw [hterm_n, ← taylor_nth_eq_sum_triple hd hr (by omega) (hK_nat (n + 1))]
    rw [h0, hsplit0, hsucc]
  let D₁ : Set (ℕ × ℕ × ℕ) :=
    {p | 1 ≤ p.1 ∧ p.2.1 ≤ p.1 ∧ p.2.2 ≤ p.2.1 ∧ (p.2.1 - p.2.2) % 2 = 0}
  let D₂ : Set (ℕ × ℕ × ℕ) :=
    {q | 1 ≤ q.2.1 ∧ q.1 ≤ q.2.1 ∧ (q.2.1 - q.1) % 2 = 0 ∧
      (q.2.1 + q.1) / 2 ≤ q.2.2 ∧ q.2.2 ≤ q.2.1}
  let e : D₁ ≃ D₂ :=
    { toFun := fun ⟨p, hp⟩ ↦ ⟨(p.2.2, 2 * p.1 - p.2.1, p.1), by
        dsimp [D₁, D₂] at hp ⊢; omega⟩
      invFun := fun ⟨q, hq⟩ ↦ ⟨(q.2.2, 2 * q.2.2 - q.2.1, q.1), by
        dsimp [D₁, D₂] at hq ⊢; omega⟩
      left_inv := fun ⟨⟨n, i, k⟩, hp⟩ ↦ by
        dsimp [D₁] at hp; ext <;> dsimp; omega
      right_inv := fun ⟨⟨k, j, n⟩, hq⟩ ↦ by
        dsimp [D₂] at hq; ext <;> dsimp; omega }
  have hF_out : ∀ p ∉ D₁, F p = 0 := by
    rintro ⟨n, i, k⟩ hp
    dsimp [D₁] at hp
    by_cases h1 : 1 ≤ n ∧ i ≤ n ∧ k ≤ i
    · have hodd : (i - k) % 2 ≠ 0 := fun hev ↦ hp ⟨h1.1, h1.2.1, h1.2.2, hev⟩
      exact taylorTripleAtom_eq_zero_of_odd hodd
    · dsimp only [F]; exact taylorTripleAtom_of_not h1
  have hG_out : ∀ q ∉ D₂, G q = 0 := by
    rintro ⟨k, j, n⟩ hq
    dsimp [D₂] at hq
    dsimp only [G]; exact reindexedAtom_of_not hq
  have hFG_eq : ∀ p : D₁, G (e p) = F p.1 := by
    rintro ⟨⟨n, i, k⟩, hp⟩
    dsimp [D₁, e, F, G] at hp ⊢
    rw [taylorTripleAtom_def, reindexedAtom_def]
    have h2 : 1 ≤ 2 * n - i ∧ k ≤ 2 * n - i ∧ (2 * n - i - k) % 2 = 0 ∧
        (2 * n - i + k) / 2 ≤ n ∧ n ≤ 2 * n - i := by
      have hk_le_i : k ≤ i := hp.2.2.1
      have hi_le_n : i ≤ n := hp.2.1
      have h2t : 2 ∣ i - k := Nat.dvd_of_mod_eq_zero hp.2.2.2
      obtain ⟨t, ht⟩ := h2t
      have hik : i = k + 2 * t := by omega
      refine ⟨by omega, by omega, ?_, by omega, by omega⟩
      rw [show 2 * n - i - k = 2 * (n - k - t) by omega]
      omega
    simp only [hp.1, hp.2.1, hp.2.2.1, and_self, ↓reduceIte, h2.1, h2.2.1, h2.2.2.1,
      h2.2.2.2.1, h2.2.2.2.2, show 2 * n - (2 * n - i) = i by omega]
  have hG_tsum : ∑' q : ℕ × (ℕ × ℕ), G q = ∑' p : ℕ × (ℕ × ℕ), F p := by
    have h1 : ∑' p : ℕ × (ℕ × ℕ), F p = ∑' p : D₁, F p.1 := by
      rw [← tsum_subtype_eq_of_support_subset (f := F) (s := D₁)]
      intro p hp; by_contra hnot; exact hp (hF_out p hnot)
    have h2 : ∑' q : ℕ × (ℕ × ℕ), G q = ∑' q : D₂, G q.1 := by
      rw [← tsum_subtype_eq_of_support_subset (f := G) (s := D₂)]
      intro q hq; by_contra hnot; exact hq (hG_out q hnot)
    rw [h1, h2, ← e.tsum_eq (fun q : D₂ ↦ G q.1)]
    exact tsum_congr hFG_eq
  have hrad_abs_summable : ∀ k : ℕ, Summable (fun j : ℕ ↦ |radialGegenbauerTerm K d k j r' r|) := by
    intro k
    have hg1_pos : (1 : ℝ) ≤ gegenbauerEval d k 1 := by
      rw [gegenbauerEval_one_eq_choose hd k]
      exact_mod_cast Nat.choose_pos (by omega)
    have hG1k_abs : Summable (fun q : ℕ × ℕ ↦ |G₁ (k, q.1, q.2)|) :=
      hG1_abs_summable.prod_factor k
    have hG1k_j : Summable (fun j : ℕ ↦ ∑' n : ℕ, |G₁ (k, j, n)|) :=
      (summable_prod_of_nonneg (fun _ ↦ abs_nonneg _)).mp hG1k_abs |>.2
    rw [← summable_nat_add_iff 1] at hG1k_j ⊢
    refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun j ↦ ?_) hG1k_j
    have hj1 : 1 ≤ j + 1 := by omega
    have hle : |gegenbauerEval d k 1| * |radialGegenbauerTerm K d k (j + 1) r' r| ≤
        ∑' n : ℕ, |G₁ (k, j + 1, n)| := by
      have hfin : ∑' n : ℕ, |G₁ (k, j + 1, n)| =
          ∑ n ∈ Finset.Icc 1 (j + 1), |G₁ (k, j + 1, n)| := by
        refine tsum_eq_sum fun n hn ↦ ?_
        rw [Finset.mem_Icc, not_and] at hn
        dsimp only [G₁]; rw [reindexedAtom_of_not (by omega), abs_zero]
      rw [hfin, ← abs_mul, ← sum_n_reindexedAtom_eq hj1 hr.ne']
      exact Finset.abs_sum_le_sum_abs _ _
    have hge1 : 1 ≤ |gegenbauerEval d k 1| := by
      rw [abs_of_pos (lt_of_lt_of_le zero_lt_one hg1_pos)]
      exact hg1_pos
    calc |radialGegenbauerTerm K d k (j + 1) r' r|
        ≤ |gegenbauerEval d k 1| * |radialGegenbauerTerm K d k (j + 1) r' r| :=
          le_mul_of_one_le_left (abs_nonneg _) hge1
      _ ≤ ∑' n : ℕ, |G₁ (k, j + 1, n)| := hle
  have hrad_series_eq : ∀ k : ℕ,
      radialGegenbauerSeries K d k r' r = ∑' j : ℕ, radialGegenbauerTerm K d k j r' r := by
    intro k
    rw [radialGegenbauerSeries_def]
    have hs : Summable (fun j : ℕ ↦ radialGegenbauerTerm K d k j r' r) :=
      Summable.of_norm ((hrad_abs_summable k).congr fun _ ↦ (Real.norm_eq_abs _).symm)
    rw [← hs.sum_add_tsum_nat_add k]
    have h0 : ∑ j ∈ Finset.range k, radialGegenbauerTerm K d k j r' r = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      exact radialGegenbauerTerm_of_gt (Finset.mem_range.mp hj) r' r
    rw [h0, zero_add]
    exact tsum_congr fun n ↦ by simp [Nat.add_comm]
  have houter_abs_summable :
      Summable (fun k : ℕ ↦
        |gegenbauerEval d k x| * ∑' j : ℕ, |radialGegenbauerTerm K d k j r' r|) := by
    have hG1_outer : Summable (fun k : ℕ ↦ ∑' q : ℕ × ℕ, |G₁ (k, q.1, q.2)|) :=
      (summable_prod_of_nonneg (fun _ ↦ abs_nonneg _)).mp hG1_abs_summable |>.2
    rw [← summable_nat_add_iff 1]
    have hg_le : ∀ k : ℕ, |gegenbauerEval d (k + 1) x| ≤ |gegenbauerEval d (k + 1) 1| := by
      intro k
      have h1 : |gegenbauerEval d (k + 1) 1| = ((k + 1 + d - 3).choose (k + 1) : ℝ) := by
        rw [gegenbauerEval_one_eq_choose hd (k + 1)]
        exact abs_of_nonneg (Nat.cast_nonneg _)
      rw [h1]
      exact abs_gegenbauerEval_le_choose hd (k + 1) hx
    refine Summable.of_nonneg_of_le
      (fun _ ↦ mul_nonneg (abs_nonneg _) (tsum_nonneg fun _ ↦ abs_nonneg _))
      (fun k ↦ ?_) (hG1_outer.comp_injective Nat.succ_injective)
    have hrad_succ : Summable (fun j : ℕ ↦ |radialGegenbauerTerm K d (k + 1) (j + 1) r' r|) :=
      (hrad_abs_summable (k + 1)).comp_injective Nat.succ_injective
    have h0_term : radialGegenbauerTerm K d (k + 1) 0 r' r = 0 := by
      simp
    have hsplit : ∑' j : ℕ, |radialGegenbauerTerm K d (k + 1) j r' r| =
        ∑' j : ℕ, |radialGegenbauerTerm K d (k + 1) (j + 1) r' r| := by
      rw [(hrad_abs_summable (k + 1)).tsum_eq_zero_add, h0_term, abs_zero, zero_add]
    have hG1k : Summable (fun q : ℕ × ℕ ↦ |G₁ (k + 1, q.1, q.2)|) :=
      hG1_abs_summable.prod_factor (k + 1)
    have hG1k_prod : ∑' q : ℕ × ℕ, |G₁ (k + 1, q.1, q.2)| =
        ∑' j : ℕ, ∑' n : ℕ, |G₁ (k + 1, j, n)| := hG1k.tsum_prod
    have hG1k_j : Summable (fun j : ℕ ↦ ∑' n : ℕ, |G₁ (k + 1, j, n)|) :=
      (summable_prod_of_nonneg (fun _ ↦ abs_nonneg _)).mp hG1k |>.2
    have hG1k_0 : ∑' n : ℕ, |G₁ (k + 1, 0, n)| = 0 := by
      calc (∑' n : ℕ, |G₁ (k + 1, 0, n)|)
          = ∑' _ : ℕ, (0 : ℝ) := tsum_congr fun n ↦ by
              dsimp only [G₁]; rw [reindexedAtom_zero_j, abs_zero]
        _ = 0 := tsum_zero
    change |gegenbauerEval d (k + 1) x| * ∑' j : ℕ, |radialGegenbauerTerm K d (k + 1) j r' r| ≤
        ∑' q : ℕ × ℕ, |G₁ (k + 1, q.1, q.2)|
    rw [hsplit, ← hrad_succ.tsum_mul_left (|gegenbauerEval d (k + 1) x|),
      hG1k_prod, hG1k_j.tsum_eq_zero_add, hG1k_0, zero_add]
    have hs_lhs : Summable (fun j : ℕ ↦
        |gegenbauerEval d (k + 1) x| * |radialGegenbauerTerm K d (k + 1) (j + 1) r' r|) :=
      hrad_succ.mul_left _
    refine hs_lhs.tsum_le_tsum (fun j ↦ ?_) (hG1k_j.comp_injective Nat.succ_injective)
    have hj1 : 1 ≤ j + 1 := by omega
    have hle1 : |gegenbauerEval d (k + 1) x| * |radialGegenbauerTerm K d (k + 1) (j + 1) r' r| ≤
        |gegenbauerEval d (k + 1) 1| * |radialGegenbauerTerm K d (k + 1) (j + 1) r' r| :=
      mul_le_mul_of_nonneg_right (hg_le k) (abs_nonneg _)
    have hle2 : |gegenbauerEval d (k + 1) 1| * |radialGegenbauerTerm K d (k + 1) (j + 1) r' r| ≤
        ∑ n ∈ Finset.Icc 1 (j + 1), |G₁ (k + 1, j + 1, n)| := by
      rw [← abs_mul, ← sum_n_reindexedAtom_eq hj1 hr.ne']
      exact Finset.abs_sum_le_sum_abs _ _
    have hfin : ∑' n : ℕ, |G₁ (k + 1, j + 1, n)| =
        ∑ n ∈ Finset.Icc 1 (j + 1), |G₁ (k + 1, j + 1, n)| := by
      refine tsum_eq_sum fun n hn ↦ ?_
      rw [Finset.mem_Icc, not_and] at hn
      dsimp only [G₁]; rw [reindexedAtom_of_not (by omega), abs_zero]
    rw [hfin]
    exact le_trans hle1 hle2
  have houter_summable :
      Summable (fun k : ℕ ↦ gegenbauerEval d k x * radialGegenbauerSeries K d k r' r) := by
    refine Summable.of_norm ?_
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) houter_abs_summable
    rw [Real.norm_eq_abs, abs_mul, hrad_series_eq k]
    gcongr
    rw [← Real.norm_eq_abs]
    exact norm_tsum_le_tsum_norm ((hrad_abs_summable k).congr fun _ ↦ (Real.norm_eq_abs _).symm)
  have hG_collapse :
      K r + ∑' q : ℕ × (ℕ × ℕ), G q =
        ∑' k : ℕ, gegenbauerEval d k x * radialGegenbauerSeries K d k r' r := by
    have hGp : ∑' q : ℕ × (ℕ × ℕ), G q = ∑' k : ℕ, ∑' q : ℕ × ℕ, G (k, q.1, q.2) :=
      hG_summable.tsum_prod
    have hGk_inner : ∀ k : ℕ,
        ∑' q : ℕ × ℕ, G (k, q.1, q.2) =
          ∑' j : ℕ, ∑' n : ℕ, G (k, j, n) := fun k ↦ (hG_summable.prod_factor k).tsum_prod
    have hGk_val : ∀ k : ℕ,
        (if k = 0 then K r else 0) + ∑' q : ℕ × ℕ, G (k, q.1, q.2) =
          gegenbauerEval d k x * radialGegenbauerSeries K d k r' r := by
      intro k
      rw [hGk_inner k, hrad_series_eq k]
      have hGj : Summable (fun j : ℕ ↦ ∑' n : ℕ, G (k, j, n)) :=
        (hG_summable.prod_factor k).prod
      have hj_eq : ∀ j : ℕ,
          (if j = 0 then (if k = 0 then K r else 0) else ∑' n : ℕ, G (k, j, n)) =
            gegenbauerEval d k x * radialGegenbauerTerm K d k j r' r := by
        intro j
        rcases j with _ | j
        · by_cases hk : k = 0
          · subst hk; simp [gegenbauerEval_zero]
          · simp [hk]
        · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
          refine (tsum_eq_sum (s := Finset.Icc 1 (j + 1)) fun n hn ↦ ?_).trans
            (sum_n_reindexedAtom_eq (by omega) hr.ne')
          rw [Finset.mem_Icc] at hn
          dsimp only [G]
          refine reindexedAtom_of_not fun hc ↦ hn ?_
          exact ⟨by have := hc.1; have := hc.2.2.2.1; omega, hc.2.2.2.2⟩
      have hrad_k :
          Summable (fun j : ℕ ↦ gegenbauerEval d k x * radialGegenbauerTerm K d k j r' r) :=
        (Summable.of_norm
          ((hrad_abs_summable k).congr fun _ ↦ (Real.norm_eq_abs _).symm)).mul_left _
      have hrad_k' : (∑' j : ℕ, gegenbauerEval d k x * radialGegenbauerTerm K d k j r' r) =
          gegenbauerEval d k x * ∑' j : ℕ, radialGegenbauerTerm K d k j r' r :=
        Summable.tsum_mul_left _ (Summable.of_norm ((hrad_abs_summable k).congr fun _ ↦
          (Real.norm_eq_abs _).symm))
      rw [← hrad_k', hrad_k.tsum_eq_zero_add]
      have hj0 : gegenbauerEval d k x * radialGegenbauerTerm K d k 0 r' r =
          if k = 0 then K r else 0 := by
        by_cases hk : k = 0
        · subst hk; simp [gegenbauerEval_zero]
        · simp [hk]
      rw [hj0, hGj.tsum_eq_zero_add]
      have hG0 : ∑' n : ℕ, G (k, 0, n) = 0 := by
        calc (∑' n : ℕ, G (k, 0, n))
            = ∑' _ : ℕ, (0 : ℝ) := tsum_congr fun n ↦ reindexedAtom_zero_j K d r' r x k n
          _ = 0 := tsum_zero
      rw [hG0, zero_add]
      congr 1
      refine tsum_congr fun j ↦ ?_
      simpa using hj_eq (j + 1)
    rw [hGp, houter_summable.tsum_eq_zero_add, (hG_summable.prod).tsum_eq_zero_add]
    have h0_k := hGk_val 0
    simp only [↓reduceIte] at h0_k
    rw [← add_assoc, h0_k]
    congr 1
    refine tsum_congr fun k ↦ ?_
    have hsk := hGk_val (k + 1)
    simpa using hsk
  refine ⟨hrad_abs_summable, houter_abs_summable, houter_summable, ?_⟩
  rw [hF_tsum, ← hG_tsum, hG_collapse]

/-- **Generalized Multipole Expansion (Theorem 3.1 / Theorem A.3, `\label{thm:main}`, Eq. (7))**:
under the exact Taylor convergence and majorant hypotheses, for `d ≥ 3` and `v ≠ 0`,
1. `Summable (fun k ↦ (∑ h, Y_k^h(v) Y_k^h(u)) * radialHarmonicSeries K d k ‖u‖ ‖v‖)`;
2. `K ‖u - v‖ = ∑' k, (∑ h : Fin (harmonicDim d k), Y_k^h(v) Y_k^h(u)) *
   radialHarmonicSeries K d k ‖u‖ ‖v‖`. -/
theorem multipoleExpansion_harmonics {K : ℝ → ℝ} {d : ℕ} (hd : 3 ≤ d)
    (u v : EuclideanSpace ℝ (Fin d)) (hv : v ≠ 0)
    (hK : ContDiffOn ℝ ⊤ K {y | y ≠ 0})
    (hMaj : Summable (fun n : ℕ ↦
      |iteratedDeriv n (fun ε : ℝ ↦ K (‖v‖ * Real.sqrt (1 + ε))) 0 / (n.factorial : ℝ)| *
        ((‖u‖ / ‖v‖) * (‖u‖ / ‖v‖ + 2)) ^ n))
    (hTaylor :
      let cosGamma : ℝ := if ‖u‖ = 0 then 0 else ⟪u, v⟫ / (‖u‖ * ‖v‖)
      HasSum (fun n : ℕ ↦
        (epsOfAngle ‖u‖ ‖v‖ cosGamma) ^ n / (n.factorial : ℝ) *
          iteratedDeriv n (fun ε : ℝ ↦ K (‖v‖ * Real.sqrt (1 + ε))) 0)
        (K ‖u - v‖)) :
    Summable (fun k : ℕ ↦
      (∑ h : Fin (harmonicDim d k),
        sphericalHarmonicAt (by omega) k h v * sphericalHarmonicAt (by omega) k h u) *
          radialHarmonicSeries K d k ‖u‖ ‖v‖) ∧
    K ‖u - v‖ =
      ∑' k : ℕ,
        (∑ h : Fin (harmonicDim d k),
          sphericalHarmonicAt (by omega) k h v * sphericalHarmonicAt (by omega) k h u) *
            radialHarmonicSeries K d k ‖u‖ ‖v‖ := by
  let cosGamma : ℝ := if ‖u‖ = 0 then 0 else ⟪u, v⟫ / (‖u‖ * ‖v‖)
  have hr : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hlaw := norm_sub_eq_mul_sqrt_one_add_eps u v hv
  have hKval : K (‖v‖ * Real.sqrt (1 + epsOfAngle ‖u‖ ‖v‖ cosGamma)) = K ‖u - v‖ := by
    rw [← hlaw.2]
  have hx : cosGamma ∈ Set.Icc (-1 : ℝ) 1 := by
    dsimp only [cosGamma]
    split_ifs with hu0
    · norm_num
    · have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr (norm_ne_zero_iff.mp hu0)
      have hcs := abs_real_inner_le_norm u v
      have hden : 0 < ‖u‖ * ‖v‖ := mul_pos hu_pos hr
      rw [Set.mem_Icc, ← abs_le, abs_div, abs_of_pos hden]
      exact (div_le_one hden).mpr hcs
  have hMaj' : Summable (fun n : ℕ ↦
      |iteratedDeriv n (fun ε : ℝ ↦ K (‖v‖ * Real.sqrt (1 + ε))) 0 / (n.factorial : ℝ)| *
        ((|‖u‖| / ‖v‖) * (|‖u‖| / ‖v‖ + 2)) ^ n) := by
    simpa [abs_of_nonneg (norm_nonneg u)] using hMaj
  have hTaylor' : HasSum (fun n : ℕ ↦
      (epsOfAngle ‖u‖ ‖v‖ cosGamma) ^ n / (n.factorial : ℝ) *
        iteratedDeriv n (fun ε : ℝ ↦ K (‖v‖ * Real.sqrt (1 + ε))) 0)
      (K (‖v‖ * Real.sqrt (1 + epsOfAngle ‖u‖ ‖v‖ cosGamma))) := by
    rwa [hKval]
  obtain ⟨hrad, _, hsum_geg, heq_geg⟩ :=
    multipole_gegenbauer_summable_and_eq hd hr hx hK hMaj' hTaylor'
  have hterm_eq : ∀ k : ℕ,
      (∑ h : Fin (harmonicDim d k),
        sphericalHarmonicAt (by omega) k h v * sphericalHarmonicAt (by omega) k h u) *
          radialHarmonicSeries K d k ‖u‖ ‖v‖ =
      gegenbauerEval d k cosGamma * radialGegenbauerSeries K d k ‖u‖ ‖v‖ := by
    intro k
    have hseries : radialHarmonicSeries K d k ‖u‖ ‖v‖ =
        additionNormConst d k * radialGegenbauerSeries K d k ‖u‖ ‖v‖ := by
      rw [radialHarmonicSeries_def, radialGegenbauerSeries_def, ← Summable.tsum_mul_left]
      · refine tsum_congr fun n ↦ radialHarmonicTerm_eq_additionNormConst_mul k (k + n) ‖u‖ ‖v‖
      · exact (Summable.of_norm ((hrad k).congr fun _ ↦ (Real.norm_eq_abs _).symm)).comp_injective
          (fun a b h ↦ by omega)
    rw [hseries]
    by_cases hu0 : u = 0
    · subst hu0
      rcases k with _ | k
      · simp [sum_sphericalHarmonicAt_zero_eq_one hd, additionNormConst_zero]
      · have hzero :
            radialGegenbauerSeries K d (k + 1) ‖(0 : EuclideanSpace ℝ (Fin d))‖ ‖v‖ = 0 := by
          rw [radialGegenbauerSeries_def, norm_zero]
          calc (∑' n : ℕ, radialGegenbauerTerm K d (k + 1) (k + 1 + n) 0 ‖v‖)
              = ∑' _ : ℕ, (0 : ℝ) :=
                tsum_congr fun _ ↦ radialGegenbauerTerm_zero_left (by omega) ‖v‖
            _ = 0 := tsum_zero
        rw [hzero, mul_zero, mul_zero, mul_zero]
    · have hcos : cosGamma = ⟪u, v⟫ / (‖u‖ * ‖v‖) := by
        dsimp only [cosGamma]; exact ite_eq_right (norm_ne_zero_iff.mpr hu0)
      rw [hcos, gegenbauerEval_cosAngle_eq_additionNormConst_mul_sum_sphericalHarmonicAt
        hd k hu0 hv]
      have hcomm :
          (∑ h : Fin (harmonicDim d k),
            sphericalHarmonicAt (by omega) k h u * sphericalHarmonicAt (by omega) k h v) =
          ∑ h : Fin (harmonicDim d k),
            sphericalHarmonicAt (by omega) k h v * sphericalHarmonicAt (by omega) k h u := by
        refine Finset.sum_congr rfl fun h _ ↦ mul_comm _ _
      rw [hcomm]
      ring
  refine ⟨hsum_geg.congr (fun k ↦ (hterm_eq k).symm), ?_⟩
  rw [← hKval, heq_geg]
  exact tsum_congr (fun k ↦ (hterm_eq k).symm)

/-- **Analytic-ball Theorem 3.1**: if `K ∈ C^∞({y | y ≠ 0})` and the composite `ε ↦ K(‖v‖ √(1+ε))`
admits a power series on the open ball `B(0, R)` with `(‖u‖ / ‖v‖) * (‖u‖ / ‖v‖ + 2) < R`,
then both the majorant `hMaj` and Taylor convergence `hTaylor` hold automatically, yielding the
hyperspherical harmonic multipole expansion `multipoleExpansion_harmonics`. -/
theorem multipoleExpansion_of_analytic_ball {K : ℝ → ℝ} {d : ℕ} (hd : 3 ≤ d)
    (u v : EuclideanSpace ℝ (Fin d)) (hv : v ≠ 0)
    (hK : ContDiffOn ℝ ⊤ K {y | y ≠ 0})
    {p : FormalMultilinearSeries ℝ ℝ ℝ} {R : ENNReal}
    (hAnalytic : HasFPowerSeriesOnBall (fun ε : ℝ ↦ K (‖v‖ * Real.sqrt (1 + ε))) p 0 R)
    (hRad : ENNReal.ofReal ((‖u‖ / ‖v‖) * (‖u‖ / ‖v‖ + 2)) < R) :
    Summable (fun k : ℕ ↦
      (∑ h : Fin (harmonicDim d k),
        sphericalHarmonicAt (by omega) k h v * sphericalHarmonicAt (by omega) k h u) *
          radialHarmonicSeries K d k ‖u‖ ‖v‖) ∧
    K ‖u - v‖ =
      ∑' k : ℕ,
        (∑ h : Fin (harmonicDim d k),
          sphericalHarmonicAt (by omega) k h v * sphericalHarmonicAt (by omega) k h u) *
            radialHarmonicSeries K d k ‖u‖ ‖v‖ := by
  let cosGamma : ℝ := if ‖u‖ = 0 then 0 else ⟪u, v⟫ / (‖u‖ * ‖v‖)
  let M : ℝ := (‖u‖ / ‖v‖) * (‖u‖ / ‖v‖ + 2)
  have hr : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hM_nonneg : 0 ≤ M := by
    have : 0 ≤ ‖u‖ / ‖v‖ := div_nonneg (norm_nonneg u) (norm_nonneg v)
    dsimp only [M]; positivity
  have hM_eball : M ∈ Metric.eball (0 : ℝ) R := by
    rw [Metric.mem_eball, edist_zero_right, Real.eNorm_eq_ofReal_abs, abs_of_nonneg hM_nonneg]
    exact hRad
  have hM_radius : M ∈ Metric.eball (0 : ℝ) p.radius :=
    Metric.eball_subset_eball hAnalytic.r_le hM_eball
  have hterm_id : ∀ (y : ℝ) (n : ℕ),
      (y ^ n / (n.factorial : ℝ)) *
        iteratedDeriv n (fun ε : ℝ ↦ K (‖v‖ * Real.sqrt (1 + ε))) 0 =
      p n (fun _ ↦ y) := by
    intro y n
    have hfac := hAnalytic.factorial_smul y n
    have hiter : iteratedFDeriv ℝ n (fun ε : ℝ ↦ K (‖v‖ * Real.sqrt (1 + ε))) 0 (fun _ ↦ y) =
        y ^ n * iteratedDeriv n (fun ε : ℝ ↦ K (‖v‖ * Real.sqrt (1 + ε))) 0 := by
      have hmap := (iteratedFDeriv ℝ n (fun ε : ℝ ↦ K (‖v‖ * Real.sqrt (1 + ε))) 0).map_smul_univ
        (fun _ ↦ y) (fun _ ↦ (1 : ℝ))
      simp only [smul_eq_mul, mul_one, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        at hmap
      rw [hmap, ← iteratedDeriv_eq_iteratedFDeriv]
    have hfac' : (n.factorial : ℝ) * p n (fun _ ↦ y) =
        y ^ n * iteratedDeriv n (fun ε : ℝ ↦ K (‖v‖ * Real.sqrt (1 + ε))) 0 := by
      simpa [nsmul_eq_mul, hiter] using hfac
    have hn_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    field_simp [hn_ne]
    linarith
  have hMaj : Summable (fun n : ℕ ↦
      |iteratedDeriv n (fun ε : ℝ ↦ K (‖v‖ * Real.sqrt (1 + ε))) 0 / (n.factorial : ℝ)| *
        ((‖u‖ / ‖v‖) * (‖u‖ / ‖v‖ + 2)) ^ n) := by
    have hnorm_M : Summable (fun n : ℕ ↦ ‖p n (fun _ ↦ M)‖) := p.summable_norm_apply hM_radius
    refine hnorm_M.congr fun n ↦ ?_
    rw [Real.norm_eq_abs, ← hterm_id M n]
    rw [show (M ^ n / (n.factorial : ℝ)) *
          iteratedDeriv n (fun ε : ℝ ↦ K (‖v‖ * Real.sqrt (1 + ε))) 0 =
        (iteratedDeriv n (fun ε : ℝ ↦ K (‖v‖ * Real.sqrt (1 + ε))) 0 / (n.factorial : ℝ)) *
          M ^ n by ring, abs_mul, abs_of_nonneg (pow_nonneg hM_nonneg n)]
  have hcos_le : |cosGamma| ≤ 1 := by
    dsimp only [cosGamma]
    split_ifs with hu0
    · norm_num
    · have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr (norm_ne_zero_iff.mp hu0)
      have hden : 0 < ‖u‖ * ‖v‖ := mul_pos hu_pos hr
      rw [abs_div, abs_of_pos hden]
      exact (div_le_one hden).mpr (abs_real_inner_le_norm u v)
  have heps_le : |epsOfAngle ‖u‖ ‖v‖ cosGamma| ≤ M := by
    rw [epsOfAngle_def]
    dsimp only [M]
    have hq : 0 ≤ ‖u‖ / ‖v‖ := div_nonneg (norm_nonneg u) hr.le
    calc |(‖u‖ / ‖v‖) * (‖u‖ / ‖v‖ - 2 * cosGamma)|
        = (‖u‖ / ‖v‖) * |‖u‖ / ‖v‖ - 2 * cosGamma| := by
          rw [abs_mul, abs_of_nonneg hq]
      _ ≤ (‖u‖ / ‖v‖) * (|‖u‖ / ‖v‖| + |2 * cosGamma|) := by
          gcongr
          exact abs_sub _ _
      _ = (‖u‖ / ‖v‖) * (‖u‖ / ‖v‖ + 2 * |cosGamma|) := by
          rw [abs_of_nonneg hq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      _ ≤ (‖u‖ / ‖v‖) * (‖u‖ / ‖v‖ + 2) := by
          gcongr
          nlinarith
  have heps_eball : epsOfAngle ‖u‖ ‖v‖ cosGamma ∈ Metric.eball (0 : ℝ) R := by
    rw [Metric.mem_eball, edist_zero_right, Real.eNorm_eq_ofReal_abs]
    exact lt_of_le_of_lt (ENNReal.ofReal_le_ofReal heps_le) hRad
  have hTaylor : HasSum (fun n : ℕ ↦
      (epsOfAngle ‖u‖ ‖v‖ cosGamma) ^ n / (n.factorial : ℝ) *
        iteratedDeriv n (fun ε : ℝ ↦ K (‖v‖ * Real.sqrt (1 + ε))) 0)
      (K ‖u - v‖) := by
    have hsum := hAnalytic.hasSum heps_eball
    have hlaw := (norm_sub_eq_mul_sqrt_one_add_eps u v hv).2
    rw [zero_add, ← hlaw] at hsum
    exact hsum.congr_fun fun n ↦ (hterm_id (epsOfAngle ‖u‖ ‖v‖ cosGamma) n)
  exact multipoleExpansion_harmonics hd u v hv hK hMaj hTaylor

/-- Truncated FKT expansion `K_p(u, v)` of order `p : ℕ`
(Section 3.4, Eq. (8) `\label{eq:finaltrunc}`). -/
noncomputable def fktTruncatedKernel (K : ℝ → ℝ) {d : ℕ} (hd : 1 ≤ d) (p : ℕ)
    (u v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ k ∈ Finset.range (p + 1),
    (∑ h : Fin (harmonicDim d k), sphericalHarmonicAt hd k h v * sphericalHarmonicAt hd k h u) *
      radialHarmonicPartial K d p k ‖u‖ ‖v‖

/-- Unfolding equation for `fktTruncatedKernel`. -/
theorem fktTruncatedKernel_def (K : ℝ → ℝ) {d : ℕ} (hd : 1 ≤ d) (p : ℕ)
    (u v : EuclideanSpace ℝ (Fin d)) :
    fktTruncatedKernel K hd p u v =
      ∑ k ∈ Finset.range (p + 1),
        (∑ h : Fin (harmonicDim d k), sphericalHarmonicAt hd k h v * sphericalHarmonicAt hd k h u) *
          radialHarmonicPartial K d p k ‖u‖ ‖v‖ := by
  rfl

/-- Gegenbauer form of the truncated FKT expansion for `u, v ∈ ℝ^d` (`d ≥ 3`, `v ≠ 0`). -/
theorem fktTruncatedKernel_eq_gegenbauer (K : ℝ → ℝ) {d : ℕ} (hd : 3 ≤ d) (p : ℕ)
    (u v : EuclideanSpace ℝ (Fin d)) (hv : v ≠ 0) :
    let cosGamma : ℝ := if ‖u‖ = 0 then 0 else ⟪u, v⟫ / (‖u‖ * ‖v‖)
    fktTruncatedKernel K (by omega) p u v =
      ∑ k ∈ Finset.range (p + 1),
        gegenbauerEval d k cosGamma * radialGegenbauerPartial K d p k ‖u‖ ‖v‖ := by
  intro cosGamma
  unfold fktTruncatedKernel
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hpart : radialHarmonicPartial K d p k ‖u‖ ‖v‖ =
      additionNormConst d k * radialGegenbauerPartial K d p k ‖u‖ ‖v‖ := by
    rw [radialHarmonicPartial_def, radialGegenbauerPartial_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦
      radialHarmonicTerm_eq_additionNormConst_mul k j ‖u‖ ‖v‖
  rw [hpart]
  by_cases hu0 : u = 0
  · subst hu0
    rcases k with _ | k
    · simp [sum_sphericalHarmonicAt_zero_eq_one hd, additionNormConst_zero]
    · have hzero : radialGegenbauerPartial K d p (k + 1)
          ‖(0 : EuclideanSpace ℝ (Fin d))‖ ‖v‖ = 0 := by
        rw [radialGegenbauerPartial_def, norm_zero]
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        rw [Finset.mem_Icc] at hj
        exact radialGegenbauerTerm_zero_left (by omega) ‖v‖
      rw [hzero, mul_zero, mul_zero, mul_zero]
  · have hcos : cosGamma = ⟪u, v⟫ / (‖u‖ * ‖v‖) := by
      dsimp only [cosGamma]; exact ite_eq_right (norm_ne_zero_iff.mpr hu0)
    rw [hcos, gegenbauerEval_cosAngle_eq_additionNormConst_mul_sum_sphericalHarmonicAt
      hd k hu0 hv]
    have hcomm :
        (∑ h : Fin (harmonicDim d k),
          sphericalHarmonicAt (by omega) k h u * sphericalHarmonicAt (by omega) k h v) =
        ∑ h : Fin (harmonicDim d k),
          sphericalHarmonicAt (by omega) k h v * sphericalHarmonicAt (by omega) k h u := by
      refine Finset.sum_congr rfl fun h _ ↦ mul_comm _ _
    rw [hcomm]
    ring

/-- **Lemma 4.1 (`\label{lem:error}`, Eq. (9))**: truncation error bound for the `p`-term FKT
expansion (`\overline{\mathcal{T}}_{k,j,m}^{(\alpha)}` form matching the proof via
`|C_k^{(\alpha)}(\cos \gamma)| \le \binom{k+d-3}{k}`). -/
theorem truncation_error_le {K : ℝ → ℝ} {d : ℕ} (hd : 3 ≤ d) (p : ℕ)
    (u v : EuclideanSpace ℝ (Fin d)) (hv : v ≠ 0)
    (hK : ContDiffOn ℝ ⊤ K {y | y ≠ 0})
    (hMaj : Summable (fun n : ℕ ↦
      |iteratedDeriv n (fun ε : ℝ ↦ K (‖v‖ * Real.sqrt (1 + ε))) 0 / (n.factorial : ℝ)| *
        ((‖u‖ / ‖v‖) * (‖u‖ / ‖v‖ + 2)) ^ n))
    (hTaylor :
      let cosGamma : ℝ := if ‖u‖ = 0 then 0 else ⟪u, v⟫ / (‖u‖ * ‖v‖)
      HasSum (fun n : ℕ ↦
        (epsOfAngle ‖u‖ ‖v‖ cosGamma) ^ n / (n.factorial : ℝ) *
          iteratedDeriv n (fun ε : ℝ ↦ K (‖v‖ * Real.sqrt (1 + ε))) 0)
        (K ‖u - v‖)) :
    Summable (fun k : ℕ ↦ ((k + d - 3).choose k : ℝ) *
      |∑' m : ℕ, radialGegenbauerTerm K d k (max (p + 1) k + m) ‖u‖ ‖v‖|) ∧
    |K ‖u - v‖ - fktTruncatedKernel K (by omega) p u v| ≤
      ∑' k : ℕ, ((k + d - 3).choose k : ℝ) *
        |∑' m : ℕ, radialGegenbauerTerm K d k (max (p + 1) k + m) ‖u‖ ‖v‖| := by
  let cosGamma : ℝ := if ‖u‖ = 0 then 0 else ⟪u, v⟫ / (‖u‖ * ‖v‖)
  have hr : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hlaw := norm_sub_eq_mul_sqrt_one_add_eps u v hv
  have hKval : K (‖v‖ * Real.sqrt (1 + epsOfAngle ‖u‖ ‖v‖ cosGamma)) = K ‖u - v‖ := by
    rw [← hlaw.2]
  have hx : cosGamma ∈ Set.Icc (-1 : ℝ) 1 := by
    dsimp only [cosGamma]
    split_ifs with hu0
    · norm_num
    · have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr (norm_ne_zero_iff.mp hu0)
      have hcs := abs_real_inner_le_norm u v
      have hden : 0 < ‖u‖ * ‖v‖ := mul_pos hu_pos hr
      rw [Set.mem_Icc, ← abs_le, abs_div, abs_of_pos hden]
      exact (div_le_one hden).mpr hcs
  have hMaj' : Summable (fun n : ℕ ↦
      |iteratedDeriv n (fun ε : ℝ ↦ K (‖v‖ * Real.sqrt (1 + ε))) 0 / (n.factorial : ℝ)| *
        ((|‖u‖| / ‖v‖) * (|‖u‖| / ‖v‖ + 2)) ^ n) := by
    simpa [abs_of_nonneg (norm_nonneg u)] using hMaj
  have hTaylor' : HasSum (fun n : ℕ ↦
      (epsOfAngle ‖u‖ ‖v‖ cosGamma) ^ n / (n.factorial : ℝ) *
        iteratedDeriv n (fun ε : ℝ ↦ K (‖v‖ * Real.sqrt (1 + ε))) 0)
      (K (‖v‖ * Real.sqrt (1 + epsOfAngle ‖u‖ ‖v‖ cosGamma))) := by
    rwa [hKval]
  obtain ⟨hrad, _, hsum_geg, heq_geg⟩ :=
    multipole_gegenbauer_summable_and_eq hd hr hx hK hMaj' hTaylor'
  have htail_maj : Summable (fun k : ℕ ↦ ((k + d - 3).choose k : ℝ) *
      ∑' j : ℕ, |radialGegenbauerTerm K d k j ‖u‖ ‖v‖|) := by
    have hx1 : (1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := Set.right_mem_Icc.mpr (by norm_num)
    have hG1_abs := (reindexed_abs_summable_of_maj hd hr hx1 hK hMaj').2
    have hG1_outer : Summable (fun k : ℕ ↦ ∑' q : ℕ × ℕ,
        |reindexedAtom K d ‖u‖ ‖v‖ 1 k q.1 q.2|) :=
      (summable_prod_of_nonneg (fun _ ↦ abs_nonneg _)).mp hG1_abs |>.2
    rw [← summable_nat_add_iff 1]
    refine Summable.of_nonneg_of_le
      (fun _ ↦ mul_nonneg (Nat.cast_nonneg _) (tsum_nonneg fun _ ↦ abs_nonneg _))
      (fun k ↦ ?_) (hG1_outer.comp_injective Nat.succ_injective)
    have hrad_succ : Summable (fun j : ℕ ↦ |radialGegenbauerTerm K d (k + 1) (j + 1) ‖u‖ ‖v‖|) :=
      (hrad (k + 1)).comp_injective Nat.succ_injective
    have h0_term : radialGegenbauerTerm K d (k + 1) 0 ‖u‖ ‖v‖ = 0 := by
      simp
    have hsplit : ∑' j : ℕ, |radialGegenbauerTerm K d (k + 1) j ‖u‖ ‖v‖| =
        ∑' j : ℕ, |radialGegenbauerTerm K d (k + 1) (j + 1) ‖u‖ ‖v‖| := by
      rw [(hrad (k + 1)).tsum_eq_zero_add, h0_term, abs_zero, zero_add]
    have hg1 : ((k + 1 + d - 3).choose (k + 1) : ℝ) = |gegenbauerEval d (k + 1) 1| := by
      rw [← gegenbauerEval_one_eq_choose hd (k + 1), abs_of_nonneg (by
        rw [gegenbauerEval_one_eq_choose hd (k + 1)]; exact Nat.cast_nonneg _)]
    have hG1k : Summable (fun q : ℕ × ℕ ↦ |reindexedAtom K d ‖u‖ ‖v‖ 1 (k + 1) q.1 q.2|) :=
      hG1_abs.prod_factor (k + 1)
    have hG1k_prod : ∑' q : ℕ × ℕ, |reindexedAtom K d ‖u‖ ‖v‖ 1 (k + 1) q.1 q.2| =
        ∑' j : ℕ, ∑' n : ℕ, |reindexedAtom K d ‖u‖ ‖v‖ 1 (k + 1) j n| := hG1k.tsum_prod
    have hG1k_j : Summable (fun j : ℕ ↦ ∑' n : ℕ, |reindexedAtom K d ‖u‖ ‖v‖ 1 (k + 1) j n|) :=
      (summable_prod_of_nonneg (fun _ ↦ abs_nonneg _)).mp hG1k |>.2
    have hG1k_0 : ∑' n : ℕ, |reindexedAtom K d ‖u‖ ‖v‖ 1 (k + 1) 0 n| = 0 := by
      calc (∑' n : ℕ, |reindexedAtom K d ‖u‖ ‖v‖ 1 (k + 1) 0 n|)
          = ∑' _ : ℕ, (0 : ℝ) := tsum_congr fun _ ↦ by rw [reindexedAtom_zero_j, abs_zero]
        _ = 0 := tsum_zero
    change ((k + 1 + d - 3).choose (k + 1) : ℝ) *
          ∑' j : ℕ, |radialGegenbauerTerm K d (k + 1) j ‖u‖ ‖v‖| ≤
        ∑' q : ℕ × ℕ, |reindexedAtom K d ‖u‖ ‖v‖ 1 (k + 1) q.1 q.2|
    rw [hsplit, hg1, ← hrad_succ.tsum_mul_left (|gegenbauerEval d (k + 1) 1|),
      hG1k_prod, hG1k_j.tsum_eq_zero_add, hG1k_0, zero_add]
    have hs_lhs : Summable (fun j : ℕ ↦
        |gegenbauerEval d (k + 1) 1| * |radialGegenbauerTerm K d (k + 1) (j + 1) ‖u‖ ‖v‖|) :=
      hrad_succ.mul_left _
    refine hs_lhs.tsum_le_tsum (fun j ↦ ?_) (hG1k_j.comp_injective Nat.succ_injective)
    have hj1 : 1 ≤ j + 1 := by omega
    have hfin : ∑' n : ℕ, |reindexedAtom K d ‖u‖ ‖v‖ 1 (k + 1) (j + 1) n| =
        ∑ n ∈ Finset.Icc 1 (j + 1), |reindexedAtom K d ‖u‖ ‖v‖ 1 (k + 1) (j + 1) n| := by
      refine tsum_eq_sum fun n hn ↦ ?_
      rw [Finset.mem_Icc, not_and] at hn
      rw [reindexedAtom_of_not (by omega), abs_zero]
    rw [hfin, ← abs_mul, ← sum_n_reindexedAtom_eq hj1 hr.ne']
    exact Finset.abs_sum_le_sum_abs _ _
  have htail_eq : ∀ k : ℕ,
      (gegenbauerEval d k cosGamma * radialGegenbauerSeries K d k ‖u‖ ‖v‖) -
        (if k ≤ p then gegenbauerEval d k cosGamma * radialGegenbauerPartial K d p k ‖u‖ ‖v‖
          else 0) =
      gegenbauerEval d k cosGamma *
        ∑' m : ℕ, radialGegenbauerTerm K d k (max (p + 1) k + m) ‖u‖ ‖v‖ := by
    intro k
    have hs_k : Summable (fun j : ℕ ↦ radialGegenbauerTerm K d k j ‖u‖ ‖v‖) :=
      Summable.of_norm ((hrad k).congr fun _ ↦ (Real.norm_eq_abs _).symm)
    have hser : radialGegenbauerSeries K d k ‖u‖ ‖v‖ =
        ∑' j : ℕ, radialGegenbauerTerm K d k j ‖u‖ ‖v‖ := by
      rw [radialGegenbauerSeries_def, ← hs_k.sum_add_tsum_nat_add k]
      have h0 : ∑ j ∈ Finset.range k, radialGegenbauerTerm K d k j ‖u‖ ‖v‖ = 0 :=
        Finset.sum_eq_zero fun j hj ↦ radialGegenbauerTerm_of_gt (Finset.mem_range.mp hj) ‖u‖ ‖v‖
      rw [h0, zero_add]
      exact tsum_congr fun n ↦ by simp [Nat.add_comm]
    split_ifs with hkp
    · have hmax : max (p + 1) k = p + 1 := by omega
      rw [hmax, hser, ← hs_k.sum_add_tsum_nat_add (p + 1)]
      have hpart_range : radialGegenbauerPartial K d p k ‖u‖ ‖v‖ =
          ∑ j ∈ Finset.range (p + 1), radialGegenbauerTerm K d k j ‖u‖ ‖v‖ := by
        rw [radialGegenbauerPartial_def]
        have hsub : Finset.Icc k p = (Finset.range (p + 1)).filter (fun j ↦ k ≤ j) := by
          ext j; simp only [Finset.mem_Icc, Finset.mem_filter, Finset.mem_range]; omega
        rw [hsub, Finset.sum_filter]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hkj : k ≤ j
        · simp [hkj]
        · simp only [hkj, ↓reduceIte]
          exact (radialGegenbauerTerm_of_gt (Nat.lt_of_not_ge hkj) ‖u‖ ‖v‖).symm
      rw [hpart_range, mul_add]
      have hshift :
          (∑' i : ℕ, radialGegenbauerTerm K d k (i + (p + 1)) ‖u‖ ‖v‖) =
          ∑' m : ℕ, radialGegenbauerTerm K d k (p + 1 + m) ‖u‖ ‖v‖ :=
        tsum_congr fun m ↦ by rw [Nat.add_comm]
      rw [hshift]
      ring
    · have hmax : max (p + 1) k = k := by omega
      rw [hmax, sub_zero, radialGegenbauerSeries_def]
  have htrunc_sum :
      fktTruncatedKernel K (by omega) p u v =
        ∑ k ∈ Finset.range (p + 1),
          (if k ≤ p then gegenbauerEval d k cosGamma * radialGegenbauerPartial K d p k ‖u‖ ‖v‖
            else 0) := by
    rw [fktTruncatedKernel_eq_gegenbauer K hd p u v hv]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_le : k ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    dsimp only [cosGamma]
    by_cases hu0 : ‖u‖ = 0
    · simp [hu0, hk_le]
    · simp [hu0, hk_le]
  have htrunc_fin :
      Summable (fun k : ℕ ↦
        if k ≤ p then gegenbauerEval d k cosGamma * radialGegenbauerPartial K d p k ‖u‖ ‖v‖
        else 0) := by
    refine summable_of_ne_finset_zero (s := Finset.range (p + 1)) fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    exact ite_eq_right (by omega)
  have htrunc_tsum :
      fktTruncatedKernel K (by omega) p u v =
        ∑' k : ℕ,
          (if k ≤ p then gegenbauerEval d k cosGamma * radialGegenbauerPartial K d p k ‖u‖ ‖v‖
            else 0) := by
    have hts :
        (∑' k : ℕ,
          if k ≤ p then gegenbauerEval d k cosGamma * radialGegenbauerPartial K d p k ‖u‖ ‖v‖
          else 0) =
        ∑ k ∈ Finset.range (p + 1),
          if k ≤ p then gegenbauerEval d k cosGamma * radialGegenbauerPartial K d p k ‖u‖ ‖v‖
          else 0 :=
      tsum_eq_sum (s := Finset.range (p + 1)) fun k hk ↦ by
        rw [Finset.mem_range] at hk
        exact ite_eq_right (by omega)
    rw [htrunc_sum, hts]
  have hdiff_eq :
      K ‖u - v‖ - fktTruncatedKernel K (by omega) p u v =
        ∑' k : ℕ, gegenbauerEval d k cosGamma *
          ∑' m : ℕ, radialGegenbauerTerm K d k (max (p + 1) k + m) ‖u‖ ‖v‖ := by
    rw [← hKval, heq_geg, htrunc_tsum, ← hsum_geg.tsum_sub htrunc_fin]
    exact tsum_congr htail_eq
  have hbound_summable : Summable (fun k : ℕ ↦ ((k + d - 3).choose k : ℝ) *
      |∑' m : ℕ, radialGegenbauerTerm K d k (max (p + 1) k + m) ‖u‖ ‖v‖|) := by
    refine Summable.of_nonneg_of_le
      (fun _ ↦ mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _)) (fun k ↦ ?_) htail_maj
    gcongr
    have hs_tail : Summable (fun m : ℕ ↦
        |radialGegenbauerTerm K d k (max (p + 1) k + m) ‖u‖ ‖v‖|) :=
      (hrad k).comp_injective (fun a b h ↦ by omega)
    have hs_tail_norm : Summable (fun m : ℕ ↦
        ‖radialGegenbauerTerm K d k (max (p + 1) k + m) ‖u‖ ‖v‖‖) :=
      hs_tail.congr fun m ↦ (Real.norm_eq_abs _).symm
    calc |∑' m : ℕ, radialGegenbauerTerm K d k (max (p + 1) k + m) ‖u‖ ‖v‖|
        = ‖∑' m : ℕ, radialGegenbauerTerm K d k (max (p + 1) k + m) ‖u‖ ‖v‖‖ :=
          (Real.norm_eq_abs _).symm
      _ ≤ ∑' m : ℕ, ‖radialGegenbauerTerm K d k (max (p + 1) k + m) ‖u‖ ‖v‖‖ :=
          norm_tsum_le_tsum_norm hs_tail_norm
      _ = ∑' m : ℕ, |radialGegenbauerTerm K d k (max (p + 1) k + m) ‖u‖ ‖v‖| := by
          refine tsum_congr fun m ↦ Real.norm_eq_abs _
      _ ≤ ∑' j : ℕ, |radialGegenbauerTerm K d k j ‖u‖ ‖v‖| := by
          exact hs_tail.tsum_le_tsum_of_inj (fun m ↦ max (p + 1) k + m)
            (fun a b h ↦ by simp only [Nat.add_left_cancel_iff] at h; exact h)
            (fun _ _ ↦ abs_nonneg _) (fun _ ↦ le_rfl) (hrad k)
  refine ⟨hbound_summable, ?_⟩
  rw [hdiff_eq]
  have hnorm_term_summable : Summable (fun k : ℕ ↦
      |gegenbauerEval d k cosGamma *
        ∑' m : ℕ, radialGegenbauerTerm K d k (max (p + 1) k + m) ‖u‖ ‖v‖|) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun k ↦ ?_) hbound_summable
    rw [abs_mul]
    gcongr
    exact abs_gegenbauerEval_le_choose hd k hx
  have hnorm_term_summable' : Summable (fun k : ℕ ↦
      ‖gegenbauerEval d k cosGamma *
        ∑' m : ℕ, radialGegenbauerTerm K d k (max (p + 1) k + m) ‖u‖ ‖v‖‖) :=
    hnorm_term_summable.congr fun k ↦ (Real.norm_eq_abs _).symm
  calc |∑' k : ℕ, gegenbauerEval d k cosGamma *
          ∑' m : ℕ, radialGegenbauerTerm K d k (max (p + 1) k + m) ‖u‖ ‖v‖|
      = ‖∑' k : ℕ, gegenbauerEval d k cosGamma *
          ∑' m : ℕ, radialGegenbauerTerm K d k (max (p + 1) k + m) ‖u‖ ‖v‖‖ :=
        (Real.norm_eq_abs _).symm
    _ ≤ ∑' k : ℕ, ‖gegenbauerEval d k cosGamma *
          ∑' m : ℕ, radialGegenbauerTerm K d k (max (p + 1) k + m) ‖u‖ ‖v‖‖ :=
        norm_tsum_le_tsum_norm hnorm_term_summable'
    _ = ∑' k : ℕ, |gegenbauerEval d k cosGamma *
          ∑' m : ℕ, radialGegenbauerTerm K d k (max (p + 1) k + m) ‖u‖ ‖v‖| :=
        tsum_congr fun k ↦ Real.norm_eq_abs _
    _ ≤ ∑' k : ℕ, ((k + d - 3).choose k : ℝ) *
          |∑' m : ℕ, radialGegenbauerTerm K d k (max (p + 1) k + m) ‖u‖ ‖v‖| := by
        refine hnorm_term_summable.tsum_le_tsum (fun k ↦ ?_) hbound_summable
        rw [abs_mul]
        gcongr
        exact abs_gegenbauerEval_le_choose hd k hx

end InfiniteSeriesAndMainTheorem

end Papers.arxiv_2106_04487
