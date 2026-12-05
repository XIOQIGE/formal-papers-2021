module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akim Adekpedjou, Aladji Babacar Niang,
   Chérif Mamadou Moctar Traoré, Gane samb Lo, "Central limit theorems for associated possibly
   moving partial sums and application to the non-stationary invariance principle",
   arXiv:2108.10906 (v1), https://arxiv.org/abs/2108.10906. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Independence.IIDSample
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Papers.arxiv_2108_10906.Defs

import Mathlib.Probability.CentralLimitTheorem
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Counterexamples to Unregrouped Associated Lindeberg Necessity and Unanchored Variance Profiles

Concrete probability-space counterexamples under standard Lean axioms showing that two assertions
in `arXiv:2108.10906v1` require sharpening even when every standing and local regularity hypothesis
of the paper is satisfied on genuine infinite-product probability spaces:

1. **Failure of necessity for the scaled unregrouped associated Lindeberg condition**: on
   `Ω = ℕ → ℕ` equipped with the countable product of a symmetric discrete `L²` probability measure
   with polynomial tail `q_k = 18 / ((k + 1)(k + 2)(k + 3)(k + 4))`, the coordinate sequence is
   mutually independent (hence positively associated), identically distributed, centered, and
   square-integrable with positive variance; along zero shift `p(n) = 0` and quartic integer block
   length `l(n) = max 1 ⌊√⌊√n⌋⌋`, it satisfies `IsBlockDecomp`, `CondH0`, `CondHa`, `CondHab`,
   `CondHb`, uniform unregrouped variance negligibility `simpleVarBound → 0`, and Gaussian weak
   convergence `movingSum / movingStdDev →ᵈ N(0, 1)`, yet
   `simpleAssocLindebergRatio X P 0 l (1 / (2 l(n))) n → +∞`.
2. **Failure of finite-dimensional Wiener convergence under unanchored strictly positive
   two-interval variance profiles**: on `Ω = ℕ → ℝ` equipped with the countable product of the unit
   Rademacher law, `X_k(ω) = ω_k` is centered, `L²`, independent (hence positively associated), and
   satisfies `IsWindowBlockDecomp`, `CondH0`, `CondHa`, `CondHab`, `CondHb`, and
   `IsRegroupedLindeberg` on every window `[⌊ns⌋₊ + 1, ⌊nt⌋₊]` (`0 ≤ s < t ≤ 1`) as well as full
   moving Lindeberg regularity, while `a(t) = 0` for `t ≤ 0` and `a(t) = t + 1` for `t > 0` is
   measurable, monotone, anchored at `a(0) = 0`, and satisfies `HasLiteralTwoIntervalVarProfile`,
   yet `partialSumProcess X P` converges at `t = 1` to `N(0, 1)` rather than `N(0, a(1)) = N(0, 2)`.

## Main declarations

* `Papers.arxiv_2108_10906.quarticBlockLen`: integer quartic-root block schedule
  `max 1 (Nat.sqrt (Nat.sqrt d))`.
* `Papers.arxiv_2108_10906.heavyTailPairWeight`, `Papers.arxiv_2108_10906.heavyTailPMF`,
  `Papers.arxiv_2108_10906.heavyTailMarginal`, `Papers.arxiv_2108_10906.heavyTailVal`,
  `Papers.arxiv_2108_10906.heavyTailSampleMeasure`, `Papers.arxiv_2108_10906.heavyTailSeq`:
  symmetric heavy-tail `L²` infinite-product process.
* `Papers.arxiv_2108_10906.tendstoInDistribution_heavyTailSeq`,
  `Papers.arxiv_2108_10906.tendsto_simpleAssocLindebergRatio_heavyTailSeq_atTop`,
  `Papers.arxiv_2108_10906.not_forall_tendsto_simpleAssocLindebergRatio_heavyTailSeq`,
  `Papers.arxiv_2108_10906.exists_counterexample_simpleAssocLindeberg_converse`: Gaussian central
  limit convergence together with divergence of `simpleAssocLindebergRatio` at `ε / (2 l(n))`.
* `Papers.arxiv_2108_10906.rademacherSampleMeasure`, `Papers.arxiv_2108_10906.rademacherSeq`,
  `Papers.arxiv_2108_10906.unanchoredLinearProfile`: Rademacher infinite-product process and
  positive-time jump profile `a(t) = if t ≤ 0 then 0 else t + 1`.
* `Papers.arxiv_2108_10906.hasLiteralTwoIntervalVarProfile_rademacherSeq`,
  `Papers.arxiv_2108_10906.not_hasTwoIntervalVarProfile_rademacherSeq`,
  `Papers.arxiv_2108_10906.not_tendstoFDDTimeChangedWiener_rademacherSeq`,
  `Papers.arxiv_2108_10906.exists_counterexample_literalTwoIntervalVarProfile_invariance`:
  compliance with literal strictly positive two-interval variance convergence and all
  block/Lindeberg hypotheses alongside refutation of `TendstoFDDTimeChangedWiener`.

## Source correspondence

* `main.tex` (`arXiv:2108.10906v1`):
  * `` (part (2)), ``, ``,
    ``: `exists_counterexample_simpleAssocLindeberg_converse`.
  * `` (`(H1-NSA)`), ``:
    `exists_counterexample_literalTwoIntervalVarProfile_invariance`.

## Formalization Notes

* In `` (part (2)) of `arXiv:2108.10906v1`, the unregrouped condition
  `L'_n(ε / (2 ℓ(n))) → 0` is stated as necessary and sufficient for `S'_n / s'_n →ᵈ N(0, 1)`,
  whereas Section 4 (``) proves only sufficiency; necessity fails on
  `heavyTailSeq` (`exists_counterexample_simpleAssocLindeberg_converse`).
* In Section 3.4 (`(H1-NSA)`) and `` of `arXiv:2108.10906v1`, restricting
  two-interval variance convergence to `0 < s₁` leaves jumps at `0+` invisible even when `a(0) = 0`
  and `a` is monotone and measurable; finite-dimensional Wiener convergence fails on
  `rademacherSeq` with `unanchoredLinearProfile`
  (`exists_counterexample_literalTwoIntervalVarProfile_invariance`).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2108_10906

/-! ### 1. Quartic integer block schedules and constant-variance independent windows -/

/-- Integer quartic-root block length `max 1 ⌊√⌊√d⌋⌋` associated with a window size `d : ℕ`. -/
def quarticBlockLen (d : ℕ) : ℕ := max 1 (Nat.sqrt (Nat.sqrt d))

/-- Definitional expansion of `quarticBlockLen`. -/
theorem quarticBlockLen_def (d : ℕ) : quarticBlockLen d = max 1 (Nat.sqrt (Nat.sqrt d)) := by rfl

/-- At window size `0`, `quarticBlockLen 0 = 1`. -/
@[simp, grind =] theorem quarticBlockLen_zero : quarticBlockLen 0 = 1 := by simp [quarticBlockLen]

/-- `quarticBlockLen d` is strictly positive for every `d : ℕ`. -/
theorem quarticBlockLen_pos (d : ℕ) : 0 < quarticBlockLen d := by rw [quarticBlockLen_def]; omega

/-- `quarticBlockLen d` is at least `1` for every `d : ℕ`. -/
theorem one_le_quarticBlockLen (d : ℕ) : 1 ≤ quarticBlockLen d := quarticBlockLen_pos d

section QuarticBlockHelpers

private lemma succ_injective : Function.Injective (fun k : ℕ ↦ k + 1) := fun _ _ h ↦ Nat.succ.inj h

private lemma one_le_of_mem_Ioc' {q m k : ℕ} (hk : k ∈ Finset.Ioc q (q + m)) : 1 ≤ k := by
  simp only [Finset.mem_Ioc] at hk; omega

private lemma quarticBlockLen_eq_sqrt_sqrt {d : ℕ} (hd : 1 ≤ d) :
    quarticBlockLen d = Nat.sqrt (Nat.sqrt d) := by
  have h1 : 1 ≤ Nat.sqrt d := Nat.le_sqrt.mpr (by simpa using hd)
  have h2 : 1 ≤ Nat.sqrt (Nat.sqrt d) := Nat.le_sqrt.mpr (by simpa using h1)
  rw [quarticBlockLen_def, max_eq_right h2]

private lemma sq_quarticBlockLen_le_sqrt {d : ℕ} (hd : 1 ≤ d) :
    quarticBlockLen d ^ 2 ≤ Nat.sqrt d := by
  rw [quarticBlockLen_eq_sqrt_sqrt hd, sq]; exact Nat.sqrt_le (Nat.sqrt d)

private lemma quarticBlockLen_le_sqrt {d : ℕ} (hd : 1 ≤ d) :
    quarticBlockLen d ≤ Nat.sqrt d := by
  rw [quarticBlockLen_eq_sqrt_sqrt hd]; exact Nat.sqrt_le_self (Nat.sqrt d)

private lemma pow_four_quarticBlockLen_le {d : ℕ} (hd : 1 ≤ d) :
    quarticBlockLen d ^ 4 ≤ d := by
  have hsq := sq_quarticBlockLen_le_sqrt hd
  calc quarticBlockLen d ^ 4 = (quarticBlockLen d ^ 2) * (quarticBlockLen d ^ 2) := by ring
    _ ≤ Nat.sqrt d * Nat.sqrt d := Nat.mul_le_mul hsq hsq
    _ ≤ d := Nat.sqrt_le d

private lemma cube_quarticBlockLen_le_div {d : ℕ} (hd : 1 ≤ d) :
    quarticBlockLen d ^ 3 ≤ d / quarticBlockLen d := by
  rw [Nat.le_div_iff_mul_le (quarticBlockLen_pos d)]
  simpa [pow_succ] using pow_four_quarticBlockLen_le hd

private lemma le_sixteen_mul_pow_four_quarticBlockLen (d : ℕ) :
    d ≤ 16 * quarticBlockLen d ^ 4 := by
  have hql : Nat.sqrt (Nat.sqrt d) ≤ quarticBlockLen d := le_max_right 1 (Nat.sqrt (Nat.sqrt d))
  have hl1 : 1 ≤ quarticBlockLen d := one_le_quarticBlockLen d
  have hs1 : Nat.sqrt d + 1 ≤ (Nat.sqrt (Nat.sqrt d) + 1) ^ 2 := by
    have h := Nat.lt_succ_sqrt (Nat.sqrt d); nlinarith
  have hs2 : (Nat.sqrt (Nat.sqrt d) + 1) ^ 2 ≤ (2 * quarticBlockLen d) ^ 2 :=
    Nat.pow_le_pow_left (by omega) 2
  have hs3 : Nat.sqrt d + 1 ≤ 4 * quarticBlockLen d ^ 2 :=
    (hs1.trans hs2).trans_eq (by ring)
  have hd1 : d ≤ (Nat.sqrt d + 1) ^ 2 := by have h := Nat.lt_succ_sqrt d; nlinarith
  exact (hd1.trans (Nat.pow_le_pow_left hs3 2)).trans_eq (by ring)

private lemma sqrt_natCast_le_four_mul_sq_quarticBlockLen (d : ℕ) :
    √(d : ℝ) ≤ 4 * (quarticBlockLen d : ℝ) ^ 2 := by
  have hd : (d : ℝ) ≤ (4 * (quarticBlockLen d : ℝ) ^ 2) ^ 2 := by
    have hnat : (d : ℝ) ≤ ((16 * quarticBlockLen d ^ 4 : ℕ) : ℝ) :=
      Nat.cast_le.mpr (le_sixteen_mul_pow_four_quarticBlockLen d)
    push_cast at hnat
    linarith [show (16 : ℝ) * (quarticBlockLen d : ℝ) ^ 4 =
      (4 * (quarticBlockLen d : ℝ) ^ 2) ^ 2 by ring]
  exact (Real.sqrt_le_sqrt hd).trans_eq (Real.sqrt_sq (by positivity))

private lemma sq_quarticBlockLen_le_real_sqrt {d : ℕ} (hd : 1 ≤ d) :
    (quarticBlockLen d : ℝ) ^ 2 ≤ √(d : ℝ) := by
  have h4 : ((quarticBlockLen d : ℝ) ^ 2) ^ 2 ≤ (d : ℝ) := by
    have hnat : ((quarticBlockLen d ^ 4 : ℕ) : ℝ) ≤ (d : ℝ) :=
      Nat.cast_le.mpr (pow_four_quarticBlockLen_le hd)
    push_cast at hnat
    linarith [show ((quarticBlockLen d : ℝ) ^ 2) ^ 2 = (quarticBlockLen d : ℝ) ^ 4 by ring]
  exact (Real.sqrt_sq (by positivity : 0 ≤ (quarticBlockLen d : ℝ) ^ 2)) ▸ Real.sqrt_le_sqrt h4

private lemma tendsto_quarticBlockLen_atTop {Δ : ℕ → ℕ} (hΔ : Tendsto Δ atTop atTop) :
    Tendsto (fun n ↦ quarticBlockLen (Δ n)) atTop atTop := by
  rw [tendsto_atTop_atTop]; intro K
  obtain ⟨N, hN⟩ := tendsto_atTop_atTop.mp hΔ (K ^ 4)
  refine ⟨N, fun n hn ↦ ?_⟩
  have h1 : K ^ 2 ≤ Nat.sqrt (Δ n) := Nat.le_sqrt.mpr (by have := hN n hn; nlinarith)
  have h2 : K ≤ Nat.sqrt (Nat.sqrt (Δ n)) := Nat.le_sqrt.mpr (by nlinarith)
  exact h2.trans (le_max_right 1 _)

private lemma tendsto_div_quarticBlockLen_atTop {Δ : ℕ → ℕ} (hΔ : Tendsto Δ atTop atTop) :
    Tendsto (fun n ↦ Δ n / quarticBlockLen (Δ n)) atTop atTop := by
  rw [tendsto_atTop_atTop]; intro K
  obtain ⟨N, hN⟩ := tendsto_atTop_atTop.mp hΔ ((K + 1) ^ 2)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hbound : (K + 1) ^ 2 ≤ Δ n := hN n hn
  have hd1 : 1 ≤ Δ n := (Nat.one_le_pow 2 (K + 1) (Nat.succ_pos K)).trans hbound
  have hKs : K + 1 ≤ Nat.sqrt (Δ n) := Nat.le_sqrt.mpr (by nlinarith)
  have hls : quarticBlockLen (Δ n) ≤ Nat.sqrt (Δ n) := quarticBlockLen_le_sqrt hd1
  have hdiv : Δ n =
      (Δ n / quarticBlockLen (Δ n)) * quarticBlockLen (Δ n) + Δ n % quarticBlockLen (Δ n) := by
    rw [mul_comm]; exact (Nat.div_add_mod (Δ n) (quarticBlockLen (Δ n))).symm
  have hmod : Δ n % quarticBlockLen (Δ n) < quarticBlockLen (Δ n) :=
    Nat.mod_lt (Δ n) (quarticBlockLen_pos (Δ n))
  have hlt1 : Δ n < (Δ n / quarticBlockLen (Δ n) + 1) * quarticBlockLen (Δ n) := by
    rw [Nat.add_mul, one_mul]; omega
  have hlt2 : Nat.sqrt (Δ n) * Nat.sqrt (Δ n) <
      (Δ n / quarticBlockLen (Δ n) + 1) * Nat.sqrt (Δ n) :=
    (Nat.sqrt_le (Δ n)).trans_lt (hlt1.trans_le (Nat.mul_le_mul_left _ hls))
  have hs_lt : Nat.sqrt (Δ n) < Δ n / quarticBlockLen (Δ n) + 1 :=
    Nat.lt_of_mul_lt_mul_right hlt2
  omega

private lemma tendsto_sq_quarticBlockLen_div_zero {Δ : ℕ → ℕ} (hΔ : Tendsto Δ atTop atTop) :
    Tendsto (fun n ↦ (quarticBlockLen (Δ n) : ℝ) ^ 2 / (Δ n : ℝ)) atTop (𝓝 0) := by
  have hsqrt_inv : Tendsto (fun n ↦ (√(Δ n : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp
      (tendsto_natCast_atTop_atTop.comp hΔ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsqrt_inv
    (Eventually.of_forall fun n ↦ by positivity) ?_
  filter_upwards [hΔ (Ici_mem_atTop 1)] with n hn
  have hn1 : 1 ≤ Δ n := hn
  have hd_pos : 0 < (Δ n : ℝ) := Nat.cast_pos.mpr hn1
  have hne : √(Δ n : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr hd_pos
  calc (quarticBlockLen (Δ n) : ℝ) ^ 2 / (Δ n : ℝ)
      ≤ √(Δ n : ℝ) / (Δ n : ℝ) :=
        div_le_div_of_nonneg_right (sq_quarticBlockLen_le_real_sqrt hn1) hd_pos.le
    _ = (√(Δ n : ℝ))⁻¹ := by
        rw [div_eq_iff hd_pos.ne', inv_mul_eq_div, eq_div_iff hne, Real.mul_self_sqrt hd_pos.le]

private lemma tendsto_quarticBlockLen_div_zero {Δ : ℕ → ℕ} (hΔ : Tendsto Δ atTop atTop) :
    Tendsto (fun n ↦ (quarticBlockLen (Δ n) : ℝ) / (Δ n : ℝ)) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_sq_quarticBlockLen_div_zero hΔ) (Eventually.of_forall fun _ ↦ by positivity)
    (Eventually.of_forall fun n ↦ div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg (Δ n)))
  have h1 : (1 : ℝ) ≤ (quarticBlockLen (Δ n) : ℝ) :=
    Nat.one_le_cast.mpr (one_le_quarticBlockLen (Δ n))
  nlinarith

private lemma isWindowBlockDecomp_quarticBlockLen {Δ : ℕ → ℕ} (hΔ : Tendsto Δ atTop atTop) :
    IsWindowBlockDecomp Δ (fun n ↦ quarticBlockLen (Δ n))
      (fun n ↦ Δ n / quarticBlockLen (Δ n)) (fun n ↦ Δ n % quarticBlockLen (Δ n)) := by
  rw [isWindowBlockDecomp_iff]
  refine ⟨Eventually.of_forall fun n ↦ ⟨?_, Nat.mod_lt _ (quarticBlockLen_pos _)⟩,
    tendsto_div_quarticBlockLen_atTop hΔ, tendsto_quarticBlockLen_div_zero hΔ⟩
  rw [mul_comm]; exact (Nat.div_add_mod (Δ n) (quarticBlockLen (Δ n))).symm

private lemma isBlockDecomp_quarticBlockLen :
    IsBlockDecomp quarticBlockLen (fun n ↦ n / quarticBlockLen n) (fun n ↦ n % quarticBlockLen n) :=
  isBlockDecomp_iff.mpr ⟨fun n _ ↦ ⟨by rw [mul_comm]; exact (Nat.div_add_mod n _).symm,
    Nat.mod_lt n (quarticBlockLen_pos n)⟩,
    tendsto_div_quarticBlockLen_atTop tendsto_id, tendsto_quarticBlockLen_div_zero tendsto_id⟩

end QuarticBlockHelpers

section ConstVarianceIndepHelpers

variable {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]

private lemma shiftedVar_eq_mul_of_const (hcent : IsCenteredSeq X P) (hL2 : IsL2Seq X P)
    (hind : IsIndepSeq X P) {v : ℝ} (hv : ∀ k, 1 ≤ k → termSecondMoment X P k = v) (q m : ℕ) :
    shiftedVar X P q m = (m : ℝ) * v := by
  rw [shiftedVar_eq_sum_termSecondMoment hcent hL2 hind q m,
    Finset.sum_congr rfl fun k hk ↦ hv k (one_le_of_mem_Ioc' hk),
    Finset.sum_const, Nat.card_Ioc, Nat.add_sub_cancel_left, nsmul_eq_mul]

private lemma partialVar_eq_mul_of_const (hcent : IsCenteredSeq X P) (hL2 : IsL2Seq X P)
    (hind : IsIndepSeq X P) {v : ℝ} (hv : ∀ k, 1 ≤ k → termSecondMoment X P k = v) (n : ℕ) :
    partialVar X P n = (n : ℝ) * v := by
  rw [partialVar_eq_shiftedVar_zero, shiftedVar_eq_mul_of_const hcent hL2 hind hv]

private lemma movingVar_eq_mul_of_const (hcent : IsCenteredSeq X P) (hL2 : IsL2Seq X P)
    (hind : IsIndepSeq X P) {v : ℝ} (hv : ∀ k, 1 ≤ k → termSecondMoment X P k = v)
    (p : ℕ → ℕ) (n : ℕ) : movingVar X P p n = (n : ℝ) * v := by
  rw [movingVar_eq_shiftedVar, shiftedVar_eq_mul_of_const hcent hL2 hind hv]

private lemma regroupedBlockVar_eq_mul_of_const (hcent : IsCenteredSeq X P) (hL2 : IsL2Seq X P)
    (hind : IsIndepSeq X P) {v : ℝ} (hv : ∀ k, 1 ≤ k → termSecondMoment X P k = v) (q l j : ℕ) :
    regroupedBlockVar X P q l j = (l : ℝ) * v := by
  rw [regroupedBlockVar_eq_shiftedVar, shiftedVar_eq_mul_of_const hcent hL2 hind hv]

private lemma regroupedTotalVar_eq_mul_of_const (hcent : IsCenteredSeq X P) (hL2 : IsL2Seq X P)
    (hind : IsIndepSeq X P) {v : ℝ} (hv : ∀ k, 1 ≤ k → termSecondMoment X P k = v) (q l m : ℕ) :
    regroupedTotalVar X P q l m = ((m * l : ℕ) : ℝ) * v := by
  rw [regroupedTotalVar_def]
  simp_rw [regroupedBlockVar_eq_mul_of_const hcent hL2 hind hv]
  rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel_right, nsmul_eq_mul]
  push_cast; ring

private lemma condH0_quarticBlockLen_of_const (hcent : IsCenteredSeq X P) (hL2 : IsL2Seq X P)
    (hind : IsIndepSeq X P) {v : ℝ} (hv_pos : 0 < v)
    (hv : ∀ k, 1 ≤ k → termSecondMoment X P k = v) (q : ℕ → ℕ) {Δ : ℕ → ℕ}
    (hΔ : Tendsto Δ atTop atTop) :
    CondH0 X P q Δ (fun n ↦ quarticBlockLen (Δ n)) := by
  rw [condH0_iff]
  have h0 : Tendsto (fun n ↦ v⁻¹ * ((quarticBlockLen (Δ n) : ℝ) / (Δ n : ℝ))) atTop (𝓝 0) := by
    simpa using (tendsto_quarticBlockLen_div_zero hΔ).const_mul v⁻¹
  refine h0.congr fun n ↦ ?_
  rw [shiftedVar_eq_mul_of_const hcent hL2 hind hv]
  field_simp [hv_pos.ne']

private lemma condHab_quarticBlockLen_of_const (hcent : IsCenteredSeq X P) (hL2 : IsL2Seq X P)
    (hind : IsIndepSeq X P) {v : ℝ} (hv_pos : 0 < v)
    (hv : ∀ k, 1 ≤ k → termSecondMoment X P k = v) (q : ℕ → ℕ) {Δ : ℕ → ℕ}
    (hΔ : Tendsto Δ atTop atTop) :
    CondHab X P q Δ (fun n ↦ quarticBlockLen (Δ n)) (fun n ↦ Δ n / quarticBlockLen (Δ n)) := by
  rw [condHab_iff]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_quarticBlockLen_div_zero hΔ)
    (Eventually.of_forall fun n ↦ div_nonneg (shiftedVar_nonneg _ _ _ _)
      (shiftedVar_nonneg _ _ _ _)) ?_
  filter_upwards [hΔ (Ici_mem_atTop 1)] with n _
  have hdiv : Δ n - (Δ n / quarticBlockLen (Δ n)) * quarticBlockLen (Δ n) =
      Δ n % quarticBlockLen (Δ n) := by
    have h := Nat.div_add_mod (Δ n) (quarticBlockLen (Δ n)); rw [mul_comm] at h; omega
  have hmod : ((Δ n % quarticBlockLen (Δ n) : ℕ) : ℝ) ≤ (quarticBlockLen (Δ n) : ℝ) :=
    Nat.cast_le.mpr (Nat.mod_lt (Δ n) (quarticBlockLen_pos (Δ n))).le
  rw [shiftedVar_eq_mul_of_const hcent hL2 hind hv, shiftedVar_eq_mul_of_const hcent hL2 hind hv,
    hdiv, mul_div_mul_right _ _ hv_pos.ne']
  exact div_le_div_of_nonneg_right hmod (Nat.cast_nonneg (Δ n))

private lemma condHa_quarticBlockLen_of_const (hcent : IsCenteredSeq X P) (hL2 : IsL2Seq X P)
    (hind : IsIndepSeq X P) {v : ℝ} (hv_pos : 0 < v)
    (hv : ∀ k, 1 ≤ k → termSecondMoment X P k = v) (q : ℕ → ℕ) {Δ : ℕ → ℕ}
    (hΔ : Tendsto Δ atTop atTop) :
    CondHa X P q Δ (fun n ↦ quarticBlockLen (Δ n)) (fun n ↦ Δ n / quarticBlockLen (Δ n)) := by
  rw [condHa_iff_tendsto_regroupedTotalVar_div
    (Eventually.of_forall fun n ↦ quarticBlockLen_pos (Δ n))]
  have hrem : Tendsto (fun n ↦ ((Δ n % quarticBlockLen (Δ n) : ℕ) : ℝ) / (Δ n : ℝ))
      atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_quarticBlockLen_div_zero hΔ) (Eventually.of_forall fun _ ↦ by positivity)
      (Eventually.of_forall fun n ↦ div_le_div_of_nonneg_right
        (Nat.cast_le.mpr (Nat.mod_lt _ (quarticBlockLen_pos _)).le) (Nat.cast_nonneg _))
  have hsub : Tendsto (fun n ↦ (1 : ℝ) - ((Δ n % quarticBlockLen (Δ n) : ℕ) : ℝ) / (Δ n : ℝ))
      atTop (𝓝 1) := by simpa using tendsto_const_nhds.sub hrem
  refine hsub.congr' ?_
  filter_upwards [hΔ (Ici_mem_atTop 1)] with n hn
  have hn1 : 1 ≤ Δ n := hn
  have hd_ne : (Δ n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hml : ((Δ n / quarticBlockLen (Δ n) * quarticBlockLen (Δ n) : ℕ) : ℝ) =
      (Δ n : ℝ) - ((Δ n % quarticBlockLen (Δ n) : ℕ) : ℝ) := by
    have h := Nat.div_add_mod (Δ n) (quarticBlockLen (Δ n)); rw [mul_comm] at h
    have hcast : ((Δ n / quarticBlockLen (Δ n) * quarticBlockLen (Δ n) : ℕ) : ℝ) +
        ((Δ n % quarticBlockLen (Δ n) : ℕ) : ℝ) = (Δ n : ℝ) := by exact_mod_cast h
    linarith
  rw [regroupedTotalVar_eq_mul_of_const hcent hL2 hind hv,
    shiftedVar_eq_mul_of_const hcent hL2 hind hv, mul_div_mul_right _ _ hv_pos.ne', hml, sub_div,
    div_self hd_ne]

private lemma condHb_quarticBlockLen_of_const (hcent : IsCenteredSeq X P) (hL2 : IsL2Seq X P)
    (hind : IsIndepSeq X P) {v : ℝ} (hv_pos : 0 < v)
    (hv : ∀ k, 1 ≤ k → termSecondMoment X P k = v) (q : ℕ → ℕ) {Δ : ℕ → ℕ}
    (hΔ : Tendsto Δ atTop atTop) :
    CondHb X P q Δ (fun n ↦ quarticBlockLen (Δ n)) (fun n ↦ Δ n / quarticBlockLen (Δ n)) := by
  rw [condHb_iff_fold_regroupedBlockVar (Eventually.of_forall fun n ↦ quarticBlockLen_pos (Δ n))]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_quarticBlockLen_div_zero hΔ)
    (Eventually.of_forall fun n ↦ fold_max_zero_nonneg _ _) ?_
  filter_upwards [hΔ (Ici_mem_atTop 1)] with n _
  refine fold_max_zero_le _ (by positivity) fun j _ ↦ ?_
  rw [regroupedBlockVar_eq_mul_of_const hcent hL2 hind hv,
    shiftedVar_eq_mul_of_const hcent hL2 hind hv, mul_div_mul_right _ _ hv_pos.ne']

private lemma tendsto_simpleVarBound_quarticBlockLen_of_const (hcent : IsCenteredSeq X P)
    (hL2 : IsL2Seq X P) (hind : IsIndepSeq X P) {v : ℝ} (hv_pos : 0 < v)
    (hv : ∀ k, 1 ≤ k → termSecondMoment X P k = v) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (simpleVarBound X P (fun _ ↦ 0) quarticBlockLen ε) atTop (𝓝 0) := by
  have hlim : Tendsto (fun n ↦ (ε ^ 2)⁻¹ * ((quarticBlockLen n : ℝ) ^ 2 / (n : ℝ)))
      atTop (𝓝 0) := by
    simpa using (tendsto_sq_quarticBlockLen_div_zero tendsto_id).const_mul (ε ^ 2)⁻¹
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun n ↦ by
      rw [simpleVarBound_def]
      exact mul_nonneg (div_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _)
        (movingVar_nonneg _ _ _ _))) (fold_max_zero_nonneg _ _)) ?_
  filter_upwards [eventually_ge_atTop 1] with n _
  rw [simpleVarBound_def, movingVar_eq_mul_of_const hcent hL2 hind hv]
  have hmax : (Finset.Ioc 0 (0 + n)).fold max 0 (termSecondMoment X P) ≤ v :=
    fold_max_zero_le _ hv_pos.le fun j hj ↦ (hv j (one_le_of_mem_Ioc' hj)).le
  calc ((quarticBlockLen n : ℝ) ^ 2 / (ε ^ 2 * ((n : ℝ) * v))) *
        (Finset.Ioc 0 (0 + n)).fold max 0 (termSecondMoment X P)
      ≤ ((quarticBlockLen n : ℝ) ^ 2 / (ε ^ 2 * ((n : ℝ) * v))) * v :=
        mul_le_mul_of_nonneg_left hmax (by positivity)
    _ = (ε ^ 2)⁻¹ * ((quarticBlockLen n : ℝ) ^ 2 / (n : ℝ)) := by
        field_simp [hv_pos.ne', hε.ne']

private lemma tendstoInDistribution_movingSum_zero_shift_of_iid {ν : Measure ℝ}
    (hIID : IsIIDSample X ν P) (hcent : IsCenteredSeq X P) (hL2 : IsL2Seq X P)
    {v : ℝ} (hv_pos : 0 < v) (hv : ∀ k, 1 ≤ k → termSecondMoment X P k = v)
    {Ω' : Type*} [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
    {Z : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) P') :
    TendstoInDistribution
      (fun n ω ↦ movingSum X (fun _ ↦ 0) n ω / movingStdDev X P (fun _ ↦ 0) n)
      atTop Z (fun _ ↦ P) P' := by
  have hind : IsIndepSeq X P := (hIID.comp_injective succ_injective).iIndepFun
  let U : ℕ → Ω → ℝ := fun i ω ↦ X (i + 1) ω / √v
  have hU0_mean : P[U 0] = 0 := by
    change ∫ ω, X 1 ω / √v ∂P = 0
    rw [integral_div, hcent.integral_eq_zero le_rfl, zero_div]
  have hU0_sq : P[U 0 ^ 2] = 1 := by
    change ∫ ω, (X 1 ω / √v) ^ 2 ∂P = 1
    simp_rw [div_pow, Real.sq_sqrt hv_pos.le]
    rw [integral_div, ← termSecondMoment_def, hv 1 le_rfl, div_self hv_pos.ne']
  have hU_indep : iIndepFun U P := hind.comp (fun _ x ↦ x / √v) fun _ ↦ measurable_div_const √v
  have hU_ident : ∀ i : ℕ, IdentDistrib (U i) (U 0) P P := fun i ↦
    (hIID.identDistrib (i + 1) 1).comp (measurable_div_const √v)
  have hclt := ProbabilityTheory.tendstoInDistribution_inv_sqrt_mul_sum hZ hU0_mean hU0_sq
    hU_indep hU_ident
  have hfn : (fun (n : ℕ) ω ↦ (√(n : ℝ))⁻¹ * ∑ i ∈ Finset.range n, U i ω) =
      fun n ω ↦ movingSum X (fun _ ↦ 0) n ω / movingStdDev X P (fun _ ↦ 0) n := by
    ext n ω; dsimp only [U]
    rw [← Finset.sum_div, movingSum_def, shiftedSum_eq_sum_Ico_succ, zero_add,
      Nat.Ico_zero_eq_range, movingStdDev_def, movingVar_eq_mul_of_const hcent hL2 hind hv,
      Real.sqrt_mul (Nat.cast_nonneg n), inv_mul_eq_div, div_div, mul_comm √v]
  rwa [hfn] at hclt

end ConstVarianceIndepHelpers

/-! ### 2. Counterexample 1: Symmetric heavy-tail `L²` process refuting unregrouped necessity -/

/-- Telescoping pair probability weight
`6 / ((k + 1)(k + 2)(k + 3)) - 6 / ((k + 2)(k + 3)(k + 4)) =
18 / ((k + 1)(k + 2)(k + 3)(k + 4))`. -/
def heavyTailPairWeight (k : ℕ) : ℝ :=
  6 / (((k : ℝ) + 1) * ((k : ℝ) + 2) * ((k : ℝ) + 3)) -
    6 / (((k : ℝ) + 2) * ((k : ℝ) + 3) * ((k : ℝ) + 4))

/-- Definitional expansion of `heavyTailPairWeight`. -/
theorem heavyTailPairWeight_def (k : ℕ) :
    heavyTailPairWeight k =
      6 / (((k : ℝ) + 1) * ((k : ℝ) + 2) * ((k : ℝ) + 3)) -
        6 / (((k : ℝ) + 2) * ((k : ℝ) + 3) * ((k : ℝ) + 4)) := by rfl

/-- Rational single-fraction form `18 / ((k + 1)(k + 2)(k + 3)(k + 4))` of `heavyTailPairWeight`. -/
theorem heavyTailPairWeight_eq_div (k : ℕ) :
    heavyTailPairWeight k =
      18 / (((k : ℝ) + 1) * ((k : ℝ) + 2) * ((k : ℝ) + 3) * ((k : ℝ) + 4)) := by
  rw [heavyTailPairWeight_def]
  have h1 : ((k : ℝ) + 1) ≠ 0 := by positivity
  have h2 : ((k : ℝ) + 2) ≠ 0 := by positivity
  have h3 : ((k : ℝ) + 3) ≠ 0 := by positivity
  have h4 : ((k : ℝ) + 4) ≠ 0 := by positivity
  field_simp [h1, h2, h3, h4]; ring

/-- `heavyTailPairWeight k` is strictly positive for all `k : ℕ`. -/
theorem heavyTailPairWeight_pos (k : ℕ) : 0 < heavyTailPairWeight k := by
  rw [heavyTailPairWeight_eq_div]; positivity

/-- `heavyTailPairWeight k` is nonnegative for all `k : ℕ`. -/
theorem heavyTailPairWeight_nonneg (k : ℕ) : 0 ≤ heavyTailPairWeight k :=
  (heavyTailPairWeight_pos k).le

/-- The telescoping weights `heavyTailPairWeight` sum to `1`. -/
theorem hasSum_heavyTailPairWeight : HasSum heavyTailPairWeight 1 := by
  rw [hasSum_iff_tendsto_nat_of_nonneg heavyTailPairWeight_nonneg]
  let g : ℕ → ℝ := fun k ↦ 6 / (((k : ℝ) + 1) * ((k : ℝ) + 2) * ((k : ℝ) + 3))
  have hsub : ∀ k, heavyTailPairWeight k = g k - g (k + 1) := fun k ↦ by
    dsimp only [heavyTailPairWeight, g]; push_cast; ring_nf
  simp_rw [hsub, Finset.sum_range_sub' g]
  have hg0 : g 0 = 1 := by norm_num [g]
  rw [hg0]
  have hub : Tendsto (fun k : ℕ ↦ (6 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hg_tend : Tendsto g atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hub
      (fun k ↦ by dsimp [g]; positivity) fun k ↦ ?_
    dsimp only [g]
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have h23 : (1 : ℝ) ≤ ((k : ℝ) + 2) * ((k : ℝ) + 3) := by nlinarith
    nlinarith
  simpa using tendsto_const_nhds.sub hg_tend

/-- Symmetric atom probability weight `heavyTailPairWeight (m / 2) / 2` on `ℕ`. -/
def heavyTailAtomWeight (m : ℕ) : ℝ := heavyTailPairWeight (m / 2) / 2

/-- Definitional expansion of `heavyTailAtomWeight`. -/
theorem heavyTailAtomWeight_def (m : ℕ) :
    heavyTailAtomWeight m = heavyTailPairWeight (m / 2) / 2 := by rfl

/-- `heavyTailAtomWeight m` is strictly positive for all `m : ℕ`. -/
theorem heavyTailAtomWeight_pos (m : ℕ) : 0 < heavyTailAtomWeight m :=
  half_pos (heavyTailPairWeight_pos (m / 2))

/-- `heavyTailAtomWeight m` is nonnegative for all `m : ℕ`. -/
theorem heavyTailAtomWeight_nonneg (m : ℕ) : 0 ≤ heavyTailAtomWeight m :=
  (heavyTailAtomWeight_pos m).le

private lemma sum_range_two_mul_heavyTailAtomWeight (N : ℕ) :
    ∑ m ∈ Finset.range (2 * N), heavyTailAtomWeight m =
      ∑ k ∈ Finset.range N, heavyTailPairWeight k := by
  induction N with
  | zero => simp
  | succ N ih =>
    have h2 : 2 * (N + 1) = 2 * N + 1 + 1 := by omega
    rw [h2, Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ,
      heavyTailAtomWeight_def, heavyTailAtomWeight_def]
    have hd1 : (2 * N) / 2 = N := by omega
    have hd2 : (2 * N + 1) / 2 = N := by omega
    rw [hd1, hd2]; ring

/-- The atom weights `heavyTailAtomWeight` sum to `1` over `ℕ`. -/
theorem hasSum_heavyTailAtomWeight : HasSum heavyTailAtomWeight 1 := by
  rw [hasSum_iff_tendsto_nat_of_nonneg heavyTailAtomWeight_nonneg]
  have hpair := (hasSum_iff_tendsto_nat_of_nonneg heavyTailPairWeight_nonneg 1).mp
    hasSum_heavyTailPairWeight
  have hdiv2 : Tendsto (fun M : ℕ ↦ M / 2) atTop atTop :=
    tendsto_atTop_atTop.mpr fun K ↦ ⟨2 * K, fun M hM ↦ by omega⟩
  have hdiv2_succ : Tendsto (fun M : ℕ ↦ M / 2 + 1) atTop atTop :=
    tendsto_atTop_atTop.mpr fun K ↦ ⟨2 * K, fun M hM ↦ by omega⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (hpair.comp hdiv2) (hpair.comp hdiv2_succ)
    (fun M ↦ ?_) (fun M ↦ ?_)
  · dsimp only [Function.comp_def]
    rw [← sum_range_two_mul_heavyTailAtomWeight]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
      fun _ _ _ ↦ heavyTailAtomWeight_nonneg _
  · dsimp only [Function.comp_def]
    rw [← sum_range_two_mul_heavyTailAtomWeight]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
      fun _ _ _ ↦ heavyTailAtomWeight_nonneg _

/-- Discrete probability mass function on `ℕ` induced by `heavyTailAtomWeight`. -/
def heavyTailPMF : PMF ℕ :=
  ⟨fun m ↦ ENNReal.ofReal (heavyTailAtomWeight m), by
    have hnn : HasSum (fun m ↦ Real.toNNReal (heavyTailAtomWeight m)) 1 := by
      rw [← NNReal.hasSum_coe]
      simpa only [Real.coe_toNNReal _ (heavyTailAtomWeight_nonneg _), NNReal.coe_one] using
        hasSum_heavyTailAtomWeight
    simpa only [ENNReal.ofReal, ENNReal.coe_one] using ENNReal.hasSum_coe.mpr hnn⟩

/-- Pointwise coercion of `heavyTailPMF`. -/
theorem heavyTailPMF_apply (m : ℕ) :
    heavyTailPMF m = ENNReal.ofReal (heavyTailAtomWeight m) := by rfl

/-- Real evaluation `(heavyTailPMF m).toReal = heavyTailAtomWeight m`. -/
@[simp, grind =] theorem toReal_heavyTailPMF (m : ℕ) :
    (heavyTailPMF m).toReal = heavyTailAtomWeight m := by
  rw [heavyTailPMF_apply, ENNReal.toReal_ofReal (heavyTailAtomWeight_nonneg m)]

/-- Single-coordinate probability measure on `ℕ` generated by `heavyTailPMF`. -/
def heavyTailMarginal : Measure ℕ := heavyTailPMF.toMeasure

/-- Definitional expansion of `heavyTailMarginal`. -/
theorem heavyTailMarginal_def : heavyTailMarginal = heavyTailPMF.toMeasure := by rfl

/-- `heavyTailMarginal` is a probability measure on `ℕ`. -/
instance instIsProbabilityMeasureHeavyTailMarginal : IsProbabilityMeasure heavyTailMarginal := by
  rw [heavyTailMarginal_def]; infer_instance

/-- Symmetric signed valuation `(-1)^m * (⌊m / 2⌋ + 1)` on `ℕ`. -/
def heavyTailVal (m : ℕ) : ℝ :=
  (if m % 2 = 0 then (1 : ℝ) else -1) * (((m / 2 : ℕ) : ℝ) + 1)

/-- Definitional expansion of `heavyTailVal`. -/
theorem heavyTailVal_def (m : ℕ) :
    heavyTailVal m = (if m % 2 = 0 then (1 : ℝ) else -1) * (((m / 2 : ℕ) : ℝ) + 1) := by rfl

/-- Squaring `heavyTailVal m` eliminates the alternating sign:
`(heavyTailVal m) ^ 2 = (((m / 2 : ℕ) : ℝ) + 1) ^ 2`. -/
@[simp, grind =] theorem sq_heavyTailVal (m : ℕ) :
    heavyTailVal m ^ 2 = (((m / 2 : ℕ) : ℝ) + 1) ^ 2 := by
  rw [heavyTailVal_def, mul_pow]; split_ifs <;> norm_num

/-- Absolute value of `heavyTailVal m`: `|heavyTailVal m| = ((m / 2 : ℕ) : ℝ) + 1`. -/
@[simp, grind =] theorem abs_heavyTailVal (m : ℕ) :
    |heavyTailVal m| = ((m / 2 : ℕ) : ℝ) + 1 := by
  rw [heavyTailVal_def, abs_mul, abs_of_pos (by positivity : 0 < (((m / 2 : ℕ) : ℝ) + 1))]
  split_ifs <;> norm_num

section HeavyTailMoments

private lemma summable_atomWeight_mul_sq :
    Summable fun m : ℕ ↦ heavyTailAtomWeight m * heavyTailVal m ^ 2 := by
  have hnonneg : ∀ m : ℕ, 0 ≤ heavyTailAtomWeight m * heavyTailVal m ^ 2 :=
    fun m ↦ mul_nonneg (heavyTailAtomWeight_nonneg m) (sq_nonneg _)
  refine summable_of_sum_range_le hnonneg (c := 6) fun M ↦ ?_
  have hsub_le : ∑ m ∈ Finset.range M, heavyTailAtomWeight m * heavyTailVal m ^ 2 ≤
      ∑ m ∈ Finset.range (2 * M), heavyTailAtomWeight m * heavyTailVal m ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun _ _ _ ↦ hnonneg _
  have hpair_sum : ∀ N : ℕ,
      ∑ m ∈ Finset.range (2 * N), heavyTailAtomWeight m * heavyTailVal m ^ 2 =
        ∑ k ∈ Finset.range N, heavyTailPairWeight k * ((k : ℝ) + 1) ^ 2 := by
    intro N; induction N with
    | zero => simp
    | succ N ih =>
      have h2 : 2 * (N + 1) = 2 * N + 1 + 1 := by omega
      rw [h2, Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ]
      simp only [heavyTailAtomWeight_def, sq_heavyTailVal]
      have hd1 : (2 * N) / 2 = N := by omega
      have hd2 : (2 * N + 1) / 2 = N := by omega
      rw [hd1, hd2]; ring
  have hterm_le : ∀ k : ℕ, heavyTailPairWeight k * ((k : ℝ) + 1) ^ 2 ≤
      18 / ((k : ℝ) + 3) - 18 / ((k : ℝ) + 4) := fun k ↦ by
    rw [heavyTailPairWeight_eq_div]
    have h3 : 0 < (k : ℝ) + 3 := by positivity
    have h4 : 0 < (k : ℝ) + 4 := by positivity
    have htel : 18 / ((k : ℝ) + 3) - 18 / ((k : ℝ) + 4) =
        18 / (((k : ℝ) + 3) * ((k : ℝ) + 4)) := by field_simp [h3.ne', h4.ne']; ring
    rw [htel, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    nlinarith
  let u : ℕ → ℝ := fun k ↦ 18 / ((k : ℝ) + 3)
  have hu_step : ∀ k : ℕ, 18 / ((k : ℝ) + 3) - 18 / ((k : ℝ) + 4) = u k - u (k + 1) := fun k ↦ by
    dsimp only [u]; push_cast; ring_nf
  calc ∑ m ∈ Finset.range M, heavyTailAtomWeight m * heavyTailVal m ^ 2
      ≤ ∑ m ∈ Finset.range (2 * M), heavyTailAtomWeight m * heavyTailVal m ^ 2 := hsub_le
    _ = ∑ k ∈ Finset.range M, heavyTailPairWeight k * ((k : ℝ) + 1) ^ 2 := hpair_sum M
    _ ≤ ∑ k ∈ Finset.range M, (u k - u (k + 1)) :=
        Finset.sum_le_sum fun k _ ↦ (hterm_le k).trans_eq (hu_step k)
    _ = u 0 - u M := Finset.sum_range_sub' u M
    _ ≤ 6 := by
        have hu0 : u 0 = 6 := by norm_num [u]
        have huM : 0 ≤ u M := by dsimp [u]; positivity
        linarith

private lemma integrable_sq_heavyTailVal :
    Integrable (fun m : ℕ ↦ heavyTailVal m ^ 2) heavyTailMarginal := by
  refine ⟨measurable_from_nat.aestronglyMeasurable, ?_⟩
  change ∫⁻ m : ℕ, ‖heavyTailVal m ^ 2‖ₑ ∂heavyTailMarginal < ∞
  rw [lintegral_countable']
  let fNN : ℕ → ℝ≥0 := fun m ↦ Real.toNNReal (heavyTailAtomWeight m * heavyTailVal m ^ 2)
  have hsumNN : Summable fNN := by
    rw [← NNReal.summable_coe]
    exact summable_atomWeight_mul_sq.congr fun m ↦
      (Real.coe_toNNReal _ (mul_nonneg (heavyTailAtomWeight_nonneg m) (sq_nonneg _))).symm
  have hterm : ∀ m : ℕ, ‖heavyTailVal m ^ 2‖ₑ * heavyTailMarginal {m} = (fNN m : ℝ≥0∞) := fun m ↦ by
    rw [heavyTailMarginal_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton m),
      heavyTailPMF_apply, Real.eNorm_eq_ofReal (sq_nonneg _), ← ENNReal.ofReal_mul (sq_nonneg _),
      mul_comm]; rfl
  simp_rw [hterm, ENNReal.tsum_coe_eq hsumNN.hasSum]
  exact ENNReal.coe_lt_top

/-- `heavyTailVal` belongs to `L²(heavyTailMarginal)`. -/
theorem memLp_heavyTailVal : MemLp heavyTailVal 2 heavyTailMarginal :=
  (memLp_two_iff_integrable_sq measurable_from_nat.aestronglyMeasurable).mpr
    integrable_sq_heavyTailVal

/-- `heavyTailVal` is integrable under `heavyTailMarginal`. -/
theorem integrable_heavyTailVal : Integrable heavyTailVal heavyTailMarginal :=
  memLp_heavyTailVal.integrable one_le_two

/-- `heavyTailVal` is centered (`∫ m, heavyTailVal m ∂heavyTailMarginal = 0`). -/
theorem integral_heavyTailVal_eq_zero : ∫ m, heavyTailVal m ∂heavyTailMarginal = 0 := by
  rw [heavyTailMarginal_def, PMF.integral_eq_tsum _ _ integrable_heavyTailVal]
  simp_rw [toReal_heavyTailPMF, smul_eq_mul]
  have hsum : Summable fun m : ℕ ↦ heavyTailAtomWeight m * heavyTailVal m := by
    refine Summable.of_norm_bounded summable_atomWeight_mul_sq fun m ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (heavyTailAtomWeight_pos m), abs_heavyTailVal,
      sq_heavyTailVal]
    apply mul_le_mul_of_nonneg_left _ (heavyTailAtomWeight_nonneg m)
    have h0 : (0 : ℝ) ≤ ((m / 2 : ℕ) : ℝ) := Nat.cast_nonneg (m / 2)
    nlinarith
  have h2N : ∀ N : ℕ, ∑ m ∈ Finset.range (2 * N), heavyTailAtomWeight m * heavyTailVal m = 0 := by
    intro N; induction N with
    | zero => simp
    | succ N ih =>
      have h2 : 2 * (N + 1) = 2 * N + 1 + 1 := by omega
      rw [h2, Finset.sum_range_succ, Finset.sum_range_succ, ih, zero_add,
        heavyTailAtomWeight_def, heavyTailAtomWeight_def, heavyTailVal_def, heavyTailVal_def]
      have hd1 : (2 * N) / 2 = N := by omega
      have hd2 : (2 * N + 1) / 2 = N := by omega
      have hm1 : (2 * N) % 2 = 0 := by omega
      have hm2 : (2 * N + 1) % 2 = 1 := by omega
      simp only [hd1, hd2, hm1, hm2, ↓reduceIte, one_ne_zero]; ring
  have htend := (hsum.hasSum.tendsto_sum_nat).comp
    (tendsto_atTop_atTop.mpr fun K ↦ ⟨K, fun N hN ↦ by omega⟩ :
      Tendsto (fun N : ℕ ↦ 2 * N) atTop atTop)
  simp_rw [Function.comp_def, h2N] at htend
  exact tendsto_nhds_unique htend tendsto_const_nhds

/-- Constant coordinate second moment `σ² = ∫ m, heavyTailVal m ^ 2 ∂heavyTailMarginal`. -/
def heavyTailSecondMoment : ℝ := ∫ m, heavyTailVal m ^ 2 ∂heavyTailMarginal

/-- Definitional expansion of `heavyTailSecondMoment`. -/
theorem heavyTailSecondMoment_def :
    heavyTailSecondMoment = ∫ m, heavyTailVal m ^ 2 ∂heavyTailMarginal := by rfl

/-- `heavyTailSecondMoment` is strictly positive (`≥ 3 / 8`). -/
theorem heavyTailSecondMoment_pos : 0 < heavyTailSecondMoment := by
  rw [heavyTailSecondMoment_def]
  have hle : ∫ m in ({0} : Set ℕ), heavyTailVal m ^ 2 ∂heavyTailMarginal ≤
      ∫ m in Set.univ, heavyTailVal m ^ 2 ∂heavyTailMarginal :=
    setIntegral_mono_set integrable_sq_heavyTailVal.integrableOn
      (Eventually.of_forall fun m ↦ sq_nonneg _)
      (Eventually.of_forall fun _ _ ↦ Set.mem_univ _)
  rw [Measure.restrict_univ, integral_singleton, smul_eq_mul] at hle
  have h0 : heavyTailMarginal.real {0} * heavyTailVal 0 ^ 2 = 3 / 8 := by
    rw [measureReal_def, heavyTailMarginal_def,
      PMF.toMeasure_apply_singleton heavyTailPMF 0 (measurableSet_singleton 0), toReal_heavyTailPMF,
      heavyTailAtomWeight_def, sq_heavyTailVal]
    simp only [Nat.zero_div, Nat.cast_zero, heavyTailPairWeight]
    norm_num
  linarith

/-- Polynomial tail second-moment lower bound: for every `M ≥ 0`,
`∫_{|heavyTailVal| > M} heavyTailVal^2 d(heavyTailMarginal) ≥ (9 / 4) / (M + 3)`. -/
theorem tail_secondMoment_heavyTailMarginal_ge {M : ℝ} (hM : 0 ≤ M) :
    (9 / 4 : ℝ) / (M + 3) ≤
      ∫ m in {m : ℕ | M < |heavyTailVal m|}, heavyTailVal m ^ 2 ∂heavyTailMarginal := by
  let K : ℕ := ⌊M⌋₊
  let F : Finset ℕ := (Finset.range (K + 3)).image fun j ↦ 2 * (K + j)
  have hsub : (F : Set ℕ) ⊆ {m : ℕ | M < |heavyTailVal m|} := by
    intro m hm
    rcases Finset.mem_image.mp hm with ⟨j, _, rfl⟩
    simp only [Set.mem_ofPred_eq, abs_heavyTailVal]
    have hd : 2 * (K + j) / 2 = K + j := by omega
    rw [hd]
    have hlt : M < (K : ℝ) + 1 := Nat.lt_floor_add_one M
    have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
    push_cast; linarith
  have hmono : ∫ m in (F : Set ℕ), heavyTailVal m ^ 2 ∂heavyTailMarginal ≤
      ∫ m in {m : ℕ | M < |heavyTailVal m|}, heavyTailVal m ^ 2 ∂heavyTailMarginal :=
    setIntegral_mono_set integrable_sq_heavyTailVal.integrableOn
      (Eventually.of_forall fun m ↦ sq_nonneg _) hsub.eventuallySubset
  have hF_eq : ∫ m in (F : Set ℕ), heavyTailVal m ^ 2 ∂heavyTailMarginal =
      ∑ m ∈ F, heavyTailAtomWeight m * heavyTailVal m ^ 2 := by
    rw [setIntegral_finset F integrable_sq_heavyTailVal.integrableOn]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [measureReal_def, heavyTailMarginal_def,
      PMF.toMeasure_apply_singleton heavyTailPMF m (measurableSet_singleton m), toReal_heavyTailPMF,
      smul_eq_mul]
  have hinj : Function.Injective (fun j : ℕ ↦ 2 * (K + j)) := fun a b h ↦ by dsimp only at h; omega
  rw [hF_eq, Finset.sum_image fun _ _ _ _ h ↦ hinj h] at hmono
  have hterm_ge : ∀ j : ℕ,
      (9 / 2 : ℝ) / ((K : ℝ) + (j : ℝ) + 3) - (9 / 2 : ℝ) / ((K : ℝ) + (j : ℝ) + 4) ≤
        heavyTailAtomWeight (2 * (K + j)) * heavyTailVal (2 * (K + j)) ^ 2 := fun j ↦ by
    let k := K + j
    have hd : 2 * (K + j) / 2 = k := by dsimp [k]; omega
    rw [heavyTailAtomWeight_def, sq_heavyTailVal, hd, heavyTailPairWeight_eq_div]
    have h1 : 0 < (k : ℝ) + 1 := by positivity
    have h2 : 0 < (k : ℝ) + 2 := by positivity
    have h3 : 0 < (k : ℝ) + 3 := by positivity
    have h4 : 0 < (k : ℝ) + 4 := by positivity
    have hcast : (K : ℝ) + (j : ℝ) = (k : ℝ) := by simp [k]
    rw [hcast]
    have htel : (9 / 2 : ℝ) / ((k : ℝ) + 3) - (9 / 2 : ℝ) / ((k : ℝ) + 4) =
        (9 / 2 : ℝ) / (((k : ℝ) + 3) * ((k : ℝ) + 4)) := by field_simp [h3.ne', h4.ne']; ring
    have hrhs : (18 / (((k : ℝ) + 1) * ((k : ℝ) + 2) * ((k : ℝ) + 3) * ((k : ℝ) + 4)) / 2) *
        ((k : ℝ) + 1) ^ 2 =
        (9 * ((k : ℝ) + 1)) / (((k : ℝ) + 2) * ((k : ℝ) + 3) * ((k : ℝ) + 4)) := by
      field_simp [h1.ne', h2.ne', h3.ne', h4.ne']; ring
    rw [htel, hrhs, div_le_div_iff₀ (by positivity) (by positivity)]
    have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    nlinarith
  let g : ℕ → ℝ := fun j ↦ (9 / 2 : ℝ) / ((K : ℝ) + (j : ℝ) + 3)
  have hg_step : ∀ j : ℕ, g j - g (j + 1) =
      (9 / 2 : ℝ) / ((K : ℝ) + (j : ℝ) + 3) - (9 / 2 : ℝ) / ((K : ℝ) + (j : ℝ) + 4) := fun j ↦ by
    dsimp only [g]; push_cast; ring_nf
  have htel_sum : ∑ j ∈ Finset.range (K + 3), (g j - g (j + 1)) = (9 / 4 : ℝ) / ((K : ℝ) + 3) := by
    rw [Finset.sum_range_sub' g (K + 3)]; dsimp only [g]; push_cast
    have hK3 : ((K : ℝ) + 3) ≠ 0 := by positivity
    field_simp [hK3]; ring
  have hKM : (K : ℝ) + 3 ≤ M + 3 := by linarith [Nat.floor_le hM]
  calc (9 / 4 : ℝ) / (M + 3)
      ≤ (9 / 4 : ℝ) / ((K : ℝ) + 3) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hKM
    _ = ∑ j ∈ Finset.range (K + 3), (g j - g (j + 1)) := htel_sum.symm
    _ ≤ ∑ j ∈ Finset.range (K + 3),
          heavyTailAtomWeight (2 * (K + j)) * heavyTailVal (2 * (K + j)) ^ 2 :=
        Finset.sum_le_sum fun j _ ↦ (hg_step j).trans_le (hterm_ge j)
    _ ≤ ∫ m in {m : ℕ | M < |heavyTailVal m|}, heavyTailVal m ^ 2 ∂heavyTailMarginal := hmono

end HeavyTailMoments

/-- Countable product probability measure on `ℕ → ℕ` with marginal `heavyTailMarginal`. -/
def heavyTailSampleMeasure : Measure (ℕ → ℕ) := Measure.infinitePi fun _ : ℕ ↦ heavyTailMarginal

/-- Definitional expansion of `heavyTailSampleMeasure`. -/
theorem heavyTailSampleMeasure_def :
    heavyTailSampleMeasure = Measure.infinitePi fun _ : ℕ ↦ heavyTailMarginal := by rfl

/-- `heavyTailSampleMeasure` is a probability measure on `ℕ → ℕ`. -/
instance instIsProbabilityMeasureHeavyTailSampleMeasure :
    IsProbabilityMeasure heavyTailSampleMeasure := by
  rw [heavyTailSampleMeasure_def]; infer_instance

/-- Symmetric heavy-tail `L²` i.i.d. coordinate sequence `X_k(ω) = heavyTailVal(ω_k)` on `ℕ → ℕ`. -/
def heavyTailSeq (k : ℕ) (ω : ℕ → ℕ) : ℝ := heavyTailVal (ω k)

/-- Definitional expansion of `heavyTailSeq`. -/
theorem heavyTailSeq_def (k : ℕ) (ω : ℕ → ℕ) : heavyTailSeq k ω = heavyTailVal (ω k) := by rfl

/-- Pointwise evaluation of `heavyTailSeq`. -/
@[simp, grind =] theorem heavyTailSeq_apply (k : ℕ) (ω : ℕ → ℕ) :
    heavyTailSeq k ω = heavyTailVal (ω k) := by rfl

/-- `heavyTailSeq` is an i.i.d. sample under `heavyTailSampleMeasure` with common law
`Measure.map heavyTailVal heavyTailMarginal`. -/
theorem isIIDSample_heavyTailSeq :
    IsIIDSample heavyTailSeq (Measure.map heavyTailVal heavyTailMarginal) heavyTailSampleMeasure :=
  (isIIDSample_eval_infinitePi (ι := ℕ) heavyTailMarginal).comp_measurable measurable_from_nat

/-- `heavyTailSeq` is mutually independent on `k ≥ 1`. -/
theorem isIndepSeq_heavyTailSeq : IsIndepSeq heavyTailSeq heavyTailSampleMeasure :=
  (isIIDSample_heavyTailSeq.comp_injective succ_injective).iIndepFun

/-- `heavyTailSeq` is centered on `k ≥ 1`. -/
theorem isCenteredSeq_heavyTailSeq : IsCenteredSeq heavyTailSeq heavyTailSampleMeasure := by
  rw [isCenteredSeq_iff]; intro k _
  have hmp : MeasurePreserving (fun ω : ℕ → ℕ ↦ ω k) heavyTailSampleMeasure heavyTailMarginal :=
    measurePreserving_eval_infinitePi (fun _ : ℕ ↦ heavyTailMarginal) k
  exact (integral_map hmp.measurable.aemeasurable
    (f := heavyTailVal) measurable_from_nat.aestronglyMeasurable).symm.trans
    (by rw [hmp.map_eq, integral_heavyTailVal_eq_zero])

/-- `heavyTailSeq` belongs to `L²` on `k ≥ 1`. -/
theorem isL2Seq_heavyTailSeq : IsL2Seq heavyTailSeq heavyTailSampleMeasure := by
  rw [isL2Seq_iff]; intro k _
  have hmp : MeasurePreserving (fun ω : ℕ → ℕ ↦ ω k) heavyTailSampleMeasure heavyTailMarginal :=
    measurePreserving_eval_infinitePi (fun _ : ℕ ↦ heavyTailMarginal) k
  exact memLp_heavyTailVal.comp_measurePreserving hmp

/-- `heavyTailSeq` is positively associated on `k ≥ 1`. -/
theorem isAssociatedSeq_heavyTailSeq : IsAssociatedSeq heavyTailSeq heavyTailSampleMeasure :=
  isIndepSeq_heavyTailSeq.isAssociatedSeq_of_isL2Seq isL2Seq_heavyTailSeq

private lemma termSecondMoment_heavyTailSeq (k : ℕ) :
    termSecondMoment heavyTailSeq heavyTailSampleMeasure k = heavyTailSecondMoment := by
  rw [termSecondMoment_def]
  have hmp : MeasurePreserving (fun ω : ℕ → ℕ ↦ ω k) heavyTailSampleMeasure heavyTailMarginal :=
    measurePreserving_eval_infinitePi (fun _ : ℕ ↦ heavyTailMarginal) k
  exact (integral_map hmp.measurable.aemeasurable (f := fun m : ℕ ↦ heavyTailVal m ^ 2)
    measurable_from_nat.aestronglyMeasurable).symm.trans
    (by rw [hmp.map_eq, heavyTailSecondMoment_def])

/-- Along `p(n) = 0`, `heavyTailSeq` standardized by `movingStdDev` converges in distribution to
`gaussianReal 0 1`. -/
theorem tendstoInDistribution_heavyTailSeq
    {Ω' : Type*} [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
    {Z : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) P') :
    TendstoInDistribution
      (fun n ω ↦ movingSum heavyTailSeq (fun _ ↦ 0) n ω /
        movingStdDev heavyTailSeq heavyTailSampleMeasure (fun _ ↦ 0) n)
      atTop Z (fun _ ↦ heavyTailSampleMeasure) P' :=
  tendstoInDistribution_movingSum_zero_shift_of_iid isIIDSample_heavyTailSeq
    isCenteredSeq_heavyTailSeq isL2Seq_heavyTailSeq heavyTailSecondMoment_pos
    (fun k _ ↦ termSecondMoment_heavyTailSeq k) P' hZ

/-- Along `p(n) = 0` and `quarticBlockLen`, `simpleAssocLindebergRatio` at `1 / (2 * l(n))`
diverges to `+∞`. -/
theorem tendsto_simpleAssocLindebergRatio_heavyTailSeq_atTop :
    Tendsto (fun n ↦ simpleAssocLindebergRatio heavyTailSeq heavyTailSampleMeasure (fun _ ↦ 0)
      quarticBlockLen (1 / (2 * (quarticBlockLen n : ℝ))) n) atTop atTop := by
  let σ : ℝ := √heavyTailSecondMoment
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr heavyTailSecondMoment_pos
  have hσ2_pos : 0 < heavyTailSecondMoment := heavyTailSecondMoment_pos
  let c : ℝ := (9 / 4 : ℝ) / (heavyTailSecondMoment * (2 * σ + 3))
  have hc_pos : 0 < c := by positivity
  have hl_tend : Tendsto (fun n : ℕ ↦ c * (quarticBlockLen n : ℝ)) atTop atTop :=
    ((tendsto_natCast_atTop_atTop.comp (tendsto_quarticBlockLen_atTop tendsto_id)).const_mul_atTop
      hc_pos)
  refine tendsto_atTop_mono' atTop ?_ hl_tend
  filter_upwards [eventually_ge_atTop 1] with n hn
  let l := quarticBlockLen n
  have hl_pos : 0 < (l : ℝ) := Nat.cast_pos.mpr (quarticBlockLen_pos n)
  have hl1 : (1 : ℝ) ≤ (l : ℝ) := Nat.one_le_cast.mpr (one_le_quarticBlockLen n)
  have hmvar : movingVar heavyTailSeq heavyTailSampleMeasure (fun _ ↦ 0) n =
      (n : ℝ) * heavyTailSecondMoment :=
    movingVar_eq_mul_of_const isCenteredSeq_heavyTailSeq isL2Seq_heavyTailSeq
      isIndepSeq_heavyTailSeq (fun k _ ↦ termSecondMoment_heavyTailSeq k) (fun _ ↦ 0) n
  have hmstd : movingStdDev heavyTailSeq heavyTailSampleMeasure (fun _ ↦ 0) n = √(n : ℝ) * σ := by
    rw [movingStdDev_def, hmvar, Real.sqrt_mul (Nat.cast_nonneg n)]
  let M : ℝ := (1 / (2 * (l : ℝ))) * (√(n : ℝ) * σ)
  have hM_nonneg : 0 ≤ M := by positivity
  have hM_le : M ≤ 2 * σ * (l : ℝ) := by
    dsimp only [M]
    have hmul : √(n : ℝ) * σ ≤ (4 * (l : ℝ) ^ 2) * σ :=
      mul_le_mul_of_nonneg_right (sqrt_natCast_le_four_mul_sq_quarticBlockLen n) hσ_pos.le
    calc (1 / (2 * (l : ℝ))) * (√(n : ℝ) * σ)
        ≤ (1 / (2 * (l : ℝ))) * ((4 * (l : ℝ) ^ 2) * σ) :=
          mul_le_mul_of_nonneg_left hmul (by positivity)
      _ = 2 * σ * (l : ℝ) := by field_simp [hl_pos.ne']; ring
  have hM3_le : M + 3 ≤ (2 * σ + 3) * (l : ℝ) := by nlinarith
  have hcoord_tail : ∀ j : ℕ, (9 / 4 : ℝ) / ((2 * σ + 3) * (l : ℝ)) ≤
      ∫ ω in {ω | M < |heavyTailSeq j ω|}, heavyTailSeq j ω ^ 2 ∂heavyTailSampleMeasure := by
    intro j
    have hmp : MeasurePreserving (fun ω : ℕ → ℕ ↦ ω j) heavyTailSampleMeasure heavyTailMarginal :=
      measurePreserving_eval_infinitePi (fun _ : ℕ ↦ heavyTailMarginal) j
    have hset : {ω : ℕ → ℕ | M < |heavyTailSeq j ω|} =
        (fun ω : ℕ → ℕ ↦ ω j) ⁻¹' {m : ℕ | M < |heavyTailVal m|} := rfl
    have hms : MeasurableSet {m : ℕ | M < |heavyTailVal m|} :=
      measurable_from_nat (measurableSet_Ioi (a := M))
    have hint_eq : ∫ ω in {ω | M < |heavyTailSeq j ω|},
          heavyTailSeq j ω ^ 2 ∂heavyTailSampleMeasure =
        ∫ m in {m : ℕ | M < |heavyTailVal m|}, heavyTailVal m ^ 2 ∂heavyTailMarginal := by
      rw [hset, ← hmp.map_eq]
      exact (setIntegral_map hms
        (f := fun m : ℕ ↦ heavyTailVal m ^ 2) measurable_from_nat.aestronglyMeasurable
        hmp.measurable.aemeasurable).symm
    rw [hint_eq]
    exact (div_le_div_of_nonneg_left (by norm_num) (by positivity) hM3_le).trans
      (tail_secondMoment_heavyTailMarginal_ge hM_nonneg)
  rw [simpleAssocLindebergRatio_def, hmvar, hmstd]
  have hsum_ge : (n : ℝ) * ((9 / 4 : ℝ) / ((2 * σ + 3) * (l : ℝ))) ≤
      ∑ j ∈ Finset.Ioc 0 (0 + n),
        ∫ ω in {ω | M < |heavyTailSeq j ω|}, heavyTailSeq j ω ^ 2 ∂heavyTailSampleMeasure := by
    calc (n : ℝ) * ((9 / 4 : ℝ) / ((2 * σ + 3) * (l : ℝ)))
        = ∑ _j ∈ Finset.Ioc 0 (0 + n), ((9 / 4 : ℝ) / ((2 * σ + 3) * (l : ℝ))) := by
          rw [Finset.sum_const, Nat.card_Ioc, Nat.add_sub_cancel_left, nsmul_eq_mul]
      _ ≤ ∑ j ∈ Finset.Ioc 0 (0 + n),
            ∫ ω in {ω | M < |heavyTailSeq j ω|}, heavyTailSeq j ω ^ 2 ∂heavyTailSampleMeasure :=
          Finset.sum_le_sum fun j _ ↦ hcoord_tail j
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  calc c * (l : ℝ)
      = ((l : ℝ) ^ 2 / ((n : ℝ) * heavyTailSecondMoment)) *
          ((n : ℝ) * ((9 / 4 : ℝ) / ((2 * σ + 3) * (l : ℝ)))) := by
        dsimp only [c]
        have hdenom_ne : (2 * σ + 3) ≠ 0 := by positivity
        field_simp [hn_ne, hσ2_pos.ne', hl_pos.ne', hdenom_ne]
    _ ≤ ((l : ℝ) ^ 2 / ((n : ℝ) * heavyTailSecondMoment)) *
          ∑ j ∈ Finset.Ioc 0 (0 + n),
            ∫ ω in {ω | M < |heavyTailSeq j ω|}, heavyTailSeq j ω ^ 2 ∂heavyTailSampleMeasure :=
        mul_le_mul_of_nonneg_left hsum_ge (by positivity)

/-- `heavyTailSeq` refutes convergence to `0` of `simpleAssocLindebergRatio` at `ε / (2 * l(n))`. -/
theorem not_forall_tendsto_simpleAssocLindebergRatio_heavyTailSeq :
    ¬ ∀ ε > 0, Tendsto (fun n ↦ simpleAssocLindebergRatio heavyTailSeq heavyTailSampleMeasure
      (fun _ ↦ 0) quarticBlockLen (ε / (2 * (quarticBlockLen n : ℝ))) n) atTop (𝓝 0) :=
  fun hall ↦ not_tendsto_nhds_of_tendsto_atTop tendsto_simpleAssocLindebergRatio_heavyTailSeq_atTop
    0 (hall 1 zero_lt_one)

/-- **Counterexample to necessity of the scaled unregrouped associated Lindeberg condition**:
there exists a genuine probability space `(Ω, P)`, a centered square-integrable mutually independent
(hence positively associated) sequence `X`, shift `p`, and block decomposition `(l, m, r)`
satisfying `IsBlockDecomp`, `CondH0`, `CondHa`, `CondHab`, `CondHb`, uniform unregrouped variance
negligibility `simpleVarBound → 0`, and Gaussian convergence `movingSum / movingStdDev →ᵈ N(0, 1)`,
while `simpleAssocLindebergRatio X P p l (ε / (2 * l(n))) n` fails to converge to `0`. -/
theorem exists_counterexample_simpleAssocLindeberg_converse :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : ℕ → Ω → ℝ) (p l m r : ℕ → ℕ),
      IsCenteredSeq X P ∧ IsL2Seq X P ∧ IsIndepSeq X P ∧ IsAssociatedSeq X P ∧
      (∀ᶠ n in atTop, 0 < movingStdDev X P p n) ∧ IsBlockDecomp l m r ∧
      CondH0 X P p id l ∧ CondHa X P p id l m ∧ CondHab X P p id l m ∧ CondHb X P p id l m ∧
      (∀ ε > 0, Tendsto (simpleVarBound X P p l ε) atTop (𝓝 0)) ∧
      TendstoInDistribution (fun n ω ↦ movingSum X p n ω / movingStdDev X P p n)
        atTop id (fun _ ↦ P) (gaussianReal 0 1) ∧
      (∀ {Ω' : Type} [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
        (Z : Ω' → ℝ), HasLaw Z (gaussianReal 0 1) P' →
          TendstoInDistribution (fun n ω ↦ movingSum X p n ω / movingStdDev X P p n)
            atTop Z (fun _ ↦ P) P') ∧
      ¬ ∀ ε > 0, Tendsto (fun n ↦
          simpleAssocLindebergRatio X P p l (ε / (2 * (l n : ℝ))) n) atTop (𝓝 0) := by
  refine ⟨ℕ → ℕ, inferInstance, heavyTailSampleMeasure, inferInstance, heavyTailSeq, fun _ ↦ 0,
    quarticBlockLen, fun n ↦ n / quarticBlockLen n, fun n ↦ n % quarticBlockLen n,
    isCenteredSeq_heavyTailSeq, isL2Seq_heavyTailSeq, isIndepSeq_heavyTailSeq,
    isAssociatedSeq_heavyTailSeq, ?_, isBlockDecomp_quarticBlockLen,
    condH0_quarticBlockLen_of_const isCenteredSeq_heavyTailSeq isL2Seq_heavyTailSeq
      isIndepSeq_heavyTailSeq heavyTailSecondMoment_pos
      (fun k _ ↦ termSecondMoment_heavyTailSeq k) (fun _ ↦ 0) tendsto_id,
    condHa_quarticBlockLen_of_const isCenteredSeq_heavyTailSeq isL2Seq_heavyTailSeq
      isIndepSeq_heavyTailSeq heavyTailSecondMoment_pos
      (fun k _ ↦ termSecondMoment_heavyTailSeq k) (fun _ ↦ 0) tendsto_id,
    condHab_quarticBlockLen_of_const isCenteredSeq_heavyTailSeq isL2Seq_heavyTailSeq
      isIndepSeq_heavyTailSeq heavyTailSecondMoment_pos
      (fun k _ ↦ termSecondMoment_heavyTailSeq k) (fun _ ↦ 0) tendsto_id,
    condHb_quarticBlockLen_of_const isCenteredSeq_heavyTailSeq isL2Seq_heavyTailSeq
      isIndepSeq_heavyTailSeq heavyTailSecondMoment_pos
      (fun k _ ↦ termSecondMoment_heavyTailSeq k) (fun _ ↦ 0) tendsto_id,
    fun ε hε ↦ tendsto_simpleVarBound_quarticBlockLen_of_const isCenteredSeq_heavyTailSeq
      isL2Seq_heavyTailSeq isIndepSeq_heavyTailSeq heavyTailSecondMoment_pos
      (fun k _ ↦ termSecondMoment_heavyTailSeq k) hε,
    tendstoInDistribution_heavyTailSeq (gaussianReal 0 1)
      ⟨measurable_id.aemeasurable, Measure.map_id⟩,
    fun P' _ Z hZ ↦ tendstoInDistribution_heavyTailSeq P' hZ,
    not_forall_tendsto_simpleAssocLindebergRatio_heavyTailSeq⟩
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [movingStdDev_def, movingVar_eq_mul_of_const isCenteredSeq_heavyTailSeq isL2Seq_heavyTailSeq
    isIndepSeq_heavyTailSeq (fun k _ ↦ termSecondMoment_heavyTailSeq k)]
  exact Real.sqrt_pos.mpr (mul_pos (Nat.cast_pos.mpr hn) heavyTailSecondMoment_pos)

/-! ### 3. Counterexample 2: Positive-time jump profile refuting unanchored Wiener convergence -/

/-- Countable product of the unit Rademacher distribution on `ℕ → ℝ`. -/
def rademacherSampleMeasure : Measure (ℕ → ℝ) :=
  Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure

/-- Definitional expansion of `rademacherSampleMeasure`. -/
theorem rademacherSampleMeasure_def :
    rademacherSampleMeasure =
      Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure := by rfl

/-- `rademacherSampleMeasure` is a probability measure on `ℕ → ℝ`. -/
instance instIsProbabilityMeasureRademacherSampleMeasure :
    IsProbabilityMeasure rademacherSampleMeasure := by
  rw [rademacherSampleMeasure_def]; infer_instance

/-- Coordinate evaluation sequence `X_k(ω) = ω_k` on `ℕ → ℝ`. -/
def rademacherSeq (k : ℕ) (ω : ℕ → ℝ) : ℝ := ω k

/-- Definitional expansion of `rademacherSeq`. -/
theorem rademacherSeq_def (k : ℕ) (ω : ℕ → ℝ) : rademacherSeq k ω = ω k := by rfl

/-- Pointwise evaluation of `rademacherSeq`. -/
@[simp, grind =] theorem rademacherSeq_apply (k : ℕ) (ω : ℕ → ℝ) : rademacherSeq k ω = ω k := by rfl

/-- Monotone measurable profile `a(t) = if t ≤ 0 then 0 else t + 1`, anchored at `a(0) = 0` with a
unit jump at `0+` invisible on strictly positive grids `0 < s₁ < s₂ ≤ t₁ < t₂ ≤ 1`. -/
def unanchoredLinearProfile (t : ℝ) : ℝ := if t ≤ 0 then 0 else t + 1

/-- Definitional expansion of `unanchoredLinearProfile`. -/
theorem unanchoredLinearProfile_def (t : ℝ) :
    unanchoredLinearProfile t = if t ≤ 0 then 0 else t + 1 := by rfl

/-- `unanchoredLinearProfile` vanishes at `0`. -/
@[simp, grind =] theorem unanchoredLinearProfile_zero : unanchoredLinearProfile 0 = 0 := by
  simp [unanchoredLinearProfile]

/-- For `t > 0`, `unanchoredLinearProfile t = t + 1`. -/
theorem unanchoredLinearProfile_of_pos {t : ℝ} (ht : 0 < t) :
    unanchoredLinearProfile t = t + 1 := by
  rw [unanchoredLinearProfile_def, ite_eq_right (not_le_of_gt ht)]

/-- `unanchoredLinearProfile` is Borel measurable. -/
theorem measurable_unanchoredLinearProfile : Measurable unanchoredLinearProfile :=
  Measurable.ite measurableSet_Iic measurable_const (measurable_id.add_const 1)

/-- `unanchoredLinearProfile` is monotone on `ℝ`. -/
theorem monotone_unanchoredLinearProfile : Monotone unanchoredLinearProfile := fun _ _ hxy ↦ by
  rw [unanchoredLinearProfile_def, unanchoredLinearProfile_def]; split_ifs <;> linarith

/-- `rademacherSeq` is an i.i.d. Rademacher sequence under `rademacherSampleMeasure`. -/
theorem isIIDSample_rademacherSeq :
    IsIIDSample rademacherSeq TauCeti.Probability.rademacherMeasure rademacherSampleMeasure :=
  isIIDSample_eval_rademacherMeasure

/-- `rademacherSeq` is mutually independent on `k ≥ 1`. -/
theorem isIndepSeq_rademacherSeq : IsIndepSeq rademacherSeq rademacherSampleMeasure :=
  (isIIDSample_rademacherSeq.comp_injective succ_injective).iIndepFun

/-- `rademacherSeq` is centered on `k ≥ 1`. -/
theorem isCenteredSeq_rademacherSeq : IsCenteredSeq rademacherSeq rademacherSampleMeasure := by
  rw [isCenteredSeq_iff]; intro k _
  have hmp : MeasurePreserving (fun ω : ℕ → ℝ ↦ ω k) rademacherSampleMeasure
      TauCeti.Probability.rademacherMeasure :=
    measurePreserving_eval_infinitePi (fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure) k
  exact (integral_map hmp.measurable.aemeasurable
    (f := fun x : ℝ ↦ x) measurable_id.aestronglyMeasurable).symm.trans
    (by rw [hmp.map_eq, TauCeti.Probability.integral_id_rademacherMeasure])

/-- `rademacherSeq` belongs to `L²` on `k ≥ 1`. -/
theorem isL2Seq_rademacherSeq : IsL2Seq rademacherSeq rademacherSampleMeasure := by
  rw [isL2Seq_iff]; intro k _
  have hmp : MeasurePreserving (fun ω : ℕ → ℝ ↦ ω k) rademacherSampleMeasure
      TauCeti.Probability.rademacherMeasure :=
    measurePreserving_eval_infinitePi (fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure) k
  have hid : MemLp (id : ℝ → ℝ) 2 TauCeti.Probability.rademacherMeasure :=
    (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mpr
      (TauCeti.Probability.integrable_pow_rademacherMeasure 2)
  exact hid.comp_measurePreserving hmp

/-- `rademacherSeq` is positively associated on `k ≥ 1`. -/
theorem isAssociatedSeq_rademacherSeq : IsAssociatedSeq rademacherSeq rademacherSampleMeasure :=
  isIndepSeq_rademacherSeq.isAssociatedSeq_of_isL2Seq isL2Seq_rademacherSeq

section RademacherHelpers

private lemma termSecondMoment_rademacherSeq (k : ℕ) :
    termSecondMoment rademacherSeq rademacherSampleMeasure k = 1 := by
  rw [termSecondMoment_def]
  have hmp : MeasurePreserving (fun ω : ℕ → ℝ ↦ ω k) rademacherSampleMeasure
      TauCeti.Probability.rademacherMeasure :=
    measurePreserving_eval_infinitePi (fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure) k
  exact (integral_map hmp.measurable.aemeasurable (f := fun x : ℝ ↦ x ^ 2)
    (continuous_pow 2).aestronglyMeasurable).symm.trans (by rw [hmp.map_eq]; simp)

private lemma ae_abs_rademacherSeq_eq_one (k : ℕ) :
    ∀ᵐ ω ∂rademacherSampleMeasure, |rademacherSeq k ω| = 1 := by
  filter_upwards [TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure
    (isIIDSample_rademacherSeq.map_eq k)] with ω hω
  rcases hω with h1 | h1 <;> rw [h1] <;> norm_num

private lemma ae_abs_regroupedBlock_rademacherSeq_le (q l j : ℕ) :
    ∀ᵐ ω ∂rademacherSampleMeasure, |regroupedBlock rademacherSeq q l j ω| ≤ (l : ℝ) := by
  have hall : ∀ᵐ ω ∂rademacherSampleMeasure,
      ∀ h ∈ Finset.Ioc (q + (j - 1) * l) (q + (j - 1) * l + l), |rademacherSeq h ω| = 1 :=
    (ae_ball_iff (Finset.countable_toSet _)).mpr fun h _ ↦ ae_abs_rademacherSeq_eq_one h
  filter_upwards [hall] with ω hω
  rw [regroupedBlock_def, shiftedSum_def]
  calc |∑ h ∈ Finset.Ioc (q + (j - 1) * l) (q + (j - 1) * l + l), rademacherSeq h ω|
      ≤ ∑ h ∈ Finset.Ioc (q + (j - 1) * l) (q + (j - 1) * l + l), |rademacherSeq h ω| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ _h ∈ Finset.Ioc (q + (j - 1) * l) (q + (j - 1) * l + l), (1 : ℝ) :=
        Finset.sum_congr rfl hω
    _ = (l : ℝ) := by rw [Finset.sum_const, Nat.card_Ioc, Nat.add_sub_cancel_left, nsmul_one]

private lemma tendsto_floor_mul_div {u : ℝ} (hu : 0 ≤ u) :
    Tendsto (fun n : ℕ ↦ (⌊(n : ℝ) * u⌋₊ : ℝ) / (n : ℝ)) atTop (𝓝 u) := by
  have hinv : Tendsto (fun n : ℕ ↦ u - (n : ℝ)⁻¹) atTop (𝓝 u) := by
    simpa using tendsto_const_nhds.sub
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hinv tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    have hlow : (n : ℝ) * u - 1 ≤ (⌊(n : ℝ) * u⌋₊ : ℝ) := (Nat.sub_one_lt_floor _).le
    calc u - (n : ℝ)⁻¹ = ((n : ℝ) * u - 1) / (n : ℝ) := by field_simp [hn_pos.ne']
      _ ≤ (⌊(n : ℝ) * u⌋₊ : ℝ) / (n : ℝ) := div_le_div_of_nonneg_right hlow hn_pos.le
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    have hhigh : (⌊(n : ℝ) * u⌋₊ : ℝ) ≤ (n : ℝ) * u := Nat.floor_le (by positivity)
    calc (⌊(n : ℝ) * u⌋₊ : ℝ) / (n : ℝ)
        ≤ ((n : ℝ) * u) / (n : ℝ) := div_le_div_of_nonneg_right hhigh hn_pos.le
      _ = u := mul_div_cancel_left₀ u hn_pos.ne'

private lemma tendsto_floor_sub_div {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    Tendsto (fun n : ℕ ↦ ((⌊(n : ℝ) * t⌋₊ - ⌊(n : ℝ) * s⌋₊ : ℕ) : ℝ) / (n : ℝ))
      atTop (𝓝 (t - s)) := by
  refine ((tendsto_floor_mul_div (hs.trans hst)).sub (tendsto_floor_mul_div hs)).congr fun n ↦ ?_
  rw [Nat.cast_sub (Nat.floor_le_floor (mul_le_mul_of_nonneg_left hst (Nat.cast_nonneg n))),
    sub_div]

private lemma tendsto_floor_sub_atTop {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) :
    Tendsto (fun n : ℕ ↦ ⌊(n : ℝ) * t⌋₊ - ⌊(n : ℝ) * s⌋₊) atTop atTop := by
  rw [tendsto_atTop_atTop]; intro K
  have hlin : Tendsto (fun n : ℕ ↦ (n : ℝ) * (t - s)) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const (sub_pos.mpr hst)
  obtain ⟨N, hN⟩ := tendsto_atTop_atTop.mp hlin ((K : ℝ) + 1)
  refine ⟨N, fun n hn ↦ ?_⟩
  have h1 : (K : ℝ) + 1 ≤ (n : ℝ) * t - (n : ℝ) * s := by linarith [hN n hn]
  have h2 : (n : ℝ) * t - 1 < (⌊(n : ℝ) * t⌋₊ : ℝ) := Nat.sub_one_lt_floor _
  have h3 : (⌊(n : ℝ) * s⌋₊ : ℝ) ≤ (n : ℝ) * s := Nat.floor_le (by positivity)
  have hcast : ((⌊(n : ℝ) * s⌋₊ + K : ℕ) : ℝ) < (⌊(n : ℝ) * t⌋₊ : ℝ) := by push_cast; linarith
  have hnat : ⌊(n : ℝ) * s⌋₊ + K < ⌊(n : ℝ) * t⌋₊ := Nat.cast_lt.mp hcast
  omega

private lemma isRegroupedLindeberg_rademacherSeq_quartic (q : ℕ → ℕ) {Δ : ℕ → ℕ}
    (hΔ : Tendsto Δ atTop atTop) :
    IsRegroupedLindeberg rademacherSeq rademacherSampleMeasure q Δ
      (fun n ↦ quarticBlockLen (Δ n)) (fun n ↦ Δ n / quarticBlockLen (Δ n)) := by
  rw [isRegroupedLindeberg_iff]; intro ε hε
  refine tendsto_const_nhds.congr' ?_
  have hl_tend : Tendsto (fun n ↦ (quarticBlockLen (Δ n) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_quarticBlockLen_atTop hΔ)
  filter_upwards [hΔ (Ici_mem_atTop 1), hl_tend (Ioi_mem_atTop (ε⁻¹))] with n hn1 hln
  symm
  suffices hsum0 : ∑ j ∈ Finset.Icc 1 (Δ n / quarticBlockLen (Δ n)),
      ∫ ω in {ω | ε * regroupedTotalStdDev rademacherSeq rademacherSampleMeasure (q n)
        (quarticBlockLen (Δ n)) (Δ n / quarticBlockLen (Δ n)) ≤
          |regroupedBlock rademacherSeq (q n) (quarticBlockLen (Δ n)) j ω|},
        |regroupedBlock rademacherSeq (q n) (quarticBlockLen (Δ n)) j ω| ^ 2
        ∂rademacherSampleMeasure = 0 by rw [hsum0, mul_zero]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  let l := quarticBlockLen (Δ n)
  let m := Δ n / l
  have hml_ge : l ^ 4 ≤ m * l := by
    simpa [pow_succ] using Nat.mul_le_mul_right l (cube_quarticBlockLen_le_div hn1)
  have hstd_ge : (l : ℝ) ^ 2 ≤
      regroupedTotalStdDev rademacherSeq rademacherSampleMeasure (q n) l m := by
    rw [regroupedTotalStdDev_def, regroupedTotalVar_eq_mul_of_const isCenteredSeq_rademacherSeq
      isL2Seq_rademacherSeq isIndepSeq_rademacherSeq
      (fun k _ ↦ termSecondMoment_rademacherSeq k), mul_one]
    have h4 : ((l : ℝ) ^ 2) ^ 2 ≤ ((m * l : ℕ) : ℝ) := by
      calc ((l : ℝ) ^ 2) ^ 2 = ((l ^ 4 : ℕ) : ℝ) := by push_cast; ring
        _ ≤ ((m * l : ℕ) : ℝ) := Nat.cast_le.mpr hml_ge
    exact (Real.sqrt_sq (by positivity : 0 ≤ (l : ℝ) ^ 2)) ▸ Real.sqrt_le_sqrt h4
  have hεl : 1 < ε * (l : ℝ) := by
    have hgt : ε⁻¹ < (l : ℝ) := hln
    linarith [(inv_lt_iff_one_lt_mul₀ hε).mp hgt]
  have hl_pos : 0 < (l : ℝ) := Nat.cast_pos.mpr (quarticBlockLen_pos (Δ n))
  have hthresh : (l : ℝ) <
      ε * regroupedTotalStdDev rademacherSeq rademacherSampleMeasure (q n) l m := by
    calc (l : ℝ) = 1 * (l : ℝ) := (one_mul _).symm
      _ < (ε * (l : ℝ)) * (l : ℝ) := mul_lt_mul_of_pos_right hεl hl_pos
      _ = ε * (l : ℝ) ^ 2 := by ring
      _ ≤ ε * regroupedTotalStdDev rademacherSeq rademacherSampleMeasure (q n) l m :=
        mul_le_mul_of_nonneg_left hstd_ge hε.le
  have hsub : {ω | ε * regroupedTotalStdDev rademacherSeq rademacherSampleMeasure (q n) l m ≤
      |regroupedBlock rademacherSeq (q n) l j ω|} ⊆
      {ω | ¬ |regroupedBlock rademacherSeq (q n) l j ω| ≤ (l : ℝ)} :=
    fun ω (hω : _ ≤ _) (hle : _ ≤ _) ↦ by linarith
  exact setIntegral_measure_zero _
    (measure_mono_null hsub (ae_iff.mp (ae_abs_regroupedBlock_rademacherSeq_le (q n) l j)))

private lemma tendsto_movingLindebergRatio_rademacherSeq (p : ℕ → ℕ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (movingLindebergRatio rademacherSeq rademacherSampleMeasure p ε) atTop (𝓝 0) := by
  refine tendsto_const_nhds.congr' ?_
  have hsqrt : Tendsto (fun n : ℕ ↦ √(n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hsqrt (Ioi_mem_atTop ε⁻¹)] with n hn
  symm; rw [movingLindebergRatio_def]
  suffices hsum0 : ∑ k ∈ Finset.Ioc (p n) (p n + n),
      ∫ ω in {ω | ε * movingStdDev rademacherSeq rademacherSampleMeasure p n ≤
        |rademacherSeq k ω|}, rademacherSeq k ω ^ 2 ∂rademacherSampleMeasure = 0 by
    rw [hsum0, mul_zero]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  have hmstd : movingStdDev rademacherSeq rademacherSampleMeasure p n = √(n : ℝ) := by
    rw [movingStdDev_def, movingVar_eq_mul_of_const isCenteredSeq_rademacherSeq
      isL2Seq_rademacherSeq isIndepSeq_rademacherSeq
      (fun j _ ↦ termSecondMoment_rademacherSeq j), mul_one]
  have hgt : 1 < ε * movingStdDev rademacherSeq rademacherSampleMeasure p n := by
    have hgt0 : ε⁻¹ < √(n : ℝ) := hn
    rw [hmstd]; linarith [(inv_lt_iff_one_lt_mul₀ hε).mp hgt0]
  have hsub : {ω | ε * movingStdDev rademacherSeq rademacherSampleMeasure p n ≤
      |rademacherSeq k ω|} ⊆ {ω | ¬ |rademacherSeq k ω| = 1} :=
    fun ω (hω : _ ≤ _) (h1 : _ = _) ↦ by linarith
  exact setIntegral_measure_zero _
    (measure_mono_null hsub (ae_iff.mp (ae_abs_rademacherSeq_eq_one k)))

end RademacherHelpers

/-- Eventually `0 < partialStdDev rademacherSeq rademacherSampleMeasure n`. -/
theorem eventually_partialStdDev_rademacherSeq_pos :
    ∀ᶠ n in atTop, 0 < partialStdDev rademacherSeq rademacherSampleMeasure n := by
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [partialStdDev_def, partialVar_eq_mul_of_const isCenteredSeq_rademacherSeq
    isL2Seq_rademacherSeq isIndepSeq_rademacherSeq (fun k _ ↦ termSecondMoment_rademacherSeq k),
    mul_one]
  exact Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)

/-- `rademacherSeq` and `unanchoredLinearProfile` satisfy `HasLiteralTwoIntervalVarProfile`
(for all `0 < s₁ < s₂ ≤ t₁ < t₂ ≤ 1`). -/
theorem hasLiteralTwoIntervalVarProfile_rademacherSeq :
    HasLiteralTwoIntervalVarProfile rademacherSeq rademacherSampleMeasure
      unanchoredLinearProfile := by
  rw [hasLiteralTwoIntervalVarProfile_iff]
  refine ⟨measurable_unanchoredLinearProfile, fun s₁ s₂ t₁ t₂ hs₁ hs₁₂ hst ht₁₂ _ ↦ ?_⟩
  have hs₂ : 0 < s₂ := hs₁.trans hs₁₂
  have ht₁ : 0 < t₁ := hs₂.trans_le hst
  have ht₂ : 0 < t₂ := ht₁.trans ht₁₂
  have ha_eq : (unanchoredLinearProfile s₂ - unanchoredLinearProfile s₁) +
      (unanchoredLinearProfile t₂ - unanchoredLinearProfile t₁) = (s₂ - s₁) + (t₂ - t₁) := by
    rw [unanchoredLinearProfile_of_pos hs₁, unanchoredLinearProfile_of_pos hs₂,
      unanchoredLinearProfile_of_pos ht₁, unanchoredLinearProfile_of_pos ht₂]; ring
  rw [ha_eq]
  have hlim := (tendsto_floor_sub_div hs₁.le hs₁₂.le).add (tendsto_floor_sub_div ht₁.le ht₁₂.le)
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n _
  have hle1 : ⌊(n : ℝ) * s₁⌋₊ ≤ ⌊(n : ℝ) * s₂⌋₊ :=
    Nat.floor_le_floor (mul_le_mul_of_nonneg_left hs₁₂.le (Nat.cast_nonneg n))
  have hle2 : ⌊(n : ℝ) * s₂⌋₊ ≤ ⌊(n : ℝ) * t₁⌋₊ :=
    Nat.floor_le_floor (mul_le_mul_of_nonneg_left hst (Nat.cast_nonneg n))
  have hle3 : ⌊(n : ℝ) * t₁⌋₊ ≤ ⌊(n : ℝ) * t₂⌋₊ :=
    Nat.floor_le_floor (mul_le_mul_of_nonneg_left ht₁₂.le (Nat.cast_nonneg n))
  let I₁ := Finset.Ioc ⌊(n : ℝ) * s₁⌋₊ ⌊(n : ℝ) * s₂⌋₊
  let I₂ := Finset.Ioc ⌊(n : ℝ) * t₁⌋₊ ⌊(n : ℝ) * t₂⌋₊
  have hdisj : Disjoint I₁ I₂ := Finset.Ioc_disjoint_Ioc_of_le hle2
  have hfn : (fun ω ↦ shiftedSum rademacherSeq ⌊(n : ℝ) * s₁⌋₊
        (⌊(n : ℝ) * s₂⌋₊ - ⌊(n : ℝ) * s₁⌋₊) ω +
      shiftedSum rademacherSeq ⌊(n : ℝ) * t₁⌋₊ (⌊(n : ℝ) * t₂⌋₊ - ⌊(n : ℝ) * t₁⌋₊) ω) =
      ∑ k ∈ I₁ ∪ I₂, rademacherSeq k := by
    ext ω
    rw [shiftedSum_def, shiftedSum_def, Nat.add_sub_of_le hle1, Nat.add_sub_of_le hle3,
      Finset.sum_apply, Finset.sum_union hdisj]
  have h1le : ∀ k ∈ I₁ ∪ I₂, 1 ≤ k := fun k hk ↦ by
    rcases Finset.mem_union.mp hk with hk1 | hk1
    · simp only [I₁, Finset.mem_Ioc] at hk1; omega
    · simp only [I₂, Finset.mem_Ioc] at hk1; omega
  have hvar : ProbabilityTheory.variance (∑ k ∈ I₁ ∪ I₂, rademacherSeq k)
      rademacherSampleMeasure =
      ((⌊(n : ℝ) * s₂⌋₊ - ⌊(n : ℝ) * s₁⌋₊ : ℕ) : ℝ) +
        ((⌊(n : ℝ) * t₂⌋₊ - ⌊(n : ℝ) * t₁⌋₊ : ℕ) : ℝ) := by
    rw [IndepFun.variance_sum]
    · have h1 : ∀ k ∈ I₁ ∪ I₂,
          ProbabilityTheory.variance (rademacherSeq k) rademacherSampleMeasure = 1 := fun k hk ↦ by
        rw [variance_eq_termSecondMoment isCenteredSeq_rademacherSeq isL2Seq_rademacherSeq
          (h1le k hk), termSecondMoment_rademacherSeq]
      rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_union_of_disjoint hdisj,
        Nat.card_Ioc, Nat.card_Ioc, nsmul_one, Nat.cast_add]
    · exact fun k hk ↦ isL2Seq_rademacherSeq.memLp (h1le k hk)
    · exact fun i hi j hj hij ↦ isIndepSeq_rademacherSeq.indepFun (h1le i hi) (h1le j hj) hij
  rw [hfn, hvar, partialVar_eq_mul_of_const isCenteredSeq_rademacherSeq isL2Seq_rademacherSeq
    isIndepSeq_rademacherSeq (fun k _ ↦ termSecondMoment_rademacherSeq k), mul_one, add_div]

/-- `unanchoredLinearProfile` fails the anchored profile predicate `HasTwoIntervalVarProfile`
because evaluating at `s₁ = 0` forces `a 1 = 1` whereas `unanchoredLinearProfile 1 = 2`. -/
theorem not_hasTwoIntervalVarProfile_rademacherSeq :
    ¬ HasTwoIntervalVarProfile rademacherSeq rademacherSampleMeasure unanchoredLinearProfile := by
  intro ha
  have hne : ∀ᶠ n in atTop, partialVar rademacherSeq rademacherSampleMeasure n ≠ 0 := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [partialVar_eq_mul_of_const isCenteredSeq_rademacherSeq isL2Seq_rademacherSeq
      isIndepSeq_rademacherSeq (fun k _ ↦ termSecondMoment_rademacherSeq k), mul_one]
    exact Nat.cast_ne_zero.mpr (by omega)
  have ha1 := ha.hasVarianceProfile.apply_one hne
  rw [unanchoredLinearProfile_of_pos zero_lt_one] at ha1
  norm_num at ha1

/-- `partialSumProcess` of `rademacherSeq` fails `TendstoFDDTimeChangedWiener` for
`unanchoredLinearProfile`. -/
theorem not_tendstoFDDTimeChangedWiener_rademacherSeq :
    ¬ TendstoFDDTimeChangedWiener (partialSumProcess rademacherSeq rademacherSampleMeasure)
      rademacherSampleMeasure unanchoredLinearProfile := by
  intro hfdd
  have hW_pre : IsPreBrownianReal ProbabilityTheory.gluedWienerProcess
      ProbabilityTheory.stdWienerInfinitePi :=
    ProbabilityTheory.isPreBrownianReal_gluedWienerProcess
  have hfdd1 := (hfdd.tendstoInDistribution ProbabilityTheory.stdWienerInfinitePi hW_pre
    1 (fun _ ↦ (1 : ℝ)) fun _ ↦ ⟨zero_le_one, le_rfl⟩).continuous_comp
      (continuous_apply (0 : Fin 1))
  have hproc1 : (fun n ω ↦ partialSumProcess rademacherSeq rademacherSampleMeasure n 1 ω) =
      fun n ω ↦ movingSum rademacherSeq (fun _ ↦ 0) n ω /
        movingStdDev rademacherSeq rademacherSampleMeasure (fun _ ↦ 0) n := by
    ext n ω
    rw [partialSumProcess_eq_div, mul_one, Nat.floor_natCast, movingSum_zero_shift,
      movingStdDev_zero_shift]
  have hclt1 : TendstoInDistribution
      (fun n ↦ (fun x : Fin 1 → ℝ ↦ x 0) ∘
        fun ω (_ : Fin 1) ↦ partialSumProcess rademacherSeq rademacherSampleMeasure n 1 ω)
      atTop id (fun _ ↦ rademacherSampleMeasure) (gaussianReal 0 1) := by
    change TendstoInDistribution
      (fun n ω ↦ partialSumProcess rademacherSeq rademacherSampleMeasure n 1 ω)
      atTop id (fun _ ↦ rademacherSampleMeasure) (gaussianReal 0 1)
    rw [hproc1]
    exact tendstoInDistribution_movingSum_zero_shift_of_iid isIIDSample_rademacherSeq
      isCenteredSeq_rademacherSeq isL2Seq_rademacherSeq zero_lt_one
      (fun k _ ↦ termSecondMoment_rademacherSeq k) (gaussianReal 0 1)
      ⟨measurable_id.aemeasurable, Measure.map_id⟩
  have hmap_eq := tendstoInDistribution_unique _ hclt1 hfdd1
  have ha1_nn : Real.toNNReal (unanchoredLinearProfile 1) = 2 := by
    ext; rw [unanchoredLinearProfile_of_pos zero_lt_one]; norm_num
  have hW_map : ProbabilityTheory.stdWienerInfinitePi.map
      ((fun x : Fin 1 → ℝ ↦ x 0) ∘ fun ω' (_ : Fin 1) ↦
        ProbabilityTheory.gluedWienerProcess (Real.toNNReal (unanchoredLinearProfile 1)) ω') =
      gaussianReal 0 2 := by
    change ProbabilityTheory.stdWienerInfinitePi.map
      (ProbabilityTheory.gluedWienerProcess (Real.toNNReal (unanchoredLinearProfile 1))) =
      gaussianReal 0 2
    rw [ha1_nn, (hW_pre.hasLaw_eval 2).map_eq]
  rw [Measure.map_id, hW_map] at hmap_eq
  have hvar_eq : ProbabilityTheory.variance id (gaussianReal 0 1) =
      ProbabilityTheory.variance id (gaussianReal 0 2) := congrArg _ hmap_eq
  simp only [variance_id_gaussianReal, NNReal.coe_one, NNReal.coe_ofNat] at hvar_eq
  norm_num at hvar_eq

/-- **Counterexample to finite-dimensional Wiener convergence under unanchored strictly positive
two-interval variance profiles**: there exists a probability space `(Ω, P)`, a centered `L²`
mutually independent (hence positively associated) sequence `X`, a measurable monotone function
`a : ℝ → ℝ` with `a 0 = 0`, and full/window block decompositions satisfying every standing,
variance-profile (`HasLiteralTwoIntervalVarProfile`), block-decomposition, and moving/regrouped
Lindeberg hypothesis, while `TendstoFDDTimeChangedWiener (partialSumProcess X P) P a` fails. -/
theorem exists_counterexample_literalTwoIntervalVarProfile_invariance :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : ℕ → Ω → ℝ) (a : ℝ → ℝ) (l₀ m₀ r₀ : ℕ → ℕ),
      Measurable a ∧ Monotone a ∧ a 0 = 0 ∧
      IsCenteredSeq X P ∧ IsL2Seq X P ∧ IsIndepSeq X P ∧ IsAssociatedSeq X P ∧
      (∀ᶠ n in atTop, 0 < partialStdDev X P n) ∧ HasLiteralTwoIntervalVarProfile X P a ∧
      IsBlockDecomp l₀ m₀ r₀ ∧ CondH0 X P (fun _ ↦ 0) id l₀ ∧
      CondHa X P (fun _ ↦ 0) id l₀ m₀ ∧ CondHab X P (fun _ ↦ 0) id l₀ m₀ ∧
      CondHb X P (fun _ ↦ 0) id l₀ m₀ ∧ IsRegroupedLindeberg X P (fun _ ↦ 0) id l₀ m₀ ∧
      IsFullLindeberg X P ∧
      (∀ (p : ℕ → ℕ) (ε : ℝ), 0 < ε → Tendsto (movingLindebergRatio X P p ε) atTop (𝓝 0)) ∧
      (∀ ⦃s t : ℝ⦄, 0 ≤ s → s < t → t ≤ 1 →
        ∃ l m r : ℕ → ℕ,
          let q := fun n : ℕ ↦ ⌊(n : ℝ) * s⌋₊
          let Δ := fun n : ℕ ↦ ⌊(n : ℝ) * t⌋₊ - ⌊(n : ℝ) * s⌋₊
          IsWindowBlockDecomp Δ l m r ∧ CondH0 X P q Δ l ∧ CondHa X P q Δ l m ∧
          CondHab X P q Δ l m ∧ CondHb X P q Δ l m ∧ IsRegroupedLindeberg X P q Δ l m) ∧
      ¬ TendstoFDDTimeChangedWiener (partialSumProcess X P) P a := by
  refine ⟨ℕ → ℝ, inferInstance, rademacherSampleMeasure, inferInstance, rademacherSeq,
    unanchoredLinearProfile, quarticBlockLen, fun n ↦ n / quarticBlockLen n,
    fun n ↦ n % quarticBlockLen n, measurable_unanchoredLinearProfile,
    monotone_unanchoredLinearProfile, unanchoredLinearProfile_zero, isCenteredSeq_rademacherSeq,
    isL2Seq_rademacherSeq, isIndepSeq_rademacherSeq, isAssociatedSeq_rademacherSeq,
    eventually_partialStdDev_rademacherSeq_pos, hasLiteralTwoIntervalVarProfile_rademacherSeq,
    isBlockDecomp_quarticBlockLen,
    condH0_quarticBlockLen_of_const isCenteredSeq_rademacherSeq isL2Seq_rademacherSeq
      isIndepSeq_rademacherSeq zero_lt_one (fun k _ ↦ termSecondMoment_rademacherSeq k)
      (fun _ ↦ 0) tendsto_id,
    condHa_quarticBlockLen_of_const isCenteredSeq_rademacherSeq isL2Seq_rademacherSeq
      isIndepSeq_rademacherSeq zero_lt_one (fun k _ ↦ termSecondMoment_rademacherSeq k)
      (fun _ ↦ 0) tendsto_id,
    condHab_quarticBlockLen_of_const isCenteredSeq_rademacherSeq isL2Seq_rademacherSeq
      isIndepSeq_rademacherSeq zero_lt_one (fun k _ ↦ termSecondMoment_rademacherSeq k)
      (fun _ ↦ 0) tendsto_id,
    condHb_quarticBlockLen_of_const isCenteredSeq_rademacherSeq isL2Seq_rademacherSeq
      isIndepSeq_rademacherSeq zero_lt_one (fun k _ ↦ termSecondMoment_rademacherSeq k)
      (fun _ ↦ 0) tendsto_id,
    isRegroupedLindeberg_rademacherSeq_quartic (fun _ ↦ 0) tendsto_id,
    isFullLindeberg_iff.mpr fun ε hε ↦ tendsto_movingLindebergRatio_rademacherSeq (fun _ ↦ 0) hε,
    fun p ε hε ↦ tendsto_movingLindebergRatio_rademacherSeq p hε,
    fun s t hs hst _ ↦ ?_,
    not_tendstoFDDTimeChangedWiener_rademacherSeq⟩
  let Δ : ℕ → ℕ := fun n ↦ ⌊(n : ℝ) * t⌋₊ - ⌊(n : ℝ) * s⌋₊
  have hΔ : Tendsto Δ atTop atTop := tendsto_floor_sub_atTop hs hst
  exact ⟨fun n ↦ quarticBlockLen (Δ n), fun n ↦ Δ n / quarticBlockLen (Δ n),
    fun n ↦ Δ n % quarticBlockLen (Δ n), isWindowBlockDecomp_quarticBlockLen hΔ,
    condH0_quarticBlockLen_of_const isCenteredSeq_rademacherSeq isL2Seq_rademacherSeq
      isIndepSeq_rademacherSeq zero_lt_one (fun k _ ↦ termSecondMoment_rademacherSeq k) _ hΔ,
    condHa_quarticBlockLen_of_const isCenteredSeq_rademacherSeq isL2Seq_rademacherSeq
      isIndepSeq_rademacherSeq zero_lt_one (fun k _ ↦ termSecondMoment_rademacherSeq k) _ hΔ,
    condHab_quarticBlockLen_of_const isCenteredSeq_rademacherSeq isL2Seq_rademacherSeq
      isIndepSeq_rademacherSeq zero_lt_one (fun k _ ↦ termSecondMoment_rademacherSeq k) _ hΔ,
    condHb_quarticBlockLen_of_const isCenteredSeq_rademacherSeq isL2Seq_rademacherSeq
      isIndepSeq_rademacherSeq zero_lt_one (fun k _ ↦ termSecondMoment_rademacherSeq k) _ hΔ,
    isRegroupedLindeberg_rademacherSeq_quartic _ hΔ⟩

end Papers.arxiv_2108_10906
