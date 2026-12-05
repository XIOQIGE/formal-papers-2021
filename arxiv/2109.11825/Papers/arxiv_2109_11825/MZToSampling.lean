module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karlheinz Gröchenig, Joaquim Ortega-Cerdà,
   "Marcinkiewicz-Zygmund inequalities for polynomials in Fock space", arXiv:2109.11825,
   https://arxiv.org/abs/2109.11825, DOI: https://doi.org/10.1007/s00209-022-03087-4. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_11825.SamplingToMZ
public import Papers.arxiv_2109_11825.WeakLimit

import PaperLib.Analysis.SeipSamplingInterpolation.CarlesonMeasure
import PaperLib.Analysis.SeipSamplingInterpolation.WeylTranslation
import PaperLib.Analysis.SpecialFunctions.StirlingGamma
import PaperLib.Analysis.SpecialFunctions.UpperGammaAsymptotics

/-!
# From Marcinkiewicz–Zygmund Families to Fock Sampling Sets

This module formalizes Section 5 (and Theorem `tmintro1` (ii) of Section 1) of Karlheinz Gröchenig
and Joaquim Ortega-Cerdà (*Marcinkiewicz-Zygmund Inequalities for Polynomials in Fock Space*,
`arXiv:2109.11825`) in `namespace Papers.arxiv_2109_11825`:

1. **Exterior distribution bound (`distr` (i), `eq:w13`)**: polynomial reproducing kernel diagonal
   bound `‖k_{n, z}‖ ^ 2 ≤ ((n + 1) / (1 - ε) ^ n) * ((π * ‖z‖ ^ 2) ^ n / n!)` for `0 ≤ ε < 1` and
   `n * (1 - ε) ≤ π * ‖z‖ ^ 2`, and the resulting exterior cardinality estimate
   `#(Λ n ∩ {z | σ ≤ ‖z‖}) ≤ B * (n + 1) / (1 - ε) ^ n` (and on `(closedBall 0 σ)ᶜ`).
2. **Local disk counts and uniform relative separation (`distr` (ii))**: uniform closed-disk
   cardinality bound `#(Λ n ∩ closedBall z ρ) ≤ 4 * B * exp (π * ρ ^ 2)` for disks inside
   `closedBall 0 σ_n` (`π * σ_n ^ 2 = n * (1 - ε)`), and uniform decomposition of
   `Λ n ∩ closedBall 0 σ_n` into at most `L` `δ`-uniformly discrete subsets.
3. **Transition-region distribution remark**: cardinality bound
   `#(Λ n ∩ C_{n, τ}) ≤ C * √n * exp (τ ^ 2 / 2)` on the annulus
   `C_{n, τ} = {z | n - √n * τ ≤ π * ‖z‖ ^ 2 ≤ n + √n * τ}`.
4. **Weak limits of Marcinkiewicz–Zygmund families are Fock sampling sets (`mzsampa`,
   `tmintro1` (ii))**: every weak or subsequential weak limit `Λ` of a Marcinkiewicz–Zygmund family
   `Λseq` for `fockPolySubspace n` is a sampling set for `BargmannFockSpace Real.pi`.

## Main declarations

Inside `namespace Papers.arxiv_2109_11825`:

- `fockPolyKernelVal_diag_le_of_le`, `ncard_inter_ge_norm_le_of_isMZFamily`,
  `ncard_inter_compl_closedBall_le_of_isMZFamily`
- `ncard_inter_closedBall_le_of_isMZFamily`, `exists_iUnion_uniformlyDiscrete_of_isMZFamily`
- `ncard_inter_transition_annulus_le_of_isMZFamily`
- `exists_isSamplingSet_of_isMZFamily_of_isSubseqWeakLimit`,
  `exists_isSamplingSet_of_isMZFamily_of_isWeakLimit`

## Source correspondence

From `mz-fock-final.tex` (Section 1 lines 152–153 and Section 5
lines 870–1303), inside `namespace Papers.arxiv_2109_11825`:

- `` and `` (i):
  `fockPolyKernelVal_diag_le_of_le`, `ncard_inter_ge_norm_le_of_isMZFamily`,
  `ncard_inter_compl_closedBall_le_of_isMZFamily`.
- `` (ii):
  `ncard_inter_closedBall_le_of_isMZFamily`, `exists_iUnion_uniformlyDiscrete_of_isMZFamily`.
- Section 5 transition-region remark (lines 1091–1097):
  `ncard_inter_transition_annulus_le_of_isMZFamily`.
- `` and `` (ii):
  `exists_isSamplingSet_of_isMZFamily_of_isSubseqWeakLimit`,
  `exists_isSamplingSet_of_isMZFamily_of_isWeakLimit`.

## Formalization Notes

- In `mz-fock-final.tex` (lines 1033 and 1046–1047, proof of Lemma `` (ii)), the
  display `|\Gamma(n+1, \pi \bar z \lambda)|^2 / n! \geq 1/4` omits the square on `n!`, and
  bounding `|\Gamma(n+1, \pi \bar z \lambda) / n!| \geq 1/2` via Lemma `` uses
  `Q(n+1, \pi |z|^2) \to 1` (e.g., `Q \geq 3/4` from Proposition `` (iii)) rather
  than only `Q \geq 1/2`.
- In `mz-fock-final.tex` (line 1232, proof of Theorem ``), the citation
  `Lemma~\ref{distr}(ii)` for `#(\Lambda_n \cap B_{\sigma_n}^c)` refers to item (i) of
  Lemma ``.
- In `mz-fock-final.tex` (lines 1261–1272, proof of Theorem ``), the factor of `2`
  in front of `A_n` from `\eqref{eq:fin2}` (line 1181) is dropped in the final line, so the lower
  sampling constant obtained from this estimate is `A / (4 K)` rather than `A / (2 K)`.
- The un-subsequenced multiplicity limit `\eqref{eq:fin1}` (lines 1108–1116) is avoided here by
  using the upper-bound inequality `IsWeakLimit.eventually_sum_le_of_finite_union_uniformlyDiscrete`
  (see `Papers.arxiv_2109_11825.WeakLimit` for the multiplicity-limit counterexample).
-/

public noncomputable section

namespace Papers.arxiv_2109_11825

open Complex
open MeasureTheory Filter Metric Set TopologicalSpace Topology InnerProductSpace
open scoped Real ENNReal ComplexConjugate

/-! ### Private analytic, combinatorial, and summation helpers -/

private lemma pow_div_factorial_le_of_le {x : ℝ} {k n : ℕ} (hkn : k ≤ n) (hnx : (n : ℝ) ≤ x) :
    x ^ k / (k.factorial : ℝ) ≤ x ^ n / (n.factorial : ℝ) := by
  have hx0 : 0 ≤ x := (Nat.cast_nonneg n).trans hnx
  induction hkn with
  | refl => exact le_rfl
  | @step m _ ih =>
    have hstep : x ^ m / (m.factorial : ℝ) ≤ x ^ (m + 1) / ((m + 1).factorial : ℝ) := by
      rw [pow_succ, Nat.factorial_succ, Nat.cast_mul, mul_comm ((m + 1 : ℕ) : ℝ),
        mul_div_mul_comm]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left
        ((one_le_div (Nat.cast_pos.mpr (Nat.succ_pos m))).mpr (by exact_mod_cast hnx))
        (div_nonneg (pow_nonneg hx0 m) (Nat.cast_nonneg _))
    exact (ih (le_trans (by exact_mod_cast Nat.le_succ m) hnx)).trans hstep

private lemma norm_fockMonomial_sq_apply (n : ℕ) (z : ℂ) :
    ‖fockMonomial Real.pi n z‖ ^ 2 = (Real.pi * ‖z‖ ^ 2) ^ n / (n.factorial : ℝ) := by
  rw [fockMonomial_apply, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    mul_pow, Real.sq_sqrt (by positivity), norm_pow, mul_pow, ← pow_mul, mul_comm n 2, pow_mul,
    div_mul_eq_mul_div]

private lemma tsum_subtype_eq_sum_toFinset {S : Set ℂ} (hfin : S.Finite) (g : ℂ → ℝ) :
    (∑' x : S, g x) = ∑ x ∈ hfin.toFinset, g x := by
  classical
  let _ : Fintype S := hfin.fintype
  rw [tsum_fintype]
  exact Finset.sum_bij (fun (x : S) _ ↦ (x : ℂ)) (fun x _ ↦ hfin.mem_toFinset.mpr x.2)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun z hz ↦ ⟨⟨z, hfin.mem_toFinset.mp hz⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)

private lemma ncard_inter_le_of_pointwise_lower_bound {n : ℕ} {S U : Set ℂ} {A B c : ℝ}
    (hS : RKHS.IsSamplingSet (fockPolySubspace n) S A B) (p : fockPolySubspace n)
    (hp : ‖p‖ = 1) (hc : 0 < c)
    (hlow : ∀ z ∈ S ∩ U, c ≤ ‖(p : ℂ → ℂ) z‖ ^ 2 / ‖RKHS.scalarKer (fockPolySubspace n) z‖ ^ 2) :
    (S ∩ U).Finite ∧ ((S ∩ U).ncard : ℝ) ≤ B / c := by
  classical
  have hfinS : S.Finite := finite_of_isSamplingSet_fockPolySubspace hS
  have hfinU : (S ∩ U).Finite := hfinS.subset Set.inter_subset_left
  refine ⟨hfinU, (le_div_iff₀ hc).mpr ?_⟩
  have hupp := (RKHS.isSamplingSet_iff.mp hS).2.2.2 p |>.2.2
  rw [hp, one_pow, mul_one,
    tsum_subtype_eq_sum_toFinset hfinS
      (g := fun z ↦ ‖(p : ℂ → ℂ) z‖ ^ 2 / ‖RKHS.scalarKer (fockPolySubspace n) z‖ ^ 2)] at hupp
  calc ((S ∩ U).ncard : ℝ) * c
      = ∑ _z ∈ hfinU.toFinset, c := by
        rw [Finset.sum_const, nsmul_eq_mul, Set.ncard_eq_toFinset_card _ hfinU]
    _ ≤ ∑ z ∈ hfinU.toFinset,
          ‖(p : ℂ → ℂ) z‖ ^ 2 / ‖RKHS.scalarKer (fockPolySubspace n) z‖ ^ 2 :=
        Finset.sum_le_sum fun z hz ↦ hlow z (hfinU.mem_toFinset.mp hz)
    _ ≤ ∑ z ∈ hfinS.toFinset,
          ‖(p : ℂ → ℂ) z‖ ^ 2 / ‖RKHS.scalarKer (fockPolySubspace n) z‖ ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (fun z hz ↦ hfinS.mem_toFinset.mpr (hfinU.mem_toFinset.mp hz).1) fun _ _ _ ↦ by positivity
    _ ≤ B := hupp

private lemma factorial_lt_stirling_upper {n : ℕ} (hn : 1 ≤ n) :
    (n.factorial : ℝ) <
      Real.sqrt (2 * Real.pi) * Real.sqrt n * (n : ℝ) ^ n * Real.exp (-(n : ℝ)) *
        Real.exp (1 / 12) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hfac : (n.factorial : ℝ) = (n : ℝ) * Real.Gamma (n : ℝ) := by
    rw [← Real.Gamma_nat_eq_factorial, Real.Gamma_add_one hn_pos.ne']
  have hrpow : (n : ℝ) * (n : ℝ) ^ ((n : ℝ) - 1 / 2) = Real.sqrt n * (n : ℝ) ^ n := by
    nth_rw 1 [← Real.rpow_one (n : ℝ)]
    rw [← Real.rpow_add hn_pos,
      show (1 : ℝ) + ((n : ℝ) - 1 / 2) = 1 / 2 + (n : ℝ) by ring, Real.rpow_add hn_pos,
      ← Real.sqrt_eq_rpow, Real.rpow_natCast]
  have h12 : 1 / (12 * (n : ℝ)) ≤ 1 / 12 :=
    one_div_le_one_div_of_le (by norm_num)
      (by linarith [show (1 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn])
  have hst := mul_lt_mul_of_pos_left (Real.Gamma_lt_sqrt_two_pi_mul_rpow_exp hn_pos) hn_pos
  have hexp_le := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h12)
    (by positivity : 0 ≤ (n : ℝ) * (Real.sqrt (2 * Real.pi) * (n : ℝ) ^ ((n : ℝ) - 1 / 2) *
      Real.exp (-(n : ℝ))))
  have hrew : (n : ℝ) * (Real.sqrt (2 * Real.pi) * (n : ℝ) ^ ((n : ℝ) - 1 / 2) *
      Real.exp (-(n : ℝ)) * Real.exp (1 / 12)) =
      Real.sqrt (2 * Real.pi) * Real.sqrt n * (n : ℝ) ^ n * Real.exp (-(n : ℝ)) *
        Real.exp (1 / 12) := by
    calc (n : ℝ) * (Real.sqrt (2 * Real.pi) * (n : ℝ) ^ ((n : ℝ) - 1 / 2) *
            Real.exp (-(n : ℝ)) * Real.exp (1 / 12))
        = Real.sqrt (2 * Real.pi) * ((n : ℝ) * (n : ℝ) ^ ((n : ℝ) - 1 / 2)) *
            Real.exp (-(n : ℝ)) * Real.exp (1 / 12) := by ring
      _ = Real.sqrt (2 * Real.pi) * Real.sqrt n * (n : ℝ) ^ n * Real.exp (-(n : ℝ)) *
            Real.exp (1 / 12) := by rw [hrpow]; ring
  rw [hfac]
  exact hst.trans_le (by simpa only [← mul_assoc] using hexp_le.trans_eq (by
    simpa only [← mul_assoc] using hrew))

private lemma tendsto_sqrt_three_quarters_div_pi :
    Tendsto (fun n : ℕ ↦ Real.sqrt ((n : ℝ) * (3 / 4 : ℝ) / Real.pi)) atTop atTop := by
  have hlin : Tendsto (fun n : ℕ ↦ (n : ℝ) * (3 / 4 : ℝ) / Real.pi) atTop atTop :=
    (tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity : 0 < (3 / 4 : ℝ) / Real.pi)).congr
      fun n ↦ by ring
  exact Real.tendsto_sqrt_atTop.comp hlin

/-! ### 1. Lemma `distr` (i) — Kernel Diagonal Bound and Exterior Count (`eq:w13`) -/

/-- Polynomial reproducing kernel diagonal estimate: for `0 ≤ ε < 1` and
`n * (1 - ε) ≤ π * ‖z‖ ^ 2`,
`‖k_{n, z}‖ ^ 2 ≤ ((n + 1) / (1 - ε) ^ n) * ((π * ‖z‖ ^ 2) ^ n / n!)`. -/
theorem fockPolyKernelVal_diag_le_of_le (n : ℕ) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) {z : ℂ}
    (hz : (n : ℝ) * (1 - ε) ≤ Real.pi * ‖z‖ ^ 2) :
    ‖RKHS.scalarKer (fockPolySubspace n) z‖ ^ 2 ≤
      ((n : ℝ) + 1) / (1 - ε) ^ n * ((Real.pi * ‖z‖ ^ 2) ^ n / (n.factorial : ℝ)) := by
  have hc_pos : 0 < 1 - ε := sub_pos.mpr hε1
  set x : ℝ := Real.pi * ‖z‖ ^ 2
  have hx_le : x ≤ x / (1 - ε) :=
    (le_div_iff₀ hc_pos).mpr (mul_le_of_le_one_right (by positivity) (sub_le_self 1 hε0))
  rw [norm_scalarKer_fockPolySubspace_sq]
  calc ∑ k ∈ Finset.range (n + 1), x ^ k / (k.factorial : ℝ)
      ≤ ∑ k ∈ Finset.range (n + 1), (x / (1 - ε)) ^ k / (k.factorial : ℝ) :=
        Finset.sum_le_sum fun k _ ↦
          div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hx_le k) (Nat.cast_nonneg _)
    _ ≤ ∑ _k ∈ Finset.range (n + 1), (x / (1 - ε)) ^ n / (n.factorial : ℝ) :=
        Finset.sum_le_sum fun k hk ↦
          pow_div_factorial_le_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
            ((le_div_iff₀ hc_pos).mpr hz)
    _ = ((n : ℝ) + 1) / (1 - ε) ^ n * (x ^ n / (n.factorial : ℝ)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one, div_pow]
        ring

/-- Exterior cardinality bound (`{z | σ ≤ ‖z‖}` form): for an `(A, B)`-Marcinkiewicz–Zygmund
family `Λ` and `0 ≤ ε < 1`, whenever `n` is sufficiently large, `0 ≤ σ`, and
`π * σ ^ 2 = n * (1 - ε)`, `Λ n ∩ {z | σ ≤ ‖z‖}` is finite with cardinality at most
`B * (n + 1) / (1 - ε) ^ n`. -/
theorem ncard_inter_ge_norm_le_of_isMZFamily {Λ : ℕ → Set ℂ} {A B : ℝ}
    (hMZ : IsMZFamily Λ A B) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ σ : ℝ, 0 ≤ σ → Real.pi * σ ^ 2 = (n : ℝ) * (1 - ε) →
      ((Λ n ∩ {z : ℂ | σ ≤ ‖z‖}).Finite ∧
        ((Λ n ∩ {z : ℂ | σ ≤ ‖z‖}).ncard : ℝ) ≤ B * ((n : ℝ) + 1) / (1 - ε) ^ n) := by
  obtain ⟨n₀, hn₀⟩ := isMZFamily_iff.mp hMZ
  have hc_pos : 0 < 1 - ε := sub_pos.mpr hε1
  refine ⟨n₀, fun n hn σ hσ hσ_eq ↦ ?_⟩
  let pₙ : fockPolySubspace n := ⟨fockMonomial Real.pi n, fockMonomial_mem_fockPolySubspace le_rfl⟩
  have hres := ncard_inter_le_of_pointwise_lower_bound (U := {z : ℂ | σ ≤ ‖z‖}) (hn₀ n hn) pₙ
    ((orthonormal_fockMonomial (α := Real.pi)).1 n)
    (c := (1 - ε) ^ n / ((n : ℝ) + 1)) (by positivity) fun z hz ↦ ?_
  · refine ⟨hres.1, hres.2.trans_eq ?_⟩
    field_simp [(pow_pos hc_pos n).ne', (by positivity : (n : ℝ) + 1 ≠ 0)]
  · have hpi_ge : (n : ℝ) * (1 - ε) ≤ Real.pi * ‖z‖ ^ 2 := by
      rw [← hσ_eq]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hσ hz.2 2) Real.pi_pos.le
    have hp_val : ‖(pₙ : ℂ → ℂ) z‖ ^ 2 = (Real.pi * ‖z‖ ^ 2) ^ n / (n.factorial : ℝ) := by
      rw [← RKHS.coe_coe (fockPolySubspace n)]; exact norm_fockMonomial_sq_apply n z
    rw [hp_val, le_div_iff₀
      (lt_of_lt_of_le zero_lt_one (one_le_norm_scalarKer_fockPolySubspace_sq n z))]
    have hmul := mul_le_mul_of_nonneg_left (fockPolyKernelVal_diag_le_of_le n hε0 hε1 hpi_ge)
      (by positivity : 0 ≤ (1 - ε) ^ n / ((n : ℝ) + 1))
    rwa [← mul_assoc, div_mul_div_cancel₀ (by positivity : (n : ℝ) + 1 ≠ 0),
      div_self (pow_pos hc_pos n).ne', one_mul] at hmul

/-- Exterior cardinality bound (closed-ball complement form): for an `(A, B)`-Marcinkiewicz–Zygmund
family `Λ` and `0 ≤ ε < 1`, whenever `n` is sufficiently large, `0 ≤ σ`, and
`π * σ ^ 2 = n * (1 - ε)`, `Λ n ∩ (closedBall 0 σ)ᶜ` is finite with cardinality at most
`B * (n + 1) / (1 - ε) ^ n`. -/
theorem ncard_inter_compl_closedBall_le_of_isMZFamily {Λ : ℕ → Set ℂ} {A B : ℝ}
    (hMZ : IsMZFamily Λ A B) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ σ : ℝ, 0 ≤ σ → Real.pi * σ ^ 2 = (n : ℝ) * (1 - ε) →
      ((Λ n ∩ (Metric.closedBall (0 : ℂ) σ)ᶜ).Finite ∧
        ((Λ n ∩ (Metric.closedBall (0 : ℂ) σ)ᶜ).ncard : ℝ) ≤ B * ((n : ℝ) + 1) / (1 - ε) ^ n) := by
  obtain ⟨n₀, hn₀⟩ := ncard_inter_ge_norm_le_of_isMZFamily hMZ hε0 hε1
  refine ⟨n₀, fun n hn σ hσ hσ_eq ↦ ?_⟩
  obtain ⟨hfin, hcard⟩ := hn₀ n hn σ hσ hσ_eq
  have hsub : Λ n ∩ (Metric.closedBall (0 : ℂ) σ)ᶜ ⊆ Λ n ∩ {z : ℂ | σ ≤ ‖z‖} :=
    Set.inter_subset_inter_right _ fun z hz ↦ (not_le.mp (by simpa using hz)).le
  exact ⟨hfin.subset hsub, (Nat.cast_le.mpr (Set.ncard_le_ncard hsub hfin)).trans hcard⟩

/-! ### 2. Lemma `distr` (ii) — Local Disk Count and Uniform Relative Separation -/

private lemma norm_exp_pi_mul_conj_sq_div (z w : ℂ) :
    ‖Complex.exp ((Real.pi : ℂ) * z * starRingEnd ℂ w)‖ ^ 2 /
        (Real.exp (Real.pi * ‖z‖ ^ 2) * Real.exp (Real.pi * ‖w‖ ^ 2)) =
      Real.exp (-Real.pi * ‖z - w‖ ^ 2) := by
  rw [Complex.norm_exp, ← Real.exp_nat_mul, Nat.cast_ofNat, ← Real.exp_add, ← Real.exp_sub]
  congr 1
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im,
    Complex.sub_re, Complex.sub_im]
  ring

private lemma tendsto_exp_neg_mul_div_zero {C a k : ℝ} (ha : 0 < a) (hk : 0 < k) :
    Tendsto (fun n : ℕ ↦ C * Real.exp (-(a * (n : ℝ) / k))) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ ↦ -(a / k * (n : ℝ))) atTop atBot :=
    tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity))
  have h2 : Tendsto (fun n : ℕ ↦ C * Real.exp (-(a / k * (n : ℝ)))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using (Real.tendsto_exp_atBot.comp h1).const_mul C
  exact h2.congr fun n ↦ by congr 2; ring

/-- Local closed-disk cardinality bound: for an `(A, B)`-Marcinkiewicz–Zygmund family `Λ`,
`0 < ε < 1`, and `0 < ρ`, whenever `n` is sufficiently large, `0 ≤ σ`,
`π * σ ^ 2 = n * (1 - ε)`, and `closedBall z ρ ⊆ closedBall 0 σ`, the intersection
`Λ n ∩ closedBall z ρ` is finite with cardinality at most `4 * B * exp (π * ρ ^ 2)`. -/
theorem ncard_inter_closedBall_le_of_isMZFamily {Λ : ℕ → Set ℂ} {A B : ℝ}
    (hMZ : IsMZFamily Λ A B) {ε ρ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hρ : 0 < ρ) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ σ : ℝ, 0 ≤ σ → Real.pi * σ ^ 2 = (n : ℝ) * (1 - ε) →
      ∀ z : ℂ, Metric.closedBall z ρ ⊆ Metric.closedBall (0 : ℂ) σ →
        ((Λ n ∩ Metric.closedBall z ρ).Finite ∧
          ((Λ n ∩ Metric.closedBall z ρ).ncard : ℝ) ≤ 4 * B * Real.exp (Real.pi * ρ ^ 2)) := by
  obtain ⟨n_MZ, hn_MZ⟩ := isMZFamily_iff.mp hMZ
  obtain ⟨C, _, n_offd, hn_offd⟩ :=
    exists_norm_complexUpperIncompleteGammaNat_div_sub_le (ε := ε / 2) (τ := ρ) (half_pos hε0)
      hρ.le
  obtain ⟨n_q, hn_q⟩ := Filter.eventually_atTop.mp <|
    (tendsto_order.mp (tendsto_exp_neg_mul_div_zero (C := 1) (a := ε ^ 2) (k := 2)
      (by positivity) (by norm_num))).2 (1 / 4) (by norm_num)
  obtain ⟨n_err, hn_err⟩ := Filter.eventually_atTop.mp <|
    (tendsto_order.mp (tendsto_exp_neg_mul_div_zero (C := C) (a := (ε / 2) ^ 2) (k := 4)
      (by positivity) (by norm_num))).2 (1 / 4) (by norm_num)
  refine ⟨max (max n_MZ n_offd) (max (max n_q n_err) 1), fun n hn σ hσ hσ_eq z hz_sub ↦ ?_⟩
  have hn1 : 1 ≤ n := by omega
  have hpi_z : Real.pi * ‖z‖ ^ 2 ≤ (n : ℝ) * (1 - ε) := by
    rw [← hσ_eq]
    have hz_norm : ‖z‖ ≤ σ := by
      simpa [mem_closedBall_zero_iff] using hz_sub (mem_closedBall_self hρ.le)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz_norm 2) Real.pi_pos.le
  have hpi_z_lt : Real.pi * ‖z‖ ^ 2 < (n : ℝ) * (1 - ε / 2) :=
    hpi_z.trans_lt (by nlinarith [show (0 : ℝ) < (n : ℝ) from Nat.cast_pos.mpr hn1])
  have hQ_ge : (3 / 4 : ℝ) ≤ Real.regularizedUpperGamma (n + 1 : ℕ) (Real.pi * ‖z‖ ^ 2) := by
    have h1 := one_sub_upperIncompleteGamma_div_factorial_le_exp n (τ := Real.sqrt n * ε)
      (by positivity)
    rw [← regularizedUpperGamma_nat_succ_eq_div,
      show (n : ℝ) - Real.sqrt n * (Real.sqrt n * ε) = (n : ℝ) * (1 - ε) by
        rw [← mul_assoc, Real.mul_self_sqrt (Nat.cast_nonneg n)]; ring,
      show -(Real.sqrt n * ε) ^ 2 / 2 = -(ε ^ 2 * (n : ℝ) / 2) by
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]; ring] at h1
    have hqn := hn_q n (by omega)
    rw [one_mul] at hqn
    linarith [Real.antitone_regularizedUpperGamma ((n + 1 : ℕ) : ℝ) hpi_z]
  let κ : fockPolySubspace n := RKHS.normKerFun (fockPolySubspace n) z
  have hres := ncard_inter_le_of_pointwise_lower_bound (U := Metric.closedBall z ρ)
    (hn_MZ n (by omega)) κ (RKHS.norm_normKerFun (scalarKer_fockPolySubspace_ne_zero n z))
    (c := (1 / 4 : ℝ) * Real.exp (-Real.pi * ρ ^ 2)) (by positivity) fun w hw ↦ ?_
  · refine ⟨hres.1, hres.2.trans_eq ?_⟩
    rw [neg_mul, Real.exp_neg]; field_simp [(Real.exp_pos (Real.pi * ρ ^ 2)).ne']
  · have hzw : ‖z - w‖ ≤ ρ := by
      rw [norm_sub_rev]; simpa [Metric.mem_closedBall, dist_eq_norm] using hw.2
    have hoffd := (hn_offd n (by omega) z w hpi_z_lt hzw).trans (hn_err n (by omega)).le
    have hreal_eq :
        complexUpperIncompleteGammaNat n ((Real.pi * ‖z‖ ^ 2 : ℝ) : ℂ) / (n.factorial : ℂ) =
          ((Real.regularizedUpperGamma (n + 1 : ℕ) (Real.pi * ‖z‖ ^ 2) : ℝ) : ℂ) := by
      rw [complexUpperIncompleteGammaNat_ofReal n (by positivity),
        regularizedUpperGamma_nat_succ_eq_div, Complex.ofReal_div, Complex.ofReal_natCast]
    rw [hreal_eq] at hoffd
    have hgam_ge : (1 / 2 : ℝ) ≤
        ‖complexUpperIncompleteGammaNat n ((Real.pi : ℂ) * z * starRingEnd ℂ w) /
          (n.factorial : ℂ)‖ := by
      have htri := norm_sub_norm_le
        ((Real.regularizedUpperGamma (n + 1 : ℕ) (Real.pi * ‖z‖ ^ 2) : ℝ) : ℂ)
        (complexUpperIncompleteGammaNat n ((Real.pi : ℂ) * z * starRingEnd ℂ w) /
          (n.factorial : ℂ))
      rw [norm_sub_rev, Complex.norm_real,
        Real.norm_of_nonneg (Real.regularizedUpperGamma_nonneg _ _)] at htri
      linarith
    have hκw : ‖(κ : ℂ → ℂ) w‖ ^ 2 / ‖RKHS.scalarKer (fockPolySubspace n) w‖ ^ 2 =
        ‖fockPolyKernelVal n z w‖ ^ 2 /
          (‖RKHS.scalarKer (fockPolySubspace n) z‖ ^ 2 *
            ‖RKHS.scalarKer (fockPolySubspace n) w‖ ^ 2) := by
      have happly : (κ : ℂ → ℂ) w =
          fockPolyKernelVal n w z / (‖RKHS.scalarKer (fockPolySubspace n) z‖ : ℂ) := by
        dsimp only [κ]
        rw [RKHS.normKerFun_eq_smul, RKHS.coe_smul, Pi.smul_apply, smul_eq_mul,
          scalarKer_fockPolySubspace_apply, div_eq_inv_mul]; rfl
      rw [happly, norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _), div_pow,
        div_div, ← fockPolyKernelVal_conj_symm n z w, RCLike.norm_conj]
    have hkz_pos : 0 < ‖RKHS.scalarKer (fockPolySubspace n) z‖ ^ 2 :=
      lt_of_lt_of_le zero_lt_one (one_le_norm_scalarKer_fockPolySubspace_sq n z)
    have hkw_pos : 0 < ‖RKHS.scalarKer (fockPolySubspace n) w‖ ^ 2 :=
      lt_of_lt_of_le zero_lt_one (one_le_norm_scalarKer_fockPolySubspace_sq n w)
    rw [hκw]
    calc (1 / 4 : ℝ) * Real.exp (-Real.pi * ρ ^ 2)
        ≤ ‖complexUpperIncompleteGammaNat n ((Real.pi : ℂ) * z * starRingEnd ℂ w) /
              (n.factorial : ℂ)‖ ^ 2 * Real.exp (-Real.pi * ‖z - w‖ ^ 2) :=
          mul_le_mul (by nlinarith)
            (Real.exp_le_exp.mpr (by
              nlinarith [pow_le_pow_left₀ (norm_nonneg _) hzw 2, Real.pi_pos]))
            (Real.exp_nonneg _) (sq_nonneg _)
      _ = ‖fockPolyKernelVal n z w‖ ^ 2 /
            (Real.exp (Real.pi * ‖z‖ ^ 2) * Real.exp (Real.pi * ‖w‖ ^ 2)) := by
          rw [fockPolyKernelVal_eq_exp_mul_complexUpperIncompleteGammaNat, norm_mul, mul_pow,
            ← norm_exp_pi_mul_conj_sq_div z w]; ring
      _ ≤ ‖fockPolyKernelVal n z w‖ ^ 2 /
            (‖RKHS.scalarKer (fockPolySubspace n) z‖ ^ 2 *
              ‖RKHS.scalarKer (fockPolySubspace n) w‖ ^ 2) :=
          div_le_div_of_nonneg_left (sq_nonneg _) (mul_pos hkz_pos hkw_pos)
            (mul_le_mul (norm_scalarKer_fockPolySubspace_sq_le_exp n z)
              (norm_scalarKer_fockPolySubspace_sq_le_exp n w) hkw_pos.le (Real.exp_nonneg _))

/-- Uniform relative separation: for an `(A, B)`-Marcinkiewicz–Zygmund family `Λ` and
`0 < ε < 1`, there exist `L : ℕ`, `δ > 0`, and `n₀ : ℕ` (independent of `n`) such that whenever
`n ≥ n₀`, `0 ≤ σ`, and `π * σ ^ 2 = n * (1 - ε)`, the interior section `Λ n ∩ closedBall 0 σ`
is a union of `L` `δ`-uniformly discrete subsets. -/
theorem exists_iUnion_uniformlyDiscrete_of_isMZFamily {Λ : ℕ → Set ℂ} {A B : ℝ}
    (hMZ : IsMZFamily Λ A B) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ (L : ℕ) (δ : ℝ), 0 < δ ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ σ : ℝ, 0 ≤ σ →
      Real.pi * σ ^ 2 = (n : ℝ) * (1 - ε) →
        ∃ S : Fin L → Set ℂ, (∀ j, Metric.IsUniformlyDiscreteWith δ (S j)) ∧
          Λ n ∩ Metric.closedBall (0 : ℂ) σ = ⋃ j, S j := by
  obtain ⟨n_loc, hn_loc⟩ := ncard_inter_closedBall_le_of_isMZFamily hMZ (ε := ε / 2) (ρ := 1 / 2)
    (half_pos hε0) (by linarith) (by norm_num)
  let L : ℕ := ⌊4 * B * Real.exp (Real.pi * (1 / 2 : ℝ) ^ 2)⌋₊
  let n₁ : ℕ := max (Nat.ceil ((8 * Real.sqrt Real.pi / ε) ^ 2)) (Nat.ceil (4 * Real.pi / ε))
  refine ⟨L, 1 / 2, by norm_num, max n_loc n₁, fun n hn σ hσ hσ_eq ↦ ?_⟩
  let σ' : ℝ := Real.sqrt ((n : ℝ) * (1 - ε / 2) / Real.pi)
  have hσ'_eq : Real.pi * σ' ^ 2 = (n : ℝ) * (1 - ε / 2) := by
    rw [Real.sq_sqrt (div_nonneg (mul_nonneg (Nat.cast_nonneg n) (by linarith)) Real.pi_pos.le)]
    field_simp [Real.pi_pos.ne']
  have hσ_step : σ + 1 ≤ σ' := by
    have hterm1 : 2 * Real.sqrt Real.pi * Real.sqrt n ≤ (ε / 4) * (n : ℝ) := by
      have hmul : 8 * Real.sqrt Real.pi ≤ Real.sqrt n * ε :=
        (div_le_iff₀ hε0).mp <| Real.le_sqrt_of_sq_le
          ((Nat.le_ceil _).trans (Nat.cast_le.mpr (by omega)))
      nlinarith [Real.mul_self_sqrt (Nat.cast_nonneg n), Real.sqrt_nonneg (n : ℝ)]
    have hterm2 : Real.pi ≤ (ε / 4) * (n : ℝ) := by
      have hmul : 4 * Real.pi ≤ (n : ℝ) * ε :=
        (div_le_iff₀ hε0).mp ((Nat.le_ceil _).trans (Nat.cast_le.mpr (by omega)))
      linarith
    have hpi_σ : Real.pi * σ ≤ Real.sqrt Real.pi * Real.sqrt n :=
      (sq_le_sq₀ (by positivity) (by positivity)).mp <| by
        rw [mul_pow, mul_pow, Real.sq_sqrt Real.pi_pos.le, Real.sq_sqrt (Nat.cast_nonneg n),
          show Real.pi ^ 2 * σ ^ 2 = Real.pi * (Real.pi * σ ^ 2) by ring, hσ_eq]
        nlinarith [Real.pi_pos, Nat.cast_nonneg (α := ℝ) n]
    refine (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
      (le_of_mul_le_mul_left ?_ Real.pi_pos)
    rw [hσ'_eq, show Real.pi * (σ + 1) ^ 2 = Real.pi * σ ^ 2 + 2 * (Real.pi * σ) + Real.pi by ring,
      hσ_eq]
    linarith
  have hK : ∀ z : ℂ, ((Λ n ∩ Metric.closedBall (0 : ℂ) σ) ∩ Metric.closedBall z (1 / 2)).Finite ∧
      ((Λ n ∩ Metric.closedBall (0 : ℂ) σ) ∩ Metric.closedBall z (1 / 2)).ncard ≤ L := fun z ↦ by
    by_cases hne : ((Λ n ∩ Metric.closedBall (0 : ℂ) σ) ∩ Metric.closedBall z (1 / 2)).Nonempty
    · obtain ⟨w, ⟨_, hwσ⟩, hwz⟩ := hne
      have hball_sub : Metric.closedBall z (1 / 2) ⊆ Metric.closedBall (0 : ℂ) σ' := fun u hu ↦ by
        rw [mem_closedBall_zero_iff]
        have h1 : ‖w‖ ≤ σ := by simpa [mem_closedBall_zero_iff] using hwσ
        have h2 : dist w z ≤ 1 / 2 := mem_closedBall.mp hwz
        have h3 : dist u z ≤ 1 / 2 := mem_closedBall.mp hu
        have := dist_triangle u z 0; have := dist_triangle z w 0
        simp only [dist_zero_right] at *; rw [dist_comm z w] at *; linarith
      obtain ⟨hfin, hcard⟩ := hn_loc n (by omega) σ' (Real.sqrt_nonneg _) hσ'_eq z hball_sub
      have hsub : (Λ n ∩ Metric.closedBall (0 : ℂ) σ) ∩ Metric.closedBall z (1 / 2) ⊆
          Λ n ∩ Metric.closedBall z (1 / 2) :=
        Set.inter_subset_inter_left _ Set.inter_subset_left
      exact ⟨hfin.subset hsub, (Set.ncard_le_ncard hsub hfin).trans (Nat.le_floor hcard)⟩
    · rw [Set.not_nonempty_iff_eq_empty.mp hne]; exact ⟨Set.finite_empty, by simp⟩
  obtain ⟨S, _, hunion, hsep⟩ := exists_disjoint_iUnion_of_ncard_closedBall_le
    (by norm_num : (0 : ℝ) < 1 / 2) hK
  exact ⟨S, fun j ↦ ⟨by norm_num, fun x hx y hy hxy ↦ (hsep j hx hy hxy).le⟩, hunion⟩

/-! ### 3. Transition-Region Annulus Count Remark -/

private lemma hasDerivAt_pow_mul_exp_neg (m : ℕ) (s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ t ^ (m + 1) * Real.exp (-t))
      (s ^ m * (((m + 1 : ℕ) : ℝ) - s) * Real.exp (-s)) s := by
  have he : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-s)) s := by
    simpa using (hasDerivAt_neg s).exp
  exact ((hasDerivAt_pow (m + 1) s).mul he).congr_deriv (by simp [pow_succ]; ring)

private lemma monotoneOn_pow_mul_exp_neg (n : ℕ) :
    MonotoneOn (fun s : ℝ ↦ s ^ n * Real.exp (-s)) (Set.Icc 0 (n : ℝ)) := by
  cases n with
  | zero =>
    intro x hx y hy _
    rw [le_antisymm (by simpa using hx.2) hx.1, le_antisymm (by simpa using hy.2) hy.1]
  | succ m =>
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 ((m + 1 : ℕ) : ℝ))
      (fun s _ ↦ (hasDerivAt_pow_mul_exp_neg m s).continuousAt.continuousWithinAt)
      (fun s _ ↦ (hasDerivAt_pow_mul_exp_neg m s).differentiableAt.differentiableWithinAt)
      fun s hs ↦ ?_
    rw [interior_Icc] at hs; rw [(hasDerivAt_pow_mul_exp_neg m s).deriv]
    exact mul_nonneg (mul_nonneg (pow_nonneg hs.1.le _) (sub_nonneg.mpr hs.2.le))
      (Real.exp_nonneg _)

private lemma antitoneOn_pow_mul_exp_neg (n : ℕ) :
    AntitoneOn (fun s : ℝ ↦ s ^ n * Real.exp (-s)) (Set.Ici (n : ℝ)) := by
  cases n with
  | zero => intro x _ y _ hxy; simpa using Real.exp_le_exp.mpr (neg_le_neg hxy)
  | succ m =>
    refine antitoneOn_of_deriv_nonpos (convex_Ici ((m + 1 : ℕ) : ℝ))
      (fun s _ ↦ (hasDerivAt_pow_mul_exp_neg m s).continuousAt.continuousWithinAt)
      (fun s _ ↦ (hasDerivAt_pow_mul_exp_neg m s).differentiableAt.differentiableWithinAt)
      fun s hs ↦ ?_
    rw [interior_Ici] at hs; rw [(hasDerivAt_pow_mul_exp_neg m s).deriv]
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (pow_nonneg ((Nat.cast_nonneg _).trans hs.le) _)
        (sub_nonpos.mpr hs.le)) (Real.exp_nonneg _)

private lemma neg_half_sq_le_log_one_add_sub {u : ℝ} (hu : 0 ≤ u) :
    -(u ^ 2 / 2) ≤ Real.log (1 + u) - u := by
  let g : ℝ → ℝ := fun t ↦ Real.log (1 + t) - t + t ^ 2 / 2
  have hderiv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt g (1 / (1 + t) - 1 + t) t := fun t ht ↦
    (((by simpa using ((hasDerivAt_id t).const_add 1).log (by
      have ht0 : 0 ≤ t := Set.mem_Ici.mp ht; simp only [id_eq]; linarith) :
      HasDerivAt (fun v : ℝ ↦ Real.log (1 + v)) (1 / (1 + t)) t).sub (hasDerivAt_id t)).add
      (by simpa using (hasDerivAt_pow 2 t).div_const 2))
  have hmono : MonotoneOn g (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hderiv t (Set.Ioi_subset_Ici_self
        (by rwa [interior_Ici] at ht))).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
    rw [interior_Ici] at ht; rw [(hderiv t (Set.Ioi_subset_Ici_self ht)).deriv]
    have h1p : 0 < 1 + t := by linarith [Set.mem_Ioi.mp ht]
    rw [show 1 / (1 + t) - 1 + t = t ^ 2 / (1 + t) by field_simp [h1p.ne']; ring]; positivity
  have hle : g 0 ≤ g u := hmono (Set.mem_Ici.mpr le_rfl) hu hu
  simp only [g, add_zero, Real.log_one, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_div] at hle
  linarith

private lemma neg_half_sq_sub_cube_le_log_one_sub_add {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    -(u ^ 2 / 2) - u ^ 3 ≤ Real.log (1 - u) + u := by
  let g : ℝ → ℝ := fun t ↦ Real.log (1 - t) + t + t ^ 2 / 2 + t ^ 3
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2),
      HasDerivAt g (-1 / (1 - t) + 1 + t + 3 * t ^ 2) t := fun t ht ↦
    ((((by simpa using ((hasDerivAt_id t).const_sub 1).log (by simp only [id_eq]; linarith [ht.2]) :
      HasDerivAt (fun v : ℝ ↦ Real.log (1 - v)) ((-1) / (1 - t)) t).add (hasDerivAt_id t)).add
      (by simpa using (hasDerivAt_pow 2 t).div_const 2)).add
      (by simpa using hasDerivAt_pow 3 t))
  have hmono : MonotoneOn g (Set.Icc 0 (1 / 2)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2))
      (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hderiv t (Set.Ioo_subset_Icc_self
        (by rwa [interior_Icc] at ht))).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
    rw [interior_Icc] at ht; rw [(hderiv t (Set.Ioo_subset_Icc_self ht)).deriv]
    have h1m : 0 < 1 - t := by linarith [ht.2]
    rw [show -1 / (1 - t) + 1 + t + 3 * t ^ 2 = t ^ 2 * (2 - 3 * t) / (1 - t) by
      field_simp [h1m.ne']; ring]
    exact div_nonneg (mul_nonneg (sq_nonneg t) (by linarith [ht.2])) h1m.le
  have hle : g 0 ≤ g u := hmono (Set.left_mem_Icc.mpr (by norm_num)) ⟨hu0, hu1⟩ hu0
  simp only [g, sub_zero, Real.log_one, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_div] at hle
  linarith

private lemma transition_annulus_pow_exp_lower {n : ℕ} (hn : 1 ≤ n) {τ t : ℝ} (hτ : 0 ≤ τ)
    (ht0 : 0 ≤ t) (h2τ : 2 * τ ≤ Real.sqrt n) (hτ3 : τ ^ 3 ≤ Real.sqrt n)
    (ht_lo : (n : ℝ) - Real.sqrt n * τ ≤ t) (ht_hi : t ≤ (n : ℝ) + Real.sqrt n * τ) :
    (n : ℝ) ^ n * Real.exp (-(n : ℝ)) * Real.exp (-(τ ^ 2 / 2) - 1) ≤ t ^ n * Real.exp (-t) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  set u : ℝ := τ / Real.sqrt n
  have hu0 : 0 ≤ u := by positivity
  have hu_half : u ≤ 1 / 2 := (div_le_iff₀ hsqrt_pos).mpr (by linarith)
  have hnu : (n : ℝ) * u = Real.sqrt n * τ := by
    dsimp only [u]; rw [mul_div_assoc', div_eq_iff hsqrt_pos.ne']
    calc (n : ℝ) * τ = Real.sqrt n * Real.sqrt n * τ := by rw [Real.mul_self_sqrt hn_pos.le]
      _ = Real.sqrt n * τ * Real.sqrt n := by ring
  have hnu2 : (n : ℝ) * u ^ 2 = τ ^ 2 := by
    dsimp only [u]; rw [div_pow, Real.sq_sqrt hn_pos.le]; field_simp [hn_pos.ne']
  have hnu3 : (n : ℝ) * u ^ 3 ≤ 1 := by
    have heq : (n : ℝ) * u ^ 3 = τ ^ 3 / Real.sqrt n := by
      dsimp only [u]; rw [div_pow, show Real.sqrt n ^ 3 = (n : ℝ) * Real.sqrt n by
        rw [pow_succ, Real.sq_sqrt hn_pos.le]]
      field_simp [hn_pos.ne', hsqrt_pos.ne']
    rw [heq]; exact (div_le_one hsqrt_pos).mpr hτ3
  rcases le_or_gt t (n : ℝ) with hle | hgt
  · have hleft : (n : ℝ) * (1 - u) = (n : ℝ) - Real.sqrt n * τ := by rw [mul_sub, mul_one, hnu]
    have hmono : ((n : ℝ) - Real.sqrt n * τ) ^ n * Real.exp (-((n : ℝ) - Real.sqrt n * τ)) ≤
        t ^ n * Real.exp (-t) :=
      monotoneOn_pow_mul_exp_neg n ⟨by nlinarith [hleft], by nlinarith [hleft]⟩ ⟨ht0, hle⟩ ht_lo
    have hrew : ((n : ℝ) - Real.sqrt n * τ) ^ n * Real.exp (-((n : ℝ) - Real.sqrt n * τ)) =
        (n : ℝ) ^ n * Real.exp (-(n : ℝ)) * Real.exp ((n : ℝ) * (Real.log (1 - u) + u)) := by
      rw [← hleft, mul_pow, show -((n : ℝ) * (1 - u)) = -(n : ℝ) + (n : ℝ) * u by ring,
        Real.exp_add, mul_add, Real.exp_add,
        show (1 - u) ^ n = Real.exp ((n : ℝ) * Real.log (1 - u)) by
          rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by linarith), mul_comm]]; ring
    have hlog : -(τ ^ 2 / 2) - 1 ≤ (n : ℝ) * (Real.log (1 - u) + u) := by
      nlinarith [mul_le_mul_of_nonneg_left
        (neg_half_sq_sub_cube_le_log_one_sub_add hu0 hu_half) hn_pos.le, hnu2, hnu3]
    exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hlog) (by positivity)).trans
      (hrew ▸ hmono)
  · have hright : (n : ℝ) * (1 + u) = (n : ℝ) + Real.sqrt n * τ := by rw [mul_add, mul_one, hnu]
    have hanti : ((n : ℝ) + Real.sqrt n * τ) ^ n * Real.exp (-((n : ℝ) + Real.sqrt n * τ)) ≤
        t ^ n * Real.exp (-t) :=
      antitoneOn_pow_mul_exp_neg n hgt.le (le_trans hgt.le ht_hi) ht_hi
    have hrew : ((n : ℝ) + Real.sqrt n * τ) ^ n * Real.exp (-((n : ℝ) + Real.sqrt n * τ)) =
        (n : ℝ) ^ n * Real.exp (-(n : ℝ)) * Real.exp ((n : ℝ) * (Real.log (1 + u) - u)) := by
      rw [← hright, mul_pow, show -((n : ℝ) * (1 + u)) = -(n : ℝ) + -((n : ℝ) * u) by ring,
        Real.exp_add, mul_sub, Real.exp_sub, div_eq_mul_inv, ← Real.exp_neg,
        show (1 + u) ^ n = Real.exp ((n : ℝ) * Real.log (1 + u)) by
          rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by linarith), mul_comm]]; ring
    have hlog : -(τ ^ 2 / 2) - 1 ≤ (n : ℝ) * (Real.log (1 + u) - u) := by
      nlinarith [mul_le_mul_of_nonneg_left (neg_half_sq_le_log_one_add_sub hu0) hn_pos.le, hnu2]
    exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hlog) (by positivity)).trans
      (hrew ▸ hanti)

/-- Transition-region annulus cardinality bound: for an `(A, B)`-Marcinkiewicz–Zygmund family `Λ`
and `τ ≥ 0`, there exist `C > 0` and `n₀ : ℕ` such that for all `n ≥ n₀`, the transition annulus
`C_{n, τ} = {z | n - √n * τ ≤ π * ‖z‖ ^ 2 ≤ n + √n * τ}` meets `Λ n` in a finite set of
cardinality at most `C * √n * exp (τ ^ 2 / 2)`. -/
theorem ncard_inter_transition_annulus_le_of_isMZFamily {Λ : ℕ → Set ℂ} {A B : ℝ}
    (hMZ : IsMZFamily Λ A B) {τ : ℝ} (hτ : 0 ≤ τ) :
    ∃ C > 0, ∃ n₀ : ℕ, ∀ n ≥ n₀,
      ((Λ n ∩ {z : ℂ | (n : ℝ) - Real.sqrt n * τ ≤ Real.pi * ‖z‖ ^ 2 ∧
          Real.pi * ‖z‖ ^ 2 ≤ (n : ℝ) + Real.sqrt n * τ}).Finite ∧
        ((Λ n ∩ {z : ℂ | (n : ℝ) - Real.sqrt n * τ ≤ Real.pi * ‖z‖ ^ 2 ∧
            Real.pi * ‖z‖ ^ 2 ≤ (n : ℝ) + Real.sqrt n * τ}).ncard : ℝ) ≤
          C * Real.sqrt n * Real.exp (τ ^ 2 / 2)) := by
  obtain ⟨n_MZ, hn_MZ⟩ := isMZFamily_iff.mp hMZ
  have hB : 0 < B := hMZ.pos_left.trans_le hMZ.le_right
  let K₀ : ℝ := Real.sqrt (2 * Real.pi) * Real.exp (1 + 1 / 12)
  refine ⟨B * K₀, by positivity,
    max (max n_MZ 1) (max (Nat.ceil ((2 * τ) ^ 2)) (Nat.ceil ((τ ^ 3) ^ 2))), fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  let pₙ : fockPolySubspace n := ⟨fockMonomial Real.pi n, fockMonomial_mem_fockPolySubspace le_rfl⟩
  have hres := ncard_inter_le_of_pointwise_lower_bound
    (U := {z : ℂ | (n : ℝ) - Real.sqrt n * τ ≤ Real.pi * ‖z‖ ^ 2 ∧
      Real.pi * ‖z‖ ^ 2 ≤ (n : ℝ) + Real.sqrt n * τ})
    (hn_MZ n (by omega)) pₙ ((orthonormal_fockMonomial (α := Real.pi)).1 n)
    (c := (K₀ * Real.sqrt n * Real.exp (τ ^ 2 / 2))⁻¹) (by positivity) fun z hz ↦ ?_
  · refine ⟨hres.1, hres.2.trans_eq ?_⟩
    rw [div_inv_eq_mul]; ring
  · have ht_pow_exp := transition_annulus_pow_exp_lower hn1 hτ (by positivity)
      (Real.le_sqrt_of_sq_le ((Nat.le_ceil _).trans (Nat.cast_le.mpr (by omega))))
      (Real.le_sqrt_of_sq_le ((Nat.le_ceil _).trans (Nat.cast_le.mpr (by omega)))) hz.2.1 hz.2.2
    have hdiv_step : (K₀ * Real.sqrt n * Real.exp (τ ^ 2 / 2))⁻¹ ≤
        (Real.pi * ‖z‖ ^ 2) ^ n * Real.exp (-(Real.pi * ‖z‖ ^ 2)) / (n.factorial : ℝ) := by
      have hst_eq : (K₀ * Real.sqrt n * Real.exp (τ ^ 2 / 2))⁻¹ =
          ((n : ℝ) ^ n * Real.exp (-(n : ℝ)) * Real.exp (-(τ ^ 2 / 2) - 1)) /
            (Real.sqrt (2 * Real.pi) * Real.sqrt n * (n : ℝ) ^ n * Real.exp (-(n : ℝ)) *
              Real.exp (1 / 12)) := by
        dsimp only [K₀]
        rw [Real.exp_add 1 (1 / 12), sub_eq_add_neg, Real.exp_add, Real.exp_neg (τ ^ 2 / 2),
          Real.exp_neg 1]
        field_simp [(Real.sqrt_pos.mpr (by positivity : 0 < 2 * Real.pi)).ne',
          (Real.sqrt_pos.mpr hn_pos).ne', (pow_pos hn_pos n).ne', (Real.exp_pos _).ne']
      rw [hst_eq]
      exact (div_le_div_of_nonneg_left (by positivity) (Nat.cast_pos.mpr (Nat.factorial_pos n))
        (factorial_lt_stirling_upper hn1).le).trans
        (div_le_div_of_nonneg_right ht_pow_exp (Nat.cast_nonneg _))
    have hp_val : ‖(pₙ : ℂ → ℂ) z‖ ^ 2 = (Real.pi * ‖z‖ ^ 2) ^ n / (n.factorial : ℝ) := by
      rw [← RKHS.coe_coe (fockPolySubspace n)]; exact norm_fockMonomial_sq_apply n z
    refine hdiv_step.trans ?_
    rw [hp_val, show (Real.pi * ‖z‖ ^ 2) ^ n * Real.exp (-(Real.pi * ‖z‖ ^ 2)) / (n.factorial : ℝ) =
      ((Real.pi * ‖z‖ ^ 2) ^ n / (n.factorial : ℝ)) / Real.exp (Real.pi * ‖z‖ ^ 2) by
        rw [Real.exp_neg]; ring]
    exact div_le_div_of_nonneg_left (by positivity)
      (lt_of_lt_of_le zero_lt_one (one_le_norm_scalarKer_fockPolySubspace_sq n z))
      (norm_scalarKer_fockPolySubspace_sq_le_exp n z)

/-! ### 4. Theorem `mzsampa` / `tmintro1` (ii) — Weak Limits of MZ Families Are Sampling -/

private lemma upperIncompleteGamma_nat_mul_pow_le {N n : ℕ} (hNn : N ≤ n) {R : ℝ} (hR : 0 < R) :
    R ^ (n - N) * Real.upperIncompleteGamma (N + 1 : ℕ) R ≤
      Real.upperIncompleteGamma (n + 1 : ℕ) R := by
  rw [Real.upperIncompleteGamma_eq_integral hR.le, Real.upperIncompleteGamma_eq_integral hR.le,
    ← integral_const_mul]
  refine setIntegral_mono_on
    ((Real.integrableOn_rpow_mul_exp_neg_Ioi (s := ((N + 1 : ℕ) : ℝ)) hR).const_mul _)
    (Real.integrableOn_rpow_mul_exp_neg_Ioi (s := ((n + 1 : ℕ) : ℝ)) hR) measurableSet_Ioi
    fun t ht ↦ ?_
  rw [show ((N + 1 : ℕ) : ℝ) - 1 = (N : ℝ) by push_cast; ring,
    show ((n + 1 : ℕ) : ℝ) - 1 = (n : ℝ) by push_cast; ring,
    Real.rpow_natCast, Real.rpow_natCast, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _)
  calc R ^ (n - N) * t ^ N ≤ t ^ (n - N) * t ^ N :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hR.le (Set.mem_Ioi.mp ht).le _)
          (pow_nonneg (hR.trans (Set.mem_Ioi.mp ht)).le _)
    _ = t ^ n := by rw [← pow_add, Nat.sub_add_cancel hNn]

private lemma norm_scalarKer_ratio_le_of_ge {N n : ℕ} (hNn : N ≤ n) (hn1 : 1 ≤ n)
    {ε : ℝ} (hε1 : ε < 1) {z : ℂ} (hz : (n : ℝ) * (1 - ε) ≤ Real.pi * ‖z‖ ^ 2) :
    ‖RKHS.scalarKer (fockPolySubspace N) z‖ ^ 2 / ‖RKHS.scalarKer (fockPolySubspace n) z‖ ^ 2 ≤
      ((n.factorial : ℝ) / (N.factorial : ℝ)) / (((n : ℝ) * (1 - ε)) ^ (n - N)) := by
  set R : ℝ := Real.pi * ‖z‖ ^ 2
  have hc_pos : 0 < 1 - ε := sub_pos.mpr hε1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hR_pos : 0 < R := (mul_pos hn_pos hc_pos).trans_le hz
  have hGn_pos : 0 < Real.upperIncompleteGamma (n + 1 : ℕ) R :=
    Real.upperIncompleteGamma_pos_of_pos_right hR_pos
  rw [norm_scalarKer_fockPolySubspace_sq_eq_exp_mul_upperIncompleteGamma_div N z,
    norm_scalarKer_fockPolySubspace_sq_eq_exp_mul_upperIncompleteGamma_div n z,
    mul_div_mul_left _ _ (Real.exp_pos R).ne']
  have hrat : Real.upperIncompleteGamma (N + 1 : ℕ) R / Real.upperIncompleteGamma (n + 1 : ℕ) R ≤
      (R ^ (n - N))⁻¹ := by
    rw [div_le_iff₀ hGn_pos, inv_mul_eq_div, le_div_iff₀ (pow_pos hR_pos _)]
    linarith [upperIncompleteGamma_nat_mul_pow_le hNn hR_pos]
  have hpow : (R ^ (n - N))⁻¹ ≤ (((n : ℝ) * (1 - ε)) ^ (n - N))⁻¹ :=
    inv_anti₀ (pow_pos (mul_pos hn_pos hc_pos) _) (pow_le_pow_left₀ (mul_pos hn_pos hc_pos).le hz _)
  calc (Real.upperIncompleteGamma (N + 1 : ℕ) R / (N.factorial : ℝ)) /
          (Real.upperIncompleteGamma (n + 1 : ℕ) R / (n.factorial : ℝ))
      = (Real.upperIncompleteGamma (N + 1 : ℕ) R / Real.upperIncompleteGamma (n + 1 : ℕ) R) *
          ((n.factorial : ℝ) / (N.factorial : ℝ)) := by
        field_simp [hGn_pos.ne', (Nat.cast_pos.mpr (Nat.factorial_pos N)).ne',
          (Nat.cast_pos.mpr (Nat.factorial_pos n)).ne']
    _ ≤ (((n : ℝ) * (1 - ε)) ^ (n - N))⁻¹ * ((n.factorial : ℝ) / (N.factorial : ℝ)) :=
        mul_le_mul_of_nonneg_right (hrat.trans hpow) (by positivity)
    _ = ((n.factorial : ℝ) / (N.factorial : ℝ)) / (((n : ℝ) * (1 - ε)) ^ (n - N)) := by
        rw [mul_comm, ← div_eq_mul_inv]

private lemma tendsto_outer_tail_factor_zero (N : ℕ) (B : ℝ) :
    Tendsto (fun n : ℕ ↦
      (B * ((n : ℝ) + 1) / (3 / 4 : ℝ) ^ n) *
        (((n.factorial : ℝ) / (N.factorial : ℝ)) / (((n : ℝ) * (3 / 4 : ℝ)) ^ (n - N))))
      atTop (𝓝 0) := by
  let r : ℝ := Real.exp (-1) / (3 / 4 : ℝ) ^ 2
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := by
    dsimp only [r]; rw [div_lt_one (by norm_num), Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 1)
      (by norm_num)]
    linarith [Real.add_one_lt_exp one_ne_zero]
  let C : ℝ :=
    2 * |B| / (N.factorial : ℝ) * (3 / 4 : ℝ) ^ N * Real.sqrt (2 * Real.pi) * Real.exp (1 / 12)
  refine squeeze_zero_norm' ?_ <| by
    simpa only [mul_zero] using
      (tendsto_pow_const_mul_const_pow_of_lt_one (N + 2) hr0 hr1).const_mul C
  filter_upwards [Filter.eventually_ge_atTop (max N 1)] with n hn
  have hNn : N ≤ n := le_trans (le_max_left _ _) hn
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hsub_eq : ((n : ℝ) * (3 / 4 : ℝ)) ^ (n - N) =
      ((n : ℝ) ^ n * (3 / 4 : ℝ) ^ n) / ((n : ℝ) ^ N * (3 / 4 : ℝ) ^ N) := by
    rw [eq_div_iff (by positivity), ← mul_pow, ← mul_pow, ← pow_add, Nat.sub_add_cancel hNn]
  have hr_pow : r ^ n = Real.exp (-(n : ℝ)) / ((3 / 4 : ℝ) ^ n * (3 / 4 : ℝ) ^ n) := by
    dsimp only [r]; rw [div_pow, ← Real.exp_nat_mul, mul_neg, mul_one, ← mul_pow, sq]
  have hpoly : ((n : ℝ) + 1) * (n : ℝ) ^ N * Real.sqrt n ≤ 2 * (n : ℝ) ^ (N + 2) := by
    have h2 : Real.sqrt n ≤ (n : ℝ) := Real.sqrt_le_iff.mpr
      ⟨hn_pos.le, by nlinarith [show (1 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn1]⟩
    calc ((n : ℝ) + 1) * (n : ℝ) ^ N * Real.sqrt n
        ≤ (2 * (n : ℝ)) * (n : ℝ) ^ N * (n : ℝ) :=
          mul_le_mul (mul_le_mul_of_nonneg_right
            (by linarith [show (1 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn1]) (pow_nonneg hn_pos.le N))
            h2 (Real.sqrt_nonneg _) (by positivity)
      _ = 2 * (n : ℝ) ^ (N + 2) := by rw [pow_add, pow_two]; ring
  rw [Real.norm_eq_abs, abs_mul, abs_div, abs_mul,
    abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1),
    abs_of_pos (by positivity : (0 : ℝ) < (3 / 4 : ℝ) ^ n),
    abs_of_pos (by positivity : (0 : ℝ) < ((n.factorial : ℝ) / (N.factorial : ℝ)) /
      (((n : ℝ) * (3 / 4 : ℝ)) ^ (n - N)))]
  refine (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right
      (div_le_div_of_nonneg_right (factorial_lt_stirling_upper hn1).le (Nat.cast_nonneg _))
      (by positivity)) (by positivity)).trans ?_
  have hrew : |B| * ((n : ℝ) + 1) / (3 / 4 : ℝ) ^ n *
      ((Real.sqrt (2 * Real.pi) * Real.sqrt n * (n : ℝ) ^ n * Real.exp (-(n : ℝ)) *
        Real.exp (1 / 12) / (N.factorial : ℝ)) / (((n : ℝ) * (3 / 4 : ℝ)) ^ (n - N))) =
      (|B| / (N.factorial : ℝ) * (3 / 4 : ℝ) ^ N * Real.sqrt (2 * Real.pi) * Real.exp (1 / 12)) *
        (((n : ℝ) + 1) * (n : ℝ) ^ N * Real.sqrt n) * r ^ n := by
    rw [hsub_eq, hr_pow]
    field_simp [(by positivity : (3 / 4 : ℝ) ^ n ≠ 0), (by positivity : (3 / 4 : ℝ) ^ N ≠ 0),
      (Nat.cast_pos.mpr (Nat.factorial_pos N)).ne', (pow_pos hn_pos n).ne', (pow_pos hn_pos N).ne']
  rw [hrew]
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hpoly (by positivity)) (pow_nonneg hr0 n)).trans_eq
    (by dsimp only [C]; ring)

private lemma tsum_split_three_regions {S : Set ℂ} (hfin : S.Finite) {R σ : ℝ} (hRσ : R < σ)
    (g : ℂ → ℝ) :
    (∑' x : S, g x) =
      (∑' x : ↥(S ∩ Metric.closedBall (0 : ℂ) R), g x) +
      (∑' x : ↥(S ∩ {z : ℂ | R < ‖z‖ ∧ ‖z‖ < σ}), g x) +
      (∑' x : ↥(S ∩ {z : ℂ | σ ≤ ‖z‖}), g x) := by
  classical
  have h1 : (S ∩ Metric.closedBall (0 : ℂ) R).Finite := hfin.subset Set.inter_subset_left
  have h2 : (S ∩ {z : ℂ | R < ‖z‖ ∧ ‖z‖ < σ}).Finite := hfin.subset Set.inter_subset_left
  have h3 : (S ∩ {z : ℂ | σ ≤ ‖z‖}).Finite := hfin.subset Set.inter_subset_left
  rw [tsum_subtype_eq_sum_toFinset hfin, tsum_subtype_eq_sum_toFinset h1,
    tsum_subtype_eq_sum_toFinset h2, tsum_subtype_eq_sum_toFinset h3]
  have hd12 : Disjoint h1.toFinset h2.toFinset := Finset.disjoint_left.mpr fun z hz1 hz2 ↦ by
    have hle : ‖z‖ ≤ R := by simpa [mem_closedBall_zero_iff] using (h1.mem_toFinset.mp hz1).2
    linarith [(h2.mem_toFinset.mp hz2).2.1]
  have hd12_3 : Disjoint (h1.toFinset ∪ h2.toFinset) h3.toFinset :=
    Finset.disjoint_left.mpr fun z hz12 hz3 ↦ by
      have hge : σ ≤ ‖z‖ := (h3.mem_toFinset.mp hz3).2
      rcases Finset.mem_union.mp hz12 with hz1 | hz2
      · have hle : ‖z‖ ≤ R := by simpa [mem_closedBall_zero_iff] using (h1.mem_toFinset.mp hz1).2
        linarith
      · linarith [(h2.mem_toFinset.mp hz2).2.2]
  have hunion : hfin.toFinset = (h1.toFinset ∪ h2.toFinset) ∪ h3.toFinset := by
    ext z
    simp only [Set.Finite.mem_toFinset, Finset.mem_union, Set.mem_inter_iff,
      mem_closedBall_zero_iff, Set.mem_ofPred_eq]
    refine ⟨fun hz ↦ ?_, fun h ↦ by rcases h with (⟨hz, _⟩ | ⟨hz, _⟩) | ⟨hz, _⟩ <;> exact hz⟩
    by_cases hleR : ‖z‖ ≤ R
    · exact Or.inl (Or.inl ⟨hz, hleR⟩)
    · by_cases hltσ : ‖z‖ < σ
      · exact Or.inl (Or.inr ⟨hz, not_le.mp hleR, hltσ⟩)
      · exact Or.inr ⟨hz, not_lt.mp hltσ⟩
  rw [hunion, Finset.sum_union hd12_3, Finset.sum_union hd12]

private lemma norm_inner_fockNormKernel_sq_eq_pi (f : BargmannFockSpace Real.pi) (z : ℂ) :
    ‖⟪fockNormKernel Real.pi z, f⟫_ℂ‖ ^ 2 = ‖f z‖ ^ 2 * Real.exp (-Real.pi * ‖z‖ ^ 2) := by
  rw [inner_fockNormKernel_left, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow, ← Real.exp_nat_mul, Nat.cast_ofNat]
  congr 2; ring

private lemma mz_poly_weight_le_two_mul {n : ℕ} {σ : ℝ}
    (hσ_eq : Real.pi * σ ^ 2 = (n : ℝ) * (1 - 1 / 4)) (p : BargmannFockSpace Real.pi)
    {z : ℂ} (hz : ‖z‖ ≤ σ) :
    ‖p z‖ ^ 2 / ‖RKHS.scalarKer (fockPolySubspace n) z‖ ^ 2 ≤
      2 * (‖p z‖ ^ 2 * Real.exp (-Real.pi * ‖z‖ ^ 2)) := by
  have hpi_le : Real.pi * ‖z‖ ^ 2 ≤ (n : ℝ) := by
    have h1 : Real.pi * ‖z‖ ^ 2 ≤ Real.pi * σ ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz 2) Real.pi_pos.le
    rw [hσ_eq] at h1; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hQ_half : (1 / 2 : ℝ) * Real.exp (Real.pi * ‖z‖ ^ 2) ≤
      ‖RKHS.scalarKer (fockPolySubspace n) z‖ ^ 2 := by
    rw [norm_scalarKer_fockPolySubspace_sq_eq_exp_mul_regularizedUpperGamma, mul_comm (Real.exp _)]
    exact mul_le_mul_of_nonneg_right
      ((Real.half_lt_regularizedUpperGamma_self n).le.trans
        (Real.antitone_regularizedUpperGamma ((n + 1 : ℕ) : ℝ) hpi_le)) (Real.exp_nonneg _)
  refine (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hQ_half).trans_eq ?_
  rw [neg_mul, Real.exp_neg]; field_simp [(Real.exp_pos _).ne']

private lemma mz_outer_sum_le {N n : ℕ} (hNn : N ≤ n) (hn1 : 1 ≤ n) {S : Set ℂ} {B σ A : ℝ}
    (hσ_nn : 0 ≤ σ) (hσ_eq : Real.pi * σ ^ 2 = (n : ℝ) * (1 - 1 / 4))
    (hfin : (S ∩ {z : ℂ | σ ≤ ‖z‖}).Finite)
    (hcard : ((S ∩ {z : ℂ | σ ≤ ‖z‖}).ncard : ℝ) ≤ B * ((n : ℝ) + 1) / (1 - 1 / 4) ^ n)
    (hfac : (B * ((n : ℝ) + 1) / (3 / 4 : ℝ) ^ n) *
      (((n.factorial : ℝ) / (N.factorial : ℝ)) / (((n : ℝ) * (3 / 4 : ℝ)) ^ (n - N))) ≤ A / 8)
    (p : fockPolySubspace N) :
    (∑' x : ↥(S ∩ {z : ℂ | σ ≤ ‖z‖}),
        ‖(p : ℂ → ℂ) x‖ ^ 2 / ‖RKHS.scalarKer (fockPolySubspace n) x‖ ^ 2) ≤
      (A / 8) * ‖p‖ ^ 2 := by
  rw [tsum_subtype_eq_sum_toFinset hfin
    (g := fun z ↦ ‖(p : ℂ → ℂ) z‖ ^ 2 / ‖RKHS.scalarKer (fockPolySubspace n) z‖ ^ 2)]
  set q : ℝ := ((n.factorial : ℝ) / (N.factorial : ℝ)) / (((n : ℝ) * (3 / 4 : ℝ)) ^ (n - N))
  have hterm : ∀ z ∈ hfin.toFinset,
      ‖(p : ℂ → ℂ) z‖ ^ 2 / ‖RKHS.scalarKer (fockPolySubspace n) z‖ ^ 2 ≤ ‖p‖ ^ 2 * q := by
    intro z hz
    have hpi_ge : (n : ℝ) * (1 - 1 / 4) ≤ Real.pi * ‖z‖ ^ 2 := by
      rw [← hσ_eq]; exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hσ_nn (hfin.mem_toFinset.mp hz).2 2) Real.pi_pos.le
    have hcs : ‖(p : ℂ → ℂ) z‖ ^ 2 ≤ ‖RKHS.scalarKer (fockPolySubspace N) z‖ ^ 2 * ‖p‖ ^ 2 := by
      rw [← RKHS.inner_scalarKer_left z p]
      exact (pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2).trans_eq (mul_pow _ _ 2)
    have hrat := norm_scalarKer_ratio_le_of_ge hNn hn1 (by norm_num : (1 / 4 : ℝ) < 1) hpi_ge
    rw [show (1 - 1 / 4 : ℝ) = 3 / 4 by norm_num] at hrat
    calc ‖(p : ℂ → ℂ) z‖ ^ 2 / ‖RKHS.scalarKer (fockPolySubspace n) z‖ ^ 2
        ≤ ‖p‖ ^ 2 * (‖RKHS.scalarKer (fockPolySubspace N) z‖ ^ 2 /
            ‖RKHS.scalarKer (fockPolySubspace n) z‖ ^ 2) :=
          (div_le_div_of_nonneg_right hcs (sq_nonneg _)).trans_eq (by ring)
      _ ≤ ‖p‖ ^ 2 * q := mul_le_mul_of_nonneg_left hrat (sq_nonneg _)
  calc ∑ z ∈ hfin.toFinset,
          ‖(p : ℂ → ℂ) z‖ ^ 2 / ‖RKHS.scalarKer (fockPolySubspace n) z‖ ^ 2
      ≤ ((S ∩ {z : ℂ | σ ≤ ‖z‖}).ncard : ℝ) * (‖p‖ ^ 2 * q) :=
        (Finset.sum_le_sum hterm).trans_eq
          (by rw [Finset.sum_const, nsmul_eq_mul, Set.ncard_eq_toFinset_card _ hfin])
    _ ≤ (B * ((n : ℝ) + 1) / (3 / 4 : ℝ) ^ n) * (‖p‖ ^ 2 * q) := by
        rw [show (1 - 1 / 4 : ℝ) = 3 / 4 by norm_num] at hcard
        exact mul_le_mul_of_nonneg_right hcard (by positivity)
    _ ≤ (A / 8) * ‖p‖ ^ 2 := (mul_le_mul_of_nonneg_right hfac (sq_nonneg _)).trans_eq' (by ring)

private lemma mz_inner_sum_le {n K : ℕ} {S Λ : Set ℂ} {σ R A : ℝ}
    (hσ_eq : Real.pi * σ ^ 2 = (n : ℝ) * (1 - 1 / 4)) (hR_lt_σ : R < σ)
    (hfin : S.Finite) (hfinΛ : (Λ ∩ Metric.closedBall (0 : ℂ) (R + 1)).Finite)
    {B₀ : ℝ} (hB₀ : InnerProductSpace.IsBesselFamily ℂ (fun x : Λ ↦ fockNormKernel Real.pi x) B₀)
    (p : BargmannFockSpace Real.pi)
    (hA_lim : (∑' x : ↥(S ∩ Metric.closedBall (0 : ℂ) R),
        ‖p x‖ ^ 2 * Real.exp (-Real.pi * ‖(x : ℂ)‖ ^ 2)) ≤
      (K : ℝ) * (∑' y : ↥(Λ ∩ Metric.closedBall (0 : ℂ) (R + 1)),
        ‖p y‖ ^ 2 * Real.exp (-Real.pi * ‖(y : ℂ)‖ ^ 2)) + (A / 16) * ‖p‖ ^ 2) :
    (∑' x : ↥(S ∩ Metric.closedBall (0 : ℂ) R),
        ‖p x‖ ^ 2 / ‖RKHS.scalarKer (fockPolySubspace n) x‖ ^ 2) ≤
      2 * ((K : ℝ) + 1) * (∑' x : Λ, ‖⟪fockNormKernel Real.pi x, p⟫_ℂ‖ ^ 2) +
        (A / 8) * ‖p‖ ^ 2 := by
  let g : ℂ → ℝ := fun z ↦ ‖p z‖ ^ 2 * Real.exp (-Real.pi * ‖z‖ ^ 2)
  have _ : Finite ↥(S ∩ Metric.closedBall (0 : ℂ) R) :=
    (hfin.subset Set.inter_subset_left).to_subtype
  have hpt : (∑' x : ↥(S ∩ Metric.closedBall (0 : ℂ) R),
        ‖p x‖ ^ 2 / ‖RKHS.scalarKer (fockPolySubspace n) x‖ ^ 2) ≤
      2 * (∑' x : ↥(S ∩ Metric.closedBall (0 : ℂ) R), g x) := by
    rw [← tsum_mul_left]
    exact Summable.tsum_le_tsum (fun x ↦ mz_poly_weight_le_two_mul hσ_eq p
      ((by simpa [mem_closedBall_zero_iff] using x.2.2 : ‖(x : ℂ)‖ ≤ R).trans hR_lt_σ.le))
      Summable.of_finite Summable.of_finite
  have hsub_tsum : (∑' y : ↥(Λ ∩ Metric.closedBall (0 : ℂ) (R + 1)), g y) ≤
      ∑' x : Λ, ‖⟪fockNormKernel Real.pi x, p⟫_ℂ‖ ^ 2 := by
    let emb : hfinΛ.toFinset ↪ Λ :=
      ⟨fun y ↦ ⟨y.1, (hfinΛ.mem_toFinset.mp y.2).1⟩,
        fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : Λ → ℂ) h)⟩
    rw [tsum_subtype_eq_sum_toFinset hfinΛ g,
      show (∑ y ∈ hfinΛ.toFinset, g y) = ∑ x ∈ hfinΛ.toFinset.attach.map emb,
          ‖⟪fockNormKernel Real.pi x, p⟫_ℂ‖ ^ 2 by
        rw [Finset.sum_map, ← Finset.sum_attach]
        exact Finset.sum_congr rfl fun y _ ↦ by rw [norm_inner_fockNormKernel_sq_eq_pi]; rfl]
    exact (hB₀.summable p).sum_le_tsum _ fun _ _ ↦ sq_nonneg _
  have hK_le := mul_le_mul (show (K : ℝ) ≤ (K : ℝ) + 1 by linarith) hsub_tsum
    (tsum_nonneg fun _ ↦ by positivity) (by positivity)
  linarith

private lemma mz_mid_sum_le {n K : ℕ} {S : Set ℂ} {δ σ R ν A : ℝ}
    (hδ : 0 < δ) (hν : R - δ / 2 = ν) (hσ_eq : Real.pi * σ ^ 2 = (n : ℝ) * (1 - 1 / 4))
    (hfin : S.Finite) {T : Fin K → Set ℂ}
    (hT_ud : ∀ j, Metric.IsUniformlyDiscreteWith δ (T j))
    (hT_eq : S ∩ Metric.closedBall (0 : ℂ) σ = ⋃ j, T j) (p : BargmannFockSpace Real.pi)
    (htail_int : (∫ z in (Metric.closedBall (0 : ℂ) ν)ᶜ,
        ‖p z‖ ^ 2 ∂gaussianPlanarMeasure Real.pi) ≤
      (A / (8 * ((K : ℝ) + 1) *
        (Real.exp (Real.pi * (δ / 2) ^ 2) / (Real.pi * (δ / 2) ^ 2)))) * ‖p‖ ^ 2) :
    (∑' x : ↥(S ∩ {z : ℂ | R < ‖z‖ ∧ ‖z‖ < σ}),
        ‖p x‖ ^ 2 / ‖RKHS.scalarKer (fockPolySubspace n) x‖ ^ 2) ≤ (A / 4) * ‖p‖ ^ 2 := by
  have _ : Finite ↥(S ∩ {z : ℂ | R < ‖z‖ ∧ ‖z‖ < σ}) :=
    (hfin.subset Set.inter_subset_left).to_subtype
  have hT_sub : S ∩ {z : ℂ | R < ‖z‖ ∧ ‖z‖ < σ} ⊆ ⋃ j, T j := by
    rw [← hT_eq]
    exact Set.inter_subset_inter_right _ fun z hz ↦ by simpa [mem_closedBall_zero_iff] using hz.2.le
  have htail := (tsum_norm_sq_mul_exp_le_of_subset_iUnion_uniformlyDiscrete_of_le_norm hT_ud
    hT_sub p (R := R) fun z hz ↦ hz.2.1.le).2
  rw [hν] at htail
  have hpt : (∑' x : ↥(S ∩ {z : ℂ | R < ‖z‖ ∧ ‖z‖ < σ}),
        ‖p x‖ ^ 2 / ‖RKHS.scalarKer (fockPolySubspace n) x‖ ^ 2) ≤
      2 * (∑' x : ↥(S ∩ {z : ℂ | R < ‖z‖ ∧ ‖z‖ < σ}),
        ‖p x‖ ^ 2 * Real.exp (-Real.pi * ‖(x : ℂ)‖ ^ 2)) := by
    rw [← tsum_mul_left]
    exact Summable.tsum_le_tsum (fun x ↦ mz_poly_weight_le_two_mul hσ_eq p x.2.2.2.le)
      Summable.of_finite Summable.of_finite
  let c_δ : ℝ := Real.exp (Real.pi * (δ / 2) ^ 2) / (Real.pi * (δ / 2) ^ 2)
  have hc_δ_pos : 0 < c_δ := by positivity
  have hK₁_pos : (0 : ℝ) < (K : ℝ) + 1 := by positivity
  refine hpt.trans ((mul_le_mul_of_nonneg_left htail zero_le_two).trans ?_)
  calc 2 * ((K : ℝ) * c_δ *
          ∫ z in (Metric.closedBall (0 : ℂ) ν)ᶜ, ‖p z‖ ^ 2 ∂gaussianPlanarMeasure Real.pi)
      ≤ 2 * (((K : ℝ) + 1) * c_δ * ((A / (8 * ((K : ℝ) + 1) * c_δ)) * ‖p‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) hc_δ_pos.le)
          htail_int (setIntegral_nonneg isClosed_closedBall.measurableSet.compl
            fun _ _ ↦ sq_nonneg _) (by positivity)) zero_le_two
    _ = (A / 4) * ‖p‖ ^ 2 := by field_simp [hK₁_pos.ne', hc_δ_pos.ne']; ring

private lemma lower_bound_on_fockPolySubspace
    {Λseq : ℕ → Set ℂ} {A B : ℝ} (hMZ : IsMZFamily Λseq A B)
    {Λ : Set ℂ} {φ : ℕ → ℕ} (hφ : StrictMono φ) (hwφ : IsWeakLimit (Λseq ∘ φ) Λ)
    (hBDC : HasBoundedDiskCounts Λ)
    {B₀ : ℝ} (hB₀ : InnerProductSpace.IsBesselFamily ℂ (fun x : Λ ↦ fockNormKernel Real.pi x) B₀)
    {K : ℕ} {δ : ℝ} (hδ : 0 < δ) {n_ud : ℕ}
    (hud : ∀ n ≥ n_ud, ∀ σ : ℝ, 0 ≤ σ → Real.pi * σ ^ 2 = (n : ℝ) * (1 - 1 / 4) →
      ∃ S : Fin K → Set ℂ, (∀ j, Metric.IsUniformlyDiscreteWith δ (S j)) ∧
        Λseq n ∩ Metric.closedBall (0 : ℂ) σ = ⋃ j, S j)
    (N : ℕ) (p : fockPolySubspace N) :
    (A / (4 * ((K : ℝ) + 1))) * ‖(p : BargmannFockSpace Real.pi)‖ ^ 2 ≤
      ∑' x : Λ, ‖⟪fockNormKernel Real.pi x, (p : BargmannFockSpace Real.pi)⟫_ℂ‖ ^ 2 := by
  by_cases hp0 : p = 0
  · subst hp0; simp
  have hp_sq_pos : 0 < ‖p‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hp0)
  have hA : 0 < A := hMZ.pos_left
  obtain ⟨n_MZ, hn_MZ⟩ := isMZFamily_iff.mp hMZ
  obtain ⟨n_ext, hn_ext⟩ := ncard_inter_ge_norm_le_of_isMZFamily hMZ (ε := 1 / 4)
    (by norm_num) (by norm_num)
  let c_δ : ℝ := Real.exp (Real.pi * (δ / 2) ^ 2) / (Real.pi * (δ / 2) ^ 2)
  obtain ⟨R₀, hR₀_pos, hQ_le⟩ :
      ∃ R₀ > 0, Real.regularizedUpperGamma (N + 1 : ℕ) R₀ ≤ A / (8 * ((K : ℝ) + 1) * c_δ) := by
    obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp
      ((tendsto_order.mp (Real.tendsto_regularizedUpperGamma_atTop (N + 1 : ℕ))).2
        (A / (8 * ((K : ℝ) + 1) * c_δ)) (by positivity))
    exact ⟨max M 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), (hM _ (le_max_left _ _)).le⟩
  let ν : ℝ := Real.sqrt (R₀ / Real.pi)
  have htail_int :
      (∫ z in (Metric.closedBall (0 : ℂ) ν)ᶜ,
          ‖(p : ℂ → ℂ) z‖ ^ 2 ∂gaussianPlanarMeasure Real.pi) ≤
        (A / (8 * ((K : ℝ) + 1) * c_δ)) * ‖p‖ ^ 2 := by
    have hpi_ν : Real.pi * ν ^ 2 = R₀ := by
      rw [Real.sq_sqrt (by positivity)]; field_simp [Real.pi_pos.ne']
    exact (setIntegral_compl_closedBall_norm_sq_le_regularizedUpperGamma N p
      (Real.sqrt_nonneg _)).trans (mul_le_mul_of_nonneg_right (hpi_ν.symm ▸ hQ_le) (sq_nonneg _))
  let R : ℝ := ν + δ / 2
  let σSeq : ℕ → ℝ := fun n ↦ Real.sqrt ((n : ℝ) * (3 / 4 : ℝ) / Real.pi)
  have hσ_eq : ∀ n, Real.pi * (σSeq n) ^ 2 = (n : ℝ) * (1 - 1 / 4) := fun n ↦ by
    dsimp only [σSeq]; rw [Real.sq_sqrt (by positivity)]; field_simp [Real.pi_pos.ne']; ring
  have hev_idx : ∀ᶠ k in atTop,
      max (max n_MZ n_ext) (max n_ud (max N 1)) ≤ φ k ∧ R + 1 ≤ σSeq (φ k) :=
    (hφ.tendsto_atTop.eventually_ge_atTop _).and
      ((tendsto_sqrt_three_quarters_div_pi.comp hφ.tendsto_atTop).eventually_ge_atTop (R + 1))
  have hg_cont : Continuous (fun z : ℂ ↦ ‖(p : ℂ → ℂ) z‖ ^ 2 * Real.exp (-Real.pi * ‖z‖ ^ 2)) := by
    have hp_cont : Continuous (fun z : ℂ ↦ (p : ℂ → ℂ) z) := by
      simpa only [RKHS.coe_coe] using (p : BargmannFockSpace Real.pi).continuous
    fun_prop
  have hsep_ev : ∀ᶠ k in atTop, ∃ S : Fin K → Set ℂ,
      (∀ j, Metric.IsUniformlyDiscreteWith δ (S j)) ∧
      (Λseq ∘ φ) k ∩ Metric.closedBall (0 : ℂ) (R + 1) = ⋃ j, S j := by
    filter_upwards [hev_idx] with k ⟨hk_ge, hk_σ⟩
    obtain ⟨S, hS_ud, hS_eq⟩ := hud (φ k) (by omega) (σSeq (φ k)) (Real.sqrt_nonneg _) (hσ_eq _)
    refine ⟨fun j ↦ S j ∩ Metric.closedBall (0 : ℂ) (R + 1),
      fun j ↦ (hS_ud j).subset Set.inter_subset_left, ?_⟩
    rw [← Set.iUnion_inter, ← hS_eq, Function.comp_apply, Set.inter_assoc,
      Set.inter_eq_right.mpr (Metric.closedBall_subset_closedBall hk_σ)]
  have hA_ev := hwφ.eventually_sum_le_of_finite_union_uniformlyDiscrete (0 : ℂ)
    (by positivity : 0 ≤ R) hδ (hBDC.finite_inter_closedBall 0 (R + 1)) hsep_ev hg_cont
    (fun _ ↦ by positivity) (ε := (A / 16) * ‖p‖ ^ 2) (by positivity)
  have hC_ev : ∀ᶠ k in atTop,
      (B * ((φ k : ℝ) + 1) / (3 / 4 : ℝ) ^ (φ k)) *
        (((φ k).factorial : ℝ) / (N.factorial : ℝ) /
          (((φ k : ℝ) * (3 / 4 : ℝ)) ^ (φ k - N))) ≤ A / 8 := by
    filter_upwards [(tendsto_order.mp
      ((tendsto_outer_tail_factor_zero N B).comp hφ.tendsto_atTop)).2 (A / 8) (by positivity)]
      with k hk using hk.le
  obtain ⟨k, ⟨hk_ge, hk_σ⟩, ⟨_, hA_k_lim⟩, hC_k_fac⟩ := (hev_idx.and (hA_ev.and hC_ev)).exists
  set n : ℕ := φ k
  have hNn : N ≤ n := by omega
  have hn1 : 1 ≤ n := by omega
  have hS_samp : RKHS.IsSamplingSet (fockPolySubspace n) (Λseq n) A B := hn_MZ n (by omega)
  have hfin_n : (Λseq n).Finite := finite_of_isSamplingSet_fockPolySubspace hS_samp
  let pₙ : fockPolySubspace n := ⟨(p : BargmannFockSpace Real.pi), fockPolySubspace_mono hNn p.2⟩
  have hMZ_low := (RKHS.isSamplingSet_iff.mp hS_samp).2.2.2 pₙ |>.2.1
  change A * ‖(p : BargmannFockSpace Real.pi)‖ ^ 2 ≤
    ∑' x : Λseq n, ‖(p : BargmannFockSpace Real.pi) x‖ ^ 2 /
      ‖RKHS.scalarKer (fockPolySubspace n) x‖ ^ 2 at hMZ_low
  rw [tsum_split_three_regions hfin_n (by linarith : R < σSeq n)
    (g := fun z ↦ ‖(p : BargmannFockSpace Real.pi) z‖ ^ 2 /
      ‖RKHS.scalarKer (fockPolySubspace n) z‖ ^ 2)] at hMZ_low
  have hA_bound := mz_inner_sum_le (hσ_eq n) (by linarith : R < σSeq n) hfin_n
    (hBDC.finite_inter_closedBall 0 (R + 1)) hB₀ (p : BargmannFockSpace Real.pi)
    (by simpa [Function.comp_apply] using hA_k_lim)
  obtain ⟨T, hT_ud, hT_eq⟩ := hud n (by omega) (σSeq n) (Real.sqrt_nonneg _) (hσ_eq n)
  have hB_bound := mz_mid_sum_le hδ (show R - δ / 2 = ν by dsimp only [R]; ring) (hσ_eq n)
    hfin_n hT_ud hT_eq (p : BargmannFockSpace Real.pi) htail_int
  obtain ⟨hfin3, hcard3⟩ := hn_ext n (by omega) (σSeq n) (Real.sqrt_nonneg _) (hσ_eq n)
  have hC_bound := mz_outer_sum_le hNn hn1 (Real.sqrt_nonneg _) (hσ_eq n) hfin3 hcard3 hC_k_fac p
  change (∑' x : ↥(Λseq n ∩ {z : ℂ | σSeq n ≤ ‖z‖}),
      ‖(p : BargmannFockSpace Real.pi) x‖ ^ 2 / ‖RKHS.scalarKer (fockPolySubspace n) x‖ ^ 2) ≤
    (A / 8) * ‖(p : BargmannFockSpace Real.pi)‖ ^ 2 at hC_bound
  rw [show A / (4 * ((K : ℝ) + 1)) * ‖(p : BargmannFockSpace Real.pi)‖ ^ 2 =
      (A / 2 * ‖(p : BargmannFockSpace Real.pi)‖ ^ 2) / (2 * ((K : ℝ) + 1)) by
      field_simp [(by positivity : (K : ℝ) + 1 ≠ 0)]; ring]
  exact (div_le_iff₀' (by positivity : 0 < 2 * ((K : ℝ) + 1))).mpr (by linarith)

/-- Subsequential weak limits of Marcinkiewicz–Zygmund families are Fock sampling sets: every
subsequential weak limit `Λ` of a Marcinkiewicz–Zygmund family `Λseq` for `fockPolySubspace n`
is a sampling set for `BargmannFockSpace Real.pi`. -/
theorem exists_isSamplingSet_of_isMZFamily_of_isSubseqWeakLimit
    {Λseq : ℕ → Set ℂ} {A B : ℝ} (hMZ : IsMZFamily Λseq A B)
    {Λ : Set ℂ} (hw : IsSubseqWeakLimit Λseq Λ) :
    ∃ A' B' : ℝ, RKHS.IsSamplingSet (BargmannFockSpace Real.pi) Λ A' B' := by
  obtain ⟨φ, hφ, hwφ⟩ := isSubseqWeakLimit_iff.mp hw
  obtain ⟨n_loc, hn_loc⟩ := ncard_inter_closedBall_le_of_isMZFamily hMZ (ε := 1 / 4) (ρ := 1)
    (by norm_num) (by norm_num) zero_lt_one
  let σSeq : ℕ → ℝ := fun n ↦ Real.sqrt ((n : ℝ) * (3 / 4 : ℝ) / Real.pi)
  have hσ_top : Tendsto (fun k ↦ σSeq (φ k) - 1) atTop atTop :=
    (tendsto_atTop_add_const_right _ (-1)
      (tendsto_sqrt_three_quarters_div_pi.comp hφ.tendsto_atTop)).congr fun k ↦ by
      dsimp only [Function.comp_def, σSeq]; ring
  have hBDC : HasBoundedDiskCounts Λ := by
    refine hwφ.hasBoundedDiskCounts_of_eventually_local_le zero_lt_one
      (C := ⌊4 * B * Real.exp Real.pi⌋₊) hσ_top ?_
    filter_upwards [hφ.tendsto_atTop.eventually_ge_atTop n_loc] with k hk w hw_norm
    have hball_sub : Metric.closedBall w 1 ⊆ Metric.closedBall (0 : ℂ) (σSeq (φ k)) := fun u hu ↦ by
      rw [mem_closedBall_zero_iff]
      have h1 : dist u w ≤ 1 := mem_closedBall.mp hu
      have htri := dist_triangle u w 0; simp only [dist_zero_right] at htri; linarith
    have hσ_eq : Real.pi * (σSeq (φ k)) ^ 2 = ((φ k : ℝ)) * (1 - 1 / 4) := by
      dsimp only [σSeq]; rw [Real.sq_sqrt (by positivity)]; field_simp [Real.pi_pos.ne']; ring
    obtain ⟨hfin, hcard⟩ := hn_loc (φ k) hk (σSeq (φ k)) (Real.sqrt_nonneg _) hσ_eq w hball_sub
    rw [one_pow, mul_one] at hcard; exact ⟨hfin, Nat.le_floor hcard⟩
  obtain ⟨B₀, hB₀⟩ := ((isBesselFamily_fockNormKernel_tfae (α := Real.pi) Λ).out 3 1).mp hBDC
  obtain ⟨K, δ, hδ, n_ud, hud⟩ := exists_iUnion_uniformlyDiscrete_of_isMZFamily hMZ (ε := 1 / 4)
    (by norm_num) (by norm_num)
  let A' : ℝ := A / (4 * ((K : ℝ) + 1))
  have hlow_all : ∀ f : BargmannFockSpace Real.pi,
      A' * ‖f‖ ^ 2 ≤ ∑' x : Λ, ‖⟪fockNormKernel Real.pi x, f⟫_ℂ‖ ^ 2 := by
    have hclosed : IsClosed {f : BargmannFockSpace Real.pi |
        A' * ‖f‖ ^ 2 ≤ ‖hB₀.analysisCLM f‖ ^ 2} :=
      isClosed_le (continuous_const.mul (continuous_norm.pow 2))
        ((hB₀.analysisCLM.continuous.norm).pow 2)
    have hsub : (⋃ N : ℕ, (fockPolySubspace N : Set (BargmannFockSpace Real.pi))) ⊆
        {f : BargmannFockSpace Real.pi | A' * ‖f‖ ^ 2 ≤ ‖hB₀.analysisCLM f‖ ^ 2} := by
      rintro f hf; obtain ⟨N, hN⟩ := Set.mem_iUnion.mp hf
      rw [Set.mem_ofPred_eq, hB₀.norm_analysisCLM_apply_sq]
      exact lower_bound_on_fockPolySubspace hMZ hφ hwφ hBDC hB₀ hδ hud N ⟨f, hN⟩
    have huniv : (Set.univ : Set (BargmannFockSpace Real.pi)) ⊆
        {f : BargmannFockSpace Real.pi | A' * ‖f‖ ^ 2 ≤ ‖hB₀.analysisCLM f‖ ^ 2} := by
      rw [← dense_iUnion_fockPolySubspace.closure_eq, ← hclosed.closure_eq]
      exact closure_mono hsub
    intro f; rw [← hB₀.norm_analysisCLM_apply_sq]; exact huniv (Set.mem_univ f)
  have hAB' : A' ≤ B₀ := by
    have h0_norm : ‖fockMonomial Real.pi 0‖ = 1 := (orthonormal_fockMonomial (α := Real.pi)).1 0
    have hlo := hlow_all (fockMonomial Real.pi 0)
    have hhi := hB₀.tsum_le (fockMonomial Real.pi 0)
    rw [h0_norm, one_pow, mul_one] at hlo hhi; linarith
  refine ⟨A', B₀, ?_⟩
  have hfun : (fun x : Λ ↦ RKHS.normKerFun (BargmannFockSpace Real.pi) (x : ℂ)) =
      fun x : Λ ↦ fockNormKernel Real.pi (x : ℂ) :=
    funext fun x ↦ normKerFun_bargmannFockSpace Real.pi x
  rw [RKHS.isSamplingSet_iff_isHilbertFrame
      (fun z _ ↦ scalarKer_bargmannFockSpace_ne_zero Real.pi z),
    hfun, InnerProductSpace.isHilbertFrame_iff]
  exact ⟨div_pos hMZ.pos_left (by positivity), hAB',
    fun f ↦ ⟨hB₀.summable f, hlow_all f, hB₀.tsum_le f⟩⟩

/-- Weak limits of Marcinkiewicz–Zygmund families are Fock sampling sets: every weak limit `Λ`
of a Marcinkiewicz–Zygmund family `Λseq` for `fockPolySubspace n` is a sampling set for
`BargmannFockSpace Real.pi`. -/
theorem exists_isSamplingSet_of_isMZFamily_of_isWeakLimit
    {Λseq : ℕ → Set ℂ} {A B : ℝ} (hMZ : IsMZFamily Λseq A B)
    {Λ : Set ℂ} (hw : IsWeakLimit Λseq Λ) :
    ∃ A' B' : ℝ, RKHS.IsSamplingSet (BargmannFockSpace Real.pi) Λ A' B' :=
  exists_isSamplingSet_of_isMZFamily_of_isSubseqWeakLimit hMZ hw.isSubseqWeakLimit

end Papers.arxiv_2109_11825
