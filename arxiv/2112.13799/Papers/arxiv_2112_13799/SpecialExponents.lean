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

public import Papers.arxiv_2112_13799.ConjPowFourier
public import Papers.arxiv_2112_13799.DualInfimum

import PaperLib.Analysis.Fourier.Summability.Convergence
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import TauCeti.Analysis.Fourier.Uniqueness
import TauCeti.MeasureTheory.Function.Lp.Duality

/-!
# Special Exponents $p = 2j/(2j-1)$, Theorem `\ref{th:trig-th}`, and Supports

Formalizes Sections 1 and 3 results for special exponents $p = \frac{2j}{2j-1}$ ($j > 1$) from
John J. F. Fournier and Dean Vrecko, *"Minimal Fourier majorants in $L^p$"* (`arXiv:2112.13799`,
2021-12-24):

* `remark_vanishOnSupportOfG`: `\eqref{eq:KeyInequality}` $\sum_n \hat g(n) |c(n)| \le
  \|g\|_{2j}\|f\|_p$ whenever $|c| \le |\hat f|$ on the support of $\hat g$ (L2119–2181).
* `lemma_th_special` (`\ref{th:special}`, L1843–1865): minimal partial majorants are minimal
  full majorants when $p' = 2j$, and $K_p(c) \ge 1/\|f\|_p$ when $|c| \le |\hat f|$.
* `theorem_trig_th` (`\ref{th:trig-th}`, L414–449, L1986–2029): existence, $L^p$ norm bound,
  uniqueness, factorization $(\overline G)^{j-1} G^j$, slackness, and support of minimal majorants.
* `corollary_th_supports` (`\ref{th:supports}`, L451–462, L2031–2064): support containment in
  `sumCopiesDiff j (support (fourierCoeff f))` and trigonometric-polynomial preservation.

## Source correspondence

* Section 1 ()
* Section 3 (Remark `\ref{rm:VanishOnSupportOfG}`)

## Formalization Notes

None in this module.
-/

@[expose] public section

open MeasureTheory Filter Metric
open scoped ENNReal Topology ComplexConjugate

namespace Papers.arxiv_2112_13799

section SpecialResults

variable {T : ℝ} [Fact (0 < T)]

private theorem keyInequality_trigPoly {j : ℕ} (hj : 1 < j) {c : ℤ → ℂ}
    {f g : AddCircle T → ℂ}
    (hf : MemLp f (ENNReal.ofReal (specialExponent j)) AddCircle.haarAddCircle)
    (hg : IsTrigPoly g) (hg_nn : HasNonnegFourierCoeff g)
    (hle : ∀ n : ℤ, fourierCoeff g n ≠ 0 → ‖c n‖ ≤ ‖fourierCoeff f n‖) :
    (∑' n : ℤ, (fourierCoeff g n).re * ‖c n‖) ≤
      (eLpNorm g (ENNReal.ofReal (2 * (j : ℝ))) AddCircle.haarAddCircle).toReal *
        (eLpNorm f (ENNReal.ofReal (specialExponent j)) AddCircle.haarAddCircle).toReal := by
  let p := specialExponent j
  have hpq := holderConjugate_specialExponent hj
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hpq.lt.le
  have : ENNReal.HolderConjugate (ENNReal.ofReal (2 * (j : ℝ))) (ENNReal.ofReal p) :=
    ennreal_holderConjugate_ofReal hpq.symm
  let ε : ℤ → ℂ := fun n ↦
    if fourierCoeff g n ≠ 0 ∧ fourierCoeff f n ≠ 0 then
      ((‖c n‖ : ℝ) : ℂ) / starRingEnd ℂ (fourierCoeff f n)
    else 0
  have hε_norm : ∀ n : ℤ, ‖ε n‖ ≤ 1 := fun n ↦ by
    dsimp only [ε]
    split_ifs with h
    · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _), RCLike.norm_conj]
      exact (div_le_one (norm_pos_iff.mpr h.2)).mpr (hle n h.1)
    · simp
  have hε_eq : ∀ n : ℤ, fourierCoeff g n ≠ 0 →
      ε n * starRingEnd ℂ (fourierCoeff f n) = ((‖c n‖ : ℝ) : ℂ) := fun n hgn ↦ by
    by_cases hfn : fourierCoeff f n = 0
    · have hc0 : ‖c n‖ ≤ 0 := by simpa [hfn] using hle n hgn
      have hcn0 : c n = 0 := norm_eq_zero.mp (le_antisymm hc0 (norm_nonneg _))
      simp [ε, hgn, hfn, hcn0]
    · dsimp only [ε]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨hgn, hfn⟩ h,
        div_mul_cancel₀ _ ((map_ne_zero (starRingEnd ℂ)).mpr hfn)]
  let S : Finset ℤ := hg.finite_support_fourierCoeff.toFinset
  have hsupp : ∀ n, n ∉ S → fourierCoeff g n = 0 := fun n hn ↦ by
    by_contra hne
    exact hn ((Set.Finite.mem_toFinset _).mpr hne)
  let k : AddCircle T → ℂ := AddCircle.trigExpSum S (fun n ↦ ε n * fourierCoeff g n)
  have hk_coeff : ∀ n : ℤ, fourierCoeff k n = ε n * fourierCoeff g n := fun n ↦ by
    dsimp only [k]
    rw [AddCircle.fourierCoeff_trigExpSum]
    split_ifs with hn
    · rfl
    · rw [hsupp n hn, mul_zero]
  have hk_maj : AddCircle.IsFourierMajorant k g := by
    refine ⟨AddCircle.integrable_trigExpSum S _, hg.integrable, fun n ↦ ⟨(hg_nn n).1, ?_⟩⟩
    rw [hk_coeff n, norm_mul]
    calc ‖ε n‖ * ‖fourierCoeff g n‖
        ≤ 1 * ‖fourierCoeff g n‖ := mul_le_mul_of_nonneg_right (hε_norm n) (norm_nonneg _)
      _ = (fourierCoeff g n).re := by
          rw [one_mul]
          conv_lhs =>
            rw [← Complex.re_add_im (fourierCoeff g n), (hg_nn n).1,
              Complex.ofReal_zero, zero_mul, add_zero, Complex.norm_real,
              Real.norm_of_nonneg (hg_nn n).2]
  have htsum_eq : ((∑' n : ℤ, (fourierCoeff g n).re * ‖c n‖ : ℝ) : ℂ) =
      ∫ x, k x * starRingEnd ℂ (f x) ∂AddCircle.haarAddCircle := by
    have hsum_real : (∑' n : ℤ, (fourierCoeff g n).re * ‖c n‖) =
        ∑ n ∈ S, (fourierCoeff g n).re * ‖c n‖ :=
      tsum_eq_sum fun n hn ↦ by rw [hsupp n hn, Complex.zero_re, zero_mul]
    have hint_k : (∫ x, k x * starRingEnd ℂ (f x) ∂AddCircle.haarAddCircle) =
        ∑ n ∈ S, fourierCoeff k n * starRingEnd ℂ (fourierCoeff f n) := by
      have heq : (fun x ↦ k x * starRingEnd ℂ (f x)) =
          fun x ↦ ∑ n ∈ S, fourierCoeff k n * (fourier n x * starRingEnd ℂ (f x)) := by
        ext x
        conv_lhs =>
          rw [show k x = AddCircle.trigExpSum S (fun m ↦ ε m * fourierCoeff g m) x from rfl,
            AddCircle.trigExpSum_apply, Finset.sum_mul]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [hk_coeff n]
        ring
      rw [heq, integral_finsetSum S]
      · refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [integral_const_mul]
        congr 1
        rw [fourierCoeff, ← integral_conj]
        congr 1 with x
        simp [smul_eq_mul]
      · intro n _
        exact ((((memLp_conj hf).integrable hp1).fourier_smul n).congr
          (ae_of_all _ fun x ↦ by simp [smul_eq_mul])).const_mul _
    rw [hsum_real, hint_k, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    by_cases hgn : fourierCoeff g n = 0
    · rw [hgn, hk_coeff n, hgn, mul_zero, zero_mul, Complex.zero_re, zero_mul, Complex.ofReal_zero]
    · have hg_real : fourierCoeff g n = (((fourierCoeff g n).re : ℝ) : ℂ) :=
        Complex.ext rfl (hg_nn n).1
      calc (((fourierCoeff g n).re * ‖c n‖ : ℝ) : ℂ)
          = (((fourierCoeff g n).re : ℝ) : ℂ) * ((‖c n‖ : ℝ) : ℂ) := Complex.ofReal_mul _ _
        _ = (((fourierCoeff g n).re : ℝ) : ℂ) * (ε n * starRingEnd ℂ (fourierCoeff f n)) := by
            rw [hε_eq n hgn]
        _ = fourierCoeff k n * starRingEnd ℂ (fourierCoeff f n) := by
            rw [hk_coeff n, ← hg_real, mul_left_comm, mul_assoc]
  have hup := (AddCircle.hasUpperMajorantProperty_two_mul (T := T) (by omega : 1 ≤ j)).2 k g
    (AddCircle.continuous_trigExpSum S _) hg.continuous hk_maj
  have hholder := TauCeti.enorm_integral_mul_le (μ := AddCircle.haarAddCircle (T := T))
    (p := ENNReal.ofReal (2 * (j : ℝ))) (q := ENNReal.ofReal p)
    (u := k) (v := fun x ↦ starRingEnd ℂ (f x))
  have hstar : eLpNorm (fun x ↦ starRingEnd ℂ (f x)) (ENNReal.ofReal p)
      AddCircle.haarAddCircle = eLpNorm f (ENNReal.ofReal p) AddCircle.haarAddCircle :=
    eLpNorm_star (f := f) (p := ENNReal.ofReal p) (μ := AddCircle.haarAddCircle)
  rw [hstar] at hholder
  have hnorm_eq : ‖∫ x, k x * starRingEnd ℂ (f x) ∂AddCircle.haarAddCircle‖ =
      ∑' n : ℤ, (fourierCoeff g n).re * ‖c n‖ := by
    rw [← htsum_eq, Complex.norm_real, Real.norm_of_nonneg (tsum_nonneg fun n ↦
      mul_nonneg (hg_nn n).2 (norm_nonneg _))]
  have hk_mem := AddCircle.memLp_trigExpSum (T := T) S (fun n ↦ ε n * fourierCoeff g n)
    (ENNReal.ofReal (2 * (j : ℝ)))
  have hg_mem := hg.memLp (ENNReal.ofReal (2 * (j : ℝ)))
  have htoReal := ENNReal.toReal_mono (ENNReal.mul_ne_top hk_mem.eLpNorm_ne_top hf.eLpNorm_ne_top)
    hholder
  rw [eNorm_eq_nnNorm, ENNReal.coe_toReal, coe_nnNorm, hnorm_eq, ENNReal.toReal_mul] at htoReal
  have hgk : (eLpNorm k (ENNReal.ofReal (2 * (j : ℝ))) AddCircle.haarAddCircle).toReal ≤
      (eLpNorm g (ENNReal.ofReal (2 * (j : ℝ))) AddCircle.haarAddCircle).toReal :=
    ENNReal.toReal_mono hg_mem.eLpNorm_ne_top (by
      simpa only [show ((2 * j : ℕ) : ℝ) = 2 * (j : ℝ) by push_cast; rfl] using hup)
  exact htoReal.trans (mul_le_mul_of_nonneg_right hgk ENNReal.toReal_nonneg)

/-- **Remark `\ref{rm:VanishOnSupportOfG}` / `\eqref{eq:KeyInequality}`** (L2119–2181):
for `1 < j`, `p = 2j/(2j-1)`, `f ∈ L^p`, and `g ∈ L^{2j}` with `HasNonnegFourierCoeff g`,
if `|c n| ≤ |fourierCoeff f n|` on the support of `fourierCoeff g`, then the nonnegative
series `n ↦ (fourierCoeff g n).re * ‖c n‖` is summable and bounded by `‖g‖_{2j} * ‖f‖_p`. -/
theorem remark_vanishOnSupportOfG {j : ℕ} (hj : 1 < j) {c : ℤ → ℂ} {f g : AddCircle T → ℂ}
    (hf : MemLp f (ENNReal.ofReal (specialExponent j)) AddCircle.haarAddCircle)
    (hg : MemLp g (ENNReal.ofReal (2 * (j : ℝ))) AddCircle.haarAddCircle)
    (hg_nn : HasNonnegFourierCoeff g)
    (hle : ∀ n : ℤ, fourierCoeff g n ≠ 0 → ‖c n‖ ≤ ‖fourierCoeff f n‖) :
    Summable (fun n : ℤ ↦ (fourierCoeff g n).re * ‖c n‖) ∧
      (∑' n : ℤ, (fourierCoeff g n).re * ‖c n‖) ≤
        (eLpNorm g (ENNReal.ofReal (2 * (j : ℝ))) AddCircle.haarAddCircle).toReal *
          (eLpNorm f (ENNReal.ofReal (specialExponent j)) AddCircle.haarAddCircle).toReal := by
  have hpq := holderConjugate_specialExponent hj
  have h2j1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (2 * (j : ℝ)) := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith [hpq.symm.lt])
  have hg_int : Integrable g AddCircle.haarAddCircle := hg.integrable h2j1
  let B : ℝ := (eLpNorm g (ENNReal.ofReal (2 * (j : ℝ))) AddCircle.haarAddCircle).toReal *
    (eLpNorm f (ENNReal.ofReal (specialExponent j)) AddCircle.haarAddCircle).toReal
  let gN := fun N : ℕ ↦ AddCircle.circleCesaroMean (T := T) N g
  have htend_F : ∀ s : Finset ℤ,
      Tendsto (fun N : ℕ ↦ ∑ n ∈ s, (fourierCoeff (gN N) n).re * ‖c n‖)
        atTop (𝓝 (∑ n ∈ s, (fourierCoeff g n).re * ‖c n‖)) := by
    classical
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a t hat ih =>
      simp only [Finset.sum_insert hat]
      exact (((Complex.continuous_re.continuousAt.tendsto).comp
        (tendsto_fourierCoeff_circleCesaroMean (T := T) a)).mul tendsto_const_nhds).add ih
  have hfin_bound : ∀ F : Finset ℤ,
      ∑ n ∈ F, (fourierCoeff g n).re * ‖c n‖ ≤ B := fun F ↦ by
    have hboundN : ∀ N : ℕ, ∑ n ∈ F, (fourierCoeff (gN N) n).re * ‖c n‖ ≤ B := fun N ↦ by
      have hgn_nn := hasNonnegFourierCoeff_circleCesaroMean hg_int hg_nn N
      have hgle : ∀ n : ℤ, fourierCoeff (gN N) n ≠ 0 → ‖c n‖ ≤ ‖fourierCoeff f n‖ :=
        fun n hn ↦ hle n fun h0 ↦ by
          have hce : AddCircle.circleCesaroMean (T := T) N g =
              AddCircle.trigExpSum (Finset.Ioo (-(N : ℤ)) N)
                (fun m ↦ ((1 - |(m : ℝ)| / N : ℝ) : ℂ) * fourierCoeff g m) := by
            ext x
            rw [AddCircle.circleCesaroMean_eq_sum, AddCircle.trigExpSum_apply]
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            rw [smul_eq_mul, smul_eq_mul]; ring
          change fourierCoeff (AddCircle.circleCesaroMean (T := T) N g) n ≠ 0 at hn
          rw [hce, AddCircle.fourierCoeff_trigExpSum, h0, mul_zero, ite_self] at hn
          exact hn rfl
      have hkey := keyInequality_trigPoly hj hf (isTrigPoly_circleCesaroMean N g) hgn_nn hgle
      have hsum_le : ∑ n ∈ F, (fourierCoeff (gN N) n).re * ‖c n‖ ≤
          ∑' n : ℤ, (fourierCoeff (gN N) n).re * ‖c n‖ := by
        refine Summable.sum_le_tsum F (fun n _ ↦ mul_nonneg (hgn_nn n).2 (norm_nonneg _)) ?_
        refine summable_of_ne_finset_zero
          (s := (isTrigPoly_circleCesaroMean N g).finite_support_fourierCoeff.toFinset)
          fun n hn ↦ ?_
        have h0 : fourierCoeff (gN N) n = 0 := by
          by_contra hne; exact hn ((Set.Finite.mem_toFinset _).mpr hne)
        rw [h0, Complex.zero_re, zero_mul]
      have hnormN : (eLpNorm (gN N) (ENNReal.ofReal (2 * (j : ℝ))) AddCircle.haarAddCircle).toReal ≤
          (eLpNorm g (ENNReal.ofReal (2 * (j : ℝ))) AddCircle.haarAddCircle).toReal :=
        ENNReal.toReal_mono hg.eLpNorm_ne_top (AddCircle.eLpNorm_circleCesaroMean_le h2j1 N hg)
      exact hsum_le.trans (hkey.trans (mul_le_mul_of_nonneg_right hnormN ENNReal.toReal_nonneg))
    exact le_of_tendsto (htend_F F) (Eventually.of_forall hboundN)
  have hsumm : Summable fun n : ℤ ↦ (fourierCoeff g n).re * ‖c n‖ :=
    summable_of_sum_le (fun n ↦ mul_nonneg (hg_nn n).2 (norm_nonneg _)) hfin_bound
  exact ⟨hsumm, hsumm.tsum_le_of_sum_le hfin_bound⟩

/-- **Lemma `\ref{th:special}`** (Section 3, L1843–1865):
For $p = 2j/(2j-1)$ ($j > 1$):
1. If $\check c$ admits an $L^p$ partial majorant, its minimal $L^p$ partial majorant is also a
   full majorant of minimal $L^p$ norm.
2. If $c$ is nontrivial and $|c| \le |\hat f|$ for some $f \in L^p$, then
   $K_p(c) \ge 1 / \|f\|_p$. -/
theorem lemma_th_special {j : ℕ} (hj : 1 < j) (c : ℤ → ℂ) :
    (∀ F : AddCircle T → ℂ, IsMinimalPartialMajorant (specialExponent j) c F →
      IsFullMajorant c F ∧
        (∀ E : AddCircle T → ℂ, IsFullMajorant c E →
          MemLp E (ENNReal.ofReal (specialExponent j)) AddCircle.haarAddCircle →
          eLpNorm F (ENNReal.ofReal (specialExponent j)) AddCircle.haarAddCircle ≤
            eLpNorm E (ENNReal.ofReal (specialExponent j)) AddCircle.haarAddCircle)) ∧
    ((∃ n : ℤ, c n ≠ 0) → ∀ f : AddCircle T → ℂ,
      MemLp f (ENNReal.ofReal (specialExponent j)) AddCircle.haarAddCircle →
      (∀ n : ℤ, ‖c n‖ ≤ ‖fourierCoeff f n‖) →
      1 / (eLpNorm f (ENNReal.ofReal (specialExponent j)) AddCircle.haarAddCircle).toReal ≤
        Kp T (specialExponent j) c) := by
  let p := specialExponent j
  have hpq := holderConjugate_specialExponent hj
  constructor
  · intro F hF
    have hcl := corollary_th_classical hpq.lt hF
    let G := LpPowDual p F
    have hG_mem : MemLp G (ENNReal.ofReal (2 * (j : ℝ))) AddCircle.haarAddCircle :=
      memLp_LpPowDual hpq hF.2.1
    have hF_eq : F = conjPowFactor j G := by
      rw [conjPowFactor_eq_LpPowDual (by omega : 1 ≤ j)]
      exact (LpPowDual_LpPowDual hpq F).symm
    have hF_nn : HasNonnegFourierCoeff F := by
      rw [hF_eq]
      exact hcl.1.conjPowFactor hj hG_mem
    have hF_full : IsFullMajorant c F := by
      refine ⟨hF.1.1, fun n ↦ ⟨(hF_nn n).1, ?_⟩⟩
      by_cases hcn : c n = 0
      · rw [hcn, norm_zero]; exact (hF_nn n).2
      · exact (hF.1.2 n hcn).2
    exact ⟨hF_full, fun E hE hmE ↦ hF.2.2 E hE.isPartialMajorant hmE⟩
  · intro ⟨n₀, hn₀⟩ f hf hle
    have hf_norm_pos :
        0 < (eLpNorm f (ENNReal.ofReal p) AddCircle.haarAddCircle).toReal := by
      by_contra! hle0
      have h0_enn : eLpNorm f (ENNReal.ofReal p) AddCircle.haarAddCircle = 0 :=
        (ENNReal.toReal_eq_zero_iff _).mp (le_antisymm hle0 ENNReal.toReal_nonneg)
          |>.resolve_right hf.eLpNorm_ne_top
      have hae0 := (eLpNorm_eq_zero_iff (ENNReal.ofReal_pos.mpr hpq.pos).ne').mp h0_enn
      have hf0 : fourierCoeff f n₀ = 0 := by rw [fourierCoeff_congr_ae hae0]; simp [fourierCoeff]
      have hcn0 : ‖c n₀‖ ≤ 0 := by simpa [hf0] using hle n₀
      exact hn₀ (norm_eq_zero.mp (le_antisymm hcn0 (norm_nonneg _)))
    have hR_ne : (RSet T c).Nonempty := by
      let a : ℂ := ((‖c n₀‖⁻¹ : ℝ) : ℂ)
      let g₀ : AddCircle T → ℂ := AddCircle.trigExpSum {n₀} (fun _ ↦ a)
      have hg₀_coeff : ∀ n : ℤ, fourierCoeff g₀ n = if n = n₀ then a else 0 := fun n ↦ by
        simp [g₀, AddCircle.fourierCoeff_trigExpSum]
      refine ⟨g₀, isTrigPoly_trigExpSum _ _, fun n ↦ ?_, fun n hn ↦ ?_, ?_⟩
      · rw [hg₀_coeff n]
        split_ifs
        · simp only [a, Complex.ofReal_im, Complex.ofReal_re]
          exact ⟨trivial, inv_nonneg.mpr (norm_nonneg _)⟩
        · simp
      · rw [hg₀_coeff n]
        split_ifs with heq
        · exfalso; exact hn₀ (heq ▸ hn)
        · rfl
      · have heq : (fun n : ℤ ↦ ‖c n‖ * (fourierCoeff g₀ n).re) =
            fun n : ℤ ↦ if n = n₀ then ‖c n₀‖ * ‖c n₀‖⁻¹ else 0 := by
          ext n; rw [hg₀_coeff n]
          split_ifs with heq
          · subst heq; simp [a]
          · simp
        rw [heq, tsum_ite_eq, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hn₀)]
    have h2j_eq : p / (p - 1) = 2 * (j : ℝ) := by
      have hinv := hpq.inv_add_inv_eq_one
      have hq_pos := hpq.symm.pos
      have hp1 : p - 1 ≠ 0 := (sub_pos.mpr hpq.lt).ne'
      field_simp [hpq.pos.ne', hq_pos.ne', hp1] at hinv ⊢
      linarith
    refine le_csInf (hR_ne.image _) ?_
    rintro _ ⟨g, hg, rfl⟩
    dsimp only
    rw [h2j_eq, div_le_iff₀ hf_norm_pos]
    have hkey := keyInequality_trigPoly hj hf hg.1 hg.2.1 (fun n _ ↦ hle n)
    have hsum1 : (∑' n : ℤ, (fourierCoeff g n).re * ‖c n‖) = 1 := by
      simpa only [mul_comm] using hg.2.2.2
    linarith

/-- **Theorem `\ref{th:trig-th}`** (Section 1, L414–449; Section 3, L1986–2029):
For `p = specialExponent j` (`1 < j`) and `f ∈ L^p`: `f` has a minimal $L^p$ majorant with
`‖F‖_p ≤ ‖f‖_p`, unique a.e., and for every minimal $L^p$ majorant `F` of `f`, `G = LpPowDual p F`
is a `p`-conjugate of `f` factoring `F =ᵐ conjPowFactor j G`. -/
theorem theorem_trig_th {j : ℕ} (hj : 1 < j) {f : AddCircle T → ℂ}
    (hf : MemLp f (ENNReal.ofReal (specialExponent j)) AddCircle.haarAddCircle) :
    (∃ F : AddCircle T → ℂ, IsMinimalMajorant (specialExponent j) f F ∧
      eLpNorm F (ENNReal.ofReal (specialExponent j)) AddCircle.haarAddCircle ≤
        eLpNorm f (ENNReal.ofReal (specialExponent j)) AddCircle.haarAddCircle) ∧
    (∀ F : AddCircle T → ℂ, IsMinimalMajorant (specialExponent j) f F →
      eLpNorm F (ENNReal.ofReal (specialExponent j)) AddCircle.haarAddCircle ≤
        eLpNorm f (ENNReal.ofReal (specialExponent j)) AddCircle.haarAddCircle ∧
      IsPConjugate j f (LpPowDual (specialExponent j) F) ∧
      F =ᵐ[AddCircle.haarAddCircle] conjPowFactor j (LpPowDual (specialExponent j) F) ∧
      ∀ F' : AddCircle T → ℂ, IsMinimalMajorant (specialExponent j) f F' →
        F' =ᵐ[AddCircle.haarAddCircle] F) := by
  let p := specialExponent j
  have hpq := holderConjugate_specialExponent hj
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hpq.lt.le
  have hf_int : Integrable f AddCircle.haarAddCircle := hf.integrable hp1
  have hex_min : ∃ F₀ : AddCircle T → ℂ, IsMinimalMajorant p f F₀ ∧
      eLpNorm F₀ (ENNReal.ofReal p) AddCircle.haarAddCircle ≤
        eLpNorm f (ENNReal.ofReal p) AddCircle.haarAddCircle := by
    by_cases hc_ne : ∃ n : ℤ, fourierCoeff f n ≠ 0
    · have hspec := lemma_th_special (T := T) hj (fourierCoeff f)
      have hKp_ge := hspec.2 hc_ne f hf (fun _ ↦ le_rfl)
      have hf_pos : 0 < (eLpNorm f (ENNReal.ofReal p) AddCircle.haarAddCircle).toReal := by
        by_contra! hle0
        have h0_enn : eLpNorm f (ENNReal.ofReal p) AddCircle.haarAddCircle = 0 :=
          (ENNReal.toReal_eq_zero_iff _).mp (le_antisymm hle0 ENNReal.toReal_nonneg)
            |>.resolve_right hf.eLpNorm_ne_top
        have hae0 := (eLpNorm_eq_zero_iff (ENNReal.ofReal_pos.mpr hpq.pos).ne').mp h0_enn
        obtain ⟨n₀, hn₀⟩ := hc_ne
        exact hn₀ (by rw [fourierCoeff_congr_ae hae0]; simp [fourierCoeff])
      have hKp_pos : 0 < Kp T p (fourierCoeff f) := lt_of_lt_of_le (one_div_pos.mpr hf_pos) hKp_ge
      obtain ⟨F₀, _, hF₀_min, hF₀_norm, _⟩ := (lemma_th_norm hpq.lt hc_ne).2 hKp_pos
      have hF₀_full := (hspec.1 F₀ hF₀_min).1
      have hF₀_maj : AddCircle.IsFourierMajorant f F₀ :=
        (isFullMajorant_fourierCoeff_iff hf_int).mp hF₀_full
      have hF₀_min_full : IsMinimalMajorant p f F₀ := by
        refine ⟨hF₀_maj, hF₀_min.2.1, fun E hE hmE ↦ ?_⟩
        exact (hspec.1 F₀ hF₀_min).2 E ((isFullMajorant_fourierCoeff_iff hf_int).mpr hE) hmE
      have hnorm_le_real : (eLpNorm F₀ (ENNReal.ofReal p) AddCircle.haarAddCircle).toReal ≤
          (eLpNorm f (ENNReal.ofReal p) AddCircle.haarAddCircle).toReal := by
        rw [hF₀_norm, one_div]
        exact inv_le_of_inv_le₀ hf_pos (by simpa only [one_div] using hKp_ge)
      refine ⟨F₀, hF₀_min_full, ?_⟩
      rw [← ENNReal.ofReal_toReal hF₀_min.2.1.eLpNorm_ne_top,
        ← ENNReal.ofReal_toReal hf.eLpNorm_ne_top]
      exact ENNReal.ofReal_le_ofReal hnorm_le_real
    · push Not at hc_ne
      have h0_maj : AddCircle.IsFourierMajorant f (0 : AddCircle T → ℂ) := by
        refine ⟨hf_int, integrable_zero _ _ _, fun n ↦ ?_⟩
        rw [hc_ne n, norm_zero]
        simp [fourierCoeff]
      refine ⟨0, ⟨h0_maj, MemLp.zero, fun _ _ _ ↦ by simp⟩, by simp⟩
  refine ⟨hex_min, fun F hF ↦ ?_⟩
  obtain ⟨F₀, hF₀, hF₀_le⟩ := hex_min
  have huniq := existsUnique_minimalMajorant hpq.lt hF₀.1 hF₀.2.1
  have hF_ae : F =ᵐ[AddCircle.haarAddCircle] F₀ :=
    huniq.choose_spec.2 F hF |>.trans (huniq.choose_spec.2 F₀ hF₀).symm
  have hF_le : eLpNorm F (ENNReal.ofReal p) AddCircle.haarAddCircle ≤
      eLpNorm f (ENNReal.ofReal p) AddCircle.haarAddCircle := by
    rw [eLpNorm_congr_ae hF_ae]
    exact hF₀_le
  have hF_part : IsMinimalPartialMajorant p (fourierCoeff f) F := by
    refine ⟨((isFullMajorant_fourierCoeff_iff hf_int).mpr hF.1).isPartialMajorant, hF.2.1,
      fun E hE hmE ↦ ?_⟩
    obtain ⟨F_min_part, hF_min_part, _⟩ := existsUnique_minimalPartialMajorant hpq.lt hE hmE
    have hF_min_full := (lemma_th_special hj (fourierCoeff f)).1 F_min_part hF_min_part
    have hF_min_maj := (isFullMajorant_fourierCoeff_iff hf_int).mp hF_min_full.1
    exact (hF.2.2 F_min_part hF_min_maj hF_min_part.2.1).trans (hF_min_part.2.2 E hE hmE)
  have hcl := corollary_th_classical hpq.lt hF_part
  let G := LpPowDual p F
  have hG_mem : MemLp G (ENNReal.ofReal (2 * (j : ℝ))) AddCircle.haarAddCircle :=
    memLp_LpPowDual hpq hF.2.1
  have hF_factor : F =ᵐ[AddCircle.haarAddCircle] conjPowFactor j G := by
    rw [conjPowFactor_eq_LpPowDual (by omega : 1 ≤ j)]
    exact EventuallyEq.of_eq (LpPowDual_LpPowDual hpq F).symm
  have hF_maj_factor : AddCircle.IsFourierMajorant f (conjPowFactor j G) := by
    refine ⟨hf_int, (memLp_conjPowFactor hj hG_mem).integrable hp1, fun n ↦ ?_⟩
    rw [← fourierCoeff_congr_ae hF_factor]
    exact ⟨hF.1.im_fourierCoeff_eq_zero n, hF.1.norm_fourierCoeff_le_re n⟩
  refine ⟨hF_le, ⟨hG_mem, hcl.1, hF_maj_factor, fun n hlt ↦ ?_, hcl.2.1⟩, hF_factor,
    fun F' hF' ↦ (huniq.choose_spec.2 F' hF').trans (huniq.choose_spec.2 F hF).symm⟩
  by_cases hfn : fourierCoeff f n = 0
  · exact hcl.2.1 n hfn
  · rw [← fourierCoeff_congr_ae hF_factor] at hlt
    exact hcl.2.2 n hfn hlt

/-- **Corollary `\ref{th:supports}`** (Section 1, L451–462; Section 3, L2031–2064):
if `S = Function.support (fourierCoeff f)` (`f ∈ L^p`, `p = specialExponent j`, `1 < j`), then the
Fourier support of the minimal $L^p$ majorant `F` of `f` lies in `sumCopiesDiff j S`, and if `f`
is a trigonometric polynomial, then `F` agrees a.e. with a trigonometric polynomial minimal majorant
(and has finite Fourier support). -/
theorem corollary_th_supports {j : ℕ} (hj : 1 < j) {f F : AddCircle T → ℂ}
    (hf : MemLp f (ENNReal.ofReal (specialExponent j)) AddCircle.haarAddCircle)
    (hF : IsMinimalMajorant (specialExponent j) f F) :
    (∀ n : ℤ, fourierCoeff F n ≠ 0 →
      n ∈ sumCopiesDiff j (Function.support (fourierCoeff f))) ∧
    (IsTrigPoly f → (Function.support (fourierCoeff F)).Finite ∧
      ∃ F₀ : AddCircle T → ℂ, IsMinimalMajorant (specialExponent j) f F₀ ∧
        IsTrigPoly F₀ ∧ F₀ =ᵐ[AddCircle.haarAddCircle] F) := by
  have hpq := holderConjugate_specialExponent hj
  have h2j1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (2 * (j : ℝ)) := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith [hpq.symm.lt])
  have htrig := (theorem_trig_th hj hf).2 F hF
  let G := LpPowDual (specialExponent j) F
  rcases htrig.2.1 with ⟨hG_mem, -, -, -, hG_supp⟩
  have hF_eq : F =ᵐ[AddCircle.haarAddCircle] conjPowFactor j G := htrig.2.2.1
  constructor
  · intro n hn
    by_contra hnotin
    have hcoeff_N : ∀ N : ℕ,
        fourierCoeff (conjPowFactor j (AddCircle.circleCesaroMean (T := T) N G)) n = 0 :=
      fun N ↦ by
      classical
      let S_N : Finset ℤ :=
        (Finset.Ioo (-(N : ℤ)) N).filter (fun m ↦ fourierCoeff f m ≠ 0)
      let d_N : ℤ → ℂ :=
        fun m ↦ ((1 - |(m : ℝ)| / N : ℝ) : ℂ) * fourierCoeff G m
      have hce : AddCircle.circleCesaroMean (T := T) N G = AddCircle.trigExpSum S_N d_N := by
        ext x
        rw [AddCircle.circleCesaroMean_eq_sum, AddCircle.trigExpSum_apply,
          ← Finset.sum_subset (Finset.filter_subset
            (fun m : ℤ ↦ fourierCoeff f m ≠ 0) (Finset.Ioo (-(N : ℤ)) N))]
        · refine Finset.sum_congr rfl fun m _ ↦ ?_
          dsimp only [d_N]; rw [smul_eq_mul, smul_eq_mul]; ring
        · intro m hm hmS
          have hfm : fourierCoeff f m = 0 := by
            by_contra hne
            exact hmS (Finset.mem_filter.mpr ⟨hm, hne⟩)
          have hGm : fourierCoeff G m = 0 := hG_supp m hfm
          simp only [hGm, smul_zero]
      by_contra hne
      rw [hce] at hne
      have hmem := support_conjPowFactor_trigExpSum j S_N d_N n hne
      rcases hmem with ⟨a, b, ha, hb, hab⟩
      refine hnotin ⟨a, b, fun i ↦ ?_, fun k ↦ ?_, hab⟩
      · exact (Finset.mem_filter.mp (Finset.mem_coe.mp (ha i))).2
      · exact (Finset.mem_filter.mp (Finset.mem_coe.mp (hb k))).2
    have hlim : Tendsto (fun _ : ℕ ↦ (0 : ℂ)) atTop
        (𝓝 (fourierCoeff (conjPowFactor j G) n)) :=
      (tendsto_fourierCoeff_conjPowFactor_circleCesaroMean hj hG_mem n).congr
        fun N ↦ hcoeff_N N
    have h0 : fourierCoeff (conjPowFactor j G) n = 0 :=
      tendsto_nhds_unique hlim tendsto_const_nhds
    rw [fourierCoeff_congr_ae hF_eq] at hn
    exact hn h0
  · intro hf_trig
    let S := hf_trig.finite_support_fourierCoeff.toFinset
    let G₀ : AddCircle T → ℂ := AddCircle.trigExpSum S (fourierCoeff G)
    have hG_coeff : ∀ m : ℤ, fourierCoeff G₀ m = fourierCoeff G m := fun m ↦ by
      dsimp only [G₀]
      rw [AddCircle.fourierCoeff_trigExpSum]
      split_ifs with hm
      · rfl
      · have hfm : fourierCoeff f m = 0 := by
          by_contra hne
          exact hm ((Set.Finite.mem_toFinset _).mpr hne)
        exact (hG_supp m hfm).symm
    have hG₀_ae : G₀ =ᵐ[AddCircle.haarAddCircle] G :=
      (AddCircle.integrable_trigExpSum S _).ae_eq_of_forall_fourierCoeff_eq
        (hG_mem.integrable h2j1) hG_coeff
    let F₀ := conjPowFactor j G₀
    have hF₀_trig : IsTrigPoly F₀ := isTrigPoly_conjPowFactor j (isTrigPoly_trigExpSum S _)
    have hF₀_ae : F₀ =ᵐ[AddCircle.haarAddCircle] F :=
      (conjPowFactor_congr_ae hG₀_ae).trans hF_eq.symm
    have hfin : (Function.support (fourierCoeff F)).Finite := by
      have hsupp_eq : Function.support (fourierCoeff F) = Function.support (fourierCoeff F₀) := by
        ext m; simp [fourierCoeff_congr_ae hF₀_ae]
      rw [hsupp_eq]
      exact hF₀_trig.finite_support_fourierCoeff
    exact ⟨hfin, F₀, hF.congr_ae hF₀_ae.symm, hF₀_trig, hF₀_ae⟩

end SpecialResults

end Papers.arxiv_2112_13799
