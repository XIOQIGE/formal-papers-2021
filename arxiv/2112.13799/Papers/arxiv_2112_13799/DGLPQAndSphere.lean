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

public import Papers.arxiv_2112_13799.SpecialExponents

import PaperLib.Analysis.Fourier.Summability.Convergence
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import TauCeti.MeasureTheory.Function.Lp.Duality

/-!
# DGLPQ Relaxed Dual Set $\widetilde{R_{p'}}$, Generalized Parseval, and Closed-Sphere Maximization

Formalizes the Section 4 equivalence with the Déchamps-Gondim–Lust-Piquard–Queffélec (DGLPQ)
relaxed dual problem `\widetilde{R_{p'}}(c)` (L2856–2975), a generalized Parseval identity on
`L^p × L^{2j}` for functions admitting $L^{2j}$ Fourier majorants, and the Section 1 closed-sphere
dual maximization formula (Remark L1078–1100) from John J. F. Fournier and Dean Vrecko,
*"Minimal Fourier majorants in $L^p$"* (`arXiv:2112.13799`, 2021-12-24).

## Main declarations

* `RSetTilde`, `KpTilde`, `KpTilde_eq_Kp`: relaxed DGLPQ dual infimum equals `Kp` for
  $p = 2j/(2j-1)$ (`1 < j`).
* `tsum_fourierCoeff_mul_conj_eq_integral`: generalized Parseval identity for $f \in L^p$ and
  $k \in L^{2j}$ majorized by $g \in L^{2j}$.
* `sSup_sphere_eq_div_Kp`: supremum of $\sum \hat g(n) |\hat f(n)|$ on the sphere
  $\|g\|_{2j} = R$ (`HasNonnegFourierCoeff g`) equals $R / K_p(\hat f)$.

## Source correspondence

* Section 1 (Remark L1078–1100)
* Section 4 (`\cite{DGLPQ}`, L2856–2975)

## Formalization Notes

None in this module.
-/

@[expose] public section

open MeasureTheory Filter Metric
open scoped ENNReal Topology ComplexConjugate

namespace Papers.arxiv_2112_13799

section DGLPQAndSphere

/-- The relaxed DGLPQ dual set `\widetilde{R_{p'}}(c)` (Section 4, `\cite{DGLPQ}`, L2856–2874):
all functions `g ∈ L^{p'}` with `HasNonnegFourierCoeff g`, summable `‖c n‖ * (fourierCoeff g n).re`,
and `1 ≤ ∑' n, ‖c n‖ * (fourierCoeff g n).re`. -/
def RSetTilde (T : ℝ) [Fact (0 < T)] (p : ℝ) (c : ℤ → ℂ) : Set (AddCircle T → ℂ) :=
  {g : AddCircle T → ℂ |
    MemLp g (ENNReal.ofReal (p / (p - 1))) AddCircle.haarAddCircle ∧
    HasNonnegFourierCoeff g ∧
    Summable (fun n : ℤ ↦ ‖c n‖ * (fourierCoeff g n).re) ∧
    1 ≤ ∑' n : ℤ, ‖c n‖ * (fourierCoeff g n).re}

/-- The DGLPQ dual infimum `\widetilde{K_p}(c)` over `RSetTilde` (Section 4, L2926). -/
noncomputable def KpTilde (T : ℝ) [Fact (0 < T)] (p : ℝ) (c : ℤ → ℂ) : ℝ :=
  sInf ((fun g : AddCircle T → ℂ ↦
    (eLpNorm g (ENNReal.ofReal (p / (p - 1))) AddCircle.haarAddCircle).toReal) '' RSetTilde T p c)

variable {T : ℝ} [Fact (0 < T)]

/-- Section 4 DGLPQ equivalence (L2886–2975): for special exponents `p = 2j/(2j-1)` (`1 < j`)
and any nontrivial `c`, `\widetilde{K_p}(c) = K_p(c)`. -/
theorem KpTilde_eq_Kp {j : ℕ} (hj : 1 < j) {c : ℤ → ℂ} (hc : ∃ n : ℤ, c n ≠ 0) :
    KpTilde T (specialExponent j) c = Kp T (specialExponent j) c := by
  let p := specialExponent j
  have hpq := holderConjugate_specialExponent hj
  have h2j_eq : p / (p - 1) = 2 * (j : ℝ) := by
    have hinv := hpq.inv_add_inv_eq_one
    have hq_pos := hpq.symm.pos
    have hp1 : p - 1 ≠ 0 := (sub_pos.mpr hpq.lt).ne'
    field_simp [hpq.pos.ne', hq_pos.ne', hp1] at hinv ⊢
    linarith
  have h2j1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (2 * (j : ℝ)) := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith [hpq.symm.lt])
  have hsub : RSet T c ⊆ RSetTilde T p c := by
    rintro g ⟨hg_trig, hg_nn, _, hg_sum⟩
    refine ⟨hg_trig.memLp _, hg_nn, ?_, hg_sum.ge⟩
    refine summable_of_ne_finset_zero (s := hg_trig.finite_support_fourierCoeff.toFinset)
      fun n hn ↦ ?_
    have h0 : fourierCoeff g n = 0 := by
      by_contra hne; exact hn ((Set.Finite.mem_toFinset _).mpr hne)
    rw [h0, Complex.zero_re, mul_zero]
  have hR_ne : (RSet T c).Nonempty := by
    obtain ⟨n₀, hn₀⟩ := hc
    let a : ℂ := ((‖c n₀‖⁻¹ : ℝ) : ℂ)
    let g₀ : AddCircle T → ℂ := AddCircle.trigExpSum {n₀} (fun _ ↦ a)
    refine ⟨g₀, isTrigPoly_trigExpSum _ _, fun n ↦ ?_, fun n hn ↦ ?_, ?_⟩
    · rw [AddCircle.fourierCoeff_trigExpSum]
      split_ifs
      · simp only [a, Complex.ofReal_im, Complex.ofReal_re]
        exact ⟨trivial, inv_nonneg.mpr (norm_nonneg _)⟩
      · simp
    · rw [AddCircle.fourierCoeff_trigExpSum]
      split_ifs with heq
      · exfalso; exact hn₀ (Finset.mem_singleton.mp heq ▸ hn)
      · rfl
    · have heq : (fun n : ℤ ↦ ‖c n‖ * (fourierCoeff g₀ n).re) =
          fun n : ℤ ↦ if n = n₀ then ‖c n₀‖ * ‖c n₀‖⁻¹ else 0 := by
        ext n
        dsimp only [g₀]
        simp only [AddCircle.fourierCoeff_trigExpSum, Finset.mem_singleton]
        split_ifs with h
        · subst h; simp [a]
        · simp
      rw [heq, tsum_ite_eq, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hn₀)]
  refine le_antisymm ?_ ?_
  · refine csInf_le_csInf ⟨0, by rintro _ ⟨_, _, rfl⟩; exact ENNReal.toReal_nonneg⟩
      (hR_ne.image _) (Set.image_mono hsub)
  · refine le_csInf ((hR_ne.mono hsub).image _) ?_
    rintro _ ⟨g, ⟨hg_mem, hg_nn, hg_summ, hg_ge⟩, rfl⟩
    dsimp only
    rw [h2j_eq] at hg_mem ⊢
    let hN := fun N : ℕ ↦ AddCircle.trigExpSum (T := T) (Finset.Ioo (-(N : ℤ)) N)
      (fun n ↦ if c n = 0 then 0 else ((1 - |(n : ℝ)| / N : ℝ) : ℂ) * fourierCoeff g n)
    have hN_trig : ∀ N : ℕ, IsTrigPoly (hN N) := fun N ↦ isTrigPoly_trigExpSum _ _
    have hN_nn : ∀ N : ℕ, HasNonnegFourierCoeff (hN N) := fun N n ↦ by
      dsimp only [hN]
      rw [AddCircle.fourierCoeff_trigExpSum]
      split_ifs with hn hcn
      · simp
      · have hw : 0 ≤ 1 - |(n : ℝ)| / N := by
          rcases Nat.eq_zero_or_pos N with rfl | hNp
          · simp at hn
          · rw [Finset.mem_Ioo] at hn
            exact sub_nonneg.mpr ((div_le_one (Nat.cast_pos.mpr hNp)).mpr
              (abs_le.mpr ⟨by exact_mod_cast hn.1.le, by exact_mod_cast hn.2.le⟩))
        simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          (hg_nn n).1, mul_zero, zero_mul, add_zero, sub_zero]
        exact ⟨trivial, mul_nonneg hw (hg_nn n).2⟩
      · simp
    have hN_supp : ∀ N : ℕ, ∀ n : ℤ, c n = 0 → fourierCoeff (hN N) n = 0 := fun N n hcn ↦ by
      dsimp only [hN]
      rw [AddCircle.fourierCoeff_trigExpSum]
      split_ifs <;> simp [*]
    have hN_norm_le : ∀ N : ℕ,
        (eLpNorm (hN N) (ENNReal.ofReal (2 * (j : ℝ))) AddCircle.haarAddCircle).toReal ≤
          (eLpNorm g (ENNReal.ofReal (2 * (j : ℝ))) AddCircle.haarAddCircle).toReal := fun N ↦ by
      let gN := AddCircle.circleCesaroMean (T := T) N g
      have hce : gN = AddCircle.trigExpSum (Finset.Ioo (-(N : ℤ)) N)
          (fun m ↦ ((1 - |(m : ℝ)| / N : ℝ) : ℂ) * fourierCoeff g m) := by
        ext x
        dsimp only [gN]
        rw [AddCircle.circleCesaroMean_eq_sum, AddCircle.trigExpSum_apply]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [smul_eq_mul, smul_eq_mul]; ring
      have hgN_nn := hasNonnegFourierCoeff_circleCesaroMean (hg_mem.integrable h2j1) hg_nn N
      have hmaj : AddCircle.IsFourierMajorant (hN N) gN := by
        refine ⟨(hN_trig N).integrable, (isTrigPoly_circleCesaroMean N g).integrable, fun n ↦ ?_⟩
        refine ⟨(hgN_nn n).1, ?_⟩
        dsimp only [hN]
        rw [hce, AddCircle.fourierCoeff_trigExpSum, AddCircle.fourierCoeff_trigExpSum]
        split_ifs with hn hcn
        · have hw : 0 ≤ 1 - |(n : ℝ)| / N := by
            rcases Nat.eq_zero_or_pos N with rfl | hNp
            · simp at hn
            · rw [Finset.mem_Ioo] at hn
              exact sub_nonneg.mpr ((div_le_one (Nat.cast_pos.mpr hNp)).mpr
                (abs_le.mpr ⟨by exact_mod_cast hn.1.le, by exact_mod_cast hn.2.le⟩))
          rw [norm_zero, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, (hg_nn n).1,
            mul_zero, sub_zero]
          exact mul_nonneg hw (hg_nn n).2
        · have hw : 0 ≤ 1 - |(n : ℝ)| / N := by
            rcases Nat.eq_zero_or_pos N with rfl | hNp
            · simp at hn
            · rw [Finset.mem_Ioo] at hn
              exact sub_nonneg.mpr ((div_le_one (Nat.cast_pos.mpr hNp)).mpr
                (abs_le.mpr ⟨by exact_mod_cast hn.1.le, by exact_mod_cast hn.2.le⟩))
          have hgn_norm : ‖fourierCoeff g n‖ = (fourierCoeff g n).re := by
            conv_lhs =>
              rw [← Complex.re_add_im (fourierCoeff g n), (hg_nn n).1, Complex.ofReal_zero,
                zero_mul, add_zero, Complex.norm_real, Real.norm_of_nonneg (hg_nn n).2]
          simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg hw, hgn_norm,
            Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, (hg_nn n).1, mul_zero,
            sub_zero, le_rfl]
        · simp
      have hup := (AddCircle.hasUpperMajorantProperty_two_mul (T := T) (by omega : 1 ≤ j)).2
        (hN N) gN (hN_trig N).continuous (AddCircle.continuous_circleCesaroMean N g) hmaj
      have h1 : eLpNorm (hN N) (ENNReal.ofReal (2 * (j : ℝ))) AddCircle.haarAddCircle ≤
          eLpNorm gN (ENNReal.ofReal (2 * (j : ℝ))) AddCircle.haarAddCircle := by
        simpa only [show ((2 * j : ℕ) : ℝ) = 2 * (j : ℝ) by push_cast; rfl] using hup
      exact ENNReal.toReal_mono hg_mem.eLpNorm_ne_top
        (h1.trans (AddCircle.eLpNorm_circleCesaroMean_le h2j1 N hg_mem))
    let M : ℝ := ∑' n : ℤ, ‖c n‖ * (fourierCoeff g n).re
    let SN : ℕ → ℝ := fun N ↦ ∑' n : ℤ, ‖c n‖ * (fourierCoeff (hN N) n).re
    have hSN_lim : Tendsto SN atTop (𝓝 M) := by
      refine tendsto_tsum_of_dominated_convergence hg_summ (fun n ↦ ?_) (Eventually.of_forall ?_)
      · have hfc_lim : Tendsto (fun N : ℕ ↦ ‖c n‖ * (fourierCoeff (hN N) n).re) atTop
            (𝓝 (‖c n‖ * (fourierCoeff g n).re)) := by
          by_cases hcn : c n = 0
          · simp [hN_supp _ n hcn, hcn]
          · have heq : (fun N : ℕ ↦ ‖c n‖ * (fourierCoeff (hN N) n).re) =ᶠ[atTop]
                fun N : ℕ ↦ ‖c n‖ * ((1 - |(n : ℝ)| / N) * (fourierCoeff g n).re) := by
              refine eventually_atTop.mpr ⟨n.natAbs + 1, fun N hN_ge ↦ ?_⟩
              have hn : n ∈ Finset.Ioo (-(N : ℤ)) N := by rw [Finset.mem_Ioo]; omega
              dsimp only [hN]
              rw [AddCircle.fourierCoeff_trigExpSum]
              split_ifs; simp_all [Complex.mul_re]
            have htend_sc : Tendsto (fun N : ℕ ↦ (1 - |(n : ℝ)| / N : ℝ)) atTop (𝓝 1) := by
              simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
                ((tendsto_const_nhds (x := |(n : ℝ)|)).div_atTop tendsto_natCast_atTop_atTop)
            exact ((tendsto_const_nhds.mul (htend_sc.mul tendsto_const_nhds)).congr'
              heq.symm).trans (by simp)
        exact hfc_lim
      · intro N n
        have hnn : 0 ≤ ‖c n‖ * (fourierCoeff (hN N) n).re :=
          mul_nonneg (norm_nonneg _) (hN_nn N n).2
        rw [Real.norm_of_nonneg hnn]
        dsimp only [hN]
        rw [AddCircle.fourierCoeff_trigExpSum]
        split_ifs with hn hcn
        · simp [mul_nonneg (norm_nonneg _) (hg_nn n).2]
        · have hw0 : 0 ≤ 1 - |(n : ℝ)| / N := by
            rcases Nat.eq_zero_or_pos N with rfl | hNp
            · simp at hn
            · rw [Finset.mem_Ioo] at hn
              exact sub_nonneg.mpr ((div_le_one (Nat.cast_pos.mpr hNp)).mpr
                (abs_le.mpr ⟨by exact_mod_cast hn.1.le, by exact_mod_cast hn.2.le⟩))
          have hw1 : 1 - |(n : ℝ)| / N ≤ 1 := sub_le_self _ (by positivity)
          rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
          calc ‖c n‖ * ((1 - |(n : ℝ)| / N) * (fourierCoeff g n).re)
              ≤ ‖c n‖ * (1 * (fourierCoeff g n).re) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_right hw1 (hg_nn n).2) (norm_nonneg _)
            _ = ‖c n‖ * (fourierCoeff g n).re := by rw [one_mul]
        · simp [mul_nonneg (norm_nonneg _) (hg_nn n).2]
    have hKp_bound : ∀ᶠ N in atTop, Kp T p c ≤ (SN N)⁻¹ *
        (eLpNorm g (ENNReal.ofReal (2 * (j : ℝ))) AddCircle.haarAddCircle).toReal := by
      filter_upwards [hSN_lim.eventually (lt_mem_nhds (by linarith : (0 : ℝ) < M))] with N hSN_pos
      let kN : AddCircle T → ℂ := fun x ↦ (((SN N)⁻¹ : ℝ) : ℂ) * hN N x
      have hkN_trig : IsTrigPoly kN := by
        refine ⟨Finset.Ioo (-(N : ℤ)) N, fun n ↦ (((SN N)⁻¹ : ℝ) : ℂ) *
            (if c n = 0 then 0 else ((1 - |(n : ℝ)| / N : ℝ) : ℂ) * fourierCoeff g n),
          funext fun x ↦ ?_⟩
        simp only [kN, hN, AddCircle.trigExpSum_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        ring
      have hkN_coeff : ∀ n, fourierCoeff kN n = (((SN N)⁻¹ : ℝ) : ℂ) * fourierCoeff (hN N) n :=
        fun n ↦ fourierCoeff.const_mul (hN N) (((SN N)⁻¹ : ℝ) : ℂ) n
      have hkN_in : kN ∈ RSet T c := by
        refine ⟨hkN_trig, fun n ↦ ?_, fun n hcn ↦ ?_, ?_⟩
        · simp only [hkN_coeff n, Complex.mul_im, Complex.mul_re, Complex.ofReal_re,
            Complex.ofReal_im, (hN_nn N n).1, mul_zero, zero_mul, add_zero, sub_zero]
          exact ⟨trivial, mul_nonneg (inv_nonneg.mpr hSN_pos.le) (hN_nn N n).2⟩
        · rw [hkN_coeff n, hN_supp N n hcn, mul_zero]
        · have heq : (fun n : ℤ ↦ ‖c n‖ * (fourierCoeff kN n).re) =
              fun n : ℤ ↦ (SN N)⁻¹ * (‖c n‖ * (fourierCoeff (hN N) n).re) := by
            ext n
            rw [hkN_coeff n, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
              sub_zero]
            ring
          rw [heq, tsum_mul_left, inv_mul_cancel₀ hSN_pos.ne']
      have hkN_cs : Kp T p c ≤
          (eLpNorm kN (ENNReal.ofReal (p / (p - 1))) AddCircle.haarAddCircle).toReal :=
        csInf_le ⟨0, by rintro _ ⟨_, _, rfl⟩; exact ENNReal.toReal_nonneg⟩ ⟨kN, hkN_in, rfl⟩
      have hkN_norm : (eLpNorm kN (ENNReal.ofReal (p / (p - 1))) AddCircle.haarAddCircle).toReal =
          (SN N)⁻¹ *
            (eLpNorm (hN N) (ENNReal.ofReal (2 * (j : ℝ))) AddCircle.haarAddCircle).toReal := by
        have hsm : kN = (((SN N)⁻¹ : ℝ) : ℂ) • hN N := rfl
        rw [h2j_eq, hsm, eLpNorm_const_smul, ENNReal.toReal_mul, eNorm_eq_nnNorm,
          ENNReal.coe_toReal, coe_nnNorm, Complex.norm_real,
          Real.norm_of_nonneg (inv_nonneg.mpr hSN_pos.le)]
      rw [hkN_norm] at hkN_cs
      exact hkN_cs.trans (mul_le_mul_of_nonneg_left (hN_norm_le N) (inv_nonneg.mpr hSN_pos.le))
    have hlim_rhs : Tendsto (fun N : ℕ ↦ (SN N)⁻¹ *
          (eLpNorm g (ENNReal.ofReal (2 * (j : ℝ))) AddCircle.haarAddCircle).toReal)
        atTop (𝓝 (M⁻¹ *
          (eLpNorm g (ENNReal.ofReal (2 * (j : ℝ))) AddCircle.haarAddCircle).toReal)) :=
      (hSN_lim.inv₀ (by linarith : M ≠ 0)).mul_const _
    have hle_M := ge_of_tendsto hlim_rhs hKp_bound
    exact hle_M.trans (mul_le_of_le_one_left ENNReal.toReal_nonneg (inv_le_one_of_one_le₀ hg_ge))

/-- Generalized Parseval identity for `f ∈ L^p` (`p = 2j/(2j-1)`) and `k ∈ L^{2j}` admitting a
Fourier majorant `g ∈ L^{2j}` (`HasNonnegFourierCoeff g`). -/
theorem tsum_fourierCoeff_mul_conj_eq_integral {j : ℕ} (hj : 1 < j) {f k g : AddCircle T → ℂ}
    (hf : MemLp f (ENNReal.ofReal (specialExponent j)) AddCircle.haarAddCircle)
    (hk : MemLp k (ENNReal.ofReal (2 * (j : ℝ))) AddCircle.haarAddCircle)
    (hg : MemLp g (ENNReal.ofReal (2 * (j : ℝ))) AddCircle.haarAddCircle)
    (hg_nn : HasNonnegFourierCoeff g)
    (hmaj : ∀ n : ℤ, ‖fourierCoeff k n‖ ≤ (fourierCoeff g n).re) :
    Summable (fun n : ℤ ↦ fourierCoeff f n * starRingEnd ℂ (fourierCoeff k n)) ∧
      (∑' n : ℤ, fourierCoeff f n * starRingEnd ℂ (fourierCoeff k n)) =
        ∫ x, f x * starRingEnd ℂ (k x) ∂AddCircle.haarAddCircle := by
  let p := specialExponent j
  have hpq := holderConjugate_specialExponent hj
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hpq.lt.le
  have h2j1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (2 * (j : ℝ)) := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith [hpq.symm.lt])
  have : ENNReal.HolderConjugate (ENNReal.ofReal p) (ENNReal.ofReal (2 * (j : ℝ))) :=
    ennreal_holderConjugate_ofReal hpq
  have hdom := (remark_vanishOnSupportOfG hj hf hg hg_nn (fun _ _ ↦ le_rfl)).1
  have hnorm_le : ∀ n : ℤ, ‖fourierCoeff f n * starRingEnd ℂ (fourierCoeff k n)‖ ≤
      (fourierCoeff g n).re * ‖fourierCoeff f n‖ := fun n ↦ by
    rw [norm_mul, RCLike.norm_conj, mul_comm]
    exact mul_le_mul_of_nonneg_right (hmaj n) (norm_nonneg _)
  have hsumm : Summable fun n : ℤ ↦ fourierCoeff f n * starRingEnd ℂ (fourierCoeff k n) :=
    Summable.of_norm_bounded hdom hnorm_le
  refine ⟨hsumm, ?_⟩
  let kN := fun N : ℕ ↦ AddCircle.circleCesaroMean (T := T) N k
  have hkN_mem : ∀ N, MemLp (kN N) (ENNReal.ofReal (2 * (j : ℝ))) AddCircle.haarAddCircle :=
    fun N ↦ (isTrigPoly_circleCesaroMean N k).memLp _
  have htend_2j : Tendsto (fun N ↦ (eLpNorm (kN N - k) (ENNReal.ofReal (2 * (j : ℝ)))
        AddCircle.haarAddCircle).toReal) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
        (AddCircle.tendsto_eLpNorm_circleCesaroMean_sub h2j1 ENNReal.ofReal_ne_top hk)
  have htend_int : Tendsto (fun N : ℕ ↦ ∫ x, f x * starRingEnd ℂ (kN N x)
        ∂AddCircle.haarAddCircle) atTop
      (𝓝 (∫ x, f x * starRingEnd ℂ (k x) ∂AddCircle.haarAddCircle)) := by
    have hbound : ∀ N : ℕ, ‖∫ x, f x * starRingEnd ℂ (kN N x) ∂AddCircle.haarAddCircle -
          ∫ x, f x * starRingEnd ℂ (k x) ∂AddCircle.haarAddCircle‖ ≤
        (eLpNorm f (ENNReal.ofReal p) AddCircle.haarAddCircle).toReal *
          (eLpNorm (kN N - k) (ENNReal.ofReal (2 * (j : ℝ))) AddCircle.haarAddCircle).toReal :=
      fun N ↦ by
      have hi1 : Integrable (fun x ↦ f x * starRingEnd ℂ (kN N x)) AddCircle.haarAddCircle := by
        simpa [Pi.mul_def] using hf.integrable_mul (memLp_conj (hkN_mem N))
      have hi2 : Integrable (fun x ↦ f x * starRingEnd ℂ (k x)) AddCircle.haarAddCircle := by
        simpa [Pi.mul_def] using hf.integrable_mul (memLp_conj hk)
      rw [← integral_sub hi1 hi2]
      have hsub_eq : (fun x ↦ f x * starRingEnd ℂ (kN N x) - f x * starRingEnd ℂ (k x)) =
          fun x ↦ f x * starRingEnd ℂ (kN N x - k x) := by
        ext x; rw [map_sub, mul_sub]
      rw [hsub_eq]
      have hholder := TauCeti.enorm_integral_mul_le (μ := AddCircle.haarAddCircle (T := T))
        (p := ENNReal.ofReal p) (q := ENNReal.ofReal (2 * (j : ℝ)))
        (u := f) (v := fun x ↦ starRingEnd ℂ (kN N x - k x))
      have hstar : eLpNorm (fun x ↦ starRingEnd ℂ (kN N x - k x)) (ENNReal.ofReal (2 * (j : ℝ)))
            AddCircle.haarAddCircle =
          eLpNorm (kN N - k) (ENNReal.ofReal (2 * (j : ℝ))) AddCircle.haarAddCircle :=
        eLpNorm_star (f := kN N - k) (p := ENNReal.ofReal (2 * (j : ℝ)))
          (μ := AddCircle.haarAddCircle)
      rw [hstar] at hholder
      have htoReal := ENNReal.toReal_mono
        (ENNReal.mul_ne_top hf.eLpNorm_ne_top (hkN_mem N |>.sub hk).eLpNorm_ne_top) hholder
      simpa [eNorm_eq_nnNorm, ENNReal.toReal_mul] using htoReal
    have h0 : Tendsto (fun N ↦ (eLpNorm f (ENNReal.ofReal p) AddCircle.haarAddCircle).toReal *
        (eLpNorm (kN N - k) (ENNReal.ofReal (2 * (j : ℝ))) AddCircle.haarAddCircle).toReal)
        atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul htend_2j
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0
      (fun _ ↦ norm_nonneg _) hbound
  have hint_N : ∀ N : ℕ, (∫ x, f x * starRingEnd ℂ (kN N x) ∂AddCircle.haarAddCircle) =
      ∑' n : ℤ, fourierCoeff f n * starRingEnd ℂ (fourierCoeff (kN N) n) := fun N ↦ by
    let S := Finset.Ioo (-(N : ℤ)) N
    have hce : kN N = AddCircle.trigExpSum S
        (fun m ↦ ((1 - |(m : ℝ)| / N : ℝ) : ℂ) * fourierCoeff k m) := by
      ext x
      dsimp only [kN]
      rw [AddCircle.circleCesaroMean_eq_sum, AddCircle.trigExpSum_apply]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [smul_eq_mul, smul_eq_mul]; ring
    have heq : (fun x ↦ f x * starRingEnd ℂ (kN N x)) =
        fun x ↦ ∑ n ∈ S, starRingEnd ℂ (fourierCoeff (kN N) n) * (fourier (-n) x * f x) := by
      ext x
      rw [hce, AddCircle.trigExpSum_apply, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      rw [AddCircle.fourierCoeff_trigExpSum]
      split_ifs
      rw [map_mul, fourier_neg]; ring
    rw [heq, integral_finsetSum S]
    · have hsum_fin : (∑ n ∈ S, ∫ x, starRingEnd ℂ (fourierCoeff (kN N) n) *
            (fourier (-n) x * f x) ∂AddCircle.haarAddCircle) =
          ∑ n ∈ S, fourierCoeff f n * starRingEnd ℂ (fourierCoeff (kN N) n) := by
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [integral_const_mul, mul_comm (starRingEnd ℂ _)]
        congr 1
      rw [hsum_fin, eq_comm]
      refine tsum_eq_sum fun n hn ↦ ?_
      rw [hce, AddCircle.fourierCoeff_trigExpSum]
      split_ifs
      rw [map_zero, mul_zero]
    · intro n _
      exact (((hf.integrable hp1).fourier_smul (-n)).congr
        (ae_of_all _ fun x ↦ by simp [smul_eq_mul])).const_mul _
  have htend_tsum : Tendsto (fun N : ℕ ↦
        ∑' n : ℤ, fourierCoeff f n * starRingEnd ℂ (fourierCoeff (kN N) n)) atTop
      (𝓝 (∑' n : ℤ, fourierCoeff f n * starRingEnd ℂ (fourierCoeff k n))) := by
    refine tendsto_tsum_of_dominated_convergence hdom (fun n ↦ ?_) (Eventually.of_forall ?_)
    · exact tendsto_const_nhds.mul
        ((Complex.continuous_conj.continuousAt.tendsto).comp
          (tendsto_fourierCoeff_circleCesaroMean (T := T) n))
    · intro N n
      rw [norm_mul, RCLike.norm_conj]
      have hce : kN N = AddCircle.trigExpSum (Finset.Ioo (-(N : ℤ)) N)
          (fun m ↦ ((1 - |(m : ℝ)| / N : ℝ) : ℂ) * fourierCoeff k m) := by
        ext x
        dsimp only [kN]
        rw [AddCircle.circleCesaroMean_eq_sum, AddCircle.trigExpSum_apply]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [smul_eq_mul, smul_eq_mul]; ring
      rw [hce, AddCircle.fourierCoeff_trigExpSum]
      split_ifs with hn
      · have hw0 : 0 ≤ 1 - |(n : ℝ)| / N := by
          rcases Nat.eq_zero_or_pos N with rfl | hNp
          · simp at hn
          · rw [Finset.mem_Ioo] at hn
            exact sub_nonneg.mpr ((div_le_one (Nat.cast_pos.mpr hNp)).mpr
              (abs_le.mpr ⟨by exact_mod_cast hn.1.le, by exact_mod_cast hn.2.le⟩))
        have hw1 : 1 - |(n : ℝ)| / N ≤ 1 := sub_le_self _ (by positivity)
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hw0]
        calc ‖fourierCoeff f n‖ * ((1 - |(n : ℝ)| / N) * ‖fourierCoeff k n‖)
            ≤ ‖fourierCoeff f n‖ * (1 * (fourierCoeff g n).re) :=
              mul_le_mul_of_nonneg_left (mul_le_mul hw1 (hmaj n) (norm_nonneg _) zero_le_one)
                (norm_nonneg _)
          _ = (fourierCoeff g n).re * ‖fourierCoeff f n‖ := by ring
      · rw [norm_zero, mul_zero]
        exact mul_nonneg (hg_nn n).2 (norm_nonneg _)
  have htend_int' : Tendsto (fun N : ℕ ↦
        ∑' n : ℤ, fourierCoeff f n * starRingEnd ℂ (fourierCoeff (kN N) n)) atTop
      (𝓝 (∫ x, f x * starRingEnd ℂ (k x) ∂AddCircle.haarAddCircle)) :=
    htend_int.congr (fun N ↦ hint_N N)
  exact tendsto_nhds_unique htend_tsum htend_int'

private lemma sphere_le_div_Kp {j : ℕ} (hj : 1 < j) {f g : AddCircle T → ℂ}
    (hf : MemLp f (ENNReal.ofReal (specialExponent j)) AddCircle.haarAddCircle)
    (hf_ne : ∃ n : ℤ, fourierCoeff f n ≠ 0) {R : ℝ} (hR : 0 < R)
    (hKp_pos : 0 < Kp T (specialExponent j) (fourierCoeff f))
    (h2j_eq : specialExponent j / (specialExponent j - 1) = 2 * (j : ℝ))
    (hg_mem : MemLp g (ENNReal.ofReal (2 * (j : ℝ))) AddCircle.haarAddCircle)
    (hg_nn : HasNonnegFourierCoeff g)
    (hg_norm : (eLpNorm g (ENNReal.ofReal (2 * (j : ℝ))) AddCircle.haarAddCircle).toReal = R) :
    (∑' n : ℤ, (fourierCoeff g n).re * ‖fourierCoeff f n‖) ≤
      R / Kp T (specialExponent j) (fourierCoeff f) := by
  let p := specialExponent j
  let r := ∑' n : ℤ, (fourierCoeff g n).re * ‖fourierCoeff f n‖
  rcases eq_or_lt_of_le (tsum_nonneg fun n ↦ mul_nonneg (hg_nn n).2
      (norm_nonneg (fourierCoeff f n)) : 0 ≤ r) with hr0 | hr_pos
  · rw [← hr0]; exact (div_pos hR hKp_pos).le
  · have hsumm := (remark_vanishOnSupportOfG hj hf hg_mem hg_nn (c := fourierCoeff f)
      (fun _ _ ↦ le_rfl)).1
    let g' : AddCircle T → ℂ := fun x ↦ ((r⁻¹ : ℝ) : ℂ) * g x
    have hg'_coeff : ∀ n, fourierCoeff g' n = ((r⁻¹ : ℝ) : ℂ) * fourierCoeff g n := fun n ↦ by
      change fourierCoeff (((r⁻¹ : ℝ) : ℂ) • g) n = _
      exact fourierCoeff.const_mul g _ n
    have hcoeff_re : (fun n : ℤ ↦ ‖fourierCoeff f n‖ * (fourierCoeff g' n).re) =
        fun n : ℤ ↦ r⁻¹ * ((fourierCoeff g n).re * ‖fourierCoeff f n‖) := by
      ext n
      rw [hg'_coeff n, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      ring
    have hg'_in : g' ∈ RSetTilde T p (fourierCoeff f) := by
      refine ⟨by rw [h2j_eq]; exact hg_mem.const_mul _, fun n ↦ ?_, ?_, ?_⟩
      · simp only [hg'_coeff n, Complex.mul_im, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, (hg_nn n).1, mul_zero, zero_mul, add_zero, sub_zero]
        exact ⟨trivial, mul_nonneg (inv_nonneg.mpr hr_pos.le) (hg_nn n).2⟩
      · rw [hcoeff_re]; exact hsumm.mul_left _
      · rw [hcoeff_re, tsum_mul_left, inv_mul_cancel₀ hr_pos.ne']
    have hKp_le : Kp T p (fourierCoeff f) ≤
        (eLpNorm g' (ENNReal.ofReal (p / (p - 1))) AddCircle.haarAddCircle).toReal := by
      rw [← KpTilde_eq_Kp hj hf_ne]
      exact csInf_le ⟨0, by rintro _ ⟨_, _, rfl⟩; exact ENNReal.toReal_nonneg⟩ ⟨g', hg'_in, rfl⟩
    have hg'_norm : (eLpNorm g' (ENNReal.ofReal (p / (p - 1))) AddCircle.haarAddCircle).toReal =
        r⁻¹ * R := by
      have hsm : g' = ((r⁻¹ : ℝ) : ℂ) • g := rfl
      rw [h2j_eq, hsm, eLpNorm_const_smul, ENNReal.toReal_mul, eNorm_eq_nnNorm,
        ENNReal.coe_toReal, coe_nnNorm, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le), hg_norm]
    rw [hg'_norm] at hKp_le
    exact (le_div_iff₀ hKp_pos).mpr (by
      have hmul := mul_le_mul_of_nonneg_left hKp_le hr_pos.le
      rw [mul_inv_cancel_left₀ hr_pos.ne'] at hmul
      exact hmul)

/-- Remark (Section 1, L1078–1100): for `1 < j`, nontrivial `f ∈ L^p` (`p = 2j/(2j-1)`), and
radius `R > 0`, maximizing `∑' n, (fourierCoeff g n).re * ‖fourierCoeff f n‖` over nonnegative-
coefficient functions `g ∈ L^{2j}` on the sphere `‖g‖_{2j} = R` gives `R / K_p(\hat f)`. -/
theorem sSup_sphere_eq_div_Kp {j : ℕ} (hj : 1 < j) {f : AddCircle T → ℂ}
    (hf : MemLp f (ENNReal.ofReal (specialExponent j)) AddCircle.haarAddCircle)
    (hf_ne : ∃ n : ℤ, fourierCoeff f n ≠ 0) {R : ℝ} (hR : 0 < R) :
    sSup {r : ℝ | ∃ g : AddCircle T → ℂ,
      MemLp g (ENNReal.ofReal (2 * (j : ℝ))) AddCircle.haarAddCircle ∧
      HasNonnegFourierCoeff g ∧
      (eLpNorm g (ENNReal.ofReal (2 * (j : ℝ))) AddCircle.haarAddCircle).toReal = R ∧
      r = ∑' n : ℤ, (fourierCoeff g n).re * ‖fourierCoeff f n‖} =
      R / Kp T (specialExponent j) (fourierCoeff f) := by
  let p := specialExponent j
  have hpq := holderConjugate_specialExponent hj
  have h2j_eq : p / (p - 1) = 2 * (j : ℝ) := by
    have hinv := hpq.inv_add_inv_eq_one
    have hq_pos := hpq.symm.pos
    have hp1 : p - 1 ≠ 0 := (sub_pos.mpr hpq.lt).ne'
    field_simp [hpq.pos.ne', hq_pos.ne', hp1] at hinv ⊢
    linarith
  have hf_pos : 0 < (eLpNorm f (ENNReal.ofReal p) AddCircle.haarAddCircle).toReal := by
    by_contra! hle0
    have h0_enn : eLpNorm f (ENNReal.ofReal p) AddCircle.haarAddCircle = 0 :=
      (ENNReal.toReal_eq_zero_iff _).mp (le_antisymm hle0 ENNReal.toReal_nonneg)
        |>.resolve_right hf.eLpNorm_ne_top
    have hae0 := (eLpNorm_eq_zero_iff (ENNReal.ofReal_pos.mpr hpq.pos).ne').mp h0_enn
    obtain ⟨n₀, hn₀⟩ := hf_ne
    exact hn₀ (by rw [fourierCoeff_congr_ae hae0]; simp [fourierCoeff])
  have hKp_pos : 0 < Kp T p (fourierCoeff f) :=
    lt_of_lt_of_le (one_div_pos.mpr hf_pos)
      ((lemma_th_special hj (fourierCoeff f)).2 hf_ne f hf fun _ ↦ le_rfl)
  obtain ⟨F, h, hF_min, hF_norm, hh_mem, hh_norm, hh_nn, hh_supp, hh_slack, hF_eq, _, _⟩ :=
    (lemma_th_norm (T := T) hpq.lt hf_ne).2 hKp_pos
  rw [h2j_eq] at hh_mem hh_norm
  have hsum_h : (∑' n : ℤ, (fourierCoeff h n).re * ‖fourierCoeff f n‖) = 1 := by
    have hpars := tsum_fourierCoeff_mul_conj_eq_integral hj hF_min.2.1 hh_mem hh_mem hh_nn
      (fun n ↦ by
        have hh_norm_n : ‖fourierCoeff h n‖ = (fourierCoeff h n).re := by
          conv_lhs =>
            rw [← Complex.re_add_im (fourierCoeff h n), (hh_nn n).1, Complex.ofReal_zero,
              zero_mul, add_zero, Complex.norm_real, Real.norm_of_nonneg (hh_nn n).2]
        exact hh_norm_n.le)
    have hint_Fh : ∫ x, F x * starRingEnd ℂ (h x) ∂AddCircle.haarAddCircle = 1 := by
      have hae : (fun x ↦ F x * starRingEnd ℂ (h x)) =ᵐ[AddCircle.haarAddCircle]
          fun x ↦ ((Kp T p (fourierCoeff f) ^ (-(2 * (j : ℝ))) : ℝ) : ℂ) *
            (LpPowDual (2 * (j : ℝ)) h x * starRingEnd ℂ (h x)) := by
        filter_upwards [hF_eq] with x hx
        rw [hx, h2j_eq]
        dsimp only [p]
        ring
      rw [integral_congr_ae hae, integral_const_mul,
        integral_mul_conj_LpPowDual (by linarith [hpq.symm.lt] : 1 < 2 * (j : ℝ)) h]
      have h2j_pos : (0 : ℝ) < 2 * (j : ℝ) := by positivity
      have hint_h : (∫ x, ‖h x‖ ^ (2 * (j : ℝ)) ∂AddCircle.haarAddCircle) =
          Kp T p (fourierCoeff f) ^ (2 * (j : ℝ)) := by
        have h1 := hh_mem.eLpNorm_eq_integral_rpow_norm (ENNReal.ofReal_pos.mpr h2j_pos).ne'
          ENNReal.ofReal_ne_top
        rw [ENNReal.toReal_ofReal h2j_pos.le] at h1
        have hi_nn : 0 ≤ ∫ x, ‖h x‖ ^ (2 * (j : ℝ)) ∂AddCircle.haarAddCircle :=
          integral_nonneg fun _ ↦ by positivity
        have h2 : (eLpNorm h (ENNReal.ofReal (2 * (j : ℝ))) AddCircle.haarAddCircle).toReal =
            (∫ x, ‖h x‖ ^ (2 * (j : ℝ)) ∂AddCircle.haarAddCircle) ^ (2 * (j : ℝ))⁻¹ := by
          rw [h1, ENNReal.toReal_ofReal (Real.rpow_nonneg hi_nn _)]
        rw [hh_norm] at h2
        calc ∫ x, ‖h x‖ ^ (2 * (j : ℝ)) ∂AddCircle.haarAddCircle
            = ((∫ x, ‖h x‖ ^ (2 * (j : ℝ)) ∂AddCircle.haarAddCircle) ^ (2 * (j : ℝ))⁻¹) ^
                (2 * (j : ℝ)) := by
              rw [← Real.rpow_mul hi_nn, inv_mul_cancel₀ h2j_pos.ne', Real.rpow_one]
          _ = Kp T p (fourierCoeff f) ^ (2 * (j : ℝ)) := by rw [← h2]
      rw [hint_h, ← Complex.ofReal_mul, ← Real.rpow_add hKp_pos,
        neg_add_cancel, Real.rpow_zero, Complex.ofReal_one]
    have hcoeff_eq : (fun n : ℤ ↦ fourierCoeff F n * starRingEnd ℂ (fourierCoeff h n)) =
        fun n : ℤ ↦ (((fourierCoeff h n).re * ‖fourierCoeff f n‖ : ℝ) : ℂ) := by
      ext n
      by_cases hhn : (fourierCoeff h n).re = 0
      · have hh0 : fourierCoeff h n = 0 := Complex.ext hhn (hh_nn n).1
        simp [hh0]
      · have hfn : fourierCoeff f n ≠ 0 := fun h0 ↦ hhn (by simp [hh_supp n h0])
        have hnotgt : ¬ ‖fourierCoeff f n‖ < (fourierCoeff F n).re :=
          fun hgt ↦ hhn (by simp [hh_slack n hfn hgt])
        have hFre : (fourierCoeff F n).re = ‖fourierCoeff f n‖ :=
          le_antisymm (not_lt.mp hnotgt) (hF_min.1.2 n hfn).2
        have hF_real : fourierCoeff F n = ((‖fourierCoeff f n‖ : ℝ) : ℂ) :=
          Complex.ext hFre (hF_min.1.2 n hfn).1
        have hh_real : fourierCoeff h n = (((fourierCoeff h n).re : ℝ) : ℂ) :=
          Complex.ext rfl (hh_nn n).1
        conv_lhs => rw [hF_real, hh_real, Complex.conj_ofReal, ← Complex.ofReal_mul, mul_comm]
    have hsum_c : ((∑' n : ℤ, (fourierCoeff h n).re * ‖fourierCoeff f n‖ : ℝ) : ℂ) = 1 := by
      rw [Complex.ofReal_tsum, ← hcoeff_eq, hpars.2, hint_Fh]
    exact Complex.ofReal_injective hsum_c
  let g₀ : AddCircle T → ℂ := fun x ↦ ((R / Kp T p (fourierCoeff f) : ℝ) : ℂ) * h x
  have hg₀_mem : MemLp g₀ (ENNReal.ofReal (2 * (j : ℝ))) AddCircle.haarAddCircle :=
    hh_mem.const_mul _
  have hg₀_coeff : ∀ n, fourierCoeff g₀ n =
      ((R / Kp T p (fourierCoeff f) : ℝ) : ℂ) * fourierCoeff h n := fun n ↦ by
    change fourierCoeff (((R / Kp T p (fourierCoeff f) : ℝ) : ℂ) • h) n = _
    exact fourierCoeff.const_mul h _ n
  have hg₀_nn : HasNonnegFourierCoeff g₀ := fun n ↦ by
    simp only [hg₀_coeff n, Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      (hh_nn n).1, mul_zero, zero_mul, add_zero, sub_zero]
    exact ⟨trivial, mul_nonneg (div_pos hR hKp_pos).le (hh_nn n).2⟩
  have hg₀_norm : (eLpNorm g₀ (ENNReal.ofReal (2 * (j : ℝ))) AddCircle.haarAddCircle).toReal =
      R := by
    have hsm : g₀ = ((R / Kp T p (fourierCoeff f) : ℝ) : ℂ) • h := rfl
    rw [hsm, eLpNorm_const_smul, ENNReal.toReal_mul, eNorm_eq_nnNorm, ENNReal.coe_toReal,
      coe_nnNorm, Complex.norm_real, Real.norm_of_nonneg (div_pos hR hKp_pos).le, hh_norm,
      div_mul_cancel₀ _ hKp_pos.ne']
  have hg₀_sum : (∑' n : ℤ, (fourierCoeff g₀ n).re * ‖fourierCoeff f n‖) =
      R / Kp T p (fourierCoeff f) := by
    have heq : (fun n : ℤ ↦ (fourierCoeff g₀ n).re * ‖fourierCoeff f n‖) =
        fun n : ℤ ↦ (R / Kp T p (fourierCoeff f)) *
          ((fourierCoeff h n).re * ‖fourierCoeff f n‖) := by
      ext n
      rw [hg₀_coeff n, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      ring
    rw [heq, tsum_mul_left, hsum_h, mul_one]
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨_, g₀, hg₀_mem, hg₀_nn, hg₀_norm, hg₀_sum.symm⟩ ?_
    rintro _ ⟨g, hg_mem, hg_nn, hg_norm, rfl⟩
    exact sphere_le_div_Kp hj hf hf_ne hR hKp_pos h2j_eq hg_mem hg_nn hg_norm
  · refine le_csSup ⟨R / Kp T p (fourierCoeff f), ?_⟩
      ⟨g₀, hg₀_mem, hg₀_nn, hg₀_norm, hg₀_sum.symm⟩
    rintro _ ⟨g, hg_mem, hg_nn, hg_norm, rfl⟩
    exact sphere_le_div_Kp hj hf hf_ne hR hKp_pos h2j_eq hg_mem hg_nn hg_norm

end DGLPQAndSphere

end Papers.arxiv_2112_13799
