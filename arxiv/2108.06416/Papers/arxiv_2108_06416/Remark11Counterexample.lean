module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Álvaro Castañeda, Ignacio Huerta, Gonzalo
   Robledo, "An application of a nonuniform global stability problem to the study of
   parametrized polynomial automorphisms", arXiv:2108.06416 (v8),
   https://arxiv.org/abs/2108.06416. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_06416.Defs
public import Papers.arxiv_2108_06416.Injectivity

import PaperLib.Analysis.ODE.Caratheodory
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Remark 10 vs. Example 3 Counterexample (`arXiv:2108.06416v8`)

Formalizes the verification that `example3Map (-2) (-1)` satisfies `(G1)`, `(G2)`, `IsGNUAS`,
`IsPartiallyInjective`, and `¬ IsEventuallyInjective`, while its spatial derivative linear system
`t ↦ fderiv ℝ (example3Map (-2) (-1) t) 0` fails `IsNUES`, has `0 ∈ nonuniformSpectrum`, and
violates `(G3*)`, pinpointing the gap between `λ₀ < a < 0` and `λ₀ < 3 a`.

## Main declarations

* `Papers.«arxiv-2108.06416».example3_remark11_counterexample_of_fderiv`:
  separation of `IsGNUAS` from `IsNUES`, `0 ∉ Σ`, and `(G3*)` for `example3Map (-2) (-1)`.

## Source correspondence

* `main.tex` (`arXiv:2108.06416v8`):
  Section 3, Example 3 (`\label{EB}`, lines 794–805), Theorem 1 (`\label{inyectividad}`, lines
  832–866), and Remark 10 (lines 874–881).

## Formalization Notes

* Remark 10 (`main.tex:874–881`, unlabeled in `arXiv:2108.06416v8`; numbered Remark 11 in an
  earlier version of the preprint, whereas Remark 11 in `v8` is `\label{L4}` at `main.tex:987–1063`)
  asserts that the scalar differential system `x' = [λ₀ + a t sin(t)] x` associated with Example 3
  (`\label{EB}`, `main.tex:794–805`, `λ₀ < a < 0`) satisfies the conditions of **B-NUMYC**
  (`(G1)`, `(G2)`, and `(G3*)`).
* Integrating `λ₀ + a τ sin(τ)` between `(2 k + 1) π` and `2 (k + m) π` produces exponent
  `-(a - λ₀) (t - s) - 2 a s`, so the nonuniformity exponent `ε = -2 a` satisfies `ε < α = a - λ₀`
  only when `λ₀ < 3 a < 0`. At `λ₀ = -2, a = -1` (`3 a = -3 < λ₀ < a < 0`),
  `example3_remark11_counterexample_of_fderiv` (keeping the existing exported Lean identifier for
  downstream compatibility) proves `(G1)`, `(G2)`, `IsGNUAS`, `IsPartiallyInjective`, and
  `¬ IsEventuallyInjective`, while proving `¬ IsNUES`, `0 ∈ nonuniformSpectrum`, and
  `¬ SatisfiesG3Star` for its spatial derivative.
-/

public section

namespace Papers.arxiv_2108_06416

open Filter Function MeasureTheory Set
open scoped NNReal Topology

local notation "Euc " n:arg => EuclideanSpace ℝ (Fin n)
local notation "Op " n:arg => EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)

section Remark11Counterexample

private lemma euc_single_self {n : ℕ} (i : Fin n) :
    (EuclideanSpace.single i (1 : ℝ)) i = 1 := by
  simp

private lemma norm_euc_single {n : ℕ} (i : Fin n) :
    ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 :=
  (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin n)).1 i

private noncomputable def ex3Op (t : ℝ) : Op 1 :=
  (-2 + (-1 : ℝ) * t * Real.sin t) • ContinuousLinearMap.id ℝ (Euc 1)

private lemma continuous_ex3Op : Continuous ex3Op := by
  unfold ex3Op; fun_prop

private lemma fderiv_example3Map_neg2_neg1 (t : ℝ) (x : Euc 1) :
    fderiv ℝ (example3Map (-2) (-1) t) x = ex3Op t := by
  have heq : example3Map (-2) (-1) t = ⇑(ex3Op t) := by
    ext v i; simp [example3Map_apply, ex3Op]
  rw [heq]; exact ContinuousLinearMap.fderiv _

private noncomputable def ex3Prim (t : ℝ) : ℝ := -2 * t + t * Real.cos t - Real.sin t

private lemma continuous_ex3Prim : Continuous ex3Prim := by
  unfold ex3Prim; fun_prop

private lemma hasDerivAt_ex3Prim (t : ℝ) :
    HasDerivAt ex3Prim (-2 + (-1 : ℝ) * t * Real.sin t) t := by
  have htcos : HasDerivAt (fun s ↦ s * Real.cos s) (Real.cos t - t * Real.sin t) t := by
    refine ((hasDerivAt_id' t).mul (Real.hasDerivAt_cos t)).congr_deriv ?_
    ring
  refine (((hasDerivAt_id' t).const_mul (-2 : ℝ)).add htcos |>.sub
    (Real.hasDerivAt_sin t)).congr_deriv ?_
  ring

private lemma linEvol_ex3Op_of_le {t s : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    linEvol ex3Op t s =
      Real.exp (ex3Prim t - ex3Prim s) • ContinuousLinearMap.id ℝ (Euc 1) := by
  ext1 v
  have hA_loc : LocallyIntegrableOn ex3Op (Ici 0) volume :=
    continuous_ex3Op.continuousOn.locallyIntegrableOn measurableSet_Ici
  let y₁ : ℝ → Euc 1 := fun r ↦ linEvol ex3Op r s v
  let y₂ : ℝ → Euc 1 := fun r ↦ Real.exp (ex3Prim r - ex3Prim s) • v
  have hy₁_cont : ContinuousOn y₁ (Icc s t) :=
    (ContinuousLinearMap.apply ℝ _ v).continuous.comp_continuousOn
      ((continuousOn_linEvol hA_loc).comp (continuousOn_id.prodMk continuousOn_const)
        fun r hr ↦ ⟨hs.trans hr.1, hs⟩)
  have hy₂_cont : Continuous y₂ :=
    (Real.continuous_exp.comp (continuous_ex3Prim.sub continuous_const)).smul continuous_const
  have hcara : ODE.IsCaratheodoryLipschitzOn (fun τ (w : Euc 1) ↦ ex3Op τ w) s t
      (fun τ ↦ ‖ex3Op τ‖) := by
    have hInt : IntegrableOn ex3Op (Icc s t) volume :=
      continuous_ex3Op.continuousOn.integrableOn_Icc
    simpa only [add_zero] using
      ODE.isCaratheodoryLipschitzOn_linear hst hInt.aestronglyMeasurable hInt.norm
        integrableOn_zero
  have hy₂_sol : ∀ r ∈ Icc s t, y₂ r = y₂ s + ∫ τ in s..r, ex3Op τ (y₂ τ) := fun r _ ↦ by
    have hd : ∀ u : ℝ, HasDerivAt y₂ (ex3Op u (y₂ u)) u := fun u ↦ by
      refine (((hasDerivAt_ex3Prim u).sub_const _).exp.smul_const v).congr_deriv ?_
      dsimp only [ex3Op, y₂]
      rw [smul_apply, ContinuousLinearMap.id_apply, smul_smul]; congr 1; ring
    have hc_scal : Continuous fun τ : ℝ ↦ (-2 : ℝ) + (-1 : ℝ) * τ * Real.sin τ := by fun_prop
    have hint : IntervalIntegrable (fun τ ↦ ex3Op τ (y₂ τ)) volume s r :=
      (hc_scal.smul hy₂_cont).intervalIntegrable s r
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hd u) hint]; abel
  have hy₁_sol : ∀ r ∈ Icc s t, y₁ r = y₁ s + ∫ τ in s..r, ex3Op τ (y₁ τ) := fun r hr ↦ by
    dsimp only [y₁]; rw [linEvol_self ex3Op hs, ContinuousLinearMap.id_apply]
    exact linEvol_eq_add_integral hA_loc (hs.trans hr.1) hs v
  have hbnd := ODE.norm_sub_le_of_eq_add_intervalIntegral hcara hy₁_cont hy₂_cont.continuousOn
    (hcara.integrableOn_comp hy₂_cont.continuousOn) hy₁_sol hy₂_sol t ⟨hst, le_rfl⟩
  have hinit : y₁ s = y₂ s := by simp [y₁, y₂, linEvol_self ex3Op hs]
  simp only [hinit, sub_self, norm_zero, intervalIntegral.integral_zero, add_zero,
    zero_mul] at hbnd
  simpa only [y₁, y₂, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.id_apply] using sub_eq_zero.mp (norm_le_zero_iff.mp hbnd)

private lemma linEvol_ex3Op_eq {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) :
    linEvol ex3Op t s =
      Real.exp (ex3Prim t - ex3Prim s) • ContinuousLinearMap.id ℝ (Euc 1) := by
  rcases le_total s t with hst | hts
  · exact linEvol_ex3Op_of_le hs hst
  · have hA_loc : LocallyIntegrableOn ex3Op (Ici 0) volume :=
      continuous_ex3Op.continuousOn.locallyIntegrableOn measurableSet_Ici
    have hst_evol := linEvol_ex3Op_of_le ht hts
    have hcomp := linEvol_comp_self hA_loc hs ht
    rw [hst_evol] at hcomp
    let r : ℝ := Real.exp (ex3Prim s - ex3Prim t)
    have hr_pos : 0 < r := Real.exp_pos _
    have hr_smul : r • linEvol ex3Op t s = ContinuousLinearMap.id ℝ (Euc 1) := by
      simpa only [ContinuousLinearMap.smul_comp, ContinuousLinearMap.id_comp] using hcomp
    calc linEvol ex3Op t s
      _ = (r⁻¹ * r) • linEvol ex3Op t s := by rw [inv_mul_cancel₀ hr_pos.ne', one_smul]
      _ = r⁻¹ • (r • linEvol ex3Op t s) := mul_smul _ _ _
      _ = r⁻¹ • ContinuousLinearMap.id ℝ (Euc 1) := by rw [hr_smul]
      _ = Real.exp (ex3Prim t - ex3Prim s) • ContinuousLinearMap.id ℝ (Euc 1) := by
          dsimp only [r]; rw [← Real.exp_neg, neg_sub]

private lemma op1_eq_smul_id (L : Op 1) :
    L = (L (EuclideanSpace.single 0 1) 0) • ContinuousLinearMap.id ℝ (Euc 1) := by
  let e₀ : Euc 1 := EuclideanSpace.single 0 1
  ext v i
  rw [Subsingleton.elim i 0]
  have hv : v = v 0 • e₀ := by
    ext j; rw [Subsingleton.elim j 0]; simp [e₀]
  conv_lhs => rw [hv]
  rw [map_smul, PiLp.smul_apply, smul_apply, ContinuousLinearMap.id_apply, PiLp.smul_apply,
    smul_eq_mul, smul_eq_mul, mul_comm]

private lemma ex3Prim_odd_pi (k : ℕ) :
    ex3Prim ((2 * (k : ℝ) + 1) * Real.pi) = -3 * ((2 * (k : ℝ) + 1) * Real.pi) := by
  have heq : (2 * (k : ℝ) + 1) * Real.pi = Real.pi + (k : ℕ) * (2 * Real.pi) := by ring
  rw [ex3Prim, heq, Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi, Real.cos_pi,
    Real.sin_pi]
  ring

private lemma ex3Prim_even_pi (m : ℕ) :
    ex3Prim ((2 * (m : ℝ)) * Real.pi) = -((2 * (m : ℝ)) * Real.pi) := by
  have heq : (2 * (m : ℝ)) * Real.pi = 0 + (m : ℕ) * (2 * Real.pi) := by ring
  rw [ex3Prim, heq, Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi, Real.cos_zero,
    Real.sin_zero]
  ring

private lemma zero_mem_nonuniformSpectrum_ex3Op : (0 : ℝ) ∈ nonuniformSpectrum ex3Op := by
  rw [mem_nonuniformSpectrum_iff, admitsNUED_iff]
  rintro ⟨P, K, α, ε, hNUED⟩
  have h0id : (0 : ℝ) • ContinuousLinearMap.id ℝ (Euc 1) = 0 := by ext1 v; simp
  have heq_sub : (fun t ↦ ex3Op t - (0 : ℝ) • ContinuousLinearMap.id ℝ (Euc 1)) = ex3Op := by
    ext1 t; rw [h0id, sub_zero]
  rw [heq_sub, hasNUEDOnWith_iff] at hNUED
  obtain ⟨_, hidem, hK, hα, hε0, hεα, hcomm, hstab, hunstab⟩ := hNUED
  let e₀ : Euc 1 := EuclideanSpace.single 0 1
  have he₀_norm : ‖e₀‖ = 1 := norm_euc_single 0
  let c : ℝ := P 0 e₀ 0
  have hc_idem : c * c = c := by
    have h0 := op1_eq_smul_id (P 0)
    have hsq := hidem 0 le_rfl
    change (P 0).comp (P 0) = P 0 at hsq
    have hval := congrArg (fun L : Op 1 ↦ L e₀ 0) hsq
    conv_lhs at hval => rw [h0]
    simp only [ContinuousLinearMap.comp_apply, smul_apply, PiLp.smul_apply,
      ContinuousLinearMap.id_apply, smul_eq_mul, e₀, euc_single_self, mul_one] at hval
    simpa only [c, e₀] using hval
  have hc_01 : c = 0 ∨ c = 1 := by
    rcases mul_eq_zero.mp (by linarith : c * (c - 1) = 0) with h | h
    · exact Or.inl h
    · exact Or.inr (sub_eq_zero.mp h)
  have hPt : ∀ t ≥ 0, P t = c • ContinuousLinearMap.id ℝ (Euc 1) := fun t ht ↦ by
    have hct := op1_eq_smul_id (P t)
    have hc0 := op1_eq_smul_id (P 0)
    have hcm := hcomm t ht 0 le_rfl
    rw [linEvol_ex3Op_eq ht le_rfl] at hcm
    have hval := congrArg (fun L : Op 1 ↦ L e₀ 0) hcm
    conv_lhs at hval => rw [hct]
    conv_rhs at hval => rw [hc0]
    simp only [ContinuousLinearMap.comp_apply, smul_apply, PiLp.smul_apply,
      ContinuousLinearMap.id_apply, smul_eq_mul, e₀, euc_single_self, mul_one] at hval
    have hcancel : P t e₀ 0 = c := mul_left_cancel₀ (Real.exp_ne_zero _) (by linarith)
    rw [hct, ← hcancel]
  have hexp_le_norm : ∀ a : ℝ, Real.exp a ≤ ‖Real.exp a • ContinuousLinearMap.id ℝ (Euc 1)‖ :=
    fun a ↦ by
      have h := (Real.exp a • ContinuousLinearMap.id ℝ (Euc 1)).le_opNorm e₀
      have hlhs : ‖(Real.exp a • ContinuousLinearMap.id ℝ (Euc 1)) e₀‖ = Real.exp a := by
        rw [smul_apply, ContinuousLinearMap.id_apply, norm_smul, he₀_norm, mul_one,
          Real.norm_of_nonneg (Real.exp_nonneg _)]
      rw [hlhs, he₀_norm, mul_one] at h
      exact h
  rcases hc_01 with hc0 | hc1
  · have hbound : ∀ k : ℕ, 1 ≤ k → 3 * ((2 * (k : ℝ) + 1) * Real.pi) - 2 * Real.pi ≤
        Real.log K - α * ((2 * (k : ℝ) + 1) * Real.pi - 2 * Real.pi) +
          ε * ((2 * (k : ℝ) + 1) * Real.pi) := fun k hk1 ↦ by
      let t : ℝ := 2 * Real.pi
      let s : ℝ := (2 * (k : ℝ) + 1) * Real.pi
      have ht0 : 0 ≤ t := by positivity
      have hs0 : 0 ≤ s := by positivity
      have hts : t ≤ s := by
        dsimp only [t, s]
        have hk' : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
        nlinarith [Real.pi_pos]
      have hle := hunstab t ht0 s hs0 hts
      rw [hPt s hs0, hc0, h0id, sub_zero, ContinuousLinearMap.comp_id,
        linEvol_ex3Op_eq ht0 hs0] at hle
      have hexp := (hexp_le_norm (ex3Prim t - ex3Prim s)).trans hle
      have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one hK
      have hexp' : Real.exp (ex3Prim t - ex3Prim s) ≤
          Real.exp (Real.log K + (-α * (s - t) + ε * s)) := by
        rw [Real.exp_add, Real.exp_log hK_pos]; exact hexp
      have hlog := Real.exp_le_exp.mp hexp'
      have ht_val : ex3Prim t = -t := by simpa [t] using ex3Prim_even_pi 1
      have hs_val : ex3Prim s = -3 * s := ex3Prim_odd_pi k
      rw [ht_val, hs_val] at hlog
      dsimp only [t, s] at hlog ⊢
      linarith
    obtain ⟨k, hk⟩ := exists_nat_gt ((Real.log K + (2 * α + 2) * Real.pi) / (6 * Real.pi))
    have hpi : 0 < 6 * Real.pi := by positivity
    have hmul : Real.log K + (2 * α + 2) * Real.pi < (k : ℝ) * (6 * Real.pi) :=
      (div_lt_iff₀ hpi).mp hk
    have hk_pos_real : (0 : ℝ) < (k : ℝ) := by
      have hlogK : 0 ≤ Real.log K := Real.log_nonneg hK
      have hnum : 0 < Real.log K + (2 * α + 2) * Real.pi := by positivity
      nlinarith
    have hk1 : 1 ≤ k := Nat.succ_le_of_lt (by exact_mod_cast hk_pos_real)
    have hk_le := hbound k hk1
    have hαε : 0 < (α - ε) * ((2 * (k : ℝ) + 1) * Real.pi) :=
      mul_pos (sub_pos.mpr hεα) (by positivity)
    linarith [Real.pi_pos]
  · have hbound : ∀ k m : ℕ, 1 ≤ m →
        (α - 1) * (((2 * (m : ℝ) - 1) * Real.pi)) ≤
          Real.log K + (ε - 2) * ((2 * (k : ℝ) + 1) * Real.pi) := fun k m hm ↦ by
      let s : ℝ := (2 * (k : ℝ) + 1) * Real.pi
      let t : ℝ := (2 * ((k + m : ℕ) : ℝ)) * Real.pi
      have hs0 : 0 ≤ s := by positivity
      have ht0 : 0 ≤ t := by positivity
      have hst : s ≤ t := by
        dsimp only [s, t]
        have hm' : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        push_cast; nlinarith [Real.pi_pos]
      have hle := hstab t ht0 s hs0 hst
      rw [hPt s hs0, hc1, one_smul, ContinuousLinearMap.comp_id,
        linEvol_ex3Op_eq ht0 hs0] at hle
      have hexp := (hexp_le_norm (ex3Prim t - ex3Prim s)).trans hle
      have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one hK
      have hexp' : Real.exp (ex3Prim t - ex3Prim s) ≤
          Real.exp (Real.log K + (-α * (t - s) + ε * s)) := by
        rw [Real.exp_add, Real.exp_log hK_pos]; exact hexp
      have hlog := Real.exp_le_exp.mp hexp'
      have hs_val : ex3Prim s = -3 * s := ex3Prim_odd_pi k
      have ht_val : ex3Prim t = -t := ex3Prim_even_pi (k + m)
      have hts_eq : t - s = (2 * (m : ℝ) - 1) * Real.pi := by
        dsimp only [s, t]; push_cast; ring
      rw [ht_val, hs_val, hts_eq] at hlog
      dsimp only [s] at hlog ⊢
      linarith
    have hα_le : α ≤ 1 := by
      by_contra hgt
      have hα1 : 0 < α - 1 := sub_pos.mpr (not_le.mp hgt)
      let C : ℝ := Real.log K + (ε - 2) * Real.pi
      obtain ⟨m, hm⟩ := exists_nat_gt ((C / ((α - 1) * Real.pi) + 1) / 2 + 1)
      have hm1 : 1 ≤ m := by
        by_contra hm0
        have hm_zero : m = 0 := by omega
        have hb := hbound 0 1 le_rfl
        have h1 : (2 * ((0 : ℕ) : ℝ) + 1) * Real.pi = Real.pi := by norm_num
        have h2 : (2 * ((1 : ℕ) : ℝ) - 1) * Real.pi = Real.pi := by norm_num
        rw [h1, h2] at hb
        have hm_pos : (0 : ℝ) < (m : ℝ) := by
          have : (0 : ℝ) < (α - 1) * Real.pi := mul_pos hα1 Real.pi_pos
          have : 0 ≤ C := by linarith
          have : 0 < (C / ((α - 1) * Real.pi) + 1) / 2 + 1 := by positivity
          linarith
        rw [hm_zero, Nat.cast_zero] at hm_pos; linarith
      have hb := hbound 0 m hm1
      have h1 : (2 * ((0 : ℕ) : ℝ) + 1) * Real.pi = Real.pi := by norm_num
      rw [h1] at hb
      have hden1 : 0 < (α - 1) * Real.pi := mul_pos hα1 Real.pi_pos
      have hstep2 := (div_lt_iff₀ hden1).mp
        (by linarith : C / ((α - 1) * Real.pi) < 2 * (m : ℝ) - 1)
      dsimp only [C] at hstep2
      linarith
    have hε2 : 0 < 2 - ε := by linarith
    obtain ⟨k, hk⟩ := exists_nat_gt ((Real.log K - (α - 1) * Real.pi) / (2 * (2 - ε) * Real.pi))
    have hb := hbound k 1 le_rfl
    have h2m : (2 * ((1 : ℕ) : ℝ) - 1) * Real.pi = Real.pi := by norm_num
    rw [h2m] at hb
    have hden : 0 < 2 * (2 - ε) * Real.pi := by positivity
    have hmul : Real.log K - (α - 1) * Real.pi < (k : ℝ) * (2 * (2 - ε) * Real.pi) :=
      (div_lt_iff₀ hden).mp hk
    linarith [mul_pos hε2 Real.pi_pos]

/-- Counterexample to Remark 10 (`main.tex:874–881`, `arXiv:2108.06416v8`; numbered Remark 11 in
an earlier version of the preprint) for Example 3 (`\label{EB}`): at `λ₀ = -2, a = -1` (where
`λ₀ < a < 0` yet `¬ λ₀ < 3 a`), `example3Map (-2) (-1)` satisfies `(G1)`, `(G2)`, `IsGNUAS`,
`IsPartiallyInjective`, and `¬ IsEventuallyInjective`, yet its linearization fails `IsNUES`, has
`0 ∈ Σ`, and violates `(G3*)`. -/
theorem example3_remark11_counterexample_of_fderiv :
    (-2 : ℝ) < -1 ∧ (-1 : ℝ) < 0 ∧
      SatisfiesG1 (example3Map (-2) (-1)) ∧
      SatisfiesG2 (example3Map (-2) (-1)) ∧
      IsGNUAS (example3Map (-2) (-1)) ∧
      IsPartiallyInjective (example3Map (-2) (-1)) ∧
      ¬ IsEventuallyInjective (example3Map (-2) (-1)) ∧
      ¬ IsNUES (fun t ↦ fderiv ℝ (example3Map (-2) (-1) t) (0 : Euc 1)) ∧
      (0 : ℝ) ∈ nonuniformSpectrum (fun t ↦ fderiv ℝ (example3Map (-2) (-1) t) (0 : Euc 1)) ∧
      ¬ SatisfiesG3Star (example3Map (-2) (-1)) := by
  have hfd : (fun t ↦ fderiv ℝ (example3Map (-2) (-1) t) (0 : Euc 1)) = ex3Op := by
    ext1 t; exact fderiv_example3Map_neg2_neg1 t 0
  have hA_loc : LocallyIntegrableOn ex3Op (Ici 0) volume :=
    continuous_ex3Op.continuousOn.locallyIntegrableOn measurableSet_Ici
  have hnot_nues : ¬ IsNUES ex3Op := fun hnues ↦
    lt_irrefl (0 : ℝ)
      (nonuniformSpectrum_subset_Iio_zero_of_isNUES hA_loc hnues zero_mem_nonuniformSpectrum_ex3Op)
  have hnot_g3star : ¬ SatisfiesG3Star (example3Map (-2) (-1)) := fun hg3 ↦ by
    have hω : IsBoundedPiecewiseContinuous (fun _ : ℝ ↦ (0 : Euc 1)) := by
      rw [isBoundedPiecewiseContinuous_iff, isPiecewiseContinuousOnIci_iff]
      exact ⟨fun _ _ ↦ ⟨⟨0, by rintro _ ⟨_, _, rfl⟩; simp⟩, ∅, continuousOn_const⟩,
        0, fun _ _ ↦ by simp⟩
    have hsub := satisfiesG3Star_iff.mp hg3 (fun _ ↦ 0) hω
    rw [hfd] at hsub
    exact lt_irrefl (0 : ℝ) (hsub zero_mem_nonuniformSpectrum_ex3Op)
  refine ⟨by norm_num, by norm_num, satisfiesG1_example3Map (-2) (-1),
    satisfiesG2_example3Map (-2) (-1), isGNUAS_example3Map (by norm_num) (by norm_num),
    isPartiallyInjective_example3Map (by norm_num) (by norm_num),
    not_isEventuallyInjective_example3Map (by norm_num) (by norm_num),
    ?_, ?_, hnot_g3star⟩
  · simpa only [hfd] using hnot_nues
  · simpa only [hfd] using zero_mem_nonuniformSpectrum_ex3Op

end Remark11Counterexample

end Papers.arxiv_2108_06416
