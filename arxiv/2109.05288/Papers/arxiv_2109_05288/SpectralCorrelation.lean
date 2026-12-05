module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luca Cocconi, Guillaume Salbreux, Gunnar
   Pruessner, "Scaling of Entropy Production under Coarse Graining in Active Disordered Media",
   arXiv:2109.05288 (v2), https://arxiv.org/abs/2109.05288, DOI:
   https://doi.org/10.1103/PhysRevE.105.L042601. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2109_05288.Defs
public import PaperLib.Analysis.FractionalCalculus.Substantial
public import PaperLib.MeasureTheory.Integral.SphereSlice
public import TauCeti.Analysis.SpecialFunctions.Beta.Basic
public import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
public import TauCeti.Geometry.Euclidean.Volume.Sphere
public import TauCeti.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.ComplexTransform
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.NonIntegrable
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Spectral Density Integrals, Interface Entropy Scaling, and UV-Regularized Correlations

Appendices B and C.1–C.2 (`main.tex:385-415`, `supp.tex:1300-1400`) of Cocconi, Salbreux, and
Pruessner, *"Scaling of Entropy Production under Coarse Graining in Active Disordered Media"*,
`arXiv:2109.05288v2` (2021), DOI `10.1103/PhysRevE.105.L042601`: Appendix B (`eq:ave_simeso`,
`eq:expanded_log`, `eq:scal_si_mes`), Appendix C.1 & `eq:spectral_density_hyp` (Eq. (S65),
`supp.tex:1358-1361`), and Appendix C.2 (`eq:cyl_int_redux`–`eq:asympt_sypergeom`,
`supp.tex:1369-1383`).

## Main declarations and errata

* `coarseGrainedEntropyProduction_latticeBlockPartition_eq_sum`,
  `mesoEntropyPerState_latticeBlockPartition_eq_sum`,
  `integral_mesoEntropyPerState_latticeBlockPartition_eq`, `log_div_expanded`,
  `fluxEntropyTerm_sub_sq_div_le`, `fluxEntropyTerm_isEquivalent_sq_div`,
  `integral_mesoEntropyPerState_isEquivalent_asymp`: Appendix B interface entropy decomposition and
  asymptotic bound.
* `integrable_normalWavevector_kernel_iff`, `erratum_kx_integral_diverges_le_neg_one`,
  `erratum_kx_integral_diverges_d2_neg_one`, `integrableOn_normalWavevector_kernel_cutoff`,
  `integral_normalWavevector_eq_interfaceSpectralDensity`: Appendix C.1 $k_x$-integral domain and
  Erratum #4 counterexample.
* `regularizedInterfaceCorrIntegral_d2_eq`, `regularizedInterfaceCorrIntegral_spherical_eq`,
  `regularizedInterfaceCorrIntegral_laplace_eq`: Appendix C.2 closed-form $d = 2$ and
  spherical/Laplace $d \ge 3$ reduction (continued in `RegularizedCorrelation.lean`).
-/

public section

noncomputable section

namespace Papers.arxiv_2109_05288

open MeasureTheory ProbabilityTheory InformationTheory Real Set Filter Asymptotics
open scoped BigOperators Topology ENNReal

/-! ### 1. Appendix B: Interface Sum, Log-Ratio Expansion, and Large-L Asymptotic -/

section AppendixB

private lemma zmod_div_succ {L K : ℕ} (hL : 1 ≤ L) (hK : 2 ≤ K) (z : ZMod (L * K)) :
    (((z + 1).val / L : ℕ) : ZMod K) = ((z.val / L : ℕ) : ZMod K) ∨
      (((z + 1).val / L : ℕ) : ZMod K) = ((z.val / L : ℕ) : ZMod K) + 1 := by
  have : NeZero (L * K) := ⟨by positivity⟩; have : NeZero K := ⟨by omega⟩
  have : Fact (1 < L * K) := ⟨by nlinarith⟩; have hlt := ZMod.val_lt z
  by_cases htop : z.val + 1 < L * K
  · have hv : (z + 1).val = z.val + 1 := by rw [ZMod.val_add, ZMod.val_one, Nat.mod_eq_of_lt htop]
    have := (Nat.div_add_mod z.val L).symm; have := Nat.mod_lt z.val hL
    by_cases hr : z.val % L + 1 < L
    · exact .inl (by rw [hv, show z.val + 1 = L * (z.val / L) + (z.val % L + 1) by omega,
        Nat.mul_add_div hL, Nat.div_eq_of_lt hr, add_zero])
    · exact .inr (by rw [hv, show z.val + 1 = L * (z.val / L + 1) by nlinarith,
        Nat.mul_div_right _ hL, Nat.cast_add, Nat.cast_one])
  · have : L * (K - 1) + L = L * K := by cases K <;> [omega; simp [Nat.mul_succ]]
    have hz1 : z + 1 = 0 := by rw [← ZMod.natCast_zmod_val z, ← Nat.cast_one, ← Nat.cast_add,
      show z.val + 1 = L * K by omega, ZMod.natCast_self]
    refine .inr ?_; rw [hz1, ZMod.val_zero, Nat.zero_div, Nat.cast_zero,
      show z.val = L * (K - 1) + (L - 1) by omega, Nat.mul_add_div hL,
      Nat.div_eq_of_lt (by omega : L - 1 < L), add_zero,
      show (((K - 1 : ℕ) : ZMod K) + 1) = ((K - 1 + 1 : ℕ) : ZMod K) by push_cast; rfl,
      Nat.sub_add_cancel (by omega), ZMod.natCast_self]

private lemma latticeBlockPartition_adj_step {d L K : ℕ} (hL : 1 ≤ L) (hK : 2 ≤ K)
    (x : Fin d → ZMod (L * K)) (a : Fin d) :
    latticeBlockPartition d (L * K) L K (x + Pi.single a 1) =
      latticeBlockPartition d (L * K) L K x ∨ latticeBlockPartition d (L * K) L K
        (x + Pi.single a 1) = latticeBlockPartition d (L * K) L K x + Pi.single a 1 :=
  (zmod_div_succ hL hK (x a)).elim
    (fun hs ↦ .inl (by ext b; by_cases hb : b = a <;> simp [hb, hs]))
    fun hs ↦ .inr (by ext b; by_cases hb : b = a <;> simp [hb, hs])

private lemma coarseGrainedCurrent_latticeBlockPartition_eq_zero {d L K : ℕ} [NeZero L]
    [NeZero K] (hL : 1 ≤ L) (hK : 3 ≤ K) (μ : Measure (Fin d → ZMod (L * K))) (h : ℝ)
    (ζFwd ζBwd : (Fin d → ZMod (L * K)) → Fin d → ℝ) {α β : Fin d → ZMod K} (hαβ : α ≠ β)
    (hnb : ∀ a : Fin d, β ≠ α + Pi.single a 1 ∧ β ≠ α - Pi.single a 1) :
    coarseGrainedCurrent μ (latticeJumpRate h ζFwd ζBwd) (latticeBlockPartition d (L * K) L K)
      α β = 0 := by
  rw [coarseGrainedCurrent_def]
  refine Finset.sum_eq_zero fun x hx ↦ Finset.sum_eq_zero fun y hy ↦ ?_
  have hpx := (Finset.mem_filter.mp hx).2; have hpy := (Finset.mem_filter.mp hy).2
  have hxy : x ≠ y := fun h0 ↦ hαβ (hpx.symm.trans (h0 ▸ hpy))
  rw [edgeCurrent_apply, latticeJumpRate_apply,
    ite_eq_right_iff.mpr fun h0 ↦ False.elim (hxy h0), Finset.sum_eq_zero fun a _ ↦ ?_, mul_zero]
  have h1 : y ≠ x + Pi.single a 1 := fun e ↦ (latticeBlockPartition_adj_step hL (by omega) x
    a).elim (fun hs ↦ hαβ (hpx.symm.trans (hs.symm.trans (e ▸ hpy))))
      fun hs ↦ (hnb a).1 (hpy.symm.trans (e ▸ hs ▸ hpx ▸ rfl))
  have h2 : x ≠ y + Pi.single a 1 := fun e ↦ (latticeBlockPartition_adj_step hL (by omega) y
    a).elim (fun hs ↦ hαβ (hpx.symm.trans ((e ▸ hs).trans hpy))) fun hs ↦ (hnb a).2 (by
      rw [show α = β + Pi.single a 1 from hpx.symm.trans ((e ▸ hs).trans (hpy ▸ rfl))]; abel)
  simp [h1, h2]

private lemma sum_elim_single_injective (d : ℕ) {K : ℕ} (hK : 3 ≤ K) (α : Fin d → ZMod K) :
    Function.Injective (Sum.elim (fun a : Fin d ↦ α + Pi.single a 1)
      (fun a : Fin d ↦ α - Pi.single a 1)) := by
  have : Fact (1 < K) := ⟨by omega⟩
  have h10 : (1 : ZMod K) ≠ 0 := fun e ↦ by simpa using congrArg ZMod.val e
  have h1m1 : (1 : ZMod K) ≠ -1 := fun e ↦ by
    have hv := congrArg ZMod.val (show ((2 : ℕ) : ZMod K) = 0 by
      simpa [one_add_one_eq_two] using add_eq_zero_iff_eq_neg.mpr e)
    rw [ZMod.val_zero, ZMod.val_natCast_of_lt (by omega)] at hv; omega
  rintro (a | a) (b | b) hab <;> simp only [Sum.elim_inl, Sum.elim_inr] at hab <;>
    by_cases h : a = b
  · exact congrArg _ h
  · have hc := congrFun hab a; simp [h, h10] at hc
  · subst h; have hc := congrFun hab a; simp [sub_eq_add_neg, h1m1] at hc
  · have hc := congrFun hab a; simp [h, h10] at hc
  · subst h; have hc := congrFun hab a; simp [sub_eq_add_neg, h1m1.symm] at hc
  · have hc := congrFun hab a; simp [h, sub_eq_add_neg, h10] at hc
  · exact congrArg _ h
  · have hc := congrFun hab a; simp [h, sub_eq_add_neg, h10] at hc

/-- Interface sum reduction for `coarseGrainedEntropyProduction` (`main.tex:385-395`). -/
theorem coarseGrainedEntropyProduction_latticeBlockPartition_eq_sum {d L K : ℕ} [NeZero L]
    [NeZero K] (hL : 1 ≤ L) (hK : 3 ≤ K) (μ : Measure (Fin d → ZMod (L * K))) (h : ℝ)
    (ζFwd ζBwd : (Fin d → ZMod (L * K)) → Fin d → ℝ) :
    coarseGrainedEntropyProduction μ (latticeJumpRate h ζFwd ζBwd) (latticeBlockPartition d
        (L * K) L K) = ∑ α : Fin d → ZMod K, ∑ a : Fin d, fluxEntropyTerm
      (coarseGrainedCurrent μ (latticeJumpRate h ζFwd ζBwd)
        (latticeBlockPartition d (L * K) L K) α (α + Pi.single a 1))
      (coarseGrainedCurrent μ (latticeJumpRate h ζFwd ζBwd)
        (latticeBlockPartition d (L * K) L K) (α + Pi.single a 1) α) := by
  let p := latticeBlockPartition d (L * K) L K
  let j := coarseGrainedCurrent μ (latticeJumpRate h ζFwd ζBwd) p
  let t (α β : Fin d → ZMod K) := fluxEntropyTerm (j α β) (j β α)
  rw [coarseGrainedEntropyProduction_def]
  change (1 / 2 : ℝ) * ∑ α, ∑ β, t α β = ∑ α, ∑ a, t α (α + Pi.single a 1)
  have hinner (α : Fin d → ZMod K) : (∑ β, t α β) =
      (∑ a, t α (α + Pi.single a 1)) + ∑ a, t α (α - Pi.single a 1) := by
    let f := Sum.elim (fun a : Fin d ↦ α + Pi.single a 1) (fun a : Fin d ↦ α - Pi.single a 1)
    rw [show (∑ a, t α (α + Pi.single a 1)) + ∑ a, t α (α - Pi.single a 1) =
        ∑ s : Fin d ⊕ Fin d, t α (f s) by rw [Fintype.sum_sum_type]; rfl,
      ← Finset.sum_image (f := t α) (s := Finset.univ)
        fun _ _ _ _ hxy ↦ sum_elim_single_injective d hK α hxy]
    refine (Finset.sum_subset (Finset.subset_univ _) fun β _ hβ ↦ ?_).symm
    by_cases hαβ : α = β; · subst hαβ; exact fluxEntropyTerm_self _
    · have hnb : ∀ a : Fin d, β ≠ α + Pi.single a 1 ∧ β ≠ α - Pi.single a 1 := fun a ↦
        ⟨fun e ↦ hβ (Finset.mem_image.mpr ⟨Sum.inl a, Finset.mem_univ _, e.symm⟩),
         fun e ↦ hβ (Finset.mem_image.mpr ⟨Sum.inr a, Finset.mem_univ _, e.symm⟩)⟩
      dsimp only [t, j, p]
      rw [coarseGrainedCurrent_latticeBlockPartition_eq_zero hL hK μ h ζFwd ζBwd hαβ hnb,
        coarseGrainedCurrent_latticeBlockPartition_eq_zero hL hK μ h ζFwd ζBwd (Ne.symm hαβ)
          fun a ↦ ⟨fun e ↦ (hnb a).2 (by rw [e]; abel), fun e ↦ (hnb a).1 (by rw [e]; abel)⟩,
        fluxEntropyTerm_self]
  have hshift : (∑ α, ∑ a : Fin d, t α (α - Pi.single a 1)) =
      ∑ α, ∑ a, t α (α + Pi.single a 1) := by
    rw [Finset.sum_comm]; conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦
      Fintype.sum_equiv (Equiv.subRight (Pi.single a 1)) _ _ fun α ↦ ?_
    simp only [t, Equiv.subRight_apply, sub_add_cancel]; exact fluxEntropyTerm_symm _ _
  simp_rw [hinner, Finset.sum_add_distrib]; rw [hshift, ← two_mul, ← mul_assoc]; norm_num

/-- Deterministic per-mesostate entropy production identity on `Fin d → ZMod K`. -/
theorem mesoEntropyPerState_latticeBlockPartition_eq_sum {d L K : ℕ} [NeZero L] [NeZero K]
    (hL : 1 ≤ L) (hK : 3 ≤ K) (μ : Measure (Fin d → ZMod (L * K))) (h : ℝ)
    (ζFwd ζBwd : (Fin d → ZMod (L * K)) → Fin d → ℝ) :
    mesoEntropyPerState μ (latticeJumpRate h ζFwd ζBwd) (latticeBlockPartition d (L * K) L K) =
      ((K : ℝ) ^ d)⁻¹ * ∑ α : Fin d → ZMod K, ∑ a : Fin d, fluxEntropyTerm (coarseGrainedCurrent μ
        (latticeJumpRate h ζFwd ζBwd) (latticeBlockPartition d (L * K) L K) α (α + Pi.single a 1))
        (coarseGrainedCurrent μ (latticeJumpRate h ζFwd ζBwd)
          (latticeBlockPartition d (L * K) L K) (α + Pi.single a 1) α) := by
  rw [mesoEntropyPerState_apply, coarseGrainedEntropyProduction_latticeBlockPartition_eq_sum hL hK
    μ h ζFwd ζBwd, show (Fintype.card (Fin d → ZMod K) : ℝ) = (K : ℝ) ^ d by simp [ZMod.card],
    div_eq_inv_mul]

/-- **Mean mesoscopic entropy production (`eq:ave_simeso`, Eq. (14), `main.tex:392`)**. -/
theorem integral_mesoEntropyPerState_latticeBlockPartition_eq {Ω : Type*} [MeasurableSpace Ω]
    {ℙ : Measure Ω} {d L K : ℕ} [NeZero L] [NeZero K] (hL : 1 ≤ L) (hK : 3 ≤ K)
    (μ : Ω → Measure (Fin d → ZMod (L * K))) (h : ℝ)
    (ζFwd ζBwd : Ω → (Fin d → ZMod (L * K)) → Fin d → ℝ) {α₀ β₀ : Fin d → ZMod K}
    (hint : ∀ α a, Integrable (fun ω ↦ fluxEntropyTerm (coarseGrainedCurrent (μ ω)
      (latticeJumpRate h (ζFwd ω) (ζBwd ω)) (latticeBlockPartition d (L * K) L K) α
      (α + Pi.single a 1)) (coarseGrainedCurrent (μ ω) (latticeJumpRate h (ζFwd ω) (ζBwd ω))
      (latticeBlockPartition d (L * K) L K) (α + Pi.single a 1) α)) ℙ)
    (hstat : ∀ α a, (∫ ω, fluxEntropyTerm (coarseGrainedCurrent (μ ω) (latticeJumpRate h
        (ζFwd ω) (ζBwd ω)) (latticeBlockPartition d (L * K) L K) α (α + Pi.single a 1))
      (coarseGrainedCurrent (μ ω) (latticeJumpRate h (ζFwd ω) (ζBwd ω)) (latticeBlockPartition d
        (L * K) L K) (α + Pi.single a 1) α) ∂ℙ) = ∫ ω, fluxEntropyTerm (coarseGrainedCurrent (μ ω)
        (latticeJumpRate h (ζFwd ω) (ζBwd ω)) (latticeBlockPartition d (L * K) L K) α₀ β₀)
      (coarseGrainedCurrent (μ ω) (latticeJumpRate h (ζFwd ω) (ζBwd ω)) (latticeBlockPartition d
        (L * K) L K) β₀ α₀) ∂ℙ) :
    (∫ ω, mesoEntropyPerState (μ ω) (latticeJumpRate h (ζFwd ω) (ζBwd ω)) (latticeBlockPartition d
        (L * K) L K) ∂ℙ) = (d : ℝ) * ∫ ω, fluxEntropyTerm (coarseGrainedCurrent (μ ω)
      (latticeJumpRate h (ζFwd ω) (ζBwd ω)) (latticeBlockPartition d (L * K) L K) α₀ β₀)
      (coarseGrainedCurrent (μ ω) (latticeJumpRate h (ζFwd ω) (ζBwd ω)) (latticeBlockPartition d
        (L * K) L K) β₀ α₀) ∂ℙ := by
  simp_rw [mesoEntropyPerState_latticeBlockPartition_eq_sum hL hK _ h, integral_const_mul]
  rw [integral_finsetSum _ fun α _ ↦ integrable_finsetSum _ fun a _ ↦ hint α a]
  simp_rw [integral_finsetSum _ fun a _ ↦ hint _ a, hstat]; simp only [Finset.sum_const,
    Finset.card_univ, Fintype.card_pi, Fintype.card_fin, ZMod.card, Finset.prod_const,
    nsmul_eq_mul, Nat.cast_pow]; field_simp [pow_ne_zero d (by positivity : (K : ℝ) ≠ 0)]

/-- **Logarithmic ratio expansion (`eq:expanded_log`, `supp.tex`)**. -/
theorem log_div_expanded {j0 δ1 δ2 : ℝ} (hj0 : 0 < j0) (h1 : 0 < j0 + δ1) (h2 : 0 < j0 + δ2) :
    Real.log ((j0 + δ1) / (j0 + δ2)) = Real.log (1 + δ1 / j0) - Real.log (1 + δ2 / j0) := by
  rw [show 1 + δ1 / j0 = (j0 + δ1) / j0 by field_simp [hj0.ne'], show 1 + δ2 / j0 = (j0 + δ2) / j0
    by field_simp [hj0.ne'], Real.log_div h1.ne' h2.ne', Real.log_div h1.ne' hj0.ne',
    Real.log_div h2.ne' hj0.ne']; ring

/-- **Non-asymptotic Taylor remainder bound for `fluxEntropyTerm`** (`supp.tex`). -/
theorem fluxEntropyTerm_sub_sq_div_le {j0 δ1 δ2 : ℝ} (hj0 : 0 < j0)
    (h1 : |δ1| ≤ j0 / 2) (h2 : |δ2| ≤ j0 / 2) :
    |fluxEntropyTerm (j0 + δ1) (j0 + δ2) - ((j0 + δ1) - (j0 + δ2)) ^ 2 / j0| ≤
      2 * ((|δ1| + |δ2|) / j0 ^ 2) * ((j0 + δ1) - (j0 + δ2)) ^ 2 := by
  wlog hlt : j0 + δ1 ≤ j0 + δ2 generalizing δ1 δ2
  · have hr := this h2 h1 (le_of_not_ge hlt); rwa [fluxEntropyTerm_symm, add_comm |δ2|,
      show (j0 + δ2 - (j0 + δ1)) ^ 2 = (j0 + δ1 - (j0 + δ2)) ^ 2 by ring] at hr
  set a := j0 + δ1; set b := j0 + δ2; have ha_ge : j0 / 2 ≤ a := by linarith [(abs_le.mp h1).1]
  have ha_pos : 0 < a := by linarith
  have hb_pos : 0 < b := by linarith [(abs_le.mp h2).1]
  rw [fluxEntropyTerm_apply, Real.log_div ha_pos.ne' hb_pos.ne']; rcases hlt.eq_or_lt with h | h
  · simp [h]
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope Real.log (fun t ↦ t⁻¹) h
      (continuousOn_log.mono fun t ht ↦ ne_of_gt (lt_of_lt_of_le ha_pos ht.1))
      fun t ht ↦ Real.hasDerivAt_log (ne_of_gt (lt_trans ha_pos ht.1))
    have hc_ge : j0 / 2 ≤ c := ha_ge.trans hc.1.le; have hc_pos : 0 < c := by linarith
    have hlog : Real.log a - Real.log b = (a - b) / c := by
      rw [eq_div_iff (sub_ne_zero.mpr h.ne')] at hslope
      rw [show Real.log a - Real.log b = -(Real.log b - Real.log a) by ring, ← hslope]
      field_simp; ring
    have hcj0 : |c - j0| ≤ |δ1| + |δ2| := by
      refine abs_le.mpr ⟨?_, ?_⟩ <;> linarith [hc.1, hc.2, neg_le_abs δ1, le_abs_self δ2,
        abs_nonneg δ1, abs_nonneg δ2]
    rw [show (a - b) * (Real.log a - Real.log b) - (a - b) ^ 2 / j0 = ((j0 - c) / (c * j0)) *
        (a - b) ^ 2 by rw [hlog]; field_simp [hc_pos.ne', hj0.ne'], abs_mul, abs_sq, abs_div,
      abs_of_pos (mul_pos hc_pos hj0), abs_sub_comm j0 c]
    exact mul_le_mul_of_nonneg_right ((div_le_div₀ (by positivity) hcj0
      (mul_pos (half_pos hj0) hj0) (mul_le_mul_of_nonneg_right hc_ge hj0.le)).trans_eq
      (by field_simp [hj0.ne'])) (sq_nonneg _)

private lemma fluxEntropyTerm_sub_sq_div_le_mul {j0 δ1 δ2 c : ℝ} (hj0 : 0 < j0)
    (h1 : |δ1| ≤ min (1 / 2) (c / 4) * j0) (h2 : |δ2| ≤ min (1 / 2) (c / 4) * j0) :
    |fluxEntropyTerm (j0 + δ1) (j0 + δ2) - (δ1 - δ2) ^ 2 / j0| ≤ c * ((δ1 - δ2) ^ 2 / j0) := by
  have hm := min_le_left (1 / 2 : ℝ) (c / 4); have hm2 := min_le_right (1 / 2 : ℝ) (c / 4)
  have hrem := fluxEntropyTerm_sub_sq_div_le hj0 (h1.trans (by nlinarith))
    (h2.trans (by nlinarith)); rw [add_sub_add_left_eq_sub] at hrem
  have hcoef : 2 * ((|δ1| + |δ2|) / j0 ^ 2) ≤ c / j0 := by
    rw [mul_div_assoc', div_le_div_iff₀ (sq_pos_of_pos hj0) hj0]; nlinarith [sq_nonneg j0]
  exact hrem.trans ((mul_le_mul_of_nonneg_right hcoef (sq_nonneg _)).trans_eq (by ring))

/-- Pointwise asymptotic equivalence `fluxEntropyTerm (j₀ + δ₁) (j₀ + δ₂) ~ (δ₁ - δ₂)^2 / j₀`. -/
theorem fluxEntropyTerm_isEquivalent_sq_div {ι : Type*} {F : Filter ι} {j0 δ1 δ2 : ι → ℝ}
    (hj0 : ∀ᶠ i in F, 0 < j0 i) (h1 : Tendsto (fun i ↦ δ1 i / j0 i) F (𝓝 0))
    (h2 : Tendsto (fun i ↦ δ2 i / j0 i) F (𝓝 0)) :
    (fun i ↦ fluxEntropyTerm (j0 i + δ1 i) (j0 i + δ2 i)) ~[F]
      fun i ↦ ((j0 i + δ1 i) - (j0 i + δ2 i)) ^ 2 / j0 i := by
  rw [IsEquivalent, isLittleO_iff]; intro c hc
  have hm : (0 : ℝ) < min (1 / 2) (c / 4) := lt_min (by norm_num) (by positivity)
  filter_upwards [hj0, (by simpa [abs_div] using h1.norm : Tendsto (fun i ↦ |δ1 i / j0 i|) F
    (𝓝 0)).eventually (gt_mem_nhds hm), (by simpa [abs_div] using h2.norm : Tendsto (fun i ↦
      |δ2 i / j0 i|) F (𝓝 0)).eventually (gt_mem_nhds hm)] with i hi h1l h2l
  rw [abs_div, abs_of_pos hi, div_lt_iff₀ hi] at h1l h2l
  rw [Pi.sub_apply, Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_sq, abs_of_pos hi]
  simpa only [add_sub_add_left_eq_sub] using fluxEntropyTerm_sub_sq_div_le_mul hi h1l.le h2l.le

/-- **Large-block asymptotic entropy production (`eq:scal_si_mes`, Eq. (15), `main.tex:405`,
`supp.tex`)**. -/
theorem integral_mesoEntropyPerState_isEquivalent_asymp {ι Ω : Type*} [MeasurableSpace Ω]
    {ℙ : Measure Ω} {F : Filter ι} {d : ℕ} {h : ℝ} (hh : 0 < h) (L K : ι → ℕ)
    [∀ i, NeZero (L i)] [∀ i, NeZero (K i)] (hL : ∀ᶠ i in F, 1 ≤ L i) (hK : ∀ᶠ i in F, 3 ≤ K i)
    (μ : ∀ i : ι, Ω → Measure (Fin d → ZMod (L i * K i))) (ζFwd ζBwd : ∀ i : ι, Ω →
      (Fin d → ZMod (L i * K i)) → Fin d → ℝ) (α₀ β₀ : ∀ i : ι, Fin d → ZMod (K i))
    (hadj : ∀ i, ∃ a₀ : Fin d, β₀ i = α₀ i + Pi.single a₀ 1 ∨ β₀ i = α₀ i - Pi.single a₀ 1)
    (hintF : ∀ i α a, Integrable (fun ω ↦ fluxEntropyTerm (coarseGrainedCurrent (μ i ω)
      (latticeJumpRate h (ζFwd i ω) (ζBwd i ω)) (latticeBlockPartition d (L i * K i) (L i) (K i))
      α (α + Pi.single a 1)) (coarseGrainedCurrent (μ i ω) (latticeJumpRate h (ζFwd i ω)
      (ζBwd i ω)) (latticeBlockPartition d (L i * K i) (L i) (K i)) (α + Pi.single a 1) α)) ℙ)
    (hstat : ∀ i α a, (∫ ω, fluxEntropyTerm (coarseGrainedCurrent (μ i ω) (latticeJumpRate h
        (ζFwd i ω) (ζBwd i ω)) (latticeBlockPartition d (L i * K i) (L i) (K i)) α
        (α + Pi.single a 1)) (coarseGrainedCurrent (μ i ω) (latticeJumpRate h (ζFwd i ω)
        (ζBwd i ω)) (latticeBlockPartition d (L i * K i) (L i) (K i)) (α + Pi.single a 1) α) ∂ℙ) =
      ∫ ω, fluxEntropyTerm (coarseGrainedCurrent (μ i ω) (latticeJumpRate h (ζFwd i ω) (ζBwd i ω))
        (latticeBlockPartition d (L i * K i) (L i) (K i)) (α₀ i) (β₀ i)) (coarseGrainedCurrent
        (μ i ω) (latticeJumpRate h (ζFwd i ω) (ζBwd i ω)) (latticeBlockPartition d (L i * K i)
        (L i) (K i)) (β₀ i) (α₀ i)) ∂ℙ)
    (hintV : ∀ i, Integrable (fun ω ↦ (coarseGrainedCurrent (μ i ω) (latticeJumpRate h (ζFwd i ω)
      (ζBwd i ω)) (latticeBlockPartition d (L i * K i) (L i) (K i)) (α₀ i) (β₀ i) -
      coarseGrainedCurrent (μ i ω) (latticeJumpRate h (ζFwd i ω) (ζBwd i ω)) (latticeBlockPartition
        d (L i * K i) (L i) (K i)) (β₀ i) (α₀ i)) ^ 2) ℙ) (ε : ι → ℝ)
    (hε : Tendsto ε F (𝓝 0)) (hbound : ∀ᶠ i in F, ∀ ω,
      let j0 := h * ((L i * K i : ℕ) : ℝ) ^ (-(d : ℤ)) * (L i : ℝ) ^ (d - 1)
      let j1 := coarseGrainedCurrent (μ i ω) (latticeJumpRate h (ζFwd i ω) (ζBwd i ω))
        (latticeBlockPartition d (L i * K i) (L i) (K i)) (α₀ i) (β₀ i)
      let j2 := coarseGrainedCurrent (μ i ω) (latticeJumpRate h (ζFwd i ω) (ζBwd i ω))
        (latticeBlockPartition d (L i * K i) (L i) (K i)) (β₀ i) (α₀ i)
      |j1 - j0| ≤ ε i * j0 ∧ |j2 - j0| ≤ ε i * j0) :
    (fun i ↦ ∫ ω, mesoEntropyPerState (μ i ω) (latticeJumpRate h (ζFwd i ω) (ζBwd i ω))
        (latticeBlockPartition d (L i * K i) (L i) (K i)) ∂ℙ) ~[F]
      fun i ↦ mesoEntropyPerStateAsymp d (L i * K i) h (L i) (∫ ω, (coarseGrainedCurrent (μ i ω)
        (latticeJumpRate h (ζFwd i ω) (ζBwd i ω)) (latticeBlockPartition d (L i * K i) (L i) (K i))
        (α₀ i) (β₀ i) - coarseGrainedCurrent (μ i ω) (latticeJumpRate h (ζFwd i ω) (ζBwd i ω))
        (latticeBlockPartition d (L i * K i) (L i) (K i)) (β₀ i) (α₀ i)) ^ 2 ∂ℙ) := by
  rw [IsEquivalent, isLittleO_iff]; intro c hc
  have hm : (0 : ℝ) < min (1 / 2) (c / 4) := lt_min (by norm_num) (by positivity)
  filter_upwards [hL, hK, hε.eventually (gt_mem_nhds hm), hbound] with i hLi hKi hεi hbi
  let N := L i * K i; let j0 : ℝ := h * (N : ℝ) ^ (-(d : ℤ)) * (L i : ℝ) ^ (d - 1)
  have hj0 : 0 < j0 := by positivity
  let j := fun ω ↦ coarseGrainedCurrent (μ i ω) (latticeJumpRate h (ζFwd i ω) (ζBwd i ω))
    (latticeBlockPartition d N (L i) (K i))
  let V := ∫ ω, (j ω (α₀ i) (β₀ i) - j ω (β₀ i) (α₀ i)) ^ 2 ∂ℙ
  have hint_flux : Integrable (fun ω ↦ fluxEntropyTerm (j ω (α₀ i) (β₀ i))
      (j ω (β₀ i) (α₀ i))) ℙ := by
    rcases hadj i with ⟨a₀, hβ | hβ⟩
    · simpa only [j, N, hβ] using hintF i (α₀ i) a₀
    · refine (hintF i (β₀ i) a₀).congr (ae_of_all _ fun ω ↦ ?_)
      rw [show β₀ i + Pi.single a₀ 1 = α₀ i by rw [hβ]; abel]; exact fluxEntropyTerm_symm _ _
  have hdiff : |(∫ ω, fluxEntropyTerm (j ω (α₀ i) (β₀ i)) (j ω (β₀ i) (α₀ i)) ∂ℙ) - V / j0| ≤
      c * (V / j0) := by
    rw [← integral_div, ← integral_sub hint_flux ((hintV i).div_const j0), ← integral_const_mul]
    refine abs_integral_le_integral_abs.trans (integral_mono
      (hint_flux.sub ((hintV i).div_const j0)).abs (((hintV i).div_const j0).const_mul c)
      fun ω ↦ ?_)
    simpa only [Pi.sub_apply, add_sub_cancel, sub_sub_sub_cancel_right] using
      fluxEntropyTerm_sub_sq_div_le_mul (δ1 := j ω (α₀ i) (β₀ i) - j0)
        (δ2 := j ω (β₀ i) (α₀ i) - j0) hj0 ((hbi ω).1.trans (mul_le_mul_of_nonneg_right hεi.le
        hj0.le)) ((hbi ω).2.trans (mul_le_mul_of_nonneg_right hεi.le hj0.le))
  have hasymp : mesoEntropyPerStateAsymp d N h (L i) V = (d : ℝ) * (V / j0) := by
    rw [mesoEntropyPerStateAsymp_apply]; simp only [j0, zpow_neg, zpow_natCast]
    field_simp [hh.ne', (by positivity : (N : ℝ) ≠ 0), (by positivity : (L i : ℝ) ≠ 0)]
  change |(_ : ℝ) - _| ≤ c * |(_ : ℝ)|; dsimp only
  rw [integral_mesoEntropyPerState_latticeBlockPartition_eq (ℙ := ℙ) hLi hKi (μ i) h (ζFwd i)
      (ζBwd i) (hintF i) (hstat i), hasymp, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (div_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) hj0.le)), ← mul_sub, abs_mul,
    abs_of_nonneg (Nat.cast_nonneg d)]
  simpa only [mul_left_comm] using mul_le_mul_of_nonneg_left hdiff (Nat.cast_nonneg d)

end AppendixB

/-! ### 2. Appendix C.1: Normal Wavevector $k_x$-Integral and Erratum #4 -/

section AppendixC1

private lemma normalWavevector_kernel_eq {m : ℕ} {kTilde : EuclideanSpace ℝ (Fin m)}
    (hk : kTilde ≠ 0) (η kx : ℝ) : ‖kTilde‖ ^ 2 / (‖kTilde‖ ^ 2 + kx ^ 2) ^ (1 + η / 2) =
      ‖kTilde‖ ^ (-η) * (1 + kx ^ 2 / ‖kTilde‖ ^ 2) ^ (-(1 + η / 2)) := by
  have hkpos := norm_pos_iff.mpr hk; have hk2 := sq_pos_of_pos hkpos
  rw [div_eq_mul_inv, ← rpow_neg (by positivity), show ‖kTilde‖ ^ 2 + kx ^ 2 = ‖kTilde‖ ^ 2 *
      (1 + kx ^ 2 / ‖kTilde‖ ^ 2) by field_simp [hk2.ne'], mul_rpow hk2.le (by positivity),
    ← rpow_natCast ‖kTilde‖ 2, ← rpow_mul hkpos.le, ← mul_assoc, ← rpow_add hkpos]
  congr 1; ring_nf

/-- **Integrability domain repair (`eq:spectral_density_hyp`, Eq. (S65), `supp.tex:1358-1361`)**.
-/
theorem integrable_normalWavevector_kernel_iff {m : ℕ} {kTilde : EuclideanSpace ℝ (Fin m)}
    (hk : kTilde ≠ 0) (η : ℝ) :
    Integrable (fun kx : ℝ ↦ ‖kTilde‖ ^ 2 / (‖kTilde‖ ^ 2 + kx ^ 2) ^ (1 + η / 2)) volume ↔
      -1 < η := by
  have hkpos := norm_pos_iff.mpr hk; have hk2 := sq_pos_of_pos hkpos
  simp_rw [normalWavevector_kernel_eq hk η]
  rw [integrable_const_mul_iff (isUnit_iff_ne_zero.mpr (rpow_pos_of_pos hkpos (-η)).ne')]
  refine ⟨fun hint ↦ by_contra fun hη ↦ ?_, fun hη ↦ TauCeti.integrable_one_add_sq_div_rpow hk2
    (by linarith)⟩
  have hle : η ≤ -1 := le_of_not_gt hη
  refine not_integrableOn_Ioi_inv ((hint.integrableOn.mono_set (Ioi_subset_Ioi hkpos.le)
    |>.const_mul (√2 / ‖kTilde‖)).mono' measurable_inv.aestronglyMeasurable ?_)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with kx hkx
  have hkx_pos : 0 < kx := hkpos.trans hkx
  have hle2 : 1 + kx ^ 2 / ‖kTilde‖ ^ 2 ≤ 2 * (kx / ‖kTilde‖) ^ 2 := by
    rw [div_pow, ← mul_le_mul_iff_right₀ hk2]; field_simp [hk2.ne']; nlinarith [hkx.le]
  have hp1 : (2 * (kx / ‖kTilde‖) ^ 2) ^ (-(1 / 2 : ℝ)) ≤
      (1 + kx ^ 2 / ‖kTilde‖ ^ 2) ^ (-(1 / 2 : ℝ)) :=
    rpow_le_rpow_of_nonpos (by positivity) hle2 (by norm_num)
  have hp2 : (1 + kx ^ 2 / ‖kTilde‖ ^ 2) ^ (-(1 / 2 : ℝ)) ≤
      (1 + kx ^ 2 / ‖kTilde‖ ^ 2) ^ (-(1 + η / 2)) :=
    rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right (by positivity)) (by linarith)
  have hsqrt : (2 * (kx / ‖kTilde‖) ^ 2) ^ (-(1 / 2 : ℝ)) = ‖kTilde‖ / (√2 * kx) := by
    rw [mul_rpow (by norm_num) (sq_nonneg _), ← rpow_natCast (kx / ‖kTilde‖) 2,
      ← rpow_mul (div_nonneg hkx_pos.le hkpos.le), Nat.cast_ofNat,
      show (2 : ℝ) * -(1 / 2 : ℝ) = -1 by norm_num, rpow_neg_one, rpow_neg (by norm_num),
      ← sqrt_eq_rpow, inv_div]; field_simp [hkpos.ne', hkx_pos.ne']
  rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hkx_pos.le), show kx⁻¹ = (√2 / ‖kTilde‖) *
    (‖kTilde‖ / (√2 * kx)) by field_simp [hkpos.ne']]; gcongr; exact hsqrt ▸ (hp1.trans hp2)

/-- **Erratum #4 divergence**: for `η ≤ -1` and `kTilde ≠ 0`, the `k_x`-integral diverges. -/
theorem erratum_kx_integral_diverges_le_neg_one {m : ℕ} {kTilde : EuclideanSpace ℝ (Fin m)}
    (hk : kTilde ≠ 0) {η : ℝ} (hη : η ≤ -1) :
    ¬ Integrable (fun kx : ℝ ↦ ‖kTilde‖ ^ 2 / (‖kTilde‖ ^ 2 + kx ^ 2) ^ (1 + η / 2)) volume := by
  rw [integrable_normalWavevector_kernel_iff hk η]; linarith

/-- **Erratum #4 witness (`d = 2`, `η = -1 < 2`)**: the paper's `"η < d"` fails at `η = -1`. -/
theorem erratum_kx_integral_diverges_d2_neg_one : (-1 : ℝ) < (2 : ℕ) ∧
    let kTilde : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    ¬ Integrable (fun kx : ℝ ↦ ‖kTilde‖ ^ 2 / (‖kTilde‖ ^ 2 + kx ^ 2) ^ (1 + (-1 : ℝ) / 2))
      volume := ⟨by norm_num, fun h ↦ erratum_kx_integral_diverges_le_neg_one
  (fun h0 ↦ by simpa using congrFun (congrArg WithLp.ofLp h0) 0) le_rfl h⟩

/-- With a lattice UV cutoff `[-π / ℓ, π / ℓ]`, the `k_x`-kernel is integrable for all `η : ℝ`. -/
theorem integrableOn_normalWavevector_kernel_cutoff {m : ℕ} {kTilde : EuclideanSpace ℝ (Fin m)}
    (hk : kTilde ≠ 0) (η ℓ : ℝ) : IntegrableOn (fun kx : ℝ ↦ ‖kTilde‖ ^ 2 /
      (‖kTilde‖ ^ 2 + kx ^ 2) ^ (1 + η / 2)) (Icc (-Real.pi / ℓ) (Real.pi / ℓ)) := by
  have hk2 : 0 < ‖kTilde‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hk)
  exact Continuous.integrableOn_Icc (continuous_const.div (Continuous.rpow_const (by fun_prop)
    fun x ↦ Or.inl (by linarith [sq_nonneg x]))
    fun x ↦ (rpow_pos_of_pos (by linarith [sq_nonneg x]) _).ne')

/-- **Exact normal wavevector integral (`eq:spectral_density_hyp`, Eq. (S65),
`supp.tex:1358-1361`)**. -/
theorem integral_normalWavevector_eq_interfaceSpectralDensity {m : ℕ} (lam V η : ℝ)
    (hη : -1 < η) {kTilde : EuclideanSpace ℝ (Fin m)} (hk : kTilde ≠ 0) :
    (∫ kx : ℝ, (2 * Real.pi)⁻¹ * ((4 * lam / V ^ 2) * ‖kTilde‖ ^ 2 /
        (‖kTilde‖ ^ 2 + kx ^ 2) ^ (1 + η / 2))) = interfaceSpectralDensity lam V η kTilde := by
  have hkpos := norm_pos_iff.mpr hk; have hk2 := sq_pos_of_pos hkpos
  have hΓ : Real.Gamma (1 + η / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hpow : ‖kTilde‖ ^ (-η) * ‖kTilde‖ = ‖kTilde‖ ^ (1 - η) := by
    nth_rw 2 [← Real.rpow_one ‖kTilde‖]; rw [← Real.rpow_add hkpos, neg_add_eq_sub]
  have hc : interfaceSpectralDensityCoeff lam V η = (2 * Real.pi)⁻¹ * (4 * lam / V ^ 2) *
      (√Real.pi * Real.Gamma ((1 + η) / 2) / Real.Gamma (1 + η / 2)) := by
    rw [interfaceSpectralDensityCoeff_def]; field_simp [Real.sqrt_pos.mpr Real.pi_pos, hΓ]
    rw [Real.sq_sqrt Real.pi_pos.le]; ring
  have heq : (∫ kx : ℝ, (2 * Real.pi)⁻¹ * ((4 * lam / V ^ 2) * ‖kTilde‖ ^ 2 / (‖kTilde‖ ^ 2 +
      kx ^ 2) ^ (1 + η / 2))) = ∫ kx : ℝ, ((2 * Real.pi)⁻¹ * (4 * lam / V ^ 2) * ‖kTilde‖ ^ (-η))
      * (1 + kx ^ 2 / ‖kTilde‖ ^ 2) ^ (-(1 + η / 2)) :=
    integral_congr_ae (ae_of_all _ fun kx ↦ by
      dsimp only; rw [show (2 * Real.pi)⁻¹ * (4 * lam / V ^ 2 * ‖kTilde‖ ^ 2 / (‖kTilde‖ ^ 2 +
          kx ^ 2) ^ (1 + η / 2)) = (2 * Real.pi)⁻¹ * (4 * lam / V ^ 2) * (‖kTilde‖ ^ 2 /
          (‖kTilde‖ ^ 2 + kx ^ 2) ^ (1 + η / 2)) by ring, normalWavevector_kernel_eq hk η kx]
      ring)
  rw [heq, integral_const_mul, TauCeti.integral_one_add_sq_div_rpow hk2 (by linarith),
    Real.sqrt_sq hkpos.le, show 1 + η / 2 - 1 / 2 = (1 + η) / 2 by ring, ProbabilityTheory.beta,
    Real.Gamma_one_half_eq, show 1 / 2 + (1 + η) / 2 = 1 + η / 2 by ring,
    interfaceSpectralDensity_apply, ← hpow, hc]; ring

end AppendixC1

/-! ### 3. Appendix C.2: Closed-Form $d = 2$ and Spherical/Laplace Reduction for $d \ge 3$ -/

section AppendixC2Reduction

private lemma integrableOn_exp_neg_mul_rpow_sub_one {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-β * t) * t ^ (α - 1)) (Ioi 0) :=
  (((MeasureTheory.integrableOn_Ioi_comp_mul_left_iff (fun t : ℝ ↦ Real.exp (-t) * t ^ (α - 1))
    0 hβ).mpr (by simpa using Real.GammaIntegral_convergent hα)).const_mul (β ^ (1 - α))).congr
    ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun t _ ↦ by
      dsimp only; rw [Real.mul_rpow hβ.le ‹0 < t›.le, ← neg_mul, ← mul_assoc,
        mul_comm (β ^ (1 - α)), mul_assoc, ← mul_assoc _ (β ^ (α - 1)), ← Real.rpow_add hβ,
        show 1 - α + (α - 1) = 0 by ring, Real.rpow_zero, one_mul]))

private lemma integrable_interface_fourier {m : ℕ} (hm : 1 ≤ m) (lam V η β : ℝ)
    (hη : η < (m : ℝ) + 1) (hβ : 0 < β) (rTilde : EuclideanSpace ℝ (Fin m)) :
    Integrable (fun k : EuclideanSpace ℝ (Fin m) ↦ Complex.exp (Complex.I * (inner ℝ k rTilde :
        ℂ)) * ((interfaceSpectralDensity lam V η k * Real.exp (-β * ‖k‖) : ℝ) : ℂ)) := by
  let E := EuclideanSpace ℝ (Fin m); let C := interfaceSpectralDensityCoeff lam V η
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by simp [E]; omega)
  let f : E → ℂ := fun k ↦ Complex.exp (Complex.I * (inner ℝ k rTilde : ℂ)) *
    ((interfaceSpectralDensity lam V η k * Real.exp (-β * ‖k‖) : ℝ) : ℂ)
  have hmeas : Measurable f := by simp only [f, interfaceSpectralDensity_apply]; fun_prop
  refine ⟨hmeas.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi hmeas.eNorm,
    show Module.finrank ℝ E - 1 = m - 1 by simp [E]]
  let g (r : ℝ) := Real.exp (-β * r) * r ^ ((m : ℝ) + 1 - η - 1)
  have hint := integrableOn_exp_neg_mul_rpow_sub_one (by linarith : 0 < (m : ℝ) + 1 - η) hβ
  have hL : (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (g r)) = ∫⁻ r in Ioi (0 : ℝ), ‖g r‖ₑ :=
    setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦ by
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le
        (rpow_nonneg hr.le _))]
  have hinner (u : Metric.sphere (0 : E) 1) : (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (m - 1)) *
      ‖f (r • (u : E))‖ₑ) = ENNReal.ofReal |C| * ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (g r) := by
    rw [← lintegral_const_mul _ (by fun_prop)]
    refine setLIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
    rw [← ofReal_norm, ← ENNReal.ofReal_mul (pow_nonneg hr.le _),
      ← ENNReal.ofReal_mul (abs_nonneg _)]; congr 1; dsimp only [f, g]
    have hp : r ^ (m - 1) * r ^ (1 - η) = r ^ ((m : ℝ) + 1 - η - 1) := by
      rw [← Real.rpow_natCast r (m - 1), ← Real.rpow_add hr, Nat.cast_sub hm, Nat.cast_one]
      congr 1; ring
    rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
      interfaceSpectralDensity_apply, norm_smul, norm_eq_of_mem_sphere u, mul_one,
      Real.norm_of_nonneg hr.le, Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_nonneg (rpow_nonneg hr.le _), abs_of_pos (Real.exp_pos _)]
    change r ^ (m - 1) * (|C| * r ^ (1 - η) * Real.exp (-β * r)) = _
    calc r ^ (m - 1) * (|C| * r ^ (1 - η) * Real.exp (-β * r))
        = |C| * ((r ^ (m - 1) * r ^ (1 - η)) * Real.exp (-β * r)) := by ring
      _ = |C| * (Real.exp (-β * r) * r ^ ((m : ℝ) + 1 - η - 1)) := by rw [hp]; ring
  rw [lintegral_congr hinner, lintegral_const, TauCeti.toSphere_volume_apply_univ]
  exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (hL.symm ▸ hint.hasFiniteIntegral)) ENNReal.ofReal_lt_top

private lemma laplace_shifted_rpow {α β y : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    (∫ k in Ioi (0 : ℝ), Complex.exp (Complex.I * ((k * y : ℝ) : ℂ) - (β : ℂ) * (k : ℂ)) *
        ((k ^ (α - 1) : ℝ) : ℂ)) = ((Real.Gamma α * β ^ (-α) : ℝ) : ℂ) *
      (1 - Complex.I * ((y / β : ℝ) : ℂ)) ^ (-(α : ℂ)) := by
  have hL := MeasureTheory.oneSidedLaplace_rpow_sub_one hα
    (by simp [hβ] : 0 < ((β : ℂ) - Complex.I * (y : ℂ)).re)
  rw [PaleyWiener.oneSidedLaplace_def] at hL
  have hw : (1 : ℂ) - Complex.I * ((y / β : ℝ) : ℂ) ≠ 0 := fun h ↦ by
    have := congrArg Complex.re h; simp at this
  have hβC : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ.ne'
  have hint : (∫ k in Ioi (0 : ℝ), Complex.exp (Complex.I * ((k * y : ℝ) : ℂ) - (β : ℂ) * (k : ℂ))
      * ((k ^ (α - 1) : ℝ) : ℂ)) = (Real.Gamma α : ℂ) * ((β : ℂ) - Complex.I * (y : ℂ)) ^
      (-(α : ℂ)) := by
    rw [← hL]; refine setIntegral_congr_fun measurableSet_Ioi fun k _ ↦ ?_; congr 2; push_cast; ring
  rw [hint, show (β : ℂ) - Complex.I * (y : ℂ) = (β : ℂ) * (1 - Complex.I * ((y / β : ℝ) : ℂ)) by
      push_cast; field_simp [hβ.ne'], Complex.cpow_def_of_ne_zero (mul_ne_zero hβC hw),
    Complex.log_ofReal_mul hβ hw, Complex.ofReal_log hβ.le, add_mul, Complex.exp_add,
    ← Complex.cpow_def_of_ne_zero hβC, ← Complex.cpow_def_of_ne_zero hw,
    show (β : ℂ) ^ (-(α : ℂ)) = ((β ^ (-α) : ℝ) : ℂ) by
      rw [← Complex.ofReal_neg, ← Complex.ofReal_cpow hβ.le], Complex.ofReal_mul, mul_assoc]

private lemma re_one_sub_I_mul_cpow (α y : ℝ) :
    (((1 : ℂ) - Complex.I * (y : ℂ)) ^ (-(α : ℂ))).re =
      (1 + y ^ 2) ^ (-α / 2) * Real.cos (α * Real.arctan |y|) := by
  wlog hy : 0 ≤ y generalizing y
  · have hpos := this (-y) (by linarith); let w : ℂ := (1 : ℂ) - Complex.I * ((-y : ℝ) : ℂ)
    have hc := congrArg Complex.re (Complex.cpow_conj w (-(α : ℂ)) (by
      linarith [Complex.arg_le_pi_div_two_iff.mpr (.inl (by simp [w] : 0 ≤ w.re)), Real.pi_pos]))
    rw [show starRingEnd ℂ (-(α : ℂ)) = -(α : ℂ) by simp, Complex.conj_re, show starRingEnd ℂ w =
        (1 : ℂ) - Complex.I * (y : ℂ) from Complex.ext (by simp [w]) (by simp [w])] at hc
    simpa [abs_neg, neg_sq] using hc.symm.trans hpos
  rw [abs_of_nonneg hy]; let θ := Real.arctan y; let R := √(1 + y ^ 2)
  have hR : 0 < R := Real.sqrt_pos.mpr (by positivity)
  have hexp : (1 : ℂ) - Complex.I * (y : ℂ) =
      Complex.exp ((Real.log R : ℂ) - (θ : ℂ) * Complex.I) := by
    nth_rw 2 [sub_eq_add_neg]; rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hR,
      ← neg_mul, ← Complex.ofReal_neg, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
    apply Complex.ext <;> simp [R, θ, Real.cos_arctan, Real.sin_arctan] <;> field_simp [hR.ne']
  have hlog : Complex.log ((1 : ℂ) - Complex.I * (y : ℂ)) =
      (Real.log R : ℂ) - (θ : ℂ) * Complex.I := by
    rw [hexp]; refine Complex.log_exp ?_ ?_
    · simp; linarith [Real.pi_pos, Real.arctan_lt_pi_div_two y]
    · simp; linarith [Real.pi_pos, Real.arctan_nonneg.mpr hy]
  rw [Complex.cpow_def_of_ne_zero (fun h ↦ by have := congrArg Complex.re h; simp at this), hlog,
    show ((Real.log R : ℂ) - (θ : ℂ) * Complex.I) * -(α : ℂ) = (((-α * Real.log R : ℝ) : ℂ) +
      ((α * θ : ℝ) : ℂ) * Complex.I) by push_cast; ring, Complex.exp_add, ← Complex.ofReal_exp,
    mul_comm (-α), ← Real.rpow_def_of_pos hR, Complex.exp_ofReal_mul_I, Complex.re_ofReal_mul]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero]
  dsimp only [R, θ]; rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 1 + y ^ 2)]
  ring_nf

/-- **Closed-form $d = 2$ regularized correlation function (`supp.tex`)**. -/
theorem regularizedInterfaceCorrIntegral_d2_eq (lam V η β : ℝ) (hη : η < 2) (hβ : 0 < β)
    (r : EuclideanSpace ℝ (Fin 1)) :
    regularizedInterfaceCorrIntegral lam V η β r =
      regularizedInterfaceCorrD2Exact lam V η β (r 0) := by
  let e1 : ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1) :=
    { toFun := fun x ↦ WithLp.toLp 2 fun _ ↦ x, invFun := fun v ↦ v 0, left_inv := fun _ ↦ rfl
      right_inv := fun v ↦ by ext i; fin_cases i; rfl, map_add' := fun _ _ ↦ by ext; rfl
      map_smul' := fun _ _ ↦ by ext; rfl
      norm_map' := fun x ↦ by simp [EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs] }
  let g : ℝ → ℂ := fun x ↦ Complex.exp (Complex.I * ((x * r 0 : ℝ) : ℂ)) *
    ((interfaceSpectralDensity lam V η (e1 x) * Real.exp (-β * |x|) : ℝ) : ℂ)
  have hge (x : ℝ) : inner ℝ (e1 x) r = x * r 0 := by simp [PiLp.inner_apply, e1, mul_comm]
  have hg_int : Integrable g volume := ((e1.measurePreserving.integrable_comp_emb
    e1.toHomeomorph.measurableEmbedding).mpr (integrable_interface_fourier (m := 1) le_rfl lam V η
      β (by norm_num; linarith) hβ r)).congr (ae_of_all _ fun x ↦ by simp only
        [Function.comp_apply, g, hge, e1.norm_map, Real.norm_eq_abs])
  have hpm (c : ℝ) (hc : |c| = 1) : (∫ k in Ioi (0 : ℝ), g (c * k)) =
      ((interfaceSpectralDensityCoeff lam V η * Real.Gamma (2 - η) * β ^ (η - 2) : ℝ) : ℂ) *
        (1 - Complex.I * ((c * r 0 / β : ℝ) : ℂ)) ^ (-((2 - η : ℝ) : ℂ)) := by
    have hsplit : (∫ k in Ioi (0 : ℝ), g (c * k)) = (interfaceSpectralDensityCoeff lam V η : ℂ) *
        ∫ k in Ioi (0 : ℝ), Complex.exp (Complex.I * ((k * (c * r 0) : ℝ) : ℂ) - (β : ℂ) *
          (k : ℂ)) * ((k ^ ((2 - η : ℝ) - 1) : ℝ) : ℂ) := by
      rw [← integral_const_mul]; refine setIntegral_congr_fun measurableSet_Ioi fun k hk ↦ ?_
      dsimp only [g]; rw [interfaceSpectralDensity_apply, e1.norm_map, Real.norm_eq_abs, abs_mul,
        hc, one_mul, abs_of_pos hk, show (1 - η : ℝ) = 2 - η - 1 by ring,
        sub_eq_add_neg _ ((β : ℂ) * (k : ℂ)), Complex.exp_add, show -((β : ℂ) * (k : ℂ)) =
          ((-β * k : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_exp,
        show c * k * r 0 = k * (c * r 0) by ring]; push_cast; ring
    rw [hsplit, laplace_shifted_rpow (by linarith : 0 < 2 - η) hβ (y := c * r 0),
      show -(2 - η : ℝ) = η - 2 by ring]; push_cast; ring
  have hneg : ∫ x in (Ioi (0 : ℝ))ᶜ, g x = ∫ k in Ioi (0 : ℝ), g (-k) := by
    have hpre := (Measure.measurePreserving_neg volume).setIntegral_preimage_emb
      (MeasurableEquiv.neg ℝ).measurableEmbedding (fun x ↦ g (-x)) (Ioi (0 : ℝ))
    rw [show (Neg.neg ⁻¹' Ioi (0 : ℝ)) = Iio (0 : ℝ) by ext x; simp] at hpre
    simp only [neg_neg] at hpre; rw [compl_Ioi, ← setIntegral_congr_set Iio_ae_eq_Iic, hpre]
  rw [regularizedInterfaceCorrIntegral_def, regularizedInterfaceCorrD2Exact_def,
    ← e1.measurePreserving.integral_comp' (f := e1.toMeasurableEquiv), integral_congr_ae (g := g)
    (ae_of_all _ fun x ↦ by simp only [LinearIsometryEquiv.coe_toMeasurableEquiv, g, hge,
      e1.norm_map, Real.norm_eq_abs]), ← integral_add_compl measurableSet_Ioi hg_int, hneg,
    show (∫ k in Ioi (0 : ℝ), g k) = ∫ k in Ioi (0 : ℝ), g (1 * k) by simp only [one_mul],
    show (∫ k in Ioi (0 : ℝ), g (-k)) = ∫ k in Ioi (0 : ℝ), g ((-1) * k) by simp only
      [neg_one_mul], hpm 1 (by simp), hpm (-1) (by simp), one_mul, neg_one_mul, ← mul_add,
    Complex.re_ofReal_mul, Complex.add_re, re_one_sub_I_mul_cpow, re_one_sub_I_mul_cpow, abs_div,
    abs_div, abs_neg, abs_of_pos hβ, show (-r 0 / β) ^ 2 = r 0 ^ 2 / β ^ 2 by ring,
    show (r 0 / β) ^ 2 = r 0 ^ 2 / β ^ 2 by ring, show -(2 - η) / 2 = (η - 2) / 2 by ring]
  simp only [Nat.cast_one, Real.rpow_neg_one]; field_simp [Real.pi_ne_zero]; ring

/-- Numerical prefactor $\mathcal{N}(\eta, d; \tilde{\lambda}, V)$ (`eq:prefactor_collect_var`,
`supp.tex`). -/
def interfaceCylPrefactor (d : ℕ) (lam V η : ℝ) : ℝ :=
  interfaceSpectralDensityCoeff lam V η * (2 * Real.pi) ^ (-((d - 1 : ℕ) : ℝ)) *
    (2 * Real.pi ^ (((d : ℝ) - 2) / 2) / Real.Gamma (((d : ℝ) - 2) / 2))

/-- Definitional expansion of `interfaceCylPrefactor`. -/
theorem interfaceCylPrefactor_def (d : ℕ) (lam V η : ℝ) :
    interfaceCylPrefactor d lam V η = interfaceSpectralDensityCoeff lam V η *
      (2 * Real.pi) ^ (-((d - 1 : ℕ) : ℝ)) * (2 * Real.pi ^ (((d : ℝ) - 2) / 2) /
        Real.Gamma (((d : ℝ) - 2) / 2)) := by rfl

private lemma exists_rotation_to_last {m : ℕ} (hm : 1 ≤ m) (rTilde : EuclideanSpace ℝ (Fin m)) :
    ∃ R : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m),
      R rTilde = ‖rTilde‖ • EuclideanSpace.single ⟨m - 1, by omega⟩ (1 : ℝ) := by
  let v : EuclideanSpace ℝ (Fin m) := EuclideanSpace.single ⟨m - 1, by omega⟩ (1 : ℝ)
  by_cases hr : rTilde = 0; · exact ⟨LinearIsometryEquiv.refl ℝ _, by simp [hr]⟩
  · let u := ‖rTilde‖⁻¹ • rTilde; have hu : ‖u‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hr)]
    refine ⟨(ℝ ∙ (u - v))ᗮ.reflection, ?_⟩
    conv_lhs => rw [show rTilde = ‖rTilde‖ • u by simp [u, smul_smul, norm_ne_zero_iff.mpr hr]]
    rw [LinearIsometryEquiv.map_smul, Submodule.reflection_sub
      (hu.trans (EuclideanSpace.orthonormal_single.norm_eq_one _).symm)]

/-- **Spherical/cylindrical 2D reduction (`eq:cyl_int_redux`, `supp.tex:1369`)** for `3 ≤ d`. -/
theorem regularizedInterfaceCorrIntegral_spherical_eq (d : ℕ) (hd : 3 ≤ d) (lam V η β : ℝ)
    (hη : η < d) (hβ : 0 < β) (rTilde : EuclideanSpace ℝ (Fin (d - 1))) :
    regularizedInterfaceCorrIntegral lam V η β rTilde = interfaceCylPrefactor d lam V η *
      (∫ θ in (0 : ℝ)..Real.pi, (Real.sin θ ^ (d - 3) : ℝ) • ∫ k in Ioi (0 : ℝ), Complex.exp
        (Complex.I * ((k * Real.cos θ * ‖rTilde‖ : ℝ) : ℂ) - (β : ℂ) * (k : ℂ)) *
        ((k ^ ((d : ℝ) - 1 - η) : ℝ) : ℂ)).re := by
  let n := d - 3; have hm : 1 ≤ d - 1 := by omega
  let E2 := EuclideanSpace ℝ (Fin (n + 2)); let E1 := EuclideanSpace ℝ (Fin (n + 1))
  let C := interfaceSpectralDensityCoeff lam V η
  obtain ⟨R, hR⟩ := exists_rotation_to_last hm rTilde
  let eC : EuclideanSpace ℝ (Fin (d - 1)) ≃ₗᵢ[ℝ] E2 :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finCongr (by omega))
  let R2 := eC.symm.trans R.symm; let f2 : E2 → ℂ := fun k ↦ Complex.exp (Complex.I * ((k
    (Fin.last (n + 1)) * ‖rTilde‖ : ℝ) : ℂ)) * ((C * ‖k‖ ^ (1 - η) * Real.exp (-β * ‖k‖) : ℝ) :
    ℂ)
  let J (u : ℝ) : ℂ := ∫ k in Ioi (0 : ℝ), Complex.exp (Complex.I * ((k * u * ‖rTilde‖ : ℝ) : ℂ)
    - (β : ℂ) * (k : ℂ)) * ((k ^ ((d : ℝ) - 1 - η) : ℝ) : ℂ)
  have hin (k : E2) : inner ℝ (R2 k) rTilde = k (Fin.last (n + 1)) * ‖rTilde‖ := by
    dsimp only [R2, LinearIsometryEquiv.trans_apply]
    rw [← R.inner_map_map, R.apply_symm_apply, hR, real_inner_smul_right, ← eC.inner_map_map,
      eC.apply_symm_apply, show eC (EuclideanSpace.single ⟨(d - 1) - 1, by omega⟩ (1 : ℝ)) =
        EuclideanSpace.single (Fin.last (n + 1)) (1 : ℝ) by
          rw [EuclideanSpace.piLpCongrLeft_single]; congr 1; ext; simp [n]; omega,
      EuclideanSpace.inner_single_right]; simp [mul_comm]
  have hηm : η < ((d - 1 : ℕ) : ℝ) + 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]; linarith
  have hf2_int : Integrable f2 volume := ((R2.measurePreserving.integrable_comp_emb
    R2.toHomeomorph.measurableEmbedding).mpr (integrable_interface_fourier hm lam V η β hηm hβ
      rTilde)).congr (ae_of_all _ fun k ↦ by
      simp only [Function.comp_apply, interfaceSpectralDensity_apply, hin, R2.norm_map, f2, C])
  have hsp_int : Integrable (fun ω : Metric.sphere (0 : E2) 1 ↦ ∫ k in Ioi (0 : ℝ), k ^ (n + 1) •
      f2 (k • (ω : E2))) (volume : Measure E2).toSphere :=
    (TauCeti.integrable_and_integral_eq_integral_prod_toSphere
      f2 hf2_int).1.integral_prod_left.congr (ae_of_all _ fun ω ↦ by
        rw [show Module.finrank ℝ E2 - 1 = n + 1 by simp [E2]]
        exact TauCeti.integral_volumeIoiPow (n + 1) fun k ↦ f2 (k • ↑ω))
  have hn1 : ((n + 1 : ℕ) : ℝ) = (d : ℝ) - 2 := by
    dsimp [n]; rw [Nat.cast_add, Nat.cast_sub hd]; ring
  have hinner_s (s : ℝ) : (∫ ω₀ : Metric.sphere (0 : E1) 1, (∫ k in Ioi (0 : ℝ), k ^ (n + 1) •
      f2 (k • (MeasureTheory.sphereSlice ω₀ s : E2))) ∂(volume : Measure E1).toSphere) =
      ((volume : Measure E1).toSphere.real univ * C) • J (Real.sin s) := by
    have hconst (ω₀ : Metric.sphere (0 : E1) 1) : (∫ k in Ioi (0 : ℝ), k ^ (n + 1) • f2 (k •
        (MeasureTheory.sphereSlice ω₀ s : E2))) = (C : ℂ) * J (Real.sin s) := by
      dsimp only [J]; rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun k (hk : 0 < k) ↦ ?_
      have hnk : ‖k • (MeasureTheory.sphereSlice ω₀ s : E2)‖ = k := by
        rw [norm_smul, norm_eq_of_mem_sphere _, mul_one, Real.norm_of_nonneg hk.le]
      have hp : k ^ (n + 1) * k ^ (1 - η) = k ^ ((d : ℝ) - 1 - η) := by
        rw [← Real.rpow_natCast k (n + 1), ← Real.rpow_add hk, hn1]; congr 1; ring
      dsimp only [f2]; rw [PiLp.smul_apply, smul_eq_mul, MeasureTheory.sphereSlice_last, hnk,
        sub_eq_add_neg _ ((β : ℂ) * (k : ℂ)), Complex.exp_add, show -((β : ℂ) * (k : ℂ)) =
          ((-β * k : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_exp, Complex.real_smul, ← hp]
      push_cast; ring
    simp_rw [hconst, integral_const, Complex.real_smul]; rw [← mul_assoc, ← Complex.ofReal_mul]
  have hsub := intervalIntegral.integral_comp_sub_left (fun s : ℝ ↦ (Real.cos s ^ n : ℝ) •
    J (Real.sin s)) (Real.pi / 2) (a := 0) (b := Real.pi)
  rw [sub_zero, show Real.pi / 2 - Real.pi = -Real.pi / 2 by ring] at hsub
  simp_rw [Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub] at hsub
  rw [regularizedInterfaceCorrIntegral_def, ← R2.measurePreserving.integral_comp'
    (f := R2.toMeasurableEquiv), integral_congr_ae (g := f2) (ae_of_all _ fun k ↦ by
      simp [LinearIsometryEquiv.coe_toMeasurableEquiv, interfaceSpectralDensity_apply, hin,
        R2.norm_map, f2, C]), TauCeti.integral_eq_integral_toSphere_integral_Ioi f2 hf2_int,
    show Module.finrank ℝ E2 - 1 = n + 1 by simp [E2],
    MeasureTheory.integral_toSphere_fin_succ n hsp_int]
  simp_rw [hinner_s, smul_smul]
  rw [intervalIntegral.integral_congr fun s _ ↦ by rw [mul_comm (Real.cos s ^ n), ← smul_smul],
    intervalIntegral.integral_smul, Complex.real_smul, Complex.re_ofReal_mul, Measure.real,
    TauCeti.toSphere_volume_apply_univ, show Module.finrank ℝ E1 = n + 1 by simp [E1],
    ENNReal.toReal_ofReal (by positivity), hn1, show n = d - 3 from rfl, hsub,
    interfaceCylPrefactor_def]; ring

private lemma integrableOn_Ioo_one_sub_sq_cpow (d : ℕ) (hd : 3 ≤ d) {α : ℝ} (hα : 0 < α)
    {y : ℂ} (hy : -1 / 2 < y.im ∧ y.im < 1 / 2) :
    IntegrableOn (fun u : ℝ ↦ (((1 - u ^ 2) ^ (((d : ℝ) - 4) / 2) : ℝ) : ℂ) *
      ((1 - Complex.I * y * (u : ℂ)) ^ (-(α : ℂ)))) (Ioo (-1 : ℝ) 1) := by
  have hd2 : 0 < ((d : ℝ) - 2) / 2 := by linarith [show (3 : ℝ) ≤ d by exact_mod_cast hd]
  have hre : ∀ u ∈ Ioo (-1 : ℝ) 1, 1 / 2 < (1 - Complex.I * y * (u : ℂ)).re := fun u hu ↦ by
    simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, zero_sub]
    nlinarith [hu.1, hu.2, hy.1, hy.2]
  have hcont : ContinuousOn (fun u : ℝ ↦ (((1 - u ^ 2) ^ (((d : ℝ) - 4) / 2) : ℝ) : ℂ) *
      ((1 - Complex.I * y * (u : ℂ)) ^ (-(α : ℂ)))) (Ioo (-1 : ℝ) 1) :=
    (Complex.continuous_ofReal.continuousOn.comp (ContinuousOn.rpow_const (by fun_prop) fun u hu ↦
      Or.inl (by nlinarith [hu.1, hu.2])) (mapsTo_univ _ _)).mul (ContinuousOn.cpow (by fun_prop)
        continuousOn_const fun u hu ↦ Or.inl (by linarith [hre u hu]))
  refine ((TauCeti.integrableOn_Ioo_one_sub_sq_rpow hd2).const_mul ((1 / 2 : ℝ) ^ (-α))).mono'
    (hcont.aestronglyMeasurable measurableSet_Ioo) (ae_restrict_mem measurableSet_Ioo |>.mono
      fun u hu ↦ ?_)
  have h1u : 0 ≤ (1 - u ^ 2) ^ (((d : ℝ) - 4) / 2) :=
    Real.rpow_nonneg (by nlinarith [hu.1, hu.2]) _
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h1u, show (((d : ℝ) - 2) / 2 - 1 : ℝ) =
      ((d : ℝ) - 4) / 2 by ring, mul_comm, show -(α : ℂ) = ((-α : ℝ) : ℂ) by simp,
    Complex.norm_cpow_real]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos (by norm_num)
    ((hre u hu).le.trans (Complex.re_le_norm _)) (by linarith)) h1u

private lemma setIntegral_Ioo_neg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : ℝ → E) : (∫ u in Ioo (-1 : ℝ) 1, F (-u)) = ∫ u in Ioo (-1 : ℝ) 1, F u := by
  have hpre := (Measure.measurePreserving_neg volume).setIntegral_preimage_emb
    (MeasurableEquiv.neg ℝ).measurableEmbedding F (Ioo (-1 : ℝ) 1)
  rwa [show (Neg.neg ⁻¹' Ioo (-1 : ℝ) 1) = Ioo (-1 : ℝ) 1 by ext x; simp [and_comm]] at hpre

private lemma integral_Ioo_one_sub_sq_cpow_avg (d : ℕ) (hd : 3 ≤ d) {α : ℝ} (hα : 0 < α)
    {y : ℂ} (hy : -1 / 2 < y.im ∧ y.im < 1 / 2) :
    (∫ u in Ioo (-1 : ℝ) 1, (((1 - u ^ 2) ^ (((d : ℝ) - 4) / 2) : ℝ) : ℂ) *
      (((1 - Complex.I * y * (u : ℂ)) ^ (-(α : ℂ)) +
        (1 + Complex.I * y * (u : ℂ)) ^ (-(α : ℂ))) / 2)) =
      ∫ u in Ioo (-1 : ℝ) 1, (((1 - u ^ 2) ^ (((d : ℝ) - 4) / 2) : ℝ) : ℂ) *
        ((1 - Complex.I * y * (u : ℂ)) ^ (-(α : ℂ))) := by
  let F : ℝ → ℂ := fun u ↦ (((1 - u ^ 2) ^ (((d : ℝ) - 4) / 2) : ℝ) : ℂ) *
    ((1 - Complex.I * y * (u : ℂ)) ^ (-(α : ℂ)))
  have hF_int : IntegrableOn F (Ioo (-1 : ℝ) 1) := integrableOn_Ioo_one_sub_sq_cpow d hd hα hy
  have hneg_int : IntegrableOn (fun u ↦ F (-u)) (Ioo (-1 : ℝ) 1) := by
    have hpre := (Measure.measurePreserving_neg volume).integrableOn_comp_preimage
      (MeasurableEquiv.neg ℝ).measurableEmbedding (s := Ioo (-1 : ℝ) 1) (f := F)
    rw [show (Neg.neg ⁻¹' Ioo (-1 : ℝ) 1) = Ioo (-1 : ℝ) 1 by ext x; simp [and_comm]] at hpre
    exact hpre.mpr hF_int
  calc _ = ∫ u in Ioo (-1 : ℝ) 1, (F u + F (-u)) / 2 := setIntegral_congr_fun measurableSet_Ioo
        fun u _ ↦ by
          dsimp [F]; simp only [Complex.ofReal_neg, neg_sq, mul_neg, sub_neg_eq_add]; ring_nf
    _ = ((∫ u in Ioo (-1 : ℝ) 1, F u) + ∫ u in Ioo (-1 : ℝ) 1, F (-u)) / 2 := by
        rw [integral_div, integral_add hF_int hneg_int]
    _ = ∫ u in Ioo (-1 : ℝ) 1, F u := by rw [setIntegral_Ioo_neg]; ring

/-- **Laplace-evaluated `u ∈ (-1, 1)` Beta-weighted representation (`supp.tex:1369-1370`)** for
`3 ≤ d` (`y = ‖rTilde‖ / β`). -/
theorem regularizedInterfaceCorrIntegral_laplace_eq (d : ℕ) (hd : 3 ≤ d) (lam V η β : ℝ)
    (hη : η < d) (hβ : 0 < β) (rTilde : EuclideanSpace ℝ (Fin (d - 1))) :
    regularizedInterfaceCorrIntegral lam V η β rTilde = interfaceCylPrefactor d lam V η *
      Real.Gamma ((d : ℝ) - η) * β ^ (η - (d : ℝ)) * (∫ u in Ioo (-1 : ℝ) 1, (((1 - u ^ 2) ^
        (((d : ℝ) - 4) / 2) : ℝ) : ℂ) * (((1 - Complex.I * ((‖rTilde‖ / β : ℝ) : ℂ) * (u : ℂ)) ^
        (-(((d : ℝ) - η) : ℂ)) + (1 + Complex.I * ((‖rTilde‖ / β : ℝ) : ℂ) * (u : ℂ)) ^
        (-(((d : ℝ) - η) : ℂ))) / 2)).re := by
  have hα : 0 < (d : ℝ) - η := by linarith
  let y : ℝ := ‖rTilde‖ / β
  have hcos_img : Real.cos '' Ioo 0 Real.pi = Ioo (-1 : ℝ) 1 := by
    ext u; refine ⟨?_, fun hu ↦ ⟨Real.arccos u, ⟨Real.arccos_pos.mpr hu.2,
      Real.arccos_lt_pi.mpr hu.1⟩, Real.cos_arccos hu.1.le hu.2.le⟩⟩
    rintro ⟨θ, hθ, rfl⟩
    refine ⟨?_, ?_⟩
    · simpa [Real.cos_pi] using Real.strictAntiOn_cos (Ioo_subset_Icc_self hθ)
        ⟨by linarith [Real.pi_pos], le_rfl⟩ hθ.2
    · simpa [Real.cos_zero] using Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
        (Ioo_subset_Icc_self hθ) hθ.1
  have hinner (θ : ℝ) : (Real.sin θ ^ (d - 3) : ℝ) • (∫ k in Ioi (0 : ℝ), Complex.exp (Complex.I *
      ((k * Real.cos θ * ‖rTilde‖ : ℝ) : ℂ) - (β : ℂ) * (k : ℂ)) * ((k ^ ((d : ℝ) - 1 - η) :
      ℝ) : ℂ)) = ((Real.Gamma ((d : ℝ) - η) * β ^ (η - (d : ℝ)) : ℝ) : ℂ) * ((Real.sin θ ^
      (d - 3) : ℝ) • ((1 - Complex.I * (y : ℂ) * (Real.cos θ : ℂ)) ^ (-(((d : ℝ) - η : ℝ) :
      ℂ)))) := by
    have harg := laplace_shifted_rpow hα hβ (y := Real.cos θ * ‖rTilde‖)
    simp_rw [mul_assoc _ (Real.cos θ), sub_right_comm (d : ℝ) 1 η]
    rw [harg, show (-((d : ℝ) - η)) = η - d by ring, show ((Real.cos θ * ‖rTilde‖ / β : ℝ) : ℂ) =
      (y : ℂ) * (Real.cos θ : ℂ) by dsimp [y]; push_cast; ring, ← mul_assoc Complex.I,
      Complex.ofReal_mul, Complex.ofReal_sub, Complex.real_smul, Complex.real_smul]; ring
  have htheta : (∫ θ in (0 : ℝ)..Real.pi, (Real.sin θ ^ (d - 3) : ℝ) • ((1 - Complex.I * (y : ℂ) *
      (Real.cos θ : ℂ)) ^ (-(((d : ℝ) - η : ℝ) : ℂ)))) = ∫ u in Ioo (-1 : ℝ) 1, (((1 - u ^ 2) ^
        (((d : ℝ) - 4) / 2) : ℝ) : ℂ) * ((1 - Complex.I * (y : ℂ) * (u : ℂ)) ^ (-(((d : ℝ) - η :
        ℝ) : ℂ))) := by
    rw [intervalIntegral.integral_of_le Real.pi_pos.le, integral_Ioc_eq_integral_Ioo, ← hcos_img,
      integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
        (fun θ _ ↦ (Real.hasDerivAt_cos θ).hasDerivWithinAt)
        (Real.strictAntiOn_cos.injOn.mono Ioo_subset_Icc_self)]
    refine setIntegral_congr_fun measurableSet_Ioo fun θ hθ ↦ ?_
    have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
    rw [abs_neg, abs_of_pos hsin, Complex.real_smul, Complex.real_smul, ← mul_assoc,
      ← Complex.ofReal_mul]; congr 2
    rw [show 1 - Real.cos θ ^ 2 = Real.sin θ ^ 2 by linarith [Real.sin_sq_add_cos_sq θ],
      ← Real.rpow_natCast (Real.sin θ) 2, ← Real.rpow_mul hsin.le, Nat.cast_ofNat,
      show (2 : ℝ) * (((d : ℝ) - 4) / 2) = (d : ℝ) - 4 by ring]
    conv_rhs => lhs; rw [← Real.rpow_one (Real.sin θ)]
    rw [← Real.rpow_add hsin, show (1 : ℝ) + ((d : ℝ) - 4) = ((d - 3 : ℕ) : ℝ) by
      rw [Nat.cast_sub hd]; ring, Real.rpow_natCast]
  rw [regularizedInterfaceCorrIntegral_spherical_eq d hd lam V η β hη hβ rTilde]
  simp_rw [hinner, intervalIntegral.integral_const_mul]; rw [htheta,
    ← integral_Ioo_one_sub_sq_cpow_avg d hd hα (y := (y : ℂ)) (by simp; norm_num),
    Complex.re_ofReal_mul]; simp only [Complex.ofReal_sub, Complex.ofReal_natCast]; ring

end AppendixC2Reduction

end Papers.arxiv_2109_05288

end
