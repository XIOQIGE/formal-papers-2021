module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takehiro Kono, Masahiro Yukawa, Tomasz
   Piotrowski, "Relaxed Zero-Forcing Beamformer under Temporally-Correlated Interference",
   arXiv:2109.05342 (v1), https://arxiv.org/abs/2109.05342. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Papers.arxiv_2109_05342.Beamformers

import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Probability-Space Realization and Intended-Domain Witnesses

Constructive Rademacher probability-space realizations of `CorrelatedSignalModel` for general
single-interference parameters over `ℝ` and `ℂ`, together with concrete non-degenerate
intended-domain witnesses establishing joint satisfiability of the standing model, covariance, and
leakage hypotheses in Kono, Yukawa, and Piotrowski, *Relaxed Zero-Forcing Beamformer under
Temporally-Correlated Interference* (`arXiv:2109.05342v1`), Sections 2--4.

## Main declarations

- `uniformBoolPMF`, `boolMeasureSpace`: canonical uniform probability space on `Fin M → Bool`.
- `exists_correlatedSignalModel_two`: constructive probability-space realization of a
  single-interference `CorrelatedSignalModel` for arbitrary unit steering vectors `h₀, h₁`,
  positive powers `σ₀Sq, σ₁Sq, σnSq > 0`, and cross-correlation `c₁` with `‖c₁‖ ^ 2 ≤ σ₀Sq * σ₁Sq`.
- `exists_correlatedSignalModel_finTwo_real`, `exists_correlatedSignalModel_finTwo_complex`:
  concrete non-degenerate real and complex witnesses jointly satisfying `CorrelatedSignalModel`,
  `HasNonzeroCorr`, `(signalCovMatrix m).PosDef`, `(distortionlessMseMatrix ...).PosDef`, and
  `0 < epsMvdr ...`.

## Source correspondence

Anchored to `yukawa_correctionSept11.tex`:
- Section 2, Assumption 1 and Section 4.2--4.3: `exists_correlatedSignalModel_two`,
  `exists_correlatedSignalModel_finTwo_real`, `exists_correlatedSignalModel_finTwo_complex`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped InnerProductSpace Matrix ComplexOrder ENNReal

namespace Papers.arxiv_2109_05342

section RealizationAndWitnesses

/-- Uniform probability mass function on `Fin M → Bool`. -/
noncomputable def uniformBoolPMF (M : ℕ) : PMF (Fin M → Bool) :=
  ⟨fun _ : Fin M → Bool => (Fintype.card (Fin M → Bool) : ℝ≥0∞)⁻¹, by
    convert hasSum_fintype (fun _ : Fin M → Bool => (Fintype.card (Fin M → Bool) : ℝ≥0∞)⁻¹)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
        (ENNReal.natCast_ne_top _)]⟩

/-- Canonical finite probability `MeasureSpace` induced by `uniformBoolPMF M`. -/
@[instance_reducible]
noncomputable def boolMeasureSpace (M : ℕ) : MeasureSpace (Fin M → Bool) :=
  ⟨(uniformBoolPMF M).toMeasure⟩

attribute [local instance] boolMeasureSpace

private noncomputable def radSign (𝕜 : Type*) [RCLike 𝕜] {M : ℕ} (a : Fin M)
    (ω : Fin M → Bool) : 𝕜 :=
  if ω a then 1 else -1

private lemma radSign_mul_self {𝕜 : Type*} [RCLike 𝕜] {M : ℕ} (a : Fin M)
    (ω : Fin M → Bool) :
    radSign 𝕜 a ω * radSign 𝕜 a ω = 1 := by
  unfold radSign; cases ω a <;> simp

private lemma radSign_conj {𝕜 : Type*} [RCLike 𝕜] {M : ℕ} (a : Fin M)
    (ω : Fin M → Bool) :
    star (radSign 𝕜 a ω) = radSign 𝕜 a ω := by
  unfold radSign; cases ω a <;> simp

private lemma starRingEnd_ofReal_mul_radSign {𝕜 : Type*} [RCLike 𝕜] {M : ℕ} (r : ℝ)
    (a : Fin M) (ω : Fin M → Bool) :
    starRingEnd 𝕜 ((r : 𝕜) * radSign 𝕜 a ω) = (r : 𝕜) * radSign 𝕜 a ω := by
  rw [map_mul, RCLike.conj_ofReal, starRingEnd_apply, radSign_conj]

private def flipBitEquiv {M : ℕ} (a : Fin M) : (Fin M → Bool) ≃ (Fin M → Bool) where
  toFun ω := Function.update ω a (!ω a)
  invFun ω := Function.update ω a (!ω a)
  left_inv ω := by
    ext i; by_cases hi : i = a <;> simp [hi]
  right_inv ω := by
    ext i; by_cases hi : i = a <;> simp [hi]

private lemma sum_radSign_eq_zero {𝕜 : Type*} [RCLike 𝕜] {M : ℕ} (a : Fin M) :
    ∑ ω : Fin M → Bool, radSign 𝕜 a ω = 0 := by
  have hsum_eq : ∑ ω : Fin M → Bool, radSign 𝕜 a (flipBitEquiv a ω) =
      ∑ ω : Fin M → Bool, radSign 𝕜 a ω :=
    Fintype.sum_equiv (flipBitEquiv a) _ _ (fun _ => rfl)
  have hflip : ∀ ω : Fin M → Bool, radSign 𝕜 a (flipBitEquiv a ω) = -radSign 𝕜 a ω := fun ω => by
    simp [flipBitEquiv, radSign]; cases ω a <;> simp
  have hneg : ∑ ω : Fin M → Bool, radSign 𝕜 a ω = -∑ ω : Fin M → Bool, radSign 𝕜 a ω := by
    calc
      ∑ ω : Fin M → Bool, radSign 𝕜 a ω
        = ∑ ω : Fin M → Bool, radSign 𝕜 a (flipBitEquiv a ω) := hsum_eq.symm
      _ = ∑ ω : Fin M → Bool, -radSign 𝕜 a ω := Finset.sum_congr rfl fun ω _ => hflip ω
      _ = -∑ ω : Fin M → Bool, radSign 𝕜 a ω :=
            Finset.sum_neg_distrib (f := fun ω : Fin M → Bool => radSign 𝕜 a ω)
  have htwo : (2 : 𝕜) * ∑ ω : Fin M → Bool, radSign 𝕜 a ω = 0 := by
    rw [two_mul]; exact add_eq_zero_iff_eq_neg.mpr hneg
  exact (mul_eq_zero.mp htwo).resolve_left two_ne_zero

private lemma sum_radSign_mul_eq_zero {𝕜 : Type*} [RCLike 𝕜] {M : ℕ} {a b : Fin M}
    (hab : a ≠ b) :
    ∑ ω : Fin M → Bool, radSign 𝕜 a ω * radSign 𝕜 b ω = 0 := by
  have hsum_eq :
      ∑ ω : Fin M → Bool, radSign 𝕜 a (flipBitEquiv a ω) * radSign 𝕜 b (flipBitEquiv a ω) =
        ∑ ω : Fin M → Bool, radSign 𝕜 a ω * radSign 𝕜 b ω :=
    Fintype.sum_equiv (flipBitEquiv a) _ _ (fun _ => rfl)
  have hflip : ∀ ω : Fin M → Bool,
      radSign 𝕜 a (flipBitEquiv a ω) * radSign 𝕜 b (flipBitEquiv a ω) =
        -(radSign 𝕜 a ω * radSign 𝕜 b ω) := fun ω => by
    simp only [flipBitEquiv, Equiv.coe_fn_mk, radSign, Function.update_self,
      Function.update_of_ne hab.symm]
    cases ω a <;> cases ω b <;> simp
  have hneg : ∑ ω : Fin M → Bool, radSign 𝕜 a ω * radSign 𝕜 b ω =
      -∑ ω : Fin M → Bool, radSign 𝕜 a ω * radSign 𝕜 b ω := by
    calc
      ∑ ω : Fin M → Bool, radSign 𝕜 a ω * radSign 𝕜 b ω
        = ∑ ω : Fin M → Bool, radSign 𝕜 a (flipBitEquiv a ω) * radSign 𝕜 b (flipBitEquiv a ω) :=
            hsum_eq.symm
      _ = ∑ ω : Fin M → Bool, -(radSign 𝕜 a ω * radSign 𝕜 b ω) :=
            Finset.sum_congr rfl fun ω _ => hflip ω
      _ = -∑ ω : Fin M → Bool, radSign 𝕜 a ω * radSign 𝕜 b ω :=
            Finset.sum_neg_distrib (f := fun ω : Fin M → Bool => radSign 𝕜 a ω * radSign 𝕜 b ω)
  have htwo : (2 : 𝕜) * ∑ ω : Fin M → Bool, radSign 𝕜 a ω * radSign 𝕜 b ω = 0 := by
    rw [two_mul]; exact add_eq_zero_iff_eq_neg.mpr hneg
  exact (mul_eq_zero.mp htwo).resolve_left two_ne_zero

private lemma integral_uniform_eq_inv_card_smul {M : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : (Fin M → Bool) → E) :
    ∫ ω : Fin M → Bool, f ω ∂ℙ =
      ((Fintype.card (Fin M → Bool) : ℝ)⁻¹) • ∑ ω : Fin M → Bool, f ω := by
  change (uniformBoolPMF M).toMeasure[f] = _
  rw [PMF.integral_eq_sum (uniformBoolPMF M) f]
  have hp : ∀ ω : Fin M → Bool,
      ((uniformBoolPMF M ω).toReal) = (Fintype.card (Fin M → Bool) : ℝ)⁻¹ := fun _ => by
    change ((Fintype.card (Fin M → Bool) : ℝ≥0∞)⁻¹).toReal = _
    simp [ENNReal.toReal_inv]
  simp_rw [hp, ← Finset.smul_sum]

private lemma memLp_of_fintype_uniform {M : ℕ} {E : Type*} [NormedAddCommGroup E]
    (f : (Fin M → Bool) → E) :
    MemLp f 2 (ℙ : Measure (Fin M → Bool)) := by
  have hprob : IsProbabilityMeasure (ℙ : Measure (Fin M → Bool)) :=
    PMF.toMeasure.isProbabilityMeasure (uniformBoolPMF M)
  have hf_eq : f = fun ω => ∑ x : Fin M → Bool, Set.indicator {x} (fun _ => f x) ω := by
    ext ω
    simp [Set.indicator_apply]
  have haes : AEStronglyMeasurable f (ℙ : Measure (Fin M → Bool)) := by
    rw [hf_eq]
    exact Finset.aestronglyMeasurable_fun_sum Finset.univ fun x _ =>
      aestronglyMeasurable_const.indicator (measurableSet_singleton x)
  let C : ℝ := Finset.sup' Finset.univ Finset.univ_nonempty (fun ω => ‖f ω‖)
  refine MemLp.of_bound haes C ?_
  exact ae_of_all _ fun ω => Finset.le_sup' (fun ω => ‖f ω‖) (Finset.mem_univ ω)

/-- Constructive probability-space realization of a single-interference `CorrelatedSignalModel`
over `Ω = Fin (2 + 2 * N) → Bool` with `boolMeasureSpace (2 + 2 * N)` for arbitrary unit vectors
`h₀, h₁`, positive powers `σ₀Sq, σ₁Sq, σnSq > 0`, and cross-correlation `c₁` satisfying
`‖c₁‖ ^ 2 ≤ σ₀Sq * σ₁Sq` (over both `ℝ` and `ℂ`). -/
theorem exists_correlatedSignalModel_two (𝕜 : Type*) [RCLike 𝕜] {N : ℕ}
    (h₀ h₁ : EuclideanSpace 𝕜 (Fin N)) (hh₀ : ‖h₀‖ = 1) (hh₁ : ‖h₁‖ = 1)
    {σ₀Sq σ₁Sq σnSq : ℝ} (hσ₀ : 0 < σ₀Sq) (_hσ₁ : 0 < σ₁Sq) (hσn : 0 < σnSq)
    (c₁ : 𝕜) (hc₁ : ‖c₁‖ ^ 2 ≤ σ₀Sq * σ₁Sq) :
    ∃ m : CorrelatedSignalModel 𝕜 (Fin (2 + 2 * N) → Bool) N 1,
      IsProbabilityMeasure (ℙ : Measure (Fin (2 + 2 * N) → Bool)) ∧
      m.h₀ = h₀ ∧ m.hI 0 = h₁ ∧ m.σ₀Sq = σ₀Sq ∧ m.σnSq = σnSq ∧
      m.c 0 = c₁ ∧ m.C_I = Matrix.of ![![(σ₁Sq : 𝕜)]] := by
  let Ω := Fin (2 + 2 * N) → Bool
  have hprob : IsProbabilityMeasure (ℙ : Measure Ω) :=
    PMF.toMeasure.isProbabilityMeasure _
  let i₀ : Fin (2 + 2 * N) := ⟨0, by omega⟩
  let i₁ : Fin (2 + 2 * N) := ⟨1, by omega⟩
  let inoise : Fin N → Fin (2 + 2 * N) := fun i => ⟨2 + 2 * i.val, by omega⟩
  have hi₀₁ : i₀ ≠ i₁ := by
    intro h; have hv := congrArg Fin.val h; dsimp [i₀, i₁] at hv; omega
  have hi₀n : ∀ i : Fin N, i₀ ≠ inoise i := fun i h => by
    have hv := congrArg Fin.val h; dsimp [i₀, inoise] at hv; omega
  have hi₁n : ∀ i : Fin N, i₁ ≠ inoise i := fun i h => by
    have hv := congrArg Fin.val h; dsimp [i₁, inoise] at hv; omega
  have hinj : Function.Injective inoise := fun i i' h => by
    have hv := congrArg Fin.val h; dsimp [inoise] at hv; exact Fin.ext (by omega)
  let r₀ : ℝ := Real.sqrt σ₀Sq
  let rn : ℝ := Real.sqrt σnSq
  let α : 𝕜 := c₁ / (r₀ : 𝕜)
  have hr₀_pos : 0 < r₀ := Real.sqrt_pos.mpr hσ₀
  have hr₀K : (r₀ : 𝕜) ≠ 0 := by exact_mod_cast hr₀_pos.ne'
  have hα_sq : ‖α‖ ^ 2 ≤ σ₁Sq := by
    rw [norm_div, RCLike.norm_ofReal, abs_of_pos hr₀_pos, div_pow, Real.sq_sqrt hσ₀.le,
      div_le_iff₀ hσ₀]
    simpa only [mul_comm] using hc₁
  let β : ℝ := Real.sqrt (σ₁Sq - ‖α‖ ^ 2)
  have hβ_sq : β ^ 2 = σ₁Sq - ‖α‖ ^ 2 := Real.sq_sqrt (sub_nonneg.mpr hα_sq)
  let s₀Fn : ℕ → Ω → 𝕜 := fun _ ω => (r₀ : 𝕜) * radSign 𝕜 i₀ ω
  let sIFn : Fin 1 → ℕ → Ω → 𝕜 := fun _ _ ω => α * radSign 𝕜 i₀ ω + (β : 𝕜) * radSign 𝕜 i₁ ω
  let noiseFn : ℕ → Ω → EuclideanSpace 𝕜 (Fin N) :=
    fun _ ω => WithLp.toLp 2 fun i => (rn : 𝕜) * radSign 𝕜 (inoise i) ω
  have hint_rad : ∀ a : Fin (2 + 2 * N), ∫ ω : Ω, radSign 𝕜 a ω ∂ℙ = 0 := fun a => by
    rw [integral_uniform_eq_inv_card_smul, sum_radSign_eq_zero, smul_zero]
  have hint_rad_mul : ∀ {a b : Fin (2 + 2 * N)}, a ≠ b →
      ∫ ω : Ω, radSign 𝕜 a ω * radSign 𝕜 b ω ∂ℙ = 0 := fun {a b} hab => by
    rw [integral_uniform_eq_inv_card_smul, sum_radSign_mul_eq_zero hab, smul_zero]
  have hint_const : ∀ x : 𝕜, ∫ _ : Ω, x ∂ℙ = x := fun x => by
    simp [integral_const]
  refine ⟨{
    h₀ := h₀
    h₀_norm := hh₀
    hI := fun _ => h₁
    hI_norm := fun _ => hh₁
    s₀ := s₀Fn
    sI := sIFn
    noise := noiseFn
    σ₀Sq := σ₀Sq
    σ₀Sq_pos := hσ₀
    σnSq := σnSq
    σnSq_pos := hσn
    c := fun _ => c₁
    C_I := Matrix.of ![![(σ₁Sq : 𝕜)]]
    s₀_memLp := fun _ => memLp_of_fintype_uniform _
    sI_memLp := fun _ _ => memLp_of_fintype_uniform _
    noise_memLp := fun _ => memLp_of_fintype_uniform _
    s₀_mean := fun _ => by
      simp only [s₀Fn, integral_const_mul]
      exact mul_eq_zero.mpr (Or.inr (hint_rad i₀))
    sI_mean := fun _ _ => by
      simp only [sIFn]
      rw [integral_add ((memLp_of_fintype_uniform _).integrable one_le_two)
        ((memLp_of_fintype_uniform _).integrable one_le_two),
        integral_const_mul, integral_const_mul, hint_rad i₀, hint_rad i₁, mul_zero, mul_zero,
        add_zero]
    noise_mean := fun _ => by
      rw [integral_uniform_eq_inv_card_smul]
      have hsum : ∑ ω : Ω, noiseFn 0 ω = 0 := by
        ext i
        have hcomp : (WithLp.linearEquiv 2 𝕜 (Fin N → 𝕜)) (∑ ω : Ω, noiseFn 0 ω) i =
            ∑ ω : Ω, (WithLp.linearEquiv 2 𝕜 (Fin N → 𝕜)) (noiseFn 0 ω) i := by
          rw [map_sum, Finset.sum_apply]
        change (WithLp.linearEquiv 2 𝕜 (Fin N → 𝕜)) (∑ ω : Ω, noiseFn 0 ω) i = 0
        rw [hcomp]
        change ∑ ω : Ω, (rn : 𝕜) * radSign 𝕜 (inoise i) ω = 0
        rw [← Finset.mul_sum, sum_radSign_eq_zero (𝕜 := 𝕜) (inoise i), mul_zero]
      rw [hsum, smul_zero]
    s₀_secondMoment := fun _ => by
      have hpt : (fun ω => star (s₀Fn 0 ω) * s₀Fn 0 ω) = fun _ => (σ₀Sq : 𝕜) := by
        ext ω
        dsimp only [s₀Fn]
        rw [← starRingEnd_apply, starRingEnd_ofReal_mul_radSign,
          show (r₀ : 𝕜) * radSign 𝕜 i₀ ω * ((r₀ : 𝕜) * radSign 𝕜 i₀ ω) =
            ((r₀ * r₀ : ℝ) : 𝕜) * (radSign 𝕜 i₀ ω * radSign 𝕜 i₀ ω) from by push_cast; ring,
          radSign_mul_self, mul_one, Real.mul_self_sqrt hσ₀.le]
      rw [hpt, hint_const]
    s₀_sI_corr := fun j _ => by
      fin_cases j
      have hpt : (fun ω => star (s₀Fn 0 ω) * sIFn 0 0 ω) =
          fun ω => c₁ + ((r₀ * β : ℝ) : 𝕜) * (radSign 𝕜 i₀ ω * radSign 𝕜 i₁ ω) := by
        ext ω
        dsimp only [s₀Fn, sIFn]
        rw [← starRingEnd_apply, starRingEnd_ofReal_mul_radSign,
          show (r₀ : 𝕜) * radSign 𝕜 i₀ ω * (α * radSign 𝕜 i₀ ω + (β : 𝕜) * radSign 𝕜 i₁ ω) =
            ((r₀ : 𝕜) * α) * (radSign 𝕜 i₀ ω * radSign 𝕜 i₀ ω) +
              ((r₀ * β : ℝ) : 𝕜) * (radSign 𝕜 i₀ ω * radSign 𝕜 i₁ ω) from by push_cast; ring,
          radSign_mul_self, mul_one, mul_div_cancel₀ c₁ hr₀K]
      rw [hpt, integral_add ((memLp_of_fintype_uniform _).integrable one_le_two)
        ((memLp_of_fintype_uniform _).integrable one_le_two),
        hint_const, integral_const_mul, hint_rad_mul hi₀₁, mul_zero, add_zero]
    sI_corr := fun l j _ => by
      fin_cases l; fin_cases j
      have hpt : (fun ω => star (sIFn 0 0 ω) * sIFn 0 0 ω) =
          fun ω => (σ₁Sq : 𝕜) +
            ((star α * (β : 𝕜) + α * (β : 𝕜)) * (radSign 𝕜 i₀ ω * radSign 𝕜 i₁ ω)) := by
        ext ω
        dsimp only [sIFn]
        rw [← starRingEnd_apply, map_add, map_mul, starRingEnd_apply, starRingEnd_apply,
          radSign_conj, starRingEnd_ofReal_mul_radSign]
        calc
          (star α * radSign 𝕜 i₀ ω + (β : 𝕜) * radSign 𝕜 i₁ ω) *
              (α * radSign 𝕜 i₀ ω + (β : 𝕜) * radSign 𝕜 i₁ ω)
            = (star α * α) * (radSign 𝕜 i₀ ω * radSign 𝕜 i₀ ω) +
                ((β * β : ℝ) : 𝕜) * (radSign 𝕜 i₁ ω * radSign 𝕜 i₁ ω) +
                (star α * (β : 𝕜) + α * (β : 𝕜)) * (radSign 𝕜 i₀ ω * radSign 𝕜 i₁ ω) := by
              push_cast; ring
          _ = (((‖α‖ ^ 2 + β ^ 2 : ℝ) : 𝕜)) +
                (star α * (β : 𝕜) + α * (β : 𝕜)) * (radSign 𝕜 i₀ ω * radSign 𝕜 i₁ ω) := by
              rw [radSign_mul_self, radSign_mul_self, mul_one, mul_one,
                star_mul_self_eq_ofReal_norm_sq, sq]
              push_cast; ring
          _ = (σ₁Sq : 𝕜) +
                (star α * (β : 𝕜) + α * (β : 𝕜)) * (radSign 𝕜 i₀ ω * radSign 𝕜 i₁ ω) := by
              rw [hβ_sq, add_sub_cancel]
      rw [hpt, integral_add ((memLp_of_fintype_uniform _).integrable one_le_two)
        ((memLp_of_fintype_uniform _).integrable one_le_two),
        hint_const, integral_const_mul, hint_rad_mul hi₀₁, mul_zero, add_zero]
      simp
    s₀_noise_uncorr := fun _ i => by
      have hpt : (fun ω => star (s₀Fn 0 ω) * (noiseFn 0 ω) i) =
          fun ω => ((r₀ * rn : ℝ) : 𝕜) * (radSign 𝕜 i₀ ω * radSign 𝕜 (inoise i) ω) := by
        ext ω
        dsimp only [s₀Fn, noiseFn]
        rw [← starRingEnd_apply, starRingEnd_ofReal_mul_radSign]
        push_cast; ring
      rw [hpt, integral_const_mul, hint_rad_mul (hi₀n i), mul_zero]
    sI_noise_uncorr := fun j _ i => by
      fin_cases j
      have hpt : (fun ω => star (sIFn 0 0 ω) * (noiseFn 0 ω) i) =
          fun ω => (star α * (rn : 𝕜)) * (radSign 𝕜 i₀ ω * radSign 𝕜 (inoise i) ω) +
            ((β * rn : ℝ) : 𝕜) * (radSign 𝕜 i₁ ω * radSign 𝕜 (inoise i) ω) := by
        ext ω
        dsimp only [sIFn, noiseFn]
        rw [← starRingEnd_apply, map_add, map_mul, starRingEnd_apply, starRingEnd_apply,
          radSign_conj, starRingEnd_ofReal_mul_radSign]
        push_cast; ring
      rw [hpt, integral_add ((memLp_of_fintype_uniform _).integrable one_le_two)
        ((memLp_of_fintype_uniform _).integrable one_le_two),
        integral_const_mul, integral_const_mul, hint_rad_mul (hi₀n i), hint_rad_mul (hi₁n i),
        mul_zero, mul_zero, add_zero]
    noise_cov := fun _ i i' => by
      by_cases hii : i = i'
      · subst hii
        have hpt : (fun ω => (noiseFn 0 ω) i * star ((noiseFn 0 ω) i)) =
            fun _ => (σnSq : 𝕜) := by
          ext ω
          dsimp only [noiseFn]
          rw [← starRingEnd_apply, starRingEnd_ofReal_mul_radSign,
            show (rn : 𝕜) * radSign 𝕜 (inoise i) ω * ((rn : 𝕜) * radSign 𝕜 (inoise i) ω) =
              ((rn * rn : ℝ) : 𝕜) * (radSign 𝕜 (inoise i) ω * radSign 𝕜 (inoise i) ω) from by
                push_cast; ring, radSign_mul_self, mul_one, Real.mul_self_sqrt hσn.le]
        rw [hpt, hint_const]
        simp
      · have hpt : (fun ω => (noiseFn 0 ω) i * star ((noiseFn 0 ω) i')) =
            fun ω => (σnSq : 𝕜) * (radSign 𝕜 (inoise i) ω * radSign 𝕜 (inoise i') ω) := by
          ext ω
          dsimp only [noiseFn]
          rw [← starRingEnd_apply, starRingEnd_ofReal_mul_radSign,
            show (rn : 𝕜) * radSign 𝕜 (inoise i) ω * ((rn : 𝕜) * radSign 𝕜 (inoise i') ω) =
              ((rn * rn : ℝ) : 𝕜) * (radSign 𝕜 (inoise i) ω * radSign 𝕜 (inoise i') ω) from by
                push_cast; ring, Real.mul_self_sqrt hσn.le]
        rw [hpt, integral_const_mul, hint_rad_mul (fun h => hii (hinj h)), mul_zero]
        simp [hii]
  }, hprob, rfl, rfl, rfl, rfl, rfl, rfl⟩

private lemma epsMvdr_pos_of_finTwo {𝕜 : Type*} [RCLike 𝕜] {R : Matrix (Fin 2) (Fin 2) 𝕜}
    (hR : R.PosDef) {h₀ h₁ : EuclideanSpace 𝕜 (Fin 2)} (hh₀_zero : h₀ 0 = 0)
    (hh₀_one : h₀ 1 = 1) (hh₁_one : h₁ 1 ≠ 0)
    (hdet : R 0 0 * star (h₁ 1) - R 0 1 * star (h₁ 0) ≠ 0) :
    0 < epsMvdr R h₀ (interferenceMatrix (fun _ : Fin 1 => h₁)) := by
  rw [epsMvdr_def]
  refine lt_of_le_of_ne (sq_nonneg _) (Ne.symm fun hsq => ?_)
  have hvec : (interferenceMatrix (fun _ : Fin 1 => h₁))ᴴ *ᵥ
      (mvdrBeamformer R h₀).ofLp = 0 := by
    simpa using WithLp.ofLp_injective 2 (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
  have hh₀_ne : h₀ ≠ 0 := fun h => by
    have h1 := congrArg (fun v : EuclideanSpace 𝕜 (Fin 2) => v 1) h
    rw [hh₀_one, PiLp.zero_apply] at h1
    exact one_ne_zero h1
  set d := ⟪h₀, R⁻¹.toEuclideanLin h₀⟫_𝕜
  have hd_ne : d ≠ 0 := posDef_inner_inv_ne_zero hR hh₀_ne
  set u := R⁻¹.toEuclideanLin h₀
  have hRu : R *ᵥ u.ofLp = h₀.ofLp := by
    change R *ᵥ (R⁻¹ *ᵥ h₀.ofLp) = h₀.ofLp
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv R hR.det_pos.ne'.isUnit, Matrix.one_mulVec]
  have hHu : star (h₁ 0) * u 0 + star (h₁ 1) * u 1 = 0 := by
    have h0 := congrFun hvec 0
    rw [mvdrBeamformer_def] at h0
    change ((interferenceMatrix (fun _ : Fin 1 => h₁))ᴴ *ᵥ (d⁻¹ • u.ofLp)) 0 = 0 at h0
    rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, mul_eq_zero, inv_eq_zero,
      or_iff_right hd_ne] at h0
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h0
  have hRu0 : R 0 0 * u 0 + R 0 1 * u 1 = 0 := by
    have h0 := congrFun hRu 0
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hh₀_zero] using h0
  have hu0 : u 0 = 0 := by
    have hcomb : (R 0 0 * star (h₁ 1) - R 0 1 * star (h₁ 0)) * u 0 = 0 := by
      linear_combination star (h₁ 1) * hRu0 - R 0 1 * hHu
    exact (mul_eq_zero.mp hcomb).resolve_left hdet
  have hu1 : u 1 = 0 := by
    rw [hu0, mul_zero, zero_add, mul_eq_zero, star_eq_zero] at hHu
    exact hHu.resolve_left hh₁_one
  have hRu1 := congrFun hRu 1
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hu0, hu1, mul_zero, add_zero,
    hh₀_one] at hRu1
  exact zero_ne_one hRu1

/-- Concrete two-antenna real intended-domain witness with `h₀ = [0, 1]ᵀ`,
`h₁ = [√3 / 2, 1 / 2]ᵀ`, `σ₀² = σ₁² = σₙ² = 1`, and `c₁ = -1 / 5`, establishing joint
satisfiability of `CorrelatedSignalModel`, `HasNonzeroCorr`, positive definiteness of
`signalCovMatrix` and `distortionlessMseMatrix`, and positive MVDR interference leakage. -/
theorem exists_correlatedSignalModel_finTwo_real :
    Nontrivial (Fin 2) ∧
      let h₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
      let h₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![Real.sqrt 3 / 2, 1 / 2]
      ∃ m : CorrelatedSignalModel ℝ (Fin (2 + 2 * 2) → Bool) 2 1,
        IsProbabilityMeasure (ℙ : Measure (Fin (2 + 2 * 2) → Bool)) ∧
        m.h₀ = h₀ ∧ m.hI 0 = h₁ ∧ m.HasNonzeroCorr ∧
        (signalCovMatrix m).PosDef ∧
        (distortionlessMseMatrix m.σnSq m.hI m.C_I).PosDef ∧
        0 < epsMvdr (signalCovMatrix m) m.h₀ (interferenceMatrix m.hI) := by
  refine ⟨⟨0, 1, by decide⟩, ?_⟩
  let h₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  let h₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![Real.sqrt 3 / 2, 1 / 2]
  have hh₀ : ‖h₀‖ = 1 := by
    have hsq : ‖h₀‖ ^ 2 = 1 := by rw [PiLp.norm_sq_eq_of_L2]; simp [h₀]
    nlinarith [norm_nonneg h₀]
  have hh₁ : ‖h₁‖ = 1 := by
    have hsq : ‖h₁‖ ^ 2 = 1 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
      simp only [h₁, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
    nlinarith [norm_nonneg h₁]
  obtain ⟨m, hprob, hm₀, hmI, _, hσn, hmc, hmC⟩ :=
    exists_correlatedSignalModel_two ℝ h₀ h₁ hh₀ hh₁ one_pos one_pos one_pos (-1 / 5 : ℝ)
      (by norm_num)
  have hcorr : m.HasNonzeroCorr := fun j => by
    fin_cases j; change m.c 0 ≠ 0; rw [hmc]; norm_num
  have hR : (signalCovMatrix m).PosDef := signalCovMatrix_posDef m
  have hRtilde : (distortionlessMseMatrix m.σnSq m.hI m.C_I).PosDef :=
    distortionlessMseMatrix_posDef m
  have heps : 0 < epsMvdr (signalCovMatrix m) m.h₀ (interferenceMatrix m.hI) := by
    have hsub : m.hI = fun _ : Fin 1 => h₁ := funext fun j => by fin_cases j; exact hmI
    rw [hm₀, hsub]
    refine epsMvdr_pos_of_finTwo hR rfl rfl (by simp [h₁]) ?_
    have hC00 : m.C_I 0 0 = 1 := by simp [hmC]
    have hR00 : signalCovMatrix m 0 0 = 7 / 4 := by
      rw [signalCovMatrix_entry_eq, hm₀, hsub]
      simp only [Fin.sum_univ_one, h₀, h₁, hC00, hσn, RCLike.ofReal_one, Matrix.cons_val_zero,
        ↓reduceIte, star_trivial, mul_zero, zero_mul, add_zero, zero_add]
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
    have hR01 : signalCovMatrix m 0 1 = 3 * Real.sqrt 3 / 20 := by
      rw [signalCovMatrix_entry_eq, hm₀, hsub]
      simp only [Fin.sum_univ_one, h₀, h₁, hC00, Matrix.cons_val_zero, Matrix.cons_val_one,
        zero_ne_one, ↓reduceIte, star_trivial, mul_zero, zero_mul, mul_one, add_zero, zero_add]
      rw [hmc]
      ring
    rw [hR00, hR01]
    simp only [h₁, Matrix.cons_val_zero, Matrix.cons_val_one, star_trivial]
    intro hdet
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    nlinarith [Real.sqrt_pos.mpr (show (0 : ℝ) < 3 by norm_num)]
  exact ⟨m, hprob, hm₀, hmI, hcorr, hR, hRtilde, heps⟩

/-- Concrete two-antenna complex intended-domain witness with `h₀ = [0, 1]ᵀ`,
`h₁ = [√3 / 2, i / 2]ᵀ`, `σ₀² = σ₁² = σₙ² = 1`, and `c₁ = -1 / 5 + i / 10`, establishing joint
satisfiability of `CorrelatedSignalModel`, `HasNonzeroCorr`, positive definiteness of
`signalCovMatrix` and `distortionlessMseMatrix`, and positive MVDR interference leakage. -/
theorem exists_correlatedSignalModel_finTwo_complex :
    Nontrivial (Fin 2) ∧
      let h₀ : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![0, 1]
      let h₁ : EuclideanSpace ℂ (Fin 2) :=
        WithLp.toLp 2 ![((Real.sqrt 3 / 2 : ℝ) : ℂ), (1 / 2 : ℂ) * Complex.I]
      ∃ m : CorrelatedSignalModel ℂ (Fin (2 + 2 * 2) → Bool) 2 1,
        IsProbabilityMeasure (ℙ : Measure (Fin (2 + 2 * 2) → Bool)) ∧
        m.h₀ = h₀ ∧ m.hI 0 = h₁ ∧ m.HasNonzeroCorr ∧
        (signalCovMatrix m).PosDef ∧
        (distortionlessMseMatrix m.σnSq m.hI m.C_I).PosDef ∧
        0 < epsMvdr (signalCovMatrix m) m.h₀ (interferenceMatrix m.hI) := by
  refine ⟨⟨0, 1, by decide⟩, ?_⟩
  let h₀ : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![0, 1]
  let h₁ : EuclideanSpace ℂ (Fin 2) :=
    WithLp.toLp 2 ![((Real.sqrt 3 / 2 : ℝ) : ℂ), (1 / 2 : ℂ) * Complex.I]
  have hh₀ : ‖h₀‖ = 1 := by
    have hsq : ‖h₀‖ ^ 2 = 1 := by rw [PiLp.norm_sq_eq_of_L2]; simp [h₀]
    nlinarith [norm_nonneg h₀]
  have hh₁ : ‖h₁‖ = 1 := by
    have h0_norm : ‖((Real.sqrt 3 / 2 : ℝ) : ℂ)‖ = Real.sqrt 3 / 2 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have h1_norm : ‖(1 / 2 : ℂ) * Complex.I‖ = 1 / 2 := by
      rw [norm_mul, Complex.norm_I, mul_one]
      norm_num
    have hsq : ‖h₁‖ ^ 2 = 1 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
      simp only [h₁, Matrix.cons_val_zero, Matrix.cons_val_one, h0_norm, h1_norm]
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
    nlinarith [norm_nonneg h₁]
  let c₁ : ℂ := -(1 / 5 : ℂ) + (1 / 10 : ℂ) * Complex.I
  have hc₁ : ‖c₁‖ ^ 2 ≤ 1 * 1 := by
    rw [← Complex.normSq_eq_norm_sq]
    simp only [c₁, Complex.normSq_add, Complex.normSq_neg, Complex.normSq_div, Complex.normSq_one,
      Complex.normSq_ofNat, Complex.normSq_mul, Complex.normSq_I, mul_one]
    norm_num [Complex.add_re, Complex.neg_re, Complex.div_ofNat_re, Complex.mul_re,
      Complex.I_re, Complex.I_im]
  obtain ⟨m, hprob, hm₀, hmI, _, hσn, hmc, hmC⟩ :=
    exists_correlatedSignalModel_two ℂ h₀ h₁ hh₀ hh₁ one_pos one_pos one_pos c₁ hc₁
  have hcorr : m.HasNonzeroCorr := fun j => by
    fin_cases j; change m.c 0 ≠ 0; rw [hmc]; intro h0
    have him := congrArg Complex.im h0; simp [c₁] at him
  have hR : (signalCovMatrix m).PosDef := signalCovMatrix_posDef m
  have hRtilde : (distortionlessMseMatrix m.σnSq m.hI m.C_I).PosDef :=
    distortionlessMseMatrix_posDef m
  have heps : 0 < epsMvdr (signalCovMatrix m) m.h₀ (interferenceMatrix m.hI) := by
    have hsub : m.hI = fun _ : Fin 1 => h₁ := funext fun j => by fin_cases j; exact hmI
    have hC00 : m.C_I 0 0 = 1 := by simp [hmC]
    rw [hm₀, hsub]
    refine epsMvdr_pos_of_finTwo hR rfl rfl (by simp [h₁, Complex.I_ne_zero]) ?_
    have hR00 : signalCovMatrix m 0 0 = ((7 / 4 : ℝ) : ℂ) := by
      rw [signalCovMatrix_entry_eq, hm₀, hsub]
      simp only [Fin.sum_univ_one, h₀, h₁, hC00, hσn, RCLike.ofReal_one, Matrix.cons_val_zero,
        ↓reduceIte, star_zero, Complex.star_def, Complex.conj_ofReal, mul_zero, zero_mul, one_mul,
        add_zero, zero_add]
      have hsq3 : ((Real.sqrt 3 : ℝ) : ℂ) * ((Real.sqrt 3 : ℝ) : ℂ) = 3 := by
        exact_mod_cast Real.mul_self_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
      calc
        (1 : ℂ) + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * ((Real.sqrt 3 / 2 : ℝ) : ℂ)
          = 1 + (((Real.sqrt 3 : ℝ) : ℂ) * ((Real.sqrt 3 : ℝ) : ℂ)) / 4 := by push_cast; ring
        _ = (7 / 4 : ℝ) := by rw [hsq3]; push_cast; ring
    have hR01 : signalCovMatrix m 0 1 =
        ((Real.sqrt 3 / 2 : ℝ) : ℂ) * (-(1 / 5 : ℂ) - (2 / 5 : ℂ) * Complex.I) := by
      rw [signalCovMatrix_entry_eq, hm₀, hsub]
      simp only [Fin.sum_univ_one, h₀, h₁, hC00, Matrix.cons_val_zero, Matrix.cons_val_one,
        zero_ne_one, ↓reduceIte, star_one, mul_zero, zero_mul, mul_one, add_zero, zero_add]
      rw [hmc]
      norm_num [c₁, Complex.star_def, Complex.conj_I]
      ring
    rw [hR00, hR01]
    intro hdet
    have hre := congrArg Complex.re hdet
    simp only [h₁, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.star_def,
      Complex.conj_ofReal, map_mul, map_div₀, Complex.conj_I, Complex.sub_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re, Complex.I_re, Complex.I_im] at hre
    ring_nf at hre
    norm_num at hre
  exact ⟨m, hprob, hm₀, hmI, hcorr, hR, hRtilde, heps⟩

end RealizationAndWitnesses

end Papers.arxiv_2109_05342
