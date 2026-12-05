module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akshay S. Rane, "A note on the 2-dual space
   of $L^p[0,1]$", arXiv:2106.04394, https://arxiv.org/abs/2106.04394. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_04394.Theorem21

import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Integral.Lebesgue.Sub
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Antisymmetric Kernel Subspace `Z^q` and Corollaries 1–4

This module formalizes the antisymmetric kernel subspace `Z_{[0,1] \times [0,1]}^q` of
`Y_{[0,1] \times [0,1]}^q` and Corollaries 1--4 of Akshay S. Rane, *A note on the 2-dual space
of `L^p[0, 1]`*, `arXiv:2106.04394v1`:

1. **Subspace `Z_{[0,1] \times [0,1]}^q`**: measurable kernels `θ : [0, 1] × [0, 1] → ℝ` in
   `Y_{[0,1] \times [0,1]}^q` satisfying `θ(u, v) = -θ(v, u)`.
2. **Corollaries 1 and 2**: the induced Gähler `2`-dual norm `‖·‖_{Z^q}^G` on `Z^q` satisfies
   `(1 / 2) ‖θ‖_{Y^q} ≤ ‖θ‖_{Z^q}^G ≤ ‖θ‖_{Y^q}`, and `(Z^q, ‖·‖_{Z^q}^G)` embeds linearly and
   isometrically into the Gähler `2`-dual of `L^p[0, 1]`.
3. **Corollaries 3 and 4**: the induced Gunawan `2`-dual norm `‖·‖_{Z^q}^H` on `Z^q` satisfies
   `2 ^ (1 / p - 1) ‖θ‖_{Z^q}^G ≤ ‖θ‖_{Z^q}^H ≤ 2 ^ (1 / p) ‖θ‖_{Z^q}^G`, and `(Z^q, ‖·‖_{Z^q}^H)`
   embeds linearly and isometrically into the Gunawan `2`-dual of `L^p[0, 1]`.
4. **Non-vacuity**: the antisymmetric Haar kernel `h₀(u) h₁(v) - h₁(u) h₀(v)` defines a
   non-trivial element of `Z^q` with strictly positive `Y^q`, Gähler `2`-dual, and Gunawan `2`-dual
   norms for all `1 ≤ p < ∞`.

The disproof of surjectivity in Corollaries 2 and 4 for `2 ≤ p < ∞` is formalized in
`Papers.arxiv_2106_04394.CorollariesCounterexample`.

## Main declarations

* `Papers.arxiv_2106_04394.IsAntisymmKernel`,
  `Papers.arxiv_2106_04394.lpAntisymmKernelSubmodule`,
  `Papers.arxiv_2106_04394.LpAntisymmKernelSpace`: antisymmetric kernel subspace
  `Z_{[0,1] \times [0,1]}^q`.
* `Papers.arxiv_2106_04394.lpAntisymmKernelToAntisymmBilin`,
  `Papers.arxiv_2106_04394.lpAntisymmKernelToGahlerDual`,
  `Papers.arxiv_2106_04394.lpAntisymmKernelGahlerNorm`,
  `Papers.arxiv_2106_04394.lpAntisymmKernelGahlerNorm_eq_sSup`,
  `Papers.arxiv_2106_04394.lpAntisymmKernelGahlerNorm_equiv`,
  `Papers.arxiv_2106_04394.LpAntisymmKernelGahlerSpace`,
  `Papers.arxiv_2106_04394.lpAntisymmKernelToGahlerDualLI`: Corollaries 1 and 2.
* `Papers.arxiv_2106_04394.lpGahlerDualEquivGunawanDual`,
  `Papers.arxiv_2106_04394.lpAntisymmKernelToGunawanDual`,
  `Papers.arxiv_2106_04394.lpAntisymmKernelGunawanNorm`,
  `Papers.arxiv_2106_04394.lpAntisymmKernelGunawanNorm_eq_sSup`,
  `Papers.arxiv_2106_04394.lpAntisymmKernelGunawanNorm_equiv`,
  `Papers.arxiv_2106_04394.LpAntisymmKernelGunawanSpace`,
  `Papers.arxiv_2106_04394.lpAntisymmKernelToGunawanDualLI`: Corollaries 3 and 4.
* `Papers.arxiv_2106_04394.haarAntisymmKernel`,
  `Papers.arxiv_2106_04394.haarAntisymmKernel_norms_pos`: non-vacuity witness in `Z^q`.

## Source correspondence

* Section 2 (`main.tex`, line 305): antisymmetric kernel subspace `Z_{[0,1] \times [0,1]}^q`.
* Section 2, Corollary 1 (`main.tex`, lines 307--312): Gähler `2`-dual norm on
  `Z_{[0,1] \times [0,1]}^q` and equivalence with `‖·‖_{Y^q}`.
* Section 2, Corollary 2 (`main.tex`, lines 315--317): isometric embedding of
  `(Z_{[0,1] \times [0,1]}^q, ‖·‖_{Z^q}^G)` into the Gähler `2`-dual of `L^p[0, 1]`.
* Section 2, Corollary 3 (`main.tex`, lines 319--324): Gunawan `2`-dual norm on
  `Z_{[0,1] \times [0,1]}^q` and equivalence with `‖·‖_{Z^q}^G`.
* Section 2, Corollary 4 (`main.tex`, lines 326--328): isometric embedding of
  `(Z_{[0,1] \times [0,1]}^q, ‖·‖_{Z^q}^H)` into the Gunawan `2`-dual of `L^p[0, 1]`.

## Formalization notes

* Corollaries 2 and 4 (`main.tex`, lines 315--317 and 326--328) claim isometric isomorphisms
  with the full Gähler and Gunawan `2`-duals of `L^p[0, 1]` (inheriting surjectivity from Theorem
  2.1); surjectivity fails for every `2 ≤ p < ∞` (in particular `p = 2, q = 2`), as proved in
  `Papers.arxiv_2106_04394.CorollariesCounterexample` and
  `Papers/arxiv_2106_04394/README.md` (`## Formalization Notes`).
-/

public noncomputable section

open Filter MeasureTheory Set PaperLib
open scoped ENNReal NNReal Topology unitInterval

namespace Papers.arxiv_2106_04394

/-! ### Antisymmetric Kernel Subspace `Z^q` -/

/-- Antisymmetry condition `θ(u, v) = -θ(v, u)` defining `Z_{[0,1] \times [0,1]}^q`. -/
def IsAntisymmKernel (θ : I × I → ℝ) : Prop :=
  ∀ u v : I, θ (u, v) = -θ (v, u)

theorem isAntisymmKernel_def (θ : I × I → ℝ) :
    IsAntisymmKernel θ ↔ ∀ u v : I, θ (u, v) = -θ (v, u) := Iff.rfl

section AntisymmSubspace

variable (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)]

/-- The `ℝ`-submodule of antisymmetric kernel classes in `LpKernelSpace p q`, corresponding to
`Z_{[0,1] \times [0,1]}^q`. -/
def lpAntisymmKernelSubmodule : Submodule ℝ (LpKernelSpace p q) where
  carrier := { ζ : LpKernelSpace p q |
    ∃ θ : lpKernelSubmodule p q, IsAntisymmKernel θ.1 ∧ Submodule.Quotient.mk θ = ζ }
  zero_mem' := ⟨0, fun _ _ ↦ by simp, rfl⟩
  add_mem' := by
    rintro _ _ ⟨θ₁, h₁, rfl⟩ ⟨θ₂, h₂, rfl⟩
    refine ⟨θ₁ + θ₂, fun u v ↦ ?_, rfl⟩
    change θ₁.1 (u, v) + θ₂.1 (u, v) = -(θ₁.1 (v, u) + θ₂.1 (v, u))
    rw [h₁ u v, h₂ u v]; ring
  smul_mem' := by
    rintro c _ ⟨θ, hθ, rfl⟩
    refine ⟨c • θ, fun u v ↦ ?_, rfl⟩
    change c * θ.1 (u, v) = -(c * θ.1 (v, u))
    rw [hθ u v]; ring

@[simp, grind =]
theorem mem_lpAntisymmKernelSubmodule_iff {ζ : LpKernelSpace p q} :
    ζ ∈ lpAntisymmKernelSubmodule p q ↔
      ∃ θ : lpKernelSubmodule p q, IsAntisymmKernel θ.1 ∧ Submodule.Quotient.mk θ = ζ :=
  Iff.rfl

/-- The antisymmetric kernel subspace `Z_{[0,1] \times [0,1]}^q`, inheriting the `‖·‖_{Y^q}` norm
from `LpKernelSpace p q`. -/
abbrev LpAntisymmKernelSpace : Type _ :=
  lpAntisymmKernelSubmodule p q

end AntisymmSubspace

/-! ### Corollaries 1–4: Gähler and Gunawan `2`-Dual Embeddings of `Z^q` -/

private lemma tendsto_indicator_toLp {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (x : Lp ℝ p (volume : Measure I)) (A : ℕ → Set I)
    (hA_meas : ∀ N, MeasurableSet (A N)) (hA_mono : Monotone A)
    (hA_ae : ∀ᵐ v ∂(volume : Measure I), ∃ N, v ∈ A N) :
    Tendsto (fun N ↦ ((Lp.memLp x).indicator (hA_meas N).nullMeasurableSet).toLp
      ((A N).indicator (x : I → ℝ))) atTop (𝓝 x) := by
  let X : ℕ → Lp ℝ p (volume : Measure I) := fun N ↦
    ((Lp.memLp x).indicator (hA_meas N).nullMeasurableSet).toLp ((A N).indicator (x : I → ℝ))
  change Tendsto X atTop (𝓝 x)
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  let F : ℕ → I → ℝ≥0∞ := fun N v ↦ ‖(A N).indicator (x : I → ℝ) v - x v‖ₑ ^ p.toReal
  have heLp : ∀ N, eLpNorm (⇑(X N) - ⇑x) p volume = (∫⁻ v : I, F N v) ^ (1 / p.toReal) := by
    intro N
    have hcoe : (⇑(X N) - ⇑x : I → ℝ) =ᵐ[volume] fun v : I ↦ (A N).indicator (x : I → ℝ) v - x v :=
      ((Lp.memLp x).indicator (hA_meas N).nullMeasurableSet).coeFn_toLp.sub EventuallyEq.rfl
    have hasm : AEStronglyMeasurable (fun v : I ↦ (A N).indicator (x : I → ℝ) v - x v) volume :=
      (((Lp.stronglyMeasurable x).indicator (hA_meas N)).sub
        (Lp.stronglyMeasurable x)).aestronglyMeasurable
    rw [eLpNorm_congr_ae hcoe, eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp hasm]
  simp_rw [heLp]
  have hF_meas : ∀ N, AEMeasurable (F N) volume := fun N ↦
    ((((Lp.stronglyMeasurable x).indicator (hA_meas N)).sub
      (Lp.stronglyMeasurable x)).measurable.eNorm.pow_const _).aemeasurable
  have hF_anti : ∀ᵐ v ∂(volume : Measure I), Antitone fun N ↦ F N v := by
    refine Eventually.of_forall fun v m n hmn ↦ ?_
    dsimp only [F]
    by_cases hvm : v ∈ A m
    · have hvn : v ∈ A n := hA_mono hmn hvm
      rw [indicator_of_mem hvn, sub_self, eNorm_zero, ENNReal.zero_rpow_of_pos hp_pos]
      exact bot_le
    · rw [indicator_of_notMem hvm, zero_sub, eNorm_neg]
      by_cases hvn : v ∈ A n
      · rw [indicator_of_mem hvn, sub_self, eNorm_zero, ENNReal.zero_rpow_of_pos hp_pos]
        exact bot_le
      · rw [indicator_of_notMem hvn, zero_sub, eNorm_neg]
  have hF_fin : (∫⁻ v : I, F 0 v) ≠ ∞ := by
    have hle : ∀ v : I, F 0 v ≤ ‖x v‖ₑ ^ p.toReal := fun v ↦ by
      dsimp only [F]
      by_cases hv : v ∈ A 0
      · rw [indicator_of_mem hv, sub_self, eNorm_zero, ENNReal.zero_rpow_of_pos hp_pos]
        exact bot_le
      · rw [indicator_of_notMem hv, zero_sub, eNorm_neg]
    have hlt := lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top hp0 hp (Lp.eLpNorm_lt_top x)
    exact ((lintegral_mono hle).trans_lt hlt).ne
  have hF_tend : ∀ᵐ v ∂(volume : Measure I), Tendsto (fun N ↦ F N v) atTop (𝓝 0) := by
    filter_upwards [hA_ae] with v ⟨N₀, hN₀⟩
    refine tendsto_const_nhds.congr' ?_
    change ∀ᶠ N in atTop, 0 = F N v
    rw [eventually_atTop]
    refine ⟨N₀, fun N hN ↦ ?_⟩
    have hvN : v ∈ A N := hA_mono hN hN₀
    dsimp only [F]
    rw [indicator_of_mem hvN, sub_self, eNorm_zero, ENNReal.zero_rpow_of_pos hp_pos]
  have hlint : Tendsto (fun N ↦ ∫⁻ v : I, F N v) atTop (𝓝 0) := by
    simpa only [lintegral_zero] using
      lintegral_tendsto_of_tendsto_of_antitone hF_meas hF_anti hF_fin hF_tend
  have hpow : Tendsto (fun t : ℝ≥0∞ ↦ t ^ (1 / p.toReal)) (𝓝 0)
      (𝓝 ((0 : ℝ≥0∞) ^ (1 / p.toReal))) :=
    (ENNReal.continuous_rpow_const (y := 1 / p.toReal)).continuousAt.tendsto
  rw [ENNReal.zero_rpow_of_pos (one_div_pos.mpr hp_pos)] at hpow
  exact hpow.comp hlint

section GahlerAndGunawanCorollaries

variable (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]

private lemma lpKernelToBilin_antisymm (hp : p ≠ ∞) {θ : I × I → ℝ} (hθ : IsLpKernel p q θ)
    (hanti : IsAntisymmKernel θ) (x y : Lp ℝ p (volume : Measure I)) :
    lpKernelToBilin p q θ hθ ![y, x] = -lpKernelToBilin p q θ hθ ![x, y] := by
  let ψ : I → ℝ≥0∞ := fun v ↦ ∫⁻ u : I, ‖θ (u, v)‖ₑ
  have hψ_meas : Measurable ψ := hθ.1.eNorm.lintegral_prod_left'
  let x₁ : Lp ℝ p (volume : Measure I) := (memLp_const (1 : ℝ)).toLp (fun _ : I ↦ (1 : ℝ))
  have hcoe1 : (x₁ : I → ℝ) =ᵐ[volume] fun _ : I ↦ (1 : ℝ) :=
    (memLp_const (1 : ℝ)).coeFn_toLp
  have hψ_lt : ∀ᵐ v ∂(volume : Measure I), ψ v < ∞ := by
    filter_upwards [(hθ.2.1 x₁).1] with v hv
    have hv' : Integrable (fun u : I ↦ θ (u, v)) volume := by
      refine hv.congr ?_
      filter_upwards [hcoe1] with u hu
      simp [hu]
    exact hv'.hasFiniteIntegral
  let A : ℕ → Set I := fun N ↦
    { v : I | ψ v ≤ (N : ℝ≥0∞) ∧ |x v| ≤ (N : ℝ) ∧ |y v| ≤ (N : ℝ) }
  have hA_meas : ∀ N : ℕ, MeasurableSet (A N) := fun N ↦
    (hψ_meas measurableSet_Iic).inter
      (((continuous_abs.measurable.comp (Lp.stronglyMeasurable x).measurable)
          measurableSet_Iic).inter
        ((continuous_abs.measurable.comp (Lp.stronglyMeasurable y).measurable) measurableSet_Iic))
  have hA_mono : Monotone A := by
    intro m n hmn v ⟨h1, h2, h3⟩
    have hmn_e : (m : ℝ≥0∞) ≤ (n : ℝ≥0∞) := Nat.cast_le.mpr hmn
    have hmn_r : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hmn
    exact ⟨h1.trans hmn_e, h2.trans hmn_r, h3.trans hmn_r⟩
  have hA_ae : ∀ᵐ v ∂(volume : Measure I), ∃ N : ℕ, v ∈ A N := by
    filter_upwards [hψ_lt] with v hv
    obtain ⟨N₁, hN₁⟩ := ENNReal.exists_nat_gt hv.ne
    obtain ⟨N₂, hN₂⟩ := exists_nat_ge |x v|
    obtain ⟨N₃, hN₃⟩ := exists_nat_ge |y v|
    let N := max N₁ (max N₂ N₃)
    refine ⟨N, hN₁.le.trans (Nat.cast_le.mpr (le_max_left _ _)),
      hN₂.trans (Nat.cast_le.mpr ((le_max_left _ _).trans (le_max_right _ _))),
      hN₃.trans (Nat.cast_le.mpr ((le_max_right _ _).trans (le_max_right _ _)))⟩
  let X : ℕ → Lp ℝ p (volume : Measure I) := fun N ↦
    ((Lp.memLp x).indicator (hA_meas N).nullMeasurableSet).toLp ((A N).indicator (x : I → ℝ))
  let Y : ℕ → Lp ℝ p (volume : Measure I) := fun N ↦
    ((Lp.memLp y).indicator (hA_meas N).nullMeasurableSet).toLp ((A N).indicator (y : I → ℝ))
  have hX : Tendsto X atTop (𝓝 x) := tendsto_indicator_toLp hp x A hA_meas hA_mono hA_ae
  have hY : Tendsto Y atTop (𝓝 y) := tendsto_indicator_toLp hp y A hA_meas hA_mono hA_ae
  have hanti_N : ∀ N : ℕ,
      lpKernelToBilin p q θ hθ ![Y N, X N] = -lpKernelToBilin p q θ hθ ![X N, Y N] := by
    intro N
    let gN : I × I → ℝ := fun z ↦
      (A N).indicator (x : I → ℝ) z.1 * (A N).indicator (y : I → ℝ) z.2 * θ z
    have hxN_meas : Measurable ((A N).indicator (x : I → ℝ)) :=
      (Lp.stronglyMeasurable x).measurable.indicator (hA_meas N)
    have hyN_meas : Measurable ((A N).indicator (y : I → ℝ)) :=
      (Lp.stronglyMeasurable y).measurable.indicator (hA_meas N)
    have hgN_meas : Measurable gN :=
      ((hxN_meas.comp measurable_fst).mul (hyN_meas.comp measurable_snd)).mul hθ.1
    have hgN_fin : HasFiniteIntegral gN ((volume : Measure I).prod (volume : Measure I)) := by
      rw [HasFiniteIntegral, lintegral_prod_symm' _ hgN_meas.eNorm]
      calc (∫⁻ v : I, ∫⁻ u : I, ‖gN (u, v)‖ₑ)
          ≤ ∫⁻ _ : I, (N : ℝ≥0∞) * (N : ℝ≥0∞) * (N : ℝ≥0∞) := by
            refine lintegral_mono fun v ↦ ?_
            by_cases hv : v ∈ A N
            · have hy_le : ‖(A N).indicator (y : I → ℝ) v‖ₑ ≤ (N : ℝ≥0∞) := by
                rw [indicator_of_mem hv, Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_natCast]
                exact ENNReal.ofReal_le_ofReal hv.2.2
              have hinner : (∫⁻ u : I, ‖gN (u, v)‖ₑ) ≤ (N : ℝ≥0∞) * (N : ℝ≥0∞) * ψ v := by
                have hpt : ∀ u : I, ‖gN (u, v)‖ₑ ≤ (N : ℝ≥0∞) * (N : ℝ≥0∞) * ‖θ (u, v)‖ₑ := by
                  intro u
                  have hx_le : ‖(A N).indicator (x : I → ℝ) u‖ₑ ≤ (N : ℝ≥0∞) := by
                    by_cases hu : u ∈ A N
                    · rw [indicator_of_mem hu, Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_natCast]
                      exact ENNReal.ofReal_le_ofReal hu.2.1
                    · rw [indicator_of_notMem hu, eNorm_zero]
                      exact bot_le
                  dsimp only [gN]
                  rw [eNorm_mul, eNorm_mul]
                  exact mul_le_mul_of_nonneg_right (mul_le_mul' hx_le hy_le) bot_le
                calc (∫⁻ u : I, ‖gN (u, v)‖ₑ)
                    ≤ ∫⁻ u : I, (N : ℝ≥0∞) * (N : ℝ≥0∞) * ‖θ (u, v)‖ₑ := lintegral_mono hpt
                  _ = (N : ℝ≥0∞) * (N : ℝ≥0∞) * ψ v := lintegral_const_mul _
                      (hθ.1.eNorm.comp (measurable_id.prodMk measurable_const))
              exact hinner.trans (mul_le_mul_of_nonneg_left hv.1 bot_le)
            · have hzero : (∫⁻ u : I, ‖gN (u, v)‖ₑ) = 0 := by
                have hg0 : ∀ u : I, ‖gN (u, v)‖ₑ = 0 := fun u ↦ by
                  simp [gN, indicator_of_notMem hv]
                simp_rw [hg0]
                exact lintegral_zero
              rw [hzero]
              exact bot_le
        _ < ∞ := by
            rw [lintegral_const, show (volume : Measure I) univ = 1 by simp, mul_one]
            exact ENNReal.mul_lt_top
              (ENNReal.mul_lt_top (ENNReal.natCast_lt_top N) (ENNReal.natCast_lt_top N))
              (ENNReal.natCast_lt_top N)
    have hint_gN : Integrable gN ((volume : Measure I).prod (volume : Measure I)) :=
      ⟨hgN_meas.aestronglyMeasurable, hgN_fin⟩
    have hxN_ae : (X N : I → ℝ) =ᵐ[volume] (A N).indicator (x : I → ℝ) :=
      ((Lp.memLp x).indicator (hA_meas N).nullMeasurableSet).coeFn_toLp
    have hyN_ae : (Y N : I → ℝ) =ᵐ[volume] (A N).indicator (y : I → ℝ) :=
      ((Lp.memLp y).indicator (hA_meas N).nullMeasurableSet).coeFn_toLp
    have hXY : lpKernelToBilin p q θ hθ ![X N, Y N] = ∫ z : I × I, gN z := by
      rw [lpKernelToBilin_eq_iterated_integral p q θ hθ (X N) (Y N)]
      have h1 : (∫ v : I, Y N v * ∫ u : I, X N u * θ (u, v)) =
          ∫ v : I, ∫ u : I, gN (u, v) := by
        refine integral_congr_ae (hyN_ae.mono fun v hv ↦ ?_)
        dsimp only
        rw [hv, ← integral_const_mul]
        refine integral_congr_ae (hxN_ae.mono fun u hu ↦ ?_)
        dsimp only [gN]
        rw [hu]; ring
      have hprod : ∫ z : I × I, gN z = ∫ v : I, ∫ u : I, gN (u, v) := by
        rw [Measure.volume_eq_prod I I]
        exact integral_prod_symm _ hint_gN
      rw [h1, ← hprod]
    have hYX : lpKernelToBilin p q θ hθ ![Y N, X N] =
        ∫ v : I, ∫ u : I, (A N).indicator (y : I → ℝ) u *
          (A N).indicator (x : I → ℝ) v * θ (u, v) := by
      rw [lpKernelToBilin_eq_iterated_integral p q θ hθ (Y N) (X N)]
      refine integral_congr_ae (hxN_ae.mono fun v hv ↦ ?_)
      dsimp only
      rw [hv, ← integral_const_mul]
      refine integral_congr_ae (hyN_ae.mono fun u hu ↦ ?_)
      dsimp only
      rw [hu]; ring
    rw [hXY, hYX, Measure.volume_eq_prod I I, integral_prod _ hint_gN, ← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
    dsimp only
    rw [← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
    dsimp only [gN]
    rw [hanti u v]; ring
  have htend_XY : Tendsto (fun N ↦ lpKernelToBilin p q θ hθ ![X N, Y N]) atTop
      (𝓝 (lpKernelToBilin p q θ hθ ![x, y])) := by
    have hcont : Continuous (fun p' : Lp ℝ p (volume : Measure I) × Lp ℝ p (volume : Measure I) ↦
        lpKernelToCLM p q θ hθ p'.1 p'.2) := (lpKernelToCLM p q θ hθ).continuous₂
    have heq : ∀ u v : Lp ℝ p (volume : Measure I),
        lpKernelToBilin p q θ hθ ![u, v] = lpKernelToCLM p q θ hθ u v := fun u v ↦ by
      rw [lpKernelToBilin_apply, lpKernelToCLM_apply]; rfl
    simp_rw [heq]
    exact hcont.continuousAt.tendsto.comp (hX.prodMk_nhds hY)
  have htend_YX : Tendsto (fun N ↦ lpKernelToBilin p q θ hθ ![Y N, X N]) atTop
      (𝓝 (lpKernelToBilin p q θ hθ ![y, x])) := by
    have hcont : Continuous (fun p' : Lp ℝ p (volume : Measure I) × Lp ℝ p (volume : Measure I) ↦
        lpKernelToCLM p q θ hθ p'.1 p'.2) := (lpKernelToCLM p q θ hθ).continuous₂
    have heq : ∀ u v : Lp ℝ p (volume : Measure I),
        lpKernelToBilin p q θ hθ ![u, v] = lpKernelToCLM p q θ hθ u v := fun u v ↦ by
      rw [lpKernelToBilin_apply, lpKernelToCLM_apply]; rfl
    simp_rw [heq]
    exact hcont.continuousAt.tendsto.comp (hY.prodMk_nhds hX)
  have htend_YX' : Tendsto (fun N ↦ lpKernelToBilin p q θ hθ ![Y N, X N]) atTop
      (𝓝 (-lpKernelToBilin p q θ hθ ![x, y])) :=
    htend_XY.neg.congr fun N ↦ (hanti_N N).symm
  exact tendsto_nhds_unique htend_YX htend_YX'

private def lpKernelSubmoduleToCLM :
    lpKernelSubmodule p q →ₗ[ℝ]
      (Lp ℝ p (volume : Measure I) →L[ℝ] Lp ℝ p (volume : Measure I) →L[ℝ] ℝ) where
  toFun θ := lpKernelToCLM p q θ.1 ((mem_lpKernelSubmodule_iff p q).mp θ.2)
  map_add' θ₁ θ₂ := by
    ext x y
    simp only [lpKernelToCLM_apply, add_apply]
    have hop : lpKernelOp p q (θ₁ + θ₂).1
        ((mem_lpKernelSubmodule_iff p q).mp (θ₁ + θ₂).2) x =
        lpKernelOp p q θ₁.1 ((mem_lpKernelSubmodule_iff p q).mp θ₁.2) x +
          lpKernelOp p q θ₂.1 ((mem_lpKernelSubmodule_iff p q).mp θ₂.2) x := by
      have hlm := congrFun (congrArg DFunLike.coe ((lpKernelOpLM p q).map_add θ₁ θ₂)) x
      simpa only [lpKernelOpLM_apply, add_apply] using hlm
    rw [hop]
    have h1 : Integrable (fun v : I ↦
        (lpKernelOp p q θ₁.1 ((mem_lpKernelSubmodule_iff p q).mp θ₁.2) x) v * y v) volume := by
      simpa only [mul_comm] using
        integrable_mul_unitInterval (p := p) (q := q) y
          (lpKernelOp p q θ₁.1 ((mem_lpKernelSubmodule_iff p q).mp θ₁.2) x)
    have h2 : Integrable (fun v : I ↦
        (lpKernelOp p q θ₂.1 ((mem_lpKernelSubmodule_iff p q).mp θ₂.2) x) v * y v) volume := by
      simpa only [mul_comm] using
        integrable_mul_unitInterval (p := p) (q := q) y
          (lpKernelOp p q θ₂.1 ((mem_lpKernelSubmodule_iff p q).mp θ₂.2) x)
    rw [← integral_add h1 h2]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_add
      (lpKernelOp p q θ₁.1 ((mem_lpKernelSubmodule_iff p q).mp θ₁.2) x)
      (lpKernelOp p q θ₂.1 ((mem_lpKernelSubmodule_iff p q).mp θ₂.2) x)] with v hv
    rw [hv, Pi.add_apply, add_mul]
  map_smul' c θ := by
    ext x y
    simp only [RingHom.id_apply, smul_apply, lpKernelToCLM_apply, smul_eq_mul]
    rw [← integral_const_mul]
    have hop : lpKernelOp p q (c • θ).1
        ((mem_lpKernelSubmodule_iff p q).mp (c • θ).2) x =
        c • lpKernelOp p q θ.1 ((mem_lpKernelSubmodule_iff p q).mp θ.2) x := by
      have hlm := congrFun (congrArg DFunLike.coe ((lpKernelOpLM p q).map_smul c θ)) x
      simpa only [lpKernelOpLM_apply, smul_apply] using hlm
    rw [hop]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_smul c
      (lpKernelOp p q θ.1 ((mem_lpKernelSubmodule_iff p q).mp θ.2) x)] with v hv
    rw [hv, Pi.smul_apply, smul_eq_mul, mul_assoc]

private lemma ker_lpKernelOpLM_le_ker_lpKernelSubmoduleToCLM :
    LinearMap.ker (lpKernelOpLM p q) ≤ LinearMap.ker (lpKernelSubmoduleToCLM p q) := by
  intro θ hker
  rw [LinearMap.mem_ker, lpKernelOpLM_apply] at hker
  rw [LinearMap.mem_ker]
  ext x y
  have hop0 : lpKernelOp p q θ.1 ((mem_lpKernelSubmodule_iff p q).mp θ.2) x = 0 :=
    congrFun (congrArg DFunLike.coe hker) x
  change lpKernelToCLM p q θ.1 ((mem_lpKernelSubmodule_iff p q).mp θ.2) x y = 0
  rw [lpKernelToCLM_apply, hop0]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [Lp.coeFn_zero ℝ q volume] with v hv
  rw [hv, Pi.zero_apply, zero_mul]

/-- Linear map embedding `LpAntisymmKernelSpace p q` into
`NormedSpace.antisymmBilinSubmodule (Lp ℝ p (volume : Measure I))`. -/
def lpAntisymmKernelToAntisymmBilin (hp : p ≠ ∞) :
    LpAntisymmKernelSpace p q →ₗ[ℝ]
      NormedSpace.antisymmBilinSubmodule (Lp ℝ p (volume : Measure I)) where
  toFun ζ :=
    ⟨Submodule.liftQ _ (lpKernelSubmoduleToCLM p q)
      (ker_lpKernelOpLM_le_ker_lpKernelSubmoduleToCLM p q) ζ.1,
      by
        rw [NormedSpace.mem_antisymmBilinSubmodule_iff]
        intro x y
        obtain ⟨θ, hanti, hmk⟩ := (mem_lpAntisymmKernelSubmodule_iff p q).mp ζ.2
        rw [← hmk, Submodule.liftQ_apply]
        change lpKernelToCLM p q θ.1 ((mem_lpKernelSubmodule_iff p q).mp θ.2) x y =
          -lpKernelToCLM p q θ.1 ((mem_lpKernelSubmodule_iff p q).mp θ.2) y x
        have h1 : lpKernelToBilin p q θ.1 ((mem_lpKernelSubmodule_iff p q).mp θ.2) ![x, y] =
            lpKernelToCLM p q θ.1 ((mem_lpKernelSubmodule_iff p q).mp θ.2) x y := by
          rw [lpKernelToBilin_apply, lpKernelToCLM_apply]; rfl
        have h2 : lpKernelToBilin p q θ.1 ((mem_lpKernelSubmodule_iff p q).mp θ.2) ![y, x] =
            lpKernelToCLM p q θ.1 ((mem_lpKernelSubmodule_iff p q).mp θ.2) y x := by
          rw [lpKernelToBilin_apply, lpKernelToCLM_apply]; rfl
        rw [← h1, ← h2,
          lpKernelToBilin_antisymm p q hp ((mem_lpKernelSubmodule_iff p q).mp θ.2) hanti x y,
          neg_neg]⟩
  map_add' ζ₁ ζ₂ := by
    apply Subtype.ext
    exact (Submodule.liftQ _ _ _).map_add ζ₁.1 ζ₂.1
  map_smul' c ζ := by
    apply Subtype.ext
    exact (Submodule.liftQ _ _ _).map_smul c ζ.1

@[simp, grind =]
theorem lpAntisymmKernelToAntisymmBilin_mk (hp : p ≠ ∞) (θ : lpKernelSubmodule p q)
    (hmem : (Submodule.Quotient.mk θ : LpKernelSpace p q) ∈ lpAntisymmKernelSubmodule p q) :
    (lpAntisymmKernelToAntisymmBilin p q hp ⟨Submodule.Quotient.mk θ, hmem⟩).1 =
      lpKernelToCLM p q θ.1 ((mem_lpKernelSubmodule_iff p q).mp θ.2) := by
  change Submodule.liftQ _ (lpKernelSubmoduleToCLM p q)
    (ker_lpKernelOpLM_le_ker_lpKernelSubmoduleToCLM p q) (Submodule.Quotient.mk θ) = _
  rw [Submodule.liftQ_apply]
  rfl

theorem injective_lpAntisymmKernelToAntisymmBilin (hp : p ≠ ∞) :
    Function.Injective (lpAntisymmKernelToAntisymmBilin p q hp) := by
  intro ζ₁ ζ₂ heq
  apply Subtype.ext
  apply (lpKernelSpaceToBilinLI p q hp).injective
  ext x
  have hclm : (lpAntisymmKernelToAntisymmBilin p q hp ζ₁).1 (x 0) (x 1) =
      (lpAntisymmKernelToAntisymmBilin p q hp ζ₂).1 (x 0) (x 1) :=
    DFunLike.congr_fun (DFunLike.congr_fun (congrArg Subtype.val heq) (x 0)) (x 1)
  obtain ⟨θ₁, hθ₁⟩ := Submodule.Quotient.mk_surjective _ ζ₁.1
  obtain ⟨θ₂, hθ₂⟩ := Submodule.Quotient.mk_surjective _ ζ₂.1
  have hζ₁ : ζ₁ = ⟨Submodule.Quotient.mk θ₁, hθ₁.symm ▸ ζ₁.2⟩ := Subtype.ext hθ₁.symm
  have hζ₂ : ζ₂ = ⟨Submodule.Quotient.mk θ₂, hθ₂.symm ▸ ζ₂.2⟩ := Subtype.ext hθ₂.symm
  rw [hζ₁, lpAntisymmKernelToAntisymmBilin_mk, hζ₂, lpAntisymmKernelToAntisymmBilin_mk] at hclm
  change ((lpKernelSpaceToBilinLI p q hp) ζ₁.1) x = ((lpKernelSpaceToBilinLI p q hp) ζ₂.1) x
  rw [← hθ₁, ← hθ₂, lpKernelSpaceToBilinLI_mk, lpKernelSpaceToBilinLI_mk,
    lpKernelToBilin_apply, lpKernelToBilin_apply]
  simpa only [lpKernelToCLM_apply] using hclm

/-- Canonical linear embedding of `Z_{[0,1] \times [0,1]}^q` into the Gähler `2`-dual space
`NormedSpace.BoundedNFunctional (lpGahlerTwoNorm p q hp)`. -/
def lpAntisymmKernelToGahlerDual (hp : p ≠ ∞) :
    LpAntisymmKernelSpace p q →ₗ[ℝ]
      NormedSpace.BoundedNFunctional (lpGahlerTwoNorm p q hp) :=
  (lpGahlerDualEquivAntisymmBilin (p := p) (q := q) hp).symm.toLinearMap.comp
    (lpAntisymmKernelToAntisymmBilin p q hp)

@[simp, grind =]
theorem lpAntisymmKernelToGahlerDual_apply (hp : p ≠ ∞) (ζ : LpAntisymmKernelSpace p q)
    (x : Fin 2 → Lp ℝ p (volume : Measure I)) :
    lpAntisymmKernelToGahlerDual p q hp ζ x =
      (lpAntisymmKernelToAntisymmBilin p q hp ζ).1 (x 0) (x 1) := by
  unfold lpAntisymmKernelToGahlerDual; simp

theorem injective_lpAntisymmKernelToGahlerDual (hp : p ≠ ∞) :
    Function.Injective (lpAntisymmKernelToGahlerDual p q hp) :=
  (lpGahlerDualEquivAntisymmBilin (p := p) (q := q) hp).symm.injective.comp
    (injective_lpAntisymmKernelToAntisymmBilin p q hp)

/-- Gähler `2`-dual norm `‖θ‖_{Z_{[0,1] \times [0,1]}^q}^G` on `Z_{[0,1] \times [0,1]}^q`. -/
def lpAntisymmKernelGahlerNorm (hp : p ≠ ∞) (ζ : LpAntisymmKernelSpace p q) : ℝ :=
  ‖lpAntisymmKernelToGahlerDual p q hp ζ‖

theorem lpAntisymmKernelGahlerNorm_def (hp : p ≠ ∞) (ζ : LpAntisymmKernelSpace p q) :
    lpAntisymmKernelGahlerNorm p q hp ζ = ‖lpAntisymmKernelToGahlerDual p q hp ζ‖ := by
  unfold lpAntisymmKernelGahlerNorm; rfl

/-- Supremum formula `‖ζ‖_{Z^q}^G = sup_{‖x, y‖_p^G ≠ 0} |f_ζ(x, y)| / ‖x, y‖_p^G` matching
`main.tex` line 309. -/
theorem lpAntisymmKernelGahlerNorm_eq_sSup (hp : p ≠ ∞) (ζ : LpAntisymmKernelSpace p q) :
    lpAntisymmKernelGahlerNorm p q hp ζ =
      sSup (lpAntisymmKernelToGahlerDual p q hp ζ).nDualQuotientSet :=
  (lpAntisymmKernelToGahlerDual p q hp ζ).norm_eq_sSup_nDualQuotientSet

/-- **Corollary 1 (norm equivalence)**: on `Z_{[0,1] \times [0,1]}^q`, the Gähler norm
`‖·‖_{Z^q}^G` is equivalent to `‖·‖_{Y^q}` with constants `1 / 2` and `1`:
`(1 / 2) ‖ζ‖_{Y^q} ≤ ‖ζ‖_{Z^q}^G ≤ ‖ζ‖_{Y^q}`. -/
theorem lpAntisymmKernelGahlerNorm_equiv (hp : p ≠ ∞) (ζ : LpAntisymmKernelSpace p q) :
    (1 / 2 : ℝ) * ‖ζ‖ ≤ lpAntisymmKernelGahlerNorm p q hp ζ ∧
      lpAntisymmKernelGahlerNorm p q hp ζ ≤ ‖ζ‖ := by
  have hb := norm_toContinuousBilin_lpGahlerTwoNorm_bounds (p := p) (q := q) hp
    (lpAntisymmKernelToGahlerDual p q hp ζ)
  have hclm : ‖(lpGahlerDualEquivCanonical (p := p) (q := q) hp
      (lpAntisymmKernelToGahlerDual p q hp ζ)).toContinuousBilin‖ = ‖ζ‖ := by
    have heq : (lpGahlerDualEquivCanonical (p := p) (q := q) hp
        (lpAntisymmKernelToGahlerDual p q hp ζ)).toContinuousBilin =
        (lpAntisymmKernelToAntisymmBilin p q hp ζ).1 := by
      ext x y
      simp [lpAntisymmKernelToGahlerDual]
    rw [heq]
    obtain ⟨θ, hθ⟩ := Submodule.Quotient.mk_surjective _ ζ.1
    have hζ : ζ = ⟨Submodule.Quotient.mk θ, by rw [hθ]; exact ζ.2⟩ := Subtype.ext hθ.symm
    rw [hζ]
    set B : Lp ℝ p (volume : Measure I) →L[ℝ] Lp ℝ p (volume : Measure I) →L[ℝ] ℝ :=
      (lpAntisymmKernelToAntisymmBilin p q hp
        ⟨Submodule.Quotient.mk θ, by rw [hθ]; exact ζ.2⟩).1
    set M : ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ Lp ℝ p (volume : Measure I)) ℝ :=
      lpKernelSpaceToBilinLI p q hp (Submodule.Quotient.mk θ)
    have hBM : ∀ u v : Lp ℝ p (volume : Measure I), B u v = M ![u, v] := fun u v ↦ by
      simp only [B, M, lpAntisymmKernelToAntisymmBilin_mk, lpKernelSpaceToBilinLI_mk,
        lpKernelToCLM_apply, lpKernelToBilin_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hnormBM : ‖B‖ = ‖M‖ := by
      refine le_antisymm
        (ContinuousLinearMap.opNorm_le_bound B (norm_nonneg M) fun u ↦
          ContinuousLinearMap.opNorm_le_bound (B u)
            (mul_nonneg (norm_nonneg M) (norm_nonneg u)) fun v ↦ ?_)
        (ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg B) fun x ↦ ?_)
      · rw [Real.norm_eq_abs, hBM]
        simpa only [Real.norm_eq_abs, Fin.prod_univ_two, Matrix.cons_val_zero,
          Matrix.cons_val_one, mul_assoc] using M.le_opNorm ![u, v]
      · have hcons : (![x 0, x 1] : Fin 2 → Lp ℝ p (volume : Measure I)) = x := by
          ext i; fin_cases i <;> rfl
        rw [Real.norm_eq_abs, ← hcons, ← hBM, Fin.prod_univ_two, ← mul_assoc]
        exact B.le_opNorm₂ (x 0) (x 1)
    calc ‖B‖
        = ‖M‖ := hnormBM
      _ = ‖(Submodule.Quotient.mk θ : LpKernelSpace p q)‖ :=
            (lpKernelSpaceToBilinLI p q hp).norm_map _
  simpa only [lpAntisymmKernelGahlerNorm_def, hclm] using hb

/-- `Z_{[0,1] \times [0,1]}^q` equipped with the Gähler `2`-dual norm `‖·‖_{Z^q}^G`
(`Corollary 1`), wrapped as a one-field structure so its normed-space instances stay
disjoint from the `Y^q` norm on `LpAntisymmKernelSpace p q`. -/
@[ext]
structure LpAntisymmKernelGahlerSpace (_hp : p ≠ ∞) where
  /-- Underlying antisymmetric kernel class in `Z_{[0,1] \times [0,1]}^q`. -/
  toKernel : LpAntisymmKernelSpace p q

instance instZeroLpAntisymmKernelGahlerSpace (hp : p ≠ ∞) :
    Zero (LpAntisymmKernelGahlerSpace p q hp) := ⟨⟨0⟩⟩
instance instAddLpAntisymmKernelGahlerSpace (hp : p ≠ ∞) :
    Add (LpAntisymmKernelGahlerSpace p q hp) := ⟨fun x y ↦ ⟨x.toKernel + y.toKernel⟩⟩
instance instNegLpAntisymmKernelGahlerSpace (hp : p ≠ ∞) :
    Neg (LpAntisymmKernelGahlerSpace p q hp) := ⟨fun x ↦ ⟨-x.toKernel⟩⟩
instance instSubLpAntisymmKernelGahlerSpace (hp : p ≠ ∞) :
    Sub (LpAntisymmKernelGahlerSpace p q hp) := ⟨fun x y ↦ ⟨x.toKernel - y.toKernel⟩⟩
instance instSMulRealLpAntisymmKernelGahlerSpace (hp : p ≠ ∞) :
    SMul ℝ (LpAntisymmKernelGahlerSpace p q hp) := ⟨fun c x ↦ ⟨c • x.toKernel⟩⟩

omit [p.HolderConjugate q] in
@[simp, grind =] theorem toKernel_gahler_zero (hp : p ≠ ∞) :
    (0 : LpAntisymmKernelGahlerSpace p q hp).toKernel = 0 := by rfl
omit [p.HolderConjugate q] in
@[simp, grind =] theorem toKernel_gahler_add (hp : p ≠ ∞)
    (x y : LpAntisymmKernelGahlerSpace p q hp) :
    (x + y).toKernel = x.toKernel + y.toKernel := by rfl
omit [p.HolderConjugate q] in
@[simp, grind =] theorem toKernel_gahler_neg (hp : p ≠ ∞)
    (x : LpAntisymmKernelGahlerSpace p q hp) : (-x).toKernel = -x.toKernel := by rfl
omit [p.HolderConjugate q] in
@[simp, grind =] theorem toKernel_gahler_sub (hp : p ≠ ∞)
    (x y : LpAntisymmKernelGahlerSpace p q hp) :
    (x - y).toKernel = x.toKernel - y.toKernel := by rfl
omit [p.HolderConjugate q] in
@[simp, grind =] theorem toKernel_gahler_smul (hp : p ≠ ∞) (c : ℝ)
    (x : LpAntisymmKernelGahlerSpace p q hp) : (c • x).toKernel = c • x.toKernel := by rfl

instance instAddCommGroupLpAntisymmKernelGahlerSpace (hp : p ≠ ∞) :
    AddCommGroup (LpAntisymmKernelGahlerSpace p q hp) where
  add_assoc _ _ _ := by apply LpAntisymmKernelGahlerSpace.ext; exact add_assoc _ _ _
  zero_add _ := by apply LpAntisymmKernelGahlerSpace.ext; exact zero_add _
  add_zero _ := by apply LpAntisymmKernelGahlerSpace.ext; exact add_zero _
  add_comm _ _ := by apply LpAntisymmKernelGahlerSpace.ext; exact add_comm _ _
  nsmul m x := (m : ℝ) • x
  neg_add_cancel _ := by apply LpAntisymmKernelGahlerSpace.ext; exact neg_add_cancel _
  zsmul z x := (z : ℝ) • x
  sub_eq_add_neg _ _ := by apply LpAntisymmKernelGahlerSpace.ext; exact sub_eq_add_neg _ _
  nsmul_zero x := by
    apply LpAntisymmKernelGahlerSpace.ext
    change ((0 : ℕ) : ℝ) • x.toKernel = 0
    simp
  nsmul_succ m x := by
    apply LpAntisymmKernelGahlerSpace.ext
    change ((m + 1 : ℕ) : ℝ) • x.toKernel = (m : ℝ) • x.toKernel + x.toKernel
    push_cast; rw [add_smul, one_smul]
  zsmul_zero' x := by
    apply LpAntisymmKernelGahlerSpace.ext
    change ((0 : ℤ) : ℝ) • x.toKernel = 0
    simp
  zsmul_succ' m x := by
    apply LpAntisymmKernelGahlerSpace.ext
    change ((Int.ofNat (m + 1) : ℤ) : ℝ) • x.toKernel =
      ((Int.ofNat m : ℤ) : ℝ) • x.toKernel + x.toKernel
    rw [Int.ofNat_eq_natCast, Int.ofNat_eq_natCast, Int.cast_natCast, Int.cast_natCast,
      Nat.cast_add, Nat.cast_one, add_smul, one_smul]
  zsmul_neg' m x := by
    apply LpAntisymmKernelGahlerSpace.ext
    change ((Int.negSucc m : ℤ) : ℝ) • x.toKernel =
      -(((m + 1 : ℕ) : ℝ) • x.toKernel)
    rw [Int.cast_negSucc, Nat.cast_add, Nat.cast_one, neg_smul]

instance instModuleLpAntisymmKernelGahlerSpace (hp : p ≠ ∞) :
    Module ℝ (LpAntisymmKernelGahlerSpace p q hp) where
  one_smul _ := by apply LpAntisymmKernelGahlerSpace.ext; simp [one_smul]
  mul_smul _ _ _ := by apply LpAntisymmKernelGahlerSpace.ext; simp [mul_smul]
  smul_zero _ := by apply LpAntisymmKernelGahlerSpace.ext; simp
  zero_smul _ := by apply LpAntisymmKernelGahlerSpace.ext; simp
  smul_add _ _ _ := by apply LpAntisymmKernelGahlerSpace.ext; simp [smul_add]
  add_smul _ _ _ := by apply LpAntisymmKernelGahlerSpace.ext; simp [add_smul]

/-- Underlying linear map sending `LpAntisymmKernelGahlerSpace p q hp` to the Gähler `2`-dual of
`L^p[0, 1]`. -/
def lpAntisymmKernelGahlerToDualMap (hp : p ≠ ∞) :
    LpAntisymmKernelGahlerSpace p q hp →ₗ[ℝ]
      NormedSpace.BoundedNFunctional (lpGahlerTwoNorm p q hp) where
  toFun x := lpAntisymmKernelToGahlerDual p q hp x.toKernel
  map_add' x y := (lpAntisymmKernelToGahlerDual p q hp).map_add x.toKernel y.toKernel
  map_smul' c x := (lpAntisymmKernelToGahlerDual p q hp).map_smul c x.toKernel

@[simp, grind =]
theorem lpAntisymmKernelGahlerToDualMap_apply (hp : p ≠ ∞)
    (x : LpAntisymmKernelGahlerSpace p q hp) :
    lpAntisymmKernelGahlerToDualMap p q hp x = lpAntisymmKernelToGahlerDual p q hp x.toKernel := by
  unfold lpAntisymmKernelGahlerToDualMap; rfl

theorem injective_lpAntisymmKernelGahlerToDualMap (hp : p ≠ ∞) :
    Function.Injective (lpAntisymmKernelGahlerToDualMap p q hp) := fun x y h ↦
  LpAntisymmKernelGahlerSpace.ext <|
    injective_lpAntisymmKernelToGahlerDual p q hp <| by
      simpa only [lpAntisymmKernelGahlerToDualMap_apply] using h

instance instNormedAddCommGroupLpAntisymmKernelGahlerSpace (hp : p ≠ ∞) :
    NormedAddCommGroup (LpAntisymmKernelGahlerSpace p q hp) :=
  NormedAddCommGroup.induced (LpAntisymmKernelGahlerSpace p q hp)
    (NormedSpace.BoundedNFunctional (lpGahlerTwoNorm p q hp))
    (lpAntisymmKernelGahlerToDualMap p q hp)
    (injective_lpAntisymmKernelGahlerToDualMap p q hp)

instance instNormedSpaceLpAntisymmKernelGahlerSpace (hp : p ≠ ∞) :
    NormedSpace ℝ (LpAntisymmKernelGahlerSpace p q hp) :=
  NormedSpace.induced ℝ (LpAntisymmKernelGahlerSpace p q hp)
    (NormedSpace.BoundedNFunctional (lpGahlerTwoNorm p q hp))
    (lpAntisymmKernelGahlerToDualMap p q hp)

@[simp, grind =]
theorem norm_lpAntisymmKernelGahlerSpace (hp : p ≠ ∞)
    (x : LpAntisymmKernelGahlerSpace p q hp) :
    ‖x‖ = lpAntisymmKernelGahlerNorm p q hp x.toKernel := by
  rw [lpAntisymmKernelGahlerNorm_def]
  rfl

/-- **Corollary 2 (isometric linear embedding)**: canonical linear isometry embedding
`(Z_{[0,1] \times [0,1]}^q, ‖·‖_{Z^q}^G)` into the Gähler `2`-dual space
`NormedSpace.BoundedNFunctional (lpGahlerTwoNorm p q hp)`. -/
def lpAntisymmKernelToGahlerDualLI (hp : p ≠ ∞) :
    LpAntisymmKernelGahlerSpace p q hp →ₗᵢ[ℝ]
      NormedSpace.BoundedNFunctional (lpGahlerTwoNorm p q hp) where
  toLinearMap := lpAntisymmKernelGahlerToDualMap p q hp
  norm_map' _ := rfl

@[simp, grind =]
theorem lpAntisymmKernelToGahlerDualLI_apply (hp : p ≠ ∞)
    (x : LpAntisymmKernelGahlerSpace p q hp) :
    lpAntisymmKernelToGahlerDualLI p q hp x = lpAntisymmKernelToGahlerDual p q hp x.toKernel := by
  unfold lpAntisymmKernelToGahlerDualLI lpAntisymmKernelGahlerToDualMap; rfl

/-- Transfer equivalence from the Gähler `2`-dual to the Gunawan `2`-dual induced by
Theorem 2.2 (`2 ^ (1 / p - 1) ‖x‖_p^H ≤ ‖x‖_p^G ≤ 2 ^ (1 / p) ‖x‖_p^H`). -/
def lpGahlerDualEquivGunawanDual (hp : p ≠ ∞) :
    NormedSpace.BoundedNFunctional (lpGahlerTwoNorm p q hp) ≃L[ℝ]
      NormedSpace.BoundedNFunctional (lpGunawanTwoNorm p hp) :=
  (NormedSpace.BoundedNFunctional.equivOfNNormEquiv
    (Real.rpow_pos_of_pos zero_lt_two _) (Real.rpow_pos_of_pos zero_lt_two _)
    (fun x ↦ lpGunawanTwoNorm_equiv_lpGahlerTwoNorm (q := q) hp x)).symm

@[simp, grind =]
theorem lpGahlerDualEquivGunawanDual_apply (hp : p ≠ ∞)
    (f : NormedSpace.BoundedNFunctional (lpGahlerTwoNorm p q hp))
    (x : Fin 2 → Lp ℝ p (volume : Measure I)) :
    lpGahlerDualEquivGunawanDual p q hp f x = f x := by
  unfold lpGahlerDualEquivGunawanDual
  simp

/-- Canonical linear embedding of `Z_{[0,1] \times [0,1]}^q` into the Gunawan `2`-dual space
`NormedSpace.BoundedNFunctional (lpGunawanTwoNorm p hp)`. -/
def lpAntisymmKernelToGunawanDual (hp : p ≠ ∞) :
    LpAntisymmKernelSpace p q →ₗ[ℝ]
      NormedSpace.BoundedNFunctional (lpGunawanTwoNorm p hp) :=
  (lpGahlerDualEquivGunawanDual p q hp).toLinearMap.comp
    (lpAntisymmKernelToGahlerDual p q hp)

@[simp, grind =]
theorem lpAntisymmKernelToGunawanDual_apply (hp : p ≠ ∞) (ζ : LpAntisymmKernelSpace p q) :
    lpAntisymmKernelToGunawanDual p q hp ζ =
      lpGahlerDualEquivGunawanDual p q hp (lpAntisymmKernelToGahlerDual p q hp ζ) := by
  unfold lpAntisymmKernelToGunawanDual
  rfl

theorem injective_lpAntisymmKernelToGunawanDual (hp : p ≠ ∞) :
    Function.Injective (lpAntisymmKernelToGunawanDual p q hp) :=
  (lpGahlerDualEquivGunawanDual p q hp).injective.comp
    (injective_lpAntisymmKernelToGahlerDual p q hp)

/-- Gunawan `2`-dual norm `‖θ‖_{Z_{[0,1] \times [0,1]}^q}^H` on `Z_{[0,1] \times [0,1]}^q`. -/
def lpAntisymmKernelGunawanNorm (hp : p ≠ ∞) (ζ : LpAntisymmKernelSpace p q) : ℝ :=
  ‖lpAntisymmKernelToGunawanDual p q hp ζ‖

theorem lpAntisymmKernelGunawanNorm_def (hp : p ≠ ∞) (ζ : LpAntisymmKernelSpace p q) :
    lpAntisymmKernelGunawanNorm p q hp ζ = ‖lpAntisymmKernelToGunawanDual p q hp ζ‖ := by
  unfold lpAntisymmKernelGunawanNorm; rfl

/-- Supremum formula `‖ζ‖_{Z^q}^H = sup_{‖x, y‖_p^H ≠ 0} |f_ζ(x, y)| / ‖x, y‖_p^H` matching
`main.tex` line 321. -/
theorem lpAntisymmKernelGunawanNorm_eq_sSup (hp : p ≠ ∞) (ζ : LpAntisymmKernelSpace p q) :
    lpAntisymmKernelGunawanNorm p q hp ζ =
      sSup (lpAntisymmKernelToGunawanDual p q hp ζ).nDualQuotientSet :=
  (lpAntisymmKernelToGunawanDual p q hp ζ).norm_eq_sSup_nDualQuotientSet

/-- **Corollary 3 (norm equivalence)**: on `Z_{[0,1] \times [0,1]}^q`, the Gunawan norm
`‖·‖_{Z^q}^H` is equivalent to `‖·‖_{Z^q}^G` with constants `2 ^ (1 / p - 1)` and `2 ^ (1 / p)`:
`2 ^ (1 / p - 1) ‖ζ‖_{Z^q}^G ≤ ‖ζ‖_{Z^q}^H ≤ 2 ^ (1 / p) ‖ζ‖_{Z^q}^G`. -/
theorem lpAntisymmKernelGunawanNorm_equiv (hp : p ≠ ∞) (ζ : LpAntisymmKernelSpace p q) :
    (2 : ℝ) ^ ((1 / p.toReal) - 1) * lpAntisymmKernelGahlerNorm p q hp ζ ≤
        lpAntisymmKernelGunawanNorm p q hp ζ ∧
      lpAntisymmKernelGunawanNorm p q hp ζ ≤
        (2 : ℝ) ^ (1 / p.toReal) * lpAntisymmKernelGahlerNorm p q hp ζ := by
  have hb := NormedSpace.BoundedNFunctional.norm_equivOfNNormEquiv_bounds
    (Real.rpow_pos_of_pos zero_lt_two _) (Real.rpow_pos_of_pos zero_lt_two _)
    (fun x ↦ lpGunawanTwoNorm_equiv_lpGahlerTwoNorm (q := q) hp x)
    (lpAntisymmKernelToGunawanDual p q hp ζ)
  have hsymm : NormedSpace.BoundedNFunctional.equivOfNNormEquiv
      (Real.rpow_pos_of_pos zero_lt_two _) (Real.rpow_pos_of_pos zero_lt_two _)
      (fun x ↦ lpGunawanTwoNorm_equiv_lpGahlerTwoNorm (q := q) hp x)
      (lpAntisymmKernelToGunawanDual p q hp ζ) =
      lpAntisymmKernelToGahlerDual p q hp ζ :=
    (lpGahlerDualEquivGunawanDual p q hp).symm_apply_apply _
  rw [hsymm] at hb
  have hpos1 : 0 < (2 : ℝ) ^ ((1 / p.toReal) - 1) := Real.rpow_pos_of_pos zero_lt_two _
  have hpos2 : 0 < (2 : ℝ) ^ (1 / p.toReal) := Real.rpow_pos_of_pos zero_lt_two _
  have hmul1 : (2 : ℝ) ^ ((1 / p.toReal) - 1) * ((2 : ℝ) ^ ((1 / p.toReal) - 1))⁻¹ = 1 :=
    mul_inv_cancel₀ hpos1.ne'
  have hmul2 : (2 : ℝ) ^ (1 / p.toReal) * ((2 : ℝ) ^ (1 / p.toReal))⁻¹ = 1 :=
    mul_inv_cancel₀ hpos2.ne'
  refine ⟨?_, ?_⟩
  · have h2 := mul_le_mul_of_nonneg_left hb.2 hpos1.le
    rw [← mul_assoc, hmul1, one_mul] at h2
    exact h2
  · have h1 := mul_le_mul_of_nonneg_left hb.1 hpos2.le
    rw [← mul_assoc, hmul2, one_mul] at h1
    exact h1

/-- `Z_{[0,1] \times [0,1]}^q` equipped with the Gunawan `2`-dual norm `‖·‖_{Z^q}^H`
(`Corollary 3`), wrapped as a one-field structure so its normed-space instances stay
disjoint from `LpAntisymmKernelSpace p q` and `LpAntisymmKernelGahlerSpace p q hp`. -/
@[ext]
structure LpAntisymmKernelGunawanSpace (_hp : p ≠ ∞) where
  /-- Underlying antisymmetric kernel class in `Z_{[0,1] \times [0,1]}^q`. -/
  toKernel : LpAntisymmKernelSpace p q

instance instZeroLpAntisymmKernelGunawanSpace (hp : p ≠ ∞) :
    Zero (LpAntisymmKernelGunawanSpace p q hp) := ⟨⟨0⟩⟩
instance instAddLpAntisymmKernelGunawanSpace (hp : p ≠ ∞) :
    Add (LpAntisymmKernelGunawanSpace p q hp) := ⟨fun x y ↦ ⟨x.toKernel + y.toKernel⟩⟩
instance instNegLpAntisymmKernelGunawanSpace (hp : p ≠ ∞) :
    Neg (LpAntisymmKernelGunawanSpace p q hp) := ⟨fun x ↦ ⟨-x.toKernel⟩⟩
instance instSubLpAntisymmKernelGunawanSpace (hp : p ≠ ∞) :
    Sub (LpAntisymmKernelGunawanSpace p q hp) := ⟨fun x y ↦ ⟨x.toKernel - y.toKernel⟩⟩
instance instSMulRealLpAntisymmKernelGunawanSpace (hp : p ≠ ∞) :
    SMul ℝ (LpAntisymmKernelGunawanSpace p q hp) := ⟨fun c x ↦ ⟨c • x.toKernel⟩⟩

omit [p.HolderConjugate q] in
@[simp, grind =] theorem toKernel_gunawan_zero (hp : p ≠ ∞) :
    (0 : LpAntisymmKernelGunawanSpace p q hp).toKernel = 0 := by rfl
omit [p.HolderConjugate q] in
@[simp, grind =] theorem toKernel_gunawan_add (hp : p ≠ ∞)
    (x y : LpAntisymmKernelGunawanSpace p q hp) :
    (x + y).toKernel = x.toKernel + y.toKernel := by rfl
omit [p.HolderConjugate q] in
@[simp, grind =] theorem toKernel_gunawan_neg (hp : p ≠ ∞)
    (x : LpAntisymmKernelGunawanSpace p q hp) : (-x).toKernel = -x.toKernel := by rfl
omit [p.HolderConjugate q] in
@[simp, grind =] theorem toKernel_gunawan_sub (hp : p ≠ ∞)
    (x y : LpAntisymmKernelGunawanSpace p q hp) :
    (x - y).toKernel = x.toKernel - y.toKernel := by rfl
omit [p.HolderConjugate q] in
@[simp, grind =] theorem toKernel_gunawan_smul (hp : p ≠ ∞) (c : ℝ)
    (x : LpAntisymmKernelGunawanSpace p q hp) : (c • x).toKernel = c • x.toKernel := by rfl

instance instAddCommGroupLpAntisymmKernelGunawanSpace (hp : p ≠ ∞) :
    AddCommGroup (LpAntisymmKernelGunawanSpace p q hp) where
  add_assoc _ _ _ := by apply LpAntisymmKernelGunawanSpace.ext; exact add_assoc _ _ _
  zero_add _ := by apply LpAntisymmKernelGunawanSpace.ext; exact zero_add _
  add_zero _ := by apply LpAntisymmKernelGunawanSpace.ext; exact add_zero _
  add_comm _ _ := by apply LpAntisymmKernelGunawanSpace.ext; exact add_comm _ _
  nsmul m x := (m : ℝ) • x
  neg_add_cancel _ := by apply LpAntisymmKernelGunawanSpace.ext; exact neg_add_cancel _
  zsmul z x := (z : ℝ) • x
  sub_eq_add_neg _ _ := by apply LpAntisymmKernelGunawanSpace.ext; exact sub_eq_add_neg _ _
  nsmul_zero x := by
    apply LpAntisymmKernelGunawanSpace.ext
    change ((0 : ℕ) : ℝ) • x.toKernel = 0
    simp
  nsmul_succ m x := by
    apply LpAntisymmKernelGunawanSpace.ext
    change ((m + 1 : ℕ) : ℝ) • x.toKernel = (m : ℝ) • x.toKernel + x.toKernel
    push_cast; rw [add_smul, one_smul]
  zsmul_zero' x := by
    apply LpAntisymmKernelGunawanSpace.ext
    change ((0 : ℤ) : ℝ) • x.toKernel = 0
    simp
  zsmul_succ' m x := by
    apply LpAntisymmKernelGunawanSpace.ext
    change ((Int.ofNat (m + 1) : ℤ) : ℝ) • x.toKernel =
      ((Int.ofNat m : ℤ) : ℝ) • x.toKernel + x.toKernel
    rw [Int.ofNat_eq_natCast, Int.ofNat_eq_natCast, Int.cast_natCast, Int.cast_natCast,
      Nat.cast_add, Nat.cast_one, add_smul, one_smul]
  zsmul_neg' m x := by
    apply LpAntisymmKernelGunawanSpace.ext
    change ((Int.negSucc m : ℤ) : ℝ) • x.toKernel =
      -(((m + 1 : ℕ) : ℝ) • x.toKernel)
    rw [Int.cast_negSucc, Nat.cast_add, Nat.cast_one, neg_smul]

instance instModuleLpAntisymmKernelGunawanSpace (hp : p ≠ ∞) :
    Module ℝ (LpAntisymmKernelGunawanSpace p q hp) where
  one_smul _ := by apply LpAntisymmKernelGunawanSpace.ext; simp [one_smul]
  mul_smul _ _ _ := by apply LpAntisymmKernelGunawanSpace.ext; simp [mul_smul]
  smul_zero _ := by apply LpAntisymmKernelGunawanSpace.ext; simp
  zero_smul _ := by apply LpAntisymmKernelGunawanSpace.ext; simp
  smul_add _ _ _ := by apply LpAntisymmKernelGunawanSpace.ext; simp [smul_add]
  add_smul _ _ _ := by apply LpAntisymmKernelGunawanSpace.ext; simp [add_smul]

/-- Underlying linear map sending `LpAntisymmKernelGunawanSpace p q hp` to the Gunawan `2`-dual of
`L^p[0, 1]`. -/
def lpAntisymmKernelGunawanToDualMap (hp : p ≠ ∞) :
    LpAntisymmKernelGunawanSpace p q hp →ₗ[ℝ]
      NormedSpace.BoundedNFunctional (lpGunawanTwoNorm p hp) where
  toFun x := lpAntisymmKernelToGunawanDual p q hp x.toKernel
  map_add' x y := (lpAntisymmKernelToGunawanDual p q hp).map_add x.toKernel y.toKernel
  map_smul' c x := (lpAntisymmKernelToGunawanDual p q hp).map_smul c x.toKernel

@[simp, grind =]
theorem lpAntisymmKernelGunawanToDualMap_apply (hp : p ≠ ∞)
    (x : LpAntisymmKernelGunawanSpace p q hp) :
    lpAntisymmKernelGunawanToDualMap p q hp x =
      lpAntisymmKernelToGunawanDual p q hp x.toKernel := by
  unfold lpAntisymmKernelGunawanToDualMap; rfl

theorem injective_lpAntisymmKernelGunawanToDualMap (hp : p ≠ ∞) :
    Function.Injective (lpAntisymmKernelGunawanToDualMap p q hp) := fun x y h ↦
  LpAntisymmKernelGunawanSpace.ext <|
    injective_lpAntisymmKernelToGunawanDual p q hp <| by
      simpa only [lpAntisymmKernelGunawanToDualMap_apply] using h

instance instNormedAddCommGroupLpAntisymmKernelGunawanSpace (hp : p ≠ ∞) :
    NormedAddCommGroup (LpAntisymmKernelGunawanSpace p q hp) :=
  NormedAddCommGroup.induced (LpAntisymmKernelGunawanSpace p q hp)
    (NormedSpace.BoundedNFunctional (lpGunawanTwoNorm p hp))
    (lpAntisymmKernelGunawanToDualMap p q hp)
    (injective_lpAntisymmKernelGunawanToDualMap p q hp)

instance instNormedSpaceLpAntisymmKernelGunawanSpace (hp : p ≠ ∞) :
    NormedSpace ℝ (LpAntisymmKernelGunawanSpace p q hp) :=
  NormedSpace.induced ℝ (LpAntisymmKernelGunawanSpace p q hp)
    (NormedSpace.BoundedNFunctional (lpGunawanTwoNorm p hp))
    (lpAntisymmKernelGunawanToDualMap p q hp)

@[simp, grind =]
theorem norm_lpAntisymmKernelGunawanSpace (hp : p ≠ ∞)
    (x : LpAntisymmKernelGunawanSpace p q hp) :
    ‖x‖ = lpAntisymmKernelGunawanNorm p q hp x.toKernel := by
  rw [lpAntisymmKernelGunawanNorm_def]
  rfl

/-- **Corollary 4 (isometric linear embedding)**: canonical linear isometry embedding
`(Z_{[0,1] \times [0,1]}^q, ‖·‖_{Z^q}^H)` into the Gunawan `2`-dual space
`NormedSpace.BoundedNFunctional (lpGunawanTwoNorm p hp)`. -/
def lpAntisymmKernelToGunawanDualLI (hp : p ≠ ∞) :
    LpAntisymmKernelGunawanSpace p q hp →ₗᵢ[ℝ]
      NormedSpace.BoundedNFunctional (lpGunawanTwoNorm p hp) where
  toLinearMap := lpAntisymmKernelGunawanToDualMap p q hp
  norm_map' _ := rfl

@[simp, grind =]
theorem lpAntisymmKernelToGunawanDualLI_apply (hp : p ≠ ∞)
    (x : LpAntisymmKernelGunawanSpace p q hp) :
    lpAntisymmKernelToGunawanDualLI p q hp x = lpAntisymmKernelToGunawanDual p q hp x.toKernel := by
  unfold lpAntisymmKernelToGunawanDualLI lpAntisymmKernelGunawanToDualMap; rfl

end GahlerAndGunawanCorollaries

/-! ### Non-Vacuity Witness in `Z^q` -/

section NonVacuityWitness

/-- Antisymmetric Haar kernel `θ_Haar(u, v) = h₀(u) h₁(v) - h₁(u) h₀(v)` on `[0, 1] × [0, 1]`. -/
def haarAntisymmKernel (z : I × I) : ℝ :=
  TauCeti.unitInterval.haarFun 0 z.1 * TauCeti.unitInterval.haarFun 1 z.2 -
    TauCeti.unitInterval.haarFun 1 z.1 * TauCeti.unitInterval.haarFun 0 z.2

theorem isAntisymmKernel_haarAntisymmKernel : IsAntisymmKernel haarAntisymmKernel := by
  intro u v; simp [haarAntisymmKernel]

private lemma abs_haarAntisymmKernel_le_two (z : I × I) : |haarAntisymmKernel z| ≤ 2 := by
  have h1 : ∀ u : I, |TauCeti.unitInterval.haarFun 1 u| ≤ 1 := fun u ↦ by
    simpa only [Real.norm_eq_abs] using TauCeti.unitInterval.norm_haarFun_le 1 u
  have h0 : TauCeti.unitInterval.haarFun 0 = 1 := TauCeti.unitInterval.haarFun_zero
  simp only [haarAntisymmKernel, h0, Pi.one_apply, one_mul, mul_one]
  exact (abs_sub _ _).trans (by linarith [h1 z.2, h1 z.1])

private lemma measurable_haarAntisymmKernel : Measurable haarAntisymmKernel := by
  have h0 : Measurable (TauCeti.unitInterval.haarFun 0) :=
    TauCeti.unitInterval.measurable_haarFun 0
  have h1 : Measurable (TauCeti.unitInterval.haarFun 1) :=
    TauCeti.unitInterval.measurable_haarFun 1
  exact ((h0.comp measurable_fst).mul (h1.comp measurable_snd)).sub
    ((h1.comp measurable_fst).mul (h0.comp measurable_snd))

theorem isLpKernelInfty_haarAntisymmKernel : IsLpKernelInfty haarAntisymmKernel :=
  (isLpKernelInfty_iff_measurable_memLp haarAntisymmKernel).mpr
    ⟨measurable_haarAntisymmKernel, memLp_top_of_bound
      measurable_haarAntisymmKernel.aestronglyMeasurable 2
      (Eventually.of_forall fun z ↦ by
        rw [Real.norm_eq_abs]; exact abs_haarAntisymmKernel_le_two z)⟩

private lemma integrable_mul_haarAntisymmKernel {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (x : Lp ℝ p (volume : Measure I)) (v : I) :
    Integrable (fun u : I ↦ x u * haarAntisymmKernel (u, v)) volume := by
  have hx_int : Integrable (x : I → ℝ) volume := (Lp.memLp x).integrable (Fact.out : 1 ≤ p)
  refine (hx_int.norm.const_mul 2).mono' ?_ ?_
  · exact ((Lp.stronglyMeasurable x).measurable.mul
      (measurable_haarAntisymmKernel.comp
        (measurable_id.prodMk measurable_const))).aestronglyMeasurable
  · refine Eventually.of_forall fun u ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, mul_comm 2]
    exact mul_le_mul_of_nonneg_left (abs_haarAntisymmKernel_le_two (u, v)) (abs_nonneg _)

private lemma stronglyMeasurable_lpKernelIntegral_haar {p : ℝ≥0∞}
    (x : Lp ℝ p (volume : Measure I)) :
    StronglyMeasurable (lpKernelIntegral haarAntisymmKernel x) := by
  have hprod : StronglyMeasurable (fun z : I × I ↦ x z.2 * haarAntisymmKernel (z.2, z.1)) :=
    ((Lp.stronglyMeasurable x).comp_measurable measurable_snd).mul
      (measurable_haarAntisymmKernel.comp
        (measurable_snd.prodMk measurable_fst)).stronglyMeasurable
  exact hprod.integral_prod_right

private lemma abs_lpKernelIntegral_haar_le {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (x : Lp ℝ p (volume : Measure I)) (v : I) :
    |lpKernelIntegral haarAntisymmKernel x v| ≤ 2 * ‖x‖ := by
  have hx_int : Integrable (x : I → ℝ) volume := (Lp.memLp x).integrable (Fact.out : 1 ≤ p)
  rw [lpKernelIntegral_def, ← Real.norm_eq_abs]
  calc ‖∫ u : I, x u * haarAntisymmKernel (u, v)‖
      ≤ ∫ u : I, ‖x u * haarAntisymmKernel (u, v)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ u : I, 2 * ‖x u‖ := by
        refine integral_mono (integrable_mul_haarAntisymmKernel x v).norm
          (hx_int.norm.const_mul 2) fun u ↦ ?_
        rw [Real.norm_eq_abs, abs_mul, mul_comm 2, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (abs_haarAntisymmKernel_le_two (u, v)) (abs_nonneg _)
    _ = 2 * ∫ u : I, ‖x u‖ := integral_const_mul _ _
    _ ≤ 2 * ‖x‖ := by
        refine mul_le_mul_of_nonneg_left ?_ zero_le_two
        have h1 : eLpNorm (x : I → ℝ) 1 volume ≤ eLpNorm (x : I → ℝ) p volume := by
          simpa using eLpNorm_le_eLpNorm_of_exponent_le (μ := (volume : Measure I))
            (f := (x : I → ℝ)) (Fact.out : 1 ≤ p)
        have hr := ENNReal.toReal_mono (Lp.eLpNorm_ne_top x) h1
        rw [eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable x),
          ← integral_norm_eq_lintegral_eNorm (Lp.aestronglyMeasurable x),
          ← Lp.norm_def] at hr
        exact hr

theorem isLpKernel_haarAntisymmKernel (p q : ℝ≥0∞) [Fact (1 ≤ p)] :
    IsLpKernel p q haarAntisymmKernel := by
  refine ⟨measurable_haarAntisymmKernel, fun x ↦ ?_, ⟨2, zero_le_two, fun x ↦ ?_⟩⟩
  · have hmem_top : MemLp (lpKernelIntegral haarAntisymmKernel x) ∞ volume :=
      memLp_top_of_bound (stronglyMeasurable_lpKernelIntegral_haar x).aestronglyMeasurable
        (2 * ‖x‖) (Eventually.of_forall (abs_lpKernelIntegral_haar_le x))
    exact ⟨Eventually.of_forall (integrable_mul_haarAntisymmKernel x),
      hmem_top.mono_exponent le_top⟩
  · have htop : eLpNorm (lpKernelIntegral haarAntisymmKernel x) ∞ volume ≤
        ENNReal.ofReal (2 * ‖x‖) := by
      rw [eLpNorm_exponent_top (stronglyMeasurable_lpKernelIntegral_haar x).aestronglyMeasurable,
        eLpNormEssSup_eq_essSup_eNorm]
      refine essSup_le_of_ae_le _ (Eventually.of_forall fun v ↦ ?_)
      dsimp only
      rw [Real.eNorm_eq_ofReal_abs,
        ENNReal.ofReal_le_ofReal_iff (mul_nonneg zero_le_two (norm_nonneg x))]
      exact abs_lpKernelIntegral_haar_le x v
    have hq : eLpNorm (lpKernelIntegral haarAntisymmKernel x) q volume ≤
        eLpNorm (lpKernelIntegral haarAntisymmKernel x) ∞ volume := by
      simpa using eLpNorm_le_eLpNorm_of_exponent_le (μ := (volume : Measure I))
        (f := lpKernelIntegral haarAntisymmKernel x) le_top
    have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hq.trans htop)
    rwa [ENNReal.toReal_ofReal (mul_nonneg zero_le_two (norm_nonneg x))] at hr

/-- Non-vacuity witness for Corollaries 1--4: the antisymmetric Haar kernel class in
`LpAntisymmKernelSpace p q` has strictly positive `Y^q`, Gähler `2`-dual, and Gunawan `2`-dual
norms for every `1 ≤ p < ∞`. -/
theorem haarAntisymmKernel_norms_pos (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    [p.HolderConjugate q] (hp : p ≠ ∞) :
    let θ₀ : lpKernelSubmodule p q :=
      ⟨haarAntisymmKernel, (mem_lpKernelSubmodule_iff p q).mpr (isLpKernel_haarAntisymmKernel p q)⟩
    let ζ : LpAntisymmKernelSpace p q :=
      ⟨Submodule.Quotient.mk θ₀,
        (mem_lpAntisymmKernelSubmodule_iff p q).mpr ⟨θ₀, isAntisymmKernel_haarAntisymmKernel, rfl⟩⟩
    0 < ‖ζ‖ ∧ 0 < lpAntisymmKernelGahlerNorm p q hp ζ ∧
      0 < lpAntisymmKernelGunawanNorm p q hp ζ := by
  intro θ₀ ζ
  have hnorm_pos : 0 < ‖ζ‖ := by
    rw [norm_pos_iff]
    intro h0
    have hae : haarAntisymmKernel =ᵐ[volume] 0 :=
      ae_eq_zero_of_lpKernelNormFun_eq_zero (p := p) (q := q) θ₀
        (by
          have hn : ‖(Submodule.Quotient.mk θ₀ : LpKernelSpace p q)‖ = 0 := by
            change ‖(ζ : LpKernelSpace p q)‖ = 0
            rw [congrArg Subtype.val h0, ZeroMemClass.coe_zero, norm_zero]
          rwa [norm_mk_lpKernelSpace] at hn)
    have hvol2 : (volume : Measure I) (TauCeti.unitInterval.dyadicCell 2) ≠ 0 := by
      rw [TauCeti.unitInterval.volume_dyadicCell (by omega : 0 < 2)]
      exact ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)
    have hvol3 : (volume : Measure I) (TauCeti.unitInterval.dyadicCell 3) ≠ 0 := by
      rw [TauCeti.unitInterval.volume_dyadicCell (by omega : 0 < 3)]
      exact ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)
    have hprod_ne : (volume : Measure (I × I))
        (TauCeti.unitInterval.dyadicCell 2 ×ˢ TauCeti.unitInterval.dyadicCell 3) ≠ 0 := by
      rw [Measure.volume_eq_prod I I, Measure.prod_prod]
      exact mul_ne_zero hvol2 hvol3
    have hex : ∃ z ∈ TauCeti.unitInterval.dyadicCell 2 ×ˢ TauCeti.unitInterval.dyadicCell 3,
        haarAntisymmKernel z = 0 := by
      by_contra! h
      exact hprod_ne (measure_mono_null (fun z hz ↦ h z hz) (ae_iff.mp hae))
    obtain ⟨z, ⟨hz2, hz3⟩, hzero⟩ := hex
    simp only [haarAntisymmKernel, TauCeti.unitInterval.haarFun_zero, Pi.one_apply, one_mul,
      mul_one, TauCeti.unitInterval.haarFun_eq_one zero_lt_one hz2,
      TauCeti.unitInterval.haarFun_eq_neg_one zero_lt_one hz3] at hzero
    norm_num at hzero
  have hG : 0 < lpAntisymmKernelGahlerNorm p q hp ζ :=
    lt_of_lt_of_le (mul_pos (by positivity) hnorm_pos) (lpAntisymmKernelGahlerNorm_equiv p q hp ζ).1
  have hH : 0 < lpAntisymmKernelGunawanNorm p q hp ζ :=
    lt_of_lt_of_le (mul_pos (Real.rpow_pos_of_pos zero_lt_two _) hG)
      (lpAntisymmKernelGunawanNorm_equiv p q hp ζ).1
  exact ⟨hnorm_pos, hG, hH⟩

end NonVacuityWitness

end Papers.arxiv_2106_04394

end
