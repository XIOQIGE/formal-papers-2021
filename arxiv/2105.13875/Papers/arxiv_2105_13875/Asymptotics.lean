module

/- Source paper attribution (adapted work):
   Adapted from: Prabh Simrat Kaur, Subhash Chand Bhoria, Pramod Eyyunni, and Bibekananda Maji,
   "Minimal excludant over partitions into distinct parts", arXiv:2105.13875,
   https://arxiv.org/abs/2105.13875. Copyright (c) 2021 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5
   of CC BY 4.0). Modifications: AI-generated Lean 4 formalization adapted from the source
   preprint; no endorsement by the original authors is implied.
-/

public import PaperLib.Analysis.Asymptotics.Tauberian.Ingham
public import PaperLib.NumberTheory.QSeries.EtaAsymptotics
public import Papers.arxiv_2105_13875.Excludants
public import Papers.arxiv_2105_13875.GeneratingFunctions

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Asymptotic Formula for $\sigma_d\mathrm{mex}(n)$ and Ingham's Tauberian Theorem

This module formalizes Theorem 2.2 (``) of
Kaur--Bhoria--Eyyunni--Maji (`arXiv:2105.13875`):
$$\sigma_d\mathrm{mex}(n) \sim \frac{\exp\left(\pi \sqrt{\frac{n}{3}}\right)}{2 (3 n^3)^{1/4}}
  \qquad \text{as } n \to \infty,$$
together with the supporting asymptotic results from Section 4.2:
- the Hardy--Ramanujan--Hua asymptotic for distinct-part partitions
  $|\mathcal{D}(n)| \sim \frac{\exp(\pi\sqrt{n/3})}{4 (3 n^3)^{1/4}}$,
- the fixed-index asymptotics $p_d(n, i) \sim 2^{-i} |\mathcal{D}(n)|$ and
  $\mathcal{D}_i(n) \sim 2^{-i} |\mathcal{D}(n)|$ for every $i \ge 0$,
- the Stolz-sector version of Ingham's Tauberian theorem (Proposition `\ref{Ingham}`,
  `Papers.arxiv_2105_13875.isEquivalent_of_stolz_powerSeries_exp_inv`, recalling
  `Asymptotics.isEquivalent_of_stolz_powerSeries_exp_inv`) and its real-axis sharpness
  counterexample `Papers.arxiv_2105_13875.ingham_real_axis_counterexample` (see
  `README.md#formalization-notes`).

The proof of Theorem `\ref{asym_sigma_d_mex}` proceeds unconditionally in Lean with standard
axioms by applying `Papers.arxiv_2105_13875.isEquivalent_of_stolz_powerSeries_exp_inv` to each
fixed-index sequence $n \mapsto p_d(n, i)$, deducing $\mathcal{D}_i(n) \sim 2^{-i} |\mathcal{D}(n)|$
for every fixed $i$, and combining this with the exact geometric tail bound
$2^K \sum_{i = K}^{n} \mathcal{D}_i(n) \le 2 |\mathcal{D}(n)| + 2^K$ from `Excludants.lean`.

## Main declarations

- `Papers.arxiv_2105_13875.isEquivalent_of_stolz_powerSeries_exp_inv`:
  Stolz-sector power-series form of Ingham's Tauberian theorem (Proposition `\ref{Ingham}`,
  repaired).
- `Papers.arxiv_2105_13875.isEquivalent_card_distincts`:
  $(|\mathcal{D}(n)| : \mathbb{R}) \sim \frac{\exp(\pi\sqrt{n/3})}{4 (3 n^3)^{1/4}}$.
- `Papers.arxiv_2105_13875.isEquivalent_distinctCountMinPartGt`: for every $i \in \mathbb{N}$,
  $(p_d(n, i) : \mathbb{R}) \sim 2^{-i} \frac{\exp(\pi\sqrt{n/3})}{4 (3 n^3)^{1/4}}$.
- `Papers.arxiv_2105_13875.isEquivalent_distinctCountMexGt`: for every $i \in \mathbb{N}$,
  $(\mathcal{D}_i(n) : \mathbb{R}) \sim 2^{-i} \frac{\exp(\pi\sqrt{n/3})}{4 (3 n^3)^{1/4}}$.
- `Papers.arxiv_2105_13875.isEquivalent_sigmaDMex`: Theorem `\ref{asym_sigma_d_mex}`:
  $(\sigma_d\mathrm{mex}(n) : \mathbb{R}) \sim \frac{\exp(\pi\sqrt{n/3})}{2 (3 n^3)^{1/4}}$.
- `Papers.arxiv_2105_13875.ingham_real_axis_counterexample`: counterexample witnessing the missing
  Stolz-sector hypothesis in Proposition `\ref{Ingham}` (see `README.md#formalization-notes`).

## Source correspondence

Corresponds to Section 2 (``) and Section 4.2 (``,
`\eqref{dedekind}`, `\eqref{asym_distinct}`) of `main.tex`
(`arXiv:2105.13875`):
- Theorem `\ref{asym_sigma_d_mex}`: `Papers.arxiv_2105_13875.isEquivalent_sigmaDMex`.
- Proposition `\ref{Ingham}` (repaired with Stolz-sector hypothesis):
  `Papers.arxiv_2105_13875.isEquivalent_of_stolz_powerSeries_exp_inv`
  (recalling `Asymptotics.isEquivalent_of_stolz_powerSeries_exp_inv`).
- Proposition `\ref{Ingham}` (real-axis counterexample):
  `Papers.arxiv_2105_13875.ingham_real_axis_counterexample`.
- `\eqref{dedekind}`: `QSeries.isEquivalent_inv_qPochhammerInf_exp_neg`.
- `\eqref{asym_distinct}`: `QSeries.isEquivalent_qPochhammerInf_neg_exp_neg`.

## Formalization Notes

Proposition `\ref{Ingham}` (Section 4.2) omits the complex Stolz-sector (uniformity in
$|\mathrm{Im}\,z| \le \Delta\,\mathrm{Re}\,z$) hypothesis required by Ingham's 1941 Tauberian
theorem; `Papers.arxiv_2105_13875.ingham_real_axis_counterexample` records the real-axis
counterexample (see `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2105_13875

open Asymptotics Filter Nat.Partition
open scoped Topology Finset

/-! ### Proposition `\ref{Ingham}`: Stolz-Sector Form of Ingham's Tauberian Theorem -/

/-- **Proposition `\ref{Ingham}` (repaired with Stolz-sector uniformity)**:
If $R : \mathbb{N} \to \mathbb{R}$ is nonnegative and monotone with
$\sum_{n=0}^{\infty} R(n) r^n < \infty$ for all $r \in (0, 1)$, and
$\sum_{n=0}^{\infty} R(n) (\mathrm{e}^{-z})^n \sim \rho z^{\tau} \mathrm{e}^{\xi / z}$
as $z \to 0$ inside every Stolz sector $\Sigma_{\Delta}$ ($\Delta > 0$) with $\rho, \xi > 0$,
then
$$R(n) \sim \frac{\rho\,\xi^{(2\tau + 1)/4}}{2 \sqrt{\pi}\,n^{(2\tau + 3)/4}}\,
\mathrm{e}^{2\sqrt{\xi n}} \qquad (n \to \infty).$$ -/
theorem isEquivalent_of_stolz_powerSeries_exp_inv
    {R : ℕ → ℝ} (hR_nonneg : ∀ n, 0 ≤ R n) (hR_mono : Monotone R)
    (hR_sum : ∀ r ∈ Set.Ioo (0 : ℝ) 1, Summable fun n : ℕ ↦ R n * r ^ n)
    {ρ τ ξ : ℝ} (hρ : 0 < ρ) (hξ : 0 < ξ)
    (hT : ∀ Δ > 0,
      (fun z : ℂ ↦ ∑' n : ℕ, (R n : ℂ) * (Complex.exp (-z)) ^ n) ~[𝓝[stolzSector Δ] 0]
        (fun z : ℂ ↦ (ρ : ℂ) * z ^ (τ : ℂ) * Complex.exp ((ξ : ℂ) / z))) :
    R ~[atTop] fun n : ℕ ↦
      ρ * ξ ^ ((2 * τ + 1) / 4) / (2 * Real.sqrt Real.pi * (n : ℝ) ^ ((2 * τ + 3) / 4)) *
        Real.exp (2 * Real.sqrt (ξ * n)) :=
  Asymptotics.isEquivalent_of_stolz_powerSeries_exp_inv hR_nonneg hR_mono hR_sum hρ hξ hT

/-! ### Auxiliary Asymptotic Constants and Algebraic Simplifications -/

private noncomputable def distinctAsympModel (n : ℕ) : ℝ :=
  Real.exp (Real.pi * Real.sqrt ((n : ℝ) / 3)) / (4 * ((3 : ℝ) * (n : ℝ) ^ 3) ^ ((1 : ℝ) / 4))

private lemma distinctAsympModel_pos {n : ℕ} (hn : 1 ≤ n) : 0 < distinctAsympModel n := by
  dsimp only [distinctAsympModel]
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  positivity

private lemma ingham_output_eq_distinctAsympModel (i : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    ((2 : ℝ) ^ i)⁻¹ * (Real.sqrt 2)⁻¹ * (Real.pi ^ 2 / 12) ^ ((2 * (0 : ℝ) + 1) / 4) /
        (2 * Real.sqrt Real.pi * (n : ℝ) ^ ((2 * (0 : ℝ) + 3) / 4)) *
        Real.exp (2 * Real.sqrt (Real.pi ^ 2 / 12 * (n : ℝ))) =
      ((2 : ℝ) ^ i)⁻¹ * distinctAsympModel n := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hpi : 0 < Real.pi := Real.pi_pos
  have hexp : 2 * Real.sqrt (Real.pi ^ 2 / 12 * (n : ℝ)) = Real.pi * Real.sqrt ((n : ℝ) / 3) := by
    have h1 : Real.pi ^ 2 / 12 * (n : ℝ) = (Real.pi / 2) ^ 2 * ((n : ℝ) / 3) := by ring
    rw [h1, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    ring
  rw [hexp]
  dsimp only [distinctAsympModel]
  have hpow1 : (2 * (0 : ℝ) + 1) / 4 = 1 / 4 := by norm_num
  have hpow3 : (2 * (0 : ℝ) + 3) / 4 = 3 / 4 := by norm_num
  rw [hpow1, hpow3]
  have hcoeff : (Real.sqrt 2)⁻¹ * (Real.pi ^ 2 / 12) ^ ((1 : ℝ) / 4) /
        (2 * Real.sqrt Real.pi * (n : ℝ) ^ ((3 : ℝ) / 4)) =
      1 / (4 * ((3 : ℝ) * (n : ℝ) ^ 3) ^ ((1 : ℝ) / 4)) := by
    have hposL : 0 < (Real.sqrt 2)⁻¹ * (Real.pi ^ 2 / 12) ^ ((1 : ℝ) / 4) /
        (2 * Real.sqrt Real.pi * (n : ℝ) ^ ((3 : ℝ) / 4)) := by positivity
    have hposR : 0 < 1 / (4 * ((3 : ℝ) * (n : ℝ) ^ 3) ^ ((1 : ℝ) / 4)) := by positivity
    have h4 : ((Real.sqrt 2)⁻¹ * (Real.pi ^ 2 / 12) ^ ((1 : ℝ) / 4) /
          (2 * Real.sqrt Real.pi * (n : ℝ) ^ ((3 : ℝ) / 4))) ^ (4 : ℕ) =
        (1 / (4 * ((3 : ℝ) * (n : ℝ) ^ 3) ^ ((1 : ℝ) / 4))) ^ (4 : ℕ) := by
      have hrpow4 : ∀ x : ℝ, 0 ≤ x → (x ^ ((1 : ℝ) / 4)) ^ (4 : ℕ) = x := fun x hx ↦ by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
        norm_num
      have hrpow34 : ((n : ℝ) ^ ((3 : ℝ) / 4)) ^ (4 : ℕ) = (n : ℝ) ^ 3 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]
        norm_num
      have hsq2 : (Real.sqrt 2) ^ (4 : ℕ) = 4 := by
        have : (Real.sqrt 2) ^ (4 : ℕ) = ((Real.sqrt 2) ^ 2) ^ 2 := by ring
        rw [this, Real.sq_sqrt (by norm_num)]; norm_num
      have hsqpi : (Real.sqrt Real.pi) ^ (4 : ℕ) = Real.pi ^ 2 := by
        have : (Real.sqrt Real.pi) ^ (4 : ℕ) = ((Real.sqrt Real.pi) ^ 2) ^ 2 := by ring
        rw [this, Real.sq_sqrt hpi.le]
      rw [div_pow, mul_pow, inv_pow, mul_pow, mul_pow, div_pow, one_pow, mul_pow,
        hsq2, hrpow4 _ (by positivity), hsqpi, hrpow34, hrpow4 _ (by positivity)]
      field_simp [hpi.ne', hn0.ne']
      ring
    exact (pow_left_inj₀ hposL.le hposR.le (by norm_num : (4 : ℕ) ≠ 0)).mp h4
  calc ((2 : ℝ) ^ i)⁻¹ * (Real.sqrt 2)⁻¹ * (Real.pi ^ 2 / 12) ^ ((1 : ℝ) / 4) /
        (2 * Real.sqrt Real.pi * (n : ℝ) ^ ((3 : ℝ) / 4)) *
        Real.exp (Real.pi * Real.sqrt ((n : ℝ) / 3))
      = ((2 : ℝ) ^ i)⁻¹ *
          ((Real.sqrt 2)⁻¹ * (Real.pi ^ 2 / 12) ^ ((1 : ℝ) / 4) /
            (2 * Real.sqrt Real.pi * (n : ℝ) ^ ((3 : ℝ) / 4))) *
          Real.exp (Real.pi * Real.sqrt ((n : ℝ) / 3)) := by ring
    _ = ((2 : ℝ) ^ i)⁻¹ * (1 / (4 * ((3 : ℝ) * (n : ℝ) ^ 3) ^ ((1 : ℝ) / 4))) *
          Real.exp (Real.pi * Real.sqrt ((n : ℝ) / 3)) := by rw [hcoeff]
    _ = ((2 : ℝ) ^ i)⁻¹ *
          (Real.exp (Real.pi * Real.sqrt ((n : ℝ) / 3)) /
            (4 * ((3 : ℝ) * (n : ℝ) ^ 3) ^ ((1 : ℝ) / 4))) := by ring

private lemma isEquivalent_distinctAsympModel_sub (t : ℕ) :
    (fun n : ℕ ↦ distinctAsympModel (n - t)) ~[atTop] distinctAsympModel := by
  rw [isEquivalent_iff_tendsto_one (eventually_ge_atTop 1 |>.mono fun n hn ↦
    (distinctAsympModel_pos hn).ne')]
  have hexp_lim : Tendsto
      (fun n : ℕ ↦ Real.exp (Real.pi * Real.sqrt (((n - t : ℕ) : ℝ) / 3)) /
        Real.exp (Real.pi * Real.sqrt ((n : ℝ) / 3))) atTop (𝓝 1) := by
    have hdiff : Tendsto
        (fun n : ℕ ↦ Real.pi * Real.sqrt (((n - t : ℕ) : ℝ) / 3) -
          Real.pi * Real.sqrt ((n : ℝ) / 3)) atTop (𝓝 0) := by
      have hbound : ∀ᶠ n : ℕ in atTop,
          ‖Real.pi * Real.sqrt (((n - t : ℕ) : ℝ) / 3) -
            Real.pi * Real.sqrt ((n : ℝ) / 3)‖ ≤
          Real.pi * ((t : ℝ) / 3) / Real.sqrt ((n : ℝ) / 3) := by
        refine eventually_atTop.mpr ⟨t + 1, fun n hn ↦ ?_⟩
        have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
        have hnt_le : ((n - t : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (Nat.sub_le n t)
        have hnt_eq : ((n - t : ℕ) : ℝ) = (n : ℝ) - (t : ℝ) := Nat.cast_sub (by omega)
        have hsq_pos : 0 < Real.sqrt ((n : ℝ) / 3) := Real.sqrt_pos.mpr (by positivity)
        have hsum_pos : 0 < Real.sqrt (((n - t : ℕ) : ℝ) / 3) + Real.sqrt ((n : ℝ) / 3) :=
          add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) hsq_pos
        have hsq_le : Real.sqrt (((n - t : ℕ) : ℝ) / 3) ≤ Real.sqrt ((n : ℝ) / 3) :=
          Real.sqrt_le_sqrt (by linarith)
        have hrat : Real.sqrt ((n : ℝ) / 3) - Real.sqrt (((n - t : ℕ) : ℝ) / 3) =
            ((t : ℝ) / 3) / (Real.sqrt (((n - t : ℕ) : ℝ) / 3) + Real.sqrt ((n : ℝ) / 3)) := by
          rw [eq_div_iff hsum_pos.ne']
          have h1 : (Real.sqrt ((n : ℝ) / 3) - Real.sqrt (((n - t : ℕ) : ℝ) / 3)) *
              (Real.sqrt (((n - t : ℕ) : ℝ) / 3) + Real.sqrt ((n : ℝ) / 3)) =
              (Real.sqrt ((n : ℝ) / 3)) ^ 2 - (Real.sqrt (((n - t : ℕ) : ℝ) / 3)) ^ 2 := by ring
          rw [h1, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), hnt_eq]
          ring
        rw [Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg (by
          have := Real.pi_pos; nlinarith), ← mul_sub, hrat, ← mul_div_assoc]
        exact div_le_div_of_nonneg_left (by positivity) hsq_pos
          (le_add_of_nonneg_left (Real.sqrt_nonneg _))
      have hzero : Tendsto (fun n : ℕ ↦ Real.pi * ((t : ℝ) / 3) / Real.sqrt ((n : ℝ) / 3))
          atTop (𝓝 0) := by
        have hsq_atTop : Tendsto (fun n : ℕ ↦ Real.sqrt ((n : ℝ) / 3)) atTop atTop :=
          (Real.tendsto_sqrt_atTop).comp
            (tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num))
        exact tendsto_const_nhds.div_atTop hsq_atTop
      exact squeeze_zero_norm' hbound hzero
    have hexp0 : Tendsto
        (fun n : ℕ ↦ Real.exp (Real.pi * Real.sqrt (((n - t : ℕ) : ℝ) / 3) -
          Real.pi * Real.sqrt ((n : ℝ) / 3))) atTop (𝓝 (Real.exp 0)) :=
      (Real.continuous_exp.tendsto 0).comp hdiff
    rw [Real.exp_zero] at hexp0
    exact hexp0.congr fun n ↦ Real.exp_sub _ _
  have hpoly_lim : Tendsto
      (fun n : ℕ ↦ ((3 : ℝ) * (n : ℝ) ^ 3) ^ ((1 : ℝ) / 4) /
        ((3 : ℝ) * ((n - t : ℕ) : ℝ) ^ 3) ^ ((1 : ℝ) / 4)) atTop (𝓝 1) := by
    have hratio : Tendsto (fun n : ℕ ↦ ((n - t : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
      have hsub : Tendsto (fun n : ℕ ↦ 1 - (t : ℝ) / (n : ℝ)) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
      rw [sub_zero] at hsub
      refine hsub.congr' (eventually_atTop.mpr ⟨t + 1, fun n hn ↦ ?_⟩)
      dsimp only
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [Nat.cast_sub (by omega), sub_div, div_self hn0]
    have hpow : Tendsto (fun n : ℕ ↦ ((((n - t : ℕ) : ℝ) / (n : ℝ)) ^ (3 : ℕ)) ^ ((1 : ℝ) / 4))
        atTop (𝓝 ((1 ^ (3 : ℕ) : ℝ) ^ ((1 : ℝ) / 4))) :=
      ((Real.continuousAt_rpow_const _ _ (Or.inl (by norm_num))).tendsto).comp (hratio.pow 3)
    simp only [one_pow, Real.one_rpow] at hpow
    have hinv := hpow.inv₀ one_ne_zero
    rw [inv_one] at hinv
    refine hinv.congr' (eventually_atTop.mpr ⟨t + 1, fun n hn ↦ ?_⟩)
    dsimp only
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hnt0 : (0 : ℝ) < (n - t : ℕ) := Nat.cast_pos.mpr (by omega)
    rw [div_pow, Real.div_rpow (by positivity) (by positivity), inv_div,
      Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3) (by positivity),
      Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3) (by positivity)]
    field_simp [(Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 3) _).ne']
  have hprod := hexp_lim.mul hpoly_lim
  rw [mul_one] at hprod
  refine hprod.congr' (eventually_atTop.mpr ⟨t + 1, fun n hn ↦ ?_⟩)
  dsimp only [Pi.div_apply, distinctAsympModel]
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hnt0 : (0 : ℝ) < (n - t : ℕ) := Nat.cast_pos.mpr (by omega)
  field_simp [(Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < 3 * (n : ℝ) ^ 3) _).ne',
    (Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < 3 * ((n - t : ℕ) : ℝ) ^ 3) _).ne']

private lemma tendsto_finset_sum_real {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ} {l : ι → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (l i))) :
    Tendsto (fun n : ℕ ↦ ∑ i ∈ s, f i n) atTop (𝓝 (∑ i ∈ s, l i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-! ### Fixed-Index Asymptotics for $p_d(n, i)$ and $\mathcal{D}_i(n)$ via Ingham's Theorem -/

/-- **Fixed-index distinct-part asymptotic**: for every $i \in \mathbb{N}$,
$$p_d(n, i) \sim \frac{1}{2^i} \frac{\exp\left(\pi \sqrt{\frac{n}{3}}\right)}{4 (3 n^3)^{1/4}}
  \qquad (n \to \infty).$$ -/
theorem isEquivalent_distinctCountMinPartGt (i : ℕ) :
    (fun n : ℕ ↦ (distinctCountMinPartGt n i : ℝ)) ~[atTop]
      (fun n : ℕ ↦ ((2 : ℝ) ^ i)⁻¹ *
        (Real.exp (Real.pi * Real.sqrt ((n : ℝ) / 3)) /
          (4 * ((3 : ℝ) * (n : ℝ) ^ 3) ^ ((1 : ℝ) / 4)))) := by
  let R : ℕ → ℝ := fun n ↦ if n = 0 then 0 else (distinctCountMinPartGt n i : ℝ)
  have hR_nonneg : ∀ n : ℕ, 0 ≤ R n := fun n ↦ by
    dsimp only [R]; split_ifs <;> positivity
  have hR_mono : Monotone R := by
    refine monotone_nat_of_le_succ fun n ↦ ?_
    dsimp only [R]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · simp only [hn.ne', Nat.succ_ne_zero, ite_false]
      exact_mod_cast distinctCountMinPartGt_le_succ hn
  have hR_sum : ∀ r ∈ Set.Ioo (0 : ℝ) 1, Summable fun n : ℕ ↦ R n * r ^ n := fun r hr ↦ by
    have hsum := summable_distinctCountMinPartGt_mul_pow (𝕜 := ℝ) i
      (by rw [Real.norm_eq_abs, abs_of_pos hr.1]; exact hr.2)
    refine hsum.congr_cofinite ?_
    rw [Filter.EventuallyEq, Filter.eventually_cofinite]
    refine (Set.finite_singleton (0 : ℕ)).subset fun n hn ↦ ?_
    rw [Set.mem_singleton_iff]
    by_contra hn0
    exact hn (by simp [R, hn0])
  have hT : ∀ Δ > 0,
      (fun z : ℂ ↦ ∑' n : ℕ, (R n : ℂ) * (Complex.exp (-z)) ^ n) ~[𝓝[stolzSector Δ] 0]
        (fun z : ℂ ↦
          ((((2 : ℝ) ^ i)⁻¹ * (Real.sqrt 2)⁻¹ : ℝ) : ℂ) * z ^ ((0 : ℝ) : ℂ) *
            Complex.exp ((((Real.pi ^ 2 / 12 : ℝ) : ℂ)) / z)) := by
    intro Δ hΔ
    have hev_eq : (fun z : ℂ ↦ ∑' n : ℕ, (R n : ℂ) * (Complex.exp (-z)) ^ n) =ᶠ[𝓝[stolzSector Δ] 0]
        (fun z : ℂ ↦
          TauCeti.qPochhammerInf (-Complex.exp (-z)) (Complex.exp (-z)) /
            TauCeti.qPochhammer (-Complex.exp (-z)) (Complex.exp (-z)) i - 1) := by
      filter_upwards [self_mem_nhdsWithin] with z hz
      have hre : 0 < z.re := hz.1
      have hq : ‖Complex.exp (-z)‖ < 1 := by
        rw [Complex.norm_exp, Complex.neg_re, Real.exp_lt_one_iff]; linarith
      have hsum_full := summable_distinctCountMinPartGt_mul_pow (𝕜 := ℂ) i hq
      have hsum_R : Summable fun n : ℕ ↦ (R n : ℂ) * (Complex.exp (-z)) ^ n := by
        refine hsum_full.congr_cofinite ?_
        rw [Filter.EventuallyEq, Filter.eventually_cofinite]
        refine (Set.finite_singleton (0 : ℕ)).subset fun n hn ↦ ?_
        rw [Set.mem_singleton_iff]
        by_contra hn0
        exact hn (by simp [R, hn0])
      have hdiff : (∑' n : ℕ, (R n : ℂ) * (Complex.exp (-z)) ^ n) =
          (∑' n : ℕ, (distinctCountMinPartGt n i : ℂ) * (Complex.exp (-z)) ^ n) - 1 := by
        rw [hsum_R.tsum_eq_zero_add, hsum_full.tsum_eq_zero_add]
        simp only [R, ite_true, Complex.ofReal_zero, zero_add,
          distinctCountMinPartGt_zero_left, Nat.cast_one, pow_zero, mul_one, add_sub_cancel_left]
        refine tsum_congr fun n ↦ by simp
      rw [hdiff, tsum_distinctCountMinPartGt_mul_pow i hq]
      have hsplit := TauCeti.qPochhammerInf_eq_qPochhammer_mul hq (-Complex.exp (-z)) i
      rw [show -Complex.exp (-z) * (Complex.exp (-z)) ^ i = -(Complex.exp (-z)) ^ (i + 1) by
        ring] at hsplit
      have hqp_ne : TauCeti.qPochhammer (-Complex.exp (-z)) (Complex.exp (-z)) i ≠ 0 := by
        rw [TauCeti.qPochhammer_ne_zero_iff]
        intro k _ h1
        have hlt : ‖-Complex.exp (-z) * (Complex.exp (-z)) ^ k‖ < 1 := by
          rw [neg_mul, norm_neg, norm_mul, norm_pow]
          exact (mul_le_of_le_one_right (norm_nonneg _)
            (pow_le_one₀ (norm_nonneg _) hq.le)).trans_lt hq
        have : ‖-Complex.exp (-z) * (Complex.exp (-z)) ^ k‖ = 1 := by rw [h1, norm_one]
        linarith
      rw [hsplit, mul_div_cancel_left₀ _ hqp_ne]
    have hden_lim : Tendsto
        (fun z : ℂ ↦ TauCeti.qPochhammer (-Complex.exp (-z)) (Complex.exp (-z)) i)
        (𝓝[stolzSector Δ] 0) (𝓝 ((2 : ℂ) ^ i)) := by
      have hcont : Continuous
          (fun z : ℂ ↦ TauCeti.qPochhammer (-Complex.exp (-z)) (Complex.exp (-z)) i) := by
        simp_rw [TauCeti.qPochhammer_def]
        fun_prop
      have h0 : TauCeti.qPochhammer (-Complex.exp (-(0 : ℂ))) (Complex.exp (-(0 : ℂ))) i =
          (2 : ℂ) ^ i := by
        rw [TauCeti.qPochhammer_def]
        simp [show (1 : ℂ) - -1 = 2 by norm_num]
      exact (hcont.tendsto 0).mono_left nhdsWithin_le_nhds |>.trans (by rw [h0])
    have hden_equiv :
        (fun z : ℂ ↦ TauCeti.qPochhammer (-Complex.exp (-z)) (Complex.exp (-z)) i)
          ~[𝓝[stolzSector Δ] 0] (fun _ : ℂ ↦ (2 : ℂ) ^ i) :=
      isEquivalent_const_iff_tendsto (pow_ne_zero i (by norm_num : (2 : ℂ) ≠ 0)) |>.mpr hden_lim
    have hnum_equiv := QSeries.isEquivalent_qPochhammerInf_neg_cexp_neg_stolz hΔ
    have hdiv_equiv :
        (fun z : ℂ ↦ TauCeti.qPochhammerInf (-Complex.exp (-z)) (Complex.exp (-z)) /
          TauCeti.qPochhammer (-Complex.exp (-z)) (Complex.exp (-z)) i)
        ~[𝓝[stolzSector Δ] 0]
        (fun z : ℂ ↦ ((Real.sqrt 2 : ℂ))⁻¹ * Complex.exp ((Real.pi : ℂ) ^ 2 / (12 * z)) /
          (2 : ℂ) ^ i) :=
      hnum_equiv.div hden_equiv
    have hone_o : (fun _ : ℂ ↦ (1 : ℂ)) =o[𝓝[stolzSector Δ] 0]
        (fun z : ℂ ↦ ((Real.sqrt 2 : ℂ))⁻¹ * Complex.exp ((Real.pi : ℂ) ^ 2 / (12 * z)) /
          (2 : ℂ) ^ i) := by
      rw [isLittleO_iff]
      intro c hc
      have hre_div : ∀ z ∈ stolzSector Δ,
          1 / ((1 + Δ ^ 2) * z.re) ≤ (1 / z).re := fun z hz ↦ by
        rw [show (1 : ℂ) / z = z⁻¹ from one_div z, Complex.inv_re]
        have hns : Complex.normSq z ≤ (1 + Δ ^ 2) * z.re ^ 2 := by
          rw [Complex.normSq_apply]
          have him : z.im * z.im ≤ (Δ * z.re) ^ 2 := by
            have h2 : z.im ^ 2 ≤ (Δ * z.re) ^ 2 := by
              rw [← sq_abs z.im]
              exact pow_le_pow_left₀ (abs_nonneg _) hz.2 2
            linarith [sq z.im]
          nlinarith [hz.1]
        have hns_pos : 0 < Complex.normSq z :=
          Complex.normSq_pos.mpr fun h ↦ by simp [h] at hz
        rw [div_le_div_iff₀ (by have := hz.1; positivity) hns_pos]
        nlinarith [hz.1]
      let K : ℝ := (2 : ℝ) ^ i * Real.sqrt 2 / c
      have hK_pos : 0 < K := by positivity
      let M : ℝ := max 1 (Real.log K)
      have hM_pos : 0 < M := lt_of_lt_of_le one_pos (le_max_left _ _)
      let δ : ℝ := Real.pi ^ 2 / (12 * (1 + Δ ^ 2) * M)
      have hδ_pos : 0 < δ := by positivity
      filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) hδ_pos),
        self_mem_nhdsWithin] with z hball hz
      have hz_re_lt : z.re < δ := by
        have hnorm : ‖z‖ < δ := by simpa [Metric.mem_ball, dist_zero_right] using hball
        exact (Complex.re_le_norm z).trans_lt hnorm
      have hexp_ge : M ≤ ((Real.pi : ℂ) ^ 2 / (12 * z)).re := by
        have hcast : ((Real.pi : ℂ) ^ 2 / (12 * z)).re = (Real.pi ^ 2 / 12) * (1 / z).re := by
          rw [show (Real.pi : ℂ) ^ 2 / (12 * z) = ((Real.pi ^ 2 / 12 : ℝ) : ℂ) * (1 / z) by
            push_cast; ring, Complex.re_ofReal_mul]
        rw [hcast]
        have h1 := hre_div z hz
        have h2 : M ≤ (Real.pi ^ 2 / 12) * (1 / ((1 + Δ ^ 2) * z.re)) := by
          have hpos1 : 0 < (1 + Δ ^ 2) * z.re := by have := hz.1; positivity
          rw [mul_one_div, le_div_iff₀ (by positivity)]
          have hmul : (1 + Δ ^ 2) * z.re < (1 + Δ ^ 2) * δ :=
            mul_lt_mul_of_pos_left hz_re_lt (by positivity)
          have hδ_eq : 12 * ((1 + Δ ^ 2) * δ) * M = Real.pi ^ 2 := by
            dsimp only [δ]; field_simp [hM_pos.ne']
          have hlt : 12 * ((1 + Δ ^ 2) * z.re) * M < Real.pi ^ 2 := by
            rw [← hδ_eq]
            exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hmul (by norm_num)) hM_pos
          linarith
        exact h2.trans (mul_le_mul_of_nonneg_left h1 (by positivity))
      have hK_le_exp : K ≤ Real.exp (((Real.pi : ℂ) ^ 2 / (12 * z)).re) :=
        calc K = Real.exp (Real.log K) := (Real.exp_log hK_pos).symm
          _ ≤ Real.exp M := Real.exp_le_exp.mpr (le_max_right _ _)
          _ ≤ Real.exp (((Real.pi : ℂ) ^ 2 / (12 * z)).re) := Real.exp_le_exp.mpr hexp_ge
      rw [norm_one, norm_div, norm_mul, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), Complex.norm_exp, norm_pow,
        show ‖(2 : ℂ)‖ = 2 by norm_num, ← mul_div_assoc, le_div_iff₀ (by positivity),
        inv_mul_eq_div, ← mul_div_assoc, le_div_iff₀ (Real.sqrt_pos.mpr two_pos), one_mul]
      have hK_mul : (2 : ℝ) ^ i * Real.sqrt 2 = c * K := by
        dsimp only [K]; field_simp [hc.ne']
      rw [hK_mul]
      exact mul_le_mul_of_nonneg_left hK_le_exp hc.le
    have hsub_equiv := hdiv_equiv.sub_isLittleO hone_o
    have hrhs_eq :
        (fun z : ℂ ↦ ((Real.sqrt 2 : ℂ))⁻¹ * Complex.exp ((Real.pi : ℂ) ^ 2 / (12 * z)) /
          (2 : ℂ) ^ i) =ᶠ[𝓝[stolzSector Δ] 0]
        (fun z : ℂ ↦
          ((((2 : ℝ) ^ i)⁻¹ * (Real.sqrt 2)⁻¹ : ℝ) : ℂ) * z ^ ((0 : ℝ) : ℂ) *
            Complex.exp ((((Real.pi ^ 2 / 12 : ℝ) : ℂ)) / z)) := by
      filter_upwards [self_mem_nhdsWithin] with z hz
      simp only [Complex.ofReal_zero, Complex.cpow_zero, mul_one, Complex.ofReal_mul,
        Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_ofNat, Complex.ofReal_div]
      rw [show (Real.pi : ℂ) ^ 2 / 12 / z = (Real.pi : ℂ) ^ 2 / (12 * z) by ring]
      ring
    exact (hev_eq.trans_isEquivalent hsub_equiv).trans_eventuallyEq hrhs_eq
  have hingham := isEquivalent_of_stolz_powerSeries_exp_inv hR_nonneg hR_mono hR_sum
    (by positivity : 0 < ((2 : ℝ) ^ i)⁻¹ * (Real.sqrt 2)⁻¹)
    (by positivity : 0 < Real.pi ^ 2 / 12) hT
  have hlhs_ev : (fun n : ℕ ↦ (distinctCountMinPartGt n i : ℝ)) =ᶠ[atTop] R :=
    eventually_atTop.mpr ⟨1, fun n hn ↦ by dsimp only [R]; rw [ite_eq_right (by omega)]⟩
  have hrhs_ev : (fun n : ℕ ↦ ((2 : ℝ) ^ i)⁻¹ * (Real.sqrt 2)⁻¹ *
        (Real.pi ^ 2 / 12) ^ ((2 * (0 : ℝ) + 1) / 4) /
        (2 * Real.sqrt Real.pi * (n : ℝ) ^ ((2 * (0 : ℝ) + 3) / 4)) *
        Real.exp (2 * Real.sqrt (Real.pi ^ 2 / 12 * (n : ℝ)))) =ᶠ[atTop]
      (fun n : ℕ ↦ ((2 : ℝ) ^ i)⁻¹ * distinctAsympModel n) :=
    eventually_atTop.mpr ⟨1, fun n hn ↦ ingham_output_eq_distinctAsympModel i hn⟩
  exact (hlhs_ev.trans_isEquivalent hingham).trans_eventuallyEq hrhs_ev

/-- **Hardy--Ramanujan--Hua asymptotic for distinct-part partitions**:
$$|\mathcal{D}(n)| \sim \frac{\exp\left(\pi \sqrt{\frac{n}{3}}\right)}{4 (3 n^3)^{1/4}}
  \qquad (n \to \infty).$$ -/
theorem isEquivalent_card_distincts :
    (fun n : ℕ ↦ (#(distincts n) : ℝ)) ~[atTop]
      (fun n : ℕ ↦ Real.exp (Real.pi * Real.sqrt ((n : ℝ) / 3)) /
        (4 * ((3 : ℝ) * (n : ℝ) ^ 3) ^ ((1 : ℝ) / 4))) := by
  simpa only [distinctCountMinPartGt_zero_right, pow_zero, inv_one, one_mul] using
    isEquivalent_distinctCountMinPartGt 0

/-- **Fixed-index asymptotic for $\mathcal{D}_i(n)$**: for every $i \in \mathbb{N}$,
$$\mathcal{D}_i(n) \sim \frac{1}{2^i} \frac{\exp\left(\pi \sqrt{\frac{n}{3}}\right)}
  {4 (3 n^3)^{1/4}} \qquad (n \to \infty).$$ -/
theorem isEquivalent_distinctCountMexGt (i : ℕ) :
    (fun n : ℕ ↦ (distinctCountMexGt n i : ℝ)) ~[atTop]
      (fun n : ℕ ↦ ((2 : ℝ) ^ i)⁻¹ *
        (Real.exp (Real.pi * Real.sqrt ((n : ℝ) / 3)) /
          (4 * ((3 : ℝ) * (n : ℝ) ^ 3) ^ ((1 : ℝ) / 4)))) := by
  set t := i * (i + 1) / 2
  have hev : (fun n : ℕ ↦ (distinctCountMexGt n i : ℝ)) =ᶠ[atTop]
      (fun n : ℕ ↦ (distinctCountMinPartGt (n - t) i : ℝ)) :=
    eventually_atTop.mpr ⟨t, fun n hn ↦ by dsimp only; rw [distinctCountMexGt_eq_of_le hn]⟩
  have hcomp : (fun n : ℕ ↦ (distinctCountMinPartGt (n - t) i : ℝ)) ~[atTop]
      (fun n : ℕ ↦ ((2 : ℝ) ^ i)⁻¹ * distinctAsympModel (n - t)) :=
    (isEquivalent_distinctCountMinPartGt i).comp_tendsto (tendsto_sub_atTop_nat t)
  have hshift : (fun n : ℕ ↦ ((2 : ℝ) ^ i)⁻¹ * distinctAsympModel (n - t)) ~[atTop]
      (fun n : ℕ ↦ ((2 : ℝ) ^ i)⁻¹ * distinctAsympModel n) :=
    (IsEquivalent.refl (u := fun _ : ℕ ↦ ((2 : ℝ) ^ i)⁻¹)).mul
      (isEquivalent_distinctAsympModel_sub t)
  exact (hev.trans_isEquivalent hcomp).trans hshift

/-! ### Theorem `\ref{asym_sigma_d_mex}`: Asymptotic Formula for $\sigma_d\mathrm{mex}(n)$ -/

/-- **Theorem `\ref{asym_sigma_d_mex}`**:
$$\sigma_d\mathrm{mex}(n) \sim \frac{\exp\left(\pi \sqrt{\frac{n}{3}}\right)}{2 (3 n^3)^{1/4}}
  \qquad \text{as } n \to \infty.$$ -/
theorem isEquivalent_sigmaDMex :
    (fun n : ℕ ↦ (sigmaDMex n : ℝ)) ~[atTop]
      (fun n : ℕ ↦ Real.exp (Real.pi * Real.sqrt ((n : ℝ) / 3)) /
        (2 * ((3 : ℝ) * (n : ℝ) ^ 3) ^ ((1 : ℝ) / 4))) := by
  have htarget : (fun n : ℕ ↦ Real.exp (Real.pi * Real.sqrt ((n : ℝ) / 3)) /
        (2 * ((3 : ℝ) * (n : ℝ) ^ 3) ^ ((1 : ℝ) / 4))) =
      fun n : ℕ ↦ 2 * distinctAsympModel n := funext fun n ↦ by
    dsimp only [distinctAsympModel]; ring
  rw [htarget, isEquivalent_iff_tendsto_one (eventually_atTop.mpr ⟨1, fun n hn ↦
    (mul_pos two_pos (distinctAsympModel_pos hn)).ne'⟩)]
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hpow_lim : Tendsto (fun K : ℕ ↦ ((2 : ℝ) ^ K)⁻¹) atTop (𝓝 0) := by
    simpa only [inv_pow] using tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹)
      (by norm_num : (2⁻¹ : ℝ) < 1)
  obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp hpow_lim) (ε / 8) (by positivity)
  have hK_lt : ((2 : ℝ) ^ K)⁻¹ < ε / 8 := by
    have h := hK K le_rfl
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
  have hgeom_sum : ∑ i ∈ Finset.range K, ((2 : ℝ) ^ i)⁻¹ = 2 * (1 - ((2 : ℝ) ^ K)⁻¹) := by
    clear hK hK_lt
    induction K with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih, pow_succ, mul_inv]
      ring
  have hpartial_lim : Tendsto
      (fun n : ℕ ↦ (∑ i ∈ Finset.range K, (distinctCountMexGt n i : ℝ)) / distinctAsympModel n)
      atTop (𝓝 (2 * (1 - ((2 : ℝ) ^ K)⁻¹))) := by
    rw [← hgeom_sum]
    have hsum_lim : Tendsto
        (fun n : ℕ ↦ ∑ i ∈ Finset.range K, (distinctCountMexGt n i : ℝ) / distinctAsympModel n)
        atTop (𝓝 (∑ i ∈ Finset.range K, ((2 : ℝ) ^ i)⁻¹)) := by
      refine tendsto_finset_sum_real (Finset.range K) fun i _ ↦ ?_
      have hi := (isEquivalent_iff_tendsto_one (eventually_atTop.mpr ⟨1, fun n hn ↦
        (mul_pos (inv_pos.mpr (pow_pos (two_pos : (0 : ℝ) < 2) i))
          (distinctAsympModel_pos hn)).ne'⟩)).mp
        (isEquivalent_distinctCountMexGt i)
      have hmul := hi.const_mul (((2 : ℝ) ^ i)⁻¹)
      rw [mul_one] at hmul
      refine hmul.congr' (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
      dsimp only [Pi.div_apply]
      field_simp [(pow_pos (two_pos : (0 : ℝ) < 2) i).ne', (distinctAsympModel_pos hn).ne']
    exact hsum_lim.congr fun n ↦ (Finset.sum_div _ _ _).symm
  have hd_lim : Tendsto (fun n : ℕ ↦ (#(distincts n) : ℝ) / distinctAsympModel n) atTop (𝓝 1) :=
    (isEquivalent_iff_tendsto_one (eventually_atTop.mpr ⟨1, fun n hn ↦
      (distinctAsympModel_pos hn).ne'⟩)).mp isEquivalent_card_distincts
  have hmodel_atTop : Tendsto distinctAsympModel atTop atTop := by
    have h1 : Tendsto (fun u : ℝ ↦ Real.exp u / u ^ 3) atTop atTop :=
      Real.tendsto_exp_div_pow_atTop 3
    have hu : Tendsto (fun n : ℕ ↦ Real.pi * Real.sqrt ((n : ℝ) / 3)) atTop atTop :=
      Tendsto.const_mul_atTop Real.pi_pos
        (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num)))
    have hcomp := h1.comp hu
    have hle : ∀ᶠ n : ℕ in atTop,
        (Real.pi ^ 3 / (4 * 3 ^ ((1 : ℝ) / 4) * 3 ^ ((3 : ℝ) / 2))) *
          (Real.exp (Real.pi * Real.sqrt ((n : ℝ) / 3)) /
            (Real.pi * Real.sqrt ((n : ℝ) / 3)) ^ 3) ≤ distinctAsympModel n := by
      refine eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩
      have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hsq : (Real.sqrt ((n : ℝ) / 3)) ^ 3 = ((n : ℝ) / 3) ^ ((3 : ℝ) / 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        norm_num
      have h3n : ((3 : ℝ) * (n : ℝ) ^ 3) ^ ((1 : ℝ) / 4) =
          (3 : ℝ) ^ ((1 : ℝ) / 4) * (n : ℝ) ^ ((3 : ℝ) / 4) := by
        rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_natCast (n : ℝ) 3,
          ← Real.rpow_mul hn0.le]
        norm_num
      have hle_n : (n : ℝ) ^ ((3 : ℝ) / 4) ≤ (n : ℝ) ^ ((3 : ℝ) / 2) :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn : (1 : ℝ) ≤ n) (by norm_num)
      dsimp only [distinctAsympModel]
      rw [mul_pow, hsq, Real.div_rpow hn0.le (by norm_num), h3n]
      have hsimp : (Real.pi ^ 3 / (4 * 3 ^ ((1 : ℝ) / 4) * 3 ^ ((3 : ℝ) / 2))) *
            (Real.exp (Real.pi * Real.sqrt ((n : ℝ) / 3)) /
              (Real.pi ^ 3 * ((n : ℝ) ^ ((3 : ℝ) / 2) / 3 ^ ((3 : ℝ) / 2)))) =
          Real.exp (Real.pi * Real.sqrt ((n : ℝ) / 3)) /
            (4 * (3 : ℝ) ^ ((1 : ℝ) / 4) * (n : ℝ) ^ ((3 : ℝ) / 2)) := by
        field_simp [Real.pi_pos.ne', (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 3) _).ne',
          (Real.rpow_pos_of_pos hn0 _).ne']
      rw [hsimp, ← mul_assoc]
      gcongr
    have hconst_pos : 0 < Real.pi ^ 3 / (4 * (3 : ℝ) ^ ((1 : ℝ) / 4) * (3 : ℝ) ^ ((3 : ℝ) / 2)) :=
      by positivity
    exact tendsto_atTop_mono' atTop hle (Tendsto.const_mul_atTop hconst_pos hcomp)
  have hinv_model : Tendsto (fun n : ℕ ↦ (distinctAsympModel n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hmodel_atTop
  have hev_all : ∀ᶠ n : ℕ in atTop,
      K ≤ n ∧
      |(∑ i ∈ Finset.range K, (distinctCountMexGt n i : ℝ)) / distinctAsympModel n -
          2 * (1 - ((2 : ℝ) ^ K)⁻¹)| < ε / 2 ∧
      (#(distincts n) : ℝ) / distinctAsympModel n < 2 ∧
      (distinctAsympModel n)⁻¹ < ε / 4 := by
    have hpart_ev : ∀ᶠ n : ℕ in atTop,
        |(∑ i ∈ Finset.range K, (distinctCountMexGt n i : ℝ)) / distinctAsympModel n -
          2 * (1 - ((2 : ℝ) ^ K)⁻¹)| < ε / 2 := by
      obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp hpartial_lim) (ε / 2) (by positivity)
      exact eventually_atTop.mpr ⟨N₀, fun n hn ↦ by simpa [Real.dist_eq] using hN₀ n hn⟩
    filter_upwards [eventually_ge_atTop (max 1 K), hpart_ev,
      hd_lim.eventually (Iio_mem_nhds (by norm_num : (1 : ℝ) < 2)),
      hinv_model.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < ε / 4))]
      with n hn hpart hd hinv
    exact ⟨le_trans (le_max_right 1 K) hn, hpart, hd, hinv⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev_all
  refine ⟨max 1 N, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_left 1 N) hn
  obtain ⟨hKn, hpart, hd_lt, hinv_lt⟩ := hN n (le_trans (le_max_right 1 N) hn)
  have hM_pos : 0 < distinctAsympModel n := distinctAsympModel_pos hn1
  have hsplit : (sigmaDMex n : ℝ) =
      (∑ i ∈ Finset.range K, (distinctCountMexGt n i : ℝ)) +
      (∑ i ∈ Finset.Ico K (n + 1), (distinctCountMexGt n i : ℝ)) := by
    have hIco0 : ∀ m : ℕ, Finset.Ico 0 m = Finset.range m := fun m ↦ by ext x; simp
    have hnat : sigmaDMex n =
        (∑ i ∈ Finset.range K, distinctCountMexGt n i) +
        (∑ i ∈ Finset.Ico K (n + 1), distinctCountMexGt n i) := by
      rw [sigmaDMex_eq_sum_distinctCountMexGt, ← hIco0 (n + 1), ← hIco0 K,
        Finset.sum_Ico_consecutive _ (Nat.zero_le K) (by omega)]
    exact_mod_cast hnat
  have htail_nonneg : 0 ≤ ∑ i ∈ Finset.Ico K (n + 1), (distinctCountMexGt n i : ℝ) :=
    Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  have htail_le : (∑ i ∈ Finset.Ico K (n + 1), (distinctCountMexGt n i : ℝ)) ≤
      2 * ((2 : ℝ) ^ K)⁻¹ * (#(distincts n) : ℝ) + 1 := by
    have hnat := sum_tail_distinctCountMexGt_mul_pow_le K n
    have hR : (∑ i ∈ Finset.Ico K (n + 1), (distinctCountMexGt n i : ℝ)) * (2 : ℝ) ^ K ≤
        2 * (#(distincts n) : ℝ) + (2 : ℝ) ^ K := by
      exact_mod_cast hnat
    have h2K : (0 : ℝ) < (2 : ℝ) ^ K := by positivity
    rw [← le_div_iff₀ h2K] at hR
    calc (∑ i ∈ Finset.Ico K (n + 1), (distinctCountMexGt n i : ℝ))
        ≤ (2 * (#(distincts n) : ℝ) + (2 : ℝ) ^ K) / (2 : ℝ) ^ K := hR
      _ = 2 * ((2 : ℝ) ^ K)⁻¹ * (#(distincts n) : ℝ) + 1 := by field_simp [h2K.ne']
  have htail_div : (∑ i ∈ Finset.Ico K (n + 1), (distinctCountMexGt n i : ℝ)) /
        distinctAsympModel n < 3 * ε / 4 := by
    calc (∑ i ∈ Finset.Ico K (n + 1), (distinctCountMexGt n i : ℝ)) / distinctAsympModel n
        ≤ (2 * ((2 : ℝ) ^ K)⁻¹ * (#(distincts n) : ℝ) + 1) / distinctAsympModel n :=
          div_le_div_of_nonneg_right htail_le hM_pos.le
      _ = 2 * ((2 : ℝ) ^ K)⁻¹ * ((#(distincts n) : ℝ) / distinctAsympModel n) +
            (distinctAsympModel n)⁻¹ := by ring
      _ < 2 * (ε / 8) * 2 + ε / 4 := by
          have hstep1 : 2 * ((2 : ℝ) ^ K)⁻¹ * ((#(distincts n) : ℝ) / distinctAsympModel n) ≤
              2 * ((2 : ℝ) ^ K)⁻¹ * 2 :=
            mul_le_mul_of_nonneg_left hd_lt.le (by positivity)
          linarith
      _ = 3 * ε / 4 := by ring
  dsimp only [Pi.div_apply]
  rw [Real.dist_eq, hsplit,
    show ((∑ i ∈ Finset.range K, (distinctCountMexGt n i : ℝ)) +
        ∑ i ∈ Finset.Ico K (n + 1), (distinctCountMexGt n i : ℝ)) /
        (2 * distinctAsympModel n) - 1 =
      (((∑ i ∈ Finset.range K, (distinctCountMexGt n i : ℝ)) / distinctAsympModel n -
          2 * (1 - ((2 : ℝ) ^ K)⁻¹)) +
        ((∑ i ∈ Finset.Ico K (n + 1), (distinctCountMexGt n i : ℝ)) / distinctAsympModel n -
          2 * ((2 : ℝ) ^ K)⁻¹)) / 2 by ring,
    abs_div, show |(2 : ℝ)| = 2 by norm_num, div_lt_iff₀ two_pos]
  have h2 : |(∑ i ∈ Finset.Ico K (n + 1), (distinctCountMexGt n i : ℝ)) / distinctAsympModel n -
      2 * ((2 : ℝ) ^ K)⁻¹| < ε := by
    rw [abs_lt]
    have hnonneg : 0 ≤ (∑ i ∈ Finset.Ico K (n + 1), (distinctCountMexGt n i : ℝ)) /
        distinctAsympModel n := div_nonneg htail_nonneg hM_pos.le
    have h2K_nonneg : (0 : ℝ) ≤ ((2 : ℝ) ^ K)⁻¹ := by positivity
    constructor <;> linarith
  calc |((∑ i ∈ Finset.range K, (distinctCountMexGt n i : ℝ)) / distinctAsympModel n -
          2 * (1 - ((2 : ℝ) ^ K)⁻¹)) +
        ((∑ i ∈ Finset.Ico K (n + 1), (distinctCountMexGt n i : ℝ)) / distinctAsympModel n -
          2 * ((2 : ℝ) ^ K)⁻¹)|
      ≤ |(∑ i ∈ Finset.range K, (distinctCountMexGt n i : ℝ)) / distinctAsympModel n -
          2 * (1 - ((2 : ℝ) ^ K)⁻¹)| +
        |(∑ i ∈ Finset.Ico K (n + 1), (distinctCountMexGt n i : ℝ)) / distinctAsympModel n -
          2 * ((2 : ℝ) ^ K)⁻¹| := abs_add_le _ _
    _ < ε / 2 + ε := by linarith
    _ < ε * 2 := by linarith

/-! ### Sharpness Counterexample for Proposition `\ref{Ingham}` (Real-Axis Formulation) -/

/-- **Counterexample to the real-axis-only statement of Proposition `\ref{Ingham}`**:
there exists a strictly increasing (hence weakly increasing) nonnegative sequence $R : \mathbb{N}
\to \mathbb{R}$ whose power series $\sum_{n=0}^{\infty} R(n) q^n$ has radius of convergence
exactly $1$ and satisfies the real-axis asymptotic
$\sum_{n=0}^{\infty} R(n) e^{-n t} \sim \alpha t^{\beta} e^{C / t}$ as $t \to 0^+$ with
$\alpha = (1 - e^{-2})\sqrt{\pi}$, $\beta = -3/2$, $C = 1 > 0$, yet $R(n)$ fails Ingham's
asymptotic conclusion. This shows that the Stolz-sector uniformity hypothesis in
`Papers.arxiv_2105_13875.isEquivalent_of_stolz_powerSeries_exp_inv` cannot be dropped
(see `README.md#formalization-notes`). -/
theorem ingham_real_axis_counterexample :
    ∃ (R : ℕ → ℝ) (α β C : ℝ),
      0 < C ∧
      (∀ n, 0 ≤ R n) ∧
      Monotone R ∧
      (∀ r : ℝ, |r| < 1 → Summable fun n : ℕ ↦ R n * r ^ n) ∧
      (∀ r : ℝ, 1 ≤ |r| → ¬ Summable fun n : ℕ ↦ R n * r ^ n) ∧
      ((fun t : ℝ ↦ ∑' n : ℕ, R n * Real.exp (-(n : ℝ) * t)) ~[𝓝[>] (0 : ℝ)]
        (fun t : ℝ ↦ α * t ^ β * Real.exp (C / t))) ∧
      ¬ (R ~[atTop] fun n : ℕ ↦
        α / (2 * Real.sqrt Real.pi) * C ^ ((2 * β + 1) / 4) / (n : ℝ) ^ ((2 * β + 3) / 4) *
          Real.exp (2 * Real.sqrt (C * (n : ℝ)))) := by
  refine ⟨inghamCounterexample, (1 - Real.exp (-2)) * Real.sqrt Real.pi, -(3 / 2 : ℝ), 1,
    one_pos, inghamCounterexample_nonneg, monotone_inghamCounterexample,
    fun r hr ↦ summable_inghamCounterexample_mul_pow hr,
    fun r hr ↦ not_summable_inghamCounterexample_mul_pow hr,
    isEquivalent_tsum_inghamCounterexample_exp_neg, ?_⟩
  intro h
  refine not_isEquivalent_inghamCounterexample (h.congr_right (Eventually.of_forall fun n ↦ ?_))
  ring

end Papers.arxiv_2105_13875
