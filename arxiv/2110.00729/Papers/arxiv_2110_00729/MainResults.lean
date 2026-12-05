module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mokhtar Kirane, Ahmad Z. Fino, Sebti
   Kerbal, "Nonexistence of global positive solutions for p-Laplacian equations with non-linear
   memory", arXiv:2110.00729, https://arxiv.org/abs/2110.00729. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2110_00729.Preliminaries
public import Papers.arxiv_2110_00729.WeakSolution

import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.OpenPos
import Papers.arxiv_2110_00729.CriticalMemory
import Papers.arxiv_2110_00729.LocalExistence
import Papers.arxiv_2110_00729.SubcriticalNonexistence
import Papers.arxiv_2110_00729.WeakIntegrability
import TauCeti.Analysis.Sobolev.WeakDeriv.Basic

/-!
# Main Nonexistence Results, Lifespan Bounds, and Non-Vacuity

This module assembles the complete proof of Theorem 1.1 (`\label{theo2}`, `\label{C0}`) and
Remark 1.3 (`\label{condition1}`, `\label{condition2}`) from Kirane–Fino–Kerbal
(`arXiv:2110.00729v1`) under standard Lean axioms, proves finite weak lifespan (`T_w < ∞`,
Definition 3.1) for nontrivial data/solutions, combines local positive existence with global
nonexistence, and instantiates all blow-up regimes and operator hypotheses on non-degenerate
domain witnesses.

## Main declarations

* Initial trace vanishing and local $L^2$ regularity (`Papers.arxiv_2110_00729`):
  `ContTimeL2Loc.ae_zero_init_of_ae_zero`, `IsCaratheodoryWeakSolutionOn.memLpLoc_init`,
  `IsWeakSolutionOn.memLpLoc_init`.
* Global nonexistence theorems:
  `no_nontrivial_global_caratheodoryWeakSolution`,
  `no_nontrivial_global_caratheodoryWeakSolution_of_coerciveBounded`,
  `no_nontrivial_global_weakSolution`.
* Lifespan and local-vs-global separation:
  `weakLifespan_lt_top_of_nontrivial`, `exists_local_weakSolution_not_global`.
* Non-vacuity and regime instantiations:
  `isGlobalCaratheodoryWeakSolution_zero`, `isGlobalWeakSolution_zero`,
  `nonvacuity_subcritical_qc_regime`, `nonvacuity_criticalMemory_regime`,
  `nonvacuity_superdimensional_regime`, `nonvacuity_pLaplacian_nonquadratic_regime`,
  `nonvacuity_caratheodory_operator`.

## Source correspondence

* `main.tex` (`arXiv:2110.00729v1`):
  Theorem 1.1 (`\label{theo2}`, `\label{C0}`), Remark 1.3 (`\label{condition1}`,
  `\label{condition2}`), Section 3 (`main.tex:388–629`, Definition 3.1 `T_w`).
-/

public section

noncomputable section

namespace Papers.arxiv_2110_00729

open Filter InnerProductSpace MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff ENNReal NNReal Topology

section InitialTraceAndGlobalNonexistence

/-- If $u \in C([0, T], L^2_{\mathrm{loc}}(\mathbb{R}^d))$ ($T > 0$) vanishes almost everywhere on
$Q_T = (0, T) \times \mathbb{R}^d$, then its initial trace $u(0, \cdot)$ vanishes almost
everywhere on $\mathbb{R}^d$. -/
theorem ContTimeL2Loc.ae_zero_init_of_ae_zero {d : ℕ} {T : ℝ} (hT : 0 < T)
    {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContTimeL2Loc d T u)
    (huz : u =ᵐ[volume.restrict (spaceTimeSlab d T)] 0) :
    (fun x ↦ u (0, x)) =ᵐ[volume] 0 := by
  have h_pos : ∀ᵐ z ∂volume.restrict (spaceTimeSlab d T), 0 ≤ u z := by
    filter_upwards [huz] with z hz
    simp [hz]
  have h_neg : ∀ᵐ z ∂volume.restrict (spaceTimeSlab d T), 0 ≤ (-u) z := by
    filter_upwards [huz] with z hz
    simp [hz]
  have hu_neg : ContTimeL2Loc d T (-u) := by
    refine ⟨fun t ht ↦ (hu.1 t ht).neg, fun K hK ↦ ?_⟩
    obtain ⟨U, hUc, hUeq⟩ := hu.2 K hK
    refine ⟨fun t ↦ -U t, hUc.neg, fun t ↦ ?_⟩
    filter_upwards [MeasureTheory.Lp.coeFn_neg (U t), hUeq t] with x h1 h2
    change (-U t) x = -(u (t.1, x))
    rw [h1, Pi.neg_apply, h2]
  have h0_pos : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin d))), 0 ≤ u (0, x) :=
    hu.ae_nonneg_init_of_ae_nonneg hT h_pos
  have h0_neg : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin d))), 0 ≤ (-u) (0, x) :=
    hu_neg.ae_nonneg_init_of_ae_nonneg hT h_neg
  filter_upwards [h0_pos, h0_neg] with x hx1 hx2
  simp only [Pi.zero_apply, Pi.neg_apply] at hx2 ⊢
  linarith

/-- The initial datum $u_0$ of any Carathéodory weak solution on $(0, T)$ ($T \ge 0$) belongs to
$L^2_{\mathrm{loc}}(\mathbb{R}^d)$. -/
theorem IsCaratheodoryWeakSolutionOn.memLpLoc_init {d : ℕ} {p q γ : ℝ}
    {A : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d)}
    {T : ℝ} (hT : 0 ≤ T) {u₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : IsCaratheodoryWeakSolutionOn d p q γ A T u₀ u) :
    MeasureTheory.MemLpLoc u₀ 2 Set.univ volume :=
  (hu.1.1 0 ⟨le_rfl, hT⟩).congr_ae (by simpa [Measure.restrict_univ] using hu.2.2.2.2.2.1)

/-- The initial datum $u_0$ of any $p$-Laplacian weak solution on $(0, T)$ ($T \ge 0$) belongs to
$L^2_{\mathrm{loc}}(\mathbb{R}^d)$. -/
theorem IsWeakSolutionOn.memLpLoc_init {d : ℕ} {p q γ T : ℝ} (hT : 0 ≤ T)
    {u₀ : EuclideanSpace ℝ (Fin d) → ℝ} {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : IsWeakSolutionOn d p q γ T u₀ u) :
    MeasureTheory.MemLpLoc u₀ 2 Set.univ volume :=
  IsCaratheodoryWeakSolutionOn.memLpLoc_init hT hu

/-- **Global nonexistence for Carathéodory fluxes satisfying (1.10)** (Remark 1.3,
`\label{condition2}`): for $d \ge 1$, $p > 1$, $q > \max\{1, p - 1\}$, $0 < \gamma < 1$, $c_3 > 0$,
and $(p, q, \gamma)$ in the blow-up regime `IsBlowUpExponent d p q γ`, every global Carathéodory
weak solution $(u, u_0)$ vanishes almost everywhere on $(0, \infty) \times \mathbb{R}^d$ and has
$u_0 = 0$ almost everywhere on $\mathbb{R}^d$. -/
theorem no_nontrivial_global_caratheodoryWeakSolution {d : ℕ} {p q γ c₃ : ℝ}
    (hd : 1 ≤ d) (hp : 1 < p) (hq : max 1 (p - 1) < q) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hc₃ : 0 < c₃) (hC0 : IsBlowUpExponent d p q γ)
    {A : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d)}
    {u₀ : EuclideanSpace ℝ (Fin d) → ℝ} {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hAc : IsCaratheodoryFlux d A) (hAp : IsFluxPowerCoercive d p c₃ A)
    (hu : IsGlobalCaratheodoryWeakSolution d p q γ A u₀ u) :
    u =ᵐ[volume.restrict (Set.Ioi 0 ×ˢ Set.univ)] 0 ∧ u₀ =ᵐ[volume] 0 := by
  have hu_zero : u =ᵐ[volume.restrict (Set.Ioi 0 ×ˢ Set.univ)] 0 := by
    rcases (isBlowUpExponent_iff d p q γ).mp hC0 with ⟨hp_lt, hq_le⟩ | hp_ge
    · rcases lt_or_eq_of_le hq_le with hq_lt | hq_eq
      · exact caratheodoryWeakSolution_ae_zero_of_subcritical hd hp hq hγ0 hγ1 hc₃
          (Or.inl ⟨hp_lt, hq_lt⟩) hAc hAp hu
      · rcases lt_or_ge ((p - 1) / γ) (criticalExponentQc d p γ) with hlt | hge
        · exact caratheodoryWeakSolution_ae_zero_of_criticalQc hd hp hq hγ0 hγ1 hc₃ hp_lt
            (by rwa [hq_eq, max_eq_right hlt.le]) (hq_eq.trans (max_eq_right hlt.le)) hAc hAp hu
        · exact caratheodoryWeakSolution_ae_zero_of_criticalMemory hp hq hγ0 hγ1 hc₃
            (hq_eq.trans (max_eq_left hge)) hAc hAp hu
    · exact caratheodoryWeakSolution_ae_zero_of_subcritical hd hp hq hγ0 hγ1 hc₃
        (Or.inr hp_ge) hAc hAp hu
  have hsub : spaceTimeSlab d 1 ⊆ (Set.Ioi (0 : ℝ) ×ˢ Set.univ) :=
    Set.prod_mono Set.Ioo_subset_Ioi_self Set.Subset.rfl
  have hu_slab : u =ᵐ[volume.restrict (spaceTimeSlab d 1)] 0 :=
    ae_mono (Measure.restrict_mono hsub le_rfl) hu_zero
  have hu0_zero : (fun x ↦ u (0, x)) =ᵐ[volume] 0 :=
    (hu 1 one_pos).1.ae_zero_init_of_ae_zero one_pos hu_slab
  exact ⟨hu_zero, (hu 1 one_pos).2.2.2.2.2.1.symm.trans hu0_zero⟩

/-- **Global nonexistence for coercive bounded Carathéodory fluxes satisfying (1.9)** (Remark 1.3,
`\label{condition1}`): any global Carathéodory weak solution for a flux satisfying (1.9) with
$c_1, c_2 > 0$ vanishes almost everywhere on $(0, \infty) \times \mathbb{R}^d$ and has $u_0 = 0$
almost everywhere on $\mathbb{R}^d$ throughout the blow-up regime `IsBlowUpExponent d p q γ`. -/
theorem no_nontrivial_global_caratheodoryWeakSolution_of_coerciveBounded {d : ℕ}
    {p q γ c₁ c₂ : ℝ} (hd : 1 ≤ d) (hp : 1 < p) (hq : max 1 (p - 1) < q)
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hC0 : IsBlowUpExponent d p q γ)
    {A : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d)}
    {u₀ : EuclideanSpace ℝ (Fin d) → ℝ} {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hAc : IsCaratheodoryFlux d A) (hAb : IsCoerciveBoundedFlux d p c₁ c₂ A)
    (hu : IsGlobalCaratheodoryWeakSolution d p q γ A u₀ u) :
    u =ᵐ[volume.restrict (Set.Ioi 0 ×ˢ Set.univ)] 0 ∧ u₀ =ᵐ[volume] 0 :=
  no_nontrivial_global_caratheodoryWeakSolution hd hp hq hγ0 hγ1
    (div_pos hAb.1 (Real.rpow_pos_of_pos hAb.2.1 _)) hC0 hAc (hAb.isFluxPowerCoercive hp) hu

/-- **Theorem 1.1** (`\label{theo2}`, `\label{C0}`): for $d \ge 1$, $p > 1$,
$q > \max\{1, p - 1\}$, $0 < \gamma < 1$, and $(p, q, \gamma)$ in the blow-up regime
`IsBlowUpExponent d p q γ`, no nontrivial global weak solution of the $p$-Laplacian problem (1.1)
exists: any global weak solution $(u, u_0)$ vanishes almost everywhere on
$(0, \infty) \times \mathbb{R}^d$ and satisfies $u_0 = 0$ almost everywhere on $\mathbb{R}^d$. -/
theorem no_nontrivial_global_weakSolution {d : ℕ} {p q γ : ℝ}
    (hd : 1 ≤ d) (hp : 1 < p) (hq : max 1 (p - 1) < q) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hC0 : IsBlowUpExponent d p q γ)
    {u₀ : EuclideanSpace ℝ (Fin d) → ℝ} {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : IsGlobalWeakSolution d p q γ u₀ u) :
    u =ᵐ[volume.restrict (Set.Ioi 0 ×ˢ Set.univ)] 0 ∧ u₀ =ᵐ[volume] 0 :=
  no_nontrivial_global_caratheodoryWeakSolution hd hp hq hγ0 hγ1 one_pos hC0
    (pLaplacianFlux_isCaratheodoryFlux hp) (pLaplacianFlux_isFluxPowerCoercive hp)
    ((isGlobalWeakSolution_iff_caratheodory).mp hu)

/-- **Finite blow-up lifespan** (Definition 3.1): in the blow-up regime `IsBlowUpExponent d p q γ`,
any nontrivial pair `(u, u₀)` (either `u ≠ 0` a.e. on `(0, ∞) × ℝ^d` or `u₀ ≠ 0` a.e. on `ℝ^d`) has
strictly finite weak lifespan `weakLifespan d p q γ u₀ u < ⊤`. -/
theorem weakLifespan_lt_top_of_nontrivial {d : ℕ} {p q γ : ℝ}
    (hd : 1 ≤ d) (hp : 1 < p) (hq : max 1 (p - 1) < q) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hC0 : IsBlowUpExponent d p q γ)
    {u₀ : EuclideanSpace ℝ (Fin d) → ℝ} {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hne : ¬ (u =ᵐ[volume.restrict (Set.Ioi 0 ×ˢ Set.univ)] 0) ∨ ¬ (u₀ =ᵐ[volume] 0)) :
    weakLifespan d p q γ u₀ u < ⊤ := by
  by_contra hnot
  have htop : weakLifespan d p q γ u₀ u = ⊤ := top_unique (le_of_not_gt hnot)
  have hglob : IsGlobalWeakSolution d p q γ u₀ u := by
    intro T hT
    have hlt : ENNReal.ofReal T < weakLifespan d p q γ u₀ u := by
      rw [htop]
      exact ENNReal.ofReal_lt_top
    rw [weakLifespan_def] at hlt
    obtain ⟨T', hlt'⟩ := lt_iSup_iff.mp hlt
    obtain ⟨hT', hlt''⟩ := lt_iSup_iff.mp hlt'
    obtain ⟨hu', hTT'⟩ := lt_iSup_iff.mp hlt''
    exact hu'.mono ((ENNReal.ofReal_lt_ofReal_iff hT').mp hTT').le
  obtain ⟨hu0, hu0_init⟩ := no_nontrivial_global_weakSolution hd hp hq hγ0 hγ1 hC0 hglob
  rcases hne with hu_ne | hu0_ne
  · exact hu_ne hu0
  · exact hu0_ne hu0_init

/-- **Local existence vs. global nonexistence**: for every parameter tuple `(d, p, q, γ)` in the
blow-up regime `IsBlowUpExponent d p q γ` (`d ≥ 1`, `p > 1`, `q > max 1 (p - 1)`, `0 < γ < 1`)
and every constant `c > 0`, problem (1.1) with `u₀ ≡ c` admits a strictly positive local weak
solution `u ≥ c` on `(0, T)` (`T > 0`), yet `u` cannot extend globally (`¬ IsGlobalWeakSolution`)
and has finite positive weak lifespan `0 < weakLifespan < ⊤`. -/
theorem exists_local_weakSolution_not_global {d : ℕ} {p q γ c : ℝ}
    (hd : 1 ≤ d) (hp : 1 < p) (hq : max 1 (p - 1) < q) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hC0 : IsBlowUpExponent d p q γ) (hc : 0 < c) :
    ∃ T > 0, ∃ u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ,
      IsWeakSolutionOn d p q γ T (fun _ ↦ c) u ∧
      (∀ t ∈ Set.Icc 0 T, ∀ x, c ≤ u (t, x)) ∧
      ¬ IsGlobalWeakSolution d p q γ (fun _ ↦ c) u ∧
      0 < weakLifespan d p q γ (fun _ ↦ c) u ∧
      weakLifespan d p q γ (fun _ ↦ c) u < ⊤ := by
  have hq1 : 1 < q := lt_of_le_of_lt (le_max_left 1 (p - 1)) hq
  obtain ⟨T, hT, u, hu_sol, hu_ge⟩ := exists_positive_local_weakSolution (d := d) (p := p)
    hq1 hγ0 hγ1 hc
  have hvol_ne : (volume : Measure (EuclideanSpace ℝ (Fin d))) ≠ 0 := by
    intro h0
    have hpos : 0 < (volume : Measure (EuclideanSpace ℝ (Fin d))) Set.univ :=
      isOpen_univ.measure_pos volume Set.univ_nonempty
    simp [h0] at hpos
  have hu0_ne : ¬ ((fun _ : EuclideanSpace ℝ (Fin d) ↦ c) =ᵐ[volume] 0) := by
    intro hc0
    obtain ⟨_, hx⟩ := @Filter.Eventually.exists _ _ _ (MeasureTheory.ae_neBot.mpr hvol_ne) hc0
    exact hc.ne' hx
  have hnot_glob : ¬ IsGlobalWeakSolution d p q γ (fun _ ↦ c) u := fun hglob ↦
    hu0_ne (no_nontrivial_global_weakSolution hd hp hq hγ0 hγ1 hC0 hglob).2
  have hlife_pos : 0 < weakLifespan d p q γ (fun _ ↦ c) u := by
    have hle : ENNReal.ofReal T ≤ weakLifespan d p q γ (fun _ ↦ c) u := by
      rw [weakLifespan_def]
      exact le_iSup_of_le T (le_iSup_of_le hT (le_iSup_of_le hu_sol le_rfl))
    exact lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hT) hle
  have hlife_lt : weakLifespan d p q γ (fun _ ↦ c) u < ⊤ :=
    weakLifespan_lt_top_of_nontrivial hd hp hq hγ0 hγ1 hC0 (Or.inr hu0_ne)
  exact ⟨T, hT, u, hu_sol, hu_ge, hnot_glob, hlife_pos, hlife_lt⟩

end InitialTraceAndGlobalNonexistence

section NonVacuityAndWitnesses

/-- The trivial zero function `(0, 0)` is a genuine global Carathéodory weak solution for any
flux satisfying `A t x 0 0 = 0`, any `p`, `γ < 1`, and `q > 0`. -/
theorem isGlobalCaratheodoryWeakSolution_zero {d : ℕ} {p q γ : ℝ} (hq : 0 < q)
    {A : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d)}
    (hA0 : ∀ t x, A t x 0 0 = 0) :
    IsGlobalCaratheodoryWeakSolution d p q γ A 0 0 := by
  intro T hT
  have hcont : ContTimeL2Loc d T 0 :=
    ⟨fun _ _ ↦ MeasureTheory.memLpLoc_zero,
      fun K _ ↦ ⟨fun _ ↦ 0, continuous_const, fun _ ↦ MeasureTheory.Lp.coeFn_zero _ _ _⟩⟩
  have h2q : MemLocalSpaceTimeLp d (ENNReal.ofReal (2 * q)) T 0 := fun _ _ ↦ MemLp.zero
  have hgrad : HasSlabWeakGrad (d := d) T 0 0 := Eventually.of_forall fun t ↦
    TauCeti.hasWeakFDerivOn_iff.2 fun _ ↦ by simpa using TauCeti.hasWeakLineDerivOn_const (0 : ℝ)
  have hw1p : MemLpTimeW1pLoc d (ENNReal.ofReal p) T 0 :=
    ⟨fun _ _ ↦ MemLp.zero, 0, hgrad, fun _ _ ↦ MemLp.zero⟩
  have hdt : HasSlabWeakTimeDeriv (d := d) T 0 0 := by
    rw [hasSlabWeakTimeDeriv_def, Measure.volume_eq_prod]
    exact TauCeti.hasWeakLineDerivOn_of_hasLineDerivAt
      (continuous_zero.locallyIntegrable.locallyIntegrableOn _)
      (continuous_zero.locallyIntegrable.locallyIntegrableOn _)
      fun z _ ↦ hasDerivAt_const (0 : ℝ) (0 : ℝ)
  have hw12 : MemW12TimeL2Loc d T 0 :=
    ⟨fun _ _ ↦ MemLp.zero, 0, hdt, fun _ _ ↦ MemLp.zero⟩
  have hgrad_ae : slabWeakGrad T (0 : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
      volume.restrict (spaceTimeSlab d T)] 0 :=
    hw1p.slabWeakGrad_ae_eq hgrad aestronglyMeasurable_const
  have hdt_ae : slabWeakTimeDeriv T (0 : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
      volume.restrict (spaceTimeSlab d T)] 0 :=
    hw12.slabWeakTimeDeriv_ae_eq hdt
  refine ⟨hcont, h2q, hw1p, hw12, Eventually.of_forall fun _ ↦ le_rfl,
    Eventually.of_forall fun _ ↦ rfl, fun φ _ ↦ ?_⟩
  have hmem0 : ∫ z in spaceTimeSlab d T,
      MeasureTheory.riemannLiouvilleIntegral (1 - γ) 0
        (fun s ↦ (0 : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (s, z.2) ^ q) z.1 * φ z ∂volume = 0 := by
    simp [Real.zero_rpow hq.ne', show (fun _ : ℝ ↦ (0 : ℝ)) = (0 : ℝ → ℝ) from rfl,
      MeasureTheory.riemannLiouvilleIntegral_zero]
  have hflux0 : ∫ z in spaceTimeSlab d T,
      inner ℝ (A z.1 z.2 ((0 : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) z)
        (slabWeakGrad T 0 z)) (halfSpaceWeakGrad φ z) ∂volume = 0 := by
    have hzero : (fun z ↦ inner ℝ (A z.1 z.2 0 (slabWeakGrad T 0 z))
        (halfSpaceWeakGrad φ z)) =ᵐ[volume.restrict (spaceTimeSlab d T)] 0 := by
      filter_upwards [hgrad_ae] with z hz
      simp [hz, hA0]
    simp [integral_congr_ae hzero]
  have htime0 : ∫ z in spaceTimeSlab d T,
      slabWeakTimeDeriv T (0 : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) z * φ z ∂volume = 0 := by
    have hzero : (fun z ↦ slabWeakTimeDeriv T (0 : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) z * φ z) =ᵐ[
        volume.restrict (spaceTimeSlab d T)] 0 := by
      filter_upwards [hdt_ae] with z hz
      simp [hz]
    simp [integral_congr_ae hzero]
  rw [hmem0, hflux0, htime0, mul_zero, zero_add]

/-- The trivial zero function `(0, 0)` is a genuine global weak solution of problem (1.1) for any
`p`, `γ`, and `q > 0`. -/
theorem isGlobalWeakSolution_zero {d : ℕ} {p q γ : ℝ} (hq : 0 < q) :
    IsGlobalWeakSolution d p q γ 0 0 := fun T hT ↦
  isGlobalCaratheodoryWeakSolution_zero hq (fun _ _ ↦ pLaplacianFlux_zero p) T hT

/-- Non-vacuity check in the critical-$q_c$ sub-dimensional regime: `(d, p, γ, q) = (3, 2, 1/2,
5/2)` satisfies `p < d / (1 - γ)`, `(p - 1)/γ < q = criticalExponentQc d p γ`, and
`IsBlowUpExponent d p q γ`, and admits a strictly positive local weak solution `u ≥ 1` on some
`(0, T)` with finite positive lifespan and no global extension. -/
theorem nonvacuity_subcritical_qc_regime :
    (1 : ℕ) ≤ 3 ∧ (1 : ℝ) < 2 ∧ max (1 : ℝ) (2 - 1) < (5 / 2 : ℝ) ∧
      (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1 ∧ (2 : ℝ) < (3 : ℕ) / (1 - 1 / 2) ∧
      ((2 : ℝ) - 1) / (1 / 2) < (5 / 2 : ℝ) ∧
      (5 / 2 : ℝ) = criticalExponentQc 3 2 (1 / 2) ∧
      IsBlowUpExponent 3 2 (5 / 2) (1 / 2) ∧
      ∃ T > 0, ∃ u : ℝ × EuclideanSpace ℝ (Fin 3) → ℝ,
        IsWeakSolutionOn 3 2 (5 / 2) (1 / 2) T (fun _ ↦ 1) u ∧
        (∀ t ∈ Set.Icc 0 T, ∀ x, 1 ≤ u (t, x)) ∧
        ¬ IsGlobalWeakSolution 3 2 (5 / 2) (1 / 2) (fun _ ↦ 1) u ∧
        0 < weakLifespan 3 2 (5 / 2) (1 / 2) (fun _ ↦ 1) u ∧
        weakLifespan 3 2 (5 / 2) (1 / 2) (fun _ ↦ 1) u < ⊤ := by
  have hC0 : IsBlowUpExponent 3 2 (5 / 2) (1 / 2) := by
    rw [isBlowUpExponent_iff, criticalExponentQc_def]
    left
    norm_num
  have hloc := exists_local_weakSolution_not_global (d := 3) (p := 2) (q := 5 / 2) (γ := 1 / 2)
    (c := 1) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hC0 one_pos
  refine ⟨by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, ?_, hC0, hloc⟩
  rw [criticalExponentQc_def]
  norm_num

/-- Non-vacuity check in the critical-memory regime: `(d, p, γ, q) = (3, 2, 1/4, 4)` satisfies
`p < d / (1 - γ)`, `criticalExponentQc d p γ < (p - 1)/γ = q`, and `IsBlowUpExponent d p q γ`,
and admits a strictly positive local weak solution `u ≥ 1` with finite positive lifespan and no
global extension. -/
theorem nonvacuity_criticalMemory_regime :
    (1 : ℕ) ≤ 3 ∧ (1 : ℝ) < 2 ∧ max (1 : ℝ) (2 - 1) < (4 : ℝ) ∧
      (0 : ℝ) < 1 / 4 ∧ (1 / 4 : ℝ) < 1 ∧ (2 : ℝ) < (3 : ℕ) / (1 - 1 / 4) ∧
      criticalExponentQc 3 2 (1 / 4) < ((2 : ℝ) - 1) / (1 / 4) ∧
      (4 : ℝ) = ((2 : ℝ) - 1) / (1 / 4) ∧
      IsBlowUpExponent 3 2 4 (1 / 4) ∧
      ∃ T > 0, ∃ u : ℝ × EuclideanSpace ℝ (Fin 3) → ℝ,
        IsWeakSolutionOn 3 2 4 (1 / 4) T (fun _ ↦ 1) u ∧
        (∀ t ∈ Set.Icc 0 T, ∀ x, 1 ≤ u (t, x)) ∧
        ¬ IsGlobalWeakSolution 3 2 4 (1 / 4) (fun _ ↦ 1) u ∧
        0 < weakLifespan 3 2 4 (1 / 4) (fun _ ↦ 1) u ∧
        weakLifespan 3 2 4 (1 / 4) (fun _ ↦ 1) u < ⊤ := by
  have hC0 : IsBlowUpExponent 3 2 4 (1 / 4) := by
    rw [isBlowUpExponent_iff, criticalExponentQc_def]
    left
    norm_num
  have hloc := exists_local_weakSolution_not_global (d := 3) (p := 2) (q := 4) (γ := 1 / 4)
    (c := 1) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hC0 one_pos
  refine ⟨by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_,
    by norm_num, hC0, hloc⟩
  rw [criticalExponentQc_def]
  norm_num

/-- Non-vacuity check in the super-dimensional regime: `(d, p, γ, q) = (1, 2, 1/2, 3)` satisfies
`d / (1 - γ) ≤ p` and `IsBlowUpExponent d p q γ`, and admits a strictly positive local weak
solution `u ≥ 1` with finite positive lifespan and no global extension. -/
theorem nonvacuity_superdimensional_regime :
    (1 : ℕ) ≤ 1 ∧ (1 : ℝ) < 2 ∧ max (1 : ℝ) (2 - 1) < (3 : ℝ) ∧
      (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1 ∧ (1 : ℕ) / (1 - 1 / 2 : ℝ) ≤ 2 ∧
      IsBlowUpExponent 1 2 3 (1 / 2) ∧
      ∃ T > 0, ∃ u : ℝ × EuclideanSpace ℝ (Fin 1) → ℝ,
        IsWeakSolutionOn 1 2 3 (1 / 2) T (fun _ ↦ 1) u ∧
        (∀ t ∈ Set.Icc 0 T, ∀ x, 1 ≤ u (t, x)) ∧
        ¬ IsGlobalWeakSolution 1 2 3 (1 / 2) (fun _ ↦ 1) u ∧
        0 < weakLifespan 1 2 3 (1 / 2) (fun _ ↦ 1) u ∧
        weakLifespan 1 2 3 (1 / 2) (fun _ ↦ 1) u < ⊤ := by
  have hC0 : IsBlowUpExponent 1 2 3 (1 / 2) := by
    rw [isBlowUpExponent_iff]
    right
    norm_num
  have hloc := exists_local_weakSolution_not_global (d := 1) (p := 2) (q := 3) (γ := 1 / 2)
    (c := 1) le_rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) hC0 one_pos
  exact ⟨le_rfl, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, hC0, hloc⟩

/-- Non-vacuity check for a degenerate nonlinear $p$-Laplacian ($p = 3 \ne 2$): `(d, p, γ, q) =
(2, 3, 1/2, 16)` satisfies `p < d / (1 - γ)`, `(p - 1)/γ < q = criticalExponentQc d p γ`,
`IsBlowUpExponent d p q γ`, and the Carathéodory/coercivity hypotheses on `pLaplacianFlux`, and
admits a strictly positive local weak solution `u ≥ 1` with finite positive lifespan. -/
theorem nonvacuity_pLaplacian_nonquadratic_regime :
    (1 : ℕ) ≤ 2 ∧ (1 : ℝ) < 3 ∧ max (1 : ℝ) (3 - 1) < (16 : ℝ) ∧
      (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1 ∧ (3 : ℝ) < (2 : ℕ) / (1 - 1 / 2) ∧
      ((3 : ℝ) - 1) / (1 / 2) < (16 : ℝ) ∧
      (16 : ℝ) = criticalExponentQc 2 3 (1 / 2) ∧
      IsBlowUpExponent 2 3 16 (1 / 2) ∧
      IsCaratheodoryFlux 2 (fun _ _ _ w ↦ pLaplacianFlux (3 : ℝ) w) ∧
      IsCoerciveBoundedFlux 2 3 1 1 (fun _ _ _ w ↦ pLaplacianFlux (3 : ℝ) w) ∧
      IsFluxPowerCoercive 2 3 1 (fun _ _ _ w ↦ pLaplacianFlux (3 : ℝ) w) ∧
      ∃ T > 0, ∃ u : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ,
        IsWeakSolutionOn 2 3 16 (1 / 2) T (fun _ ↦ 1) u ∧
        (∀ t ∈ Set.Icc 0 T, ∀ x, 1 ≤ u (t, x)) ∧
        ¬ IsGlobalWeakSolution 2 3 16 (1 / 2) (fun _ ↦ 1) u ∧
        0 < weakLifespan 2 3 16 (1 / 2) (fun _ ↦ 1) u ∧
        weakLifespan 2 3 16 (1 / 2) (fun _ ↦ 1) u < ⊤ := by
  have hC0 : IsBlowUpExponent 2 3 16 (1 / 2) := by
    rw [isBlowUpExponent_iff, criticalExponentQc_def]
    left
    norm_num
  have hloc := exists_local_weakSolution_not_global (d := 2) (p := 3) (q := 16) (γ := 1 / 2)
    (c := 1) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hC0 one_pos
  refine ⟨by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, ?_, hC0, pLaplacianFlux_isCaratheodoryFlux (by norm_num),
    pLaplacianFlux_isCoerciveBoundedFlux (by norm_num),
    pLaplacianFlux_isFluxPowerCoercive (by norm_num), hloc⟩
  rw [criticalExponentQc_def]
  norm_num

/-- Non-vacuity check for a genuinely $(t, x, u, w)$-dependent Carathéodory operator `A`
satisfying (1.9) (`IsCoerciveBoundedFlux`) and (1.10) (`IsFluxPowerCoercive`), jointly
inhabiting the hypotheses of `no_nontrivial_global_caratheodoryWeakSolution_of_coerciveBounded` on
concrete blow-up parameters `(d, p, γ, q) = (3, 2, 1/2, 5/2)` (with `0` as trivial global
solution). -/
theorem nonvacuity_caratheodory_operator :
    let A : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3) →
        EuclideanSpace ℝ (Fin 3) :=
      fun t x u w ↦ (1 + (1 + t ^ 2 + ‖x‖ ^ 2 + u ^ 2)⁻¹) • pLaplacianFlux (2 : ℝ) w
    IsCaratheodoryFlux 3 A ∧
      IsCoerciveBoundedFlux 3 2 1 2 A ∧
      IsFluxPowerCoercive 3 2 (1 / (2 : ℝ) ^ ((2 : ℝ) / (2 - 1))) A ∧
      IsGlobalCaratheodoryWeakSolution 3 2 (5 / 2) (1 / 2) A 0 0 ∧
      ∀ {u₀ : EuclideanSpace ℝ (Fin 3) → ℝ} {u : ℝ × EuclideanSpace ℝ (Fin 3) → ℝ},
        IsGlobalCaratheodoryWeakSolution 3 2 (5 / 2) (1 / 2) A u₀ u →
        u =ᵐ[volume.restrict (Set.Ioi 0 ×ˢ Set.univ)] 0 ∧ u₀ =ᵐ[volume] 0 := by
  intro A
  have hp2 : (1 : ℝ) < 2 := by norm_num
  have hc_bounds : ∀ (t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) (u : ℝ),
      1 ≤ 1 + (1 + t ^ 2 + ‖x‖ ^ 2 + u ^ 2)⁻¹ ∧
      1 + (1 + t ^ 2 + ‖x‖ ^ 2 + u ^ 2)⁻¹ ≤ 2 := by
    intro t x u
    have hden : 1 ≤ 1 + t ^ 2 + ‖x‖ ^ 2 + u ^ 2 := by
      nlinarith [sq_nonneg t, sq_nonneg ‖x‖, sq_nonneg u]
    have hinv_pos : 0 < (1 + t ^ 2 + ‖x‖ ^ 2 + u ^ 2)⁻¹ := inv_pos.mpr (by linarith)
    have hinv_le : (1 + t ^ 2 + ‖x‖ ^ 2 + u ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hden
    exact ⟨by linarith, by linarith⟩
  have hAc : IsCaratheodoryFlux 3 A := by
    refine ⟨Eventually.of_forall fun z ↦ ?_, fun u w _ ↦ ?_⟩
    · have hc_uw : Continuous (fun uw : ℝ × EuclideanSpace ℝ (Fin 3) ↦
          1 + (1 + z.1 ^ 2 + ‖z.2‖ ^ 2 + uw.1 ^ 2)⁻¹) := by
        refine continuous_const.add (Continuous.inv₀ (by fun_prop) fun uw ↦ ?_)
        nlinarith [sq_nonneg z.1, sq_nonneg ‖z.2‖, sq_nonneg uw.1]
      exact (hc_uw.smul ((continuous_pLaplacianFlux hp2).comp continuous_snd)).continuousOn
    · have hc_tx : Continuous (fun z : ℝ × EuclideanSpace ℝ (Fin 3) ↦
          1 + (1 + z.1 ^ 2 + ‖z.2‖ ^ 2 + u ^ 2)⁻¹) := by
        refine continuous_const.add (Continuous.inv₀ (by fun_prop) fun z ↦ ?_)
        nlinarith [sq_nonneg z.1, sq_nonneg ‖z.2‖, sq_nonneg u]
      exact (hc_tx.smul continuous_const).aestronglyMeasurable
  have hAb : IsCoerciveBoundedFlux 3 2 1 2 A := by
    refine ⟨one_pos, two_pos, fun t x u w _ _ ↦ ?_⟩
    obtain ⟨hc1, hc2⟩ := hc_bounds t x u
    have hc0 : 0 ≤ 1 + (1 + t ^ 2 + ‖x‖ ^ 2 + u ^ 2)⁻¹ := by linarith
    refine ⟨?_, ?_⟩
    · dsimp only [A]
      rw [real_inner_smul_left, inner_pLaplacianFlux_self hp2 w, one_mul]
      exact le_mul_of_one_le_left (Real.rpow_nonneg (norm_nonneg w) 2) hc1
    · dsimp only [A]
      rw [norm_smul, Real.norm_of_nonneg hc0, norm_pLaplacianFlux hp2 w]
      exact mul_le_mul_of_nonneg_right hc2 (Real.rpow_nonneg (norm_nonneg w) _)
  have hAp : IsFluxPowerCoercive 3 2 (1 / (2 : ℝ) ^ ((2 : ℝ) / (2 - 1))) A :=
    hAb.isFluxPowerCoercive hp2
  have hzero : IsGlobalCaratheodoryWeakSolution 3 2 (5 / 2) (1 / 2) A 0 0 :=
    isGlobalCaratheodoryWeakSolution_zero (by norm_num) fun t x ↦ by
      dsimp only [A]; rw [pLaplacianFlux_zero, smul_zero]
  have hC0 : IsBlowUpExponent 3 2 (5 / 2) (1 / 2) := by
    rw [isBlowUpExponent_iff, criticalExponentQc_def]
    left
    norm_num
  exact ⟨hAc, hAb, hAp, hzero, fun hu ↦
    no_nontrivial_global_caratheodoryWeakSolution_of_coerciveBounded
      (by decide) hp2 (by norm_num) (by norm_num) (by norm_num) hC0 hAc hAb hu⟩

end NonVacuityAndWitnesses

end Papers.arxiv_2110_00729

end
