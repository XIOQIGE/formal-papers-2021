module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Felix Pogorzelski, Christoph Richard,
   Nicolae Strungaru, "Leptin densities in amenable groups", arXiv:2107.04760,
   https://arxiv.org/abs/2107.04760, DOI: https://doi.org/10.1007/s00041-022-09978-8. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2107_04760.LeptinDensity
public import TauCeti.MeasureTheory.Group.TypeTags

import Mathlib.MeasureTheory.Function.SimpleFuncDense
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.UrysohnsLemma
import TauCeti.GroupTheory.Amenable.FreeGroup

/-!
# Beurling Densities, Tonelli Swap, and Comparison with Leptin Densities

This module formalizes Section 4 of *Leptin densities in amenable groups* by Felix Pogorzelski,
Christoph Richard, and Nicolae Strungaru (`arXiv:2107.04760`), proved under
standard Lean axioms:
1. **Beurling densities and Haar benchmarks** (`lowerBeurlingDensity`, `upperBeurlingDensity`,
   `HasBeurlingDensity`, Def. 4.1, Rem. 4.2, line 515): translation invariance, finiteness and
   positivity under translation boundedness, $B_m^\mp = 1$ on unimodular groups, and the
   non-amenable contrast $L_m^- = \infty$, $L_m^+ = 0$ (witnessed on $\mathrm{FreeGroup}\,\alpha$).
2. **Unimodular Tonelli swap without second-countability** (`lintegral_measure_mul_eq`, Lemma 4.4):
   $\int_A \nu(a B)\,\mathrm{d}m(a) = \int_B \nu(A b)\,\mathrm{d}m(b)$ for compact
   $A, B \subseteq G$ and locally finite outer-regular Borel measures $\nu$.
3. **Existential compact-translate bounds** (`exists_mem_measure_mul_ge`,
   `exists_mem_measure_mul_le`, Lemma 4.5, Remark 4.6) for $A \in \mathcal{K}_p(m)$, plus
   counterexamples on $\mathrm{Multiplicative}\,\mathbb{R}$ when $m(A) = 0$.
4. **Comparison of Beurling and Leptin densities** (`beurling_leptin_bounds`,
   `beurling_eq_leptin_of_amenable`, Theorem 4.3): $B_\nu^- \le L_\nu^- \le B_\nu^- \cdot I(G)$
   and $I(G)^{-1} \cdot B_\nu^+ \le L_\nu^+ \le B_\nu^+$, giving
   $B_\nu^- = L_\nu^- \le L_\nu^+ = B_\nu^+$ when $G$ is unimodular and amenable.

## Formalization Notes

In `arXiv:2107.04760` (`main.tex`, lines 616–649), Lemma 4.5 and Remark 4.6 omit $0 < m(A)$ ($A
\in \mathcal{K}_p(m)$). Integrating a strict pointwise
inequality over $A$ at line 640 yields a strict integral inequality only when
$0 < m(A)$; for $m(A) = 0$ (e.g. $A = \{1\}$ and $B = \exp([0, 1])$ on
$\mathrm{Multiplicative}\,\mathbb{R}$), both fail
(`not_exists_mem_measure_mul_ge_of_measure_zero_example`,
`not_exists_mem_measure_mul_le_of_measure_zero_example`). Every Section 4.2 use has
$A \in \mathcal{K}_p(m)$, where `exists_mem_measure_mul_ge` and `exists_mem_measure_mul_le` apply.
-/

public section

namespace Papers.arxiv_2107_04760

open Filter MeasureTheory Measure Set TauCeti TopologicalSpace
open scoped ENNReal NNReal Pointwise Topology

private lemma measure_singleton_mul_eq {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] (m : Measure G)
    [m.IsMulLeftInvariant] (k : G) (A : Set G) : m ({k} * A) = m A := by
  rw [show {k} * A = (fun x ↦ k⁻¹ * x) ⁻¹' A by
    ext x; simp only [singleton_mul, mem_image, mem_preimage]
    exact ⟨fun ⟨a, ha, h⟩ ↦ by subst h; simpa using ha, fun hx ↦ ⟨k⁻¹ * x, hx, by group⟩⟩,
    measure_preimage_mul]

private lemma measure_mul_singleton_eq {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] (m : Measure G)
    [m.IsMulRightInvariant] (A : Set G) (x : G) : m (A * {x}) = m A := by
  rw [show A * {x} = (fun y ↦ y * x⁻¹) ⁻¹' A by
    ext y; simp only [mul_singleton, mem_image, mem_preimage]
    exact ⟨fun ⟨a, ha, h⟩ ↦ by subst h; simpa using ha, fun hy ↦ ⟨y * x⁻¹, hy, by group⟩⟩,
    measure_preimage_mul_right]

/-! ### 1. Definition 4.1, Remark 4.2, and Haar Benchmarks for Beurling Densities -/

section BeurlingDensityDefs

/-- The **lower Beurling density**
$B_\nu^- = \sup_{A \in \mathcal{K}_p(m)} \inf_{s \in G} \frac{\nu(A s)}{m(A)} \in [0, \infty]$. -/
noncomputable def lowerBeurlingDensity {G : Type*} [Mul G] [TopologicalSpace G] [MeasurableSpace G]
    (m ν : Measure G) : ℝ≥0∞ := ⨆ A ∈ posCompactSets m, ⨅ s : G, ν (A * {s}) / m A

/-- Definitional equation for `lowerBeurlingDensity`. -/
theorem lowerBeurlingDensity_def {G : Type*} [Mul G] [TopologicalSpace G] [MeasurableSpace G]
    (m ν : Measure G) :
    lowerBeurlingDensity m ν = ⨆ A ∈ posCompactSets m, ⨅ s : G, ν (A * {s}) / m A := by rfl

/-- The **upper Beurling density**
$B_\nu^+ = \inf_{A \in \mathcal{K}_p(m)} \sup_{s \in G} \frac{\nu(A s)}{m(A)} \in [0, \infty]$. -/
noncomputable def upperBeurlingDensity {G : Type*} [Mul G] [TopologicalSpace G] [MeasurableSpace G]
    (m ν : Measure G) : ℝ≥0∞ := ⨅ A ∈ posCompactSets m, ⨆ s : G, ν (A * {s}) / m A

/-- Definitional equation for `upperBeurlingDensity`. -/
theorem upperBeurlingDensity_def {G : Type*} [Mul G] [TopologicalSpace G] [MeasurableSpace G]
    (m ν : Measure G) :
    upperBeurlingDensity m ν = ⨅ A ∈ posCompactSets m, ⨆ s : G, ν (A * {s}) / m A := by rfl

/-- A measure $\nu$ has **Beurling density** $d \in [0, \infty]$ if $B_\nu^- = d = B_\nu^+$. -/
def HasBeurlingDensity {G : Type*} [Mul G] [TopologicalSpace G] [MeasurableSpace G]
    (m ν : Measure G) (d : ℝ≥0∞) : Prop :=
  lowerBeurlingDensity m ν = d ∧ upperBeurlingDensity m ν = d

/-- Definitional characterization of `HasBeurlingDensity`. -/
theorem hasBeurlingDensity_def {G : Type*} [Mul G] [TopologicalSpace G] [MeasurableSpace G]
    (m ν : Measure G) (d : ℝ≥0∞) :
    HasBeurlingDensity m ν d ↔ lowerBeurlingDensity m ν = d ∧ upperBeurlingDensity m ν = d :=
  Iff.rfl

@[simp, grind =]
theorem hasBeurlingDensity_iff {G : Type*} [Mul G] [TopologicalSpace G] [MeasurableSpace G]
    {m ν : Measure G} {d : ℝ≥0∞} :
    HasBeurlingDensity m ν d ↔ lowerBeurlingDensity m ν = d ∧ upperBeurlingDensity m ν = d :=
  Iff.rfl

/-- Monotonicity of `lowerBeurlingDensity` in $\nu$. -/
theorem lowerBeurlingDensity_mono {G : Type*} [Mul G] [TopologicalSpace G] [MeasurableSpace G]
    (m : Measure G) {ν₁ ν₂ : Measure G} (h : ν₁ ≤ ν₂) :
    lowerBeurlingDensity m ν₁ ≤ lowerBeurlingDensity m ν₂ :=
  iSup₂_mono fun _ _ ↦ iInf_mono fun s ↦ ENNReal.div_le_div_right (h (_ * {s})) _

/-- Monotonicity of `upperBeurlingDensity` in $\nu$. -/
theorem upperBeurlingDensity_mono {G : Type*} [Mul G] [TopologicalSpace G] [MeasurableSpace G]
    (m : Measure G) {ν₁ ν₂ : Measure G} (h : ν₁ ≤ ν₂) :
    upperBeurlingDensity m ν₁ ≤ upperBeurlingDensity m ν₂ :=
  iInf₂_mono fun _ _ ↦ iSup_mono fun s ↦ ENNReal.div_le_div_right (h (_ * {s})) _

@[simp]
theorem lowerBeurlingDensity_zero {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G]
    (m : Measure G) : lowerBeurlingDensity m (0 : Measure G) = 0 :=
  le_antisymm (iSup₂_le fun _ _ ↦ (iInf_le _ (1 : G)).trans (by simp)) bot_le

@[simp]
theorem upperBeurlingDensity_zero {G : Type*} [Group G] [TopologicalSpace G]
    [LocallyCompactSpace G] [MeasurableSpace G] (m : Measure G) [m.IsHaarMeasure] :
    upperBeurlingDensity m (0 : Measure G) = 0 := by
  obtain ⟨A₀, hA₀⟩ := posCompactSets_nonempty m
  exact le_antisymm ((biInf_le _ hA₀).trans (by simp)) bot_le

/-- Every upper translation bounded measure $\nu$ has $B_\nu^+ < \infty$. -/
theorem upperBeurlingDensity_lt_top_of_isUpperTranslationBounded {G : Type*} [Group G]
    [TopologicalSpace G] [MeasurableSpace G] (m : Measure G) [m.IsHaarMeasure] {ν : Measure G}
    (hν : IsUpperTranslationBounded ν) : upperBeurlingDensity m ν < ⊤ := by
  obtain ⟨C_u, _, B_u, hBu, hbound⟩ := isUpperTranslationBounded_iff.mp hν
  exact (biInf_le _ hBu.mem_posCompactSets).trans_lt <|
    (iSup_le fun s ↦ ENNReal.div_le_div_right (hbound s) (m B_u)).trans_lt
      (ENNReal.div_lt_top ENNReal.ofReal_ne_top hBu.mem_posCompactSets.2.ne')

/-- Every lower translation bounded measure $\nu$ has $0 < B_\nu^-$. -/
theorem lowerBeurlingDensity_pos_of_isLowerTranslationBounded {G : Type*} [Group G]
    [TopologicalSpace G] [MeasurableSpace G] (m : Measure G) [m.IsHaarMeasure] {ν : Measure G}
    (hν : IsLowerTranslationBounded ν) : 0 < lowerBeurlingDensity m ν := by
  obtain ⟨C_l, hCl_pos, B_l, hBl, hbound⟩ := isLowerTranslationBounded_iff.mp hν
  exact (ENNReal.div_pos (ENNReal.ofReal_pos.mpr hCl_pos).ne' hBl.1.measure_lt_top.ne).trans_le <|
    (le_iInf fun s ↦ ENNReal.div_le_div_right (hbound s) (m B_l)).trans
      (le_biSup (fun A ↦ ⨅ s : G, ν (A * {s}) / m A) hBl.mem_posCompactSets)

section TranslationInvariance

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G]

/-- Right-translation invariance of `lowerBeurlingDensity`. -/
@[simp]
theorem lowerBeurlingDensity_rightTranslateMeasure (m : Measure G) (t : G) (ν : Measure G) :
    lowerBeurlingDensity m (rightTranslateMeasure t ν) = lowerBeurlingDensity m ν := by
  have hle : ∀ (r : G) (μ : Measure G),
      lowerBeurlingDensity m μ ≤ lowerBeurlingDensity m (rightTranslateMeasure r μ) := fun r μ ↦
    iSup₂_mono fun A _ ↦ le_iInf fun s ↦ (iInf_le (fun u ↦ μ (A * {u}) / m A) (s * r⁻¹)).trans_eq
      (by rw [rightTranslateMeasure_apply, mul_assoc, singleton_mul_singleton])
  exact le_antisymm (by simpa using hle t⁻¹ (rightTranslateMeasure t ν)) (hle t ν)

/-- Right-translation invariance of `upperBeurlingDensity`. -/
@[simp]
theorem upperBeurlingDensity_rightTranslateMeasure (m : Measure G) (t : G) (ν : Measure G) :
    upperBeurlingDensity m (rightTranslateMeasure t ν) = upperBeurlingDensity m ν := by
  have hle : ∀ (r : G) (μ : Measure G),
      upperBeurlingDensity m (rightTranslateMeasure r μ) ≤ upperBeurlingDensity m μ := fun r μ ↦
    iInf₂_mono fun A _ ↦ iSup_le fun s ↦ le_trans
      (by rw [rightTranslateMeasure_apply, mul_assoc, singleton_mul_singleton])
      (le_iSup (fun u ↦ μ (A * {u}) / m A) (s * r⁻¹))
  exact le_antisymm (hle t ν) (by simpa using hle t⁻¹ (rightTranslateMeasure t ν))

theorem hasBeurlingDensity_rightTranslateMeasure_iff (m : Measure G) (t : G) (ν : Measure G)
    (d : ℝ≥0∞) : HasBeurlingDensity m (rightTranslateMeasure t ν) d ↔ HasBeurlingDensity m ν d := by
  simp [hasBeurlingDensity_iff]

/-- Left-translation invariance of `lowerBeurlingDensity` for left-invariant $m$. -/
@[simp]
theorem lowerBeurlingDensity_leftTranslateMeasure (m : Measure G) [m.IsMulLeftInvariant] (t : G)
    (ν : Measure G) :
    lowerBeurlingDensity m (leftTranslateMeasure t ν) = lowerBeurlingDensity m ν := by
  have hle : ∀ (r : G) (μ : Measure G),
      lowerBeurlingDensity m (leftTranslateMeasure r μ) ≤ lowerBeurlingDensity m μ := fun r μ ↦
    iSup₂_le fun A hA ↦ (iInf_mono fun s ↦ by
      rw [leftTranslateMeasure_apply, ← mul_assoc, measure_singleton_mul_eq m r⁻¹ A]).trans <|
      le_biSup (fun B ↦ ⨅ s : G, μ (B * {s}) / m B)
        (mul_left_mem_posCompactSets ⟨isCompact_singleton, singleton_nonempty r⁻¹⟩ hA)
  exact le_antisymm (hle t ν) (by simpa using hle t⁻¹ (leftTranslateMeasure t ν))

/-- Left-translation invariance of `upperBeurlingDensity` for left-invariant $m$. -/
@[simp]
theorem upperBeurlingDensity_leftTranslateMeasure (m : Measure G) [m.IsMulLeftInvariant] (t : G)
    (ν : Measure G) :
    upperBeurlingDensity m (leftTranslateMeasure t ν) = upperBeurlingDensity m ν := by
  have hle : ∀ (r : G) (μ : Measure G),
      upperBeurlingDensity m μ ≤ upperBeurlingDensity m (leftTranslateMeasure r μ) := fun r μ ↦
    le_iInf₂ fun A hA ↦ (biInf_le (fun B ↦ ⨆ s : G, μ (B * {s}) / m B)
      (mul_left_mem_posCompactSets ⟨isCompact_singleton, singleton_nonempty r⁻¹⟩ hA)).trans <|
      iSup_mono fun s ↦ by
        rw [leftTranslateMeasure_apply, ← mul_assoc, measure_singleton_mul_eq m r⁻¹ A]
  exact le_antisymm (by simpa using hle t⁻¹ (leftTranslateMeasure t ν)) (hle t ν)

theorem hasBeurlingDensity_leftTranslateMeasure_iff (m : Measure G) [m.IsMulLeftInvariant] (t : G)
    (ν : Measure G) (d : ℝ≥0∞) :
    HasBeurlingDensity m (leftTranslateMeasure t ν) d ↔ HasBeurlingDensity m ν d := by
  simp [hasBeurlingDensity_iff]

end TranslationInvariance

section LocallyCompactProperties

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]

/-- Quantitative upper bound $B_\nu^+ \le \frac{C_u}{m(B_u)} \cdot C(B_u)$ from
$\nu(B_u^2 x) \le C_u$. -/
theorem upperBeurlingDensity_le_of_sq_upper_bound (m : Measure G) [m.IsHaarMeasure]
    [m.IsMulRightInvariant] {ν : Measure G} {B_u : Set G} {C_u : ℝ}
    (hBu : IsCompactSymmNhdsOne B_u)
    (hbound : ∀ x : G, ν ((B_u * B_u) * {x}) ≤ ENNReal.ofReal C_u) :
    upperBeurlingDensity m ν ≤ (ENNReal.ofReal C_u / m B_u) * expansionRatio m B_u := by
  have hc_top : ENNReal.ofReal C_u / m B_u ≠ ⊤ :=
    ENNReal.div_ne_top ENNReal.ofReal_ne_top (m.measure_pos_of_mem_nhds hBu.2.2).ne'
  have hperA : ∀ A ∈ posCompactSets m,
      upperBeurlingDensity m ν ≤ (ENNReal.ofReal C_u / m B_u) * (m (B_u * A) / m A) :=
    fun A hA ↦ (biInf_le _ hA).trans <| iSup_le fun s ↦ by
      have hν := measure_le_of_sq_upper_bound m hBu hbound
        (hA.1.mul (isCompact_singleton : IsCompact {s}))
      rw [← mul_assoc, measure_mul_singleton_eq m (B_u * A) s] at hν
      simpa only [div_eq_mul_inv, mul_assoc] using ENNReal.div_le_div_right hν (m A)
  by_cases hc0 : ENNReal.ofReal C_u / m B_u = 0
  · obtain ⟨A₀, hA₀⟩ := posCompactSets_nonempty m
    simpa only [hc0, zero_mul, nonpos_iff_eq_zero] using hperA A₀ hA₀
  · rw [mul_comm, ← ENNReal.div_le_iff_le_mul (Or.inl hc0) (Or.inl hc_top), expansionRatio_def]
    refine le_iInf₂ fun A hA ↦ ?_
    rw [ENNReal.div_le_iff_le_mul (Or.inl hc0) (Or.inl hc_top), mul_comm]
    exact hperA A hA

omit [T2Space G] [BorelSpace G] in
/-- A measure $\nu$ is lower translation bounded if and only if $0 < B_\nu^-$. -/
theorem isLowerTranslationBounded_iff_lowerBeurlingDensity_pos (m : Measure G) [m.IsHaarMeasure]
    (ν : Measure G) : IsLowerTranslationBounded ν ↔ 0 < lowerBeurlingDensity m ν := by
  refine ⟨lowerBeurlingDensity_pos_of_isLowerTranslationBounded m, fun hpos ↦ ?_⟩
  simp only [lowerBeurlingDensity_def, lt_iSup_iff, exists_prop] at hpos
  obtain ⟨A, hA, hA_pos⟩ := hpos
  obtain ⟨B_l, hBl, hAB⟩ := exists_isCompactSymmNhdsOne_superset A hA.1
  let c : ℝ≥0∞ := min 1 (⨅ s : G, ν (A * {s}) / m A) * m A
  have hc_pos : 0 < c := ENNReal.mul_pos (lt_min zero_lt_one hA_pos).ne' hA.2.ne'
  have hc_top : c ≠ ⊤ := ENNReal.mul_ne_top
    (lt_of_le_of_lt (min_le_left _ _) ENNReal.one_lt_top).ne hA.1.measure_lt_top.ne
  refine isLowerTranslationBounded_iff.mpr
    ⟨c.toReal, ENNReal.toReal_pos hc_pos.ne' hc_top, B_l, hBl, fun s ↦ ?_⟩
  rw [ENNReal.ofReal_toReal hc_top]
  exact ((ENNReal.le_div_iff_mul_le (Or.inl hA.2.ne') (Or.inl hA.1.measure_lt_top.ne)).mp
    ((min_le_right _ _).trans (iInf_le _ s))).trans (measure_mono (mul_subset_mul_right hAB))

omit [T2Space G] in
/-- On a unimodular locally compact group, $B_m^- = 1$. -/
@[simp]
theorem lowerBeurlingDensity_self (m : Measure G) [m.IsHaarMeasure] [m.IsMulRightInvariant] :
    lowerBeurlingDensity m m = 1 := by
  obtain ⟨A₀, hA₀⟩ := posCompactSets_nonempty m
  have hev : ∀ A ∈ posCompactSets m, (⨅ s : G, m (A * {s}) / m A) = 1 := fun A hA ↦ by
    simp_rw [measure_mul_singleton_eq m A, ENNReal.div_self hA.2.ne' hA.1.measure_lt_top.ne,
      ciInf_const]
  exact le_antisymm (iSup₂_le fun A hA ↦ (hev A hA).le)
    ((hev A₀ hA₀).symm.le.trans (le_biSup (fun A ↦ ⨅ s : G, m (A * {s}) / m A) hA₀))

omit [T2Space G] in
/-- On a unimodular locally compact group, $B_m^+ = 1$. -/
@[simp]
theorem upperBeurlingDensity_self (m : Measure G) [m.IsHaarMeasure] [m.IsMulRightInvariant] :
    upperBeurlingDensity m m = 1 := by
  obtain ⟨A₀, hA₀⟩ := posCompactSets_nonempty m
  have hev : ∀ A ∈ posCompactSets m, (⨆ s : G, m (A * {s}) / m A) = 1 := fun A hA ↦ by
    simp_rw [measure_mul_singleton_eq m A, ENNReal.div_self hA.2.ne' hA.1.measure_lt_top.ne,
      ciSup_const]
  exact le_antisymm ((biInf_le _ hA₀).trans (hev A₀ hA₀).le)
    (le_iInf₂ fun A hA ↦ (hev A hA).symm.le)

omit [T2Space G] in
/-- On a unimodular locally compact group, a Haar measure $m$ has Beurling density $1$. -/
theorem hasBeurlingDensity_self_one (m : Measure G) [m.IsHaarMeasure] [m.IsMulRightInvariant] :
    HasBeurlingDensity m m 1 := ⟨lowerBeurlingDensity_self m, upperBeurlingDensity_self m⟩

/-- On any unimodular non-amenable locally compact group, $B_m^\mp = 1$, while $L_m^- = \infty$
and $L_m^+ = 0$. -/
theorem beurling_vs_leptin_self_of_not_amenable (m : Measure G) [m.IsHaarMeasure]
    [m.IsMulRightInvariant] (hG : ¬ Amenable G) :
    HasBeurlingDensity m m 1 ∧ lowerLeptinDensity m m = ⊤ ∧ upperLeptinDensity m m = 0 := by
  have hI : leptinInvariant m = ⊤ := (not_amenable_iff_leptinInvariant_eq_top m).mp hG
  exact ⟨hasBeurlingDensity_self_one m, by simp [hI], by simp [hI]⟩

end LocallyCompactProperties

/-- Concrete non-amenable unimodular witness on any non-cyclic discrete free group
$\mathrm{FreeGroup}\,\alpha$ ($|\alpha| \ge 2$) equipped with counting Haar measure. -/
theorem beurling_vs_leptin_freeGroup (α : Type*) [Nontrivial α]
    [TopologicalSpace (FreeGroup α)] [DiscreteTopology (FreeGroup α)]
    [MeasurableSpace (FreeGroup α)] [BorelSpace (FreeGroup α)] :
    HasBeurlingDensity (Measure.count : Measure (FreeGroup α)) Measure.count 1 ∧
      lowerLeptinDensity (Measure.count : Measure (FreeGroup α)) Measure.count = ⊤ ∧
      upperLeptinDensity (Measure.count : Measure (FreeGroup α)) Measure.count = 0 := by
  let G := FreeGroup α
  have : ContinuousMul G := ⟨continuous_of_discreteTopology⟩
  have : ContinuousInv G := ⟨continuous_of_discreteTopology⟩
  have : IsTopologicalGroup G := {}
  have : IsFiniteMeasureOnCompacts (Measure.count : Measure G) := ⟨fun K hK ↦ by
    rw [Measure.count_apply hK.isClosed.measurableSet]
    simpa using hK.finite_of_discrete.encard_lt_top⟩
  have : (Measure.count : Measure G).IsOpenPosMeasure := ⟨fun U _ ⟨u, hu⟩ ↦
    (lt_of_lt_of_le (by simp : (0 : ℝ≥0∞) < Measure.count {u})
      (measure_mono (singleton_subset_iff.mpr hu))).ne'⟩
  have hinv : ∀ f : G ≃ G, Measure.map f (Measure.count : Measure G) = Measure.count := fun f ↦ by
    have hf : Measurable f := continuous_of_discreteTopology.measurable
    ext S hS; rw [Measure.map_apply hf hS, Measure.count_apply hS,
      Measure.count_apply (hS.preimage hf), ← Equiv.image_symm_eq_preimage,
      f.symm.injective.encard_image]
  have : (Measure.count : Measure G).IsMulLeftInvariant := ⟨fun g ↦ hinv (Equiv.mulLeft g)⟩
  have : (Measure.count : Measure G).IsHaarMeasure := {}
  have : (Measure.count : Measure G).IsMulRightInvariant := ⟨fun g ↦ hinv (Equiv.mulRight g)⟩
  exact beurling_vs_leptin_self_of_not_amenable Measure.count TauCeti.not_amenable_freeGroup

end BeurlingDensityDefs

/-! ### 2. Lemma 4.4: Unimodular Tonelli Slice Swap without Second Countability -/

section TonelliSwap

private lemma ennreal_step_sum_le (N : ℕ) (δ y : ℝ≥0∞) :
    (∑ k ∈ Finset.Icc 1 N, if (k : ℝ≥0∞) * δ ≤ y then δ else 0) ≤ y := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_pos N)]
    by_cases h : ((N + 1 : ℕ) : ℝ≥0∞) * δ ≤ y
    · exact (add_le_add (Finset.sum_le_sum fun _ _ ↦ by split_ifs <;> simp)
        (by split_ifs; exact le_rfl)).trans ((by simp [Nat.card_Icc, add_one_mul] :
          (∑ _k ∈ Finset.Icc 1 N, δ) + δ = ((N + 1 : ℕ) : ℝ≥0∞) * δ).le.trans h)
    · rw [ite_eq_right_iff.mpr fun h' ↦ (h h').elim, add_zero]; exact ih

private lemma le_ennreal_step_sum_of_le (N : ℕ) (δ y : ℝ≥0∞) (hy : y ≤ (N : ℝ≥0∞) * δ) :
    y ≤ δ + ∑ k ∈ Finset.Icc 1 N, if (k : ℝ≥0∞) * δ ≤ y then δ else 0 := by
  induction N with
  | zero => simp only [Nat.cast_zero, zero_mul, nonpos_iff_eq_zero] at hy; simp [hy]
  | succ N ih =>
    by_cases hN : (N : ℝ≥0∞) * δ ≤ y
    · have hall : ∀ k ∈ Finset.Icc 1 N, (k : ℝ≥0∞) * δ ≤ y := fun k hk ↦
        (mul_le_mul_left (Nat.cast_le.mpr (Finset.mem_Icc.mp hk).2) δ).trans hN
      have hge : (N : ℝ≥0∞) * δ ≤
          ∑ k ∈ Finset.Icc 1 (N + 1), if (k : ℝ≥0∞) * δ ≤ y then δ else 0 := by
        rw [Finset.sum_Icc_succ_top (Nat.succ_pos N)]
        exact ((by simp [Nat.card_Icc] : (N : ℝ≥0∞) * δ = ∑ _k ∈ Finset.Icc 1 N, δ).trans
          (Finset.sum_congr rfl fun k hk ↦ by simp [hall k hk])).le.trans le_self_add
      exact hy.trans ((by push_cast; rw [add_mul, one_mul, add_comm] :
        ((N + 1 : ℕ) : ℝ≥0∞) * δ = δ + (N : ℝ≥0∞) * δ).le.trans (add_le_add_right hge δ))
    · rw [Finset.sum_Icc_succ_top (Nat.succ_pos N)]
      exact (ih (le_of_not_ge hN)).trans (add_le_add_right le_self_add δ)

private lemma lintegral_iInf_directed_of_continuous {X : Type*} [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [μ.OuterRegular] {A : Set X}
    (hA : IsCompact A) (hμA : μ A ≠ ⊤) {ι : Type*} [Nonempty ι] {F : ι → X → ℝ≥0∞}
    (hdir : Directed (· ≥ ·) F) (hcont : ∀ i, Continuous (F i))
    (hbdd : ∃ M : ℝ≥0, ∀ i, ∀ a ∈ A, F i a ≤ M) :
    ∫⁻ a in A, (⨅ i, F i a) ∂μ = ⨅ i, ∫⁻ a in A, F i a ∂μ := by
  refine le_antisymm (le_iInf fun i ↦ lintegral_mono fun a ↦ iInf_le _ i) ?_
  obtain ⟨M, hM⟩ := hbdd
  let f : X → ℝ≥0∞ := fun a ↦ ⨅ i, F i a
  let L : ι → ℝ≥0∞ → Set X := fun i c ↦ A ∩ F i ⁻¹' Ici c
  let Linf : ℝ≥0∞ → Set X := fun c ↦ A ∩ f ⁻¹' Ici c
  have hLc : ∀ i c, IsClosed (L i c) :=
    fun i _ ↦ hA.isClosed.inter (isClosed_Ici.preimage (hcont i))
  have hLi : ∀ c, Linf c = ⋂ i : ι, L i c := fun c ↦ by
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    ext x; simp only [Linf, L, mem_inter_iff, mem_preimage, mem_Ici, mem_iInter, f, le_iInf_iff]
    exact ⟨fun ⟨hxA, hall⟩ i ↦ ⟨hxA, hall i⟩, fun hall ↦ ⟨(hall i₀).1, fun i ↦ (hall i).2⟩⟩
  have hLinf_c : ∀ c, IsClosed (Linf c) := fun c ↦ hLi c ▸ isClosed_iInter fun i ↦ hLc i c
  by_cases hA0 : μ A = 0
  · obtain ⟨i₀⟩ := ‹Nonempty ι›
    exact (iInf_le _ i₀).trans (by simp [Measure.restrict_eq_zero.mpr hA0])
  by_cases hM0 : M = 0
  · obtain ⟨i₀⟩ := ‹Nonempty ι›
    exact (iInf_le _ i₀).trans ((setLIntegral_congr_fun hA.isClosed.measurableSet fun a ha ↦
      nonpos_iff_eq_zero.mp (by simpa [hM0] using hM i₀ a ha)).trans_le (by simp))
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let ε' : ℝ≥0∞ := min ε 1
  have h2_pos : 0 < ε' / 2 := ENNReal.div_pos (lt_min hε zero_lt_one).ne' (by norm_num)
  have hMA_top : (M : ℝ≥0∞) * μ A ≠ ⊤ := ENNReal.mul_ne_top ENNReal.coe_ne_top hμA
  have hMA_pos : 0 < (M : ℝ≥0∞) * μ A := ENNReal.mul_pos (ENNReal.coe_ne_zero.mpr hM0) hA0
  obtain ⟨N, hN⟩ := ENNReal.exists_inv_nat_lt (ENNReal.div_pos h2_pos.ne' hMA_top).ne'
  have hN0 : (N : ℝ≥0∞) ≠ 0 := fun h ↦ by simp [h] at hN
  let δ : ℝ≥0∞ := (M : ℝ≥0∞) / N
  have hN_bound : δ * μ A ≤ ε' / 2 := by
    rw [show δ * μ A = (N : ℝ≥0∞)⁻¹ * ((M : ℝ≥0∞) * μ A) by simp only [δ, div_eq_mul_inv]; ring]
    exact (ENNReal.le_div_iff_mul_le (Or.inl hMA_pos.ne') (Or.inl hMA_top)).mp hN.le
  have hNδ : (N : ℝ≥0∞) * δ = M := ENNReal.mul_div_cancel hN0 (ENNReal.natCast_ne_top N)
  let η : ℝ≥0∞ := (ε' / 2) / M
  have hex_i : ∀ k : ℕ, ∃ i : ι, μ (L i ((k : ℝ≥0∞) * δ)) ≤ μ (Linf ((k : ℝ≥0∞) * δ)) + η :=
    fun k ↦ by
      obtain ⟨U, hLU, hUo, hμU⟩ := Set.exists_isOpen_lt_add (Linf ((k : ℝ≥0∞) * δ))
        ((measure_mono inter_subset_left).trans_lt hμA.lt_top).ne
        (ENNReal.div_pos h2_pos.ne' ENNReal.coe_ne_top).ne'
      have hdisj : Disjoint (A \ U) (⋂ i : ι, L i ((k : ℝ≥0∞) * δ)) :=
        hLi _ ▸ disjoint_left.mpr fun _ hxAU hxL ↦ hxAU.2 (hLU hxL)
      have hdir_L : Directed (· ⊇ ·) (fun i ↦ L i ((k : ℝ≥0∞) * δ)) := fun i j ↦
        let ⟨m₀, hm₀i, hm₀j⟩ := hdir i j
        ⟨m₀, fun _ ⟨hxA, hxm⟩ ↦ ⟨hxA, (hm₀i _).trans' hxm⟩,
          fun _ ⟨hxA, hxm⟩ ↦ ⟨hxA, (hm₀j _).trans' hxm⟩⟩
      obtain ⟨i, hi_disj⟩ := (hA.diff hUo).elim_directed_family_closed _ (fun i ↦ hLc i _)
        hdisj hdir_L
      exact ⟨i, (measure_mono fun x hx ↦ by
        by_contra hxU; exact disjoint_left.mp hi_disj ⟨hx.1, hxU⟩ hx).trans hμU.le⟩
  choose ik hik using hex_i
  have hfin_dir : ∀ s : Finset ℕ, ∃ iStar : ι, ∀ k ∈ s, F iStar ≤ F (ik k) := by
    classical
    intro s; induction s using Finset.induction with
    | empty => obtain ⟨i₀⟩ := ‹Nonempty ι›; exact ⟨i₀, by simp⟩
    | insert k s _ ih =>
      obtain ⟨i₁, hi₁⟩ := ih; obtain ⟨i₂, hi₂k, hi₂₁⟩ := hdir (ik k) i₁
      exact ⟨i₂, fun m hm ↦ (Finset.mem_insert.mp hm).elim (· ▸ hi₂k) (hi₂₁.trans <| hi₁ m ·)⟩
  obtain ⟨iStar, hiStar⟩ := hfin_dir (Finset.Icc 1 N)
  have hLiStar : ∀ k ∈ Finset.Icc 1 N,
      μ (L iStar ((k : ℝ≥0∞) * δ)) ≤ μ (Linf ((k : ℝ≥0∞) * δ)) + η := fun k hk ↦
    (measure_mono (show L iStar ((k : ℝ≥0∞) * δ) ⊆ L (ik k) ((k : ℝ≥0∞) * δ) from
      fun x hx ↦ ⟨hx.1, hx.2.trans (hiStar k hk x)⟩)).trans (hik k)
  have hstep_int : ∀ (S : ℕ → Set X), (∀ k, S k ⊆ A) → (∀ k, IsClosed (S k)) →
      ∫⁻ a in A, (∑ k ∈ Finset.Icc 1 N, (S k).indicator (fun _ ↦ δ) a) ∂μ =
        ∑ k ∈ Finset.Icc 1 N, δ * μ (S k) := fun S hSA hSc ↦ by
    rw [lintegral_finsetSum _ fun k _ ↦ measurable_const.indicator (hSc k).measurableSet]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [lintegral_indicator (hSc k).measurableSet, setLIntegral_const,
        Measure.restrict_apply (hSc k).measurableSet, inter_eq_left.mpr (hSA k)]
  have hind_eq : ∀ (g : X → ℝ≥0∞) {a : X}, a ∈ A → ∀ k : ℕ,
      (A ∩ g ⁻¹' Ici ((k : ℝ≥0∞) * δ)).indicator (fun _ ↦ δ) a =
        if (k : ℝ≥0∞) * δ ≤ g a then δ else 0 := fun g {a} ha k ↦ by
    by_cases hk : (k : ℝ≥0∞) * δ ≤ g a <;> simp [hk, ha]
  have hupper : ∫⁻ a in A, F iStar a ∂μ ≤
      δ * μ A + ∑ k ∈ Finset.Icc 1 N, δ * μ (L iStar ((k : ℝ≥0∞) * δ)) := by
    have hms : Measurable (fun a ↦
        ∑ k ∈ Finset.Icc 1 N, (L iStar ((k : ℝ≥0∞) * δ)).indicator (fun _ ↦ δ) a) :=
      Finset.measurable_sum _ fun _ _ ↦ measurable_const.indicator (hLc iStar _).measurableSet
    refine (setLIntegral_mono ((measurable_const : Measurable fun _ : X ↦ δ).add hms)
      fun a ha ↦ ?_).trans_eq ?_
    · exact (le_ennreal_step_sum_of_le N δ _ (hNδ ▸ hM iStar a ha)).trans_eq
        (congrArg (δ + ·) (Finset.sum_congr rfl fun k _ ↦ (hind_eq (F iStar) ha k).symm))
    · dsimp only [Pi.add_apply]
      rw [lintegral_add_left measurable_const, setLIntegral_const,
        hstep_int _ (fun _ ↦ inter_subset_left) (fun _ ↦ hLc iStar _)]
  have hlower : ∑ k ∈ Finset.Icc 1 N, δ * μ (Linf ((k : ℝ≥0∞) * δ)) ≤ ∫⁻ a in A, f a ∂μ := by
    have hf_meas : Measurable (A.indicator f) := measurable_of_Ici fun c ↦ by
      by_cases hc0 : c = 0
      · subst hc0; simp
      · convert (hLinf_c c).measurableSet using 1
        ext x; by_cases hx : x ∈ A <;> simp [Linf, hx, hc0]
    rw [← hstep_int _ (fun _ ↦ inter_subset_left) (fun _ ↦ hLinf_c _)]
    refine (setLIntegral_mono hf_meas fun a ha ↦ ?_).trans_eq
      (setLIntegral_congr_fun hA.isClosed.measurableSet fun _ ha ↦ indicator_of_mem ha f)
    simpa [ha] using (Finset.sum_congr rfl fun k _ ↦ hind_eq f ha k).trans_le
      (ennreal_step_sum_le N δ (f a))
  have hsum_err : ∑ _k ∈ Finset.Icc 1 N, δ * η = ε' / 2 := by
    rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, ← mul_assoc, hNδ]
    exact ENNReal.mul_div_cancel (ENNReal.coe_ne_zero.mpr hM0) ENNReal.coe_ne_top
  calc (⨅ i, ∫⁻ a in A, F i a ∂μ) ≤ ∫⁻ a in A, F iStar a ∂μ := iInf_le _ iStar
    _ ≤ δ * μ A + ∑ k ∈ Finset.Icc 1 N, δ * (μ (Linf ((k : ℝ≥0∞) * δ)) + η) :=
        hupper.trans (add_le_add_right
          (Finset.sum_le_sum fun k hk ↦ mul_le_mul_right (hLiStar k hk) δ) _)
    _ = δ * μ A + (∑ k ∈ Finset.Icc 1 N, δ * μ (Linf ((k : ℝ≥0∞) * δ))) +
          ∑ _k ∈ Finset.Icc 1 N, δ * η := by simp_rw [mul_add, Finset.sum_add_distrib, add_assoc]
    _ ≤ ε' / 2 + (∫⁻ a in A, f a ∂μ) + ε' / 2 := by gcongr; exact hsum_err.le
    _ ≤ (∫⁻ a in A, f a ∂μ) + ε := by
        rw [add_comm (ε' / 2) _, add_assoc, ENNReal.add_halves]
        exact add_le_add_right (min_le_left _ _) _

section GroupTonelli

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]

private abbrev TestFunW (K W : Set G) : Type _ :=
  {g : C(G, ℝ) // EqOn g 1 K ∧ EqOn g 0 Wᶜ ∧ ∀ x, g x ∈ Icc (0 : ℝ) 1}

omit [Group G] [IsTopologicalGroup G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G] in
private lemma hasCompactSupport_of_testFunW {K W : Set G} (hW : IsCompact W)
    (g : TestFunW K W) : HasCompactSupport g.1 :=
  HasCompactSupport.intro' hW hW.isClosed fun _ hx ↦ g.2.2.1 hx

omit [T2Space G] [MeasurableSpace G] [BorelSpace G] in
private lemma exists_testFunW_of_isOpen {K V₀ U : Set G} (hK : IsCompact K)
    (hV₀ : IsCompactSymmNhdsOne V₀) (hU_open : IsOpen U) (hKU : K ⊆ U) :
    ∃ g : TestFunW K (K * V₀), EqOn g.1 0 Uᶜ := by
  let U' : Set G := U ∩ (K * interior V₀)
  have hKU' : K ⊆ U' := subset_inter hKU fun k hk ↦
    ⟨k, hk, 1, mem_interior_iff_mem_nhds.mpr hV₀.2.2, mul_one k⟩
  have hU'W : U' ⊆ K * V₀ := inter_subset_right.trans (mul_subset_mul_left interior_subset)
  obtain ⟨f, hf1, hf0, -, hf_bdd⟩ := exists_continuous_one_zero_of_isCompact hK
    (hU_open.inter isOpen_interior.mul_left).isClosed_compl
    (disjoint_compl_right_iff_subset.mpr hKU')
  exact ⟨⟨f, hf1, fun _ hx ↦ hf0 (compl_subset_compl.mpr hU'W hx), hf_bdd⟩,
    fun _ hx ↦ hf0 (compl_subset_compl.mpr inter_subset_left hx)⟩

private lemma continuous_lintegral_testFunW (ν : Measure G) [IsFiniteMeasureOnCompacts ν]
    {B W_B : Set G} (hWB : IsCompact W_B) (gB : TestFunW B W_B) :
    Continuous (fun a : G ↦ ∫⁻ x, ENNReal.ofReal (gB.1 (a⁻¹ * x)) ∂ν) := by
  have hreal : Continuous (fun a : G ↦ ∫ x, gB.1 (a⁻¹ * x) ∂ν) := by
    simpa using continuous_integral_apply_inv_mul (gB.1.continuous.comp continuous_inv)
      ((hasCompactSupport_of_testFunW hWB gB).comp_homeomorph (Homeomorph.inv G)) (μ := ν)
  have heq : (fun a : G ↦ ∫⁻ x, ENNReal.ofReal (gB.1 (a⁻¹ * x)) ∂ν) =
      fun a ↦ ENNReal.ofReal (∫ x, gB.1 (a⁻¹ * x) ∂ν) := funext fun a ↦
    (ofReal_integral_eq_lintegral_ofReal
      ((gB.1.continuous.comp
        (continuous_const.mul continuous_id)).integrable_of_hasCompactSupport
        ((hasCompactSupport_of_testFunW hWB gB).comp_homeomorph (Homeomorph.mulLeft a⁻¹)))
      (Eventually.of_forall fun x ↦ (gB.2.2.2 (a⁻¹ * x)).1)).symm
  exact heq ▸ ENNReal.continuous_ofReal.comp hreal

private lemma iInf_lintegral_testFunW_eq (ν : Measure G) [ν.OuterRegular] {B V₀ : Set G}
    (hB : IsCompact B) (hV₀ : IsCompactSymmNhdsOne V₀) (a : G) :
    (⨅ gB : TestFunW B (B * V₀), ∫⁻ x, ENNReal.ofReal (gB.1 (a⁻¹ * x)) ∂ν) = ν ({a} * B) := by
  refine le_antisymm (le_of_forall_gt fun r hr ↦ ?_) (le_iInf fun gB ↦ ?_)
  · obtain ⟨V, haBV, hVo, hνV⟩ := Set.exists_isOpen_lt_of_lt ({a} * B) r hr
    obtain ⟨gB, hgB_U⟩ := exists_testFunW_of_isOpen hB hV₀ hVo.mul_left
      (show B ⊆ {a⁻¹} * V from fun b hb ↦
        ⟨a⁻¹, rfl, a * b, haBV ⟨a, rfl, b, hb, rfl⟩, inv_mul_cancel_left a b⟩)
    refine iInf_lt_iff.mpr ⟨gB, (lintegral_mono fun x ↦ ?_).trans_lt
      ((lintegral_indicator_one hVo.measurableSet).trans_lt hνV)⟩
    by_cases hx : x ∈ V
    · simpa [hx] using ENNReal.ofReal_le_one.mpr (gB.2.2.2 (a⁻¹ * x)).2
    · have h0 : gB.1 (a⁻¹ * x) = 0 := hgB_U fun ⟨u, hu, v, hv, heq⟩ ↦
        hx ((mul_left_cancel ((mem_singleton_iff.mp hu) ▸ heq)).symm ▸ hv)
      simp [hx, h0]
  · rw [← lintegral_indicator_one (isCompact_singleton.mul hB).isClosed.measurableSet]
    refine lintegral_mono fun x ↦ ?_
    by_cases hx : x ∈ {a} * B
    · have ⟨y, hya, b, hb, hxb⟩ := hx
      have hax : a⁻¹ * x ∈ B := by
        rw [← hxb, mem_singleton_iff.mp hya, inv_mul_cancel_left]; exact hb
      rw [indicator_of_mem hx, Pi.one_apply, gB.2.1 hax, Pi.one_apply, ENNReal.ofReal_one]
    · rw [indicator_of_notMem hx]; exact bot_le

private lemma measurable_measure_singleton_mul (ν : Measure G) [IsFiniteMeasureOnCompacts ν]
    [ν.OuterRegular] {B : Set G} (hB : IsCompact B) : Measurable (fun a : G ↦ ν ({a} * B)) := by
  obtain ⟨V₀, hV₀, -⟩ := exists_isCompactSymmNhdsOne_subset (univ_mem : (univ : Set G) ∈ 𝓝 1)
  obtain ⟨g₀, -⟩ := exists_testFunW_of_isOpen hB hV₀ isOpen_univ (subset_univ B)
  have : Nonempty (TestFunW B (B * V₀)) := ⟨g₀⟩
  simp_rw [← iInf_lintegral_testFunW_eq ν hB hV₀]
  refine measurable_of_Ici fun c ↦ ?_
  rw [show (fun a : G ↦ ⨅ gB : TestFunW B (B * V₀),
      ∫⁻ x, ENNReal.ofReal (gB.1 (a⁻¹ * x)) ∂ν) ⁻¹' Ici c =
      ⋂ gB : TestFunW B (B * V₀),
        (fun a : G ↦ ∫⁻ x, ENNReal.ofReal (gB.1 (a⁻¹ * x)) ∂ν) ⁻¹' Ici c by
    ext a; simp [le_iInf_iff]]
  exact (isClosed_iInter fun gB ↦
    isClosed_Ici.preimage (continuous_lintegral_testFunW ν (hB.mul hV₀.1) gB)).measurableSet

omit [LocallyCompactSpace G] in
private lemma setLIntegral_testFunW_swap (μ ν : Measure G) [IsFiniteMeasureOnCompacts μ]
    [IsFiniteMeasureOnCompacts ν] {A B W_B : Set G} (hA : IsCompact A) (hWB : IsCompact W_B)
    (gB : TestFunW B W_B) :
    ∫⁻ a in A, (∫⁻ x, ENNReal.ofReal (gB.1 (a⁻¹ * x)) ∂ν) ∂μ =
      ∫⁻ x, (∫⁻ a in A, ENNReal.ofReal (gB.1 (a⁻¹ * x)) ∂μ) ∂ν := by
  have hAm : MeasurableSet A := hA.isClosed.measurableSet
  have : CompactSpace A := isCompact_iff_compactSpace.mp hA
  let μA : Measure A := μ.comap Subtype.val
  have : IsFiniteMeasure μA := ⟨by
    rw [(MeasurableEmbedding.subtype_coe hAm).comap_apply, image_univ, Subtype.range_coe]
    exact hA.measure_lt_top⟩
  have : IsFiniteMeasure (ν.restrict (A * W_B)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (hA.mul hWB).measure_lt_top⟩
  let f : A → G → ℝ≥0∞ := fun a x ↦ ENNReal.ofReal (gB.1 ((a : G)⁻¹ * x))
  have hcs : HasCompactSupport (fun p : A × G ↦ gB.1 ((p.1 : G)⁻¹ * p.2)) :=
    HasCompactSupport.intro' ((isCompact_univ : IsCompact (univ : Set A)).prod (hA.mul hWB))
      (isClosed_univ.prod (hA.mul hWB).isClosed) fun ⟨a, x⟩ hnot ↦
        gB.2.2.1 fun h ↦ hnot ⟨mem_univ a, a.1, a.2, (a : G)⁻¹ * x, h, mul_inv_cancel_left a.1 x⟩
  have hf_meas : Measurable (Function.uncurry f) :=
    ENNReal.continuous_ofReal.measurable.comp <| hcs.measurable_of_prod
      (gB.1.continuous.comp ((continuous_subtype_val.comp continuous_fst).inv.mul continuous_snd))
  have hzero : ∀ (a : A) {x : G}, x ∉ A * W_B → f a x = 0 := fun a {x} hx ↦ by
    simp [f, gB.2.2.1 fun h ↦ hx ⟨a.1, a.2, (a : G)⁻¹ * x, h, mul_inv_cancel_left a.1 x⟩]
  calc ∫⁻ a in A, (∫⁻ x, ENNReal.ofReal (gB.1 (a⁻¹ * x)) ∂ν) ∂μ
      = ∫⁻ a : A, (∫⁻ x in A * W_B, f a x ∂ν) ∂μA := by
        rw [← lintegral_subtype_comap hAm]
        exact lintegral_congr fun a ↦ (setLIntegral_eq_of_support_subset
          fun x hx ↦ by by_contra h; exact hx (hzero a h)).symm
    _ = ∫⁻ x in A * W_B, (∫⁻ a : A, f a x ∂μA) ∂ν := lintegral_lintegral_swap hf_meas.aemeasurable
    _ = ∫⁻ x, (∫⁻ a in A, ENNReal.ofReal (gB.1 (a⁻¹ * x)) ∂μ) ∂ν := by
        refine (setLIntegral_congr_fun (hA.mul hWB).isClosed.measurableSet fun x _ ↦
          lintegral_subtype_comap hAm fun a ↦ ENNReal.ofReal (gB.1 (a⁻¹ * x))).trans ?_
        exact setLIntegral_eq_of_support_subset fun x hx ↦ by
          by_contra h
          exact hx ((setLIntegral_congr_fun hAm fun a ha ↦ hzero ⟨a, ha⟩ h).trans lintegral_zero)

omit [T2Space G] in
private lemma measure_inv_eq_self_of_isCompact_closure (m : Measure G) [m.IsHaarMeasure]
    [m.IsMulRightInvariant] {S : Set G} (hS : IsCompact (closure S)) : m S⁻¹ = m S := by
  have : IsFiniteMeasureOnCompacts m.inv :=
    ⟨fun K hK ↦ by rw [Measure.inv_apply]; exact hK.inv.measure_lt_top⟩
  have hsc : ∀ {E : Set G}, IsCompact (closure E) → m E⁻¹ = haarScalarFactor m.inv m • m E :=
    fun hE ↦ Measure.inv_apply m _ ▸ measure_isMulInvariant_eq_smul_of_isCompact_closure m.inv m hE
  obtain ⟨B, hB, -⟩ := exists_isCompactSymmNhdsOne_subset (univ_mem : (univ : Set G) ∈ 𝓝 1)
  have hc : (haarScalarFactor m.inv m : ℝ≥0∞) = 1 := by
    have h1 := hsc hB.1.closure; rw [hB.2.1, ENNReal.smul_def, smul_eq_mul] at h1
    exact (ENNReal.mul_left_inj (m.measure_pos_of_mem_nhds hB.2.2).ne'
      hB.1.measure_lt_top.ne).mp (by rw [one_mul]; exact h1.symm)
  rw [hsc hS, ENNReal.smul_def, hc, one_smul]

omit [LocallyCompactSpace G] [T2Space G] in
private lemma invMeasure_props (ν : Measure G) [IsFiniteMeasureOnCompacts ν] [ν.OuterRegular] :
    let ν' : Measure G := Measure.map (Homeomorph.inv G) ν
    (∀ S : Set G, ν' S = ν S⁻¹) ∧ IsFiniteMeasureOnCompacts ν' ∧ ν'.OuterRegular := by
  let e : G ≃ₜ G := Homeomorph.inv G
  have hap : ∀ S : Set G, Measure.map e ν S = ν S⁻¹ := fun S ↦ e.toMeasurableEquiv.map_apply S
  exact ⟨hap, ⟨fun K hK ↦ by rw [hap]; exact hK.inv.measure_lt_top⟩, Measure.OuterRegular.map e ν⟩

/-- Left-slice Tonelli identity for compact sets on a unimodular locally compact group without
second-countability or $\sigma$-compactness:
$\int_A \nu(a B)\,\mathrm{d}m(a) = \int_G m(A \cap x B^{-1})\,\mathrm{d}\nu(x)$. -/
theorem lintegral_measure_singleton_mul_eq (m : Measure G) [m.IsHaarMeasure]
    [m.IsMulRightInvariant] (ν : Measure G) [IsFiniteMeasureOnCompacts ν] [ν.OuterRegular]
    {A B : Set G} (hA : IsCompact A) (hB : IsCompact B) :
    ∫⁻ a in A, ν ({a} * B) ∂m = ∫⁻ x, m (A ∩ ({x} * B⁻¹)) ∂ν := by
  let μ : Measure G := haar
  have hc_pos : (0 : ℝ≥0∞) < haarScalarFactor m μ :=
    ENNReal.coe_pos.mpr (haarScalarFactor_pos_of_isHaarMeasure m μ)
  have hμ_inv : ∀ {S : Set G}, IsCompact (closure S) → μ S⁻¹ = μ S := fun {S} hS ↦ by
    have h1 := measure_inv_eq_self_of_isCompact_closure m hS
    rw [measure_isMulInvariant_eq_smul_of_isCompact_closure m μ
        (hS.inv.closure_of_subset (inv_subset_inv.mpr subset_closure)),
      measure_isMulInvariant_eq_smul_of_isCompact_closure m μ hS,
      ENNReal.smul_def, ENNReal.smul_def, smul_eq_mul, smul_eq_mul] at h1
    exact (ENNReal.mul_right_inj hc_pos.ne' ENNReal.coe_ne_top).mp h1
  obtain ⟨V₀, hV₀, -⟩ := exists_isCompactSymmNhdsOne_subset (univ_mem : (univ : Set G) ∈ 𝓝 1)
  let W_B : Set G := B * V₀
  have hWB : IsCompact W_B := hB.mul hV₀.1
  let F : TestFunW B W_B → G → ℝ≥0∞ := fun gB a ↦ ∫⁻ x, ENNReal.ofReal (gB.1 (a⁻¹ * x)) ∂ν
  obtain ⟨g₀, -⟩ := exists_testFunW_of_isOpen hB hV₀ isOpen_univ (subset_univ B)
  have : Nonempty (TestFunW B W_B) := ⟨g₀⟩
  have hF_dir : Directed (· ≥ ·) F := fun g₁ g₂ ↦
    ⟨⟨g₁.1 ⊓ g₂.1,
      fun x hx ↦ by simp only [ContinuousMap.inf_apply, g₁.2.1 hx, g₂.2.1 hx, min_self],
      fun x hx ↦ by simp only [ContinuousMap.inf_apply, g₁.2.2.1 hx, g₂.2.2.1 hx, min_self],
      fun x ↦ ⟨le_min (g₁.2.2.2 x).1 (g₂.2.2.2 x).1, (min_le_left _ _).trans (g₁.2.2.2 x).2⟩⟩,
      fun _ ↦ lintegral_mono fun _ ↦ ENNReal.ofReal_le_ofReal (min_le_left _ _),
      fun _ ↦ lintegral_mono fun _ ↦ ENNReal.ofReal_le_ofReal (min_le_right _ _)⟩
  have hF_bdd : ∃ M : ℝ≥0, ∀ gB : TestFunW B W_B, ∀ a ∈ A, F gB a ≤ M := by
    refine ⟨(ν (A * W_B)).toNNReal, fun gB a ha ↦ ?_⟩
    rw [ENNReal.coe_toNNReal (hA.mul hWB).measure_lt_top.ne,
      ← lintegral_indicator_one (hA.mul hWB).isClosed.measurableSet]
    refine lintegral_mono fun x ↦ ?_
    by_cases hx : x ∈ A * W_B
    · simpa [hx] using ENNReal.ofReal_le_one.mpr (gB.2.2.2 (a⁻¹ * x)).2
    · simp [hx, gB.2.2.1 fun h ↦ hx ⟨a, ha, a⁻¹ * x, h, mul_inv_cancel_left a x⟩]
  have hLHS : ∫⁻ a in A, ν ({a} * B) ∂μ = ⨅ gB : TestFunW B W_B, ∫⁻ a in A, F gB a ∂μ := by
    simp_rw [← iInf_lintegral_testFunW_eq ν hB hV₀]
    exact lintegral_iInf_directed_of_continuous μ hA hA.measure_lt_top.ne hF_dir
      (continuous_lintegral_testFunW ν hWB) hF_bdd
  have hRHS : (⨅ gB : TestFunW B W_B,
      ∫⁻ x, (∫⁻ a in A, ENNReal.ofReal (gB.1 (a⁻¹ * x)) ∂μ) ∂ν) =
      ∫⁻ x, μ (A ∩ ({x} * B⁻¹)) ∂ν := by
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (le_iInf fun gB ↦ ?_)
    · have hAW_top : ν (A * W_B) ≠ ⊤ := (hA.mul hWB).measure_lt_top.ne
      let δ : ℝ≥0∞ := min 1 (ε / (ν (A * W_B) + 1))
      have hδ_pos : 0 < δ := lt_min zero_lt_one <|
        ENNReal.div_pos hε.ne' (ENNReal.add_ne_top.mpr ⟨hAW_top, ENNReal.one_ne_top⟩)
      obtain ⟨U, hBU, hUo, -, hμU_diff⟩ :=
        hB.isClosed.measurableSet.exists_isOpen_sdiff_lt (hB.measure_lt_top (μ := μ)).ne hδ_pos.ne'
      let U₁ : Set G := U ∩ (B * interior V₀)
      have hU₁o : IsOpen U₁ := hUo.inter isOpen_interior.mul_left
      have hU₁W : U₁ ⊆ W_B := inter_subset_right.trans (mul_subset_mul_left interior_subset)
      obtain ⟨gB, hgB_U₁⟩ := exists_testFunW_of_isOpen hB hV₀ hU₁o
        (subset_inter hBU fun b hb ↦ ⟨b, hb, 1, mem_interior_iff_mem_nhds.mpr hV₀.2.2, mul_one b⟩)
      have hU₁_diff : μ (U₁ \ B) ≤ δ :=
        ((measure_mono (sdiff_subset_sdiff inter_subset_left Subset.rfl)).trans_lt hμU_diff).le
      have hdom : ∀ x : G, (∫⁻ a in A, ENNReal.ofReal (gB.1 (a⁻¹ * x)) ∂μ) ≤
          μ (A ∩ ({x} * B⁻¹)) + (A * W_B).indicator (fun _ ↦ μ (U₁ \ B)) x := fun x ↦ by
        by_cases hx : x ∈ A * W_B
        · have hT : MeasurableSet ({x} * U₁⁻¹) := hU₁o.inv.mul_left.measurableSet
          have hsub : A ∩ ({x} * U₁⁻¹) ⊆ (A ∩ ({x} * B⁻¹)) ∪ ({x} * (U₁ \ B)⁻¹) := fun a ⟨haA,
            y, hyx, z, hz, haz⟩ ↦ (em (z⁻¹ ∈ B)).elim (fun h ↦ Or.inl ⟨haA, y, hyx, z, h, haz⟩)
              (fun h ↦ Or.inr ⟨y, hyx, z, ⟨hz, h⟩, haz⟩)
          calc (∫⁻ a in A, ENNReal.ofReal (gB.1 (a⁻¹ * x)) ∂μ)
              ≤ ∫⁻ a in A, ({x} * U₁⁻¹).indicator (fun _ ↦ (1 : ℝ≥0∞)) a ∂μ :=
                setLIntegral_mono (measurable_const.indicator hT) fun a _ ↦ by
                  by_cases haU : a⁻¹ * x ∈ U₁
                  · rw [indicator_of_mem (show a ∈ {x} * U₁⁻¹ from
                      ⟨x, rfl, (a⁻¹ * x)⁻¹, Set.inv_mem_inv.mpr haU, by group⟩)]
                    exact ENNReal.ofReal_le_one.mpr (gB.2.2.2 (a⁻¹ * x)).2
                  · simp [hgB_U₁ haU]
            _ = μ (A ∩ ({x} * U₁⁻¹)) := by
                rw [lintegral_indicator hT, setLIntegral_const, one_mul, Measure.restrict_apply hT,
                  inter_comm]
            _ ≤ μ (A ∩ ({x} * B⁻¹)) + (A * W_B).indicator (fun _ ↦ μ (U₁ \ B)) x := by
                rw [indicator_of_mem hx,
                  ← hμ_inv (hWB.closure_of_subset (sdiff_subset.trans hU₁W)),
                  ← measure_singleton_mul_eq μ x (U₁ \ B)⁻¹]
                exact (measure_mono hsub).trans (measure_union_le _ _)
        · have hzero : EqOn (fun a ↦ ENNReal.ofReal (gB.1 (a⁻¹ * x))) (fun _ ↦ 0) A := fun a ha ↦
            by simp [gB.2.2.1 fun h ↦ hx ⟨a, ha, a⁻¹ * x, h, mul_inv_cancel_left a x⟩]
          rw [setLIntegral_congr_fun hA.isClosed.measurableSet hzero, lintegral_zero]
          exact bot_le
      refine ((iInf_le _ gB).trans (lintegral_mono hdom)).trans ?_
      rw [lintegral_add_right _ (measurable_const.indicator (hA.mul hWB).isClosed.measurableSet),
        lintegral_indicator (hA.mul hWB).isClosed.measurableSet, setLIntegral_const]
      refine add_le_add_right ?_ _
      rw [mul_comm]
      exact (mul_le_mul' le_self_add hU₁_diff).trans
        ((mul_le_mul_right (min_le_right _ _) _).trans_eq
          (ENNReal.mul_div_cancel (by simp)
            (ENNReal.add_ne_top.mpr ⟨hAW_top, ENNReal.one_ne_top⟩)))
    · refine lintegral_mono fun x ↦ ?_
      have hmB : MeasurableSet ({x} * B⁻¹) :=
        (isCompact_singleton.mul hB.inv).isClosed.measurableSet
      rw [show μ (A ∩ ({x} * B⁻¹)) = ∫⁻ a in A, ({x} * B⁻¹).indicator (fun _ ↦ (1 : ℝ≥0∞)) a ∂μ by
        rw [lintegral_indicator hmB, setLIntegral_const, one_mul, Measure.restrict_apply hmB,
          inter_comm]]
      refine setLIntegral_mono (ENNReal.continuous_ofReal.comp
        (gB.1.continuous.comp (continuous_inv.mul continuous_const))).measurable fun a _ ↦ ?_
      by_cases ha : a ∈ {x} * B⁻¹
      · have ⟨y, hyx, z, hz, haz⟩ := ha
        have hax : a⁻¹ * x ∈ B :=
          (by rw [← haz, mem_singleton_iff.mp hyx]; group : a⁻¹ * x = z⁻¹) ▸ hz
        rw [indicator_of_mem ha, gB.2.1 hax, Pi.one_apply, ENNReal.ofReal_one]
      · rw [indicator_of_notMem ha]; exact bot_le
  have hμ_eq : ∫⁻ a in A, ν ({a} * B) ∂μ = ∫⁻ x, μ (A ∩ ({x} * B⁻¹)) ∂ν :=
    hLHS.trans ((iInf_congr (setLIntegral_testFunW_swap μ ν hA hWB)).trans hRHS)
  have hres : m.restrict A = (haarScalarFactor m μ : ℝ≥0∞) • μ.restrict A := by
    ext s hs; rw [Measure.restrict_apply hs, smul_apply, Measure.restrict_apply hs,
      measure_isMulInvariant_eq_smul_of_isCompact_closure m μ
        (hA.closure_of_subset inter_subset_right), ENNReal.smul_def, smul_eq_mul]
  rw [hres, lintegral_smul_measure, smul_eq_mul, hμ_eq,
    ← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  exact lintegral_congr fun x ↦ by
    rw [measure_isMulInvariant_eq_smul_of_isCompact_closure m μ
      (hA.closure_of_subset inter_subset_left), ENNReal.smul_def, smul_eq_mul]

/-- Right-slice Tonelli identity for compact sets on a unimodular locally compact group:
$\int_B \nu(A b)\,\mathrm{d}m(b) = \int_G m(B \cap A^{-1} x)\,\mathrm{d}\nu(x)$. -/
theorem lintegral_measure_mul_singleton_eq (m : Measure G) [m.IsHaarMeasure]
    [m.IsMulRightInvariant] (ν : Measure G) [IsFiniteMeasureOnCompacts ν] [ν.OuterRegular]
    {A B : Set G} (hA : IsCompact A) (hB : IsCompact B) :
    ∫⁻ b in B, ν (A * {b}) ∂m = ∫⁻ x, m (B ∩ (A⁻¹ * {x})) ∂ν := by
  let e : G ≃ₜ G := Homeomorph.inv G
  let ν' : Measure G := Measure.map e ν
  obtain ⟨hν'_ap, hν'_fin, hν'_reg⟩ := invMeasure_props ν
  have hm_map : Measure.map e (m.restrict B) = m.restrict B⁻¹ := by
    ext S hS
    rw [Measure.map_apply e.measurable hS, Measure.restrict_apply (hS.preimage e.measurable),
      Measure.restrict_apply hS,
      ← measure_inv_eq_self_of_isCompact_closure m (hB.closure_of_subset inter_subset_right)]
    congr 1; ext y; simp [e]
  have hLHS : ∫⁻ a in B⁻¹, ν' ({a} * A⁻¹) ∂m = ∫⁻ b in B, ν (A * {b}) ∂m := by
    rw [← hm_map, e.measurableEmbedding.lintegral_map]
    refine lintegral_congr fun b ↦ ?_
    rw [hν'_ap]; congr 1; ext y; simp only [e, mul_inv_rev, inv_inv, inv_singleton]
    change y ∈ A * {(b⁻¹)⁻¹} ↔ y ∈ A * {b}; rw [inv_inv]
  have hRHS : ∫⁻ y, m (B⁻¹ ∩ ({y} * (A⁻¹)⁻¹)) ∂ν' = ∫⁻ x, m (B ∩ (A⁻¹ * {x})) ∂ν := by
    rw [e.measurableEmbedding.lintegral_map]
    refine lintegral_congr fun x ↦ ?_
    change m (B⁻¹ ∩ ({x⁻¹} * (A⁻¹)⁻¹)) = m (B ∩ (A⁻¹ * {x}))
    rw [← measure_inv_eq_self_of_isCompact_closure m (hB.inv.closure_of_subset inter_subset_left)]
    congr 1; ext y; simp [inter_inv, mul_inv_rev]
  rw [← hLHS, lintegral_measure_singleton_mul_eq m ν' hB.inv hA.inv, hRHS]

/-- Unimodular Tonelli swap for compact subsets $A, B \subseteq G$ and any locally finite
outer-regular Borel measure $\nu$ without second-countability or $\sigma$-compactness:
$\int_A \nu(a B)\,\mathrm{d}m(a) = \int_B \nu(A b)\,\mathrm{d}m(b)$. -/
theorem lintegral_measure_mul_eq (m : Measure G) [m.IsHaarMeasure] [m.IsMulRightInvariant]
    (ν : Measure G) [IsFiniteMeasureOnCompacts ν] [ν.OuterRegular] {A B : Set G}
    (hA : IsCompact A) (hB : IsCompact B) :
    ∫⁻ a in A, ν ({a} * B) ∂m = ∫⁻ b in B, ν (A * {b}) ∂m := by
  rw [lintegral_measure_singleton_mul_eq m ν hA hB, lintegral_measure_mul_singleton_eq m ν hA hB]
  refine lintegral_congr fun x ↦ ?_
  have hset : {x} * (B ∩ (A⁻¹ * {x}))⁻¹ = A ∩ ({x} * B⁻¹) := by
    ext a; simp only [singleton_mul, mul_singleton, mem_image, mem_inter_iff, Set.mem_inv]
    refine ⟨fun ⟨z, ⟨hzB, u, huA, hux⟩, hxz⟩ ↦ ?_, fun ⟨haA, z, hzB, hxz⟩ ↦
      ⟨z, ⟨hzB, a⁻¹, by simpa using haA, by rw [← hxz]; group⟩, hxz⟩⟩
    have hz_eq : z = (u * x)⁻¹ := by simpa using congrArg Inv.inv hux.symm
    exact ⟨(by rw [← hxz, hz_eq]; group : a = u⁻¹) ▸ huA, z, hzB, hxz⟩
  rw [← hset, measure_singleton_mul_eq m x,
    measure_inv_eq_self_of_isCompact_closure m (hB.closure_of_subset inter_subset_left)]

end GroupTonelli

end TonelliSwap

/-! ### 3. Lemma 4.5, Remark 4.6, and Sharpness Counterexamples for `0 < m(A)` -/

section ExistentialTranslateBounds

section GroupBounds

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]

/-- Repaired existential lower translate bound: if $A \in \mathcal{K}_p(m)$, $B \subseteq G$ is
compact, $C < \infty$, and $C \cdot m(A) \le \nu(A b)$ for all $b \in B$, then there exists
$a \in A$ such that $C \cdot m(B) \le \nu(a B)$. -/
theorem exists_mem_measure_mul_ge (m : Measure G) [m.IsHaarMeasure] [m.IsMulRightInvariant]
    (ν : Measure G) [IsFiniteMeasureOnCompacts ν] [ν.OuterRegular] {A B : Set G} {C : ℝ≥0∞}
    (hA : A ∈ posCompactSets m) (hB : IsCompact B) (hC : C ≠ ⊤)
    (hbound : ∀ b ∈ B, C * m A ≤ ν (A * {b})) : ∃ a ∈ A, C * m B ≤ ν ({a} * B) := by
  by_contra! hlt
  have hfin : ∫⁻ a in A, ν ({a} * B) ∂m ≠ ⊤ :=
    ((setLIntegral_mono measurable_const fun a ha ↦ (hlt a ha).le).trans_lt <| by
      rw [setLIntegral_const]
      exact ENNReal.mul_lt_top (ENNReal.mul_lt_top hC.lt_top hB.measure_lt_top)
        hA.1.measure_lt_top).ne
  have hint_lt : ∫⁻ a in A, ν ({a} * B) ∂m < C * m A * m B :=
    (setLIntegral_strict_mono hA.1.isClosed.measurableSet hA.2.ne' measurable_const hfin
      (Eventually.of_forall hlt)).trans_eq (by rw [setLIntegral_const]; ring)
  obtain ⟨hν'_ap, hν'_fin, hν'_reg⟩ := invMeasure_props ν
  have hmeas_rhs : Measurable (fun b : G ↦ ν (A * {b})) := by
    have heq : (fun b : G ↦ ν (A * {b})) =
        fun b ↦ Measure.map (Homeomorph.inv G) ν ({b⁻¹} * A⁻¹) := funext fun b ↦ by
      rw [hν'_ap]; congr 1; ext y; simp [mul_inv_rev]
    exact heq ▸ (measurable_measure_singleton_mul _ hA.1.inv).comp measurable_inv
  have hint_ge : C * m A * m B ≤ ∫⁻ b in B, ν (A * {b}) ∂m :=
    (setLIntegral_const B (C * m A)).symm.trans_le (setLIntegral_mono hmeas_rhs hbound)
  exact (hint_lt.trans_le (lintegral_measure_mul_eq m ν hA.1 hB ▸ hint_ge)).false

/-- Repaired existential upper translate bound: if $A \in \mathcal{K}_p(m)$, $B \subseteq G$ is
compact, $C < \infty$, and $\nu(A b) \le C \cdot m(A)$ for all $b \in B$, then there exists
$a \in A$ such that $\nu(a B) \le C \cdot m(B)$. -/
theorem exists_mem_measure_mul_le (m : Measure G) [m.IsHaarMeasure] [m.IsMulRightInvariant]
    (ν : Measure G) [IsFiniteMeasureOnCompacts ν] [ν.OuterRegular] {A B : Set G} {C : ℝ≥0∞}
    (hA : A ∈ posCompactSets m) (hB : IsCompact B) (hC : C ≠ ⊤)
    (hbound : ∀ b ∈ B, ν (A * {b}) ≤ C * m A) : ∃ a ∈ A, ν ({a} * B) ≤ C * m B := by
  by_contra! hgt
  have hfin : ∫⁻ _ in A, C * m B ∂m ≠ ⊤ := by
    rw [setLIntegral_const]
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top hC hB.measure_lt_top.ne) hA.1.measure_lt_top.ne
  have hint_gt : C * m A * m B < ∫⁻ a in A, ν ({a} * B) ∂m :=
    (by rw [setLIntegral_const]; ring : C * m A * m B = ∫⁻ _ in A, C * m B ∂m).trans_lt
      (setLIntegral_strict_mono hA.1.isClosed.measurableSet hA.2.ne'
        (measurable_measure_singleton_mul ν hB) hfin (Eventually.of_forall hgt))
  have hint_le : ∫⁻ b in B, ν (A * {b}) ∂m ≤ C * m A * m B :=
    (setLIntegral_mono measurable_const hbound).trans_eq (setLIntegral_const B (C * m A))
  exact (hint_gt.trans_le (lintegral_measure_mul_eq m ν hA.1 hB ▸ hint_le)).false

end GroupBounds

private lemma multRealMapVolume_props :
    let m : Measure (Multiplicative ℝ) := Measure.map Multiplicative.ofAdd (volume : Measure ℝ)
    m.IsHaarMeasure ∧ m.IsMulRightInvariant ∧ m.Regular ∧
      m {(1 : Multiplicative ℝ)} = 0 ∧
      m (Multiplicative.ofAdd '' Icc (0 : ℝ) 1) = 1 ∧
      IsCompact (Multiplicative.ofAdd '' Icc (0 : ℝ) 1) := by
  have hm : Measure.map Multiplicative.ofAdd (volume : Measure ℝ) =
      ((volume : Measure ℝ) : Measure (Multiplicative ℝ)) := by
    ext S hS; exact Measure.map_apply (show Measurable Multiplicative.ofAdd from measurable_id) hS
  have hmA : ((volume : Measure ℝ) : Measure (Multiplicative ℝ)) {(1 : Multiplicative ℝ)} = 0 :=
    Real.volume_singleton
  have hmB : ((volume : Measure ℝ) : Measure (Multiplicative ℝ))
      (Multiplicative.ofAdd '' Icc (0 : ℝ) 1) = 1 := by
    change (volume : Measure ℝ) (id '' Icc (0 : ℝ) 1) = 1
    rw [image_id, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]
  dsimp only; rw [hm]
  have hhaar : Measure.IsHaarMeasure (G := Multiplicative ℝ) (volume : Measure ℝ) := inferInstance
  have hright : Measure.IsMulRightInvariant (G := Multiplicative ℝ) (volume : Measure ℝ) :=
    ⟨fun g ↦ by
      simp_rw [mul_comm]
      exact (TauCeti.instIsMulLeftInvariantMultiplicative
        (volume : Measure ℝ)).map_mul_left_eq_self g⟩
  exact ⟨hhaar, hright, (inferInstance : (volume : Measure ℝ).Regular), hmA, hmB,
    isCompact_Icc.image (show Continuous (Multiplicative.ofAdd : ℝ → Multiplicative ℝ) from
      continuous_id)⟩

/-- Counterexample showing $0 < m(A)$ cannot be omitted in `exists_mem_measure_mul_ge`. -/
theorem not_exists_mem_measure_mul_ge_of_measure_zero_example :
    let m : Measure (Multiplicative ℝ) := Measure.map Multiplicative.ofAdd (volume : Measure ℝ)
    let ν : Measure (Multiplicative ℝ) := 0
    let A : Set (Multiplicative ℝ) := {1}
    let B : Set (Multiplicative ℝ) := Multiplicative.ofAdd '' Icc (0 : ℝ) 1
    let C : ℝ≥0∞ := 1
    m.IsHaarMeasure ∧ m.IsMulRightInvariant ∧ IsFiniteMeasureOnCompacts ν ∧ ν.Regular ∧
      A ∈ compactSets (Multiplicative ℝ) ∧ m A = 0 ∧ B ∈ posCompactSets m ∧ m B = 1 ∧
      0 < C ∧ C ≠ ⊤ ∧ (∀ b ∈ B, C * m A ≤ ν (A * {b})) ∧
      ¬ ∃ a ∈ A, C * m B ≤ ν ({a} * B) := by
  dsimp only; obtain ⟨hhaar, hright, -, hmA, hmB, hBc⟩ := multRealMapVolume_props
  refine ⟨hhaar, hright, inferInstance, inferInstance,
    ⟨isCompact_singleton, singleton_nonempty 1⟩, hmA, ⟨hBc, hmB ▸ zero_lt_one⟩, hmB,
    zero_lt_one, ENNReal.one_ne_top, fun _ _ ↦ by rw [hmA, mul_zero]; exact bot_le, ?_⟩
  rintro ⟨a, ha, hge⟩; rw [mem_singleton_iff.mp ha, hmB, one_mul] at hge; simp at hge

/-- Counterexample showing $0 < m(A)$ cannot be omitted in `exists_mem_measure_mul_le`. -/
theorem not_exists_mem_measure_mul_le_of_measure_zero_example :
    let m : Measure (Multiplicative ℝ) := Measure.map Multiplicative.ofAdd (volume : Measure ℝ)
    let A : Set (Multiplicative ℝ) := {1}
    let B : Set (Multiplicative ℝ) := Multiplicative.ofAdd '' Icc (0 : ℝ) 1
    let C : ℝ≥0∞ := 1 / 2
    m.IsHaarMeasure ∧ m.IsMulRightInvariant ∧ m.Regular ∧ IsDeloneMeasure m ∧
      A ∈ compactSets (Multiplicative ℝ) ∧ m A = 0 ∧ B ∈ posCompactSets m ∧ m B = 1 ∧
      0 < C ∧ C ≠ ⊤ ∧ (∀ b ∈ B, m (A * {b}) ≤ C * m A) ∧
      ¬ ∃ a ∈ A, m ({a} * B) ≤ C * m B := by
  dsimp only
  let m : Measure (Multiplicative ℝ) := Measure.map Multiplicative.ofAdd (volume : Measure ℝ)
  obtain ⟨hhaar, hright, hreg, hmA, hmB, hBc⟩ := multRealMapVolume_props
  refine ⟨hhaar, hright, hreg, @isDeloneMeasure_haar _ _ _ _ _ _ _ m hhaar hright,
    ⟨isCompact_singleton, singleton_nonempty 1⟩, hmA, ⟨hBc, hmB ▸ zero_lt_one⟩, hmB,
    by norm_num, by norm_num, fun b _ ↦ ?_, ?_⟩
  · rw [hmA, mul_zero, singleton_one, one_mul,
      show {(b : Multiplicative ℝ)} = (fun y ↦ y * b⁻¹) ⁻¹' {1} by ext; simp,
      @measure_preimage_mul_right _ _ _ _ m hright, hmA]
  · rintro ⟨a, ha, hle⟩; rw [mem_singleton_iff.mp ha, singleton_one, one_mul, hmB, mul_one] at hle
    exact (by norm_num : ¬ (1 : ℝ≥0∞) ≤ 1 / 2) hle

end ExistentialTranslateBounds

/-! ### 4. Theorem 4.3: Comparison of Beurling and Leptin Densities -/

section BeurlingLeptinComparison

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]

omit [T2Space G] in
/-- Elementary upper comparison $L_\nu^- \le B_\nu^- \cdot I(G)$ on unimodular groups. -/
theorem lowerLeptinDensity_le_lowerBeurlingDensity_mul_leptinInvariant (m : Measure G)
    [m.IsHaarMeasure] [m.IsMulRightInvariant] (ν : Measure G) :
    lowerLeptinDensity m ν ≤ lowerBeurlingDensity m ν * leptinInvariant m := by
  have hstep : ∀ K ∈ compactSets G, ∀ A ∈ posCompactSets m,
      (⨅ B ∈ posCompactSets m, ν (K * B) / m B) ≤
        lowerBeurlingDensity m ν * (m (K * A) / m A) := fun K hK A hA ↦ by
    have hKA : K * A ∈ posCompactSets m := mul_left_mem_posCompactSets hK hA
    let c : ℝ≥0∞ := m (K * A) / m A
    have hc_pos : 0 < c := ENNReal.div_pos hKA.2.ne' hA.1.measure_lt_top.ne
    have hc_top : c ≠ ⊤ := ENNReal.div_ne_top hKA.1.measure_lt_top.ne hA.2.ne'
    refine ((ENNReal.div_le_iff_le_mul (Or.inl hc_pos.ne') (Or.inl hc_top)).mp
      (le_iInf fun s ↦ ?_)).trans
      (mul_le_mul_left (le_biSup (fun B ↦ ⨅ s : G, ν (B * {s}) / m B) hKA) c)
    rw [ENNReal.div_le_iff_le_mul (Or.inl hc_pos.ne') (Or.inl hc_top)]
    exact (biInf_le _ (mul_singleton_mem_posCompactSets hA s)).trans_eq <| by
      rw [mul_assoc, measure_mul_singleton_eq m A s,
        ← ENNReal.div_mul_div_cancel hKA.2.ne' hKA.1.measure_lt_top.ne]
  by_cases hb0 : lowerBeurlingDensity m ν = 0
  · obtain ⟨A₀, hA₀⟩ := posCompactSets_nonempty m; rw [lowerLeptinDensity_def]
    exact (iSup₂_le fun K hK ↦ (hstep K hK A₀ hA₀).trans (by simp [hb0])).trans bot_le
  · by_cases hb_top : lowerBeurlingDensity m ν = ⊤
    · rw [hb_top, ENNReal.top_mul (zero_lt_one.trans_le (one_le_leptinInvariant m)).ne']
      exact le_top
    · rw [lowerLeptinDensity_def, leptinInvariant_def]; refine iSup₂_le fun K hK ↦ ?_
      have hdiv : (⨅ B ∈ posCompactSets m, ν (K * B) / m B) / lowerBeurlingDensity m ν ≤
          ⨅ A ∈ posCompactSets m, m (K * A) / m A :=
        le_iInf₂ fun A hA ↦ (ENNReal.div_le_iff_le_mul (Or.inl hb0) (Or.inl hb_top)).mpr
          (mul_comm _ (lowerBeurlingDensity m ν) ▸ hstep K hK A hA)
      exact ((ENNReal.div_le_iff_le_mul (Or.inl hb0) (Or.inl hb_top)).mp hdiv).trans
        ((mul_comm _ _).le.trans (mul_le_mul_right
          (le_biSup (fun K' ↦ ⨅ A ∈ posCompactSets m, m (K' * A) / m A) hK) _))

omit [LocallyCompactSpace G] [T2Space G] in
/-- Elementary lower comparison $I(G)^{-1} \cdot B_\nu^+ \le L_\nu^+$ on unimodular groups. -/
theorem leptinInvariant_inv_mul_upperBeurlingDensity_le_upperLeptinDensity (m : Measure G)
    [m.IsHaarMeasure] [m.IsMulRightInvariant] (ν : Measure G) :
    (leptinInvariant m)⁻¹ * upperBeurlingDensity m ν ≤ upperLeptinDensity m ν := by
  rw [← upperLeptinDensity_self m, upperLeptinDensity_def m m, upperLeptinDensity_def m ν]
  refine le_iInf₂ fun K hK ↦
    (mul_le_mul_left (biInf_le (fun K' ↦ ⨆ A ∈ posCompactSets m, m A / m (K' * A)) hK) _).trans ?_
  rw [ENNReal.iSup_mul]; refine iSup_le fun A ↦ ?_
  by_cases hA : A ∈ posCompactSets m
  · rw [iSup_pos hA]; refine (mul_le_mul_right (biInf_le _ hA) _).trans ?_
    rw [ENNReal.mul_iSup]; refine iSup_le fun s ↦ ?_
    rw [mul_comm, ENNReal.div_mul_div_cancel hA.2.ne' hA.1.measure_lt_top.ne,
      ← measure_mul_singleton_eq m (K * A) s, mul_assoc]
    exact le_biSup (fun A' ↦ ν A' / m (K * A')) (mul_singleton_mem_posCompactSets hA s)
  · simp [hA]

/-- Lower Beurling density is at most lower Leptin density ($B_\nu^- \le L_\nu^-$). -/
theorem lowerBeurlingDensity_le_lowerLeptinDensity (m : Measure G) [m.IsHaarMeasure]
    [m.IsMulRightInvariant] (ν : Measure G) [IsFiniteMeasureOnCompacts ν] [ν.OuterRegular] :
    lowerBeurlingDensity m ν ≤ lowerLeptinDensity m ν := by
  by_contra! hlt
  obtain ⟨c, hc_gt, hc_lt⟩ := exists_between hlt
  have hc_top : c ≠ ⊤ := (lt_of_lt_of_le hc_lt le_top).ne
  simp only [lowerBeurlingDensity_def, lt_iSup_iff, exists_prop] at hc_lt
  obtain ⟨A, hA, hA_gt⟩ := hc_lt
  have hbound : ∀ s : G, c * m A ≤ ν (A * {s}) := fun s ↦
    (ENNReal.le_div_iff_mul_le (Or.inl hA.2.ne') (Or.inl hA.1.measure_lt_top.ne)).mp
      (hA_gt.le.trans (iInf_le _ s))
  rw [lowerLeptinDensity_def] at hc_gt
  refine hc_gt.not_ge ((le_iInf₂ fun S hS ↦ ?_).trans
    (le_biSup (fun K ↦ ⨅ S ∈ posCompactSets m, ν (K * S) / m S)
      (posCompactSets_subset_compactSets m hA)))
  obtain ⟨a, haA, haS⟩ := exists_mem_measure_mul_ge m ν hA hS.1 hc_top fun s _ ↦ hbound s
  exact (ENNReal.le_div_iff_mul_le (Or.inl hS.2.ne') (Or.inl hS.1.measure_lt_top.ne)).mpr
    (haS.trans (measure_mono (mul_subset_mul_right (singleton_subset_iff.mpr haA))))

/-- Upper Leptin density is at most upper Beurling density ($L_\nu^+ \le B_\nu^+$). -/
theorem upperLeptinDensity_le_upperBeurlingDensity (m : Measure G) [m.IsHaarMeasure]
    [m.IsMulRightInvariant] (ν : Measure G) [IsFiniteMeasureOnCompacts ν] [ν.OuterRegular] :
    upperLeptinDensity m ν ≤ upperBeurlingDensity m ν := by
  by_cases hb_top : upperBeurlingDensity m ν = ⊤
  · simp [hb_top]
  rw [upperLeptinDensity_def]; refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let C : ℝ≥0∞ := upperBeurlingDensity m ν + min ε 1
  have hC_top : C ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨hb_top, (lt_of_le_of_lt (min_le_right _ _) ENNReal.one_lt_top).ne⟩
  have hlt : upperBeurlingDensity m ν < C :=
    ENNReal.lt_add_right hb_top (lt_min hε zero_lt_one).ne'
  simp only [upperBeurlingDensity_def, iInf_lt_iff, exists_prop] at hlt
  obtain ⟨A, hA, hA_lt⟩ := hlt
  have hbound : ∀ t : G, ν (A * {t}) ≤ C * m A := fun t ↦
    (ENNReal.div_le_iff_le_mul (Or.inl hA.2.ne') (Or.inl hA.1.measure_lt_top.ne)).mp
      ((le_iSup (fun s ↦ ν (A * {s}) / m A) t).trans hA_lt.le)
  have hAinv : A⁻¹ ∈ compactSets G := inv_mem_compactSets (posCompactSets_subset_compactSets m hA)
  refine (biInf_le (fun K ↦ ⨆ S ∈ posCompactSets m, ν S / m (K * S)) hAinv).trans
    ((iSup₂_le fun S hS ↦ ?_).trans
      (add_le_add_right (min_le_left ε 1) (upperBeurlingDensity m ν)))
  have hB : A⁻¹ * S ∈ posCompactSets m := mul_left_mem_posCompactSets hAinv hS
  obtain ⟨a, haA, ha_le⟩ := exists_mem_measure_mul_le m ν hA hB.1 hC_top fun t _ ↦ hbound t
  exact (ENNReal.div_le_iff_le_mul (Or.inl hB.2.ne') (Or.inl hB.1.measure_lt_top.ne)).mpr
    ((measure_mono (show S ⊆ {a} * (A⁻¹ * S) from fun x hx ↦
      ⟨a, rfl, a⁻¹ * x, ⟨a⁻¹, Set.inv_mem_inv.mpr haA, x, hx, rfl⟩,
        mul_inv_cancel_left a x⟩)).trans ha_le)

/-- Complete two-sided comparison of Beurling and Leptin densities on a unimodular locally compact
group for any locally finite outer-regular Borel measure $\nu$:
$B_\nu^- \le L_\nu^- \le B_\nu^- \cdot I(G)$ and
$I(G)^{-1} \cdot B_\nu^+ \le L_\nu^+ \le B_\nu^+$. -/
theorem beurling_leptin_bounds (m : Measure G) [m.IsHaarMeasure] [m.IsMulRightInvariant]
    (ν : Measure G) [IsFiniteMeasureOnCompacts ν] [ν.OuterRegular] :
    (lowerBeurlingDensity m ν ≤ lowerLeptinDensity m ν ∧
      lowerLeptinDensity m ν ≤ lowerBeurlingDensity m ν * leptinInvariant m) ∧
    ((leptinInvariant m)⁻¹ * upperBeurlingDensity m ν ≤ upperLeptinDensity m ν ∧
      upperLeptinDensity m ν ≤ upperBeurlingDensity m ν) :=
  ⟨⟨lowerBeurlingDensity_le_lowerLeptinDensity m ν,
      lowerLeptinDensity_le_lowerBeurlingDensity_mul_leptinInvariant m ν⟩,
   ⟨leptinInvariant_inv_mul_upperBeurlingDensity_le_upperLeptinDensity m ν,
      upperLeptinDensity_le_upperBeurlingDensity m ν⟩⟩

/-- On an amenable unimodular locally compact group, $B_\nu^- = L_\nu^-$. -/
theorem lowerBeurlingDensity_eq_lowerLeptinDensity_of_amenable (m : Measure G) [m.IsHaarMeasure]
    [m.IsMulRightInvariant] [Amenable G] (ν : Measure G) [IsFiniteMeasureOnCompacts ν]
    [ν.OuterRegular] : lowerBeurlingDensity m ν = lowerLeptinDensity m ν := by
  refine le_antisymm (lowerBeurlingDensity_le_lowerLeptinDensity m ν) ?_
  have h := lowerLeptinDensity_le_lowerBeurlingDensity_mul_leptinInvariant m ν
  rwa [(amenable_iff_leptinInvariant_eq_one m).mp inferInstance, mul_one] at h

/-- On an amenable unimodular locally compact group, $L_\nu^+ = B_\nu^+$. -/
theorem upperLeptinDensity_eq_upperBeurlingDensity_of_amenable (m : Measure G) [m.IsHaarMeasure]
    [m.IsMulRightInvariant] [Amenable G] (ν : Measure G) [IsFiniteMeasureOnCompacts ν]
    [ν.OuterRegular] : upperLeptinDensity m ν = upperBeurlingDensity m ν := by
  refine le_antisymm (upperLeptinDensity_le_upperBeurlingDensity m ν) ?_
  have h := leptinInvariant_inv_mul_upperBeurlingDensity_le_upperLeptinDensity m ν
  rwa [(amenable_iff_leptinInvariant_eq_one m).mp inferInstance, inv_one, one_mul] at h

/-- On an amenable unimodular locally compact group, $B_\nu^- = L_\nu^- \le L_\nu^+ = B_\nu^+$. -/
theorem beurling_eq_leptin_of_amenable (m : Measure G) [m.IsHaarMeasure] [m.IsMulRightInvariant]
    [Amenable G] (ν : Measure G) [IsFiniteMeasureOnCompacts ν] [ν.OuterRegular] :
    lowerBeurlingDensity m ν = lowerLeptinDensity m ν ∧
      lowerLeptinDensity m ν ≤ upperLeptinDensity m ν ∧
      upperLeptinDensity m ν = upperBeurlingDensity m ν :=
  ⟨lowerBeurlingDensity_eq_lowerLeptinDensity_of_amenable m ν,
   lowerLeptinDensity_le_upperLeptinDensity_of_amenable m ν,
   upperLeptinDensity_eq_upperBeurlingDensity_of_amenable m ν⟩

/-- On an amenable unimodular locally compact group, $\nu$ has Beurling density $d$ iff it has
Leptin density $d$. -/
theorem hasBeurlingDensity_iff_hasLeptinDensity_of_amenable (m : Measure G) [m.IsHaarMeasure]
    [m.IsMulRightInvariant] [Amenable G] (ν : Measure G) [IsFiniteMeasureOnCompacts ν]
    [ν.OuterRegular] (d : ℝ≥0∞) : HasBeurlingDensity m ν d ↔ HasLeptinDensity m ν d := by
  rw [hasBeurlingDensity_iff, hasLeptinDensity_iff,
    lowerBeurlingDensity_eq_lowerLeptinDensity_of_amenable m ν,
    upperLeptinDensity_eq_upperBeurlingDensity_of_amenable m ν]

end BeurlingLeptinComparison

end Papers.arxiv_2107_04760
