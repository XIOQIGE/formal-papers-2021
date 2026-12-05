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

public import Papers.arxiv_2107_04760.LeptinInvariant

/-!
# Leptin Densities of Measures, Translation Invariance, and Unimodular Delone Estimates

This module formalizes Section 3 (Definition 3.3, Remark 3.4, and Lemmas 3.5–3.9) of *Leptin
densities in amenable groups* by Felix Pogorzelski, Christoph Richard, and Nicolae Strungaru
(`arXiv:2107.04760`), proved under standard Lean axioms.

Given a locally compact Hausdorff Borel group $G$ equipped with a left Haar measure $m$, we study:
1. **Lower and upper Leptin densities** $L_\nu^-, L_\nu^+ \in [0, \infty]$ (`lowerLeptinDensity`,
   `upperLeptinDensity`, `HasLeptinDensity`), identity-containing and symmetric reductions, and the
   Haar-measure formulas $L_m^- = I(G)$ and $L_m^+ = I(G)^{-1}$ (Definition 3.3, Remark 3.4).
2. **Translation invariance and amenable ordering**: left translation invariance and unimodular
   right translation invariance of $L_\nu^\mp$ (Lemma 3.5), together with $L_\nu^- \le L_\nu^+$ on
   amenable groups (Lemma 3.6).
3. **Delone-measure estimates and characterizations** on unimodular locally compact groups: the
   four standard estimates relating $L_\nu^\mp$ to $I(G)^{\pm 1}$ (Lemma 3.7), equivalence of
   upper/lower translation boundedness with $L_\nu^+ < \infty$ and $L_\nu^- > 0$ (Lemma 3.8), and
   the four-way characterization of amenability via any Delone measure (Lemma 3.9).

## Main declarations

- **Leptin densities and Haar benchmarks**: `lowerLeptinDensity`, `upperLeptinDensity`,
  `HasLeptinDensity`, `lowerLeptinDensity_eq_iSup_one_mem`,
  `lowerLeptinDensity_eq_iSup_symmUnitCompactSets`, `upperLeptinDensity_eq_iInf_one_mem`,
  `upperLeptinDensity_eq_iInf_symmUnitCompactSets`, `lowerLeptinDensity_self`,
  `upperLeptinDensity_self`, `hasLeptinDensity_self_one_iff_amenable`.
- **Translation invariance and amenable comparison**: `leftTranslateMeasure`,
  `rightTranslateMeasure`, `lowerLeptinDensity_leftTranslateMeasure`,
  `upperLeptinDensity_leftTranslateMeasure`, `lowerLeptinDensity_rightTranslateMeasure`,
  `upperLeptinDensity_rightTranslateMeasure`,
  `lowerLeptinDensity_le_upperLeptinDensity_of_amenable`.
- **Unimodular Delone estimates and characterizations**: `lowerLeptinDensity_ge_of_lower_bound`,
  `lowerLeptinDensity_le_of_sq_upper_bound`, `upperLeptinDensity_ge_of_lower_bound`,
  `upperLeptinDensity_le_of_sq_upper_bound`, `leptinDensity_delone_bounds`,
  `isUpperTranslationBounded_iff_upperLeptinDensity_lt_top`,
  `isLowerTranslationBounded_iff_lowerLeptinDensity_pos`, `isDeloneMeasure_iff_leptinDensity`,
  `amenable_tfae_of_isDeloneMeasure`, `amenable_iff_lowerLeptinDensity_le_upperLeptinDensity`,
  `amenable_iff_lowerLeptinDensity_lt_top`, `amenable_iff_upperLeptinDensity_pos`.

## Source correspondence

- `main.tex`, Section 3 (lines 345–488):
  - `\label{def:lep}` (Definition 3.3) & `\label{rem:Lepmot}` (Remark 3.4):
    `lowerLeptinDensity`, `upperLeptinDensity`, `HasLeptinDensity`,
    `lowerLeptinDensity_eq_iSup_one_mem`, `upperLeptinDensity_eq_iInf_one_mem`,
    `lowerLeptinDensity_self`, `upperLeptinDensity_self`,
    `hasLeptinDensity_self_one_iff_amenable`.
  - `\label{sec:lepinv}` (Lemma 3.5): `lowerLeptinDensity_leftTranslateMeasure`,
    `upperLeptinDensity_leftTranslateMeasure`, `lowerLeptinDensity_rightTranslateMeasure`,
    `upperLeptinDensity_rightTranslateMeasure`.
  - `\label{lem:Smp}` (Lemma 3.6): `lowerLeptinDensity_le_upperLeptinDensity_of_amenable`.
  - `\label{lem:seLepDel}` (Lemma 3.7): `leptinDensity_delone_bounds`.
  - `\label{lem:tbD}` (Lemma 3.8): `isUpperTranslationBounded_iff_upperLeptinDensity_lt_top`,
    `isLowerTranslationBounded_iff_lowerLeptinDensity_pos`, `isDeloneMeasure_iff_leptinDensity`.
  - `\label{lem:elprop}` (Lemma 3.9): `amenable_tfae_of_isDeloneMeasure`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2107_04760

open Filter MeasureTheory Measure Set TauCeti TopologicalSpace
open scoped ENNReal NNReal Pointwise Topology

/-! ### 1. Definition 3.3 & Remark 3.4: Lower and upper Leptin densities -/

section LeptinDensityDefs

/-- **Lower Leptin density**
$L_\nu^- = \sup_{K \in \mathcal{K}(G)} \inf_{A \in \mathcal{K}_p(m)} \frac{\nu(K A)}{m(A)}$. -/
noncomputable def lowerLeptinDensity {G : Type*} [Mul G] [TopologicalSpace G] [MeasurableSpace G]
    (m ν : Measure G) : ℝ≥0∞ :=
  ⨆ K ∈ compactSets G, ⨅ A ∈ posCompactSets m, ν (K * A) / m A

/-- Definitional equation for `lowerLeptinDensity`. -/
theorem lowerLeptinDensity_def {G : Type*} [Mul G] [TopologicalSpace G] [MeasurableSpace G]
    (m ν : Measure G) :
    lowerLeptinDensity m ν = ⨆ K ∈ compactSets G, ⨅ A ∈ posCompactSets m, ν (K * A) / m A := by
  rfl

/-- **Upper Leptin density**
$L_\nu^+ = \inf_{K \in \mathcal{K}(G)} \sup_{A \in \mathcal{K}_p(m)} \frac{\nu(A)}{m(K A)}$. -/
noncomputable def upperLeptinDensity {G : Type*} [Mul G] [TopologicalSpace G] [MeasurableSpace G]
    (m ν : Measure G) : ℝ≥0∞ :=
  ⨅ K ∈ compactSets G, ⨆ A ∈ posCompactSets m, ν A / m (K * A)

/-- Definitional equation for `upperLeptinDensity`. -/
theorem upperLeptinDensity_def {G : Type*} [Mul G] [TopologicalSpace G] [MeasurableSpace G]
    (m ν : Measure G) :
    upperLeptinDensity m ν = ⨅ K ∈ compactSets G, ⨆ A ∈ posCompactSets m, ν A / m (K * A) := by
  rfl

/-- **Existence of the Leptin density**: a measure $\nu$ has Leptin density $d \in [0, \infty]$
with respect to $m$ if $L_\nu^- = d$ and $L_\nu^+ = d$. -/
def HasLeptinDensity {G : Type*} [Mul G] [TopologicalSpace G] [MeasurableSpace G]
    (m ν : Measure G) (d : ℝ≥0∞) : Prop :=
  lowerLeptinDensity m ν = d ∧ upperLeptinDensity m ν = d

/-- Definitional characterization of `HasLeptinDensity`. -/
theorem hasLeptinDensity_def {G : Type*} [Mul G] [TopologicalSpace G] [MeasurableSpace G]
    (m ν : Measure G) (d : ℝ≥0∞) :
    HasLeptinDensity m ν d ↔ lowerLeptinDensity m ν = d ∧ upperLeptinDensity m ν = d := Iff.rfl

@[simp, grind =]
theorem hasLeptinDensity_iff {G : Type*} [Mul G] [TopologicalSpace G] [MeasurableSpace G]
    {m ν : Measure G} {d : ℝ≥0∞} :
    HasLeptinDensity m ν d ↔ lowerLeptinDensity m ν = d ∧ upperLeptinDensity m ν = d := Iff.rfl

/-- Monotonicity of `lowerLeptinDensity` in $\nu$. -/
theorem lowerLeptinDensity_mono {G : Type*} [Mul G] [TopologicalSpace G] [MeasurableSpace G]
    (m : Measure G) {ν₁ ν₂ : Measure G} (h : ν₁ ≤ ν₂) :
    lowerLeptinDensity m ν₁ ≤ lowerLeptinDensity m ν₂ := by
  rw [lowerLeptinDensity_def, lowerLeptinDensity_def]
  exact iSup₂_mono fun K _ ↦ iInf₂_mono fun A _ ↦ ENNReal.div_le_div_right (h (K * A)) _

/-- Monotonicity of `upperLeptinDensity` in $\nu$. -/
theorem upperLeptinDensity_mono {G : Type*} [Mul G] [TopologicalSpace G] [MeasurableSpace G]
    (m : Measure G) {ν₁ ν₂ : Measure G} (h : ν₁ ≤ ν₂) :
    upperLeptinDensity m ν₁ ≤ upperLeptinDensity m ν₂ := by
  rw [upperLeptinDensity_def, upperLeptinDensity_def]
  exact iInf₂_mono fun K _ ↦ iSup₂_mono fun A _ ↦ ENNReal.div_le_div_right (h A) _

@[simp]
theorem lowerLeptinDensity_zero {G : Type*} [Group G] [TopologicalSpace G]
    [LocallyCompactSpace G] [MeasurableSpace G] (m : Measure G) [m.IsHaarMeasure] :
    lowerLeptinDensity m (0 : Measure G) = 0 := by
  obtain ⟨A₀, hA₀⟩ := posCompactSets_nonempty m
  rw [lowerLeptinDensity_def]
  refine le_antisymm (iSup₂_le fun K _ ↦ (biInf_le _ hA₀).trans ?_) bot_le
  simp

@[simp]
theorem upperLeptinDensity_zero {G : Type*} [Group G] [TopologicalSpace G]
    [MeasurableSpace G] (m : Measure G) :
    upperLeptinDensity m (0 : Measure G) = 0 := by
  obtain ⟨K₀, hK₀⟩ := compactSets_nonempty G
  rw [upperLeptinDensity_def]
  refine le_antisymm ((biInf_le _ hK₀).trans ?_) bot_le
  simp

section RemarkLepmot

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]

omit [LocallyCompactSpace G] [T2Space G] in
private lemma measure_singleton_mul_eq' (m : Measure G) [m.IsMulLeftInvariant]
    (k : G) (A : Set G) : m ({k} * A) = m A := by
  have hpre : {k} * A = (fun x ↦ k⁻¹ * x) ⁻¹' A := by
    ext x
    simp only [singleton_mul, mem_image, mem_preimage]
    exact ⟨fun ⟨a, ha, hax⟩ ↦ by subst hax; simpa using ha, fun hx ↦ ⟨k⁻¹ * x, hx, by group⟩⟩
  rw [hpre, measure_preimage_mul]

omit [LocallyCompactSpace G] [T2Space G] in
/-- In `lowerLeptinDensity`, one may restrict $K$ to compact sets containing $1 \in G$ without
loss of generality, by right-translating $K$ by $k^{-1}$ for $k \in K$ and left-translating
$A \in \mathcal{K}_p(m)$ by $k$. -/
theorem lowerLeptinDensity_eq_iSup_one_mem (m : Measure G) [m.IsMulLeftInvariant]
    (ν : Measure G) :
    lowerLeptinDensity m ν =
      ⨆ (K : Set G) (_ : K ∈ compactSets G ∧ (1 : G) ∈ K),
        ⨅ A ∈ posCompactSets m, ν (K * A) / m A := by
  rw [lowerLeptinDensity_def]
  refine le_antisymm (iSup₂_le fun K hK ↦ ?_)
    (iSup₂_le fun K hK ↦
      le_biSup (fun K' ↦ ⨅ A ∈ posCompactSets m, ν (K' * A) / m A) hK.1)
  obtain ⟨k, hk⟩ := hK.2
  let K₁ : Set G := K * {k⁻¹}
  have h1K₁ : (1 : G) ∈ K₁ := ⟨k, hk, k⁻¹, rfl, mul_inv_cancel k⟩
  have hK₁ : K₁ ∈ compactSets G ∧ (1 : G) ∈ K₁ :=
    ⟨⟨hK.1.mul isCompact_singleton, ⟨1, h1K₁⟩⟩, h1K₁⟩
  refine le_trans ?_
    (le_iSup₂ (f := fun K' _ ↦ ⨅ A ∈ posCompactSets m, ν (K' * A) / m A) K₁ hK₁)
  refine le_iInf₂ fun A hA ↦ ?_
  let A' : Set G := {k⁻¹} * A
  have hA' : A' ∈ posCompactSets m :=
    mul_left_mem_posCompactSets ⟨isCompact_singleton, singleton_nonempty k⁻¹⟩ hA
  calc (⨅ B ∈ posCompactSets m, ν (K * B) / m B)
      ≤ ν (K * A') / m A' := biInf_le _ hA'
    _ = ν (K₁ * A) / m A := by
      rw [show K * A' = K₁ * A by simp only [K₁, A', mul_assoc],
        measure_singleton_mul_eq' m k⁻¹ A]

omit [LocallyCompactSpace G] [T2Space G] in
/-- In `lowerLeptinDensity`, one may restrict $K$ to $\mathcal{K}_{s0}(G)$. -/
theorem lowerLeptinDensity_eq_iSup_symmUnitCompactSets (m : Measure G) [m.IsMulLeftInvariant]
    (ν : Measure G) :
    lowerLeptinDensity m ν =
      ⨆ K ∈ symmUnitCompactSets G, ⨅ A ∈ posCompactSets m, ν (K * A) / m A := by
  refine le_antisymm ?_
    (by rw [lowerLeptinDensity_def]; exact biSup_mono symmUnitCompactSets_subset_compactSets)
  rw [lowerLeptinDensity_eq_iSup_one_mem]
  refine iSup₂_le fun K ⟨hK, h1K⟩ ↦ ?_
  let Ks : Set G := K ∪ K⁻¹
  have hKs : Ks ∈ symmUnitCompactSets G :=
    ⟨hK.1.union hK.1.inv, by ext x; simp [Ks, or_comm], Or.inl h1K⟩
  refine (iInf₂_mono fun A _ ↦ ?_).trans
    (le_biSup (fun K' ↦ ⨅ A ∈ posCompactSets m, ν (K' * A) / m A) hKs)
  exact ENNReal.div_le_div_right (measure_mono (mul_subset_mul_right subset_union_left)) _

omit [LocallyCompactSpace G] [T2Space G] in
/-- In `upperLeptinDensity`, one may restrict $K$ to compact sets containing $1 \in G$ without
loss of generality, by left-translating $K$ by $k^{-1}$ for $k \in K$ and using left invariance
of $m$. -/
theorem upperLeptinDensity_eq_iInf_one_mem (m : Measure G) [m.IsMulLeftInvariant]
    (ν : Measure G) :
    upperLeptinDensity m ν =
      ⨅ (K : Set G) (_ : K ∈ compactSets G ∧ (1 : G) ∈ K),
        ⨆ A ∈ posCompactSets m, ν A / m (K * A) := by
  rw [upperLeptinDensity_def]
  refine le_antisymm
    (le_iInf₂ fun K hK ↦ biInf_le (fun K' ↦ ⨆ A ∈ posCompactSets m, ν A / m (K' * A)) hK.1)
    (le_iInf₂ fun K hK ↦ ?_)
  obtain ⟨k, hk⟩ := hK.2
  let K₂ : Set G := {k⁻¹} * K
  have h1K₂ : (1 : G) ∈ K₂ := ⟨k⁻¹, rfl, k, hk, inv_mul_cancel k⟩
  have hK₂ : K₂ ∈ compactSets G ∧ (1 : G) ∈ K₂ := ⟨⟨isCompact_singleton.mul hK.1, ⟨1, h1K₂⟩⟩, h1K₂⟩
  refine (iInf₂_le (f := fun K' _ ↦ ⨆ A ∈ posCompactSets m, ν A / m (K' * A)) K₂ hK₂).trans ?_
  refine iSup₂_mono fun A _ ↦ ?_
  rw [show K₂ * A = {k⁻¹} * (K * A) by simp only [K₂, mul_assoc],
    measure_singleton_mul_eq' m k⁻¹ (K * A)]

omit [LocallyCompactSpace G] [T2Space G] in
/-- In `upperLeptinDensity`, one may restrict $K$ to $\mathcal{K}_{s0}(G)$. -/
theorem upperLeptinDensity_eq_iInf_symmUnitCompactSets (m : Measure G) [m.IsMulLeftInvariant]
    (ν : Measure G) :
    upperLeptinDensity m ν =
      ⨅ K ∈ symmUnitCompactSets G, ⨆ A ∈ posCompactSets m, ν A / m (K * A) := by
  refine le_antisymm
    (by rw [upperLeptinDensity_def]; exact biInf_mono symmUnitCompactSets_subset_compactSets) ?_
  rw [upperLeptinDensity_eq_iInf_one_mem]
  refine le_iInf₂ fun K ⟨hK, h1K⟩ ↦ ?_
  let Ks : Set G := K ∪ K⁻¹
  have hKs : Ks ∈ symmUnitCompactSets G :=
    ⟨hK.1.union hK.1.inv, by ext x; simp [Ks, or_comm], Or.inl h1K⟩
  refine (biInf_le (fun K' ↦ ⨆ A ∈ posCompactSets m, ν A / m (K' * A)) hKs).trans
    (iSup₂_mono fun A _ ↦ ?_)
  exact ENNReal.div_le_div_left (measure_mono (mul_subset_mul_right subset_union_left)) _

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [BorelSpace G] in
/-- The lower Leptin density of $m$ with respect to itself equals $I(G)$. -/
@[simp]
theorem lowerLeptinDensity_self (m : Measure G) :
    lowerLeptinDensity m m = leptinInvariant m := by
  rw [lowerLeptinDensity_def, leptinInvariant_def]

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [BorelSpace G] in
/-- The upper Leptin density of $m$ with respect to itself equals $I(G)^{-1}$. -/
@[simp]
theorem upperLeptinDensity_self (m : Measure G) [m.IsHaarMeasure] :
    upperLeptinDensity m m = (leptinInvariant m)⁻¹ := by
  rw [upperLeptinDensity_def, leptinInvariant_def, ENNReal.inv_iSup]
  refine iInf_congr fun K ↦ ?_
  by_cases hK : K ∈ compactSets G
  · simp only [iSup_pos hK, iInf_pos hK]
    rw [ENNReal.inv_iInf]
    refine iSup_congr fun A ↦ ?_
    by_cases hA : A ∈ posCompactSets m
    · simp only [iInf_pos hA, iSup_pos hA]
      rw [ENNReal.inv_div (Or.inl hA.1.measure_lt_top.ne) (Or.inl hA.2.ne')]
    · simp [hA]
  · simp [hK]

/-- A left Haar measure $m$ on $G$ has Leptin density $1$ if and only if $G$ is amenable. -/
theorem hasLeptinDensity_self_one_iff_amenable (m : Measure G) [m.IsHaarMeasure] :
    HasLeptinDensity m m 1 ↔ Amenable G := by
  rw [hasLeptinDensity_iff, lowerLeptinDensity_self, upperLeptinDensity_self,
    amenable_iff_leptinInvariant_eq_one m]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, by simp [h]⟩⟩

end RemarkLepmot

end LeptinDensityDefs

/-! ### 2. Section 3.2: Translation invariance (Lemma 3.5) and amenable comparison (Lemma 3.6) -/

section TranslationAndComparison

/-- Left convolution translate $\delta_t * \nu$ of a measure $\nu$ by $t \in G$, satisfying
$(\delta_t * \nu)(A) = \nu(t^{-1} A)$. -/
noncomputable def leftTranslateMeasure {G : Type*} [Mul G] [MeasurableSpace G]
    (t : G) (ν : Measure G) : Measure G :=
  Measure.map (t * ·) ν

/-- Definitional equation for `leftTranslateMeasure`. -/
theorem leftTranslateMeasure_def {G : Type*} [Mul G] [MeasurableSpace G] (t : G) (ν : Measure G) :
    leftTranslateMeasure t ν = Measure.map (t * ·) ν := by rfl

/-- Right convolution translate $\nu * \delta_t$ of a measure $\nu$ by $t \in G$, satisfying
$(\nu * \delta_t)(A) = \nu(A t^{-1})$. -/
noncomputable def rightTranslateMeasure {G : Type*} [Mul G] [MeasurableSpace G]
    (t : G) (ν : Measure G) : Measure G :=
  Measure.map (· * t) ν

/-- Definitional equation for `rightTranslateMeasure`. -/
theorem rightTranslateMeasure_def {G : Type*} [Mul G] [MeasurableSpace G] (t : G) (ν : Measure G) :
    rightTranslateMeasure t ν = Measure.map (· * t) ν := by rfl

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]

omit [LocallyCompactSpace G] [T2Space G] in
private lemma measure_singleton_mul_eq'' (m : Measure G) [m.IsMulLeftInvariant]
    (k : G) (A : Set G) : m ({k} * A) = m A := by
  have hpre : {k} * A = (fun x ↦ k⁻¹ * x) ⁻¹' A := by
    ext x
    simp only [singleton_mul, mem_image, mem_preimage]
    exact ⟨fun ⟨a, ha, hax⟩ ↦ by subst hax; simpa using ha, fun hx ↦ ⟨k⁻¹ * x, hx, by group⟩⟩
  rw [hpre, measure_preimage_mul]

omit [LocallyCompactSpace G] [T2Space G] in
private lemma measure_mul_singleton_eq'' (m : Measure G) [m.IsMulRightInvariant]
    (A : Set G) (x : G) : m (A * {x}) = m A := by
  have hpre : A * {x} = (fun y ↦ y * x⁻¹) ⁻¹' A := by
    ext y
    simp only [mul_singleton, mem_image, mem_preimage]
    exact ⟨fun ⟨a, ha, hay⟩ ↦ by subst hay; simpa using ha, fun hy ↦ ⟨y * x⁻¹, hy, by group⟩⟩
  rw [hpre, measure_preimage_mul_right]

omit [LocallyCompactSpace G] [T2Space G] in
@[simp]
theorem leftTranslateMeasure_apply (t : G) (ν : Measure G) (A : Set G) :
    leftTranslateMeasure t ν A = ν ({t⁻¹} * A) := by
  change Measure.map (Homeomorph.mulLeft t).toMeasurableEquiv ν A = ν ({t⁻¹} * A)
  rw [MeasurableEquiv.map_apply]
  congr 1
  ext x
  simp only [Homeomorph.toMeasurableEquiv_coe, mem_preimage, singleton_mul, mem_image]
  change t * x ∈ A ↔ ∃ a ∈ A, t⁻¹ * a = x
  exact ⟨fun hx ↦ ⟨t * x, hx, by group⟩, fun ⟨a, ha, hax⟩ ↦ by subst hax; simpa using ha⟩

omit [LocallyCompactSpace G] [T2Space G] in
@[simp]
theorem rightTranslateMeasure_apply (t : G) (ν : Measure G) (A : Set G) :
    rightTranslateMeasure t ν A = ν (A * {t⁻¹}) := by
  change Measure.map (Homeomorph.mulRight t).toMeasurableEquiv ν A = ν (A * {t⁻¹})
  rw [MeasurableEquiv.map_apply]
  congr 1
  ext x
  simp only [Homeomorph.toMeasurableEquiv_coe, mem_preimage, mul_singleton, mem_image]
  change x * t ∈ A ↔ ∃ a ∈ A, a * t⁻¹ = x
  exact ⟨fun hx ↦ ⟨x * t, hx, by group⟩, fun ⟨a, ha, hax⟩ ↦ by subst hax; simpa using ha⟩

omit [LocallyCompactSpace G] [T2Space G] in
@[simp]
theorem leftTranslateMeasure_inv_cancel (t : G) (ν : Measure G) :
    leftTranslateMeasure t⁻¹ (leftTranslateMeasure t ν) = ν := by
  ext A _
  rw [leftTranslateMeasure_apply, leftTranslateMeasure_apply, ← mul_assoc,
    singleton_mul_singleton, inv_inv, inv_mul_cancel, singleton_one, one_mul]

omit [LocallyCompactSpace G] [T2Space G] in
@[simp]
theorem rightTranslateMeasure_inv_cancel (t : G) (ν : Measure G) :
    rightTranslateMeasure t⁻¹ (rightTranslateMeasure t ν) = ν := by
  ext A _
  rw [rightTranslateMeasure_apply, rightTranslateMeasure_apply, mul_assoc,
    singleton_mul_singleton, inv_inv, mul_inv_cancel, singleton_one, mul_one]

omit [LocallyCompactSpace G] [T2Space G] in
/-- Left-translation invariance of `lowerLeptinDensity`. -/
@[simp]
theorem lowerLeptinDensity_leftTranslateMeasure (m : Measure G) (t : G) (ν : Measure G) :
    lowerLeptinDensity m (leftTranslateMeasure t ν) = lowerLeptinDensity m ν := by
  have hle : ∀ (s : G) (μ : Measure G),
      lowerLeptinDensity m (leftTranslateMeasure s μ) ≤ lowerLeptinDensity m μ := fun s μ ↦ by
    rw [lowerLeptinDensity_def, lowerLeptinDensity_def]
    refine iSup₂_le fun K hK ↦ ?_
    have hKs : {s⁻¹} * K ∈ compactSets G :=
      mul_mem_compactSets ⟨isCompact_singleton, singleton_nonempty s⁻¹⟩ hK
    refine le_trans ?_ (le_biSup (fun K' ↦ ⨅ A ∈ posCompactSets m, μ (K' * A) / m A) hKs)
    refine iInf₂_mono fun A _ ↦ ?_
    rw [leftTranslateMeasure_apply, ← mul_assoc]
  exact le_antisymm (hle t ν) (by simpa using hle t⁻¹ (leftTranslateMeasure t ν))

omit [LocallyCompactSpace G] [T2Space G] in
/-- Left-translation invariance of `upperLeptinDensity`. -/
@[simp]
theorem upperLeptinDensity_leftTranslateMeasure (m : Measure G) [m.IsMulLeftInvariant] (t : G)
    (ν : Measure G) :
    upperLeptinDensity m (leftTranslateMeasure t ν) = upperLeptinDensity m ν := by
  have hle : ∀ (s : G) (μ : Measure G),
      upperLeptinDensity m μ ≤ upperLeptinDensity m (leftTranslateMeasure s μ) := fun s μ ↦ by
    rw [upperLeptinDensity_def, upperLeptinDensity_def]
    refine le_iInf₂ fun K hK ↦ ?_
    let K' : Set G := {s⁻¹} * K * {s}
    have hK' : K' ∈ compactSets G :=
      mul_mem_compactSets
        (mul_mem_compactSets ⟨isCompact_singleton, singleton_nonempty s⁻¹⟩ hK)
        ⟨isCompact_singleton, singleton_nonempty s⟩
    refine (biInf_le (fun L ↦ ⨆ A ∈ posCompactSets m, μ A / m (L * A)) hK').trans ?_
    refine iSup₂_le fun A hA ↦ ?_
    let A' : Set G := {s} * A
    have hA' : A' ∈ posCompactSets m :=
      mul_left_mem_posCompactSets ⟨isCompact_singleton, singleton_nonempty s⟩ hA
    refine le_trans ?_ (le_biSup (fun B ↦ leftTranslateMeasure s μ B / m (K * B)) hA')
    have hnum : leftTranslateMeasure s μ A' = μ A := by
      rw [leftTranslateMeasure_apply, ← mul_assoc, singleton_mul_singleton, inv_mul_cancel,
        singleton_one, one_mul]
    have hden : m (K * A') = m (K' * A) := by
      have heq : {s⁻¹} * (K * A') = K' * A := by simp only [K', A', mul_assoc]
      rw [← measure_singleton_mul_eq'' m s⁻¹ (K * A'), heq]
    rw [hnum, hden]
  exact le_antisymm (by simpa using hle t⁻¹ (leftTranslateMeasure t ν)) (hle t ν)

omit [LocallyCompactSpace G] [T2Space G] in
/-- Unimodular right-translation invariance of `lowerLeptinDensity`. -/
@[simp]
theorem lowerLeptinDensity_rightTranslateMeasure (m : Measure G) [m.IsMulRightInvariant] (t : G)
    (ν : Measure G) :
    lowerLeptinDensity m (rightTranslateMeasure t ν) = lowerLeptinDensity m ν := by
  have hle : ∀ (s : G) (μ : Measure G),
      lowerLeptinDensity m μ ≤ lowerLeptinDensity m (rightTranslateMeasure s μ) := fun s μ ↦ by
    rw [lowerLeptinDensity_def, lowerLeptinDensity_def]
    refine iSup₂_mono fun K _ ↦ le_iInf₂ fun A hA ↦ ?_
    have hAs : A * {s⁻¹} ∈ posCompactSets m := mul_singleton_mem_posCompactSets hA s⁻¹
    refine (biInf_le (fun B ↦ μ (K * B) / m B) hAs).trans_eq ?_
    rw [rightTranslateMeasure_apply, ← mul_assoc, measure_mul_singleton_eq'' m A s⁻¹]
  exact le_antisymm (by simpa using hle t⁻¹ (rightTranslateMeasure t ν)) (hle t ν)

omit [LocallyCompactSpace G] [T2Space G] in
/-- Unimodular right-translation invariance of `upperLeptinDensity`. -/
@[simp]
theorem upperLeptinDensity_rightTranslateMeasure (m : Measure G) [m.IsMulRightInvariant] (t : G)
    (ν : Measure G) :
    upperLeptinDensity m (rightTranslateMeasure t ν) = upperLeptinDensity m ν := by
  have hle : ∀ (s : G) (μ : Measure G),
      upperLeptinDensity m (rightTranslateMeasure s μ) ≤ upperLeptinDensity m μ := fun s μ ↦ by
    rw [upperLeptinDensity_def, upperLeptinDensity_def]
    refine iInf₂_mono fun K _ ↦ iSup₂_le fun A hA ↦ ?_
    have hAs : A * {s⁻¹} ∈ posCompactSets m := mul_singleton_mem_posCompactSets hA s⁻¹
    refine le_trans ?_ (le_biSup (fun B ↦ μ B / m (K * B)) hAs)
    rw [rightTranslateMeasure_apply, ← mul_assoc, measure_mul_singleton_eq'' m (K * A) s⁻¹]
  exact le_antisymm (hle t ν) (by simpa using hle t⁻¹ (rightTranslateMeasure t ν))

/-- For every measure $\nu$ on an amenable locally compact Hausdorff Borel group $G$ with left Haar
measure $m$, the lower Leptin density does not exceed the upper Leptin density. -/
theorem lowerLeptinDensity_le_upperLeptinDensity_of_amenable (m : Measure G) [m.IsHaarMeasure]
    [Amenable G] (ν : Measure G) :
    lowerLeptinDensity m ν ≤ upperLeptinDensity m ν := by
  by_contra! hlt
  obtain ⟨a, ha_gt, ha_lt⟩ := exists_between hlt
  have ha_top : a ≠ ⊤ := (lt_of_lt_of_le ha_lt le_top).ne
  have ha_pos : 0 < a := bot_le.trans_lt ha_gt
  obtain ⟨b₀, hb₀_gt, hb₀_lt⟩ := exists_between ha_lt
  let b : ℝ≥0∞ := min b₀ (a + 1)
  have hab : a < b := lt_min hb₀_gt (ENNReal.lt_add_right ha_top one_ne_zero)
  have hb_lt : b < lowerLeptinDensity m ν := (min_le_left _ _).trans_lt hb₀_lt
  have hb_top : b ≠ ⊤ := (lt_of_le_of_lt (min_le_right _ _)
    (ENNReal.add_lt_top.mpr ⟨ha_top.lt_top, ENNReal.one_lt_top⟩)).ne
  rw [lowerLeptinDensity_def] at hb_lt
  simp only [lt_iSup_iff, exists_prop] at hb_lt
  obtain ⟨Kb, hKb, hKb_gt⟩ := hb_lt
  rw [upperLeptinDensity_def] at ha_gt
  simp only [iInf_lt_iff, exists_prop] at ha_gt
  obtain ⟨Ka, hKa, hKa_lt⟩ := ha_gt
  have hexp_ge : b / a ≤ expansionRatio m (Ka * Kb) := by
    rw [expansionRatio_def]
    refine le_iInf₂ fun A hA ↦ ?_
    have hKb_le : b ≤ ν (Kb * A) / m A := hKb_gt.le.trans (biInf_le _ hA)
    have hKbA : Kb * A ∈ posCompactSets m := mul_left_mem_posCompactSets hKb hA
    have hKa_ge : ν (Kb * A) / m (Ka * (Kb * A)) ≤ a := (le_biSup _ hKbA).trans hKa_lt.le
    have hbmA : b * m A ≤ ν (Kb * A) :=
      (ENNReal.le_div_iff_mul_le (Or.inl hA.2.ne') (Or.inl hA.1.measure_lt_top.ne)).mp hKb_le
    have hKaKbA : Ka * (Kb * A) ∈ posCompactSets m := mul_left_mem_posCompactSets hKa hKbA
    have hν_le : ν (Kb * A) ≤ a * m (Ka * (Kb * A)) :=
      (ENNReal.div_le_iff_le_mul (Or.inl hKaKbA.2.ne')
        (Or.inl hKaKbA.1.measure_lt_top.ne)).mp hKa_ge
    have hcomb : b * m A ≤ a * m ((Ka * Kb) * A) := by
      rw [mul_assoc]; exact hbmA.trans hν_le
    rw [ENNReal.le_div_iff_mul_le (Or.inl hA.2.ne') (Or.inl hA.1.measure_lt_top.ne),
      show b / a * m A = b * m A / a by simp only [div_eq_mul_inv, mul_assoc, mul_comm a⁻¹]]
    exact (ENNReal.div_le_iff_le_mul (Or.inl ha_pos.ne') (Or.inl ha_top)).mpr
      (by simpa [mul_comm] using hcomb)
  have h1_lt : 1 < b / a :=
    (ENNReal.lt_div_iff_mul_lt (Or.inl ha_pos.ne') (Or.inl ha_top)).mpr (by simpa using hab)
  have hI_gt : 1 < leptinInvariant m :=
    h1_lt.trans_le (hexp_ge.trans <| by
      rw [leptinInvariant_eq_iSup_expansionRatio]
      exact le_biSup (expansionRatio m) (mul_mem_compactSets hKa hKb))
  exact hI_gt.ne' ((amenable_iff_leptinInvariant_eq_one m).mp inferInstance)

end TranslationAndComparison

/-! ### 3. Section 3.3: Standard Delone estimates and characterizations in unimodular groups -/

section UnimodularDelone

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]

omit [LocallyCompactSpace G] in
/-- If $B_l$ is a compact symmetric unit neighborhood and $C_l \le \nu(B_l x)$ for all $x \in G$,
then $\frac{C_l}{m(B_l^2)} \cdot I(G) \le L_\nu^-$. -/
theorem lowerLeptinDensity_ge_of_lower_bound (m : Measure G) [m.IsHaarMeasure]
    [m.IsMulRightInvariant] {ν : Measure G} {B_l : Set G} {C_l : ℝ}
    (hBl : IsCompactSymmNhdsOne B_l)
    (hbound : ∀ x : G, ENNReal.ofReal C_l ≤ ν (B_l * {x})) :
    (ENNReal.ofReal C_l / m (B_l * B_l)) * leptinInvariant m ≤ lowerLeptinDensity m ν := by
  rw [leptinInvariant_def, lowerLeptinDensity_def, ENNReal.mul_iSup]
  refine iSup_le fun K ↦ ?_
  by_cases hK : K ∈ compactSets G
  · rw [ENNReal.mul_iSup, iSup_pos hK]
    have hBlK : B_l * K ∈ compactSets G :=
      mul_mem_compactSets (symmUnitCompactSets_subset_compactSets hBl.mem_symmUnitCompactSets) hK
    refine (le_iInf₂ fun A hA ↦ ?_).trans
      (le_biSup (fun K' ↦ ⨅ A ∈ posCompactSets m, ν (K' * A) / m A) hBlK)
    have hKA : IsCompact (K * A) := hK.1.mul hA.1
    have hν := measure_mul_ge_of_lower_bound m hBl hbound hKA
    calc (ENNReal.ofReal C_l / m (B_l * B_l)) * (⨅ B ∈ posCompactSets m, m (K * B) / m B)
        ≤ (ENNReal.ofReal C_l / m (B_l * B_l)) * (m (K * A) / m A) :=
          mul_le_mul_right (biInf_le _ hA) _
      _ = ((ENNReal.ofReal C_l / m (B_l * B_l)) * m (K * A)) / m A := by
          simp only [div_eq_mul_inv, mul_assoc]
      _ ≤ ν ((B_l * K) * A) / m A := by
          rw [mul_assoc]
          exact ENNReal.div_le_div_right hν (m A)
  · simp [hK]

/-- If $B_u$ is a compact symmetric unit neighborhood and $\nu(B_u^2 x) \le C_u$ for all $x \in G$,
then $L_\nu^- \le \frac{C_u}{m(B_u)} \cdot I(G)$. -/
theorem lowerLeptinDensity_le_of_sq_upper_bound (m : Measure G) [m.IsHaarMeasure]
    [m.IsMulRightInvariant] {ν : Measure G} {B_u : Set G} {C_u : ℝ}
    (hBu : IsCompactSymmNhdsOne B_u)
    (hbound : ∀ x : G, ν ((B_u * B_u) * {x}) ≤ ENNReal.ofReal C_u) :
    lowerLeptinDensity m ν ≤ (ENNReal.ofReal C_u / m B_u) * leptinInvariant m := by
  rw [lowerLeptinDensity_def]
  refine iSup₂_le fun K hK ↦ ?_
  have hBuK : B_u * K ∈ compactSets G :=
    mul_mem_compactSets (symmUnitCompactSets_subset_compactSets hBu.mem_symmUnitCompactSets) hK
  have hmB_pos : 0 < m B_u := m.measure_pos_of_mem_nhds hBu.2.2
  have hc_top : ENNReal.ofReal C_u / m B_u ≠ ⊤ :=
    ENNReal.div_ne_top ENNReal.ofReal_ne_top hmB_pos.ne'
  calc (⨅ A ∈ posCompactSets m, ν (K * A) / m A)
      ≤ ⨅ A ∈ posCompactSets m, ((ENNReal.ofReal C_u / m B_u) * (m ((B_u * K) * A) / m A)) := by
        refine iInf₂_mono fun A hA ↦ ?_
        have hν := measure_le_of_sq_upper_bound m hBu hbound (hK.1.mul hA.1)
        rw [← mul_assoc] at hν
        calc ν (K * A) / m A
            ≤ ((ENNReal.ofReal C_u / m B_u) * m ((B_u * K) * A)) / m A :=
              ENNReal.div_le_div_right hν (m A)
          _ = (ENNReal.ofReal C_u / m B_u) * (m ((B_u * K) * A) / m A) := by
              simp only [div_eq_mul_inv, mul_assoc]
    _ ≤ (ENNReal.ofReal C_u / m B_u) * (⨅ A ∈ posCompactSets m, m ((B_u * K) * A) / m A) := by
        obtain ⟨A₀, hA₀⟩ := posCompactSets_nonempty m
        refine le_of_forall_pos_le_add fun ε hε ↦ ?_
        by_cases h0 : ENNReal.ofReal C_u / m B_u = 0
        · exact (biInf_le _ hA₀).trans (by simp [h0])
        · have hlt_aux : (⨅ B ∈ posCompactSets m, m ((B_u * K) * B) / m B) <
              (⨅ B ∈ posCompactSets m, m ((B_u * K) * B) / m B) +
                ε / (ENNReal.ofReal C_u / m B_u) :=
            ENNReal.lt_add_right
              ((biInf_le (fun B ↦ m ((B_u * K) * B) / m B) hA₀).trans_lt
                (ENNReal.div_lt_top (hBuK.1.mul hA₀.1).measure_lt_top.ne hA₀.2.ne')).ne
              (ENNReal.div_pos hε.ne' hc_top).ne'
          simp only [iInf_lt_iff, exists_prop] at hlt_aux
          obtain ⟨A, hA, hA_lt⟩ := hlt_aux
          calc (⨅ B ∈ posCompactSets m, (ENNReal.ofReal C_u / m B_u) * (m ((B_u * K) * B) / m B))
              ≤ (ENNReal.ofReal C_u / m B_u) * (m ((B_u * K) * A) / m A) := biInf_le _ hA
            _ ≤ (ENNReal.ofReal C_u / m B_u) *
                  ((⨅ B ∈ posCompactSets m, m ((B_u * K) * B) / m B) +
                    ε / (ENNReal.ofReal C_u / m B_u)) := mul_le_mul_right hA_lt.le _
            _ = (ENNReal.ofReal C_u / m B_u) *
                  (⨅ B ∈ posCompactSets m, m ((B_u * K) * B) / m B) + ε := by
                rw [mul_add, ENNReal.mul_div_cancel h0 hc_top]
    _ ≤ (ENNReal.ofReal C_u / m B_u) * leptinInvariant m := by
        gcongr
        rw [leptinInvariant_def]
        exact le_biSup (fun K' ↦ ⨅ A ∈ posCompactSets m, m (K' * A) / m A) hBuK

omit [LocallyCompactSpace G] in
/-- If $B_l$ is a compact symmetric unit neighborhood and $C_l \le \nu(B_l x)$ for all $x \in G$,
then $\frac{C_l}{m(B_l^2)} \cdot I(G)^{-1} \le L_\nu^+$. -/
theorem upperLeptinDensity_ge_of_lower_bound (m : Measure G) [m.IsHaarMeasure]
    [m.IsMulRightInvariant] {ν : Measure G} {B_l : Set G} {C_l : ℝ}
    (hBl : IsCompactSymmNhdsOne B_l)
    (hbound : ∀ x : G, ENNReal.ofReal C_l ≤ ν (B_l * {x})) :
    (ENNReal.ofReal C_l / m (B_l * B_l)) * (leptinInvariant m)⁻¹ ≤ upperLeptinDensity m ν := by
  rw [← upperLeptinDensity_self m, upperLeptinDensity_def m ν]
  refine le_iInf₂ fun K hK ↦ ?_
  have hKBl : K * B_l ∈ compactSets G :=
    mul_mem_compactSets hK (symmUnitCompactSets_subset_compactSets hBl.mem_symmUnitCompactSets)
  have h1 : upperLeptinDensity m m ≤ ⨆ A₀ ∈ posCompactSets m, m A₀ / m ((K * B_l) * A₀) := by
    rw [upperLeptinDensity_def]
    exact biInf_le _ hKBl
  calc (ENNReal.ofReal C_l / m (B_l * B_l)) * upperLeptinDensity m m
      ≤ (ENNReal.ofReal C_l / m (B_l * B_l)) *
          (⨆ A₀ ∈ posCompactSets m, m A₀ / m ((K * B_l) * A₀)) := mul_le_mul_right h1 _
    _ = ⨆ A₀ ∈ posCompactSets m,
          (ENNReal.ofReal C_l / m (B_l * B_l)) * (m A₀ / m ((K * B_l) * A₀)) := by
        simp_rw [ENNReal.mul_iSup]
    _ ≤ ⨆ A ∈ posCompactSets m, ν A / m (K * A) := by
        refine iSup₂_le fun A₀ hA₀ ↦ ?_
        have hBlA₀ : B_l * A₀ ∈ posCompactSets m :=
          mul_left_mem_posCompactSets
            (symmUnitCompactSets_subset_compactSets hBl.mem_symmUnitCompactSets) hA₀
        have hν := measure_mul_ge_of_lower_bound m hBl hbound hA₀.1
        refine le_trans ?_ (le_biSup (fun A ↦ ν A / m (K * A)) hBlA₀)
        calc (ENNReal.ofReal C_l / m (B_l * B_l)) * (m A₀ / m ((K * B_l) * A₀))
            = ((ENNReal.ofReal C_l / m (B_l * B_l)) * m A₀) / m (K * (B_l * A₀)) := by
              simp only [div_eq_mul_inv, mul_assoc]
          _ ≤ ν (B_l * A₀) / m (K * (B_l * A₀)) := ENNReal.div_le_div_right hν _

omit [LocallyCompactSpace G] in
/-- If $B_u$ is a compact symmetric unit neighborhood and $\nu(B_u^2 x) \le C_u$ for all $x \in G$,
then $L_\nu^+ \le \frac{C_u}{m(B_u)} \cdot I(G)^{-1}$. -/
theorem upperLeptinDensity_le_of_sq_upper_bound (m : Measure G) [m.IsHaarMeasure]
    [m.IsMulRightInvariant] {ν : Measure G} {B_u : Set G} {C_u : ℝ}
    (hBu : IsCompactSymmNhdsOne B_u)
    (hbound : ∀ x : G, ν ((B_u * B_u) * {x}) ≤ ENNReal.ofReal C_u) :
    upperLeptinDensity m ν ≤ (ENNReal.ofReal C_u / m B_u) * (leptinInvariant m)⁻¹ := by
  have hmB_pos : 0 < m B_u := m.measure_pos_of_mem_nhds hBu.2.2
  have hc_top : ENNReal.ofReal C_u / m B_u ≠ ⊤ :=
    ENNReal.div_ne_top ENNReal.ofReal_ne_top hmB_pos.ne'
  have hperK : ∀ K ∈ compactSets G,
      upperLeptinDensity m ν ≤
        (ENNReal.ofReal C_u / m B_u) * (⨆ A₁ ∈ posCompactSets m, m A₁ / m (K * A₁)) :=
    fun K hK ↦ by
      have hKBu : K * B_u ∈ compactSets G :=
        mul_mem_compactSets hK (symmUnitCompactSets_subset_compactSets hBu.mem_symmUnitCompactSets)
      calc upperLeptinDensity m ν
          ≤ ⨆ A ∈ posCompactSets m, ν A / m ((K * B_u) * A) := by
            rw [upperLeptinDensity_def]
            exact biInf_le _ hKBu
        _ ≤ ⨆ A ∈ posCompactSets m,
              (ENNReal.ofReal C_u / m B_u) * (m (B_u * A) / m (K * (B_u * A))) := by
            refine iSup₂_mono fun A hA ↦ ?_
            have hν := measure_le_of_sq_upper_bound m hBu hbound hA.1
            calc ν A / m ((K * B_u) * A)
                = ν A / m (K * (B_u * A)) := by rw [mul_assoc]
              _ ≤ ((ENNReal.ofReal C_u / m B_u) * m (B_u * A)) / m (K * (B_u * A)) :=
                  ENNReal.div_le_div_right hν _
              _ = (ENNReal.ofReal C_u / m B_u) * (m (B_u * A) / m (K * (B_u * A))) := by
                  simp only [div_eq_mul_inv, mul_assoc]
        _ ≤ (ENNReal.ofReal C_u / m B_u) * (⨆ A₁ ∈ posCompactSets m, m A₁ / m (K * A₁)) := by
            rw [ENNReal.mul_iSup]
            refine iSup₂_le fun A hA ↦ ?_
            have hBuA : B_u * A ∈ posCompactSets m :=
              mul_left_mem_posCompactSets
                (symmUnitCompactSets_subset_compactSets hBu.mem_symmUnitCompactSets) hA
            refine le_trans ?_ (le_iSup _ (B_u * A))
            rw [ENNReal.mul_iSup, iSup_pos hBuA]
  rw [← upperLeptinDensity_self m]
  by_cases hc0 : ENNReal.ofReal C_u / m B_u = 0
  · obtain ⟨K₀, hK₀⟩ := compactSets_nonempty G
    have h0 := hperK K₀ hK₀
    simp only [hc0, zero_mul, nonpos_iff_eq_zero] at h0 ⊢
    exact h0
  · rw [mul_comm, ← ENNReal.div_le_iff_le_mul (Or.inl hc0) (Or.inl hc_top),
      upperLeptinDensity_def m m]
    refine le_iInf₂ fun K hK ↦ ?_
    rw [ENNReal.div_le_iff_le_mul (Or.inl hc0) (Or.inl hc_top), mul_comm]
    exact hperK K hK

/-- **Standard estimates for Delone measures** on unimodular locally compact groups relating
$L_\nu^\mp$ to $I(G)^{\pm 1}$. -/
theorem leptinDensity_delone_bounds (m : Measure G) [m.IsHaarMeasure] [m.IsMulRightInvariant]
    {ν : Measure G} {B_l B_u : Set G} {C_l C_u : ℝ} (hBl : IsCompactSymmNhdsOne B_l)
    (hBu : IsCompactSymmNhdsOne B_u)
    (hlow : ∀ x : G, ENNReal.ofReal C_l ≤ ν (B_l * {x}))
    (hupp : ∀ x : G, ν ((B_u * B_u) * {x}) ≤ ENNReal.ofReal C_u) :
    ((ENNReal.ofReal C_l / m (B_l * B_l)) * leptinInvariant m ≤ lowerLeptinDensity m ν ∧
      lowerLeptinDensity m ν ≤ (ENNReal.ofReal C_u / m B_u) * leptinInvariant m) ∧
    ((ENNReal.ofReal C_l / m (B_l * B_l)) * (leptinInvariant m)⁻¹ ≤ upperLeptinDensity m ν ∧
      upperLeptinDensity m ν ≤ (ENNReal.ofReal C_u / m B_u) * (leptinInvariant m)⁻¹) :=
  ⟨⟨lowerLeptinDensity_ge_of_lower_bound m hBl hlow,
      lowerLeptinDensity_le_of_sq_upper_bound m hBu hupp⟩,
   ⟨upperLeptinDensity_ge_of_lower_bound m hBl hlow,
      upperLeptinDensity_le_of_sq_upper_bound m hBu hupp⟩⟩

/-- On a unimodular locally compact group $G$, a measure $\nu$ is upper translation bounded if and
only if $L_\nu^+ < \infty$. -/
theorem isUpperTranslationBounded_iff_upperLeptinDensity_lt_top (m : Measure G) [m.IsHaarMeasure]
    [m.IsMulRightInvariant] (ν : Measure G) :
    IsUpperTranslationBounded ν ↔ upperLeptinDensity m ν < ⊤ := by
  constructor
  · intro hν
    obtain ⟨C_u, _, B_u, hBu, hbound⟩ := hν.exists_sq_le
    have hmB_pos : 0 < m B_u := m.measure_pos_of_mem_nhds hBu.2.2
    have hI_inv : (leptinInvariant m)⁻¹ ≤ 1 := by
      simpa using ENNReal.inv_le_inv.mpr (one_le_leptinInvariant m)
    exact (upperLeptinDensity_le_of_sq_upper_bound m hBu hbound).trans_lt <|
      (mul_le_mul_right hI_inv _).trans_lt <| by
        rw [mul_one]
        exact ENNReal.div_lt_top ENNReal.ofReal_ne_top hmB_pos.ne'
  · intro hlt
    rw [upperLeptinDensity_def] at hlt
    simp only [iInf_lt_iff, exists_prop] at hlt
    obtain ⟨K, hK, hK_lt⟩ := hlt
    obtain ⟨B_u, hBu, -⟩ := exists_isCompactSymmNhdsOne_subset (univ_mem : (univ : Set G) ∈ 𝓝 1)
    let C : ℝ≥0∞ := (⨆ A ∈ posCompactSets m, ν A / m (K * A)) * m (K * B_u)
    have hKB_comp : IsCompact (K * B_u) := hK.1.mul hBu.1
    have hC_top : C ≠ ⊤ := ENNReal.mul_ne_top hK_lt.ne hKB_comp.measure_lt_top.ne
    rw [isUpperTranslationBounded_iff]
    refine ⟨C.toReal, ENNReal.toReal_nonneg, B_u, hBu, fun x ↦ ?_⟩
    rw [ENNReal.ofReal_toReal hC_top]
    have hBx : B_u * {x} ∈ posCompactSets m :=
      mul_singleton_mem_posCompactSets ⟨hBu.1, m.measure_pos_of_mem_nhds hBu.2.2⟩ x
    have hKBx : K * (B_u * {x}) ∈ posCompactSets m := mul_left_mem_posCompactSets hK hBx
    have hdiv : ν (B_u * {x}) / m (K * (B_u * {x})) ≤
        ⨆ A ∈ posCompactSets m, ν A / m (K * A) :=
      le_biSup (fun A ↦ ν A / m (K * A)) hBx
    have hm_eq : m (K * (B_u * {x})) = m (K * B_u) := by
      have hpre : (K * B_u) * {x} = (fun y ↦ y * x⁻¹) ⁻¹' (K * B_u) := by
        ext y
        simp only [mul_singleton, mem_image, mem_preimage]
        exact ⟨fun ⟨a, ha, hay⟩ ↦ by subst hay; simpa using ha,
          fun hy ↦ ⟨y * x⁻¹, hy, by group⟩⟩
      rw [← mul_assoc, hpre, measure_preimage_mul_right]
    exact (ENNReal.div_le_iff_le_mul (Or.inl hKBx.2.ne') (Or.inl hKBx.1.measure_lt_top.ne)).mp
      hdiv |>.trans_eq (by rw [hm_eq])

/-- On a unimodular locally compact group $G$, a measure $\nu$ is lower translation bounded if and
only if $0 < L_\nu^-$. -/
theorem isLowerTranslationBounded_iff_lowerLeptinDensity_pos (m : Measure G) [m.IsHaarMeasure]
    [m.IsMulRightInvariant] (ν : Measure G) :
    IsLowerTranslationBounded ν ↔ 0 < lowerLeptinDensity m ν := by
  constructor
  · intro hν
    obtain ⟨C_l, hCl_pos, B_l, hBl, hbound⟩ := isLowerTranslationBounded_iff.mp hν
    have hmB2_top : m (B_l * B_l) ≠ ⊤ := hBl.sq.1.measure_lt_top.ne
    have hpos : 0 < (ENNReal.ofReal C_l / m (B_l * B_l)) * leptinInvariant m :=
      ENNReal.mul_pos (ENNReal.div_pos (ENNReal.ofReal_pos.mpr hCl_pos).ne' hmB2_top).ne'
        (zero_lt_one.trans_le (one_le_leptinInvariant m)).ne'
    exact hpos.trans_le (lowerLeptinDensity_ge_of_lower_bound m hBl hbound)
  · intro hpos
    rw [lowerLeptinDensity_def] at hpos
    simp only [lt_iSup_iff, exists_prop] at hpos
    obtain ⟨K, hK, hK_pos⟩ := hpos
    obtain ⟨B₀, hB₀, -⟩ := exists_isCompactSymmNhdsOne_subset (univ_mem : (univ : Set G) ∈ 𝓝 1)
    obtain ⟨B₁, hB₁, hKB₁⟩ := exists_isCompactSymmNhdsOne_superset (K ∪ B₀) (hK.1.union hB₀.1)
    let B_l : Set G := B₁ * B₁
    have hBl : IsCompactSymmNhdsOne B_l := hB₁.sq
    let r : ℝ≥0∞ := min 1 (⨅ A ∈ posCompactSets m, ν (K * A) / m A)
    have hr_pos : 0 < r := lt_min zero_lt_one hK_pos
    have hr_top : r ≠ ⊤ := (lt_of_le_of_lt (min_le_left _ _) ENNReal.one_lt_top).ne
    have hmB₀_pos : 0 < m B₀ := m.measure_pos_of_mem_nhds hB₀.2.2
    let c : ℝ≥0∞ := r * m B₀
    have hc_pos : 0 < c := ENNReal.mul_pos hr_pos.ne' hmB₀_pos.ne'
    have hc_top : c ≠ ⊤ := ENNReal.mul_ne_top hr_top hB₀.1.measure_lt_top.ne
    rw [isLowerTranslationBounded_iff]
    refine ⟨c.toReal, ENNReal.toReal_pos hc_pos.ne' hc_top, B_l, hBl, fun x ↦ ?_⟩
    rw [ENNReal.ofReal_toReal hc_top]
    have hB₀x : B₀ * {x} ∈ posCompactSets m :=
      mul_singleton_mem_posCompactSets ⟨hB₀.1, hmB₀_pos⟩ x
    have hr_le : r ≤ ν (K * (B₀ * {x})) / m (B₀ * {x}) :=
      (min_le_right _ _).trans (biInf_le _ hB₀x)
    have hm_eq : m (B₀ * {x}) = m B₀ := by
      have hpre : B₀ * {x} = (fun y ↦ y * x⁻¹) ⁻¹' B₀ := by
        ext y
        simp only [mul_singleton, mem_image, mem_preimage]
        exact ⟨fun ⟨a, ha, hay⟩ ↦ by subst hay; simpa using ha,
          fun hy ↦ ⟨y * x⁻¹, hy, by group⟩⟩
      rw [hpre, measure_preimage_mul_right]
    have hmul_le : r * m B₀ ≤ ν ((K * B₀) * {x}) := by
      rw [mul_assoc, ← hm_eq]
      exact (ENNReal.le_div_iff_mul_le (Or.inl hB₀x.2.ne')
        (Or.inl hB₀x.1.measure_lt_top.ne)).mp hr_le
    have hsub : K * B₀ ⊆ B_l :=
      mul_subset_mul (subset_union_left.trans hKB₁) (subset_union_right.trans hKB₁)
    exact hmul_le.trans (measure_mono (mul_subset_mul_right hsub))

/-- On a unimodular locally compact group $G$, $\nu$ is a Delone measure if and only if
$0 < L_\nu^-$ and $L_\nu^+ < \infty$. -/
theorem isDeloneMeasure_iff_leptinDensity (m : Measure G) [m.IsHaarMeasure]
    [m.IsMulRightInvariant] (ν : Measure G) :
    IsDeloneMeasure ν ↔ 0 < lowerLeptinDensity m ν ∧ upperLeptinDensity m ν < ⊤ := by
  rw [isDeloneMeasure_iff, isUpperTranslationBounded_iff_upperLeptinDensity_lt_top m ν,
    isLowerTranslationBounded_iff_lowerLeptinDensity_pos m ν, and_comm]

/-- **Characterization of amenability via any Delone measure** on a unimodular locally compact
group: for any Delone measure $\nu$ on a unimodular locally compact Hausdorff Borel group $G$, the
following four statements are equivalent:
(i) $G$ is amenable;
(ii) $L_\nu^- \le L_\nu^+$;
(iii) $L_\nu^- < \infty$;
(iv) $0 < L_\nu^+$. -/
theorem amenable_tfae_of_isDeloneMeasure (m : Measure G) [m.IsHaarMeasure] [m.IsMulRightInvariant]
    {ν : Measure G} (hν : IsDeloneMeasure ν) :
    List.TFAE [Amenable G,
      lowerLeptinDensity m ν ≤ upperLeptinDensity m ν,
      lowerLeptinDensity m ν < ⊤,
      0 < upperLeptinDensity m ν] := by
  obtain ⟨C_u, _, B_u, hBu, hupp⟩ := hν.isUpperTranslationBounded.exists_sq_le
  obtain ⟨C_l, hCl_pos, B_l, hBl, hlow⟩ :=
    isLowerTranslationBounded_iff.mp hν.isLowerTranslationBounded
  have hmB_pos : 0 < m B_u := m.measure_pos_of_mem_nhds hBu.2.2
  have hmB2_top : m (B_l * B_l) ≠ ⊤ := hBl.sq.1.measure_lt_top.ne
  have hlow_pos : 0 < ENNReal.ofReal C_l / m (B_l * B_l) :=
    ENNReal.div_pos (ENNReal.ofReal_pos.mpr hCl_pos).ne' hmB2_top
  tfae_have 1 → 2 := fun _ ↦ lowerLeptinDensity_le_upperLeptinDensity_of_amenable m ν
  tfae_have 2 → 3 := fun hle ↦
    hle.trans_lt <|
      (isUpperTranslationBounded_iff_upperLeptinDensity_lt_top m ν).mp hν.isUpperTranslationBounded
  tfae_have 3 → 4 := fun hlt ↦ by
    have hI1 : leptinInvariant m = 1 := by
      rcases leptinInvariant_eq_one_or_top m with h1 | htop
      · exact h1
      · exfalso
        have htop_le := lowerLeptinDensity_ge_of_lower_bound m hBl hlow
        rw [htop, ENNReal.mul_top hlow_pos.ne'] at htop_le
        exact hlt.not_ge htop_le
    have hge := upperLeptinDensity_ge_of_lower_bound m hBl hlow
    rw [hI1, inv_one, mul_one] at hge
    exact hlow_pos.trans_le hge
  tfae_have 4 → 1 := fun hpos ↦ by
    rw [amenable_iff_leptinInvariant_eq_one m]
    rcases leptinInvariant_eq_one_or_top m with h1 | htop
    · exact h1
    · exfalso
      have hle := upperLeptinDensity_le_of_sq_upper_bound m hBu hupp
      rw [htop, ENNReal.inv_top, mul_zero] at hle
      exact hpos.not_ge hle
  tfae_finish

/-- For any Delone measure $\nu$ on a unimodular locally compact Hausdorff Borel group $G$,
$G$ is amenable if and only if $L_\nu^- \le L_\nu^+$. -/
theorem amenable_iff_lowerLeptinDensity_le_upperLeptinDensity (m : Measure G) [m.IsHaarMeasure]
    [m.IsMulRightInvariant] {ν : Measure G} (hν : IsDeloneMeasure ν) :
    Amenable G ↔ lowerLeptinDensity m ν ≤ upperLeptinDensity m ν :=
  (amenable_tfae_of_isDeloneMeasure m hν).out 1 2

/-- For any Delone measure $\nu$ on a unimodular locally compact Hausdorff Borel group $G$,
$G$ is amenable if and only if $L_\nu^- < \infty$. -/
theorem amenable_iff_lowerLeptinDensity_lt_top (m : Measure G) [m.IsHaarMeasure]
    [m.IsMulRightInvariant] {ν : Measure G} (hν : IsDeloneMeasure ν) :
    Amenable G ↔ lowerLeptinDensity m ν < ⊤ :=
  (amenable_tfae_of_isDeloneMeasure m hν).out 1 3

/-- For any Delone measure $\nu$ on a unimodular locally compact Hausdorff Borel group $G$,
$G$ is amenable if and only if $0 < L_\nu^+$. -/
theorem amenable_iff_upperLeptinDensity_pos (m : Measure G) [m.IsHaarMeasure]
    [m.IsMulRightInvariant] {ν : Measure G} (hν : IsDeloneMeasure ν) :
    Amenable G ↔ 0 < upperLeptinDensity m ν :=
  (amenable_tfae_of_isDeloneMeasure m hν).out 1 4

end UnimodularDelone

end Papers.arxiv_2107_04760
