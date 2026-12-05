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

public import Papers.arxiv_2107_04760.DeloneMeasures
public import Papers.arxiv_2107_04760.FolnerBoundaries
public import TauCeti.GroupTheory.Amenable.Basic
public import TauCeti.GroupTheory.Amenable.LocallyCompact

import PaperLib.MeasureTheory.Group.FolnerExistence
import Mathlib.GroupTheory.Complement
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.GroupTheory.Amenable.WeakStar
import TauCeti.MeasureTheory.Group.OpenSubgroup.Basic

/-!
# Leptin's Group Invariant, Paterson's Criterion, and Boundary Characterizations

This module formalizes Section 3.1 (`I(G)`, Lemma 3.1, Theorem 3.2) and Section 5.1 Proposition 5.4
of *Leptin densities in amenable groups* by Felix Pogorzelski, Christoph Richard, and Nicolae
Strungaru (`arXiv:2107.04760`), proved under standard Lean axioms.

Given a locally compact Hausdorff Borel group $G$ equipped with a left Haar measure $m$, we study:
1. **Leptin's invariant $I(G)$** (`leptinInvariant`) and the compact-expansion ratio
   $C(K) = \inf_{A \in \mathcal{K}_p} m(K A) / m(A)$ (`expansionRatio`), proving independence of
   the choice of left Haar measure, reduction to compact symmetric unit neighborhoods and
   $\mathcal{K}_{s0}$, and the $\{1, \infty\}$ dichotomy (Lemma 3.1).
2. **Paterson's characterization** $G \text{ amenable} \iff I(G) = 1$ without $\sigma$-compactness
   or second countability (Theorem 3.2), together with equivalence to the existence of a
   left-invariant mean on $L^\infty(G, m)$ when $m$ is regular.
3. **Boundary characterizations of amenability** (Proposition 5.4): equivalence of the four
   infimum conditions for $m(K A)/m(A)$, $m(\delta^K A)/m(A)$, $m(\partial_K A)/m(A)$, and
   $m(\partial^K A)/m(A)$ over both $K \in \mathcal{K}$ and $K \in \mathcal{K}_{s0}$.

## Main declarations

- **Leptin's invariant and dichotomy**: `expansionRatio`, `leptinInvariant`,
  `one_le_leptinInvariant`, `exists_isCompactSymmNhdsOne_superset`,
  `leptinInvariant_eq_iSup_isCompactSymmNhdsOne`, `leptinInvariant_eq_iSup_symmUnitCompactSets`,
  `posCompactSets_eq_of_isHaarMeasure`, `expansionRatio_eq_of_isHaarMeasure`,
  `leptinInvariant_eq_of_isHaarMeasure`, `expansionRatio_mul_ge`, `leptinInvariant_eq_one_or_top`.
- **Paterson's amenability criterion**: `amenable_iff_leptinInvariant_eq_one`,
  `not_amenable_iff_leptinInvariant_eq_top`, `leptinInvariant_eq_one_iff_exists_lpTop_invariant`.
- **Boundary characterizations of amenability**: `boundary_amenable_tfae`,
  `amenable_iff_forall_expansionRatio_eq_one`,
  `amenable_iff_forall_folnerSymmBoundary_inf_eq_zero`,
  `amenable_iff_forall_strongFolnerBoundary_inf_eq_zero`,
  `amenable_iff_forall_vanHoveBoundary_inf_eq_zero`.

## Source correspondence

- `main.tex`, Section 3.1 (lines 310–342):
  - `I(G)`, `C(K)` (lines 311–320): `expansionRatio`, `leptinInvariant`,
    `leptinInvariant_eq_iSup_isCompactSymmNhdsOne`, `leptinInvariant_eq_of_isHaarMeasure`.
  - `\label{ref:lemcharamen}` (Lemma 3.1): `leptinInvariant_eq_one_or_top`.
  - `\label{theo:am}` (Theorem 3.2): `amenable_iff_leptinInvariant_eq_one`,
    `leptinInvariant_eq_one_iff_exists_lpTop_invariant`.
- `main.tex`, Section 5.1:
  - `\label{prop:refine}` (Proposition 5.4, lines 766–788): `boundary_amenable_tfae`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2107_04760

open Filter MeasureTheory Measure Set TauCeti TopologicalSpace
open scoped BoundedContinuousFunction ENNReal NNReal Pointwise symmDiff Topology

/-! ### 1. Leptin's invariant $I(G)$ and the $\{1, \infty\}$ dichotomy -/

section LeptinInvariant

/-- For a measure $m$ on $G$ and a subset $K \subseteq G$, the compact-expansion ratio
$C(K) = \inf_{A \in \mathcal{K}_p(m)} \frac{m(K A)}{m(A)} \in [0, \infty]$. -/
noncomputable def expansionRatio {G : Type*} [Mul G] [TopologicalSpace G] [MeasurableSpace G]
    (m : Measure G) (K : Set G) : ℝ≥0∞ :=
  ⨅ A ∈ posCompactSets m, m (K * A) / m A

/-- Definitional equation for `expansionRatio`. -/
theorem expansionRatio_def {G : Type*} [Mul G] [TopologicalSpace G] [MeasurableSpace G]
    (m : Measure G) (K : Set G) :
    expansionRatio m K = ⨅ A ∈ posCompactSets m, m (K * A) / m A := by rfl

/-- **Leptin's group invariant**
$I(G) = \sup_{K \in \mathcal{K}(G)} \inf_{A \in \mathcal{K}_p(m)} \frac{m(K A)}{m(A)}$. -/
noncomputable def leptinInvariant {G : Type*} [Mul G] [TopologicalSpace G] [MeasurableSpace G]
    (m : Measure G) : ℝ≥0∞ :=
  ⨆ K ∈ compactSets G, ⨅ A ∈ posCompactSets m, m (K * A) / m A

/-- Definitional equation for `leptinInvariant`. -/
theorem leptinInvariant_def {G : Type*} [Mul G] [TopologicalSpace G] [MeasurableSpace G]
    (m : Measure G) :
    leptinInvariant m = ⨆ K ∈ compactSets G, ⨅ A ∈ posCompactSets m, m (K * A) / m A := by rfl

/-- Expression of `leptinInvariant` in terms of `expansionRatio`. -/
theorem leptinInvariant_eq_iSup_expansionRatio {G : Type*} [Mul G] [TopologicalSpace G]
    [MeasurableSpace G] (m : Measure G) :
    leptinInvariant m = ⨆ K ∈ compactSets G, expansionRatio m K := by
  simp [leptinInvariant_def, expansionRatio_def]

section BasicHaar

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]

omit [LocallyCompactSpace G] [T2Space G] in
private lemma measure_singleton_mul_eq (m : Measure G) [m.IsMulLeftInvariant]
    (k : G) (A : Set G) : m ({k} * A) = m A := by
  have hpre : {k} * A = (fun x ↦ k⁻¹ * x) ⁻¹' A := by
    ext x
    simp only [singleton_mul, mem_image, mem_preimage]
    exact ⟨fun ⟨a, ha, hax⟩ ↦ by subst hax; simpa using ha, fun hx ↦ ⟨k⁻¹ * x, hx, by group⟩⟩
  rw [hpre, measure_preimage_mul]

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [BorelSpace G] in
/-- Monotonicity of `expansionRatio m K` in `K`. -/
theorem expansionRatio_mono (m : Measure G) {K₁ K₂ : Set G} (h : K₁ ⊆ K₂) :
    expansionRatio m K₁ ≤ expansionRatio m K₂ := by
  rw [expansionRatio_def, expansionRatio_def]
  refine iInf₂_mono fun A _ ↦ ?_
  gcongr

omit [LocallyCompactSpace G] [T2Space G] in
/-- For any nonempty subset $K \subseteq G$ and left Haar measure $m$, $1 \le C(K)$. -/
theorem one_le_expansionRatio (m : Measure G) [m.IsHaarMeasure] {K : Set G} (hK : K.Nonempty) :
    1 ≤ expansionRatio m K := by
  rw [expansionRatio_def]
  refine le_iInf₂ fun A hA ↦ ?_
  obtain ⟨k, hk⟩ := hK
  have hmA_pos : 0 < m A := hA.2
  have hmA_top : m A ≠ ⊤ := hA.1.measure_lt_top.ne
  rw [ENNReal.le_div_iff_mul_le (Or.inl hmA_pos.ne') (Or.inl hmA_top), one_mul]
  calc m A = m ({k} * A) := (measure_singleton_mul_eq m k A).symm
    _ ≤ m (K * A) := measure_mono (mul_subset_mul_right (singleton_subset_iff.mpr hk))

omit [T2Space G] in
/-- At `K = {1}`, the expansion ratio equals `1`. -/
@[simp]
theorem expansionRatio_singleton_one (m : Measure G) [m.IsHaarMeasure] :
    expansionRatio m ({(1 : G)} : Set G) = 1 := by
  refine le_antisymm ?_ (one_le_expansionRatio m (singleton_nonempty 1))
  obtain ⟨A₀, hA₀⟩ := posCompactSets_nonempty m
  rw [expansionRatio_def]
  refine (biInf_le _ hA₀).trans ?_
  rw [singleton_one, one_mul, ENNReal.div_self hA₀.2.ne' hA₀.1.measure_lt_top.ne]

omit [T2Space G] in
/-- For any left Haar measure $m$ on a locally compact Hausdorff group, $1 \le I(G)$. -/
theorem one_le_leptinInvariant (m : Measure G) [m.IsHaarMeasure] :
    1 ≤ leptinInvariant m := by
  rw [leptinInvariant_eq_iSup_expansionRatio]
  calc (1 : ℝ≥0∞) = expansionRatio m ({(1 : G)} : Set G) := (expansionRatio_singleton_one m).symm
    _ ≤ ⨆ K ∈ compactSets G, expansionRatio m K :=
      le_biSup (expansionRatio m) ⟨isCompact_singleton, singleton_nonempty 1⟩

omit [T2Space G] [MeasurableSpace G] [BorelSpace G] in
/-- Every compact set $K$ in a locally compact topological group is contained in a compact symmetric
unit neighborhood $B$. -/
theorem exists_isCompactSymmNhdsOne_superset (K : Set G) (hK : IsCompact K) :
    ∃ B : Set G, IsCompactSymmNhdsOne B ∧ K ⊆ B := by
  obtain ⟨U, hU, -⟩ := exists_isCompactSymmNhdsOne_subset (univ_mem : (univ : Set G) ∈ 𝓝 (1 : G))
  refine ⟨(K ∪ U) ∪ (K ∪ U)⁻¹, ⟨(hK.union hU.1).union (hK.union hU.1).inv, ?_, ?_⟩,
    subset_union_left.trans subset_union_left⟩
  · ext x
    simp [or_comm, or_left_comm, or_assoc]
  · exact Filter.mem_of_superset hU.2.2 (subset_union_right.trans subset_union_left)

omit [T2Space G] [BorelSpace G] in
/-- In the definition of $I(G)$, one may restrict $K$ to compact symmetric unit neighborhoods
without changing the supremum. -/
theorem leptinInvariant_eq_iSup_isCompactSymmNhdsOne (m : Measure G) :
    leptinInvariant m =
      ⨆ (B : Set G) (_ : IsCompactSymmNhdsOne B), ⨅ A ∈ posCompactSets m, m (B * A) / m A := by
  simp_rw [← expansionRatio_def, leptinInvariant_eq_iSup_expansionRatio]
  refine le_antisymm (iSup₂_le fun K hK ↦ ?_) (iSup₂_le fun B hB ↦ ?_)
  · obtain ⟨B, hB, hKB⟩ := exists_isCompactSymmNhdsOne_superset K hK.1
    exact (expansionRatio_mono m hKB).trans (le_iSup₂ (f := fun B _ ↦ expansionRatio m B) B hB)
  · exact le_biSup (expansionRatio m)
      (symmUnitCompactSets_subset_compactSets hB.mem_symmUnitCompactSets)

omit [T2Space G] [BorelSpace G] in
/-- In the definition of $I(G)$, one may also restrict $K$ to $\mathcal{K}_{s0}(G)$. -/
theorem leptinInvariant_eq_iSup_symmUnitCompactSets (m : Measure G) :
    leptinInvariant m =
      ⨆ K ∈ symmUnitCompactSets G, ⨅ A ∈ posCompactSets m, m (K * A) / m A := by
  refine le_antisymm ?_
    (by rw [leptinInvariant_def]; exact biSup_mono symmUnitCompactSets_subset_compactSets)
  rw [leptinInvariant_eq_iSup_isCompactSymmNhdsOne]
  exact iSup₂_le fun B hB ↦
    le_iSup₂ (f := fun K _ ↦ ⨅ A ∈ posCompactSets m, m (K * A) / m A) B hB.mem_symmUnitCompactSets

omit [T2Space G] in
/-- Two left Haar measures on $G$ have identical `posCompactSets`. -/
theorem posCompactSets_eq_of_isHaarMeasure (m' m : Measure G) [m'.IsHaarMeasure]
    [m.IsHaarMeasure] : posCompactSets m' = posCompactSets m := by
  ext A
  simp only [mem_posCompactSets_iff]
  refine and_congr_right fun hAc ↦ ?_
  rw [measure_isMulInvariant_eq_smul_of_isCompact_closure m' m hAc.closure,
    ENNReal.smul_def, smul_eq_mul]
  have hc : (0 : ℝ≥0∞) < haarScalarFactor m' m :=
    ENNReal.coe_pos.mpr (haarScalarFactor_pos_of_isHaarMeasure m' m)
  exact ⟨fun h ↦ pos_iff_ne_zero.mpr fun h0 ↦ by simp [h0] at h,
    fun h ↦ ENNReal.mul_pos hc.ne' h.ne'⟩

omit [T2Space G] in
/-- `expansionRatio` is independent of the choice of left Haar measure on $G$. -/
theorem expansionRatio_eq_of_isHaarMeasure (m' m : Measure G) [m'.IsHaarMeasure]
    [m.IsHaarMeasure] {K : Set G} (hK : IsCompact K) :
    expansionRatio m' K = expansionRatio m K := by
  rw [expansionRatio_def, expansionRatio_def, posCompactSets_eq_of_isHaarMeasure m' m]
  refine iInf_congr fun A ↦ iInf_congr fun hA ↦ ?_
  have hKAc : IsCompact (K * A) := hK.mul hA.1
  rw [measure_isMulInvariant_eq_smul_of_isCompact_closure m' m hKAc.closure,
    measure_isMulInvariant_eq_smul_of_isCompact_closure m' m hA.1.closure,
    ENNReal.smul_def, ENNReal.smul_def, smul_eq_mul, smul_eq_mul]
  have hc0 : (haarScalarFactor m' m : ℝ≥0∞) ≠ 0 :=
    ENNReal.coe_ne_zero.mpr (haarScalarFactor_pos_of_isHaarMeasure m' m).ne'
  exact ENNReal.mul_div_mul_left _ _ hc0 ENNReal.coe_ne_top

omit [T2Space G] in
/-- **Haar-measure independence of $I(G)$**: `leptinInvariant m` does not depend on the choice of
left Haar measure $m$. -/
theorem leptinInvariant_eq_of_isHaarMeasure (m' m : Measure G) [m'.IsHaarMeasure]
    [m.IsHaarMeasure] : leptinInvariant m' = leptinInvariant m := by
  rw [leptinInvariant_eq_iSup_expansionRatio, leptinInvariant_eq_iSup_expansionRatio]
  exact iSup_congr fun K ↦ iSup_congr fun hK ↦ expansionRatio_eq_of_isHaarMeasure m' m hK.1

omit [LocallyCompactSpace G] [T2Space G] in
/-- Supermultiplicativity of the compact-expansion ratio:
$C(K) \cdot C(L) \le C(K L)$ for $K \subseteq G$ and $L \in \mathcal{K}(G)$. -/
theorem expansionRatio_mul_ge (m : Measure G) [m.IsHaarMeasure] {K L : Set G}
    (hL : L ∈ compactSets G) :
    expansionRatio m K * expansionRatio m L ≤ expansionRatio m (K * L) := by
  rw [expansionRatio_def (m := m) (K * L)]
  refine le_iInf₂ fun A hA ↦ ?_
  have hLA : L * A ∈ posCompactSets m := mul_left_mem_posCompactSets hL hA
  have hK_le : expansionRatio m K ≤ m (K * (L * A)) / m (L * A) := by
    rw [expansionRatio_def]; exact biInf_le _ hLA
  have hL_le : expansionRatio m L ≤ m (L * A) / m A := by
    rw [expansionRatio_def]; exact biInf_le _ hA
  calc expansionRatio m K * expansionRatio m L
      ≤ (m (K * (L * A)) / m (L * A)) * (m (L * A) / m A) := mul_le_mul' hK_le hL_le
    _ = m ((K * L) * A) / m A := by
      rw [mul_assoc, ENNReal.div_mul_div_cancel hLA.2.ne' hLA.1.measure_lt_top.ne]

omit [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G] in
private lemma pow_succ_mem_compactSets {K : Set G} (hK : K ∈ compactSets G) :
    ∀ n : ℕ, K ^ (n + 1) ∈ compactSets G
  | 0 => by simpa using hK
  | n + 1 => by
    rw [pow_succ']
    exact mul_mem_compactSets hK (pow_succ_mem_compactSets hK n)

omit [LocallyCompactSpace G] [T2Space G] in
private lemma expansionRatio_pow_succ_ge (m : Measure G) [m.IsHaarMeasure] {K : Set G}
    (hK : K ∈ compactSets G) :
    ∀ n : ℕ, expansionRatio m K ^ (n + 1) ≤ expansionRatio m (K ^ (n + 1))
  | 0 => by simp
  | n + 1 => by
    calc expansionRatio m K ^ (n + 2)
        = expansionRatio m K * expansionRatio m K ^ (n + 1) := pow_succ' _ (n + 1)
      _ ≤ expansionRatio m K * expansionRatio m (K ^ (n + 1)) :=
        mul_le_mul_right (expansionRatio_pow_succ_ge m hK n) _
      _ ≤ expansionRatio m (K * K ^ (n + 1)) :=
        expansionRatio_mul_ge m (pow_succ_mem_compactSets hK n)
      _ = expansionRatio m (K ^ (n + 2)) := by rw [← pow_succ']

omit [T2Space G] in
/-- **Dichotomy for Leptin's invariant**: for any left Haar measure $m$ on a locally compact Borel
group $G$, either $I(G) = 1$ or $I(G) = \infty$. -/
theorem leptinInvariant_eq_one_or_top (m : Measure G) [m.IsHaarMeasure] :
    leptinInvariant m = 1 ∨ leptinInvariant m = ⊤ := by
  by_cases h1 : leptinInvariant m = 1
  · exact Or.inl h1
  · refine Or.inr ?_
    have hgt : 1 < leptinInvariant m := lt_of_le_of_ne (one_le_leptinInvariant m) (Ne.symm h1)
    rw [leptinInvariant_eq_iSup_expansionRatio] at hgt
    simp only [lt_iSup_iff, exists_prop] at hgt
    obtain ⟨K, hK, hCK⟩ := hgt
    by_cases htop : expansionRatio m K = ⊤
    · exact top_unique (htop ▸ (leptinInvariant_eq_iSup_expansionRatio m ▸
        le_biSup (expansionRatio m) hK))
    · have hr : (1 : ℝ) < (expansionRatio m K).toReal := by
        rw [← ENNReal.toReal_one]
        exact (ENNReal.toReal_lt_toReal ENNReal.one_ne_top htop).mpr hCK
      have hpow_le : ∀ n : ℕ,
          ENNReal.ofReal ((expansionRatio m K).toReal ^ (n + 1)) ≤ leptinInvariant m := fun n ↦ by
        rw [ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal htop]
        exact (expansionRatio_pow_succ_ge m hK n).trans <| by
          rw [leptinInvariant_eq_iSup_expansionRatio]
          exact le_biSup (expansionRatio m) (pow_succ_mem_compactSets hK n)
      by_contra hne_top
      have hfin : ∀ n : ℕ, (expansionRatio m K).toReal ^ (n + 1) ≤ (leptinInvariant m).toReal :=
        fun n ↦ (ENNReal.ofReal_le_iff_le_toReal hne_top).mp (hpow_le n)
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
        ((tendsto_pow_atTop_atTop_of_one_lt hr).eventually_gt_atTop (leptinInvariant m).toReal)
      exact (hfin N).not_gt (hN (N + 1) (by omega))

end BasicHaar

/-! ### 2. Paterson's Theorem 3.2: `Amenable G ↔ leptinInvariant m = 1` -/

section PatersonTheorem

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]

omit [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G] in
/-- Every open subgroup $H$ of an amenable topological group $G$ is amenable: pulling back
uniformly continuous bounded functions on $H$ along a right-coset transversal $G = H T$ yields a
continuous left-$H$-equivariant map $\mathrm{UCB}(H) \to \mathrm{UCB}(G)$. -/
private lemma amenable_of_isOpen_subgroup [Amenable G] (H : Subgroup G)
    (hH_open : IsOpen (H : Set G)) : Amenable H := by
  obtain ⟨T, hT, -⟩ := H.exists_isComplement_right 1
  obtain ⟨M, hM⟩ := Amenable.exists_isLeftInvariant (G := G)
  have hEmb : Topology.IsOpenEmbedding (Subtype.val : H → G) := hH_open.isOpenEmbedding_subtypeVal
  have hpull_ucb : ∀ f : UCB H,
      ∃ g : UCB G, ∀ x : G, (g : G →ᵇ ℝ) x = (f : H →ᵇ ℝ) (hT.equiv x).1 := fun f ↦ by
    let raw : G → ℝ := fun x ↦ (f : H →ᵇ ℝ) (hT.equiv x).1
    have hunif : ∀ ε > 0, ∀ᶠ u in 𝓝 (1 : G), ∀ x : G, |raw (u * x) - raw x| < ε := by
      intro ε hε
      have hf_ucb := (TauCeti.mem_ucb_iff.mp f.2) ε hε
      let V₀ : Set H := {u' : H | ∀ y : H, |(f : H →ᵇ ℝ) (u' * y) - (f : H →ᵇ ℝ) y| < ε}
      have hV : Subtype.val '' V₀ ∈ 𝓝 (1 : G) := by
        simpa only [OneMemClass.coe_one] using
          hEmb.isOpenMap.image_mem_nhds (hf_ucb : V₀ ∈ 𝓝 (1 : H))
      filter_upwards [hV] with u ⟨u', hu', hu'_eq⟩ x
      subst hu'_eq
      have heq : (hT.equiv ((u' : G) * x)).1 = u' * (hT.equiv x).1 :=
        congrArg Prod.fst (hT.equiv_mul_left_of_mem (g := x) u'.2)
      simpa [raw, heq] using hu' (hT.equiv x).1
    have hcont : Continuous raw := by
      refine TauCeti.continuous_of_forall_eventually_dist_mul_lt fun ε hε ↦ ?_
      filter_upwards [hunif ε hε] with u hu x
      simpa [Real.dist_eq] using hu x
    let g_bcf : G →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup raw hcont ‖(f : H →ᵇ ℝ)‖
      fun x ↦ BoundedContinuousFunction.norm_coe_le_norm (f : H →ᵇ ℝ) (hT.equiv x).1
    have hg_ucb : g_bcf ∈ ucb G := TauCeti.mem_ucb_iff.mpr fun ε hε ↦ by
      filter_upwards [hunif ε hε] with u hu x
      simpa [g_bcf, raw] using hu x
    exact ⟨⟨g_bcf, hg_ucb⟩, fun _ ↦ rfl⟩
  choose pull hpull using hpull_ucb
  let φ : UCB H →ₗ[ℝ] ℝ :=
    { toFun := fun f ↦ M (pull f)
      map_add' := fun f₁ f₂ ↦ by
        have hadd : pull (f₁ + f₂) = pull f₁ + pull f₂ := UCB.ext fun x ↦ by
          change (pull (f₁ + f₂) : G →ᵇ ℝ) x = (pull f₁ : G →ᵇ ℝ) x + (pull f₂ : G →ᵇ ℝ) x
          rw [hpull, hpull, hpull]
          rfl
        rw [hadd, map_add]
      map_smul' := fun c f ↦ by
        have hsmul : pull (c • f) = c • pull f := UCB.ext fun x ↦ by
          change (pull (c • f) : G →ᵇ ℝ) x = c * (pull f : G →ᵇ ℝ) x
          rw [hpull, hpull]
          rfl
        simp [hsmul] }
  have hpos : ∀ f : UCB H, 0 ≤ f → 0 ≤ φ f := fun f hf ↦ by
    have hp : 0 ≤ pull f := UCB.le_def.mpr fun x ↦ by
      change 0 ≤ (pull f : G →ᵇ ℝ) x
      rw [hpull]
      exact UCB.le_def.mp hf _
    exact map_nonneg M hp
  have hone : φ 1 = 1 := by
    have h1 : pull 1 = 1 := UCB.ext fun x ↦ by
      change (pull 1 : G →ᵇ ℝ) x = 1
      rw [hpull]
      rfl
    change M (pull 1) = 1
    rw [h1, Mean.map_one]
  refine ⟨Mean.mk₀ φ hpos hone, Mean.isLeftInvariant_iff.mpr fun h f ↦ ?_⟩
  simp only [Mean.mk₀_apply, φ, LinearMap.coe_mk, AddHom.coe_mk]
  have htr : pull (UCB.leftTranslation h f) = UCB.leftTranslation (h : G) (pull f) :=
    UCB.ext fun x ↦ by
      rw [hpull, UCB.leftTranslation_apply, UCB.leftTranslation_apply, hpull]
      have heq : (hT.equiv (((h⁻¹ : H) : G) * x)).1 = h⁻¹ * (hT.equiv x).1 :=
        congrArg Prod.fst (hT.equiv_mul_left_of_mem (g := x) (h⁻¹ : H).2)
      exact congrArg (f : H →ᵇ ℝ) heq.symm
  rw [htr, hM.apply_leftTranslation]

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G]
  [BorelSpace G] in
private lemma isCompact_preimage_subtype {H : Subgroup G} {S : Set G} (hSc : IsCompact S)
    (hSH : S ⊆ (H : Set G)) : IsCompact (Subtype.val ⁻¹' S : Set H) := by
  rw [Topology.IsInducing.subtypeVal.isCompact_iff]
  convert hSc
  ext y
  simp only [mem_image, mem_preimage, Subtype.exists, exists_and_left, exists_prop,
    exists_eq_right_right]
  exact ⟨fun h ↦ h.1, fun hy ↦ ⟨hy, hSH hy⟩⟩

/-- If $G$ is amenable, then $I(G) = 1$. -/
private lemma leptinInvariant_eq_one_of_amenable (m : Measure G) [m.IsHaarMeasure] [Amenable G] :
    leptinInvariant m = 1 := by
  refine le_antisymm ?_ (one_le_leptinInvariant m)
  rw [leptinInvariant_eq_iSup_isCompactSymmNhdsOne]
  refine iSup₂_le fun B hB ↦ ?_
  let H : Subgroup G := Subgroup.closure B
  have hBH : B ⊆ (H : Set G) := Subgroup.subset_closure
  have hH_open : IsOpen (H : Set G) := by
    refine isOpen_iff_mem_nhds.mpr fun x hx ↦ ?_
    have hBx : {x} * B ∈ 𝓝 x := by
      simpa using (Homeomorph.mulLeft x).isOpenMap.image_mem_nhds hB.2.2
    refine Filter.mem_of_superset hBx ?_
    rintro _ ⟨_, rfl, b, hb, rfl⟩
    exact H.mul_mem hx (hBH hb)
  have : Amenable H := amenable_of_isOpen_subgroup H hH_open
  have : SigmaCompactSpace H := by
    have hpow_comp : ∀ n : ℕ, IsCompact (B ^ n) := fun n ↦ by
      induction n with
      | zero => simp [pow_zero]
      | succ n ih => rw [pow_succ']; exact hB.1.mul ih
    have hpow_sub : ∀ n : ℕ, B ^ n ⊆ (H : Set G) := fun n ↦ by
      induction n with
      | zero => simp [pow_zero, H.one_mem]
      | succ n ih =>
        rw [pow_succ']
        rintro _ ⟨a, ha, b, hb, rfl⟩
        exact H.mul_mem (hBH ha) (ih hb)
    have hcov : (H : Set G) = ⋃ n : ℕ, B ^ n := by
      refine Subset.antisymm ?_ (iUnion_subset hpow_sub)
      let H' : Subgroup G :=
        { carrier := ⋃ n : ℕ, B ^ n
          one_mem' := mem_iUnion.mpr ⟨0, by simp [pow_zero]⟩
          mul_mem' := by
            rintro a b ha hb
            obtain ⟨k, hk⟩ := mem_iUnion.mp ha
            obtain ⟨n, hn⟩ := mem_iUnion.mp hb
            exact mem_iUnion.mpr ⟨k + n, by rw [pow_add]; exact Set.mul_mem_mul hk hn⟩
          inv_mem' := by
            rintro x hs
            obtain ⟨k, hx⟩ := mem_iUnion.mp hs
            clear hs
            refine mem_iUnion.mpr ⟨k, ?_⟩
            induction k generalizing x with
            | zero => rw [pow_zero, Set.mem_one] at hx ⊢; simp [hx]
            | succ k ih =>
              rw [pow_succ'] at hx
              rcases hx with ⟨a, ha, b, hb, rfl⟩
              rw [mul_inv_rev, pow_succ]
              refine Set.mul_mem_mul (ih hb) ?_
              rw [← hB.2.1]
              exact inv_mem_inv.mpr ha }
      exact Subgroup.closure_le (K := H') |>.mpr fun x hx ↦ mem_iUnion.mpr ⟨1, by simpa using hx⟩
    refine ⟨⟨fun n ↦ Subtype.val ⁻¹' (B ^ n), fun n ↦ isCompact_preimage_subtype (hpow_comp n)
      (hpow_sub n), ?_⟩⟩
    ext ⟨x, hx⟩
    simp only [mem_iUnion, mem_univ, iff_true, mem_preimage]
    exact mem_iUnion.mp (hcov ▸ hx)
  have : LocallyCompactSpace H := hH_open.isOpenEmbedding_subtypeVal.locallyCompactSpace
  obtain ⟨K₀⟩ : Nonempty (PositiveCompacts H) := inferInstance
  let μH : Measure H := haarMeasure K₀
  obtain ⟨F, hFc, hFpos, hFlim⟩ := exists_isCompactLeftFolnerSeq_of_amenable μH
  let B_H : Set H := Subtype.val ⁻¹' B
  have hBH_comp : IsCompact B_H := isCompact_preimage_subtype hB.1 hBH
  have h1BH : (1 : H) ∈ B_H := by
    change ((1 : H) : G) ∈ B
    simpa only [OneMemClass.coe_one] using mem_of_mem_nhds hB.2.2
  have hF_tendsto := hFlim B_H hBH_comp ⟨1, h1BH⟩
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  by_cases hε_top : ε = ⊤
  · simp [hε_top]
  · have hε_real : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hε_top
    obtain ⟨n, hn⟩ := Metric.tendsto_atTop.mp hF_tendsto ε.toReal hε_real
    have hn0 := hn n le_rfl
    rw [dist_zero_right, Real.norm_of_nonneg
      (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)] at hn0
    let H_open : OpenSubgroup G := ⟨H, hH_open⟩
    let mH : Measure H := m.comap Subtype.val
    have hmH_meas : ∀ S : Set H, mH S = m (Subtype.val '' S) := fun S ↦
      MeasurableEmbedding.comap_apply (MeasurableEmbedding.subtype_coe hH_open.measurableSet) m S
    have : IsHaarMeasure mH := OpenSubgroup.instIsHaarMeasureComap m H_open
    let A : Set G := Subtype.val '' F n
    have hAc : IsCompact A := (hFc n).image continuous_subtype_val
    have hmA_eq : m A = haarScalarFactor mH μH • μH (F n) := by
      rw [← hmH_meas]
      exact measure_isMulInvariant_eq_smul_of_isCompact_closure mH μH (hFc n).closure
    have hc_pos : (0 : ℝ≥0∞) < haarScalarFactor mH μH :=
      ENNReal.coe_pos.mpr (haarScalarFactor_pos_of_isHaarMeasure mH μH)
    have hmA_pos : 0 < m A := by
      rw [hmA_eq, ENNReal.smul_def, smul_eq_mul]
      exact ENNReal.mul_pos hc_pos.ne' (hFpos n).ne'
    have hBA_img : Subtype.val '' (B_H * F n) = B * A := by
      ext x
      constructor
      · rintro ⟨_, ⟨b, hb, f, hf, rfl⟩, rfl⟩
        exact ⟨(b : G), hb, (f : G), ⟨f, hf, rfl⟩, rfl⟩
      · rintro ⟨b, hb, _, ⟨f, hf, rfl⟩, rfl⟩
        exact ⟨⟨b, hBH hb⟩ * f, ⟨⟨b, hBH hb⟩, hb, f, hf, rfl⟩, rfl⟩
    have hmBA_eq : m (B * A) = haarScalarFactor mH μH • μH (B_H * F n) := by
      rw [← hBA_img, ← hmH_meas]
      exact measure_isMulInvariant_eq_smul_of_isCompact_closure mH μH
        (hBH_comp.mul (hFc n)).closure
    have hratio_eq : m (B * A) / m A = μH (B_H * F n) / μH (F n) := by
      rw [hmBA_eq, hmA_eq, ENNReal.smul_def, ENNReal.smul_def, smul_eq_mul, smul_eq_mul]
      exact ENNReal.mul_div_mul_left _ _ hc_pos.ne' ENNReal.coe_ne_top
    have hsub : F n ⊆ B_H * F n := fun f hf ↦ ⟨1, h1BH, f, hf, one_mul f⟩
    have hdecomp : B_H * F n = F n ∪ symmDiff (B_H * F n) (F n) := by
      rw [symmDiff_of_ge hsub, union_sdiff_cancel hsub]
    have hdisj : Disjoint (F n) (symmDiff (B_H * F n) (F n)) := by
      rw [symmDiff_of_ge hsub]
      exact disjoint_sdiff_self_right
    have hμ_add : μH (B_H * F n) = μH (F n) + μH (symmDiff (B_H * F n) (F n)) := by
      conv_lhs => rw [hdecomp]
      exact measure_union hdisj
        ((hBH_comp.mul (hFc n)).isClosed.measurableSet.symmDiff (hFc n).isClosed.measurableSet)
    have hF_ne_top : μH (F n) ≠ ⊤ := (hFc n).measure_lt_top.ne
    have hsymm_ne_top : μH (symmDiff (B_H * F n) (F n)) ≠ ⊤ :=
      ((measure_mono (by rw [symmDiff_of_ge hsub]; exact sdiff_subset)).trans_lt
        (hBH_comp.mul (hFc n)).measure_lt_top).ne
    have hdiv_le : μH (symmDiff (B_H * F n) (F n)) / μH (F n) ≤ ε := by
      rw [← ENNReal.ofReal_toReal hε_top]
      have htr : (μH (symmDiff (B_H * F n) (F n)) / μH (F n)).toReal ≤ ε.toReal := by
        rw [ENNReal.toReal_div]
        exact hn0.le
      exact (ENNReal.ofReal_toReal (ENNReal.div_ne_top hsymm_ne_top (hFpos n).ne')).symm ▸
        ENNReal.ofReal_le_ofReal htr
    calc (⨅ A' ∈ posCompactSets m, m (B * A') / m A')
        ≤ m (B * A) / m A := biInf_le _ ⟨hAc, hmA_pos⟩
      _ = (μH (F n) + μH (symmDiff (B_H * F n) (F n))) / μH (F n) := by rw [hratio_eq, hμ_add]
      _ = 1 + μH (symmDiff (B_H * F n) (F n)) / μH (F n) := by
        rw [ENNReal.add_div, ENNReal.div_self (hFpos n).ne' hF_ne_top]
      _ ≤ 1 + ε := add_le_add_right hdiv_le 1

omit [Group G] [IsTopologicalGroup G] [LocallyCompactSpace G] [BorelSpace G] in
/-- Normalized Haar average `f ↦ (m A)⁻¹ ∫_A f dm` on a positive-measure compact set `A` defines a
mean on `UCB G`. -/
private noncomputable def haarAverageMean (m : Measure G) [IsFiniteMeasureOnCompacts m]
    {A : Set G} (hA : A ∈ posCompactSets m) : Mean G :=
  Mean.mk₀
    { toFun := fun f ↦ (m A).toReal⁻¹ * ∫ x in A, (f : G →ᵇ ℝ) x ∂m
      map_add' := fun f₁ f₂ ↦ by
        have hi₁ : IntegrableOn (fun x ↦ (f₁ : G →ᵇ ℝ) x) A m :=
          (f₁ : G →ᵇ ℝ).continuous.continuousOn.integrableOn_compact hA.1
        have hi₂ : IntegrableOn (fun x ↦ (f₂ : G →ᵇ ℝ) x) A m :=
          (f₂ : G →ᵇ ℝ).continuous.continuousOn.integrableOn_compact hA.1
        change (m A).toReal⁻¹ * ∫ x in A, ((f₁ : G →ᵇ ℝ) x + (f₂ : G →ᵇ ℝ) x) ∂m = _
        rw [integral_add hi₁ hi₂, mul_add]
      map_smul' := fun c f ↦ by
        change (m A).toReal⁻¹ * ∫ x in A, c * (f : G →ᵇ ℝ) x ∂m = _
        rw [integral_const_mul]
        simp [mul_left_comm] }
    (fun f hf ↦ mul_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg) <|
      setIntegral_nonneg hA.1.isClosed.measurableSet fun x _ ↦ UCB.le_def.mp hf x)
    (by
      have hmA_ne : (m A).toReal ≠ 0 :=
        (ENNReal.toReal_pos hA.2.ne' hA.1.measure_lt_top.ne).ne'
      change (m A).toReal⁻¹ * ∫ _ in A, (1 : ℝ) ∂m = 1
      rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real_def, inv_mul_cancel₀ hmA_ne])

omit [LocallyCompactSpace G] in
private lemma abs_haarAverageMean_leftTranslation_sub_le (m : Measure G) [m.IsHaarMeasure]
    {A : Set G} (hA : A ∈ posCompactSets m) (g : G) (f : UCB G) :
    |haarAverageMean m hA (UCB.leftTranslation g f) - haarAverageMean m hA f| ≤
      ‖f‖ * ((m (symmDiff ({g⁻¹} * A) A)).toReal / (m A).toReal) := by
  have hA_meas : MeasurableSet A := hA.1.isClosed.measurableSet
  let B : Set G := {g⁻¹} * A
  have hBc : IsCompact B := isCompact_singleton.mul hA.1
  have hB_meas : MeasurableSet B := hBc.isClosed.measurableSet
  have hpre : (fun x ↦ g⁻¹ * x) ⁻¹' B = A := by
    ext x
    simp only [B, singleton_mul, mem_image, mem_preimage]
    exact ⟨fun ⟨a, ha, hax⟩ ↦ by simpa using mul_left_cancel hax ▸ ha, fun hx ↦ ⟨x, hx, rfl⟩⟩
  have hemb : MeasurableEmbedding (fun x : G ↦ g⁻¹ * x) :=
    (Homeomorph.mulLeft g⁻¹).measurableEmbedding
  have hpres : MeasurePreserving (fun x : G ↦ g⁻¹ * x) m m :=
    measurePreserving_mul_left m g⁻¹
  have hint_tr : ∫ x in A, (UCB.leftTranslation g f : G →ᵇ ℝ) x ∂m =
      ∫ y in B, (f : G →ᵇ ℝ) y ∂m := by
    have hfun : (fun x ↦ (UCB.leftTranslation g f : G →ᵇ ℝ) x) =
        fun x ↦ (f : G →ᵇ ℝ) (g⁻¹ * x) := by
      ext x; exact UCB.leftTranslation_apply g f x
    rw [hfun, ← hpre]
    exact hpres.setIntegral_preimage_emb hemb (fun y ↦ (f : G →ᵇ ℝ) y) B
  have hiA : IntegrableOn (fun x ↦ (f : G →ᵇ ℝ) x) A m :=
    (f : G →ᵇ ℝ).continuous.continuousOn.integrableOn_compact hA.1
  have hiB : IntegrableOn (fun x ↦ (f : G →ᵇ ℝ) x) B m :=
    (f : G →ᵇ ℝ).continuous.continuousOn.integrableOn_compact hBc
  have hB_split : ∫ x in B, (f : G →ᵇ ℝ) x ∂m =
      (∫ x in B ∩ A, (f : G →ᵇ ℝ) x ∂m) + ∫ x in B \ A, (f : G →ᵇ ℝ) x ∂m := by
    conv_lhs => rw [← inter_union_sdiff B A]
    exact setIntegral_union disjoint_inf_sdiff (hB_meas.diff hA_meas)
      (hiB.mono_set inter_subset_left) (hiB.mono_set sdiff_subset)
  have hA_split : ∫ x in A, (f : G →ᵇ ℝ) x ∂m =
      (∫ x in B ∩ A, (f : G →ᵇ ℝ) x ∂m) + ∫ x in A \ B, (f : G →ᵇ ℝ) x ∂m := by
    have heq : (B ∩ A) ∪ (A \ B) = A := by rw [inter_comm]; exact inter_union_sdiff A B
    conv_lhs => rw [← heq]
    exact setIntegral_union (disjoint_sdiff_self_right.mono_left inter_subset_left)
      (hA_meas.diff hB_meas) (hiA.mono_set inter_subset_right) (hiA.mono_set sdiff_subset)
  have hdiff_int : |(∫ x in B, (f : G →ᵇ ℝ) x ∂m) - ∫ x in A, (f : G →ᵇ ℝ) x ∂m| ≤
      ‖f‖ * (m (symmDiff B A)).toReal := by
    rw [hB_split, hA_split, add_sub_add_left_eq_sub]
    have hbd : ∀ S : Set G, MeasurableSet S → m S ≠ ⊤ →
        |∫ x in S, (f : G →ᵇ ℝ) x ∂m| ≤ ‖f‖ * (m S).toReal := fun S _ hS_top ↦ by
      rw [← Real.norm_eq_abs]
      refine (norm_setIntegral_le_of_norm_le_const (lt_top_iff_ne_top.mpr hS_top)
        fun x _ ↦ UCB.abs_apply_le_norm f x).trans_eq ?_
      rw [Measure.real_def]
    have hBA_top : m (B \ A) ≠ ⊤ := ((measure_mono sdiff_subset).trans_lt hBc.measure_lt_top).ne
    have hAB_top : m (A \ B) ≠ ⊤ := ((measure_mono sdiff_subset).trans_lt hA.1.measure_lt_top).ne
    have hsymm_add : (m (B \ A)).toReal + (m (A \ B)).toReal = (m (symmDiff B A)).toReal := by
      rw [← ENNReal.toReal_add hBA_top hAB_top,
        measure_symmDiff_eq hB_meas.nullMeasurableSet hA_meas.nullMeasurableSet]
    calc |(∫ x in B \ A, (f : G →ᵇ ℝ) x ∂m) - ∫ x in A \ B, (f : G →ᵇ ℝ) x ∂m|
        ≤ |∫ x in B \ A, (f : G →ᵇ ℝ) x ∂m| + |∫ x in A \ B, (f : G →ᵇ ℝ) x ∂m| :=
          abs_sub _ _
      _ ≤ ‖f‖ * (m (B \ A)).toReal + ‖f‖ * (m (A \ B)).toReal :=
          add_le_add (hbd _ (hB_meas.diff hA_meas) hBA_top)
            (hbd _ (hA_meas.diff hB_meas) hAB_top)
      _ = ‖f‖ * (m (symmDiff B A)).toReal := by rw [← mul_add, hsymm_add]
  have hmean_diff : haarAverageMean m hA (UCB.leftTranslation g f) - haarAverageMean m hA f =
      (m A).toReal⁻¹ * ((∫ x in B, (f : G →ᵇ ℝ) x ∂m) - ∫ x in A, (f : G →ᵇ ℝ) x ∂m) := by
    simp only [haarAverageMean, Mean.mk₀_apply, LinearMap.coe_mk, AddHom.coe_mk, hint_tr]
    ring
  rw [hmean_diff, abs_mul, abs_of_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg)]
  calc (m A).toReal⁻¹ * |(∫ x in B, (f : G →ᵇ ℝ) x ∂m) - ∫ x in A, (f : G →ᵇ ℝ) x ∂m|
      ≤ (m A).toReal⁻¹ * (‖f‖ * (m (symmDiff B A)).toReal) :=
        mul_le_mul_of_nonneg_left hdiff_int (inv_nonneg.mpr ENNReal.toReal_nonneg)
    _ = ‖f‖ * ((m (symmDiff B A)).toReal / (m A).toReal) := by ring

omit [LocallyCompactSpace G] in
/-- If $I(G) = 1$, then $G$ is amenable. -/
private lemma amenable_of_leptinInvariant_eq_one (m : Measure G) [m.IsHaarMeasure]
    (hI : leptinInvariant m = 1) : Amenable G := by
  classical
  let Kset : Finset G × ℕ → Set G := fun p ↦
    insert (1 : G) ((p.1 : Set G) ∪ (p.1 : Set G)⁻¹)
  have hKsymm : ∀ p : Finset G × ℕ, Kset p ∈ symmUnitCompactSets G := fun p ↦ by
    refine ⟨((p.1.finite_toSet.union p.1.finite_toSet.inv).insert 1).isCompact, ?_,
      mem_insert 1 _⟩
    ext x
    simp [Kset, or_comm, or_assoc]
  have hex : ∀ p : Finset G × ℕ, ∃ A ∈ posCompactSets m,
      (m ((Kset p * A) \ A)).toReal / (m A).toReal < 1 / ((p.2 : ℝ) + 1) := fun p ↦ by
    let ε : ℝ := 1 / ((p.2 : ℝ) + 1)
    have hε : 0 < ε := by positivity
    have hle1 : (⨅ A ∈ posCompactSets m, m (Kset p * A) / m A) ≤ 1 := by
      calc (⨅ A ∈ posCompactSets m, m (Kset p * A) / m A)
          ≤ leptinInvariant m := by
            rw [leptinInvariant_def]
            exact le_biSup (fun K' ↦ ⨅ A ∈ posCompactSets m, m (K' * A) / m A)
              (symmUnitCompactSets_subset_compactSets (hKsymm p))
        _ = 1 := hI
    have hlt : (⨅ A ∈ posCompactSets m, m (Kset p * A) / m A) < 1 + ENNReal.ofReal ε :=
      hle1.trans_lt (ENNReal.lt_add_right ENNReal.one_ne_top (ENNReal.ofReal_pos.mpr hε).ne')
    simp only [iInf_lt_iff, exists_prop] at hlt
    obtain ⟨A, hA_mem, hA_lt⟩ := hlt
    refine ⟨A, hA_mem, ?_⟩
    have hsub : A ⊆ Kset p * A := fun a ha ↦ ⟨1, (hKsymm p).2.2, a, ha, one_mul a⟩
    have hKA_eq : m (Kset p * A) = m A + m ((Kset p * A) \ A) := by
      have hu : A ∪ ((Kset p * A) \ A) = Kset p * A := union_sdiff_cancel hsub
      conv_lhs => rw [← hu]
      exact measure_union disjoint_sdiff_self_right
        (((hKsymm p).1.mul hA_mem.1).isClosed.measurableSet.diff hA_mem.1.isClosed.measurableSet)
    rw [hKA_eq, ENNReal.add_div, ENNReal.div_self hA_mem.2.ne' hA_mem.1.measure_lt_top.ne] at hA_lt
    have hdiv_lt : m ((Kset p * A) \ A) / m A < ENNReal.ofReal ε :=
      (ENNReal.add_lt_add_iff_left ENNReal.one_ne_top).mp hA_lt
    have hdiff_top : m ((Kset p * A) \ A) ≠ ⊤ :=
      ((measure_mono sdiff_subset).trans_lt ((hKsymm p).1.mul hA_mem.1).measure_lt_top).ne
    have htr := (ENNReal.toReal_lt_toReal (ENNReal.div_ne_top hdiff_top hA_mem.2.ne')
      ENNReal.ofReal_ne_top).mpr hdiv_lt
    rwa [ENNReal.toReal_div, ENNReal.toReal_ofReal hε.le] at htr
  choose A hA hA_bound using hex
  refine Amenable.of_tendsto (l := (atTop : Filter (Finset G × ℕ)))
    (ms := fun p ↦ haarAverageMean m (hA p)) fun g f ↦ ?_
  have hlim : Tendsto (fun p : Finset G × ℕ ↦ 2 * ‖f‖ * (1 / ((p.2 : ℝ) + 1))) atTop (𝓝 0) := by
    have hsnd_nat : Tendsto (Prod.snd : Finset G × ℕ → ℕ) atTop atTop :=
      tendsto_atTop.mpr fun N ↦ eventually_atTop.mpr ⟨(∅, N), fun _ hp ↦ hp.2⟩
    have hsnd : Tendsto (fun p : Finset G × ℕ ↦ (1 : ℝ) / ((p.2 : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp hsnd_nat
    simpa using hsnd.const_mul (2 * ‖f‖)
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [Filter.eventually_ge_atTop ({g}, 0)] with p hp
  have hgK : g ∈ Kset p := Or.inr (Or.inl (Finset.singleton_subset_iff.mp hp.1))
  have hginvK : g⁻¹ ∈ Kset p := by
    rw [← (hKsymm p).2.1]
    exact inv_mem_inv.mpr hgK
  have hsymm_le : m (symmDiff ({g⁻¹} * A p) (A p)) ≤ 2 * m ((Kset p * A p) \ A p) := by
    have hs1 : ({g⁻¹} * A p) \ A p ⊆ (Kset p * A p) \ A p :=
      sdiff_subset_sdiff (mul_subset_mul_right (singleton_subset_iff.mpr hginvK)) Subset.rfl
    have hs2_eq : m (A p \ ({g⁻¹} * A p)) = m (({g} * A p) \ A p) := by
      have hmul : {g} * (A p \ ({g⁻¹} * A p)) = ({g} * A p) \ A p := by
        ext x
        simp only [singleton_mul, mem_image, Set.mem_sdiff]
        constructor
        · rintro ⟨y, ⟨hyA, hynot⟩, rfl⟩
          refine ⟨⟨y, hyA, rfl⟩, fun hz ↦ hynot ⟨g * y, hz, by group⟩⟩
        · rintro ⟨⟨y, hyA, rfl⟩, hnot⟩
          refine ⟨y, ⟨hyA, fun ⟨z, hzA, hgz⟩ ↦ hnot ?_⟩, rfl⟩
          have hgy : g * y = z := by rw [← hgz]; group
          rwa [hgy]
      rw [← measure_singleton_mul_eq m g, hmul]
    have hs2 : ({g} * A p) \ A p ⊆ (Kset p * A p) \ A p :=
      sdiff_subset_sdiff (mul_subset_mul_right (singleton_subset_iff.mpr hgK)) Subset.rfl
    calc m (symmDiff ({g⁻¹} * A p) (A p))
        ≤ m (({g⁻¹} * A p) \ A p) + m (A p \ ({g⁻¹} * A p)) := measure_union_le _ _
      _ = m (({g⁻¹} * A p) \ A p) + m (({g} * A p) \ A p) := by rw [hs2_eq]
      _ ≤ m ((Kset p * A p) \ A p) + m ((Kset p * A p) \ A p) :=
          add_le_add (measure_mono hs1) (measure_mono hs2)
      _ = 2 * m ((Kset p * A p) \ A p) := (two_mul _).symm
  have hdiff_top : m ((Kset p * A p) \ A p) ≠ ⊤ :=
    ((measure_mono sdiff_subset).trans_lt ((hKsymm p).1.mul (hA p).1).measure_lt_top).ne
  have hsymm_tr : (m (symmDiff ({g⁻¹} * A p) (A p))).toReal ≤
      2 * (m ((Kset p * A p) \ A p)).toReal := by
    simpa [ENNReal.toReal_mul] using ENNReal.toReal_mono
      (ENNReal.mul_ne_top (by norm_num) hdiff_top) hsymm_le
  rw [Real.norm_eq_abs]
  calc |haarAverageMean m (hA p) (UCB.leftTranslation g f) - haarAverageMean m (hA p) f|
      ≤ ‖f‖ * ((m (symmDiff ({g⁻¹} * A p) (A p))).toReal / (m (A p)).toReal) :=
        abs_haarAverageMean_leftTranslation_sub_le m (hA p) g f
    _ ≤ ‖f‖ * ((2 * (m ((Kset p * A p) \ A p)).toReal) / (m (A p)).toReal) := by gcongr
    _ = 2 * ‖f‖ * ((m ((Kset p * A p) \ A p)).toReal / (m (A p)).toReal) := by ring
    _ ≤ 2 * ‖f‖ * (1 / ((p.2 : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left (hA_bound p).le (by positivity)

/-- **Paterson's amenability criterion**: a locally compact Hausdorff Borel group $G$ with left
Haar measure $m$ is amenable if and only if $I(G) = 1$. -/
theorem amenable_iff_leptinInvariant_eq_one (m : Measure G) [m.IsHaarMeasure] :
    Amenable G ↔ leptinInvariant m = 1 :=
  ⟨fun _ ↦ leptinInvariant_eq_one_of_amenable m, amenable_of_leptinInvariant_eq_one m⟩

/-- Non-amenable locally compact groups have $I(G) = \infty$. -/
theorem not_amenable_iff_leptinInvariant_eq_top (m : Measure G) [m.IsHaarMeasure] :
    ¬ Amenable G ↔ leptinInvariant m = ⊤ := by
  rw [amenable_iff_leptinInvariant_eq_one m]
  rcases leptinInvariant_eq_one_or_top m with h1 | htop
  · simp [h1]
  · simp [htop]

/-- When `m` is a regular left Haar measure, `leptinInvariant m = 1` holds if and only if $G$
admits a left-invariant positive normalized linear functional on $L^\infty(G, m)$. -/
theorem leptinInvariant_eq_one_iff_exists_lpTop_invariant (m : Measure G) [m.IsHaarMeasure]
    [m.Regular] :
    leptinInvariant m = 1 ↔
      ∃ M : Lp ℝ ∞ m →ₚ[ℝ] ℝ, M 1 = 1 ∧ ∀ g φ, M (Lp.leftTranslation m ∞ ℝ g φ) = M φ := by
  rw [← amenable_iff_leptinInvariant_eq_one m,
    TauCeti.amenable_iff_exists_lpTop_invariant_of_regular (μ := m)]

end PatersonTheorem

end LeptinInvariant

/-! ### 3. Section 5.1 Proposition 5.4: Boundary characterizations -/

section BoundaryCharacterizations

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]

/-- **Eight-way equivalence characterizing amenability** via compact-expansion ratios and Følner,
strong Følner, and van Hove boundary infima over both $\mathcal{K}(G)$ and $\mathcal{K}_{s0}(G)$. -/
theorem boundary_amenable_tfae (m : Measure G) [m.IsHaarMeasure] :
    List.TFAE [
      ∀ K ∈ compactSets G, (⨅ A ∈ posCompactSets m, m (K * A) / m A) = 1,
      ∀ K ∈ compactSets G, (⨅ A ∈ posCompactSets m, m (folnerSymmBoundary K A) / m A) = 0,
      ∀ K ∈ compactSets G, (⨅ A ∈ posCompactSets m, m (strongFolnerBoundary K A) / m A) = 0,
      ∀ K ∈ compactSets G, (⨅ A ∈ posCompactSets m, m (vanHoveBoundary K A) / m A) = 0,
      ∀ K ∈ symmUnitCompactSets G, (⨅ A ∈ posCompactSets m, m (K * A) / m A) = 1,
      ∀ K ∈ symmUnitCompactSets G,
        (⨅ A ∈ posCompactSets m, m (folnerSymmBoundary K A) / m A) = 0,
      ∀ K ∈ symmUnitCompactSets G,
        (⨅ A ∈ posCompactSets m, m (strongFolnerBoundary K A) / m A) = 0,
      ∀ K ∈ symmUnitCompactSets G,
        (⨅ A ∈ posCompactSets m, m (vanHoveBoundary K A) / m A) = 0] := by
  tfae_have 5 → 6 := fun h K hK ↦ by
    have h1 := h K hK
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) bot_le
    rw [zero_add]
    have hlt : (⨅ A ∈ posCompactSets m, m (K * A) / m A) < 1 + ε := by
      rw [h1]
      exact ENNReal.lt_add_right ENNReal.one_ne_top hε.ne'
    simp only [iInf_lt_iff, exists_prop] at hlt
    obtain ⟨A, hA, hA_lt⟩ := hlt
    have hdecomp : m (K * A) = m A + m (folnerSymmBoundary K A) := by
      rw [← union_folnerSymmBoundary_of_one_mem hK.2.2 A]
      exact measure_union (disjoint_self_folnerSymmBoundary_of_one_mem hK.2.2 A)
        (by rw [folnerSymmBoundary_def]; exact
          (hK.1.mul hA.1).isClosed.measurableSet.symmDiff hA.1.isClosed.measurableSet)
    rw [hdecomp, ENNReal.add_div, ENNReal.div_self hA.2.ne' hA.1.measure_lt_top.ne] at hA_lt
    exact (biInf_le _ hA).trans ((ENNReal.add_lt_add_iff_left ENNReal.one_ne_top).mp hA_lt).le
  tfae_have 6 → 7 := fun h K hK ↦ by
    have hK2 : K * K ∈ symmUnitCompactSets G := sq_mem_symmUnitCompactSets hK
    have h0 := h (K * K) hK2
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) bot_le
    rw [zero_add]
    have hlt : (⨅ A ∈ posCompactSets m, m (folnerSymmBoundary (K * K) A) / m A) < ε := by
      rwa [h0]
    simp only [iInf_lt_iff, exists_prop] at hlt
    obtain ⟨A', hA', hA'_lt⟩ := hlt
    let A : Set G := K * A'
    have hA : A ∈ posCompactSets m :=
      mul_left_mem_posCompactSets (symmUnitCompactSets_subset_compactSets hK) hA'
    have hsubA : A' ⊆ A := fun a ha ↦ ⟨1, hK.2.2, a, ha, one_mul a⟩
    have hsubB : strongFolnerBoundary K A ⊆ folnerSymmBoundary (K * K) A' :=
      strongFolnerBoundary_mul_subset_folnerSymmBoundary_sq hK.2.1 A'
    calc (⨅ B ∈ posCompactSets m, m (strongFolnerBoundary K B) / m B)
        ≤ m (strongFolnerBoundary K A) / m A := biInf_le _ hA
      _ ≤ m (folnerSymmBoundary (K * K) A') / m A' :=
          ENNReal.div_le_div (measure_mono hsubB) (measure_mono hsubA)
      _ ≤ ε := hA'_lt.le
  tfae_have 7 → 8 := fun h K hK ↦ by
    obtain ⟨B, hB, hKB⟩ := exists_isCompactSymmNhdsOne_superset K hK.1
    have hB2 : B * B ∈ symmUnitCompactSets G :=
      sq_mem_symmUnitCompactSets hB.mem_symmUnitCompactSets
    refine le_antisymm ?_ bot_le
    rw [← h (B * B) hB2]
    refine iInf₂_mono fun A _ ↦ ENNReal.div_le_div_right (measure_mono ?_) _
    exact (vanHoveBoundary_mono_left hKB A).trans
      (vanHoveBoundary_subset_strongFolnerBoundary_sq hB.2.1 hB.2.2 A)
  tfae_have 8 → 5 := fun h K hK ↦ by
    have h0 := h K hK
    have hone : 1 ≤ ⨅ A ∈ posCompactSets m, m (K * A) / m A := by
      rw [← expansionRatio_def]; exact one_le_expansionRatio m ⟨1, hK.2.2⟩
    refine le_antisymm ?_ hone
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hlt : (⨅ A ∈ posCompactSets m, m (vanHoveBoundary K A) / m A) < ε := by rwa [h0]
    simp only [iInf_lt_iff, exists_prop] at hlt
    obtain ⟨A, hA, hA_lt⟩ := hlt
    have hdecomp : m (K * A) = m A + m (folnerSymmBoundary K A) := by
      rw [← union_folnerSymmBoundary_of_one_mem hK.2.2 A]
      exact measure_union (disjoint_self_folnerSymmBoundary_of_one_mem hK.2.2 A)
        (by rw [folnerSymmBoundary_def]; exact
          (hK.1.mul hA.1).isClosed.measurableSet.symmDiff hA.1.isClosed.measurableSet)
    have hsub : folnerSymmBoundary K A ⊆ vanHoveBoundary K A :=
      folnerSymmBoundary_subset_vanHoveBoundary_of_one_mem hK.2.2 A
    calc (⨅ B ∈ posCompactSets m, m (K * B) / m B)
        ≤ m (K * A) / m A := biInf_le _ hA
      _ = 1 + m (folnerSymmBoundary K A) / m A := by
          rw [hdecomp, ENNReal.add_div, ENNReal.div_self hA.2.ne' hA.1.measure_lt_top.ne]
      _ ≤ 1 + m (vanHoveBoundary K A) / m A :=
          add_le_add_right (ENNReal.div_le_div_right (measure_mono hsub) _) 1
      _ ≤ 1 + ε := add_le_add_right hA_lt.le 1
  tfae_have 1 → 5 := fun h K hK ↦ h K (symmUnitCompactSets_subset_compactSets hK)
  tfae_have 2 → 6 := fun h K hK ↦ h K (symmUnitCompactSets_subset_compactSets hK)
  tfae_have 3 → 7 := fun h K hK ↦ h K (symmUnitCompactSets_subset_compactSets hK)
  tfae_have 4 → 8 := fun h K hK ↦ h K (symmUnitCompactSets_subset_compactSets hK)
  tfae_have 5 → 1 := fun h K hK ↦ by
    obtain ⟨B, hB, hKB⟩ := exists_isCompactSymmNhdsOne_superset K hK.1
    have hone : 1 ≤ ⨅ A ∈ posCompactSets m, m (K * A) / m A := by
      rw [← expansionRatio_def]; exact one_le_expansionRatio m hK.2
    refine le_antisymm ?_ hone
    calc (⨅ A ∈ posCompactSets m, m (K * A) / m A)
        ≤ ⨅ A ∈ posCompactSets m, m (B * A) / m A := by
          simp_rw [← expansionRatio_def]; exact expansionRatio_mono m hKB
      _ = 1 := h B hB.mem_symmUnitCompactSets
  tfae_have 7 → 3 := fun h K hK ↦ by
    obtain ⟨B, hB, hKB⟩ := exists_isCompactSymmNhdsOne_superset K hK.1
    refine le_antisymm ?_ bot_le
    rw [← h B hB.mem_symmUnitCompactSets]
    refine iInf₂_mono fun A _ ↦ ENNReal.div_le_div_right (measure_mono ?_) _
    rw [strongFolnerBoundary_def, strongFolnerBoundary_def]
    exact inter_subset_inter (mul_subset_mul_right (inv_subset_inv.mpr hKB))
      (mul_subset_mul_right (inv_subset_inv.mpr hKB))
  tfae_have 8 → 4 := fun h K hK ↦ by
    obtain ⟨B, hB, hKB⟩ := exists_isCompactSymmNhdsOne_superset K hK.1
    refine le_antisymm ?_ bot_le
    rw [← h B hB.mem_symmUnitCompactSets]
    exact iInf₂_mono fun A _ ↦
      ENNReal.div_le_div_right (measure_mono (vanHoveBoundary_mono_left hKB A)) _
  tfae_have 3 → 2 := fun h K hK ↦ by
    have hK' : insert (1 : G) K⁻¹ ∈ compactSets G :=
      ⟨hK.1.inv.insert 1, ⟨1, mem_insert 1 _⟩⟩
    refine le_antisymm ?_ bot_le
    rw [← h (insert (1 : G) K⁻¹) hK']
    exact iInf₂_mono fun A _ ↦ ENNReal.div_le_div_right
      (measure_mono (folnerSymmBoundary_subset_strongFolnerBoundary_inv_insert_one hK.2 A)) _
  tfae_finish

/-- A locally compact Hausdorff Borel group $G$ with left Haar measure $m$ is amenable if and only
if $\inf_{A \in \mathcal{K}_p(m)} m(K A) / m(A) = 1$ for every $K \in \mathcal{K}(G)$. -/
theorem amenable_iff_forall_expansionRatio_eq_one (m : Measure G) [m.IsHaarMeasure] :
    Amenable G ↔ ∀ K ∈ compactSets G, (⨅ A ∈ posCompactSets m, m (K * A) / m A) = 1 := by
  rw [amenable_iff_leptinInvariant_eq_one m, leptinInvariant_def]
  constructor
  · intro hI K hK
    have hone : 1 ≤ ⨅ A ∈ posCompactSets m, m (K * A) / m A := by
      rw [← expansionRatio_def]; exact one_le_expansionRatio m hK.2
    exact le_antisymm ((le_biSup (fun K' ↦ ⨅ A ∈ posCompactSets m, m (K' * A) / m A) hK).trans
      hI.le) hone
  · intro h
    have hone : 1 ≤ ⨆ K ∈ compactSets G, ⨅ A ∈ posCompactSets m, m (K * A) / m A := by
      rw [← leptinInvariant_def]; exact one_le_leptinInvariant m
    exact le_antisymm (iSup₂_le fun K hK ↦ (h K hK).le) hone

/-- A locally compact Hausdorff Borel group $G$ with left Haar measure $m$ is amenable if and only
if $\inf_{A \in \mathcal{K}_p(m)} m(\delta^K A) / m(A) = 0$ for every $K \in \mathcal{K}(G)$. -/
theorem amenable_iff_forall_folnerSymmBoundary_inf_eq_zero (m : Measure G) [m.IsHaarMeasure] :
    Amenable G ↔
      ∀ K ∈ compactSets G, (⨅ A ∈ posCompactSets m, m (folnerSymmBoundary K A) / m A) = 0 :=
  (amenable_iff_forall_expansionRatio_eq_one m).trans ((boundary_amenable_tfae m).out 1 2)

/-- A locally compact Hausdorff Borel group $G$ with left Haar measure $m$ is amenable if and only
if $\inf_{A \in \mathcal{K}_p(m)} m(\partial_K A) / m(A) = 0$ for every $K \in \mathcal{K}(G)$. -/
theorem amenable_iff_forall_strongFolnerBoundary_inf_eq_zero (m : Measure G) [m.IsHaarMeasure] :
    Amenable G ↔
      ∀ K ∈ compactSets G, (⨅ A ∈ posCompactSets m, m (strongFolnerBoundary K A) / m A) = 0 :=
  (amenable_iff_forall_expansionRatio_eq_one m).trans ((boundary_amenable_tfae m).out 1 3)

/-- A locally compact Hausdorff Borel group $G$ with left Haar measure $m$ is amenable if and only
if $\inf_{A \in \mathcal{K}_p(m)} m(\partial^K A) / m(A) = 0$ for every $K \in \mathcal{K}(G)$. -/
theorem amenable_iff_forall_vanHoveBoundary_inf_eq_zero (m : Measure G) [m.IsHaarMeasure] :
    Amenable G ↔
      ∀ K ∈ compactSets G, (⨅ A ∈ posCompactSets m, m (vanHoveBoundary K A) / m A) = 0 :=
  (amenable_iff_forall_expansionRatio_eq_one m).trans ((boundary_amenable_tfae m).out 1 4)

end BoundaryCharacterizations

end Papers.arxiv_2107_04760
