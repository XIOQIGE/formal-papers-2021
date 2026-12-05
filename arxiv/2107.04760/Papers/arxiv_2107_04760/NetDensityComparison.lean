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

public import Papers.arxiv_2107_04760.BeurlingDensity
public import Papers.arxiv_2107_04760.FolnerNets

import Mathlib.Topology.Metrizable.Urysohn

/-!
# Comparison of Følner-Net, Beurling, and Leptin Densities

This module formalizes the remainder of Section 5.3 of *Leptin densities in amenable groups* by
Felix Pogorzelski, Christoph Richard, and Nicolae Strungaru (`arXiv:2107.04760`), proved under
standard Lean axioms.

Given a unimodular locally compact Hausdorff Borel group $G$ equipped with a left Haar measure $m$
and an outer-regular Borel measure $\nu$, we establish:
1. **General net-vs-Beurling inequalities** for arbitrary nets $\mathcal{A} = (A_i)_{i \in \iota}$
   in $\mathcal{K}_p(m)$, relating $B^-_{\mathcal{A}}$,
   $C^-_{\mathcal{A}} = \limsup_i \frac{\inf_{s \in G} \nu(A_i s)}{m(A_i)}$, and $B^-_\nu$, as well
   as $B^+_\nu$, $C^+_{\mathcal{A}} = \liminf_i \frac{\sup_{s \in G} \nu(A_i s)}{m(A_i)}$, and
   $B^+_{\mathcal{A}}$.
2. **Asymptotic Leptin bounds along Følner and strong Følner nets**:
   $L^-_\nu \le B^-_{\mathcal{A}}$ for upper translation bounded measures along strong Følner nets,
   and $B^+_{\mathcal{A}} \le L^+_\nu$ for arbitrary measures along ordinary Følner nets.
3. **Ordinary Følner-net upper density equalities and local-finiteness bounds**:
   $B^+_{\mathcal{A}} = B^+_\nu = L^+_\nu = \lim_i \frac{\sup_{s \in G} \nu(A_i s)}{m(A_i)}$ along
   any ordinary Følner net for locally finite outer-regular measures, and
   $B^-_{\mathcal{A}} \le B^-_\nu = L^-_\nu \le L^+_\nu = B^+_\nu \le B^+_{\mathcal{A}}$ on
   amenable groups for arbitrary nets in $\mathcal{K}_p(m)$.
4. **Strong Følner-net density equalities, limits, and independence**:
   net-limit formulas for $B^\mp_{\mathcal{A}}$, the full chain
   $0 \le L^-_\nu = B^-_\nu = B^-_{\mathcal{A}} \le D^-_{\mathcal{A}} \le D^+_{\mathcal{A}} \le
   B^+_{\mathcal{A}} = B^+_\nu = L^+_\nu < \infty$, independence of $B^\mp_{\mathcal{A}}$ from the
   choice of strong Følner net, and existence of the net density $D_{\mathcal{A}} = d$ whenever
   $\nu$ has Leptin or Beurling density $d$.

## Main declarations

- **General net-vs-Beurling bounds**: `iInf_measure_mul_singleton_div_le_lowerBeurlingDensity`,
  `upperBeurlingDensity_le_iSup_measure_mul_singleton_div`,
  `lowerNetBeurlingDensity_le_netLimsup_iInf_div`, `netLimsup_iInf_div_le_lowerBeurlingDensity`,
  `lowerNetBeurlingDensity_le_lowerBeurlingDensity`, `upperBeurlingDensity_le_netLiminf_iSup_div`,
  `netLiminf_iSup_div_le_upperNetBeurlingDensity`,
  `upperBeurlingDensity_le_upperNetBeurlingDensity`.
- **Asymptotic Leptin bounds**: `lowerLeptinDensity_le_lowerNetBeurlingDensity`,
  `lowerLeptinDensity_le_netLimsup_iInf_div`,
  `IsFolnerNet.upperNetBeurlingDensity_le_upperLeptinDensity`,
  `IsFolnerNet.netLiminf_iSup_div_le_upperLeptinDensity`,
  `IsStrongFolnerNet.upperNetBeurlingDensity_le_upperLeptinDensity`.
- **Ordinary Følner-net upper identities and local-finiteness bounds**:
  `IsFolnerNet.upperNetBeurlingDensity_eq_upperBeurlingDensity`,
  `IsFolnerNet.upperNetBeurlingDensity_eq_upperLeptinDensity`,
  `IsFolnerNet.isNetLimit_iSup_div_upperNetBeurlingDensity`,
  `IsFolnerNet.isNetLimit_iSup_div_upperBeurlingDensity`,
  `IsFolnerNet.isNetLimit_iSup_div_upperLeptinDensity`, `IsFolnerNet.upper_density_identities`,
  `upperNetBeurlingDensity_eq_of_isFolnerNet`, `net_beurling_leptin_bounds_of_amenable`.
- **Strong Følner-net equalities, limits, and full chain**:
  `lowerNetBeurlingDensity_eq_lowerBeurlingDensity`,
  `lowerNetBeurlingDensity_eq_lowerLeptinDensity`,
  `isNetLimit_iInf_div_lowerNetBeurlingDensity`, `isNetLimit_iInf_div_lowerBeurlingDensity`,
  `isNetLimit_iInf_div_lowerLeptinDensity`, `isNetLimit_iSup_div_upperNetBeurlingDensity`,
  `isNetLimit_iSup_div_upperBeurlingDensity`, `isNetLimit_iSup_div_upperLeptinDensity`,
  `strongFolnerNet_density_chain`, `lowerNetBeurlingDensity_eq_of_isStrongFolnerNet`,
  `upperNetBeurlingDensity_eq_of_isStrongFolnerNet`,
  `HasLeptinDensity.hasNetDensity_of_isStrongFolnerNet`,
  `HasBeurlingDensity.hasNetDensity_of_isStrongFolnerNet`,
  `strongFolnerNet_density_chain_of_secondCountable`, `strongFolnerNet_density_chain_pointMeasure`,
  `hasNetDensity_self_one_of_isStrongFolnerNet`.

## Source correspondence

- `main.tex`, Section 5.3 (lines 943–1008):
  - `\label{def:bdensities}` (Proposition 5.12, lines 943–961 & proof lines 967–1008):
    `lowerLeptinDensity_le_lowerNetBeurlingDensity`,
    `IsFolnerNet.upperNetBeurlingDensity_le_upperLeptinDensity`,
    `isNetLimit_iInf_div_lowerNetBeurlingDensity`, `isNetLimit_iInf_div_lowerBeurlingDensity`,
    `isNetLimit_iSup_div_upperNetBeurlingDensity`, `isNetLimit_iSup_div_upperBeurlingDensity`,
    `strongFolnerNet_density_chain`, `lowerNetBeurlingDensity_eq_of_isStrongFolnerNet`,
    `upperNetBeurlingDensity_eq_of_isStrongFolnerNet`,
    `HasLeptinDensity.hasNetDensity_of_isStrongFolnerNet`.
  - Remark 5.13 (lines 963–965): `IsFolnerNet.upper_density_identities`,
    `IsFolnerNet.isNetLimit_iSup_div_upperBeurlingDensity`,
    `net_beurling_leptin_bounds_of_amenable`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2107_04760

open Filter MeasureTheory Measure Set TauCeti TopologicalSpace
open scoped ENNReal NNReal Pointwise Topology

/-! ### 1. General net-vs-Beurling inequalities for positive-measure compact nets -/

private lemma measure_mul_singleton_eq {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul G]
    (m : Measure G) [m.IsMulRightInvariant] (S : Set G) (s : G) : m (S * {s}) = m S := by
  have hpre : S * {s} = (fun y ↦ y * s⁻¹) ⁻¹' S := by
    ext y; simp only [mul_singleton, mem_image, mem_preimage]
    exact ⟨fun ⟨a, ha, hay⟩ ↦ by subst hay; simpa using ha,
      fun hy ↦ ⟨y * s⁻¹, hy, inv_mul_cancel_right y s⟩⟩
  rw [hpre, measure_preimage_mul_right]

private lemma netLimsup_le_const {ι : Type*} [Preorder ι] [Nonempty ι] {x : ι → ℝ≥0∞} {c : ℝ≥0∞}
    (h : ∀ i, x i ≤ c) : netLimsup x ≤ c := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›; rw [netLimsup_def]
  exact (iInf_le _ i₀).trans (iSup_le fun j ↦ h j.1)

private lemma const_le_netLiminf {ι : Type*} [Preorder ι] [Nonempty ι] {x : ι → ℝ≥0∞} {c : ℝ≥0∞}
    (h : ∀ i, c ≤ x i) : c ≤ netLiminf x := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›; rw [netLiminf_def]
  exact (le_iInf fun j : {j : ι // i₀ ≤ j} ↦ h j.1).trans
    (le_iSup (fun i : ι ↦ ⨅ j : {j : ι // i ≤ j}, x j.1) i₀)

private lemma netLimsup_mono {ι : Type*} [Preorder ι] {x y : ι → ℝ≥0∞} (h : ∀ i, x i ≤ y i) :
    netLimsup x ≤ netLimsup y := by
  rw [netLimsup_def, netLimsup_def]; exact iInf_mono fun _ ↦ iSup_mono fun j ↦ h j.1

private lemma isNetLimit_const_mul_one {ι : Type*} [Preorder ι] [IsDirected ι (· ≤ ·)]
    [Nonempty ι] {u : ι → ℝ≥0∞} {c : ℝ≥0∞} (hc : c ≠ ⊤) (hu : IsNetLimit u 1) :
    IsNetLimit (fun i ↦ c * u i) c := by
  rw [isNetLimit_iff_tendsto] at hu ⊢; simpa using ENNReal.Tendsto.const_mul hu (Or.inr hc)

private lemma isFolnerNet_posCompact {G ι : Type*} [Mul G] [TopologicalSpace G]
    [MeasurableSpace G] [Preorder ι] {m : Measure G} {A : ι → Set G} (hA : IsFolnerNet m A) :
    ∀ i, A i ∈ posCompactSets m := (isFolnerNet_iff.mp hA).1

private lemma isStrongFolnerNet_posCompact {G ι : Type*} [Group G] [TopologicalSpace G]
    [MeasurableSpace G] [Preorder ι] {m : Measure G} {A : ι → Set G}
    (hA : IsStrongFolnerNet m A) : ∀ i, A i ∈ posCompactSets m := (isStrongFolnerNet_iff.mp hA).1

section GeneralNetBeurlingInequalities

/-- For any positive-measure compact set $A \in \mathcal{K}_p(m)$ with respect to a locally finite
measure $m$, $\frac{\inf_{s \in G} \nu(A s)}{m(A)} \le B^-_\nu$. -/
theorem iInf_measure_mul_singleton_div_le_lowerBeurlingDensity {G : Type*} [Mul G]
    [TopologicalSpace G] [MeasurableSpace G] {m : Measure G} [IsFiniteMeasureOnCompacts m]
    (ν : Measure G) {A : Set G} (hA : A ∈ posCompactSets m) :
    (⨅ s : G, ν (A * {s})) / m A ≤ lowerBeurlingDensity m ν := by
  rw [ENNReal.iInf_div_of_ne hA.2.ne' hA.1.measure_lt_top.ne, lowerBeurlingDensity_def]
  exact le_biSup (fun B ↦ ⨅ s : G, ν (B * {s}) / m B) hA

/-- For any positive-measure compact set $A \in \mathcal{K}_p(m)$,
$B^+_\nu \le \frac{\sup_{s \in G} \nu(A s)}{m(A)}$. -/
theorem upperBeurlingDensity_le_iSup_measure_mul_singleton_div {G : Type*} [Mul G]
    [TopologicalSpace G] [MeasurableSpace G] (m ν : Measure G) {A : Set G}
    (hA : A ∈ posCompactSets m) :
    upperBeurlingDensity m ν ≤ (⨆ s : G, ν (A * {s})) / m A := by
  rw [ENNReal.iSup_div, upperBeurlingDensity_def]
  exact biInf_le (fun B ↦ ⨆ s : G, ν (B * {s}) / m B) hA

/-- Over any directed preorder $\iota$, $B^-_{\mathcal{A}}$ is bounded above by
$C^-_{\mathcal{A}} = \limsup_{i \in \iota} \frac{\inf_{s \in G} \nu(A_i s)}{m(A_i)}$. -/
theorem lowerNetBeurlingDensity_le_netLimsup_iInf_div {G ι : Type*} [Mul G] [MeasurableSpace G]
    [Preorder ι] [IsDirected ι (· ≤ ·)] (m ν : Measure G) (A : ι → Set G) :
    lowerNetBeurlingDensity m ν A ≤ netLimsup (fun i ↦ (⨅ s : G, ν (A i * {s})) / m (A i)) := by
  rw [lowerNetBeurlingDensity_def]; exact netLiminf_le_netLimsup _

/-- For any net $A : \iota \to \mathrm{Set}\,G$ in $\mathcal{K}_p(m)$ with $m$ locally finite,
$C^-_{\mathcal{A}} = \limsup_{i \in \iota} \frac{\inf_{s \in G} \nu(A_i s)}{m(A_i)} \le B^-_\nu$. -/
theorem netLimsup_iInf_div_le_lowerBeurlingDensity {G ι : Type*} [Mul G] [TopologicalSpace G]
    [MeasurableSpace G] [Preorder ι] [Nonempty ι] {m : Measure G} [IsFiniteMeasureOnCompacts m]
    (ν : Measure G) {A : ι → Set G} (hA : ∀ i, A i ∈ posCompactSets m) :
    netLimsup (fun i ↦ (⨅ s : G, ν (A i * {s})) / m (A i)) ≤ lowerBeurlingDensity m ν :=
  netLimsup_le_const fun i ↦ iInf_measure_mul_singleton_div_le_lowerBeurlingDensity ν (hA i)

/-- For any net $A : \iota \to \mathrm{Set}\,G$ in $\mathcal{K}_p(m)$ over a nonempty directed
preorder with $m$ locally finite, $B^-_{\mathcal{A}} \le B^-_\nu$. -/
theorem lowerNetBeurlingDensity_le_lowerBeurlingDensity {G ι : Type*} [Mul G] [TopologicalSpace G]
    [MeasurableSpace G] [Preorder ι] [IsDirected ι (· ≤ ·)] [Nonempty ι] {m : Measure G}
    [IsFiniteMeasureOnCompacts m] (ν : Measure G) {A : ι → Set G}
    (hA : ∀ i, A i ∈ posCompactSets m) :
    lowerNetBeurlingDensity m ν A ≤ lowerBeurlingDensity m ν :=
  (lowerNetBeurlingDensity_le_netLimsup_iInf_div m ν A).trans
    (netLimsup_iInf_div_le_lowerBeurlingDensity ν hA)

/-- For any net $A : \iota \to \mathrm{Set}\,G$ in $\mathcal{K}_p(m)$,
$B^+_\nu \le C^+_{\mathcal{A}} = \liminf_{i \in \iota} \frac{\sup_{s \in G} \nu(A_i s)}{m(A_i)}$. -/
theorem upperBeurlingDensity_le_netLiminf_iSup_div {G ι : Type*} [Mul G] [TopologicalSpace G]
    [MeasurableSpace G] [Preorder ι] [Nonempty ι] (m ν : Measure G) {A : ι → Set G}
    (hA : ∀ i, A i ∈ posCompactSets m) :
    upperBeurlingDensity m ν ≤ netLiminf (fun i ↦ (⨆ s : G, ν (A i * {s})) / m (A i)) :=
  const_le_netLiminf fun i ↦ upperBeurlingDensity_le_iSup_measure_mul_singleton_div m ν (hA i)

/-- Over any directed preorder $\iota$,
$C^+_{\mathcal{A}} = \liminf_{i \in \iota} \frac{\sup_{s \in G} \nu(A_i s)}{m(A_i)} \le
B^+_{\mathcal{A}}$. -/
theorem netLiminf_iSup_div_le_upperNetBeurlingDensity {G ι : Type*} [Mul G] [MeasurableSpace G]
    [Preorder ι] [IsDirected ι (· ≤ ·)] (m ν : Measure G) (A : ι → Set G) :
    netLiminf (fun i ↦ (⨆ s : G, ν (A i * {s})) / m (A i)) ≤ upperNetBeurlingDensity m ν A := by
  rw [upperNetBeurlingDensity_def]; exact netLiminf_le_netLimsup _

/-- For any net $A : \iota \to \mathrm{Set}\,G$ in $\mathcal{K}_p(m)$ over a nonempty directed
preorder, $B^+_\nu \le B^+_{\mathcal{A}}$. -/
theorem upperBeurlingDensity_le_upperNetBeurlingDensity {G ι : Type*} [Mul G] [TopologicalSpace G]
    [MeasurableSpace G] [Preorder ι] [IsDirected ι (· ≤ ·)] [Nonempty ι] (m ν : Measure G)
    {A : ι → Set G} (hA : ∀ i, A i ∈ posCompactSets m) :
    upperBeurlingDensity m ν ≤ upperNetBeurlingDensity m ν A :=
  (upperBeurlingDensity_le_netLiminf_iSup_div m ν hA).trans
    (netLiminf_iSup_div_le_upperNetBeurlingDensity m ν A)

end GeneralNetBeurlingInequalities

/-! ### 2. Asymptotic Leptin bounds along Følner and strong Følner nets -/

section AsymptoticLeptinBounds

/-- On a unimodular locally compact Hausdorff Borel group $G$, if $\nu$ is upper translation
bounded and $A$ is a strong Følner net, then $L^-_\nu \le B^-_{\mathcal{A}}$. -/
theorem lowerLeptinDensity_le_lowerNetBeurlingDensity {G ι : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G] [Preorder ι] [IsDirected ι (· ≤ ·)] [Nonempty ι]
    (m : Measure G) [m.IsHaarMeasure] [m.IsMulRightInvariant] {ν : Measure G}
    (hν : IsUpperTranslationBounded ν) {A : ι → Set G} (hA : IsStrongFolnerNet m A) :
    lowerLeptinDensity m ν ≤ lowerNetBeurlingDensity m ν A := by
  have hAp := isStrongFolnerNet_posCompact hA
  by_contra! hlt
  obtain ⟨d, hd_gt, hd_lt⟩ := exists_between hlt
  obtain ⟨c, hc_gt, hc_lt⟩ := exists_between hd_gt
  have hd_top : d ≠ ⊤ := (hd_lt.trans_le le_top).ne
  let η : ℝ≥0∞ := d - c
  have hη_pos : 0 < η := tsub_pos_iff_lt.mpr hc_lt
  have hη_top : η ≠ ⊤ := (tsub_le_self.trans_lt hd_top.lt_top).ne
  have hcη : c + η = d := add_tsub_cancel_of_le hc_lt.le
  rw [lowerLeptinDensity_def] at hd_lt; simp only [lt_iSup_iff, exists_prop] at hd_lt
  obtain ⟨K, hK, hK_gt⟩ := hd_lt
  have hlim := isNetLimit_iSup_folnerSymmBoundary_of_isUpperTranslationBounded m hν hA hK
    ⟨isCompact_singleton, singleton_nonempty (1 : G)⟩
  obtain ⟨i₀, hi₀⟩ := (isNetLimit_def _ _).mp hlim (Iio η) (Iio_mem_nhds hη_pos)
  have htail : ∀ i : ι, i₀ ≤ i → c ≤ (⨅ s : G, ν (A i * {s})) / m (A i) := fun i hi ↦ by
    rw [ENNReal.iInf_div_of_ne (hAp i).2.ne' (hAp i).1.measure_lt_top.ne]
    refine le_iInf fun s ↦ (ENNReal.add_le_add_iff_right hη_top).mp ?_
    have hAs : A i * {s} ∈ posCompactSets m := mul_singleton_mem_posCompactSets (hAp i) s
    have hd_le : d ≤ ν (K * (A i * {s})) / m (A i) := by
      simpa only [measure_mul_singleton_eq m (A i) s] using hK_gt.le.trans (biInf_le _ hAs)
    have herr : ν ({(1 : G)} * folnerSymmBoundary K (A i * {s})) / m (A i) ≤ η :=
      (le_iSup (fun t : G ↦ ν ({(1 : G)} * folnerSymmBoundary K (A i * {t})) / m (A i)) s).trans
        (hi₀ i hi).le
    calc c + η = d := hcη
      _ ≤ ν (K * (A i * {s})) / m (A i) := hd_le
      _ ≤ (ν (A i * {s}) + ν (folnerSymmBoundary K (A i * {s}))) / m (A i) :=
          ENNReal.div_le_div_right ((measure_mono
            (mul_subset_union_folnerSymmBoundary K (A i * {s}))).trans (measure_union_le _ _)) _
      _ = ν (A i * {s}) / m (A i) +
            ν ({(1 : G)} * folnerSymmBoundary K (A i * {s})) / m (A i) := by
          rw [ENNReal.add_div, singleton_one, one_mul]
      _ ≤ ν (A i * {s}) / m (A i) + η := add_le_add_right herr _
  have hge : c ≤ lowerNetBeurlingDensity m ν A := by
    rw [lowerNetBeurlingDensity_def, netLiminf_def]
    exact (le_iInf fun j : {j : ι // i₀ ≤ j} ↦ htail j.1 j.2).trans
      (le_iSup (fun i : ι ↦ ⨅ j : {j : ι // i ≤ j}, (⨅ s : G, ν (A j.1 * {s})) / m (A j.1)) i₀)
  exact hc_gt.not_ge hge

/-- On a unimodular locally compact Hausdorff Borel group $G$, if $\nu$ is upper translation
bounded and $A$ is a strong Følner net, then
$L^-_\nu \le C^-_{\mathcal{A}} = \limsup_{i \in \iota} \frac{\inf_{s \in G} \nu(A_i s)}{m(A_i)}$. -/
theorem lowerLeptinDensity_le_netLimsup_iInf_div {G ι : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
    [Preorder ι] [IsDirected ι (· ≤ ·)] [Nonempty ι] (m : Measure G) [m.IsHaarMeasure]
    [m.IsMulRightInvariant] {ν : Measure G} (hν : IsUpperTranslationBounded ν) {A : ι → Set G}
    (hA : IsStrongFolnerNet m A) :
    lowerLeptinDensity m ν ≤ netLimsup (fun i ↦ (⨅ s : G, ν (A i * {s})) / m (A i)) :=
  (lowerLeptinDensity_le_lowerNetBeurlingDensity m hν hA).trans
    (lowerNetBeurlingDensity_le_netLimsup_iInf_div m ν A)

/-- On a unimodular topological Borel group $G$, along any ordinary Følner net $A$ and for any
measure $\nu$, $B^+_{\mathcal{A}} \le L^+_\nu$. -/
theorem IsFolnerNet.upperNetBeurlingDensity_le_upperLeptinDensity {G ι : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [Preorder ι]
    [IsDirected ι (· ≤ ·)] [Nonempty ι] {m : Measure G} [m.IsHaarMeasure] [m.IsMulRightInvariant]
    (ν : Measure G) {A : ι → Set G} (hA : IsFolnerNet m A) :
    upperNetBeurlingDensity m ν A ≤ upperLeptinDensity m ν := by
  have hAp := isFolnerNet_posCompact hA
  by_contra! hlt
  obtain ⟨d, hd_gt, hd_lt⟩ := exists_between hlt
  have hd_top : d ≠ ⊤ := (hd_lt.trans_le le_top).ne
  rw [upperLeptinDensity_def] at hd_gt; simp only [iInf_lt_iff, exists_prop] at hd_gt
  obtain ⟨K, hK, hK_lt⟩ := hd_gt
  have hlim_prod := isNetLimit_const_mul_one hd_top (hA.isNetLimit_measure_mul_div_one hK)
  have hsup_le : upperNetBeurlingDensity m ν A ≤ d := by
    rw [upperNetBeurlingDensity_eq_netLimsup_iSup_div, ← hlim_prod.netLimsup_eq]
    refine netLimsup_mono fun i ↦ iSup_le fun s ↦ ?_
    have hAs : A i * {s} ∈ posCompactSets m := mul_singleton_mem_posCompactSets (hAp i) s
    have hKA : K * A i ∈ posCompactSets m := mul_left_mem_posCompactSets hK (hAp i)
    have hdiv : ν (A i * {s}) / m (K * A i) ≤ d := by
      have hm_eq : m (K * (A i * {s})) = m (K * A i) := by
        rw [← mul_assoc, measure_mul_singleton_eq m (K * A i) s]
      simpa only [hm_eq] using (le_biSup (fun B ↦ ν B / m (K * B)) hAs).trans hK_lt.le
    have hmul : ν (A i * {s}) ≤ d * m (K * A i) :=
      (ENNReal.div_le_iff_le_mul (Or.inl hKA.2.ne') (Or.inl hKA.1.measure_lt_top.ne)).mp hdiv
    exact (ENNReal.div_le_div_right hmul (m (A i))).trans_eq
      (by simp only [div_eq_mul_inv, mul_assoc])
  exact hd_lt.not_ge hsup_le

/-- On a unimodular topological Borel group $G$, along any ordinary Følner net $A$ and for any
measure $\nu$,
$C^+_{\mathcal{A}} = \liminf_{i \in \iota} \frac{\sup_{s \in G} \nu(A_i s)}{m(A_i)} \le L^+_\nu$. -/
theorem IsFolnerNet.netLiminf_iSup_div_le_upperLeptinDensity {G ι : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [Preorder ι]
    [IsDirected ι (· ≤ ·)] [Nonempty ι] {m : Measure G} [m.IsHaarMeasure] [m.IsMulRightInvariant]
    (ν : Measure G) {A : ι → Set G} (hA : IsFolnerNet m A) :
    netLiminf (fun i ↦ (⨆ s : G, ν (A i * {s})) / m (A i)) ≤ upperLeptinDensity m ν :=
  (netLiminf_iSup_div_le_upperNetBeurlingDensity m ν A).trans
    (hA.upperNetBeurlingDensity_le_upperLeptinDensity ν)

/-- Specialization of `IsFolnerNet.upperNetBeurlingDensity_le_upperLeptinDensity` to strong Følner
nets. -/
theorem IsStrongFolnerNet.upperNetBeurlingDensity_le_upperLeptinDensity {G ι : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [Preorder ι]
    [IsDirected ι (· ≤ ·)] [Nonempty ι] {m : Measure G} [m.IsHaarMeasure] [m.IsMulRightInvariant]
    (ν : Measure G) {A : ι → Set G} (hA : IsStrongFolnerNet m A) :
    upperNetBeurlingDensity m ν A ≤ upperLeptinDensity m ν :=
  hA.isFolnerNet.upperNetBeurlingDensity_le_upperLeptinDensity ν

end AsymptoticLeptinBounds

/-! ### 3. Ordinary Følner-net upper identities and local-finiteness bounds -/

section OrdinaryFolnerNetUpperIdentities

variable {G ι : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [Preorder ι] [IsDirected ι (· ≤ ·)] [Nonempty ι]

/-- On a unimodular locally compact Hausdorff Borel group $G$, for any locally finite outer-regular
measure $\nu$ and any ordinary Følner net $A$, $B^+_{\mathcal{A}} = B^+_\nu$. -/
theorem IsFolnerNet.upperNetBeurlingDensity_eq_upperBeurlingDensity {m : Measure G}
    [m.IsHaarMeasure] [m.IsMulRightInvariant] (ν : Measure G) [IsFiniteMeasureOnCompacts ν]
    [ν.OuterRegular] {A : ι → Set G} (hA : IsFolnerNet m A) :
    upperNetBeurlingDensity m ν A = upperBeurlingDensity m ν :=
  le_antisymm ((hA.upperNetBeurlingDensity_le_upperLeptinDensity ν).trans
    (upperLeptinDensity_le_upperBeurlingDensity m ν))
    (upperBeurlingDensity_le_upperNetBeurlingDensity m ν (isFolnerNet_posCompact hA))

/-- On a unimodular locally compact Hausdorff Borel group $G$, for any locally finite outer-regular
measure $\nu$ and any ordinary Følner net $A$, $B^+_{\mathcal{A}} = L^+_\nu$. -/
theorem IsFolnerNet.upperNetBeurlingDensity_eq_upperLeptinDensity {m : Measure G}
    [m.IsHaarMeasure] [m.IsMulRightInvariant] (ν : Measure G) [IsFiniteMeasureOnCompacts ν]
    [ν.OuterRegular] {A : ι → Set G} (hA : IsFolnerNet m A) :
    upperNetBeurlingDensity m ν A = upperLeptinDensity m ν :=
  le_antisymm (hA.upperNetBeurlingDensity_le_upperLeptinDensity ν)
    ((upperLeptinDensity_le_upperBeurlingDensity m ν).trans
      (upperBeurlingDensity_le_upperNetBeurlingDensity m ν (isFolnerNet_posCompact hA)))

/-- Along any ordinary Følner net $A$ for a locally finite outer-regular measure $\nu$ on a
unimodular locally compact group, $\frac{\sup_{s \in G} \nu(A_i s)}{m(A_i)}$ converges to
$B^+_{\mathcal{A}}$. -/
theorem IsFolnerNet.isNetLimit_iSup_div_upperNetBeurlingDensity {m : Measure G}
    [m.IsHaarMeasure] [m.IsMulRightInvariant] (ν : Measure G) [IsFiniteMeasureOnCompacts ν]
    [ν.OuterRegular] {A : ι → Set G} (hA : IsFolnerNet m A) :
    IsNetLimit (fun i ↦ (⨆ s : G, ν (A i * {s})) / m (A i))
      (upperNetBeurlingDensity m ν A) := by
  rw [isNetLimit_iff_netLiminf_eq_and_netLimsup_eq]
  refine ⟨le_antisymm (netLiminf_iSup_div_le_upperNetBeurlingDensity m ν A) ?_,
    (upperNetBeurlingDensity_def m ν A).symm⟩
  rw [hA.upperNetBeurlingDensity_eq_upperBeurlingDensity ν]
  exact upperBeurlingDensity_le_netLiminf_iSup_div m ν (isFolnerNet_posCompact hA)

/-- Along any ordinary Følner net $A$ for a locally finite outer-regular measure $\nu$ on a
unimodular locally compact group, $\frac{\sup_{s \in G} \nu(A_i s)}{m(A_i)}$ converges to
$B^+_\nu$. -/
theorem IsFolnerNet.isNetLimit_iSup_div_upperBeurlingDensity {m : Measure G} [m.IsHaarMeasure]
    [m.IsMulRightInvariant] (ν : Measure G) [IsFiniteMeasureOnCompacts ν] [ν.OuterRegular]
    {A : ι → Set G} (hA : IsFolnerNet m A) :
    IsNetLimit (fun i ↦ (⨆ s : G, ν (A i * {s})) / m (A i)) (upperBeurlingDensity m ν) := by
  rw [← hA.upperNetBeurlingDensity_eq_upperBeurlingDensity ν]
  exact hA.isNetLimit_iSup_div_upperNetBeurlingDensity ν

/-- Along any ordinary Følner net $A$ for a locally finite outer-regular measure $\nu$ on a
unimodular locally compact group, $\frac{\sup_{s \in G} \nu(A_i s)}{m(A_i)}$ converges to
$L^+_\nu$. -/
theorem IsFolnerNet.isNetLimit_iSup_div_upperLeptinDensity {m : Measure G} [m.IsHaarMeasure]
    [m.IsMulRightInvariant] (ν : Measure G) [IsFiniteMeasureOnCompacts ν] [ν.OuterRegular]
    {A : ι → Set G} (hA : IsFolnerNet m A) :
    IsNetLimit (fun i ↦ (⨆ s : G, ν (A i * {s})) / m (A i)) (upperLeptinDensity m ν) := by
  rw [← hA.upperNetBeurlingDensity_eq_upperLeptinDensity ν]
  exact hA.isNetLimit_iSup_div_upperNetBeurlingDensity ν

/-- Upper density equalities and net limit along any ordinary Følner net for a locally finite
outer-regular measure $\nu$ (without upper translation boundedness or the strong Følner
property): $B^+_{\mathcal{A}} = B^+_\nu = L^+_\nu$ and
$\lim_{i \in \iota} \frac{\sup_{s \in G} \nu(A_i s)}{m(A_i)} = B^+_\nu$. -/
theorem IsFolnerNet.upper_density_identities {m : Measure G} [m.IsHaarMeasure]
    [m.IsMulRightInvariant] (ν : Measure G) [IsFiniteMeasureOnCompacts ν] [ν.OuterRegular]
    {A : ι → Set G} (hA : IsFolnerNet m A) :
    upperNetBeurlingDensity m ν A = upperBeurlingDensity m ν ∧
      upperBeurlingDensity m ν = upperLeptinDensity m ν ∧
      IsNetLimit (fun i ↦ (⨆ s : G, ν (A i * {s})) / m (A i)) (upperBeurlingDensity m ν) :=
  ⟨hA.upperNetBeurlingDensity_eq_upperBeurlingDensity ν,
    (hA.upperNetBeurlingDensity_eq_upperBeurlingDensity ν).symm.trans
      (hA.upperNetBeurlingDensity_eq_upperLeptinDensity ν),
    hA.isNetLimit_iSup_div_upperBeurlingDensity ν⟩

/-- Independence of `upperNetBeurlingDensity` from the choice of ordinary Følner net for any
locally finite outer-regular measure $\nu$. -/
theorem upperNetBeurlingDensity_eq_of_isFolnerNet {ι' : Type*} [Preorder ι']
    [IsDirected ι' (· ≤ ·)] [Nonempty ι'] {m : Measure G} [m.IsHaarMeasure]
    [m.IsMulRightInvariant] (ν : Measure G) [IsFiniteMeasureOnCompacts ν] [ν.OuterRegular]
    {A : ι → Set G} {A' : ι' → Set G} (hA : IsFolnerNet m A) (hA' : IsFolnerNet m A') :
    upperNetBeurlingDensity m ν A = upperNetBeurlingDensity m ν A' :=
  (hA.upperNetBeurlingDensity_eq_upperBeurlingDensity ν).trans
    (hA'.upperNetBeurlingDensity_eq_upperBeurlingDensity ν).symm

/-- Assuming only local finiteness and outer regularity of $\nu$ on an amenable unimodular locally
compact group $G$, every net $A : \iota \to \mathrm{Set}\,G$ in $\mathcal{K}_p(m)$ satisfies
$B^-_{\mathcal{A}} \le B^-_\nu = L^-_\nu \le L^+_\nu = B^+_\nu \le B^+_{\mathcal{A}}$. -/
theorem net_beurling_leptin_bounds_of_amenable [Amenable G] (m : Measure G) [m.IsHaarMeasure]
    [m.IsMulRightInvariant] (ν : Measure G) [IsFiniteMeasureOnCompacts ν] [ν.OuterRegular]
    {A : ι → Set G} (hA : ∀ i, A i ∈ posCompactSets m) :
    lowerNetBeurlingDensity m ν A ≤ lowerBeurlingDensity m ν ∧
      lowerBeurlingDensity m ν = lowerLeptinDensity m ν ∧
      lowerLeptinDensity m ν ≤ upperLeptinDensity m ν ∧
      upperLeptinDensity m ν = upperBeurlingDensity m ν ∧
      upperBeurlingDensity m ν ≤ upperNetBeurlingDensity m ν A :=
  ⟨lowerNetBeurlingDensity_le_lowerBeurlingDensity ν hA,
    lowerBeurlingDensity_eq_lowerLeptinDensity_of_amenable m ν,
    lowerLeptinDensity_le_upperLeptinDensity_of_amenable m ν,
    upperLeptinDensity_eq_upperBeurlingDensity_of_amenable m ν,
    upperBeurlingDensity_le_upperNetBeurlingDensity m ν hA⟩

end OrdinaryFolnerNetUpperIdentities

/-! ### 4. Strong Følner-net equalities, limits, and full density chain -/

section StrongFolnerNetChain

variable {G ι : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [Preorder ι] [IsDirected ι (· ≤ ·)] [Nonempty ι]

/-- On a unimodular locally compact Hausdorff Borel group $G$, if $\nu$ is an outer-regular upper
translation bounded measure and $A$ is a strong Følner net, then $B^-_{\mathcal{A}} = B^-_\nu$. -/
theorem lowerNetBeurlingDensity_eq_lowerBeurlingDensity (m : Measure G) [m.IsHaarMeasure]
    [m.IsMulRightInvariant] {ν : Measure G} [ν.OuterRegular] (hν : IsUpperTranslationBounded ν)
    {A : ι → Set G} (hA : IsStrongFolnerNet m A) :
    lowerNetBeurlingDensity m ν A = lowerBeurlingDensity m ν := by
  have : IsFiniteMeasureOnCompacts ν := hν.isFiniteMeasureOnCompacts
  exact le_antisymm (lowerNetBeurlingDensity_le_lowerBeurlingDensity ν
      (isStrongFolnerNet_posCompact hA))
    ((lowerBeurlingDensity_le_lowerLeptinDensity m ν).trans
      (lowerLeptinDensity_le_lowerNetBeurlingDensity m hν hA))

/-- On a unimodular locally compact Hausdorff Borel group $G$, if $\nu$ is an outer-regular upper
translation bounded measure and $A$ is a strong Følner net, then $B^-_{\mathcal{A}} = L^-_\nu$. -/
theorem lowerNetBeurlingDensity_eq_lowerLeptinDensity (m : Measure G) [m.IsHaarMeasure]
    [m.IsMulRightInvariant] {ν : Measure G} [ν.OuterRegular] (hν : IsUpperTranslationBounded ν)
    {A : ι → Set G} (hA : IsStrongFolnerNet m A) :
    lowerNetBeurlingDensity m ν A = lowerLeptinDensity m ν := by
  have : IsFiniteMeasureOnCompacts ν := hν.isFiniteMeasureOnCompacts
  exact le_antisymm ((lowerNetBeurlingDensity_le_lowerBeurlingDensity ν
      (isStrongFolnerNet_posCompact hA)).trans (lowerBeurlingDensity_le_lowerLeptinDensity m ν))
    (lowerLeptinDensity_le_lowerNetBeurlingDensity m hν hA)

/-- Along any strong Følner net $A$ for an outer-regular upper translation bounded measure $\nu$,
$\frac{\inf_{s \in G} \nu(A_i s)}{m(A_i)}$ converges to $B^-_{\mathcal{A}}$. -/
theorem isNetLimit_iInf_div_lowerNetBeurlingDensity (m : Measure G) [m.IsHaarMeasure]
    [m.IsMulRightInvariant] {ν : Measure G} [ν.OuterRegular] (hν : IsUpperTranslationBounded ν)
    {A : ι → Set G} (hA : IsStrongFolnerNet m A) :
    IsNetLimit (fun i ↦ (⨅ s : G, ν (A i * {s})) / m (A i))
      (lowerNetBeurlingDensity m ν A) := by
  rw [isNetLimit_iff_netLiminf_eq_and_netLimsup_eq]
  refine ⟨(lowerNetBeurlingDensity_def m ν A).symm,
    le_antisymm ?_ (lowerNetBeurlingDensity_le_netLimsup_iInf_div m ν A)⟩
  rw [lowerNetBeurlingDensity_eq_lowerBeurlingDensity m hν hA]
  exact netLimsup_iInf_div_le_lowerBeurlingDensity ν (isStrongFolnerNet_posCompact hA)

/-- Along any strong Følner net $A$ for an outer-regular upper translation bounded measure $\nu$,
$\frac{\inf_{s \in G} \nu(A_i s)}{m(A_i)}$ converges to $B^-_\nu$. -/
theorem isNetLimit_iInf_div_lowerBeurlingDensity (m : Measure G) [m.IsHaarMeasure]
    [m.IsMulRightInvariant] {ν : Measure G} [ν.OuterRegular] (hν : IsUpperTranslationBounded ν)
    {A : ι → Set G} (hA : IsStrongFolnerNet m A) :
    IsNetLimit (fun i ↦ (⨅ s : G, ν (A i * {s})) / m (A i)) (lowerBeurlingDensity m ν) := by
  rw [← lowerNetBeurlingDensity_eq_lowerBeurlingDensity m hν hA]
  exact isNetLimit_iInf_div_lowerNetBeurlingDensity m hν hA

/-- Along any strong Følner net $A$ for an outer-regular upper translation bounded measure $\nu$,
$\frac{\inf_{s \in G} \nu(A_i s)}{m(A_i)}$ converges to $L^-_\nu$. -/
theorem isNetLimit_iInf_div_lowerLeptinDensity (m : Measure G) [m.IsHaarMeasure]
    [m.IsMulRightInvariant] {ν : Measure G} [ν.OuterRegular] (hν : IsUpperTranslationBounded ν)
    {A : ι → Set G} (hA : IsStrongFolnerNet m A) :
    IsNetLimit (fun i ↦ (⨅ s : G, ν (A i * {s})) / m (A i)) (lowerLeptinDensity m ν) := by
  rw [← lowerNetBeurlingDensity_eq_lowerLeptinDensity m hν hA]
  exact isNetLimit_iInf_div_lowerNetBeurlingDensity m hν hA

/-- Along any strong Følner net $A$ for an outer-regular upper translation bounded measure $\nu$,
$\frac{\sup_{s \in G} \nu(A_i s)}{m(A_i)}$ converges to $B^+_{\mathcal{A}}$. -/
theorem isNetLimit_iSup_div_upperNetBeurlingDensity (m : Measure G) [m.IsHaarMeasure]
    [m.IsMulRightInvariant] {ν : Measure G} [ν.OuterRegular] (hν : IsUpperTranslationBounded ν)
    {A : ι → Set G} (hA : IsStrongFolnerNet m A) :
    IsNetLimit (fun i ↦ (⨆ s : G, ν (A i * {s})) / m (A i))
      (upperNetBeurlingDensity m ν A) := by
  have : IsFiniteMeasureOnCompacts ν := hν.isFiniteMeasureOnCompacts
  exact hA.isFolnerNet.isNetLimit_iSup_div_upperNetBeurlingDensity ν

/-- Along any strong Følner net $A$ for an outer-regular upper translation bounded measure $\nu$,
$\frac{\sup_{s \in G} \nu(A_i s)}{m(A_i)}$ converges to $B^+_\nu$. -/
theorem isNetLimit_iSup_div_upperBeurlingDensity (m : Measure G) [m.IsHaarMeasure]
    [m.IsMulRightInvariant] {ν : Measure G} [ν.OuterRegular] (hν : IsUpperTranslationBounded ν)
    {A : ι → Set G} (hA : IsStrongFolnerNet m A) :
    IsNetLimit (fun i ↦ (⨆ s : G, ν (A i * {s})) / m (A i)) (upperBeurlingDensity m ν) := by
  have : IsFiniteMeasureOnCompacts ν := hν.isFiniteMeasureOnCompacts
  exact hA.isFolnerNet.isNetLimit_iSup_div_upperBeurlingDensity ν

/-- Along any strong Følner net $A$ for an outer-regular upper translation bounded measure $\nu$,
$\frac{\sup_{s \in G} \nu(A_i s)}{m(A_i)}$ converges to $L^+_\nu$. -/
theorem isNetLimit_iSup_div_upperLeptinDensity (m : Measure G) [m.IsHaarMeasure]
    [m.IsMulRightInvariant] {ν : Measure G} [ν.OuterRegular] (hν : IsUpperTranslationBounded ν)
    {A : ι → Set G} (hA : IsStrongFolnerNet m A) :
    IsNetLimit (fun i ↦ (⨆ s : G, ν (A i * {s})) / m (A i)) (upperLeptinDensity m ν) := by
  have : IsFiniteMeasureOnCompacts ν := hν.isFiniteMeasureOnCompacts
  exact hA.isFolnerNet.isNetLimit_iSup_div_upperLeptinDensity ν

/-- Full chain of identities and inequalities for an outer-regular upper translation bounded
measure $\nu$ along any strong Følner net $A$ on a unimodular locally compact group:
$L^-_\nu = B^-_\nu = B^-_{\mathcal{A}} \le D^-_{\mathcal{A}} \le D^+_{\mathcal{A}} \le
B^+_{\mathcal{A}} = B^+_\nu = L^+_\nu < \infty$. -/
theorem strongFolnerNet_density_chain (m : Measure G) [m.IsHaarMeasure] [m.IsMulRightInvariant]
    {ν : Measure G} [ν.OuterRegular] (hν : IsUpperTranslationBounded ν) {A : ι → Set G}
    (hA : IsStrongFolnerNet m A) :
    lowerLeptinDensity m ν = lowerBeurlingDensity m ν ∧
      lowerBeurlingDensity m ν = lowerNetBeurlingDensity m ν A ∧
      lowerNetBeurlingDensity m ν A ≤ lowerNetDensity m ν A ∧
      lowerNetDensity m ν A ≤ upperNetDensity m ν A ∧
      upperNetDensity m ν A ≤ upperNetBeurlingDensity m ν A ∧
      upperNetBeurlingDensity m ν A = upperBeurlingDensity m ν ∧
      upperBeurlingDensity m ν = upperLeptinDensity m ν ∧
      upperLeptinDensity m ν < ⊤ := by
  have : IsFiniteMeasureOnCompacts ν := hν.isFiniteMeasureOnCompacts
  have hlowB := lowerNetBeurlingDensity_eq_lowerBeurlingDensity m hν hA
  have hlowL := lowerNetBeurlingDensity_eq_lowerLeptinDensity m hν hA
  obtain ⟨hupB, hupL, -⟩ := hA.isFolnerNet.upper_density_identities ν
  exact ⟨hlowL.symm.trans hlowB, hlowB.symm,
    lowerNetBeurlingDensity_le_lowerNetDensity m ν A,
    lowerNetDensity_le_upperNetDensity m ν A,
    upperNetDensity_le_upperNetBeurlingDensity m ν A,
    hupB, hupL, (isUpperTranslationBounded_iff_upperLeptinDensity_lt_top m ν).mp hν⟩

/-- Independence of `lowerNetBeurlingDensity` from the choice of strong Følner net for any
outer-regular upper translation bounded measure $\nu$. -/
theorem lowerNetBeurlingDensity_eq_of_isStrongFolnerNet {ι' : Type*} [Preorder ι']
    [IsDirected ι' (· ≤ ·)] [Nonempty ι'] (m : Measure G) [m.IsHaarMeasure]
    [m.IsMulRightInvariant] {ν : Measure G} [ν.OuterRegular] (hν : IsUpperTranslationBounded ν)
    {A : ι → Set G} {A' : ι' → Set G} (hA : IsStrongFolnerNet m A)
    (hA' : IsStrongFolnerNet m A') :
    lowerNetBeurlingDensity m ν A = lowerNetBeurlingDensity m ν A' :=
  (lowerNetBeurlingDensity_eq_lowerBeurlingDensity m hν hA).trans
    (lowerNetBeurlingDensity_eq_lowerBeurlingDensity m hν hA').symm

/-- Independence of `upperNetBeurlingDensity` from the choice of strong Følner net for any
outer-regular upper translation bounded measure $\nu$. -/
theorem upperNetBeurlingDensity_eq_of_isStrongFolnerNet {ι' : Type*} [Preorder ι']
    [IsDirected ι' (· ≤ ·)] [Nonempty ι'] (m : Measure G) [m.IsHaarMeasure]
    [m.IsMulRightInvariant] {ν : Measure G} [ν.OuterRegular] (hν : IsUpperTranslationBounded ν)
    {A : ι → Set G} {A' : ι' → Set G} (hA : IsStrongFolnerNet m A)
    (hA' : IsStrongFolnerNet m A') :
    upperNetBeurlingDensity m ν A = upperNetBeurlingDensity m ν A' := by
  have : IsFiniteMeasureOnCompacts ν := hν.isFiniteMeasureOnCompacts
  exact upperNetBeurlingDensity_eq_of_isFolnerNet ν hA.isFolnerNet hA'.isFolnerNet

/-- If an outer-regular upper translation bounded measure $\nu$ has Leptin density $d$, then along
every strong Følner net $A$ it has net density $d$ and satisfies
$B^-_{\mathcal{A}} = d = B^+_{\mathcal{A}}$. -/
theorem HasLeptinDensity.hasNetDensity_of_isStrongFolnerNet {m : Measure G} [m.IsHaarMeasure]
    [m.IsMulRightInvariant] {ν : Measure G} [ν.OuterRegular] {d : ℝ≥0∞}
    (hd : HasLeptinDensity m ν d) (hν : IsUpperTranslationBounded ν) {A : ι → Set G}
    (hA : IsStrongFolnerNet m A) :
    HasNetDensity m ν A d ∧
      lowerNetBeurlingDensity m ν A = d ∧
      upperNetBeurlingDensity m ν A = d := by
  obtain ⟨hdL, hdU⟩ := hasLeptinDensity_iff.mp hd
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, -⟩ := strongFolnerNet_density_chain m hν hA
  have hlow : lowerNetBeurlingDensity m ν A = d := h2.symm.trans (h1.symm.trans hdL)
  have hup : upperNetBeurlingDensity m ν A = d := h6.trans (h7.trans hdU)
  refine ⟨hasNetDensity_iff.mpr ⟨le_antisymm ?_ (hlow ▸ h3), le_antisymm (hup ▸ h5) ?_⟩, hlow, hup⟩
  · exact h4.trans (h5.trans_eq hup)
  · exact (hlow ▸ h3).trans h4

/-- If an outer-regular upper translation bounded measure $\nu$ has Beurling density $d$, then
along every strong Følner net $A$ it has net density $d$ and satisfies
$B^-_{\mathcal{A}} = d = B^+_{\mathcal{A}}$. -/
theorem HasBeurlingDensity.hasNetDensity_of_isStrongFolnerNet {m : Measure G} [m.IsHaarMeasure]
    [m.IsMulRightInvariant] {ν : Measure G} [ν.OuterRegular] {d : ℝ≥0∞}
    (hd : HasBeurlingDensity m ν d) (hν : IsUpperTranslationBounded ν) {A : ι → Set G}
    (hA : IsStrongFolnerNet m A) :
    HasNetDensity m ν A d ∧
      lowerNetBeurlingDensity m ν A = d ∧
      upperNetBeurlingDensity m ν A = d := by
  have : Amenable G := hA.isFolnerNet.amenable
  have : IsFiniteMeasureOnCompacts ν := hν.isFiniteMeasureOnCompacts
  exact ((hasBeurlingDensity_iff_hasLeptinDensity_of_amenable m ν d).mp
    hd).hasNetDensity_of_isStrongFolnerNet hν hA

/-- Second-countable specialization of `strongFolnerNet_density_chain` requiring no explicit outer
regularity assumption on $\nu$. -/
theorem strongFolnerNet_density_chain_of_secondCountable [SecondCountableTopology G]
    (m : Measure G) [m.IsHaarMeasure] [m.IsMulRightInvariant] {ν : Measure G}
    (hν : IsUpperTranslationBounded ν) {A : ι → Set G} (hA : IsStrongFolnerNet m A) :
    lowerLeptinDensity m ν = lowerBeurlingDensity m ν ∧
      lowerBeurlingDensity m ν = lowerNetBeurlingDensity m ν A ∧
      lowerNetBeurlingDensity m ν A ≤ lowerNetDensity m ν A ∧
      lowerNetDensity m ν A ≤ upperNetDensity m ν A ∧
      upperNetDensity m ν A ≤ upperNetBeurlingDensity m ν A ∧
      upperNetBeurlingDensity m ν A = upperBeurlingDensity m ν ∧
      upperBeurlingDensity m ν = upperLeptinDensity m ν ∧
      upperLeptinDensity m ν < ⊤ := by
  have : IsFiniteMeasureOnCompacts ν := hν.isFiniteMeasureOnCompacts
  exact strongFolnerNet_density_chain m hν hA

/-- Point-measure specialization of `strongFolnerNet_density_chain` for any right weakly uniformly
discrete point set $\Lambda \subseteq G$, requiring neither second-countability nor an explicit
outer regularity hypothesis. -/
theorem strongFolnerNet_density_chain_pointMeasure (m : Measure G) [m.IsHaarMeasure]
    [m.IsMulRightInvariant] {Λ : Set G} (hΛ : IsRightWeaklyUniformlyDiscrete Λ)
    {A : ι → Set G} (hA : IsStrongFolnerNet m A) :
    lowerLeptinDensity m (pointMeasure Λ) = lowerBeurlingDensity m (pointMeasure Λ) ∧
      lowerBeurlingDensity m (pointMeasure Λ) = lowerNetBeurlingDensity m (pointMeasure Λ) A ∧
      lowerNetBeurlingDensity m (pointMeasure Λ) A ≤ lowerNetDensity m (pointMeasure Λ) A ∧
      lowerNetDensity m (pointMeasure Λ) A ≤ upperNetDensity m (pointMeasure Λ) A ∧
      upperNetDensity m (pointMeasure Λ) A ≤ upperNetBeurlingDensity m (pointMeasure Λ) A ∧
      upperNetBeurlingDensity m (pointMeasure Λ) A = upperBeurlingDensity m (pointMeasure Λ) ∧
      upperBeurlingDensity m (pointMeasure Λ) = upperLeptinDensity m (pointMeasure Λ) ∧
      upperLeptinDensity m (pointMeasure Λ) < ⊤ := by
  have : (pointMeasure Λ).OuterRegular := hΛ.isLocallyFiniteSet.outerRegular_pointMeasure
  exact strongFolnerNet_density_chain m (isUpperTranslationBounded_pointMeasure_iff.mpr hΛ) hA

end StrongFolnerNetChain

/-- Haar-measure benchmark on any unimodular topological Borel group: along any strong Følner net
$A$, the Haar measure $m$ has net density $1$ and net Beurling densities
$B^-_{\mathcal{A}} = 1 = B^+_{\mathcal{A}}$. -/
theorem hasNetDensity_self_one_of_isStrongFolnerNet {G ι : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [Preorder ι]
    [IsDirected ι (· ≤ ·)] [Nonempty ι] (m : Measure G) [m.IsHaarMeasure]
    [m.IsMulRightInvariant] {A : ι → Set G} (hA : IsStrongFolnerNet m A) :
    HasNetDensity m m A 1 ∧
      lowerNetBeurlingDensity m m A = 1 ∧
      upperNetBeurlingDensity m m A = 1 := by
  have hAp := isStrongFolnerNet_posCompact hA
  have hconst : IsNetLimit (fun _ : ι ↦ (1 : ℝ≥0∞)) 1 := by
    rw [isNetLimit_iff_tendsto]; exact tendsto_const_nhds
  have hdiv : (fun i ↦ m (A i) / m (A i)) = fun _ ↦ (1 : ℝ≥0∞) :=
    funext fun i ↦ ENNReal.div_self (hAp i).2.ne' (hAp i).1.measure_lt_top.ne
  have hinf : (fun i ↦ (⨅ s : G, m (A i * {s})) / m (A i)) = fun _ ↦ (1 : ℝ≥0∞) :=
    funext fun i ↦ by
      simp_rw [measure_mul_singleton_eq m (A i), ciInf_const]
      exact ENNReal.div_self (hAp i).2.ne' (hAp i).1.measure_lt_top.ne
  have hsup : (fun i ↦ (⨆ s : G, m (A i * {s})) / m (A i)) = fun _ ↦ (1 : ℝ≥0∞) :=
    funext fun i ↦ by
      simp_rw [measure_mul_singleton_eq m (A i), ciSup_const]
      exact ENNReal.div_self (hAp i).2.ne' (hAp i).1.measure_lt_top.ne
  refine ⟨hasNetDensity_iff_isNetLimit.mpr (hdiv ▸ hconst), ?_, ?_⟩
  · rw [lowerNetBeurlingDensity_def, hinf, hconst.netLiminf_eq]
  · rw [upperNetBeurlingDensity_def, hsup, hconst.netLimsup_eq]

end Papers.arxiv_2107_04760
