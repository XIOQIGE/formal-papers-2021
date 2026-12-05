module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Daniel McGinnis and Shira Zerbib, "Line transversals in families of connected sets in the plane",
arXiv:2103.05565 (2021-03-09), https://arxiv.org/abs/2103.05565. Original paper copyright (c) 2021
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Topology.FixedPoint.ColorfulKKM
public import Papers.arxiv_2103_05565.CircleArrangement
public import Papers.arxiv_2103_05565.Defs

import Papers.arxiv_2103_05565.CompactnessReduction

/-!
# Colorful Line-Piercing Theorem for Tight Triples and Section 1 Corollaries

Main theorem and monochromatic consequences for McGinnis and Zerbib, *Line transversals in families
of connected sets in the plane* (`arXiv:2103.05565`, 2021-03-09).

## Main declarations

- **Colorful KKM theorem**:
  `Papers.arxiv_2103_05565.colorful_kkm`.
- **Open-unit-disk and finite colorful theorems**:
  `Papers.arxiv_2103_05565.colorful_tight_triples_pierced_by_three_of_subset_openUnitDisk`,
  `Papers.arxiv_2103_05565.colorful_tight_triples_pierced_by_three_finite`.
- **Main colorful line-piercing theorem**:
  `Papers.arxiv_2103_05565.colorful_tight_triples_pierced_by_three`,
  `Papers.arxiv_2103_05565.colorful_tight_triples_linePiercingNumber_le_three`.
- **Monochromatic and quantitative corollaries**:
  `Papers.arxiv_2103_05565.tight_triples_pierced_by_three`,
  `Papers.arxiv_2103_05565.tight_triples_linePiercingNumber_le_three`,
  `Papers.arxiv_2103_05565.propertyT_three_pierced_by_three`,
  `Papers.arxiv_2103_05565.propertyT_three_linePiercingNumber_le_three`,
  `Papers.arxiv_2103_05565.exists_line_intersecting_one_third_nat_of_tight_triples`,
  `Papers.arxiv_2103_05565.exists_line_intersecting_one_third_of_tight_triples`,
  `Papers.arxiv_2103_05565.exists_line_intersecting_one_third_of_tight_triples_set`,
  `Papers.arxiv_2103_05565.exists_line_intersecting_one_third_nat_of_propertyT_three`,
  `Papers.arxiv_2103_05565.exists_line_intersecting_one_third_of_propertyT_three`,
  `Papers.arxiv_2103_05565.exists_line_intersecting_one_third_of_propertyT_three_set`.
- **Intended-domain non-vacuity check**:
  `Papers.arxiv_2103_05565.exists_nondegenerate_colorful_tight_triples`.

## Source correspondence

- Specification file: `main.tex` (`arXiv:2103.05565`, 2021-03-09).
- Abstract and Section 1 (``): `colorful_tight_triples_pierced_by_three`,
  `colorful_tight_triples_linePiercingNumber_le_three`, `tight_triples_pierced_by_three`,
  `tight_triples_linePiercingNumber_le_three`, `propertyT_three_pierced_by_three`,
  `propertyT_three_linePiercingNumber_le_three` (Eckhoff's 1993 question),
  `exists_line_intersecting_one_third_nat_of_tight_triples`,
  `exists_line_intersecting_one_third_of_tight_triples`,
  `exists_line_intersecting_one_third_of_tight_triples_set`,
  `exists_line_intersecting_one_third_nat_of_propertyT_three`,
  `exists_line_intersecting_one_third_of_propertyT_three`,
  `exists_line_intersecting_one_third_of_propertyT_three_set` (Holmsen's `1/3` improvement).
- Section 1 (``): `colorful_kkm` (Gale's colorful KKM theorem).
- Section 2 (proof of `` via compactness, unit-disk scaling, and Gale's colorful KKM
  theorem): `colorful_tight_triples_pierced_by_three_of_subset_openUnitDisk`,
  `colorful_tight_triples_pierced_by_three_finite`.

## Formalization notes

- See `Papers/arxiv_2103_05565/README.md` (`## Formalization Notes`): as documented in
  `Papers.arxiv_2103_05565.Defs`, the compiled source defines tight triples via
  $\mathrm{conv}(A \cup B) \cap \mathrm{conv}(A \cup C) \cap \mathrm{conv}(B \cap C) \neq
  \emptyset$ (`Papers.arxiv_2103_05565.IsTightTripleLiteral`). The theorems here use the
  intended symmetric definition `Papers.arxiv_2103_05565.IsTightTriple`
  ($\mathrm{conv}(B \cup C)$ in the third factor).
-/

public section

open Set

namespace Papers.arxiv_2103_05565

/-- **Gale's Colorful KKM Theorem** (Theorem 1.2 of the source paper, recalling
`gale_colorful_kkm_open_fin`): for open subsets $A^c_i$ of $\Delta^{n-1}$ covering every face
$\sigma$ by $\bigcup_{i \in \sigma} A^c_i$, there exists a permutation $\pi$ such that
$\bigcap_i A^{\pi(i)}_i \cap \Delta^{n-1}$ is nonempty. -/
theorem colorful_kkm {n : ℕ} [NeZero n] {A : Fin n → Fin n → Set (Fin n → ℝ)}
    (hopen : ∀ i j, IsOpen (((↑) : kkmSimplex (Fin n) → Fin n → ℝ) ⁻¹' A i j))
    (hcover : ∀ i (I : Set (Fin n)), simplicialFace (Fin n) I ⊆ ⋃ j ∈ I, A i j) :
    ∃ π : Equiv.Perm (Fin n), ((⋂ j, A (π j) j) ∩ kkmSimplex (Fin n)).Nonempty :=
  gale_colorful_kkm_open_fin hopen hcover

section TightTripleSymmetry

private lemma isTightTriple_of_pairwise_ne {E : Type*} [AddCommGroup E] [Module ℝ E]
    {F : Fin 6 → Set (Set E)}
    (htight : ∀ i₁ i₂ i₃ : Fin 6, i₁ < i₂ → i₂ < i₃ →
      ∀ A₁ ∈ F i₁, ∀ A₂ ∈ F i₂, ∀ A₃ ∈ F i₃, IsTightTriple A₁ A₂ A₃)
    {j₁ j₂ j₃ : Fin 6} (h12 : j₁ ≠ j₂) (h13 : j₁ ≠ j₃) (h23 : j₂ ≠ j₃)
    {A₁ A₂ A₃ : Set E} (hA₁ : A₁ ∈ F j₁) (hA₂ : A₂ ∈ F j₂) (hA₃ : A₃ ∈ F j₃) :
    IsTightTriple A₁ A₂ A₃ := by
  rcases lt_or_gt_of_ne h12 with h12_lt | h21_lt
  · rcases lt_or_gt_of_ne h23 with h23_lt | h32_lt
    · exact htight j₁ j₂ j₃ h12_lt h23_lt A₁ hA₁ A₂ hA₂ A₃ hA₃
    · rcases lt_or_gt_of_ne h13 with h13_lt | h31_lt
      · exact Convex.IsTightTriple.comm_right
          (htight j₁ j₃ j₂ h13_lt h32_lt A₁ hA₁ A₃ hA₃ A₂ hA₂)
      · exact Convex.IsTightTriple.comm_right
          (Convex.IsTightTriple.comm_left
            (htight j₃ j₁ j₂ h31_lt h12_lt A₃ hA₃ A₁ hA₁ A₂ hA₂))
  · rcases lt_or_gt_of_ne h13 with h13_lt | h31_lt
    · exact Convex.IsTightTriple.comm_left
        (htight j₂ j₁ j₃ h21_lt h13_lt A₂ hA₂ A₁ hA₁ A₃ hA₃)
    · rcases lt_or_gt_of_ne h23 with h23_lt | h32_lt
      · exact Convex.IsTightTriple.comm_left
          (Convex.IsTightTriple.comm_right
            (htight j₂ j₃ j₁ h23_lt h31_lt A₂ hA₂ A₃ hA₃ A₁ hA₁))
      · exact Convex.IsTightTriple.comm_left
          (Convex.IsTightTriple.comm_right
            (Convex.IsTightTriple.comm_left
              (htight j₃ j₂ j₁ h32_lt h21_lt A₃ hA₃ A₂ hA₂ A₁ hA₁)))

end TightTripleSymmetry

section ColorfulOpenUnitDisk

private noncomputable def chordLine (x : Fin 6 → ℝ) (k : Fin 3) :
    AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) :=
  let u := circlePt (cumSum x k.1)
  let v := circlePt (cumSum x (k.1 + 3))
  if u ≠ v then affineSpan ℝ ({u, v} : Set (EuclideanSpace ℝ (Fin 2)))
  else affineSpan ℝ ({0, u} : Set (EuclideanSpace ℝ (Fin 2)))

private lemma isAffineLine_chordLine (x : Fin 6 → ℝ) (k : Fin 3) :
    IsAffineLine (chordLine x k) := by
  dsimp only [chordLine]
  split_ifs with hne
  · exact isAffineLine_affineSpan_pair hne
  · have h0u : (0 : EuclideanSpace ℝ (Fin 2)) ≠ circlePt (cumSum x k.1) := by
      intro h0
      have hn := congrArg norm h0
      rw [norm_zero, norm_circlePt] at hn
      exact zero_ne_one hn
    exact isAffineLine_affineSpan_pair h0u

private lemma circlePt_zero_mem_chordLine_zero (x : Fin 6 → ℝ) :
    circlePt 0 ∈ chordLine x 0 := by
  dsimp only [chordLine]
  have hu : circlePt (cumSum x (0 : Fin 3).1) = circlePt 0 := by
    simp [cumSum_zero]
  rw [hu]
  split_ifs
  · exact left_mem_affineSpan_pair ℝ (circlePt 0) _
  · exact right_mem_affineSpan_pair ℝ 0 (circlePt 0)

private lemma disjoint_chordSegment_of_disjoint_chordLine {x : Fin 6 → ℝ}
    (hx : x ∈ kkmSimplex (Fin 6)) {S : Set (EuclideanSpace ℝ (Fin 2))}
    (hS_sub : S ⊆ openUnitDisk)
    (hS_disj : ∀ k : Fin 3, Disjoint S (chordLine x k : Set (EuclideanSpace ℝ (Fin 2))))
    (m : Fin 6) : Disjoint S (chordSegment (m := 3) x m) := by
  have hseg3 : ∀ k : Fin 3,
      Disjoint S (segment ℝ (circlePt (cumSum x k.1)) (circlePt (cumSum x (k.1 + 3)))) := by
    intro k
    by_cases hne : circlePt (cumSum x k.1) ≠ circlePt (cumSum x (k.1 + 3))
    · have hL : chordLine x k =
          affineSpan ℝ ({circlePt (cumSum x k.1), circlePt (cumSum x (k.1 + 3))} :
            Set (EuclideanSpace ℝ (Fin 2))) := by
        simp [chordLine, hne]
      have hsub_seg :
          segment ℝ (circlePt (cumSum x k.1)) (circlePt (cumSum x (k.1 + 3))) ⊆
            (chordLine x k : Set (EuclideanSpace ℝ (Fin 2))) := by
        rw [hL, ← convexHull_pair]
        exact convexHull_min
          (Set.pair_subset (left_mem_affineSpan_pair ℝ _ _) (right_mem_affineSpan_pair ℝ _ _))
          (AffineSubspace.convex _)
      exact (hS_disj k).mono_right hsub_seg
    · push Not at hne
      rw [hne, segment_same, Set.disjoint_singleton_right]
      intro hzS
      have hnorm_lt : ‖circlePt (cumSum x (k.1 + 3))‖ < 1 := mem_openUnitDisk_iff.mp (hS_sub hzS)
      rw [norm_circlePt] at hnorm_lt
      exact lt_irrefl 1 hnorm_lt
  rcases lt_or_ge m.1 3 with hm | hm
  · let k : Fin 3 := ⟨m.1, hm⟩
    rw [chordSegment_def]
    exact hseg3 k
  · let k : Fin 3 := ⟨m.1 - 3, by omega⟩
    have hm1 : m.1 = k.1 + 3 := by dsimp [k]; omega
    have h6 : k.1 + 3 + 3 = k.1 + 6 := by omega
    rw [chordSegment_def, hm1, h6, cumSum_add_self_of_mem hx, circlePt_add_one, segment_symm]
    exact hseg3 k

/-- **Open-Unit-Disk Colorful Line-Piercing Theorem**: given six families of compact connected sets
contained in the open unit disk `openUnitDisk` such that every triple drawn from three strictly
ordered families forms a tight triple, at least one family is pierced by `3` affine lines with one
line passing through `circlePt 0`. -/
theorem colorful_tight_triples_pierced_by_three_of_subset_openUnitDisk
    (F : Fin 6 → Set (Set (EuclideanSpace ℝ (Fin 2))))
    (hsub : ∀ j, ∀ S ∈ F j, S ⊆ openUnitDisk)
    (hcomp : ∀ j, ∀ S ∈ F j, IsCompact S)
    (hconn : ∀ j, ∀ S ∈ F j, IsConnected S)
    (htight : ∀ i₁ i₂ i₃ : Fin 6, i₁ < i₂ → i₂ < i₃ →
      ∀ A₁ ∈ F i₁, ∀ A₂ ∈ F i₂, ∀ A₃ ∈ F i₃, IsTightTriple A₁ A₂ A₃) :
    ∃ j : Fin 6, IsPiercedByLinesThrough 3 (circlePt 0) (F j) := by
  by_contra hnot
  push Not at hnot
  let A : Fin 6 → Fin 6 → Set (Fin 6 → ℝ) := fun c i ↦
    {x | ∃ S ∈ F c, S ⊆ circleRegion (m := 3) x i}
  have hopen : ∀ c i, IsOpen (((↑) : kkmSimplex (Fin 6) → Fin 6 → ℝ) ⁻¹' A c i) := by
    intro c i
    have heq : ((↑) : kkmSimplex (Fin 6) → Fin 6 → ℝ) ⁻¹' A c i =
        ⋃ S ∈ F c, {x : kkmSimplex (Fin 6) | S ⊆ circleRegion (m := 3) x.1 i} := by
      ext x
      simp [A]
    rw [heq]
    exact isOpen_biUnion fun S hS ↦
      isOpen_circleRegion_cover (m := 3) (hcomp c S hS) (hsub c S hS) i
  have hcover : ∀ c (I : Set (Fin 6)), simplicialFace (Fin 6) I ⊆ ⋃ i ∈ I, A c i := by
    intro c I x hx
    have hx_simp : x ∈ kkmSimplex (Fin 6) := simplicialFace_subset_kkmSimplex (Fin 6) I hx
    have hnc := hnot c
    rw [isPiercedByLinesThrough_iff] at hnc
    push Not at hnc
    obtain ⟨S, hSF, hS_disj⟩ := hnc (chordLine x) (isAffineLine_chordLine x)
      ⟨0, circlePt_zero_mem_chordLine_zero x⟩
    have hS_disj' : ∀ k : Fin 3, Disjoint S (chordLine x k : Set (EuclideanSpace ℝ (Fin 2))) :=
      fun k ↦ Set.disjoint_iff_inter_eq_empty.mpr (hS_disj k)
    obtain ⟨i, hxi_pos, hS_reg⟩ := mem_circleRegion_of_isConnected_disjoint_chords (m := 3)
      (by decide) hx_simp (hconn c S hSF) (hsub c S hSF)
      (disjoint_chordSegment_of_disjoint_chordLine hx_simp (hsub c S hSF) hS_disj')
    have hiI : i ∈ I := by
      by_contra hi_not
      have hxi_zero : x i = 0 := (mem_simplicialFace_iff.mp hx).2.2 i hi_not
      linarith
    exact Set.mem_iUnion₂.mpr ⟨i, hiI, S, hSF, hS_reg⟩
  obtain ⟨π, p, hp_inter, hp_simp⟩ := gale_colorful_kkm_open_fin hopen hcover
  have hS_ex : ∀ i : Fin 6, ∃ S ∈ F (π i), S ⊆ circleRegion (m := 3) p i :=
    fun i ↦ Set.mem_iInter.mp hp_inter i
  choose S hS_mem hS_sub using hS_ex
  have hp_pos : ∀ i : Fin 6, 0 < p i := by
    intro i
    obtain ⟨z, hzS⟩ := (hconn (π i) (S i) (hS_mem i)).nonempty
    have hz_reg : z ∈ circleRegion (m := 3) p i := hS_sub i hzS
    have hpi_ne : p i ≠ 0 := fun h0 ↦ by
      rw [circleRegion_eq_empty_of_zero hp_simp h0] at hz_reg
      exact hz_reg
    exact lt_of_le_of_ne ((mem_kkmSimplex_iff.mp hp_simp).1 i) hpi_ne.symm
  have hnot_both := not_both_tight_of_circleRegion_six hp_simp hp_pos hS_sub
  have heven : IsTightTriple (S 0) (S 2) (S 4) :=
    isTightTriple_of_pairwise_ne htight
      (π.injective.ne (by decide)) (π.injective.ne (by decide)) (π.injective.ne (by decide))
      (hS_mem 0) (hS_mem 2) (hS_mem 4)
  have hodd : IsTightTriple (S 1) (S 3) (S 5) :=
    isTightTriple_of_pairwise_ne htight
      (π.injective.ne (by decide)) (π.injective.ne (by decide)) (π.injective.ne (by decide))
      (hS_mem 1) (hS_mem 3) (hS_mem 5)
  rw [isTightTriple_iff, Set.nonempty_iff_ne_empty] at heven hodd
  rcases hnot_both with h0 | h1
  · exact absurd h0 heven
  · exact absurd h1 hodd

end ColorfulOpenUnitDisk

section MainTheorem

/-- **Finite Colorful Line-Piercing Theorem**: given six finite families of compact connected sets
in $\mathbb{R}^2$ such that every triple drawn from three strictly ordered families forms a tight
triple, at least one family is pierced by `3` affine lines. -/
theorem colorful_tight_triples_pierced_by_three_finite
    (F : Fin 6 → Set (Set (EuclideanSpace ℝ (Fin 2))))
    (hfin : ∀ j, (F j).Finite)
    (hcomp : ∀ j, ∀ S ∈ F j, IsCompact S)
    (hconn : ∀ j, ∀ S ∈ F j, IsConnected S)
    (htight : ∀ i₁ i₂ i₃ : Fin 6, i₁ < i₂ → i₂ < i₃ →
      ∀ A₁ ∈ F i₁, ∀ A₂ ∈ F i₂, ∀ A₃ ∈ F i₃, IsTightTriple A₁ A₂ A₃) :
    ∃ j : Fin 6, IsPiercedByLines 3 (F j) := by
  let U : Set (EuclideanSpace ℝ (Fin 2)) := ⋃ j : Fin 6, ⋃ S ∈ F j, S
  have hU_comp : IsCompact U :=
    isCompact_iUnion fun j ↦ (hfin j).isCompact_biUnion fun S hS ↦ hcomp j S hS
  obtain ⟨R, hR⟩ := hU_comp.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin 2))
  let R' : ℝ := max R 0
  have hR'_nn : 0 ≤ R' := le_max_right R 0
  have hR'_bound : ∀ j, ∀ S ∈ F j, ∀ z ∈ S, ‖z‖ ≤ R' := by
    intro j S hS z hz
    have hzU : z ∈ U := Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion₂.mpr ⟨S, hS, hz⟩⟩
    have hz_ball : z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R := hR hzU
    rw [Metric.mem_closedBall, dist_zero_right] at hz_ball
    exact hz_ball.trans (le_max_left R 0)
  let c : ℝ := (R' + 1)⁻¹
  have hc_pos : 0 < c := by positivity
  let e : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun z ↦ c • z
      invFun := fun z ↦ c⁻¹ • z
      left_inv := fun z ↦ by simp [hc_pos.ne']
      right_inv := fun z ↦ by simp [hc_pos.ne']
      linear :=
        { toFun := fun z ↦ c • z
          map_add' := fun x y ↦ smul_add c x y
          map_smul' := fun r x ↦ smul_comm c r x
          invFun := fun z ↦ c⁻¹ • z
          left_inv := fun z ↦ by simp [hc_pos.ne']
          right_inv := fun z ↦ by simp [hc_pos.ne'] }
      map_vadd' := fun v p ↦ by simp [vadd_eq_add, smul_add] }
  let F' : Fin 6 → Set (Set (EuclideanSpace ℝ (Fin 2))) :=
    fun j ↦ (fun S : Set (EuclideanSpace ℝ (Fin 2)) ↦ (e : _ → _) '' S) '' F j
  have hsub' : ∀ j, ∀ T ∈ F' j, T ⊆ openUnitDisk := by
    rintro j T ⟨S, hS, rfl⟩ w ⟨z, hz, rfl⟩
    rw [mem_openUnitDisk_iff]
    have hnorm_z : ‖z‖ ≤ R' := hR'_bound j S hS z hz
    have hez : e z = c • z := rfl
    rw [hez, norm_smul, Real.norm_of_nonneg hc_pos.le]
    calc
      c * ‖z‖ ≤ c * R' := mul_le_mul_of_nonneg_left hnorm_z hc_pos.le
      _ < c * (R' + 1) := mul_lt_mul_of_pos_left (lt_add_one R') hc_pos
      _ = 1 := inv_mul_cancel₀ (by positivity)
  have hcomp' : ∀ j, ∀ T ∈ F' j, IsCompact T := by
    rintro j T ⟨S, hS, rfl⟩
    exact (hcomp j S hS).image (continuous_const.smul continuous_id)
  have hconn' : ∀ j, ∀ T ∈ F' j, IsConnected T := by
    rintro j T ⟨S, hS, rfl⟩
    exact (hconn j S hS).image (e : _ → _) (continuous_const.smul continuous_id).continuousOn
  have htight' : ∀ i₁ i₂ i₃ : Fin 6, i₁ < i₂ → i₂ < i₃ →
      ∀ A₁ ∈ F' i₁, ∀ A₂ ∈ F' i₂, ∀ A₃ ∈ F' i₃, IsTightTriple A₁ A₂ A₃ := by
    rintro i₁ i₂ i₃ hi₁₂ hi₂₃ _ ⟨A₁, hA₁, rfl⟩ _ ⟨A₂, hA₂, rfl⟩ _ ⟨A₃, hA₃, rfl⟩
    exact (isTightTriple_image_iff e A₁ A₂ A₃).mpr
      (htight i₁ i₂ i₃ hi₁₂ hi₂₃ A₁ hA₁ A₂ hA₂ A₃ hA₃)
  obtain ⟨j, hj⟩ :=
    colorful_tight_triples_pierced_by_three_of_subset_openUnitDisk F' hsub' hcomp' hconn' htight'
  refine ⟨j, (isPiercedByLines_image_iff e 3 (F j)).mp ?_⟩
  exact isPiercedByLines_of_isPiercedByLinesThrough hj

/-- **Colorful Line-Piercing Theorem for Tight Triples**: given six families of compact connected
sets in $\mathbb{R}^2$ such that every triple drawn from three strictly ordered families forms a
tight triple, at least one family is pierced by `3` affine lines. -/
theorem colorful_tight_triples_pierced_by_three
    (F : Fin 6 → Set (Set (EuclideanSpace ℝ (Fin 2))))
    (hcomp : ∀ j, ∀ S ∈ F j, IsCompact S)
    (hconn : ∀ j, ∀ S ∈ F j, IsConnected S)
    (htight : ∀ i₁ i₂ i₃ : Fin 6, i₁ < i₂ → i₂ < i₃ →
      ∀ A₁ ∈ F i₁, ∀ A₂ ∈ F i₂, ∀ A₃ ∈ F i₃, IsTightTriple A₁ A₂ A₃) :
    ∃ j : Fin 6, IsPiercedByLines 3 (F j) := by
  by_contra hnot
  push Not at hnot
  have hfin_not : ∀ j : Fin 6,
      ∃ G : Finset (Set (EuclideanSpace ℝ (Fin 2))),
        (G : Set (Set (EuclideanSpace ℝ (Fin 2)))) ⊆ F j ∧
          ¬ IsPiercedByLines 3 (G : Set (Set (EuclideanSpace ℝ (Fin 2)))) := by
    intro j
    by_contra hG
    push Not at hG
    exact hnot j (isPiercedByLines_of_forall_finset (hcomp j) hG)
  choose G hGsub hGnot using hfin_not
  obtain ⟨j, hj⟩ := colorful_tight_triples_pierced_by_three_finite
    (fun j ↦ (G j : Set (Set (EuclideanSpace ℝ (Fin 2)))))
    (fun j ↦ (G j).finite_toSet)
    (fun j S hS ↦ hcomp j S (hGsub j hS))
    (fun j S hS ↦ hconn j S (hGsub j hS))
    (fun i₁ i₂ i₃ hi₁₂ hi₂₃ A₁ hA₁ A₂ hA₂ A₃ hA₃ ↦
      htight i₁ i₂ i₃ hi₁₂ hi₂₃ A₁ (hGsub i₁ hA₁) A₂ (hGsub i₂ hA₂) A₃ (hGsub i₃ hA₃))
  exact hGnot j hj

/-- **Colorful Line-Piercing Number Theorem (Theorem 1.1)**: given six families
`F 0, ..., F 5` of compact connected sets in $\mathbb{R}^2$ such that every three sets
$A_1 \in \mathcal{F}_{i_1}$, $A_2 \in \mathcal{F}_{i_2}$, $A_3 \in \mathcal{F}_{i_3}$ with
$i_1 < i_2 < i_3$ form a tight triple, there exists `j : Fin 6` such that the line-piercing number
of `F j` is at most `3`. -/
theorem colorful_tight_triples_linePiercingNumber_le_three
    (F : Fin 6 → Set (Set (EuclideanSpace ℝ (Fin 2))))
    (hcomp : ∀ j, ∀ S ∈ F j, IsCompact S)
    (hconn : ∀ j, ∀ S ∈ F j, IsConnected S)
    (htight : ∀ i₁ i₂ i₃ : Fin 6, i₁ < i₂ → i₂ < i₃ →
      ∀ A₁ ∈ F i₁, ∀ A₂ ∈ F i₂, ∀ A₃ ∈ F i₃, IsTightTriple A₁ A₂ A₃) :
    ∃ j : Fin 6, linePiercingNumber (F j) ≤ 3 :=
  (colorful_tight_triples_pierced_by_three F hcomp hconn htight).imp fun _ ↦
    linePiercingNumber_le_of_isPiercedByLines

end MainTheorem

section Corollaries

/-- **Monochromatic Tight-Triples Line-Piercing Theorem**: every family of compact connected sets
in $\mathbb{R}^2$ in which every three members form a tight triple is pierced by `3` affine lines.
-/
theorem tight_triples_pierced_by_three
    (F : Set (Set (EuclideanSpace ℝ (Fin 2))))
    (hcomp : ∀ S ∈ F, IsCompact S)
    (hconn : ∀ S ∈ F, IsConnected S)
    (htight : ∀ A₁ ∈ F, ∀ A₂ ∈ F, ∀ A₃ ∈ F, IsTightTriple A₁ A₂ A₃) :
    IsPiercedByLines 3 F := by
  obtain ⟨_, hj⟩ := colorful_tight_triples_pierced_by_three (fun _ ↦ F)
    (fun _ ↦ hcomp) (fun _ ↦ hconn)
    (fun _ _ _ _ _ A₁ hA₁ A₂ hA₂ A₃ hA₃ ↦ htight A₁ hA₁ A₂ hA₂ A₃ hA₃)
  exact hj

/-- **Monochromatic Tight-Triples Line-Piercing Number Bound**: the line-piercing number of a
family of compact connected sets in $\mathbb{R}^2$ in which every three members form a tight triple
is at most `3`. -/
theorem tight_triples_linePiercingNumber_le_three
    (F : Set (Set (EuclideanSpace ℝ (Fin 2))))
    (hcomp : ∀ S ∈ F, IsCompact S)
    (hconn : ∀ S ∈ F, IsConnected S)
    (htight : ∀ A₁ ∈ F, ∀ A₂ ∈ F, ∀ A₃ ∈ F, IsTightTriple A₁ A₂ A₃) :
    linePiercingNumber F ≤ 3 :=
  linePiercingNumber_le_of_isPiercedByLines (tight_triples_pierced_by_three F hcomp hconn htight)

/-- **Affirmative Answer to Eckhoff's Question**: every family of compact connected sets in
$\mathbb{R}^2$ satisfying property $T(3)$ is pierced by `3` affine lines. -/
theorem propertyT_three_pierced_by_three
    (F : Set (Set (EuclideanSpace ℝ (Fin 2))))
    (hcomp : ∀ S ∈ F, IsCompact S)
    (hconn : ∀ S ∈ F, IsConnected S)
    (hT : HasPropertyT 3 F) :
    IsPiercedByLines 3 F := by
  classical
  refine tight_triples_pierced_by_three F hcomp hconn fun A₁ hA₁ A₂ hA₂ A₃ hA₃ ↦ ?_
  let G : Finset (Set (EuclideanSpace ℝ (Fin 2))) := {A₁, A₂, A₃}
  have hGsub : (G : Set (Set (EuclideanSpace ℝ (Fin 2)))) ⊆ F := by
    intro S hS
    simp only [G, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hS
    rcases hS with rfl | rfl | rfl <;> assumption
  have hGcard : G.card ≤ 3 :=
    (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans
      (Nat.succ_le_succ (Finset.card_singleton _).le)))
  have hGtr : HasLineTransversal (G : Set (Set (EuclideanSpace ℝ (Fin 2)))) :=
    (hasPropertyT_iff 3 F).mp hT G hGsub hGcard
  have hGeq : (G : Set (Set (EuclideanSpace ℝ (Fin 2)))) = {A₁, A₂, A₃} := by
    simp [G]
  rw [hGeq] at hGtr
  exact isTightTriple_of_hasLineTransversal hGtr

/-- **Affirmative Answer to Eckhoff's Question (Line-Piercing Number Form)**: every family of
compact connected sets in $\mathbb{R}^2$ with the $T(3)$ property has line-piercing number at most
`3`. -/
theorem propertyT_three_linePiercingNumber_le_three
    (F : Set (Set (EuclideanSpace ℝ (Fin 2))))
    (hcomp : ∀ S ∈ F, IsCompact S)
    (hconn : ∀ S ∈ F, IsConnected S)
    (hT : HasPropertyT 3 F) :
    linePiercingNumber F ≤ 3 :=
  linePiercingNumber_le_of_isPiercedByLines (propertyT_three_pierced_by_three F hcomp hconn hT)

/-- Integer-weighted version of Holmsen's `1/3` theorem for tight triples: for any finite family
`F` of compact connected planar sets in which every three members form a tight triple, there exists
an affine line intersecting at least `|F| / 3` members (in the form `F.card ≤ 3 * ...`). -/
theorem exists_line_intersecting_one_third_nat_of_tight_triples
    (F : Finset (Set (EuclideanSpace ℝ (Fin 2))))
    (hcomp : ∀ S ∈ F, IsCompact S)
    (hconn : ∀ S ∈ F, IsConnected S)
    (htight : ∀ A₁ ∈ F, ∀ A₂ ∈ F, ∀ A₃ ∈ F, IsTightTriple A₁ A₂ A₃) :
    ∃ L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)), IsAffineLine L ∧
      F.card ≤ 3 *
        (@Finset.filter _ (fun S ↦ (S ∩ (L : Set (EuclideanSpace ℝ (Fin 2)))).Nonempty)
          (Classical.decPred _) F).card := by
  classical
  have hpierce : IsPiercedByLines 3 (F : Set (Set (EuclideanSpace ℝ (Fin 2)))) :=
    tight_triples_pierced_by_three (F : Set _) (fun S hS ↦ hcomp S (Finset.mem_coe.mp hS))
      (fun S hS ↦ hconn S (Finset.mem_coe.mp hS))
      (fun A₁ hA₁ A₂ hA₂ A₃ hA₃ ↦ htight A₁ (Finset.mem_coe.mp hA₁)
        A₂ (Finset.mem_coe.mp hA₂) A₃ (Finset.mem_coe.mp hA₃))
  rw [isPiercedByLines_iff] at hpierce
  obtain ⟨L, hL, hcov⟩ := hpierce
  let c : Fin 3 → ℕ := fun i ↦
    (@Finset.filter _ (fun S ↦ (S ∩ (L i : Set (EuclideanSpace ℝ (Fin 2)))).Nonempty)
      (Classical.decPred _) F).card
  have hF_sub : F ⊆ Finset.univ.biUnion fun i : Fin 3 ↦
      @Finset.filter _ (fun S ↦ (S ∩ (L i : Set (EuclideanSpace ℝ (Fin 2)))).Nonempty)
        (Classical.decPred _) F := by
    intro S hS
    obtain ⟨i, hi⟩ := hcov S (Finset.mem_coe.mpr hS)
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_filter.mpr ⟨hS, hi⟩⟩
  have hcard_le : F.card ≤ c 0 + c 1 + c 2 := by
    calc
      F.card ≤ (Finset.univ.biUnion fun i : Fin 3 ↦
          @Finset.filter _ (fun S ↦ (S ∩ (L i : Set (EuclideanSpace ℝ (Fin 2)))).Nonempty)
            (Classical.decPred _) F).card := Finset.card_le_card hF_sub
      _ ≤ ∑ i : Fin 3, c i := Finset.card_biUnion_le
      _ = c 0 + c 1 + c 2 := by rw [Fin.sum_univ_three]
  have hex_i : ∃ i : Fin 3, F.card ≤ 3 * c i := by
    by_contra hlt
    push Not at hlt
    have h0 : 3 * c 0 < F.card := hlt 0
    have h1 : 3 * c 1 < F.card := hlt 1
    have h2 : 3 * c 2 < F.card := hlt 2
    omega
  obtain ⟨i, hi⟩ := hex_i
  exact ⟨L i, hL i, hi⟩

/-- **Holmsen's `1/3` Improvement for Tight Triples**: for any finite family `F` of compact
connected planar sets in which every three members form a tight triple, there exists an affine line
intersecting at least `(F.card : ℝ) / 3` members of `F`. -/
theorem exists_line_intersecting_one_third_of_tight_triples
    (F : Finset (Set (EuclideanSpace ℝ (Fin 2))))
    (hcomp : ∀ S ∈ F, IsCompact S)
    (hconn : ∀ S ∈ F, IsConnected S)
    (htight : ∀ A₁ ∈ F, ∀ A₂ ∈ F, ∀ A₃ ∈ F, IsTightTriple A₁ A₂ A₃) :
    ∃ L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)), IsAffineLine L ∧
      (F.card : ℝ) / 3 ≤
        ((@Finset.filter _ (fun S ↦ (S ∩ (L : Set (EuclideanSpace ℝ (Fin 2)))).Nonempty)
          (Classical.decPred _) F).card : ℝ) := by
  obtain ⟨L, hL, hcard⟩ :=
    exists_line_intersecting_one_third_nat_of_tight_triples F hcomp hconn htight
  refine ⟨L, hL, ?_⟩
  have hreal : (F.card : ℝ) ≤ 3 *
      ((@Finset.filter _ (fun S ↦ (S ∩ (L : Set (EuclideanSpace ℝ (Fin 2)))).Nonempty)
        (Classical.decPred _) F).card : ℝ) := by
    exact_mod_cast hcard
  linarith

/-- **Holmsen's `1/3` Improvement for Tight Triples (`Set` version)**: for any finite family `F`
of compact connected planar sets in which every three members form a tight triple, there exists an
affine line intersecting at least `|F| / 3` members of `F`. -/
theorem exists_line_intersecting_one_third_of_tight_triples_set
    {F : Set (Set (EuclideanSpace ℝ (Fin 2)))} (hfin : F.Finite)
    (hcomp : ∀ S ∈ F, IsCompact S) (hconn : ∀ S ∈ F, IsConnected S)
    (htight : ∀ A₁ ∈ F, ∀ A₂ ∈ F, ∀ A₃ ∈ F, IsTightTriple A₁ A₂ A₃) :
    ∃ L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)), IsAffineLine L ∧
      (hfin.toFinset.card : ℝ) / 3 ≤
        ((@Finset.filter _
          (fun S ↦ (S ∩ (L : Set (EuclideanSpace ℝ (Fin 2)))).Nonempty)
          (Classical.decPred _) hfin.toFinset).card : ℝ) :=
  exists_line_intersecting_one_third_of_tight_triples hfin.toFinset
    (fun S hS ↦ hcomp S (hfin.mem_toFinset.mp hS))
    (fun S hS ↦ hconn S (hfin.mem_toFinset.mp hS))
    (fun A₁ hA₁ A₂ hA₂ A₃ hA₃ ↦ htight A₁ (hfin.mem_toFinset.mp hA₁)
      A₂ (hfin.mem_toFinset.mp hA₂) A₃ (hfin.mem_toFinset.mp hA₃))

/-- Integer-weighted version of Holmsen's bound $\alpha(3) \ge 1/3$ for property $T(3)$: for any
finite family `F` of compact connected planar sets with property $T(3)$, there exists an affine line
intersecting at least `|F| / 3` members (`F.card ≤ 3 * ...`). -/
theorem exists_line_intersecting_one_third_nat_of_propertyT_three
    (F : Finset (Set (EuclideanSpace ℝ (Fin 2))))
    (hcomp : ∀ S ∈ F, IsCompact S)
    (hconn : ∀ S ∈ F, IsConnected S)
    (hT : HasPropertyT 3 (F : Set (Set (EuclideanSpace ℝ (Fin 2))))) :
    ∃ L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)), IsAffineLine L ∧
      F.card ≤ 3 *
        (@Finset.filter _ (fun S ↦ (S ∩ (L : Set (EuclideanSpace ℝ (Fin 2)))).Nonempty)
          (Classical.decPred _) F).card := by
  classical
  refine exists_line_intersecting_one_third_nat_of_tight_triples F hcomp hconn
    fun A₁ hA₁ A₂ hA₂ A₃ hA₃ ↦ ?_
  let G : Finset (Set (EuclideanSpace ℝ (Fin 2))) := {A₁, A₂, A₃}
  have hGsub : (G : Set (Set (EuclideanSpace ℝ (Fin 2)))) ⊆ (F : Set _) := by
    intro S hS
    simp only [G, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hS
    rcases hS with rfl | rfl | rfl <;> exact Finset.mem_coe.mpr ‹_›
  have hGcard : G.card ≤ 3 :=
    (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans
      (Nat.succ_le_succ (Finset.card_singleton _).le)))
  have hGtr := (hasPropertyT_iff 3 (F : Set _)).mp hT G hGsub hGcard
  have hGeq : (G : Set (Set (EuclideanSpace ℝ (Fin 2)))) = {A₁, A₂, A₃} := by simp [G]
  rw [hGeq] at hGtr
  exact isTightTriple_of_hasLineTransversal hGtr

/-- **Holmsen's Bound $\alpha(3) \ge 1/3$ for Property $T(3)$**: for any finite family `F` of
compact connected planar sets satisfying property $T(3)$, there exists an affine line intersecting
at least `(F.card : ℝ) / 3` members of `F`. -/
theorem exists_line_intersecting_one_third_of_propertyT_three
    (F : Finset (Set (EuclideanSpace ℝ (Fin 2))))
    (hcomp : ∀ S ∈ F, IsCompact S)
    (hconn : ∀ S ∈ F, IsConnected S)
    (hT : HasPropertyT 3 (F : Set (Set (EuclideanSpace ℝ (Fin 2))))) :
    ∃ L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)), IsAffineLine L ∧
      (F.card : ℝ) / 3 ≤
        ((@Finset.filter _ (fun S ↦ (S ∩ (L : Set (EuclideanSpace ℝ (Fin 2)))).Nonempty)
          (Classical.decPred _) F).card : ℝ) := by
  obtain ⟨L, hL, hcard⟩ :=
    exists_line_intersecting_one_third_nat_of_propertyT_three F hcomp hconn hT
  refine ⟨L, hL, ?_⟩
  have hreal : (F.card : ℝ) ≤ 3 *
      ((@Finset.filter _ (fun S ↦ (S ∩ (L : Set (EuclideanSpace ℝ (Fin 2)))).Nonempty)
        (Classical.decPred _) F).card : ℝ) := by
    exact_mod_cast hcard
  linarith

/-- **Holmsen's Bound $\alpha(3) \ge 1/3$ for Property $T(3)$ (`Set` version)**: for any finite
family `F` of compact connected planar sets satisfying property $T(3)$, there exists an affine line
intersecting at least `|F| / 3` members of `F`. -/
theorem exists_line_intersecting_one_third_of_propertyT_three_set
    {F : Set (Set (EuclideanSpace ℝ (Fin 2)))} (hfin : F.Finite)
    (hcomp : ∀ S ∈ F, IsCompact S) (hconn : ∀ S ∈ F, IsConnected S)
    (hT : HasPropertyT 3 F) :
    ∃ L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)), IsAffineLine L ∧
      (hfin.toFinset.card : ℝ) / 3 ≤
        ((@Finset.filter _
          (fun S ↦ (S ∩ (L : Set (EuclideanSpace ℝ (Fin 2)))).Nonempty)
          (Classical.decPred _) hfin.toFinset).card : ℝ) := by
  refine exists_line_intersecting_one_third_of_propertyT_three hfin.toFinset
    (fun S hS ↦ hcomp S (hfin.mem_toFinset.mp hS))
    (fun S hS ↦ hconn S (hfin.mem_toFinset.mp hS)) ?_
  rw [Set.Finite.coe_toFinset]
  exact hT

end Corollaries

section NonVacuity

private lemma norm_sub_fin2_le_one {a b c d : ℝ} (h : (a - c) ^ 2 + (b - d) ^ 2 ≤ 1) :
    !₂[a, b] ∈ Metric.closedBall (!₂[c, d] : EuclideanSpace ℝ (Fin 2)) 1 := by
  rw [Metric.mem_closedBall, dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  have h0 : (!₂[a, b] - !₂[c, d] : EuclideanSpace ℝ (Fin 2)) 0 = a - c := rfl
  have h1 : (!₂[a, b] - !₂[c, d] : EuclideanSpace ℝ (Fin 2)) 1 = b - d := rfl
  simp only [Fin.isValue, Real.norm_eq_abs, sq_abs, h0, h1]
  exact Real.sqrt_le_one.mpr h

private lemma norm_sq_fin2_witness (w : EuclideanSpace ℝ (Fin 2)) :
    ‖w‖ ^ 2 = w 0 ^ 2 + w 1 ^ 2 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs]
  exact Real.sq_sqrt (by positivity)

private lemma inner_fin2_witness (u z : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ u z = u 0 * z 0 + u 1 * z 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

private lemma hit_line_of_inner_eq (a b : ℝ) {c d : ℝ} {u : EuclideanSpace ℝ (Fin 2)}
    {rhs : ℝ} (hdist : (a - c) ^ 2 + (b - d) ^ 2 ≤ 1)
    (hinner : u 0 * a + u 1 * b = rhs) {L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))}
    (hL_eq : (L : Set (EuclideanSpace ℝ (Fin 2))) = {z | inner ℝ u z = rhs}) :
    (Metric.closedBall (!₂[c, d] : EuclideanSpace ℝ (Fin 2)) 1 ∩
      (L : Set (EuclideanSpace ℝ (Fin 2)))).Nonempty := by
  refine ⟨!₂[a, b], norm_sub_fin2_le_one hdist, ?_⟩
  rw [hL_eq, Set.mem_ofPred_eq, inner_fin2_witness]
  have ha : (!₂[a, b] : EuclideanSpace ℝ (Fin 2)) 0 = a := rfl
  have hb : (!₂[a, b] : EuclideanSpace ℝ (Fin 2)) 1 = b := rfl
  rw [ha, hb]
  exact hinner

/-- Intended-domain non-vacuity check: there exist six pairwise-distinct nonempty families of
non-singleton compact connected planar sets (four closed disks around the coordinate axes with
color-dependent radii) satisfying all tight-triple hypotheses of
`colorful_tight_triples_pierced_by_three` while no single line pierces any of the six families. -/
theorem exists_nondegenerate_colorful_tight_triples :
    ∃ F : Fin 6 → Set (Set (EuclideanSpace ℝ (Fin 2))),
      (∀ i j : Fin 6, i ≠ j → F i ≠ F j) ∧
      (∀ j, (F j).Nonempty) ∧
      (∀ j, ∀ S ∈ F j, ∃ x ∈ S, ∃ y ∈ S, x ≠ y) ∧
      (∀ j, ∀ S ∈ F j, IsCompact S) ∧
      (∀ j, ∀ S ∈ F j, IsConnected S) ∧
      (∀ j, ¬ IsPiercedByLines 1 (F j)) ∧
      (∀ i₁ i₂ i₃ : Fin 6, i₁ < i₂ → i₂ < i₃ →
        ∀ A₁ ∈ F i₁, ∀ A₂ ∈ F i₂, ∀ A₃ ∈ F i₃, IsTightTriple A₁ A₂ A₃) ∧
      (∃ j : Fin 6, IsPiercedByLines 3 (F j)) := by
  let center : Fin 4 → EuclideanSpace ℝ (Fin 2)
    | 0 => !₂[2, 0]
    | 1 => !₂[-2, 0]
    | 2 => !₂[0, 2]
    | 3 => !₂[0, -2]
  let r : Fin 6 → ℝ := fun j ↦ 1 + (j.1 : ℝ) / 20
  have hr_ge : ∀ j : Fin 6, 1 ≤ r j := fun j ↦ by
    dsimp [r]
    have hj : (0 : ℝ) ≤ (j.1 : ℝ) / 20 := by positivity
    linarith
  have hr_le : ∀ j : Fin 6, r j ≤ 5 / 4 := fun j ↦ by
    dsimp [r]
    have hj : (j.1 : ℝ) ≤ 5 := by exact_mod_cast Nat.le_of_lt_succ j.isLt
    linarith
  have hr_inj : Function.Injective r := by
    intro i j hij
    have hnat : (i.1 : ℝ) = (j.1 : ℝ) := by
      dsimp [r] at hij
      linarith
    exact Fin.ext (by exact_mod_cast hnat)
  let D : Fin 6 → Fin 4 → Set (EuclideanSpace ℝ (Fin 2)) :=
    fun j k ↦ Metric.closedBall (center k) (r j)
  let F : Fin 6 → Set (Set (EuclideanSpace ℝ (Fin 2))) := fun j ↦ Set.range (D j)
  have hunit_sub : ∀ (j : Fin 6) (k : Fin 4),
      Metric.closedBall (center k) 1 ⊆ D j k :=
    fun j k ↦ Metric.closedBall_subset_closedBall (hr_ge j)
  have hcenters_mem : ∀ c : EuclideanSpace ℝ (Fin 2),
      ∃ x ∈ Metric.closedBall c 1, ∃ y ∈ Metric.closedBall c 1, x ≠ y := fun c ↦ by
    refine ⟨c, Metric.mem_closedBall_self zero_le_one, c + !₂[1, 0], ?_, fun h ↦ ?_⟩
    · rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, EuclideanSpace.norm_eq,
        Fin.sum_univ_two]
      simp only [Fin.isValue, Real.norm_eq_abs, sq_abs]
      norm_num
    · have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h
      have hv0 : (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) 0 = 1 := rfl
      rw [PiLp.add_apply, hv0] at h0
      linarith
  have hcomp : ∀ j, ∀ S ∈ F j, IsCompact S := by
    rintro j _ ⟨k, rfl⟩
    exact isCompact_closedBall _ _
  have hconn : ∀ j, ∀ S ∈ F j, IsConnected S := by
    rintro j _ ⟨k, rfl⟩
    exact (convex_closedBall _ _).isConnected
      (Metric.nonempty_closedBall.mpr (by linarith [hr_ge j]))
  have hnot1 : ∀ j, ¬ IsPiercedByLines 1 (F j) := by
    intro j hp
    rw [isPiercedByLines_iff] at hp
    obtain ⟨L, hL, hcov⟩ := hp
    obtain ⟨u, hu0, k, hLk⟩ := (hL 0).exists_inner_eq
    have hhit : ∀ m : Fin 4, |inner ℝ u (center m) - k| ≤ r j * ‖u‖ := by
      intro m
      obtain ⟨w, z, hzD, hzL⟩ := hcov (D j m) ⟨m, rfl⟩
      rw [Subsingleton.elim w 0] at hzL
      have hz_eq : inner ℝ u z = k := by
        rw [hLk, Set.mem_ofPred_eq] at hzL
        exact hzL
      have hcz_norm : ‖center m - z‖ ≤ r j := by
        rw [Metric.mem_closedBall, dist_comm, dist_eq_norm] at hzD
        exact hzD
      rw [← hz_eq, ← inner_sub_right]
      calc
        |inner ℝ u (center m - z)| ≤ ‖u‖ * ‖center m - z‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖u‖ * r j := mul_le_mul_of_nonneg_left hcz_norm (norm_nonneg u)
        _ = r j * ‖u‖ := mul_comm _ _
    have hhit' : ∀ m : Fin 4, |inner ℝ u (center m) - k| ≤ (5 / 4) * ‖u‖ := fun m ↦
      (hhit m).trans (mul_le_mul_of_nonneg_right (hr_le j) (norm_nonneg u))
    have h0 := hhit' 0
    have h1 := hhit' 1
    have h2 := hhit' 2
    have h3 := hhit' 3
    have hc0 : inner ℝ u (center 0) = 2 * u 0 := by
      rw [inner_fin2_witness]
      have hx : (center 0) 0 = 2 := rfl
      have hy : (center 0) 1 = 0 := rfl
      rw [hx, hy]; ring
    have hc1 : inner ℝ u (center 1) = -(2 * u 0) := by
      rw [inner_fin2_witness]
      have hx : (center 1) 0 = -2 := rfl
      have hy : (center 1) 1 = 0 := rfl
      rw [hx, hy]; ring
    have hc2 : inner ℝ u (center 2) = 2 * u 1 := by
      rw [inner_fin2_witness]
      have hx : (center 2) 0 = 0 := rfl
      have hy : (center 2) 1 = 2 := rfl
      rw [hx, hy]; ring
    have hc3 : inner ℝ u (center 3) = -(2 * u 1) := by
      rw [inner_fin2_witness]
      have hx : (center 3) 0 = 0 := rfl
      have hy : (center 3) 1 = -2 := rfl
      rw [hx, hy]; ring
    rw [hc0] at h0
    rw [hc1] at h1
    rw [hc2] at h2
    rw [hc3] at h3
    have hu0_abs : |(2 * u 0 - k) - (-(2 * u 0) - k)| = 4 * |u 0| := by
      rw [show (2 * u 0 - k) - (-(2 * u 0) - k) = (4 : ℝ) * u 0 by ring, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    have hu0_le : 4 * |u 0| ≤ (5 / 2) * ‖u‖ := by
      calc
        4 * |u 0| = |(2 * u 0 - k) - (-(2 * u 0) - k)| := hu0_abs.symm
        _ ≤ |2 * u 0 - k| + |-(2 * u 0) - k| := abs_sub _ _
        _ ≤ (5 / 4) * ‖u‖ + (5 / 4) * ‖u‖ := add_le_add h0 h1
        _ = (5 / 2) * ‖u‖ := by ring
    have hu1_abs : |(2 * u 1 - k) - (-(2 * u 1) - k)| = 4 * |u 1| := by
      rw [show (2 * u 1 - k) - (-(2 * u 1) - k) = (4 : ℝ) * u 1 by ring, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    have hu1_le : 4 * |u 1| ≤ (5 / 2) * ‖u‖ := by
      calc
        4 * |u 1| = |(2 * u 1 - k) - (-(2 * u 1) - k)| := hu1_abs.symm
        _ ≤ |2 * u 1 - k| + |-(2 * u 1) - k| := abs_sub _ _
        _ ≤ (5 / 4) * ‖u‖ + (5 / 4) * ‖u‖ := add_le_add h2 h3
        _ = (5 / 2) * ‖u‖ := by ring
    have hsq0 : u 0 ^ 2 ≤ (25 / 64) * ‖u‖ ^ 2 := by
      rw [← sq_abs (u 0)]
      nlinarith [norm_nonneg u, abs_nonneg (u 0)]
    have hsq1 : u 1 ^ 2 ≤ (25 / 64) * ‖u‖ ^ 2 := by
      rw [← sq_abs (u 1)]
      nlinarith [norm_nonneg u, abs_nonneg (u 1)]
    have hu_norm_pos : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu0)
    rw [norm_sq_fin2_witness u] at hu_norm_pos
    linarith [norm_sq_fin2_witness u]
  have hmiss_line : ∀ m : Fin 4,
      ∃ L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)),
        IsAffineLine L ∧
          ∀ k : Fin 4, k ≠ m →
            (Metric.closedBall (center k) 1 ∩ (L : Set (EuclideanSpace ℝ (Fin 2)))).Nonempty := by
    let ux : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
    let uy : EuclideanSpace ℝ (Fin 2) := !₂[0, 1]
    have hux : ux ≠ 0 := fun h ↦ by
      have h0 : ux 0 = 1 := rfl
      have h1 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h
      rw [h0] at h1
      simp at h1
    have huy : uy ≠ 0 := fun h ↦ by
      have h0 : uy 1 = 1 := rfl
      have h1 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) h
      rw [h0] at h1
      simp at h1
    have hux0 : ux 0 = 1 := rfl
    have hux1 : ux 1 = 0 := rfl
    have huy0 : uy 0 = 0 := rfl
    have huy1 : uy 1 = 1 := rfl
    intro m
    fin_cases m
    · obtain ⟨L, hL, hLeq⟩ := isAffineLine_setOf_inner_eq hux (-1)
      refine ⟨L, hL, fun k hk ↦ ?_⟩
      fin_cases k
      · exact absurd rfl hk
      · exact hit_line_of_inner_eq (-1) 0 (by norm_num) (by rw [hux0, hux1]; norm_num) hLeq
      · exact hit_line_of_inner_eq (-1) 2 (by norm_num) (by rw [hux0, hux1]; norm_num) hLeq
      · exact hit_line_of_inner_eq (-1) (-2) (by norm_num) (by rw [hux0, hux1]; norm_num) hLeq
    · obtain ⟨L, hL, hLeq⟩ := isAffineLine_setOf_inner_eq hux 1
      refine ⟨L, hL, fun k hk ↦ ?_⟩
      fin_cases k
      · exact hit_line_of_inner_eq 1 0 (by norm_num) (by rw [hux0, hux1]; norm_num) hLeq
      · exact absurd rfl hk
      · exact hit_line_of_inner_eq 1 2 (by norm_num) (by rw [hux0, hux1]; norm_num) hLeq
      · exact hit_line_of_inner_eq 1 (-2) (by norm_num) (by rw [hux0, hux1]; norm_num) hLeq
    · obtain ⟨L, hL, hLeq⟩ := isAffineLine_setOf_inner_eq huy (-1)
      refine ⟨L, hL, fun k hk ↦ ?_⟩
      fin_cases k
      · exact hit_line_of_inner_eq 2 (-1) (by norm_num) (by rw [huy0, huy1]; norm_num) hLeq
      · exact hit_line_of_inner_eq (-2) (-1) (by norm_num) (by rw [huy0, huy1]; norm_num) hLeq
      · exact absurd rfl hk
      · exact hit_line_of_inner_eq 0 (-1) (by norm_num) (by rw [huy0, huy1]; norm_num) hLeq
    · obtain ⟨L, hL, hLeq⟩ := isAffineLine_setOf_inner_eq huy 1
      refine ⟨L, hL, fun k hk ↦ ?_⟩
      fin_cases k
      · exact hit_line_of_inner_eq 2 1 (by norm_num) (by rw [huy0, huy1]; norm_num) hLeq
      · exact hit_line_of_inner_eq (-2) 1 (by norm_num) (by rw [huy0, huy1]; norm_num) hLeq
      · exact hit_line_of_inner_eq 0 1 (by norm_num) (by rw [huy0, huy1]; norm_num) hLeq
      · exact absurd rfl hk
  have htight : ∀ i₁ i₂ i₃ : Fin 6, i₁ < i₂ → i₂ < i₃ →
      ∀ A₁ ∈ F i₁, ∀ A₂ ∈ F i₂, ∀ A₃ ∈ F i₃, IsTightTriple A₁ A₂ A₃ := by
    rintro i₁ i₂ i₃ _ _ _ ⟨k₁, rfl⟩ _ ⟨k₂, rfl⟩ _ ⟨k₃, rfl⟩
    let s : Finset (Fin 4) := {k₁, k₂, k₃}
    have hs_card : s.card < (Finset.univ : Finset (Fin 4)).card := by
      have hs_le : s.card ≤ 3 :=
        (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans
          (Nat.succ_le_succ (Finset.card_singleton _).le)))
      rw [Finset.card_fin]
      omega
    obtain ⟨m, -, hm⟩ := Finset.exists_mem_notMem_of_card_lt_card hs_card
    have hm1 : k₁ ≠ m := fun h ↦ hm (by simp [s, h])
    have hm2 : k₂ ≠ m := fun h ↦ hm (by simp [s, h])
    have hm3 : k₃ ≠ m := fun h ↦ hm (by simp [s, h])
    obtain ⟨L, hL, hhit_m⟩ := hmiss_line m
    refine isTightTriple_of_hasLineTransversal ?_
    rw [hasLineTransversal_iff]
    refine ⟨L, hL, ?_⟩
    rintro S (rfl | rfl | rfl)
    · exact (hhit_m k₁ hm1).mono (Set.inter_subset_inter_left _ (hunit_sub i₁ k₁))
    · exact (hhit_m k₂ hm2).mono (Set.inter_subset_inter_left _ (hunit_sub i₂ k₂))
    · exact (hhit_m k₃ hm3).mono (Set.inter_subset_inter_left _ (hunit_sub i₃ k₃))
  have hr_le_of_eq : ∀ i j : Fin 6, F i = F j → r i ≤ r j := by
    intro i j hij
    have hmem : D i 0 ∈ F j := by
      rw [← hij]
      exact ⟨0, rfl⟩
    obtain ⟨k, hk⟩ := hmem
    let p : EuclideanSpace ℝ (Fin 2) := !₂[2 + r i, 0]
    have hp_mem : p ∈ D i 0 := by
      change p ∈ Metric.closedBall (center 0) (r i)
      rw [Metric.mem_closedBall, dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
      have h0 : (p - center 0) 0 = r i := by
        have hp0 : p 0 = 2 + r i := rfl
        have hc0 : (center 0) 0 = 2 := rfl
        rw [PiLp.sub_apply, hp0, hc0]
        ring
      have h1 : (p - center 0) 1 = 0 := by
        have hp1 : p 1 = 0 := rfl
        have hc0 : (center 0) 1 = 0 := rfl
        rw [PiLp.sub_apply, hp1, hc0]
        ring
      simp only [Fin.isValue, Real.norm_eq_abs, sq_abs, h0, h1, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, add_zero]
      rw [Real.sqrt_sq (by linarith [hr_ge i])]
    have hp_j : p ∈ D j k := by
      rw [hk]
      exact hp_mem
    have hdist_le : dist p (center k) ≤ r j := Metric.mem_closedBall.mp hp_j
    fin_cases k
    · have hp_c0 : dist p (center 0) = r i := by
        rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
        have h0 : (p - center 0) 0 = r i := by
          have hp0 : p 0 = 2 + r i := rfl
          have hc0 : (center 0) 0 = 2 := rfl
          rw [PiLp.sub_apply, hp0, hc0]
          ring
        have h1 : (p - center 0) 1 = 0 := by
          have hp1 : p 1 = 0 := rfl
          have hc0 : (center 0) 1 = 0 := rfl
          rw [PiLp.sub_apply, hp1, hc0]
          ring
        simp only [Fin.isValue, Real.norm_eq_abs, sq_abs, h0, h1, ne_eq, OfNat.ofNat_ne_zero,
          not_false_eq_true, zero_pow, add_zero]
        exact Real.sqrt_sq (by linarith [hr_ge i])
      linarith [hp_c0, hdist_le]
    · exfalso
      have hp0 : p 0 = 2 + r i := rfl
      have hc0 : (center 1) 0 = -2 := rfl
      have h0 : (p - center 1) 0 = 4 + r i := by
        rw [PiLp.sub_apply, hp0, hc0]
        ring
      have hsq : ‖p - center 1‖ ^ 2 ≥ 9 := by
        rw [norm_sq_fin2_witness, h0]
        nlinarith [hr_ge i, sq_nonneg ((p - center 1) 1)]
      have hnorm_le : ‖p - center 1‖ ≤ 5 / 4 := by
        rw [← dist_eq_norm]
        exact hdist_le.trans (hr_le j)
      nlinarith [norm_nonneg (p - center 1)]
    · exfalso
      have hp0 : p 0 = 2 + r i := rfl
      have hc0 : (center 2) 0 = 0 := rfl
      have h0 : (p - center 2) 0 = 2 + r i := by
        rw [PiLp.sub_apply, hp0, hc0]
        ring
      have hsq : ‖p - center 2‖ ^ 2 ≥ 9 := by
        rw [norm_sq_fin2_witness, h0]
        nlinarith [hr_ge i, sq_nonneg ((p - center 2) 1)]
      have hnorm_le : ‖p - center 2‖ ≤ 5 / 4 := by
        rw [← dist_eq_norm]
        exact hdist_le.trans (hr_le j)
      nlinarith [norm_nonneg (p - center 2)]
    · exfalso
      have hp0 : p 0 = 2 + r i := rfl
      have hc0 : (center 3) 0 = 0 := rfl
      have h0 : (p - center 3) 0 = 2 + r i := by
        rw [PiLp.sub_apply, hp0, hc0]
        ring
      have hsq : ‖p - center 3‖ ^ 2 ≥ 9 := by
        rw [norm_sq_fin2_witness, h0]
        nlinarith [hr_ge i, sq_nonneg ((p - center 3) 1)]
      have hnorm_le : ‖p - center 3‖ ≤ 5 / 4 := by
        rw [← dist_eq_norm]
        exact hdist_le.trans (hr_le j)
      nlinarith [norm_nonneg (p - center 3)]
  have hne : ∀ i j : Fin 6, i ≠ j → F i ≠ F j := fun i j hij hFeq ↦
    hij (hr_inj (le_antisymm (hr_le_of_eq i j hFeq) (hr_le_of_eq j i hFeq.symm)))
  refine ⟨F, hne, fun j ↦ ⟨D j 0, 0, rfl⟩, fun j S ⟨k, hk⟩ ↦ ?_, hcomp, hconn, hnot1, htight,
    colorful_tight_triples_pierced_by_three F hcomp hconn htight⟩
  rw [← hk]
  obtain ⟨x, hx, y, hy, hxy⟩ := hcenters_mem (center k)
  exact ⟨x, hunit_sub j k hx, y, hunit_sub j k hy, hxy⟩

end NonVacuity

end Papers.arxiv_2103_05565
