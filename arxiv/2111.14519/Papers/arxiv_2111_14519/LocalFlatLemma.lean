module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: Marta Kossaczká and Luděk Zajíček, "On the set of points
at which an increasing continuous singular function has a nonzero finite
derivative", arXiv:2111.14519 (2021-11-29), https://arxiv.org/abs/2111.14519.
Original paper copyright (c) 2021 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical definitions, statements, and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2111_14519.NullCantorLemma

import PaperLib.Analysis.Real.OpenInterval
import Papers.arxiv_2111_14519.InfinitePartition

/-!
# Local Flat Singular Approximation Preserving a Closed Null Set

Formalization of the local flat singular-function approximation lemma on `[0, 1]` from Section 2
of Marta Kossaczká and Luděk Zajíček, *On the set of points at which an increasing continuous
singular function has a nonzero finite derivative* (`arXiv:2111.14519`, 2021-11-29;
`main.tex`). All results are proved in Lean with standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

Given a closed Lebesgue-null set `F ⊆ [0, 1]` containing `{0, 1}` and a Lebesgue-null $F_\sigma$
subset `M ⊆ (0, 1) \ F`, each connected component `I = (a, b)` of `(0, 1) \ F` is decomposed by an
infinite partition `(p_z)_{z ∈ ℤ}` satisfying the quadratic step bound, and the subintervals
`[p_z, p_{z+1}]` are filled using singular functions fixing endpoints with zero derivative on
`(M ∩ [p_z, p_{z+1}]) ∪ {p_z, p_{z+1}}` (`\eqref{hv}`, `\eqref{dvhv}`).

## Main declarations

* `exists_monotone_singularOn_Icc_eqOn_id_infDist_sq`: global monotone continuous singular
  extension `g : ℝ → ℝ` equal to `0` on `(-∞, 0]`, equal to `1` on `[1, ∞)`, mapping `[0, 1]`
  into `[0, 1]`, fixing `F` pointwise, having zero derivative within `[0, 1]` on `M`, and
  satisfying `|g x - x| ≤ (Metric.infDist x F) ^ 2` for all `x ∈ [0, 1]`.
* `exists_singularOn_Icc_eqOn_id_infDist_sq`: closed-interval formulation on `Set.Icc 0 1`
  yielding a nondecreasing singular function satisfying conditions (i)–(iii).

## Source correspondence

Formalization of `main.tex` (`arXiv:2111.14519`, 2021-11-29):

* Section 2 (`\label{lema1}`, lines 197–242, including `\label{hv}` and `\label{dvhv}`):
  `exists_monotone_singularOn_Icc_eqOn_id_infDist_sq` and
  `exists_singularOn_Icc_eqOn_id_infDist_sq`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2111_14519

open Filter MeasureTheory PaperLib Real Set Topology

/-! ### 1. Component Intervals and Boundary Ordering -/

private lemma eq_Ioo_sInf_sSup_of_isOpenInterval_subset_Ioo {I : Set ℝ}
    (hI : IsOpenInterval I) (hI_sub : I ⊆ Set.Ioo (0 : ℝ) 1) :
    BddBelow I ∧ BddAbove I ∧ I = Set.Ioo (sInf I) (sSup I) ∧
      0 ≤ sInf I ∧ sInf I < sSup I ∧ sSup I ≤ 1 := by
  have hI_ne : I.Nonempty := hI.nonempty
  have hI_bddB : BddBelow I := ⟨0, fun _ hx ↦ (hI_sub hx).1.le⟩
  have hI_bddA : BddAbove I := ⟨1, fun _ hx ↦ (hI_sub hx).2.le⟩
  have hI_eq : I = Set.Ioo (sInf I) (sSup I) := by
    ext x
    constructor
    · intro hx
      obtain ⟨u, v, hxuv, huvI⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hI.isOpen.mem_nhds hx)
      have hmid_lo : (u + x) / 2 ∈ I := huvI ⟨by linarith [hxuv.1], by linarith [hxuv.1, hxuv.2]⟩
      have hmid_hi : (x + v) / 2 ∈ I := huvI ⟨by linarith [hxuv.1, hxuv.2], by linarith [hxuv.2]⟩
      exact ⟨(csInf_le hI_bddB hmid_lo).trans_lt (by linarith [hxuv.1]),
        (by linarith [hxuv.2] : x < (x + v) / 2).trans_le (le_csSup hI_bddA hmid_hi)⟩
    · intro hx
      obtain ⟨y, hyI, hyx⟩ := exists_lt_of_csInf_lt hI_ne hx.1
      obtain ⟨z, hzI, hxz⟩ := exists_lt_of_lt_csSup hI_ne hx.2
      exact hI.ordConnected.out hyI hzI ⟨hyx.le, hxz.le⟩
  obtain ⟨x₀, hx₀⟩ := hI.nonempty
  have hx₀_Ioo : x₀ ∈ Set.Ioo (sInf I) (sSup I) := hI_eq ▸ hx₀
  exact ⟨hI_bddB, hI_bddA, hI_eq, le_csInf hI_ne fun _ hx ↦ (hI_sub hx).1.le,
    hx₀_Ioo.1.trans hx₀_Ioo.2, csSup_le hI_ne fun _ hx ↦ (hI_sub hx).2.le⟩

private lemma component_eq_Ioo {F : Set ℝ} {𝒞 : Set (Set ℝ)}
    (h𝒞_open : ∀ I ∈ 𝒞, IsOpenInterval I) (h𝒞_union : ⋃₀ 𝒞 = Set.Ioo (0 : ℝ) 1 \ F)
    {I : Set ℝ} (hI : I ∈ 𝒞) :
    I ⊆ Set.Ioo (0 : ℝ) 1 ∧ I = Set.Ioo (sInf I) (sSup I) ∧
      0 ≤ sInf I ∧ sInf I < sSup I ∧ sSup I ≤ 1 := by
  have hI_sub : I ⊆ Set.Ioo (0 : ℝ) 1 :=
    (subset_sUnion_of_mem hI).trans (h𝒞_union.subset.trans Set.sdiff_subset)
  obtain ⟨_, _, hI_eq, h0, hlt, h1⟩ :=
    eq_Ioo_sInf_sSup_of_isOpenInterval_subset_Ioo (h𝒞_open I hI) hI_sub
  exact ⟨hI_sub, hI_eq, h0, hlt, h1⟩

private lemma mem_F_le_sInf_or_sSup_le {F : Set ℝ} {𝒞 : Set (Set ℝ)}
    (h𝒞_union : ⋃₀ 𝒞 = Set.Ioo (0 : ℝ) 1 \ F) {I : Set ℝ} (hI : I ∈ 𝒞)
    (hI_eq : I = Set.Ioo (sInf I) (sSup I)) {c : ℝ} (hc : c ∈ F) :
    c ≤ sInf I ∨ sSup I ≤ c := by
  by_contra hnot
  rw [not_or, not_le, not_le] at hnot
  have hcI : c ∈ I := hI_eq ▸ ⟨hnot.1, hnot.2⟩
  have hcG : c ∈ Set.Ioo (0 : ℝ) 1 \ F := h𝒞_union ▸ subset_sUnion_of_mem hI hcI
  exact hcG.2 hc

private lemma sSup_le_sInf_of_disjoint_Ioo {a₁ b₁ a₂ b₂ x y : ℝ}
    (hx : x ∈ Set.Ioo a₁ b₁) (hy : y ∈ Set.Ioo a₂ b₂) (hxy : x ≤ y)
    (hdisj : Disjoint (Set.Ioo a₁ b₁) (Set.Ioo a₂ b₂)) : b₁ ≤ a₂ := by
  by_contra hlt
  rw [not_le] at hlt
  have h_max_lt_min : max a₁ a₂ < min b₁ b₂ :=
    max_lt (lt_min (hx.1.trans hx.2) (hx.1.trans (hxy.trans_lt hy.2)))
      (lt_min hlt (hy.1.trans hy.2))
  let m : ℝ := (max a₁ a₂ + min b₁ b₂) / 2
  have hm1 : m ∈ Set.Ioo a₁ b₁ :=
    ⟨(le_max_left a₁ a₂).trans_lt (by dsimp [m]; linarith),
      (by dsimp [m]; linarith : m < min b₁ b₂).trans_le (min_le_left b₁ b₂)⟩
  have hm2 : m ∈ Set.Ioo a₂ b₂ :=
    ⟨(le_max_right a₁ a₂).trans_lt (by dsimp [m]; linarith),
      (by dsimp [m]; linarith : m < min b₁ b₂).trans_le (min_le_right b₁ b₂)⟩
  exact Set.disjoint_left.mp hdisj hm1 hm2

private lemma isBoldfaceSigma0_two_inter_Icc_union_pair {M : Set ℝ}
    (hM_fs : Descriptive.IsBoldfaceSigma0 2 M) (hM_null : MeasureTheory.volume M = 0)
    (a b : ℝ) :
    Descriptive.IsBoldfaceSigma0 2 ((M ∩ Set.Icc a b) ∪ {a, b}) ∧
      MeasureTheory.volume ((M ∩ Set.Icc a b) ∪ {a, b}) = 0 := by
  have hIcc_fs : Descriptive.IsBoldfaceSigma0 2 (Set.Icc a b) :=
    (Descriptive.isBoldfacePi0_one_iff.mpr isClosed_Icc).isBoldfaceSigma0_succ
  have hpair_closed : IsClosed ({a, b} : Set ℝ) :=
    (Set.toFinite ({a, b} : Set ℝ)).isClosed
  have hpair_fs : Descriptive.IsBoldfaceSigma0 2 ({a, b} : Set ℝ) :=
    (Descriptive.isBoldfacePi0_one_iff.mpr hpair_closed).isBoldfaceSigma0_succ
  have hpair_null : MeasureTheory.volume ({a, b} : Set ℝ) = 0 :=
    (Set.toFinite ({a, b} : Set ℝ)).measure_zero MeasureTheory.volume
  exact ⟨(hM_fs.inter hIcc_fs).union hpair_fs,
    measure_union_null (measure_mono_null Set.inter_subset_left hM_null) hpair_null⟩

/-! ### 2. Piecewise Gluing Construction and Properties -/

private noncomputable def localFlatGlue (𝒞 : Set (Set ℝ)) (p : Set ℝ → ℤ → ℝ)
    (φ : Set ℝ → ℤ → ℝ → ℝ) (x : ℝ) : ℝ := by
  classical
  exact if x ≤ 0 then 0
  else if 1 ≤ x then 1
  else if h : ∃ I ∈ 𝒞, ∃ z : ℤ, x ∈ Set.Ico (p I z) (p I (z + 1)) then
    φ (Classical.choose h) (Classical.choose (Classical.choose_spec h).2) x
  else x

private lemma localFlatGlue_le_zero {𝒞 : Set (Set ℝ)} {p : Set ℝ → ℤ → ℝ}
    {φ : Set ℝ → ℤ → ℝ → ℝ} {x : ℝ} (hx : x ≤ 0) :
    localFlatGlue 𝒞 p φ x = 0 := by
  rw [localFlatGlue, ite_eq_left hx]

private lemma localFlatGlue_ge_one {𝒞 : Set (Set ℝ)} {p : Set ℝ → ℤ → ℝ}
    {φ : Set ℝ → ℤ → ℝ → ℝ} {x : ℝ} (hx : 1 ≤ x) :
    localFlatGlue 𝒞 p φ x = 1 := by
  have hnot : ¬ x ≤ 0 := not_le.mpr (zero_lt_one.trans_le hx)
  rw [localFlatGlue, ite_eq_right hnot, ite_eq_left hx]

private lemma localFlatGlue_eq_of_mem_Ico {F : Set ℝ} {𝒞 : Set (Set ℝ)}
    (h𝒞_disj : 𝒞.Pairwise Disjoint) (h𝒞_open : ∀ I ∈ 𝒞, IsOpenInterval I)
    (h𝒞_union : ⋃₀ 𝒞 = Set.Ioo (0 : ℝ) 1 \ F) {p : Set ℝ → ℤ → ℝ}
    (hp_ord : ∀ I ∈ 𝒞, IsPartitionOrdering (p I) (Set.range (p I)) (sInf I) (sSup I))
    {φ : Set ℝ → ℤ → ℝ → ℝ} {I : Set ℝ} (hI : I ∈ 𝒞) {z : ℤ} {x : ℝ}
    (hx : x ∈ Set.Ico (p I z) (p I (z + 1))) :
    localFlatGlue 𝒞 p φ x = φ I z x := by
  obtain ⟨hI_sub, hI_eq, _, _, _⟩ := component_eq_Ioo h𝒞_open h𝒞_union hI
  have hpz := (hp_ord I hI).mem_Ioo z
  have hpz1 := (hp_ord I hI).mem_Ioo (z + 1)
  have hxI : x ∈ I := hI_eq ▸ ⟨hpz.1.trans_le hx.1, hx.2.trans hpz1.2⟩
  have hx_Ioo : x ∈ Set.Ioo (0 : ℝ) 1 := hI_sub hxI
  have hex : ∃ J ∈ 𝒞, ∃ w : ℤ, x ∈ Set.Ico (p J w) (p J (w + 1)) := ⟨I, hI, z, hx⟩
  rw [localFlatGlue, ite_eq_right (not_le.mpr hx_Ioo.1), ite_eq_right (not_le.mpr hx_Ioo.2),
    dite_eq_left hex]
  set I' := Classical.choose hex
  have hI'_spec := Classical.choose_spec hex
  have hI' : I' ∈ 𝒞 := hI'_spec.1
  set z' := Classical.choose hI'_spec.2
  have hz' : x ∈ Set.Ico (p I' z') (p I' (z' + 1)) := Classical.choose_spec hI'_spec.2
  obtain ⟨_, hI'_eq, _, _, _⟩ := component_eq_Ioo h𝒞_open h𝒞_union hI'
  have hxI' : x ∈ I' :=
    hI'_eq ▸ ⟨((hp_ord I' hI').mem_Ioo z').1.trans_le hz'.1,
      hz'.2.trans ((hp_ord I' hI').mem_Ioo (z' + 1)).2⟩
  have hI'_eq_I : I' = I := h𝒞_disj.eq hI' hI (Set.not_disjoint_iff.mpr ⟨x, hxI', hxI⟩)
  have hz'_I : x ∈ Set.Ico (p I z') (p I (z' + 1)) := hI'_eq_I ▸ hz'
  have h1 : z' < z + 1 := (hp_ord I hI).strictMono.lt_iff_lt.mp (hz'_I.1.trans_lt hx.2)
  have h2 : z < z' + 1 := (hp_ord I hI).strictMono.lt_iff_lt.mp (hx.1.trans_lt hz'_I.2)
  have hz'_eq_z : z' = z := by omega
  change φ I' z' x = φ I z x
  rw [hI'_eq_I, hz'_eq_z]

private lemma localFlatGlue_eqOn_phi {F : Set ℝ} {𝒞 : Set (Set ℝ)}
    (h𝒞_disj : 𝒞.Pairwise Disjoint) (h𝒞_open : ∀ I ∈ 𝒞, IsOpenInterval I)
    (h𝒞_union : ⋃₀ 𝒞 = Set.Ioo (0 : ℝ) 1 \ F) {p : Set ℝ → ℤ → ℝ}
    (hp_ord : ∀ I ∈ 𝒞, IsPartitionOrdering (p I) (Set.range (p I)) (sInf I) (sSup I))
    {φ : Set ℝ → ℤ → ℝ → ℝ}
    (hφ_left : ∀ I ∈ 𝒞, ∀ z : ℤ, φ I z (p I z) = p I z)
    (hφ_right : ∀ I ∈ 𝒞, ∀ z : ℤ, φ I z (p I (z + 1)) = p I (z + 1))
    {I : Set ℝ} (hI : I ∈ 𝒞) (z : ℤ) :
    Set.EqOn (localFlatGlue 𝒞 p φ) (φ I z) (Set.Icc (p I z) (p I (z + 1))) := by
  intro x hx
  rcases eq_or_lt_of_le hx.2 with rfl | hlt
  · have hmem : p I (z + 1) ∈ Set.Ico (p I (z + 1)) (p I ((z + 1) + 1)) :=
      ⟨le_rfl, (hp_ord I hI).strictMono (lt_add_one (z + 1))⟩
    rw [localFlatGlue_eq_of_mem_Ico h𝒞_disj h𝒞_open h𝒞_union hp_ord hI hmem,
      hφ_left I hI (z + 1), hφ_right I hI z]
  · exact localFlatGlue_eq_of_mem_Ico h𝒞_disj h𝒞_open h𝒞_union hp_ord hI ⟨hx.1, hlt⟩

private lemma localFlatGlue_eqOn_id {F : Set ℝ} (hF_sub : F ⊆ Set.Icc (0 : ℝ) 1)
    {𝒞 : Set (Set ℝ)} (h𝒞_open : ∀ I ∈ 𝒞, IsOpenInterval I)
    (h𝒞_union : ⋃₀ 𝒞 = Set.Ioo (0 : ℝ) 1 \ F) {p : Set ℝ → ℤ → ℝ}
    (hp_ord : ∀ I ∈ 𝒞, IsPartitionOrdering (p I) (Set.range (p I)) (sInf I) (sSup I))
    (φ : Set ℝ → ℤ → ℝ → ℝ) :
    Set.EqOn (localFlatGlue 𝒞 p φ) id F := by
  intro x hxF
  have hx_Icc := hF_sub hxF
  rcases eq_or_lt_of_le hx_Icc.1 with rfl | h0_lt
  · exact localFlatGlue_le_zero le_rfl
  · rcases eq_or_lt_of_le hx_Icc.2 with rfl | h1_lt
    · exact localFlatGlue_ge_one le_rfl
    · have hex_not : ¬ ∃ I ∈ 𝒞, ∃ z : ℤ, x ∈ Set.Ico (p I z) (p I (z + 1)) := by
        rintro ⟨I, hI, z, hxz⟩
        obtain ⟨_, hI_eq, _, _, _⟩ := component_eq_Ioo h𝒞_open h𝒞_union hI
        have hxI : x ∈ I :=
          hI_eq ▸ ⟨((hp_ord I hI).mem_Ioo z).1.trans_le hxz.1,
            hxz.2.trans ((hp_ord I hI).mem_Ioo (z + 1)).2⟩
        have hxG : x ∈ Set.Ioo (0 : ℝ) 1 \ F := h𝒞_union ▸ subset_sUnion_of_mem hI hxI
        exact hxG.2 hxF
      rw [localFlatGlue, ite_eq_right (not_le.mpr h0_lt), ite_eq_right (not_le.mpr h1_lt),
        dite_eq_right hex_not]
      rfl

private lemma localFlatGlue_mem_component {F : Set ℝ} {𝒞 : Set (Set ℝ)}
    (h𝒞_disj : 𝒞.Pairwise Disjoint) (h𝒞_open : ∀ I ∈ 𝒞, IsOpenInterval I)
    (h𝒞_union : ⋃₀ 𝒞 = Set.Ioo (0 : ℝ) 1 \ F) {p : Set ℝ → ℤ → ℝ}
    (hp_ord : ∀ I ∈ 𝒞, IsPartitionOrdering (p I) (Set.range (p I)) (sInf I) (sSup I))
    {φ : Set ℝ → ℤ → ℝ → ℝ}
    (hφ_Icc : ∀ I ∈ 𝒞, ∀ z : ℤ, ∀ x ∈ Set.Icc (p I z) (p I (z + 1)),
      φ I z x ∈ Set.Icc (p I z) (p I (z + 1)))
    {I : Set ℝ} (hI : I ∈ 𝒞) {x : ℝ} (hxI : x ∈ I) :
    localFlatGlue 𝒞 p φ x ∈ I := by
  obtain ⟨_, hI_eq, _, _, _⟩ := component_eq_Ioo h𝒞_open h𝒞_union hI
  obtain ⟨z, hz1, hz2⟩ := (hp_ord I hI).exists_Ico_mem (hI_eq ▸ hxI)
  rw [localFlatGlue_eq_of_mem_Ico h𝒞_disj h𝒞_open h𝒞_union hp_ord hI ⟨hz1, hz2⟩]
  have hmem := hφ_Icc I hI z x ⟨hz1, hz2.le⟩
  have hmem_Ioo : φ I z x ∈ Set.Ioo (sInf I) (sSup I) :=
    ⟨((hp_ord I hI).mem_Ioo z).1.trans_le hmem.1,
      hmem.2.trans_lt ((hp_ord I hI).mem_Ioo (z + 1)).2⟩
  exact (Set.ext_iff.mp hI_eq (φ I z x)).mpr hmem_Ioo

private lemma localFlatGlue_mem_Icc {F : Set ℝ} {𝒞 : Set (Set ℝ)}
    (h𝒞_disj : 𝒞.Pairwise Disjoint) (h𝒞_open : ∀ I ∈ 𝒞, IsOpenInterval I)
    (h𝒞_union : ⋃₀ 𝒞 = Set.Ioo (0 : ℝ) 1 \ F) {p : Set ℝ → ℤ → ℝ}
    (hp_ord : ∀ I ∈ 𝒞, IsPartitionOrdering (p I) (Set.range (p I)) (sInf I) (sSup I))
    {φ : Set ℝ → ℤ → ℝ → ℝ}
    (hφ_Icc : ∀ I ∈ 𝒞, ∀ z : ℤ, ∀ x ∈ Set.Icc (p I z) (p I (z + 1)),
      φ I z x ∈ Set.Icc (p I z) (p I (z + 1)))
    (x : ℝ) : localFlatGlue 𝒞 p φ x ∈ Set.Icc (0 : ℝ) 1 := by
  by_cases hx0 : x ≤ 0
  · rw [localFlatGlue_le_zero hx0]
    exact ⟨le_rfl, zero_le_one⟩
  · by_cases hx1 : 1 ≤ x
    · rw [localFlatGlue_ge_one hx1]
      exact ⟨zero_le_one, le_rfl⟩
    · have hx_Ioo : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨not_le.mp hx0, not_le.mp hx1⟩
      by_cases hxF : x ∈ F
      · have hnot : ¬ ∃ I ∈ 𝒞, ∃ z : ℤ, x ∈ Set.Ico (p I z) (p I (z + 1)) := by
          rintro ⟨I, hI, z, hxz⟩
          obtain ⟨_, hI_eq, _, _, _⟩ := component_eq_Ioo h𝒞_open h𝒞_union hI
          have hxI : x ∈ I :=
            hI_eq ▸ ⟨((hp_ord I hI).mem_Ioo z).1.trans_le hxz.1,
              hxz.2.trans ((hp_ord I hI).mem_Ioo (z + 1)).2⟩
          exact (h𝒞_union ▸ subset_sUnion_of_mem hI hxI).2 hxF
        rw [localFlatGlue, ite_eq_right hx0, ite_eq_right hx1, dite_eq_right hnot]
        exact ⟨hx_Ioo.1.le, hx_Ioo.2.le⟩
      · have hxG : x ∈ ⋃₀ 𝒞 := h𝒞_union ▸ ⟨hx_Ioo, hxF⟩
        obtain ⟨I, hI, hxI⟩ := Set.mem_sUnion.mp hxG
        have hmem := localFlatGlue_mem_component h𝒞_disj h𝒞_open h𝒞_union hp_ord hφ_Icc hI hxI
        obtain ⟨hI_sub, _, _, _, _⟩ := component_eq_Ioo h𝒞_open h𝒞_union hI
        exact Set.Ioo_subset_Icc_self (hI_sub hmem)

private lemma localFlatGlue_abs_sub_le_infDist_sq {F : Set ℝ}
    (hF_ends : ({0, 1} : Set ℝ) ⊆ F) (hF_sub : F ⊆ Set.Icc (0 : ℝ) 1)
    {𝒞 : Set (Set ℝ)} (h𝒞_disj : 𝒞.Pairwise Disjoint) (h𝒞_open : ∀ I ∈ 𝒞, IsOpenInterval I)
    (h𝒞_union : ⋃₀ 𝒞 = Set.Ioo (0 : ℝ) 1 \ F) {p : Set ℝ → ℤ → ℝ}
    (hp_ord : ∀ I ∈ 𝒞, IsPartitionOrdering (p I) (Set.range (p I)) (sInf I) (sSup I))
    (hp_sq : ∀ I ∈ 𝒞, ∀ z : ℤ,
      p I (z + 1) - p I z < min ((p I z - sInf I) ^ 2) ((sSup I - p I (z + 1)) ^ 2))
    {φ : Set ℝ → ℤ → ℝ → ℝ}
    (hφ_Icc : ∀ I ∈ 𝒞, ∀ z : ℤ, ∀ x ∈ Set.Icc (p I z) (p I (z + 1)),
      φ I z x ∈ Set.Icc (p I z) (p I (z + 1))) :
    ∀ x ∈ Set.Icc (0 : ℝ) 1, |localFlatGlue 𝒞 p φ x - x| ≤ (Metric.infDist x F) ^ 2 := by
  intro x hx_Icc
  by_cases hxF : x ∈ F
  · rw [localFlatGlue_eqOn_id hF_sub h𝒞_open h𝒞_union hp_ord φ hxF, id_eq, sub_self, abs_zero]
    exact sq_nonneg _
  · have hx0 : x ≠ 0 := fun h0 ↦ hxF (h0 ▸ hF_ends (Set.mem_insert 0 _))
    have hx1 : x ≠ 1 := fun h1 ↦ hxF (h1 ▸ hF_ends (Set.mem_insert_of_mem 0 rfl))
    have hxG : x ∈ ⋃₀ 𝒞 :=
      h𝒞_union ▸ ⟨⟨lt_of_le_of_ne hx_Icc.1 hx0.symm, lt_of_le_of_ne hx_Icc.2 hx1⟩, hxF⟩
    obtain ⟨I, hI, hxI⟩ := Set.mem_sUnion.mp hxG
    obtain ⟨_, hI_eq, _, _, _⟩ := component_eq_Ioo h𝒞_open h𝒞_union hI
    obtain ⟨z, hz1, hz2⟩ := (hp_ord I hI).exists_Ico_mem (hI_eq ▸ hxI)
    have hg_eq : localFlatGlue 𝒞 p φ x = φ I z x :=
      localFlatGlue_eq_of_mem_Ico h𝒞_disj h𝒞_open h𝒞_union hp_ord hI ⟨hz1, hz2⟩
    have hphi_mem := hφ_Icc I hI z x ⟨hz1, hz2.le⟩
    have hdiff_le : |localFlatGlue 𝒞 p φ x - x| ≤ p I (z + 1) - p I z := by
      rw [hg_eq]
      exact abs_sub_le_iff.mpr ⟨by linarith [hphi_mem.2, hz1], by linarith [hphi_mem.1, hz2]⟩
    let r : ℝ := min (p I z - sInf I) (sSup I - p I (z + 1))
    have hr_pos : 0 < r :=
      lt_min (sub_pos.mpr ((hp_ord I hI).mem_Ioo z).1)
        (sub_pos.mpr ((hp_ord I hI).mem_Ioo (z + 1)).2)
    have hr_le_dist : r ≤ Metric.infDist x F := by
      refine (Metric.le_infDist ⟨0, hF_ends (Set.mem_insert 0 _)⟩).mpr fun c hcF ↦ ?_
      rw [Real.dist_eq]
      rcases mem_F_le_sInf_or_sSup_le h𝒞_union hI hI_eq hcF with hc_le | hsup_le
      · have hle : p I z - sInf I ≤ x - c := by linarith
        exact (min_le_left _ _).trans (hle.trans (le_abs_self _))
      · have hle : sSup I - p I (z + 1) ≤ c - x := by linarith [hz2.le]
        exact (min_le_right _ _).trans
          (hle.trans ((le_abs_self (c - x)).trans_eq (abs_sub_comm c x)))
    have hmin_le_r_sq :
        min ((p I z - sInf I) ^ 2) ((sSup I - p I (z + 1)) ^ 2) ≤ r ^ 2 := by
      rcases min_cases (p I z - sInf I) (sSup I - p I (z + 1)) with ⟨hr_eq, _⟩ | ⟨hr_eq, _⟩
      · dsimp [r]
        rw [hr_eq]
        exact min_le_left _ _
      · dsimp [r]
        rw [hr_eq]
        exact min_le_right _ _
    have hr_sq_le : r ^ 2 ≤ (Metric.infDist x F) ^ 2 :=
      pow_le_pow_left₀ hr_pos.le hr_le_dist 2
    exact hdiff_le.trans ((hp_sq I hI z).le.trans (hmin_le_r_sq.trans hr_sq_le))

private lemma localFlatGlue_monotone {F : Set ℝ} (hF_sub : F ⊆ Set.Icc (0 : ℝ) 1)
    {𝒞 : Set (Set ℝ)} (h𝒞_disj : 𝒞.Pairwise Disjoint) (h𝒞_open : ∀ I ∈ 𝒞, IsOpenInterval I)
    (h𝒞_union : ⋃₀ 𝒞 = Set.Ioo (0 : ℝ) 1 \ F) {p : Set ℝ → ℤ → ℝ}
    (hp_ord : ∀ I ∈ 𝒞, IsPartitionOrdering (p I) (Set.range (p I)) (sInf I) (sSup I))
    {φ : Set ℝ → ℤ → ℝ → ℝ}
    (hφ_mono : ∀ I ∈ 𝒞, ∀ z : ℤ, Monotone (φ I z))
    (hφ_Icc : ∀ I ∈ 𝒞, ∀ z : ℤ, ∀ x ∈ Set.Icc (p I z) (p I (z + 1)),
      φ I z x ∈ Set.Icc (p I z) (p I (z + 1))) :
    Monotone (localFlatGlue 𝒞 p φ) := by
  intro x y hxy
  have hx_mem := localFlatGlue_mem_Icc h𝒞_disj h𝒞_open h𝒞_union hp_ord hφ_Icc x
  have hy_mem := localFlatGlue_mem_Icc h𝒞_disj h𝒞_open h𝒞_union hp_ord hφ_Icc y
  by_cases hx0 : x ≤ 0
  · rw [localFlatGlue_le_zero hx0]
    exact hy_mem.1
  · by_cases hy1 : 1 ≤ y
    · rw [localFlatGlue_ge_one hy1]
      exact hx_mem.2
    · have hx_Ioo : x ∈ Set.Ioo (0 : ℝ) 1 :=
        ⟨not_le.mp hx0, hxy.trans_lt (not_le.mp hy1)⟩
      have hy_Ioo : y ∈ Set.Ioo (0 : ℝ) 1 :=
        ⟨(not_le.mp hx0).trans_le hxy, not_le.mp hy1⟩
      by_cases hxF : x ∈ F
      · rw [localFlatGlue_eqOn_id hF_sub h𝒞_open h𝒞_union hp_ord φ hxF, id_eq]
        by_cases hyF : y ∈ F
        · rw [localFlatGlue_eqOn_id hF_sub h𝒞_open h𝒞_union hp_ord φ hyF, id_eq]
          exact hxy
        · have hyG : y ∈ ⋃₀ 𝒞 := h𝒞_union ▸ ⟨hy_Ioo, hyF⟩
          obtain ⟨J, hJ, hyJ⟩ := Set.mem_sUnion.mp hyG
          obtain ⟨_, hJ_eq, _, _, _⟩ := component_eq_Ioo h𝒞_open h𝒞_union hJ
          have hgyJ :=
            localFlatGlue_mem_component h𝒞_disj h𝒞_open h𝒞_union hp_ord hφ_Icc hJ hyJ
          rw [hJ_eq] at hyJ hgyJ
          rcases mem_F_le_sInf_or_sSup_le h𝒞_union hJ hJ_eq hxF with hle | hge
          · exact hle.trans hgyJ.1.le
          · exact absurd (hyJ.2.trans_le hge) (not_lt.mpr hxy)
      · have hxG : x ∈ ⋃₀ 𝒞 := h𝒞_union ▸ ⟨hx_Ioo, hxF⟩
        obtain ⟨I, hI, hxI⟩ := Set.mem_sUnion.mp hxG
        obtain ⟨_, hI_eq, _, _, _⟩ := component_eq_Ioo h𝒞_open h𝒞_union hI
        have hgxI :=
          localFlatGlue_mem_component h𝒞_disj h𝒞_open h𝒞_union hp_ord hφ_Icc hI hxI
        by_cases hyF : y ∈ F
        · rw [localFlatGlue_eqOn_id hF_sub h𝒞_open h𝒞_union hp_ord φ hyF, id_eq]
          rw [hI_eq] at hxI hgxI
          rcases mem_F_le_sInf_or_sSup_le h𝒞_union hI hI_eq hyF with hle | hge
          · exact absurd (hle.trans_lt hxI.1) (not_lt.mpr hxy)
          · exact hgxI.2.le.trans hge
        · have hyG : y ∈ ⋃₀ 𝒞 := h𝒞_union ▸ ⟨hy_Ioo, hyF⟩
          obtain ⟨J, hJ, hyJ⟩ := Set.mem_sUnion.mp hyG
          by_cases hIJ : I = J
          · subst hIJ
            obtain ⟨z₁, hz₁⟩ := (hp_ord I hI).exists_Ico_mem (hI_eq ▸ hxI)
            obtain ⟨z₂, hz₂⟩ := (hp_ord I hI).exists_Ico_mem (hI_eq ▸ hyJ)
            rw [localFlatGlue_eq_of_mem_Ico h𝒞_disj h𝒞_open h𝒞_union hp_ord hI hz₁,
              localFlatGlue_eq_of_mem_Ico h𝒞_disj h𝒞_open h𝒞_union hp_ord hI hz₂]
            have hz12 : z₁ ≤ z₂ := by
              by_contra hgt
              rw [not_le] at hgt
              have hlt : p I (z₂ + 1) ≤ p I z₁ := (hp_ord I hI).strictMono.monotone (by omega)
              linarith [hz₂.2, hlt, hz₁.1, hxy]
            rcases eq_or_lt_of_le hz12 with rfl | hz_lt
            · exact hφ_mono I hI z₁ hxy
            · have hle_z : p I (z₁ + 1) ≤ p I z₂ := (hp_ord I hI).strictMono.monotone (by omega)
              have hx_phi := hφ_Icc I hI z₁ x ⟨hz₁.1, hz₁.2.le⟩
              have hy_phi := hφ_Icc I hI z₂ y ⟨hz₂.1, hz₂.2.le⟩
              exact hx_phi.2.trans (hle_z.trans hy_phi.1)
          · obtain ⟨_, hJ_eq, _, _, _⟩ := component_eq_Ioo h𝒞_open h𝒞_union hJ
            have hgyJ :=
              localFlatGlue_mem_component h𝒞_disj h𝒞_open h𝒞_union hp_ord hφ_Icc hJ hyJ
            have hdisj : Disjoint (Set.Ioo (sInf I) (sSup I)) (Set.Ioo (sInf J) (sSup J)) := by
              rw [← hI_eq, ← hJ_eq]
              exact h𝒞_disj hI hJ hIJ
            have hsup_inf := sSup_le_sInf_of_disjoint_Ioo
              (hI_eq ▸ hxI) (hJ_eq ▸ hyJ) hxy hdisj
            exact ((hI_eq ▸ hgxI).2.le.trans hsup_inf).trans (hJ_eq ▸ hgyJ).1.le

private lemma localFlatGlue_continuous {F : Set ℝ}
    (hF_ends : ({0, 1} : Set ℝ) ⊆ F) (hF_sub : F ⊆ Set.Icc (0 : ℝ) 1)
    {𝒞 : Set (Set ℝ)} (h𝒞_disj : 𝒞.Pairwise Disjoint) (h𝒞_open : ∀ I ∈ 𝒞, IsOpenInterval I)
    (h𝒞_union : ⋃₀ 𝒞 = Set.Ioo (0 : ℝ) 1 \ F) {p : Set ℝ → ℤ → ℝ}
    (hp_ord : ∀ I ∈ 𝒞, IsPartitionOrdering (p I) (Set.range (p I)) (sInf I) (sSup I))
    (hp_sq : ∀ I ∈ 𝒞, ∀ z : ℤ,
      p I (z + 1) - p I z < min ((p I z - sInf I) ^ 2) ((sSup I - p I (z + 1)) ^ 2))
    {φ : Set ℝ → ℤ → ℝ → ℝ}
    (hφ_cont : ∀ I ∈ 𝒞, ∀ z : ℤ, Continuous (φ I z))
    (hφ_left : ∀ I ∈ 𝒞, ∀ z : ℤ, φ I z (p I z) = p I z)
    (hφ_right : ∀ I ∈ 𝒞, ∀ z : ℤ, φ I z (p I (z + 1)) = p I (z + 1))
    (hφ_Icc : ∀ I ∈ 𝒞, ∀ z : ℤ, ∀ x ∈ Set.Icc (p I z) (p I (z + 1)),
      φ I z x ∈ Set.Icc (p I z) (p I (z + 1))) :
    Continuous (localFlatGlue 𝒞 p φ) := by
  rw [continuous_iff_continuousAt]
  intro a
  rcases lt_or_ge a 0 with ha0 | ha0
  · have hevt : localFlatGlue 𝒞 p φ =ᶠ[𝓝 a] fun _ ↦ 0 :=
      Filter.eventually_of_mem (Iio_mem_nhds ha0) fun x hx ↦ localFlatGlue_le_zero hx.le
    exact (continuousAt_const : ContinuousAt (fun _ : ℝ ↦ (0 : ℝ)) a).congr hevt.symm
  · rcases lt_or_ge 1 a with ha1 | ha1
    · have hevt : localFlatGlue 𝒞 p φ =ᶠ[𝓝 a] fun _ ↦ 1 :=
        Filter.eventually_of_mem (Ioi_mem_nhds ha1) fun x hx ↦ localFlatGlue_ge_one hx.le
      exact (continuousAt_const : ContinuousAt (fun _ : ℝ ↦ (1 : ℝ)) a).congr hevt.symm
    · by_cases haF : a ∈ F
      · have hga : localFlatGlue 𝒞 p φ a = a :=
          localFlatGlue_eqOn_id hF_sub h𝒞_open h𝒞_union hp_ord φ haF
        have hbound : ∀ x : ℝ, ‖localFlatGlue 𝒞 p φ x - localFlatGlue 𝒞 p φ a‖ ≤
            |x - a| ^ 2 + |x - a| := fun x ↦ by
          let x' : ℝ := if x ≤ 0 then 0 else if 1 ≤ x then 1 else x
          have hx'_Icc : x' ∈ Set.Icc (0 : ℝ) 1 := by
            by_cases hx0 : x ≤ 0
            · simp [x', hx0]
            · by_cases hx1 : 1 ≤ x
              · simp [x', hx0, hx1]
              · simp only [x', hx0, ↓reduceIte, hx1]
                exact ⟨(not_le.mp hx0).le, (not_le.mp hx1).le⟩
          have hg_x' : localFlatGlue 𝒞 p φ x = localFlatGlue 𝒞 p φ x' := by
            by_cases hx0 : x ≤ 0
            · simp [x', hx0, localFlatGlue_le_zero]
            · by_cases hx1 : 1 ≤ x
              · simp [x', hx0, hx1, localFlatGlue_ge_one]
              · simp [x', hx0, hx1]
          have hxa' : |x' - a| ≤ |x - a| := by
            by_cases hx0 : x ≤ 0
            · simp only [x', hx0, ↓reduceIte]
              rw [abs_of_nonpos (sub_nonpos.mpr ha0),
                abs_of_nonpos (sub_nonpos.mpr (hx0.trans ha0))]
              linarith
            · by_cases hx1 : 1 ≤ x
              · simp only [x', hx0, ↓reduceIte, hx1]
                rw [abs_of_nonneg (sub_nonneg.mpr ha1),
                  abs_of_nonneg (sub_nonneg.mpr (ha1.trans hx1))]
                linarith
              · simp [x', hx0, hx1]
          have hdist_F : Metric.infDist x' F ≤ |x' - a| := by
            simpa [Real.dist_eq] using Metric.infDist_le_dist_of_mem haF
          have hinf_sq : (Metric.infDist x' F) ^ 2 ≤ |x - a| ^ 2 :=
            pow_le_pow_left₀ Metric.infDist_nonneg (hdist_F.trans hxa') 2
          have hflat :=
            localFlatGlue_abs_sub_le_infDist_sq hF_ends hF_sub h𝒞_disj h𝒞_open h𝒞_union hp_ord
              hp_sq hφ_Icc x' hx'_Icc
          calc ‖localFlatGlue 𝒞 p φ x - localFlatGlue 𝒞 p φ a‖
              = |localFlatGlue 𝒞 p φ x' - a| := by rw [Real.norm_eq_abs, hg_x', hga]
            _ = |(localFlatGlue 𝒞 p φ x' - x') + (x' - a)| := by congr 1; ring
            _ ≤ |localFlatGlue 𝒞 p φ x' - x'| + |x' - a| := abs_add_le _ _
            _ ≤ (Metric.infDist x' F) ^ 2 + |x' - a| := add_le_add hflat le_rfl
            _ ≤ |x - a| ^ 2 + |x - a| := add_le_add hinf_sq hxa'
        have htend_rhs : Tendsto (fun x : ℝ ↦ |x - a| ^ 2 + |x - a|) (𝓝 a) (𝓝 0) := by
          have hcont : Continuous (fun x : ℝ ↦ |x - a| ^ 2 + |x - a|) :=
            ((continuous_id.sub continuous_const).abs.pow 2).add
              (continuous_id.sub continuous_const).abs
          simpa using hcont.tendsto a
        rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
        exact squeeze_zero (fun _ ↦ norm_nonneg _) hbound htend_rhs
      · have ha0_ne : a ≠ 0 := fun h0 ↦ haF (h0 ▸ hF_ends (Set.mem_insert 0 _))
        have ha1_ne : a ≠ 1 := fun h1 ↦ haF (h1 ▸ hF_ends (Set.mem_insert_of_mem 0 rfl))
        have haG : a ∈ ⋃₀ 𝒞 :=
          h𝒞_union ▸ ⟨⟨lt_of_le_of_ne ha0 ha0_ne.symm, lt_of_le_of_ne ha1 ha1_ne⟩, haF⟩
        obtain ⟨I, hI, haI⟩ := Set.mem_sUnion.mp haG
        obtain ⟨_, hI_eq, _, _, _⟩ := component_eq_Ioo h𝒞_open h𝒞_union hI
        obtain ⟨z, hz1, hz2⟩ := (hp_ord I hI).exists_Ico_mem (hI_eq ▸ haI)
        have hlt_prev : p I (z - 1) < p I z := (hp_ord I hI).strictMono (sub_one_lt z)
        have hlt_succ : p I z < p I (z + 1) := (hp_ord I hI).strictMono (lt_add_one z)
        have hEq1 : Set.EqOn (localFlatGlue 𝒞 p φ) (φ I (z - 1))
            (Set.Icc (p I (z - 1)) (p I z)) := by
          simpa [sub_add_cancel] using
            localFlatGlue_eqOn_phi h𝒞_disj h𝒞_open h𝒞_union hp_ord hφ_left hφ_right hI (z - 1)
        have hEq2 : Set.EqOn (localFlatGlue 𝒞 p φ) (φ I z)
            (Set.Icc (p I z) (p I (z + 1))) :=
          localFlatGlue_eqOn_phi h𝒞_disj h𝒞_open h𝒞_union hp_ord hφ_left hφ_right hI z
        have hCont1 : ContinuousOn (localFlatGlue 𝒞 p φ) (Set.Icc (p I (z - 1)) (p I z)) :=
          (hφ_cont I hI (z - 1)).continuousOn.congr hEq1
        have hCont2 : ContinuousOn (localFlatGlue 𝒞 p φ) (Set.Icc (p I z) (p I (z + 1))) :=
          (hφ_cont I hI z).continuousOn.congr hEq2
        have hCont_union :
            ContinuousOn (localFlatGlue 𝒞 p φ) (Set.Icc (p I (z - 1)) (p I (z + 1))) := by
          rw [← Set.Icc_union_Icc_eq_Icc hlt_prev.le hlt_succ.le]
          exact hCont1.union_of_isClosed hCont2 isClosed_Icc isClosed_Icc
        exact hCont_union.continuousAt (Icc_mem_nhds (hlt_prev.trans_le hz1) hz2)

private lemma localFlatGlue_hasDerivWithinAt_of_mem {F M : Set ℝ}
    (hM_sub : M ⊆ Set.Ioo (0 : ℝ) 1 \ F) {𝒞 : Set (Set ℝ)}
    (h𝒞_disj : 𝒞.Pairwise Disjoint) (h𝒞_open : ∀ I ∈ 𝒞, IsOpenInterval I)
    (h𝒞_union : ⋃₀ 𝒞 = Set.Ioo (0 : ℝ) 1 \ F) {p : Set ℝ → ℤ → ℝ}
    (hp_ord : ∀ I ∈ 𝒞, IsPartitionOrdering (p I) (Set.range (p I)) (sInf I) (sSup I))
    {φ : Set ℝ → ℤ → ℝ → ℝ}
    (hφ_left : ∀ I ∈ 𝒞, ∀ z : ℤ, φ I z (p I z) = p I z)
    (hφ_right : ∀ I ∈ 𝒞, ∀ z : ℤ, φ I z (p I (z + 1)) = p I (z + 1))
    (hφ_deriv : ∀ I ∈ 𝒞, ∀ z : ℤ,
      ∀ x ∈ (M ∩ Set.Icc (p I z) (p I (z + 1))) ∪ {p I z, p I (z + 1)},
        HasDerivWithinAt (φ I z) 0 (Set.Icc (p I z) (p I (z + 1))) x) :
    ∀ x ∈ M, HasDerivWithinAt (localFlatGlue 𝒞 p φ) 0 (Set.Icc (0 : ℝ) 1) x := by
  intro x hxM
  have hxG : x ∈ ⋃₀ 𝒞 := h𝒞_union ▸ hM_sub hxM
  obtain ⟨I, hI, hxI⟩ := Set.mem_sUnion.mp hxG
  obtain ⟨_, hI_eq, _, _, _⟩ := component_eq_Ioo h𝒞_open h𝒞_union hI
  obtain ⟨z, hz1, hz2⟩ := (hp_ord I hI).exists_Ico_mem (hI_eq ▸ hxI)
  have hEq2 := localFlatGlue_eqOn_phi h𝒞_disj h𝒞_open h𝒞_union hp_ord hφ_left hφ_right hI z
  rcases eq_or_lt_of_le hz1 with rfl | hlt
  · have hlt_prev : p I (z - 1) < p I z := (hp_ord I hI).strictMono (sub_one_lt z)
    have hlt_succ : p I z < p I (z + 1) := (hp_ord I hI).strictMono (lt_add_one z)
    have hEq1 : Set.EqOn (localFlatGlue 𝒞 p φ) (φ I (z - 1))
        (Set.Icc (p I (z - 1)) (p I z)) := by
      simpa [sub_add_cancel] using
        localFlatGlue_eqOn_phi h𝒞_disj h𝒞_open h𝒞_union hp_ord hφ_left hφ_right hI (z - 1)
    have hd_prev :
        HasDerivWithinAt (φ I (z - 1)) 0 (Set.Icc (p I (z - 1)) (p I z)) (p I z) := by
      have hmem : p I z ∈
          (M ∩ Set.Icc (p I (z - 1)) (p I ((z - 1) + 1))) ∪ {p I (z - 1), p I ((z - 1) + 1)} :=
        Or.inr (Set.mem_insert_of_mem _ (by simp [sub_add_cancel]))
      simpa [sub_add_cancel] using hφ_deriv I hI (z - 1) (p I z) hmem
    have hd_left : HasDerivWithinAt (localFlatGlue 𝒞 p φ) 0 (Set.Iic (p I z)) (p I z) := by
      have hIic := (hasDerivWithinAt_Icc_right_iff hlt_prev).mp hd_prev
      have hevt : localFlatGlue 𝒞 p φ =ᶠ[𝓝[Set.Iic (p I z)] (p I z)] φ I (z - 1) :=
        Filter.eventually_of_mem (nhdsWithin_Icc_eq_nhdsLE hlt_prev ▸ self_mem_nhdsWithin)
          fun y hy ↦ hEq1 hy
      exact hIic.congr_of_eventuallyEq hevt (hEq1 ⟨hlt_prev.le, le_rfl⟩)
    have hd_succ :
        HasDerivWithinAt (φ I z) 0 (Set.Icc (p I z) (p I (z + 1))) (p I z) :=
      hφ_deriv I hI z (p I z) (Or.inr (Set.mem_insert _ _))
    have hd_right : HasDerivWithinAt (localFlatGlue 𝒞 p φ) 0 (Set.Ici (p I z)) (p I z) := by
      have hIci := (hasDerivWithinAt_Icc_left_iff hlt_succ).mp hd_succ
      have hevt : localFlatGlue 𝒞 p φ =ᶠ[𝓝[Set.Ici (p I z)] (p I z)] φ I z :=
        Filter.eventually_of_mem (nhdsWithin_Icc_eq_nhdsGE hlt_succ ▸ self_mem_nhdsWithin)
          fun y hy ↦ hEq2 hy
      exact hIci.congr_of_eventuallyEq hevt (hEq2 ⟨le_rfl, hlt_succ.le⟩)
    have hd_univ : HasDerivWithinAt (localFlatGlue 𝒞 p φ) 0 Set.univ (p I z) :=
      (Set.Iic_union_Ici (a := p I z)) ▸ hd_left.union hd_right
    exact (hasDerivWithinAt_univ.mp hd_univ).hasDerivWithinAt
  · have hmem : x ∈
        (M ∩ Set.Icc (p I z) (p I (z + 1))) ∪ {p I z, p I (z + 1)} :=
      Or.inl ⟨hxM, hz1, hz2.le⟩
    have hd_phi : HasDerivAt (φ I z) 0 x :=
      (hasDerivWithinAt_Icc_iff_hasDerivAt ⟨hlt, hz2⟩).mp (hφ_deriv I hI z x hmem)
    have hevt : localFlatGlue 𝒞 p φ =ᶠ[𝓝 x] φ I z :=
      Filter.eventually_of_mem (Ioo_mem_nhds hlt hz2) fun y hy ↦ hEq2 ⟨hy.1.le, hy.2.le⟩
    exact (hd_phi.congr_of_eventuallyEq hevt).hasDerivWithinAt

private lemma localFlatGlue_isSingularOn {F : Set ℝ}
    (hF_null : MeasureTheory.volume F = 0)
    {𝒞 : Set (Set ℝ)} (h𝒞_count : 𝒞.Countable) (h𝒞_disj : 𝒞.Pairwise Disjoint)
    (h𝒞_open : ∀ I ∈ 𝒞, IsOpenInterval I) (h𝒞_union : ⋃₀ 𝒞 = Set.Ioo (0 : ℝ) 1 \ F)
    {p : Set ℝ → ℤ → ℝ}
    (hp_ord : ∀ I ∈ 𝒞, IsPartitionOrdering (p I) (Set.range (p I)) (sInf I) (sSup I))
    {φ : Set ℝ → ℤ → ℝ → ℝ}
    (hφ_sing : ∀ I ∈ 𝒞, ∀ z : ℤ, IsSingularOn (φ I z) (Set.Icc (p I z) (p I (z + 1))))
    (hφ_left : ∀ I ∈ 𝒞, ∀ z : ℤ, φ I z (p I z) = p I z)
    (hφ_right : ∀ I ∈ 𝒞, ∀ z : ℤ, φ I z (p I (z + 1)) = p I (z + 1))
    (hg_cont : Continuous (localFlatGlue 𝒞 p φ)) :
    IsSingularOn (localFlatGlue 𝒞 p φ) (Set.Icc (0 : ℝ) 1) := by
  refine (isSingularOn_Icc_iff_ae_hasDerivAt zero_lt_one).mpr
    ⟨hg_cont.continuousOn, ?_, ?_⟩
  · refine ⟨0, ⟨le_rfl, zero_le_one⟩, 1, ⟨zero_le_one, le_rfl⟩, ?_⟩
    rw [localFlatGlue_le_zero le_rfl, localFlatGlue_ge_one le_rfl]
    exact zero_ne_one
  · let E₁ : Set ℝ := F
    let E₂ : Set ℝ := ⋃ I ∈ 𝒞, Set.range (p I)
    let bad : Set ℝ → ℤ → Set ℝ := fun I z ↦
      {x ∈ Set.Ioo (p I z) (p I (z + 1)) | ¬ HasDerivAt (φ I z) 0 x}
    let E₃ : Set ℝ := ⋃ I ∈ 𝒞, ⋃ z : ℤ, bad I z
    have hE₂_null : MeasureTheory.volume E₂ = 0 :=
      (h𝒞_count.biUnion fun I _ ↦ Set.countable_range (p I)).measure_zero MeasureTheory.volume
    have hE₃_null : MeasureTheory.volume E₃ = 0 := by
      refine (measure_biUnion_null_iff h𝒞_count).mpr fun I hI ↦ measure_iUnion_null fun z ↦ ?_
      have hlt : p I z < p I (z + 1) := (hp_ord I hI).strictMono (lt_add_one z)
      have hae_Ioo :=
        (ae_restrict_iff' measurableSet_Ioo).mp ((hφ_sing I hI z).ae_hasDerivAt_Ioo hlt)
      simpa [bad, ae_iff, and_assoc] using hae_Ioo
    have hE_null : MeasureTheory.volume (E₁ ∪ E₂ ∪ E₃) = 0 :=
      measure_union_null (measure_union_null hF_null hE₂_null) hE₃_null
    have hae_good :
        ∀ᵐ x ∂(MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)),
          x ∈ Set.Ioo (0 : ℝ) 1 ∧ x ∉ E₁ ∪ E₂ ∪ E₃ :=
      (ae_restrict_mem measurableSet_Ioo).and (ae_restrict_of_ae (compl_mem_ae_iff.mpr hE_null))
    filter_upwards [hae_good] with x ⟨hx_Ioo, hxnE⟩
    have hxnF : x ∉ F := fun hxF ↦ hxnE (Or.inl (Or.inl hxF))
    have hxnE₂ : x ∉ E₂ := fun hx2 ↦ hxnE (Or.inl (Or.inr hx2))
    have hxnE₃ : x ∉ E₃ := fun hx3 ↦ hxnE (Or.inr hx3)
    have hxG : x ∈ ⋃₀ 𝒞 := h𝒞_union ▸ ⟨hx_Ioo, hxnF⟩
    obtain ⟨I, hI, hxI⟩ := Set.mem_sUnion.mp hxG
    obtain ⟨_, hI_eq, _, _, _⟩ := component_eq_Ioo h𝒞_open h𝒞_union hI
    obtain ⟨z, hz1, hz2⟩ := (hp_ord I hI).exists_Ico_mem (hI_eq ▸ hxI)
    have hx_ne_p : x ≠ p I z := fun heq ↦
      hxnE₂ (Set.mem_biUnion hI ⟨z, heq.symm⟩)
    have hx_Ioo_z : x ∈ Set.Ioo (p I z) (p I (z + 1)) :=
      ⟨lt_of_le_of_ne hz1 hx_ne_p.symm, hz2⟩
    have hphi_deriv : HasDerivAt (φ I z) 0 x := by
      by_contra hnot
      exact hxnE₃ (Set.mem_biUnion hI (Set.mem_iUnion.mpr ⟨z, hx_Ioo_z, hnot⟩))
    have hEq := localFlatGlue_eqOn_phi h𝒞_disj h𝒞_open h𝒞_union hp_ord hφ_left hφ_right hI z
    have hevt : localFlatGlue 𝒞 p φ =ᶠ[𝓝 x] φ I z :=
      Filter.eventually_of_mem (Ioo_mem_nhds hx_Ioo_z.1 hx_Ioo_z.2)
        fun y hy ↦ hEq ⟨hy.1.le, hy.2.le⟩
    exact hphi_deriv.congr_of_eventuallyEq hevt

/-! ### 3. Main Local Flat Approximation Theorems -/

/-- Global monotone continuous singular approximation on `ℝ`: given a closed Lebesgue-null set
`F ⊆ Set.Icc 0 1` containing `{0, 1}` and a Lebesgue-null $F_\sigma$ subset `M ⊆ Set.Ioo 0 1 \ F`,
there exists a monotone continuous function `g : ℝ → ℝ` that equals `0` on `(-∞, 0]`, equals `1` on
`[1, ∞)`, maps `Set.Icc 0 1` into `Set.Icc 0 1`, is singular on `Set.Icc 0 1`, agrees with `id` on
`F`, has derivative `0` within `Set.Icc 0 1` at every point of `M`, and satisfies
`|g x - x| ≤ (Metric.infDist x F) ^ 2` for all `x ∈ Set.Icc 0 1`. -/
theorem exists_monotone_singularOn_Icc_eqOn_id_infDist_sq {F M : Set ℝ}
    (hF_ends : ({0, 1} : Set ℝ) ⊆ F) (hF_sub : F ⊆ Set.Icc (0 : ℝ) 1)
    (hF_closed : IsClosed F) (hF_null : MeasureTheory.volume F = 0)
    (hM_sub : M ⊆ Set.Ioo (0 : ℝ) 1 \ F) (hM_fs : Descriptive.IsBoldfaceSigma0 2 M)
    (hM_null : MeasureTheory.volume M = 0) :
    ∃ g : ℝ → ℝ, Monotone g ∧ Continuous g ∧ (∀ x ≤ 0, g x = 0) ∧ (∀ x ≥ 1, g x = 1) ∧
      (∀ x ∈ Set.Icc (0 : ℝ) 1, g x ∈ Set.Icc (0 : ℝ) 1) ∧
      IsSingularOn g (Set.Icc (0 : ℝ) 1) ∧ Set.EqOn g id F ∧
      (∀ z ∈ M, HasDerivWithinAt g 0 (Set.Icc (0 : ℝ) 1) z) ∧
      (∀ x ∈ Set.Icc (0 : ℝ) 1, |g x - x| ≤ (Metric.infDist x F) ^ 2) := by
  classical
  let G : Set ℝ := Set.Ioo (0 : ℝ) 1 \ F
  have hG_open : IsOpen G := isOpen_Ioo.sdiff hF_closed
  obtain ⟨𝒞, h𝒞_count, h𝒞_disj, h𝒞_open, h𝒞_union⟩ :=
    isOpen_eq_sUnion_countable_openIntervals hG_open
  have hp_ex : ∀ I ∈ 𝒞, ∃ p : ℤ → ℝ,
      IsPartitionOrdering p (Set.range p) (sInf I) (sSup I) ∧
        ∀ z : ℤ, p (z + 1) - p z < min ((p z - sInf I) ^ 2) ((sSup I - p (z + 1)) ^ 2) := by
    intro I hI
    obtain ⟨_, _, _, hinf_lt_sup, _⟩ := component_eq_Ioo h𝒞_open h𝒞_union hI
    exact exists_partitionOrdering_sub_sq hinf_lt_sup
  let p : Set ℝ → ℤ → ℝ := fun I ↦
    if hI : I ∈ 𝒞 then Classical.choose (hp_ex I hI) else fun _ ↦ 0
  have hp_ord : ∀ I ∈ 𝒞, IsPartitionOrdering (p I) (Set.range (p I)) (sInf I) (sSup I) :=
    fun I hI ↦ by
      simp only [p, hI, ↓reduceDIte]
      exact (Classical.choose_spec (hp_ex I hI)).1
  have hp_sq : ∀ I ∈ 𝒞, ∀ z : ℤ,
      p I (z + 1) - p I z < min ((p I z - sInf I) ^ 2) ((sSup I - p I (z + 1)) ^ 2) :=
    fun I hI ↦ by
      simp only [p, hI, ↓reduceDIte]
      exact (Classical.choose_spec (hp_ex I hI)).2
  have hφ_ex : ∀ I ∈ 𝒞, ∀ z : ℤ, ∃ ψ : ℝ → ℝ,
      Monotone ψ ∧ Continuous ψ ∧ IsSingularOn ψ (Set.Icc (p I z) (p I (z + 1))) ∧
        (∀ x ≤ p I z, ψ x = p I z) ∧ (∀ x ≥ p I (z + 1), ψ x = p I (z + 1)) ∧
        (∀ x ∈ Set.Icc (p I z) (p I (z + 1)), ψ x ∈ Set.Icc (p I z) (p I (z + 1))) ∧
        (∀ x ∈ (M ∩ Set.Icc (p I z) (p I (z + 1))) ∪ {p I z, p I (z + 1)},
          HasDerivWithinAt ψ 0 (Set.Icc (p I z) (p I (z + 1))) x) := by
    intro I hI z
    have hlt : p I z < p I (z + 1) := (hp_ord I hI).strictMono (lt_add_one z)
    have hH_sub : (M ∩ Set.Icc (p I z) (p I (z + 1))) ∪ {p I z, p I (z + 1)} ⊆
        Set.Icc (p I z) (p I (z + 1)) :=
      Set.union_subset Set.inter_subset_right
        (Set.insert_subset ⟨le_rfl, hlt.le⟩ (Set.singleton_subset_iff.mpr ⟨hlt.le, le_rfl⟩))
    obtain ⟨hH_fs, hH_null⟩ :=
      isBoldfaceSigma0_two_inter_Icc_union_pair hM_fs hM_null (p I z) (p I (z + 1))
    exact exists_monotone_singularOn_Icc_of_isBoldfaceSigma0 hlt hH_sub hH_fs hH_null
  let φ : Set ℝ → ℤ → ℝ → ℝ := fun I z ↦
    if hI : I ∈ 𝒞 then Classical.choose (hφ_ex I hI z) else id
  have hφ_spec : ∀ I (hI : I ∈ 𝒞) z,
      Monotone (φ I z) ∧ Continuous (φ I z) ∧
        IsSingularOn (φ I z) (Set.Icc (p I z) (p I (z + 1))) ∧
        (∀ x ≤ p I z, φ I z x = p I z) ∧
        (∀ x ≥ p I (z + 1), φ I z x = p I (z + 1)) ∧
        (∀ x ∈ Set.Icc (p I z) (p I (z + 1)), φ I z x ∈ Set.Icc (p I z) (p I (z + 1))) ∧
        (∀ x ∈ (M ∩ Set.Icc (p I z) (p I (z + 1))) ∪ {p I z, p I (z + 1)},
          HasDerivWithinAt (φ I z) 0 (Set.Icc (p I z) (p I (z + 1))) x) :=
    fun I hI z ↦ by
      simp only [φ, hI, ↓reduceDIte]
      exact Classical.choose_spec (hφ_ex I hI z)
  have hφ_mono : ∀ I ∈ 𝒞, ∀ z : ℤ, Monotone (φ I z) := fun I hI z ↦ (hφ_spec I hI z).1
  have hφ_cont : ∀ I ∈ 𝒞, ∀ z : ℤ, Continuous (φ I z) := fun I hI z ↦ (hφ_spec I hI z).2.1
  have hφ_sing : ∀ I ∈ 𝒞, ∀ z : ℤ, IsSingularOn (φ I z) (Set.Icc (p I z) (p I (z + 1))) :=
    fun I hI z ↦ (hφ_spec I hI z).2.2.1
  have hφ_left : ∀ I ∈ 𝒞, ∀ z : ℤ, φ I z (p I z) = p I z :=
    fun I hI z ↦ (hφ_spec I hI z).2.2.2.1 _ le_rfl
  have hφ_right : ∀ I ∈ 𝒞, ∀ z : ℤ, φ I z (p I (z + 1)) = p I (z + 1) :=
    fun I hI z ↦ (hφ_spec I hI z).2.2.2.2.1 _ le_rfl
  have hφ_Icc : ∀ I ∈ 𝒞, ∀ z : ℤ, ∀ x ∈ Set.Icc (p I z) (p I (z + 1)),
      φ I z x ∈ Set.Icc (p I z) (p I (z + 1)) := fun I hI z ↦ (hφ_spec I hI z).2.2.2.2.2.1
  have hφ_deriv : ∀ I ∈ 𝒞, ∀ z : ℤ,
      ∀ x ∈ (M ∩ Set.Icc (p I z) (p I (z + 1))) ∪ {p I z, p I (z + 1)},
        HasDerivWithinAt (φ I z) 0 (Set.Icc (p I z) (p I (z + 1))) x :=
    fun I hI z ↦ (hφ_spec I hI z).2.2.2.2.2.2
  let g : ℝ → ℝ := localFlatGlue 𝒞 p φ
  have hg_cont : Continuous g :=
    localFlatGlue_continuous hF_ends hF_sub h𝒞_disj h𝒞_open h𝒞_union hp_ord hp_sq hφ_cont
      hφ_left hφ_right hφ_Icc
  refine ⟨g,
    localFlatGlue_monotone hF_sub h𝒞_disj h𝒞_open h𝒞_union hp_ord hφ_mono hφ_Icc,
    hg_cont,
    fun _ hx ↦ localFlatGlue_le_zero hx,
    fun _ hx ↦ localFlatGlue_ge_one hx,
    fun x _ ↦ localFlatGlue_mem_Icc h𝒞_disj h𝒞_open h𝒞_union hp_ord hφ_Icc x,
    localFlatGlue_isSingularOn hF_null h𝒞_count h𝒞_disj h𝒞_open h𝒞_union
      hp_ord hφ_sing hφ_left hφ_right hg_cont,
    localFlatGlue_eqOn_id hF_sub h𝒞_open h𝒞_union hp_ord φ,
    localFlatGlue_hasDerivWithinAt_of_mem hM_sub h𝒞_disj h𝒞_open h𝒞_union hp_ord hφ_left
      hφ_right hφ_deriv,
    localFlatGlue_abs_sub_le_infDist_sq hF_ends hF_sub h𝒞_disj h𝒞_open h𝒞_union hp_ord hp_sq
      hφ_Icc⟩

/-- Given a closed Lebesgue-null set `F ⊆ Set.Icc 0 1` containing `{0, 1}` and a Lebesgue-null
$F_\sigma$ subset `M ⊆ Set.Ioo 0 1 \ F`, there exists a nondecreasing singular function `g` on
`Set.Icc 0 1` agreeing with `id` on `F`, having derivative `0` within `Set.Icc 0 1` at every point
of `M`, and satisfying `|g x - x| ≤ (Metric.infDist x F) ^ 2` for every `x ∈ Set.Icc 0 1`. -/
theorem exists_singularOn_Icc_eqOn_id_infDist_sq {F M : Set ℝ}
    (hF_ends : ({0, 1} : Set ℝ) ⊆ F) (hF_sub : F ⊆ Set.Icc (0 : ℝ) 1)
    (hF_closed : IsClosed F) (hF_null : MeasureTheory.volume F = 0)
    (hM_sub : M ⊆ Set.Ioo (0 : ℝ) 1 \ F) (hM_fs : Descriptive.IsBoldfaceSigma0 2 M)
    (hM_null : MeasureTheory.volume M = 0) :
    ∃ g : ℝ → ℝ, MonotoneOn g (Set.Icc (0 : ℝ) 1) ∧ IsSingularOn g (Set.Icc (0 : ℝ) 1) ∧
      Set.EqOn g id F ∧ (∀ z ∈ M, HasDerivWithinAt g 0 (Set.Icc (0 : ℝ) 1) z) ∧
      (∀ x ∈ Set.Icc (0 : ℝ) 1, |g x - x| ≤ (Metric.infDist x F) ^ 2) := by
  obtain ⟨g, hmono, -, -, -, -, hsing, heq, hderiv, hdist⟩ :=
    exists_monotone_singularOn_Icc_eqOn_id_infDist_sq hF_ends hF_sub hF_closed hF_null
      hM_sub hM_fs hM_null
  exact ⟨g, hmono.monotoneOn _, hsing, heq, hderiv, hdist⟩

end Papers.arxiv_2111_14519
