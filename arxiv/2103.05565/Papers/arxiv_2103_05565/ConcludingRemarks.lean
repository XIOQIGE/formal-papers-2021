module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Daniel McGinnis and Shira Zerbib, "Line transversals in families of connected sets in the plane",
arXiv:2103.05565 (2021-03-09), https://arxiv.org/abs/2103.05565. Original paper copyright (c) 2021
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2103_05565.Defs

import PaperLib.Topology.FixedPoint.ColorfulKKM
import Mathlib.Analysis.LocallyConvex.Separation
import Papers.arxiv_2103_05565.CircleArrangement
import Papers.arxiv_2103_05565.CompactnessReduction
import TauCeti.Analysis.Convex.Caratheodory

/-!
# Concluding Remarks: Pinned Piercing, Colorful $T(4)$, and Finite Non-Compact Families

Formalizes the three concluding results of Section 3 of McGinnis and Zerbib,
*Line transversals in families of connected sets in the plane* (`arXiv:2103.05565`, 2021-03-09):

1. **Pinned piercing point outside the convex hull**: when each $\mathcal{F}_i$ is finite, one
   of the three piercing lines may be required to pass through any prescribed point $q$ outside
   $\mathrm{conv}(\bigcup_i \bigcup \mathcal{F}_i)$, proved via Hahn–Banach separation, a
   large-radius circle passing through $q$ enclosing the family in its open disk, and the
   $6$-family circle-arrangement KKM argument.
2. **Colorful and monochromatic Eckhoff $T(4)$ theorems**: four families of compact, connected sets
   in $\mathbb{R}^2$ such that every transversal selection admits a line transversal yield at least
   one family pierced by $2$ lines (proved via the $4$-family circle-arrangement KKM argument and
   compactness reduction), together with the monochromatic $T(4)$ corollary and a concrete
   non-singleton intended-domain witness.
3. **Dropping compactness for finite families**: when each $\mathcal{F}_i$ is finite, compact
   witness replacement via Carathéodory subsets inside $\mathrm{conv}(S)$ removes the
   compactness assumption on the sets $S \in \mathcal{F}_i$.

## Main declarations

- `Papers.arxiv_2103_05565.colorful_tight_triples_pierced_by_three_through_of_finite`: finite
  tight-triple families admit a $3$-line piercing with one line passing through any point $q$
  outside the convex hull of their union.
- `Papers.arxiv_2103_05565.colorful_t4_pierced_by_two` and
  `Papers.arxiv_2103_05565.colorful_t4_linePiercingNumber_le_two`: colorful Eckhoff $T(4)$
  theorem for four families of compact connected planar sets (in `IsPiercedByLines` and
  `linePiercingNumber` forms).
- `Papers.arxiv_2103_05565.propertyT_four_pierced_by_two` and
  `Papers.arxiv_2103_05565.propertyT_four_linePiercingNumber_le_two`: monochromatic Eckhoff
  $T(4)$ corollaries.
- `Papers.arxiv_2103_05565.colorfulT4Witness` and associated specification theorems: concrete
  intended-domain witness of four families of non-singleton disjoint compact connected segments
  satisfying the colorful $T(4)$ hypotheses while its first family is not $1$-pierceable.
- `Papers.arxiv_2103_05565.colorful_tight_triples_pierced_by_three_of_finite_connected`
  and
`Papers.arxiv_2103_05565.colorful_tight_triples_linePiercingNumber_le_three_of_finite_connected`:
  finite connected tight-triple families without compactness still admit a $3$-line piercing (in
  `IsPiercedByLines` and `linePiercingNumber` forms).

## Source correspondence

- `main.tex` (`arXiv:2103.05565`, 2021-03-09):
  - Section 3 (Concluding remarks), paragraph 1:
    `colorful_tight_triples_pierced_by_three_through_of_finite`.
  - Section 3 (Concluding remarks), colorful $T(4)$ theorem: `colorful_t4_pierced_by_two`,
    `colorful_t4_linePiercingNumber_le_two`, `propertyT_four_pierced_by_two`, and
    `propertyT_four_linePiercingNumber_le_two`.
  - Section 3 (Concluding remarks), paragraph 3:
    `colorful_tight_triples_pierced_by_three_of_finite_connected` and
    `colorful_tight_triples_linePiercingNumber_le_three_of_finite_connected`.

## Formalization Notes

None.
-/

public section

open Set

namespace Papers.arxiv_2103_05565

/-! ### Shared circle-arrangement KKM covering lemma -/

section SharedCircleKKM

private lemma isPiercedByLinesThrough_empty (k : ℕ) [NeZero k]
    (q : EuclideanSpace ℝ (Fin 2)) :
    IsPiercedByLinesThrough k q (∅ : Set (Set (EuclideanSpace ℝ (Fin 2)))) := by
  let q' : EuclideanSpace ℝ (Fin 2) := q + !₂[1, 0]
  have hne : q ≠ q' := by
    intro h
    have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h
    simp [q'] at h0
  let L₀ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) := affineSpan ℝ ({q, q'} : Set _)
  have hL₀ : IsAffineLine L₀ := isAffineLine_affineSpan_pair hne
  have hqL : q ∈ L₀ := left_mem_affineSpan_pair ℝ q q'
  rw [isPiercedByLinesThrough_iff]
  exact ⟨fun _ ↦ L₀, fun _ ↦ hL₀, ⟨0, hqL⟩, fun _ hS ↦ False.elim hS⟩

private lemma chordSegment_add_m {m : ℕ} (hm : 1 ≤ m) {x : Fin (2 * m) → ℝ}
    (hx : x ∈ kkmSimplex (Fin (2 * m))) (i : Fin m) :
    chordSegment x ⟨i.1 + m, by omega⟩ = chordSegment x ⟨i.1, by omega⟩ := by
  rw [chordSegment_def, chordSegment_def]
  have hadd : i.1 + m + m = i.1 + 2 * m := by omega
  dsimp only
  rw [hadd, cumSum_add_self_of_mem hx, circlePt_add_one, segment_symm]

private lemma exists_affineLines_covering_chords {m : ℕ} (hm : 1 ≤ m) {x : Fin (2 * m) → ℝ}
    (hx : x ∈ kkmSimplex (Fin (2 * m))) :
    ∃ L : Fin m → AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)),
      (∀ i, IsAffineLine (L i)) ∧
      circlePt 0 ∈ L ⟨0, hm⟩ ∧
      ∀ k : Fin (2 * m), chordSegment x k ⊆ (L ⟨k.1 % m, Nat.mod_lt _ hm⟩ : Set _) := by
  classical
  let a : Fin m → EuclideanSpace ℝ (Fin 2) := fun i ↦ circlePt (cumSum x i.1)
  let b : Fin m → EuclideanSpace ℝ (Fin 2) := fun i ↦ circlePt (cumSum x (i.1 + m))
  let dir : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
  have hdir_ne : ∀ p : EuclideanSpace ℝ (Fin 2), p ≠ p + dir := fun p h ↦ by
    have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h
    simp [dir] at h0
  let L : Fin m → AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) := fun i ↦
    if a i = b i then affineSpan ℝ ({a i, a i + dir} : Set _)
    else affineSpan ℝ ({a i, b i} : Set _)
  refine ⟨L, fun i ↦ ?_, ?_, fun k ↦ ?_⟩
  · dsimp only [L]
    split_ifs with hab
    · exact isAffineLine_affineSpan_pair (hdir_ne (a i))
    · exact isAffineLine_affineSpan_pair hab
  · have ha0 : a ⟨0, hm⟩ = circlePt 0 := by simp [a]
    rw [← ha0]
    dsimp only [L]
    split_ifs
    · exact left_mem_affineSpan_pair ℝ _ _
    · exact left_mem_affineSpan_pair ℝ _ _
  · let i : Fin m := ⟨k.1 % m, Nat.mod_lt k.1 hm⟩
    have hseg : chordSegment x k = chordSegment x ⟨i.1, by omega⟩ := by
      rcases lt_or_ge k.1 m with hk | hk
      · have hik : (⟨i.1, by omega⟩ : Fin (2 * m)) = k := by
          ext; exact Nat.mod_eq_of_lt hk
        rw [hik]
      · have hmod : k.1 % m = k.1 - m := by
          rw [Nat.mod_eq_sub_mod hk, Nat.mod_eq_of_lt (by omega)]
        have hk_eq : k = ⟨i.1 + m, by omega⟩ := by
          ext; dsimp [i]; omega
        have h1 : chordSegment x k = chordSegment x ⟨i.1 + m, by omega⟩ :=
          congrArg (chordSegment x) hk_eq
        rw [h1, chordSegment_add_m hm hx i]
    rw [hseg, chordSegment_def]
    change segment ℝ (a i) (b i) ⊆ (L i : Set _)
    dsimp only [L]
    split_ifs with hab
    · rw [hab, segment_same, Set.singleton_subset_iff, SetLike.mem_coe, ← hab]
      exact left_mem_affineSpan_pair ℝ _ _
    · exact (affineSpan ℝ ({a i, b i} : Set _)).convex.segment_subset
        (left_mem_affineSpan_pair ℝ _ _) (right_mem_affineSpan_pair ℝ _ _)

private lemma circleRegion_kkm_or_piercedThrough {m : ℕ} (hm : 1 ≤ m)
    (F : Fin (2 * m) → Set (Set (EuclideanSpace ℝ (Fin 2))))
    (hcomp : ∀ j, ∀ S ∈ F j, IsCompact S)
    (hconn : ∀ j, ∀ S ∈ F j, IsConnected S)
    (hsub : ∀ j, ∀ S ∈ F j, S ⊆ openUnitDisk) :
    (∃ j : Fin (2 * m), IsPiercedByLinesThrough m (circlePt 0) (F j)) ∨
      ∃ (π : Equiv.Perm (Fin (2 * m))) (p : Fin (2 * m) → ℝ)
        (S : Fin (2 * m) → Set (EuclideanSpace ℝ (Fin 2))),
        p ∈ kkmSimplex (Fin (2 * m)) ∧ (∀ i, 0 < p i) ∧
          (∀ i, S i ∈ F (π i)) ∧ (∀ i, S i ⊆ circleRegion (m := m) p i) := by
  classical
  let A : Fin (2 * m) → Fin (2 * m) → Set (Fin (2 * m) → ℝ) := fun j i ↦
    {x | ∃ S ∈ F j, S ⊆ circleRegion (m := m) x i}
  by_cases hcov : ∀ j (x : Fin (2 * m) → ℝ), x ∈ kkmSimplex (Fin (2 * m)) → ∃ i, x ∈ A j i
  · right
    have hopen : ∀ j i,
        IsOpen (((↑) : kkmSimplex (Fin (2 * m)) → Fin (2 * m) → ℝ) ⁻¹' A j i) := by
      intro j i
      have hpre :
          ((↑) : kkmSimplex (Fin (2 * m)) → Fin (2 * m) → ℝ) ⁻¹' A j i =
            ⋃ S ∈ F j, {x : kkmSimplex (Fin (2 * m)) | S ⊆ circleRegion (m := m) x.1 i} := by
        ext x
        simp [A]
      rw [hpre]
      exact isOpen_biUnion fun S hS ↦
        isOpen_circleRegion_cover (hcomp j S hS) (hsub j S hS) i
    have hface : ∀ j (I : Set (Fin (2 * m))),
        simplicialFace (Fin (2 * m)) I ⊆ ⋃ i ∈ I, A j i := by
      intro j I x hx
      have hx_simp : x ∈ kkmSimplex (Fin (2 * m)) := simplicialFace_subset_kkmSimplex _ I hx
      obtain ⟨i, S, hSF, hSreg⟩ := hcov j x hx_simp
      have hreg_ne : (circleRegion (m := m) x i).Nonempty :=
        (hconn j S hSF).nonempty.mono hSreg
      have hxi_ne : x i ≠ 0 := fun hxi0 ↦ by
        rw [circleRegion_eq_empty_of_zero hx_simp hxi0] at hreg_ne
        exact Set.not_nonempty_empty hreg_ne
      have hiI : i ∈ I := by
        by_contra hi_not
        exact hxi_ne ((mem_simplicialFace_iff.mp hx).2.2 i hi_not)
      exact Set.mem_iUnion₂.mpr ⟨i, hiI, S, hSF, hSreg⟩
    have hne_dim : NeZero (2 * m) := ⟨by omega⟩
    obtain ⟨π, p, hp_inter, hp_simp⟩ := gale_colorful_kkm_open_fin hopen hface
    have hp_mem : ∀ i, ∃ S ∈ F (π i), S ⊆ circleRegion (m := m) p i :=
      fun i ↦ Set.mem_iInter.mp hp_inter i
    choose S hSF hSreg using hp_mem
    have hp_pos : ∀ i, 0 < p i := fun i ↦ by
      have hreg_ne : (circleRegion (m := m) p i).Nonempty :=
        (hconn (π i) (S i) (hSF i)).nonempty.mono (hSreg i)
      have hpi_ne : p i ≠ 0 := fun hpi0 ↦ by
        rw [circleRegion_eq_empty_of_zero hp_simp hpi0] at hreg_ne
        exact Set.not_nonempty_empty hreg_ne
      exact lt_of_le_of_ne ((mem_kkmSimplex_iff.mp hp_simp).1 i) hpi_ne.symm
    exact ⟨π, p, S, hp_simp, hp_pos, hSF, hSreg⟩
  · left
    push Not at hcov
    obtain ⟨j, x, hx_simp, hx_not⟩ := hcov
    obtain ⟨L, hL, hL0, hL_cov⟩ := exists_affineLines_covering_chords hm hx_simp
    refine ⟨j, ?_⟩
    rw [isPiercedByLinesThrough_iff]
    refine ⟨L, hL, ⟨⟨0, hm⟩, hL0⟩, fun S hSF ↦ ?_⟩
    have hnot_disj : ¬ ∀ k : Fin (2 * m), Disjoint S (chordSegment x k) := by
      intro hdisj
      obtain ⟨i, -, hSreg⟩ := mem_circleRegion_of_isConnected_disjoint_chords hm hx_simp
        (hconn j S hSF) (hsub j S hSF) hdisj
      exact hx_not i ⟨S, hSF, hSreg⟩
    push Not at hnot_disj
    obtain ⟨k, hk⟩ := hnot_disj
    rw [Set.not_disjoint_iff_nonempty_inter] at hk
    refine ⟨⟨k.1 % m, Nat.mod_lt k.1 hm⟩, hk.mono (Set.inter_subset_inter_right S (hL_cov k))⟩

end SharedCircleKKM

/-! ### Pinned piercing point outside the convex hull -/

section PinnedOutsideConvexHull

private lemma isTightTriple_of_pairwise_ne
    {F : Fin 6 → Set (Set (EuclideanSpace ℝ (Fin 2)))}
    (htight : ∀ i₁ i₂ i₃ : Fin 6, i₁ < i₂ → i₂ < i₃ →
      ∀ A₁ ∈ F i₁, ∀ A₂ ∈ F i₂, ∀ A₃ ∈ F i₃, IsTightTriple A₁ A₂ A₃)
    {j₀ j₁ j₂ : Fin 6} (h01 : j₀ ≠ j₁) (h02 : j₀ ≠ j₂) (h12 : j₁ ≠ j₂)
    {S₀ S₁ S₂ : Set (EuclideanSpace ℝ (Fin 2))}
    (hS₀ : S₀ ∈ F j₀) (hS₁ : S₁ ∈ F j₁) (hS₂ : S₂ ∈ F j₂) :
    IsTightTriple S₀ S₁ S₂ := by
  rcases lt_or_gt_of_ne h01 with h01' | h01'
  · rcases lt_or_gt_of_ne h12 with h12' | h12'
    · exact htight j₀ j₁ j₂ h01' h12' S₀ hS₀ S₁ hS₁ S₂ hS₂
    · rcases lt_or_gt_of_ne h02 with h02' | h02'
      · exact Convex.IsTightTriple.comm_right (htight j₀ j₂ j₁ h02' h12' S₀ hS₀ S₂ hS₂ S₁ hS₁)
      · exact Convex.IsTightTriple.comm_right (Convex.IsTightTriple.comm_left
          (htight j₂ j₀ j₁ h02' h01' S₂ hS₂ S₀ hS₀ S₁ hS₁))
  · rcases lt_or_gt_of_ne h02 with h02' | h02'
    · exact Convex.IsTightTriple.comm_left (htight j₁ j₀ j₂ h01' h02' S₁ hS₁ S₀ hS₀ S₂ hS₂)
    · rcases lt_or_gt_of_ne h12 with h12' | h12'
      · exact Convex.IsTightTriple.comm_left (Convex.IsTightTriple.comm_right
          (htight j₁ j₂ j₀ h12' h02' S₁ hS₁ S₂ hS₂ S₀ hS₀))
      · exact Convex.IsTightTriple.comm_left (Convex.IsTightTriple.comm_right
          (Convex.IsTightTriple.comm_left (htight j₂ j₁ j₀ h12' h01' S₂ hS₂ S₁ hS₁ S₀ hS₀)))

private lemma colorful_tight_triples_pierced_by_three_through_unitDisk
    (F : Fin 6 → Set (Set (EuclideanSpace ℝ (Fin 2))))
    (hcomp : ∀ j, ∀ S ∈ F j, IsCompact S)
    (hconn : ∀ j, ∀ S ∈ F j, IsConnected S)
    (htight : ∀ i₁ i₂ i₃ : Fin 6, i₁ < i₂ → i₂ < i₃ →
      ∀ A₁ ∈ F i₁, ∀ A₂ ∈ F i₂, ∀ A₃ ∈ F i₃, IsTightTriple A₁ A₂ A₃)
    (hsub : ∀ j, ∀ S ∈ F j, S ⊆ openUnitDisk) :
    ∃ j : Fin 6, IsPiercedByLinesThrough 3 (circlePt 0) (F j) := by
  rcases circleRegion_kkm_or_piercedThrough (m := 3) (by decide) F hcomp hconn hsub with
    h | ⟨π, p, S, hp, hp_pos, hSF, hSreg⟩
  · exact h
  · exfalso
    have hnot := not_both_tight_of_circleRegion_six hp hp_pos hSreg
    have heven : IsTightTriple (S 0) (S 2) (S 4) :=
      isTightTriple_of_pairwise_ne htight (π.injective.ne (by decide))
        (π.injective.ne (by decide)) (π.injective.ne (by decide)) (hSF 0) (hSF 2) (hSF 4)
    have hodd : IsTightTriple (S 1) (S 3) (S 5) :=
      isTightTriple_of_pairwise_ne htight (π.injective.ne (by decide))
        (π.injective.ne (by decide)) (π.injective.ne (by decide)) (hSF 1) (hSF 3) (hSF 5)
    rw [isTightTriple_iff, Set.nonempty_iff_ne_empty] at heven hodd
    rcases hnot with h0 | h1
    · exact heven h0
    · exact hodd h1

private lemma inner_fin2_eq (u w : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ u w = u 0 * w 0 + u 1 * w 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

private lemma norm_sq_fin2_eq (u : EuclideanSpace ℝ (Fin 2)) :
    ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs]
  exact Real.sq_sqrt (by positivity)

private lemma isCompact_iUnion_fin_family {n : ℕ}
    {F : Fin n → Set (Set (EuclideanSpace ℝ (Fin 2)))}
    (hfin : ∀ j, (F j).Finite) (hcomp : ∀ j, ∀ S ∈ F j, IsCompact S) :
    IsCompact (⋃ j : Fin n, ⋃ S ∈ F j, S) := by
  have hU_eq : (⋃ j : Fin n, ⋃ S ∈ F j, S) = ⋃ j ∈ (Set.univ : Set (Fin n)), ⋃ S ∈ F j, S := by
    ext z; simp
  rw [hU_eq]
  exact Set.finite_univ.isCompact_biUnion fun j _ ↦
    (hfin j).isCompact_biUnion fun S hS ↦ hcomp j S hS

private noncomputable def scaledFrameEquiv (e₁ : EuclideanSpace ℝ (Fin 2)) (he₁_norm : ‖e₁‖ = 1)
    (R : ℝ) (hR_pos : 0 < R) :
    EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  let e₂ : EuclideanSpace ℝ (Fin 2) := !₂[-e₁ 1, e₁ 0]
  have he₁_sq : e₁ 0 ^ 2 + e₁ 1 ^ 2 = 1 := by
    rw [← norm_sq_fin2_eq, he₁_norm, one_pow]
  have he₂_norm : ‖e₂‖ = 1 := by
    have hsq : ‖e₂‖ ^ 2 = 1 := by
      rw [norm_sq_fin2_eq]
      simp only [e₂, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      nlinarith [he₁_sq]
    nlinarith [norm_nonneg e₂]
  have he₁₂ : inner ℝ e₁ e₂ = 0 := by
    rw [inner_fin2_eq]
    simp only [e₂, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  { toFun := fun w ↦ R⁻¹ • !₂[inner ℝ e₁ w, inner ℝ e₂ w]
    invFun := fun y ↦ R • (y 0 • e₁ + y 1 • e₂)
    map_add' := fun w₁ w₂ ↦ by
      ext i; fin_cases i <;>
        simp [inner_add_right, PiLp.smul_apply, smul_eq_mul, mul_add]
    map_smul' := fun r w ↦ by
      ext i
      simp only [PiLp.smul_apply, smul_eq_mul, real_inner_smul_right, RingHom.id_apply]
      fin_cases i <;> (dsimp; ring)
    left_inv := fun w ↦ by
      ext i
      fin_cases i
      · simp only [Fin.zero_eta, PiLp.smul_apply, smul_eq_mul, PiLp.add_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          e₂, inner_fin2_eq]
        field_simp [hR_pos.ne']
        linear_combination w 0 * he₁_sq
      · simp only [Fin.mk_one, PiLp.smul_apply, smul_eq_mul, PiLp.add_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          e₂, inner_fin2_eq]
        field_simp [hR_pos.ne']
        linear_combination w 1 * he₁_sq
    right_inv := fun y ↦ by
      ext i
      have hi11 : inner ℝ e₁ e₁ = 1 := by rw [real_inner_self_eq_norm_sq, he₁_norm, one_pow]
      have hi22 : inner ℝ e₂ e₂ = 1 := by rw [real_inner_self_eq_norm_sq, he₂_norm, one_pow]
      have hi21 : inner ℝ e₂ e₁ = 0 := by rw [real_inner_comm, he₁₂]
      fin_cases i <;>
        (simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, PiLp.smul_apply, smul_eq_mul, inner_add_right,
          real_inner_smul_right, hi11, hi22, he₁₂, hi21, mul_one, mul_zero, add_zero, zero_add]
         field_simp [hR_pos.ne']) }

private lemma continuous_scaledFrameEquiv (e₁ : EuclideanSpace ℝ (Fin 2)) (he₁_norm : ‖e₁‖ = 1)
    (R : ℝ) (hR_pos : 0 < R) :
    Continuous (scaledFrameEquiv e₁ he₁_norm R hR_pos) := by
  let e₂ : EuclideanSpace ℝ (Fin 2) := !₂[-e₁ 1, e₁ 0]
  have hT_cont : Continuous (fun w : EuclideanSpace ℝ (Fin 2) ↦
      (!₂[inner ℝ e₁ w, inner ℝ e₂ w] : EuclideanSpace ℝ (Fin 2))) := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
    fin_cases i
    · change Continuous fun w : EuclideanSpace ℝ (Fin 2) ↦ inner ℝ e₁ w
      exact (innerSL ℝ e₁).continuous
    · change Continuous fun w : EuclideanSpace ℝ (Fin 2) ↦ inner ℝ e₂ w
      exact (innerSL ℝ e₂).continuous
  exact (continuous_const : Continuous fun _ : EuclideanSpace ℝ (Fin 2) ↦ R⁻¹).smul hT_cont

private lemma norm_scaledFrameEquiv (e₁ : EuclideanSpace ℝ (Fin 2)) (he₁_norm : ‖e₁‖ = 1)
    (R : ℝ) (hR_pos : 0 < R) (w : EuclideanSpace ℝ (Fin 2)) :
    ‖scaledFrameEquiv e₁ he₁_norm R hR_pos w‖ = R⁻¹ * ‖w‖ := by
  let e₂ : EuclideanSpace ℝ (Fin 2) := !₂[-e₁ 1, e₁ 0]
  have he₁_sq : e₁ 0 ^ 2 + e₁ 1 ^ 2 = 1 := by
    rw [← norm_sq_fin2_eq, he₁_norm, one_pow]
  have hT_sq : ‖!₂[inner ℝ e₁ w, inner ℝ e₂ w]‖ ^ 2 = ‖w‖ ^ 2 := by
    rw [norm_sq_fin2_eq, norm_sq_fin2_eq, inner_fin2_eq, inner_fin2_eq]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, e₂]
    have hsq : (e₁ 0 * w 0 + e₁ 1 * w 1) ^ 2 + (-e₁ 1 * w 0 + e₁ 0 * w 1) ^ 2 =
        (e₁ 0 ^ 2 + e₁ 1 ^ 2) * (w 0 ^ 2 + w 1 ^ 2) := by ring
    rw [hsq, he₁_sq, one_mul]
  have hT_norm : ‖(!₂[inner ℝ e₁ w, inner ℝ e₂ w] : EuclideanSpace ℝ (Fin 2))‖ = ‖w‖ := by
    nlinarith [norm_nonneg (!₂[inner ℝ e₁ w, inner ℝ e₂ w] : EuclideanSpace ℝ (Fin 2)),
      norm_nonneg w]
  change ‖R⁻¹ • !₂[inner ℝ e₁ w, inner ℝ e₂ w]‖ = R⁻¹ * ‖w‖
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR_pos.le), hT_norm]

private lemma exists_affineEquiv_map_unitDisk_and_circlePt
    {U : Set (EuclideanSpace ℝ (Fin 2))} (hU_comp : IsCompact U) (hU_ne : U.Nonempty)
    {q : EuclideanSpace ℝ (Fin 2)} (hq : q ∉ convexHull ℝ U) :
    ∃ Φ : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2),
      Continuous Φ ∧ Φ q = circlePt 0 ∧ ∀ a ∈ U, Φ a ∈ openUnitDisk := by
  let K : Set (EuclideanSpace ℝ (Fin 2)) := convexHull ℝ U
  have hK_comp : IsCompact K := hU_comp.convexHull
  obtain ⟨f, u, hfK, hfq⟩ :=
    geometric_hahn_banach_closed_point (convex_convexHull ℝ U) hK_comp.isClosed hq
  let b₀ : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
  let b₁ : EuclideanSpace ℝ (Fin 2) := !₂[0, 1]
  let v : EuclideanSpace ℝ (Fin 2) := !₂[f b₀, f b₁]
  have hf_eq : ∀ z : EuclideanSpace ℝ (Fin 2), f z = inner ℝ v z := fun z ↦ by
    have hz : z = z 0 • b₀ + z 1 • b₁ := by
      ext i; fin_cases i <;> simp [b₀, b₁]
    conv_lhs => rw [hz]
    simp only [map_add, map_smul, smul_eq_mul]
    rw [inner_fin2_eq]
    simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  have hv_ne : v ≠ 0 := fun hv0 ↦ by
    obtain ⟨a₀, ha₀⟩ := hU_ne
    have hlt : f a₀ < f q := (hfK a₀ (subset_convexHull ℝ U ha₀)).trans hfq
    rw [hf_eq, hf_eq, hv0, inner_zero_left, inner_zero_left] at hlt
    exact lt_irrefl 0 hlt
  have hv_norm_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  let e₁ : EuclideanSpace ℝ (Fin 2) := ‖v‖⁻¹ • v
  have he₁_norm : ‖e₁‖ = 1 := by
    dsimp only [e₁]
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hv_norm_pos.ne']
  have he_sep : ∀ a ∈ U, inner ℝ e₁ a < inner ℝ e₁ q := fun a ha ↦ by
    have hlt : inner ℝ v a < inner ℝ v q := by
      rw [← hf_eq, ← hf_eq]
      exact (hfK a (subset_convexHull ℝ U ha)).trans hfq
    have hpos_inv : 0 < ‖v‖⁻¹ := inv_pos.mpr hv_norm_pos
    simpa [e₁, real_inner_smul_left] using mul_lt_mul_of_pos_left hlt hpos_inv
  have hcont_gap : ContinuousOn (fun a : EuclideanSpace ℝ (Fin 2) ↦ inner ℝ e₁ (q - a)) U :=
    ((innerSL ℝ e₁).continuous.comp (continuous_const.sub continuous_id)).continuousOn
  obtain ⟨a₁, ha₁U, ha₁_min⟩ := hU_comp.exists_isMinOn hU_ne hcont_gap
  let ε : ℝ := inner ℝ e₁ (q - a₁)
  have hε_pos : 0 < ε := by
    dsimp only [ε]
    rw [inner_sub_right, sub_pos]
    exact he_sep a₁ ha₁U
  have hcont_dist : ContinuousOn (fun a : EuclideanSpace ℝ (Fin 2) ↦ ‖a - q‖) U :=
    (continuous_id.sub continuous_const).norm.continuousOn
  obtain ⟨a₂, _, ha₂_max⟩ := hU_comp.exists_isMaxOn hU_ne hcont_dist
  let M : ℝ := ‖a₂ - q‖
  have hM_nonneg : 0 ≤ M := norm_nonneg _
  let R : ℝ := (M ^ 2 + 1) / (2 * ε)
  have hR_pos : 0 < R := div_pos (by positivity) (by positivity)
  let c : EuclideanSpace ℝ (Fin 2) := q - R • e₁
  let L := scaledFrameEquiv e₁ he₁_norm R hR_pos
  let Φ : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun z ↦ L (z - c)
      invFun := fun y ↦ L.symm y + c
      left_inv := fun z ↦ by simp
      right_inv := fun y ↦ by simp
      linear := L
      map_vadd' := fun p v' ↦ by
        change L ((v' + p) - c) = L v' + L (p - c)
        rw [show (v' + p) - c = v' + (p - c) by abel, map_add] }
  have hΦ_cont : Continuous Φ :=
    (continuous_scaledFrameEquiv e₁ he₁_norm R hR_pos).comp (continuous_id.sub continuous_const)
  refine ⟨Φ, hΦ_cont, ?_, ?_⟩
  · have hqc : q - c = R • e₁ := by dsimp [c]; abel
    have he₁₂ : inner ℝ (!₂[-e₁ 1, e₁ 0] : EuclideanSpace ℝ (Fin 2)) e₁ = 0 := by
      rw [inner_fin2_eq]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      ring
    ext i
    change (L (q - c)) i = circlePt 0 i
    rw [hqc]
    fin_cases i <;>
      simp [L, scaledFrameEquiv, he₁₂, he₁_norm, Real.cos_zero, Real.sin_zero, hR_pos.ne']
  · intro a haU
    rw [mem_openUnitDisk_iff]
    have hac_eq : a - c = (a - q) + R • e₁ := by dsimp [c]; abel
    have haq_le : ‖a - q‖ ≤ M := ha₂_max haU
    have hgap_ge : ε ≤ inner ℝ e₁ (q - a) := ha₁_min haU
    have hac_sq : ‖a - c‖ ^ 2 < R ^ 2 := by
      have hcross : inner ℝ (a - q) (R • e₁) = -(R * inner ℝ e₁ (q - a)) := by
        rw [real_inner_smul_right, real_inner_comm, ← mul_neg, ← inner_neg_right, neg_sub]
      have hself : ‖R • e₁‖ ^ 2 = R ^ 2 := by
        rw [norm_smul, Real.norm_of_nonneg hR_pos.le, he₁_norm, mul_one]
      have h2Rε : 2 * R * ε = M ^ 2 + 1 := by
        dsimp [R]
        field_simp [hε_pos.ne']
      have hM_sq : ‖a - q‖ ^ 2 ≤ M ^ 2 := by nlinarith [norm_nonneg (a - q)]
      have h2R_le : 2 * R * ε ≤ 2 * R * inner ℝ e₁ (q - a) :=
        mul_le_mul_of_nonneg_left hgap_ge (by positivity)
      rw [hac_eq, norm_add_sq_real, hcross, hself]
      linarith
    have hac_lt : ‖a - c‖ < R := by nlinarith [norm_nonneg (a - c)]
    change ‖L (a - c)‖ < 1
    rw [norm_scaledFrameEquiv, ← mul_inv_cancel₀ hR_pos.ne', mul_comm R R⁻¹]
    exact mul_lt_mul_of_pos_left hac_lt (inv_pos.mpr hR_pos)

/-- **Remark 1 (Pinned piercing point outside the convex hull)**: when $\mathcal{F}_0, \dots,
\mathcal{F}_5$ are finite families of compact, connected sets in $\mathbb{R}^2$ such that every
triple from three distinct families forms a tight triple, and $q \in \mathbb{R}^2$ lies outside
$\mathrm{conv}(\bigcup_j \bigcup \mathcal{F}_j)$, there exists $j$ such that $\mathcal{F}_j$ is
pierced by $3$ affine lines with at least one line passing through $q$. -/
theorem colorful_tight_triples_pierced_by_three_through_of_finite
    (F : Fin 6 → Set (Set (EuclideanSpace ℝ (Fin 2))))
    (hfin : ∀ j, (F j).Finite)
    (hcomp : ∀ j, ∀ S ∈ F j, IsCompact S)
    (hconn : ∀ j, ∀ S ∈ F j, IsConnected S)
    (htight : ∀ i₁ i₂ i₃ : Fin 6, i₁ < i₂ → i₂ < i₃ →
      ∀ A₁ ∈ F i₁, ∀ A₂ ∈ F i₂, ∀ A₃ ∈ F i₃, IsTightTriple A₁ A₂ A₃)
    {q : EuclideanSpace ℝ (Fin 2)}
    (hq : q ∉ convexHull ℝ (⋃ j : Fin 6, ⋃ S ∈ F j, S)) :
    ∃ j : Fin 6, IsPiercedByLinesThrough 3 q (F j) := by
  let U : Set (EuclideanSpace ℝ (Fin 2)) := ⋃ j : Fin 6, ⋃ S ∈ F j, S
  rcases U.eq_empty_or_nonempty with hU_empty | hU_ne
  · refine ⟨0, ?_⟩
    have hF0 : F 0 = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      intro S hS
      obtain ⟨x, hx⟩ := (hconn 0 S hS).nonempty
      have hxU : x ∈ U := Set.mem_iUnion.mpr ⟨0, Set.mem_iUnion₂.mpr ⟨S, hS, hx⟩⟩
      rw [hU_empty] at hxU
      exact hxU
    rw [hF0]
    exact isPiercedByLinesThrough_empty 3 q
  · have hU_comp : IsCompact U := isCompact_iUnion_fin_family hfin hcomp
    obtain ⟨Φ, hΦ_cont, hΦq, hΦU⟩ := exists_affineEquiv_map_unitDisk_and_circlePt hU_comp hU_ne hq
    let F' : Fin 6 → Set (Set (EuclideanSpace ℝ (Fin 2))) :=
      fun j ↦ (fun S ↦ (Φ : _ → _) '' S) '' F j
    have hcomp' : ∀ j, ∀ S' ∈ F' j, IsCompact S' := by
      rintro j _ ⟨S, hS, rfl⟩
      exact (hcomp j S hS).image hΦ_cont
    have hconn' : ∀ j, ∀ S' ∈ F' j, IsConnected S' := by
      rintro j _ ⟨S, hS, rfl⟩
      exact (hconn j S hS).image Φ hΦ_cont.continuousOn
    have htight' : ∀ i₁ i₂ i₃ : Fin 6, i₁ < i₂ → i₂ < i₃ →
        ∀ A₁ ∈ F' i₁, ∀ A₂ ∈ F' i₂, ∀ A₃ ∈ F' i₃, IsTightTriple A₁ A₂ A₃ := by
      rintro i₁ i₂ i₃ h12 h23 _ ⟨A₁, hA₁, rfl⟩ _ ⟨A₂, hA₂, rfl⟩ _ ⟨A₃, hA₃, rfl⟩
      exact (isTightTriple_image_iff Φ A₁ A₂ A₃).mpr
        (htight i₁ i₂ i₃ h12 h23 A₁ hA₁ A₂ hA₂ A₃ hA₃)
    have hsub' : ∀ j, ∀ S' ∈ F' j, S' ⊆ openUnitDisk := by
      rintro j _ ⟨S, hS, rfl⟩ z ⟨a, ha, rfl⟩
      exact hΦU a (Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion₂.mpr ⟨S, hS, ha⟩⟩)
    obtain ⟨j, hj⟩ :=
      colorful_tight_triples_pierced_by_three_through_unitDisk F' hcomp' hconn' htight' hsub'
    rw [← hΦq] at hj
    exact ⟨j, (isPiercedByLinesThrough_image_iff Φ 3 q (F j)).mp hj⟩

end PinnedOutsideConvexHull

/-! ### Colorful and monochromatic Eckhoff $T(4)$ theorems -/

section ColorfulT4

private lemma colorful_t4_pierced_by_two_unitDisk
    (F : Fin 4 → Set (Set (EuclideanSpace ℝ (Fin 2))))
    (hcomp : ∀ j, ∀ S ∈ F j, IsCompact S)
    (hconn : ∀ j, ∀ S ∈ F j, IsConnected S)
    (hsub : ∀ j, ∀ S ∈ F j, S ⊆ openUnitDisk)
    (htrans : ∀ A : Fin 4 → Set (EuclideanSpace ℝ (Fin 2)),
      (∀ j, A j ∈ F j) → HasLineTransversal (Set.range A)) :
    ∃ j : Fin 4, IsPiercedByLines 2 (F j) := by
  rcases circleRegion_kkm_or_piercedThrough (m := 2) (by decide) F hcomp hconn hsub with
    ⟨j, hj⟩ | ⟨π, p, S, hp, hp_pos, hSF, hSreg⟩
  · exact ⟨j, isPiercedByLines_of_isPiercedByLinesThrough hj⟩
  · exfalso
    let B : Fin 4 → Set (EuclideanSpace ℝ (Fin 2)) := fun j ↦ S (π.symm j)
    have hB : ∀ j, B j ∈ F j := fun j ↦ by
      have hmem := hSF (π.symm j)
      simpa using hmem
    have htr := htrans B hB
    rw [hasLineTransversal_iff] at htr
    obtain ⟨L, hL, hL_cov⟩ := htr
    obtain ⟨a, v, -, hL_eq⟩ := hL.exists_point_dir
    have hhit : ∀ i : Fin 4, ∃ s : ℝ, a + s • v ∈ S i := fun i ↦ by
      obtain ⟨z, hzS, hzL⟩ := hL_cov (S i) ⟨π i, by simp [B]⟩
      rw [hL_eq, Set.mem_range] at hzL
      obtain ⟨s, hs⟩ := hzL
      refine ⟨s, ?_⟩
      rw [← hs, vadd_eq_add, add_comm] at hzS
      exact hzS
    choose s hs using hhit
    exact not_line_transversal_of_circleRegion_four hp hp_pos hSreg ⟨a, v, s, hs⟩

private lemma colorful_t4_pierced_by_two_of_finite
    (F : Fin 4 → Set (Set (EuclideanSpace ℝ (Fin 2))))
    (hfin : ∀ j, (F j).Finite)
    (hcomp : ∀ j, ∀ S ∈ F j, IsCompact S)
    (hconn : ∀ j, ∀ S ∈ F j, IsConnected S)
    (htrans : ∀ A : Fin 4 → Set (EuclideanSpace ℝ (Fin 2)),
      (∀ j, A j ∈ F j) → HasLineTransversal (Set.range A)) :
    ∃ j : Fin 4, IsPiercedByLines 2 (F j) := by
  let U : Set (EuclideanSpace ℝ (Fin 2)) := ⋃ j : Fin 4, ⋃ S ∈ F j, S
  have hU_comp : IsCompact U := isCompact_iUnion_fin_family hfin hcomp
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_ball 0).mp hU_comp.isBounded
  let r : ℝ := max R 0 + 1
  have hr_pos : 0 < r := by positivity
  let e : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun z ↦ r⁻¹ • z
      invFun := fun z ↦ r • z
      left_inv := fun z ↦ by simp [smul_smul, hr_pos.ne']
      right_inv := fun z ↦ by simp [smul_smul, hr_pos.ne']
      linear :=
        { toFun := fun z ↦ r⁻¹ • z
          invFun := fun z ↦ r • z
          left_inv := fun z ↦ by simp [smul_smul, hr_pos.ne']
          right_inv := fun z ↦ by simp [smul_smul, hr_pos.ne']
          map_add' := fun _ _ ↦ smul_add _ _ _
          map_smul' := fun _ _ ↦ by simp [smul_smul, mul_comm] }
      map_vadd' := fun p v ↦ by simp [vadd_eq_add, smul_add] }
  have he_cont : Continuous e := continuous_const.smul continuous_id
  let F' : Fin 4 → Set (Set (EuclideanSpace ℝ (Fin 2))) :=
    fun j ↦ (fun S ↦ (e : _ → _) '' S) '' F j
  have hcomp' : ∀ j, ∀ S' ∈ F' j, IsCompact S' := by
    rintro j _ ⟨S, hS, rfl⟩
    exact (hcomp j S hS).image he_cont
  have hconn' : ∀ j, ∀ S' ∈ F' j, IsConnected S' := by
    rintro j _ ⟨S, hS, rfl⟩
    exact (hconn j S hS).image e he_cont.continuousOn
  have hsub' : ∀ j, ∀ S' ∈ F' j, S' ⊆ openUnitDisk := by
    rintro j _ ⟨S, hS, rfl⟩ z ⟨a, ha, rfl⟩
    have haU : a ∈ U := Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion₂.mpr ⟨S, hS, ha⟩⟩
    have ha_norm : ‖a‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hR haU
    have ha_lt_r : ‖a‖ < r := ha_norm.trans_le (by linarith [le_max_left R 0])
    rw [mem_openUnitDisk_iff]
    change ‖r⁻¹ • a‖ < 1
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le), ← mul_inv_cancel₀ hr_pos.ne',
      mul_comm r r⁻¹]
    exact mul_lt_mul_of_pos_left ha_lt_r (inv_pos.mpr hr_pos)
  have htrans' : ∀ B : Fin 4 → Set (EuclideanSpace ℝ (Fin 2)),
      (∀ j, B j ∈ F' j) → HasLineTransversal (Set.range B) := by
    intro B hB
    choose A hAF hAB using hB
    have hrange : Set.range B = (fun S ↦ (e : _ → _) '' S) '' Set.range A := by
      ext T
      simp only [Set.mem_range, Set.mem_image, exists_exists_eq_and]
      exact ⟨fun ⟨j, hj⟩ ↦ ⟨j, hj ▸ hAB j⟩, fun ⟨j, hj⟩ ↦ ⟨j, hj ▸ (hAB j).symm⟩⟩
    rw [hrange]
    exact (hasLineTransversal_image_iff e (Set.range A)).mpr (htrans A hAF)
  obtain ⟨j, hj⟩ := colorful_t4_pierced_by_two_unitDisk F' hcomp' hconn' hsub' htrans'
  exact ⟨j, (isPiercedByLines_image_iff e 2 (F j)).mp hj⟩

/-- **Colorful Eckhoff $T(4)$ theorem**: let $\mathcal{F}_0, \mathcal{F}_1, \mathcal{F}_2,
\mathcal{F}_3$ be families of compact, connected sets in $\mathbb{R}^2$ such that every choice of
four sets, one from each $\mathcal{F}_j$, admits a line transversal. Then some $\mathcal{F}_j$
is pierced by $2$ affine lines. -/
theorem colorful_t4_pierced_by_two
    (F : Fin 4 → Set (Set (EuclideanSpace ℝ (Fin 2))))
    (hcomp : ∀ j, ∀ S ∈ F j, IsCompact S)
    (hconn : ∀ j, ∀ S ∈ F j, IsConnected S)
    (htrans : ∀ A : Fin 4 → Set (EuclideanSpace ℝ (Fin 2)),
      (∀ j, A j ∈ F j) → HasLineTransversal (Set.range A)) :
    ∃ j : Fin 4, IsPiercedByLines 2 (F j) := by
  by_contra hnot
  push Not at hnot
  have hex : ∀ j : Fin 4, ∃ G : Finset (Set (EuclideanSpace ℝ (Fin 2))),
      (G : Set (Set (EuclideanSpace ℝ (Fin 2)))) ⊆ F j ∧
      ¬ IsPiercedByLines 2 (G : Set (Set (EuclideanSpace ℝ (Fin 2)))) := fun j ↦ by
    by_contra hfin_pierce
    push Not at hfin_pierce
    exact hnot j (isPiercedByLines_of_forall_finset (hcomp j) hfin_pierce)
  choose G hGsub hGnot using hex
  obtain ⟨j, hj⟩ := colorful_t4_pierced_by_two_of_finite (fun j ↦ (G j : Set _))
    (fun j ↦ Finset.finite_toSet (G j))
    (fun j S hS ↦ hcomp j S (hGsub j hS))
    (fun j S hS ↦ hconn j S (hGsub j hS))
    (fun A hA ↦ htrans A fun j ↦ hGsub j (hA j))
  exact hGnot j hj

/-- **Colorful Eckhoff $T(4)$ theorem (line-piercing number)**: let $\mathcal{F}_0,
\mathcal{F}_1, \mathcal{F}_2, \mathcal{F}_3$ be families of compact, connected sets in
$\mathbb{R}^2$ such that every collection of four sets, one from each $\mathcal{F}_j$, has a
line transversal. Then for some $j$, $\mathcal{F}_j$ has line-piercing number at most $2$. -/
theorem colorful_t4_linePiercingNumber_le_two
    (F : Fin 4 → Set (Set (EuclideanSpace ℝ (Fin 2))))
    (hcomp : ∀ j, ∀ S ∈ F j, IsCompact S)
    (hconn : ∀ j, ∀ S ∈ F j, IsConnected S)
    (htrans : ∀ A : Fin 4 → Set (EuclideanSpace ℝ (Fin 2)),
      (∀ j, A j ∈ F j) → HasLineTransversal (Set.range A)) :
    ∃ j : Fin 4, linePiercingNumber (F j) ≤ 2 :=
  Exists.imp (fun _ ↦ linePiercingNumber_le_of_isPiercedByLines)
    (colorful_t4_pierced_by_two F hcomp hconn htrans)

/-- **Eckhoff $T(4)$ theorem (monochromatic corollary)**: every family of compact, connected sets
in $\mathbb{R}^2$ with property $T(4)$ is pierced by $2$ affine lines. -/
theorem propertyT_four_pierced_by_two
    (F : Set (Set (EuclideanSpace ℝ (Fin 2))))
    (hcomp : ∀ S ∈ F, IsCompact S)
    (hconn : ∀ S ∈ F, IsConnected S)
    (hT : HasPropertyT 4 F) :
    IsPiercedByLines 2 F := by
  classical
  have htrans : ∀ A : Fin 4 → Set (EuclideanSpace ℝ (Fin 2)),
      (∀ j, A j ∈ F) → HasLineTransversal (Set.range A) := fun A hA ↦ by
    let G : Finset (Set (EuclideanSpace ℝ (Fin 2))) := Finset.univ.image A
    have hG_eq : (G : Set (Set (EuclideanSpace ℝ (Fin 2)))) = Set.range A := by
      ext S; simp [G]
    have hG_sub : (G : Set (Set (EuclideanSpace ℝ (Fin 2)))) ⊆ F := by
      rw [hG_eq]
      rintro _ ⟨j, rfl⟩
      exact hA j
    have hG_card : G.card ≤ 4 := Finset.card_image_le.trans (by simp)
    rw [← hG_eq]
    rw [hasPropertyT_iff] at hT
    exact hT G hG_sub hG_card
  obtain ⟨_, hj⟩ := colorful_t4_pierced_by_two (fun _ : Fin 4 ↦ F)
    (fun _ S hS ↦ hcomp S hS) (fun _ S hS ↦ hconn S hS) htrans
  exact hj

/-- **Eckhoff $T(4)$ theorem (monochromatic line-piercing number corollary)**: every family of
compact, connected sets in $\mathbb{R}^2$ with property $T(4)$ has line-piercing number at most
$2$. -/
theorem propertyT_four_linePiercingNumber_le_two
    (F : Set (Set (EuclideanSpace ℝ (Fin 2))))
    (hcomp : ∀ S ∈ F, IsCompact S)
    (hconn : ∀ S ∈ F, IsConnected S)
    (hT : HasPropertyT 4 F) :
    linePiercingNumber F ≤ 2 :=
  linePiercingNumber_le_of_isPiercedByLines (propertyT_four_pierced_by_two F hcomp hconn hT)

/-- Concrete intended-domain witness for `Papers.arxiv_2103_05565.colorful_t4_pierced_by_two`,
consisting of four families of pairwise disjoint non-singleton closed line segments in
$\mathbb{R}^2$. -/
def colorfulT4Witness : Fin 4 → Set (Set (EuclideanSpace ℝ (Fin 2)))
  | 0 => {segment ℝ !₂[1, 0] !₂[2, 0], segment ℝ !₂[3, 0] !₂[4, 0], segment ℝ !₂[0, 1] !₂[0, 2]}
  | 1 => {segment ℝ !₂[10, 0] !₂[10, 2], segment ℝ !₂[11, 0] !₂[11, 2]}
  | 2 => {segment ℝ !₂[12, 0] !₂[12, 2], segment ℝ !₂[13, 0] !₂[13, 2]}
  | 3 => {segment ℝ !₂[14, 0] !₂[14, 2], segment ℝ !₂[15, 0] !₂[15, 2]}

private lemma isCompact_segment_fin2 (p q : EuclideanSpace ℝ (Fin 2)) :
    IsCompact (segment ℝ p q) := by
  rw [← convexHull_pair]
  exact ((Set.finite_singleton q).insert p).isCompact_convexHull ℝ

private lemma isConnected_segment_fin2 (p q : EuclideanSpace ℝ (Fin 2)) :
    IsConnected (segment ℝ p q) :=
  (convex_segment p q).isConnected ⟨p, left_mem_segment ℝ p q⟩

private lemma nonSingleton_segment_fin2 {p q : EuclideanSpace ℝ (Fin 2)} (hpq : p ≠ q) :
    ∃ x ∈ segment ℝ p q, ∃ y ∈ segment ℝ p q, x ≠ y :=
  ⟨p, left_mem_segment ℝ p q, q, right_mem_segment ℝ p q, hpq⟩

private lemma mid_mem_vertical_segment (x₀ : ℝ) :
    (!₂[x₀, 1] : EuclideanSpace ℝ (Fin 2)) ∈ segment ℝ !₂[x₀, 0] !₂[x₀, 2] := by
  refine ⟨(1 : ℝ) / 2, (1 : ℝ) / 2, by norm_num, by norm_num, by norm_num, ?_⟩
  ext i
  fin_cases i
  · simp; ring
  · simp

private lemma colorfulT4Witness_isCompact :
    ∀ j, ∀ S ∈ colorfulT4Witness j, IsCompact S := by
  intro j S hS
  fin_cases j <;>
    (simp only [colorfulT4Witness, Set.mem_insert_iff, Set.mem_singleton_iff] at hS
     rcases hS with rfl | rfl | rfl <;> exact isCompact_segment_fin2 _ _)

private lemma colorfulT4Witness_isConnected :
    ∀ j, ∀ S ∈ colorfulT4Witness j, IsConnected S := by
  intro j S hS
  fin_cases j <;>
    (simp only [colorfulT4Witness, Set.mem_insert_iff, Set.mem_singleton_iff] at hS
     rcases hS with rfl | rfl | rfl <;> exact isConnected_segment_fin2 _ _)

private lemma colorfulT4Witness_nonSingleton :
    ∀ j, ∀ S ∈ colorfulT4Witness j, ∃ x ∈ S, ∃ y ∈ S, x ≠ y := by
  have hne : ∀ a₀ a₁ b₀ b₁ : ℝ, (a₀ ≠ b₀ ∨ a₁ ≠ b₁) →
      (!₂[a₀, a₁] : EuclideanSpace ℝ (Fin 2)) ≠ !₂[b₀, b₁] := fun a₀ a₁ b₀ b₁ hab h ↦ by
    rcases hab with h0 | h1
    · exact h0 (by simpa using congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h)
    · exact h1 (by simpa using congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) h)
  intro j S hS
  fin_cases j
  · rcases hS with rfl | rfl | rfl
    · exact nonSingleton_segment_fin2 (hne 1 0 2 0 (Or.inl (by norm_num)))
    · exact nonSingleton_segment_fin2 (hne 3 0 4 0 (Or.inl (by norm_num)))
    · exact nonSingleton_segment_fin2 (hne 0 1 0 2 (Or.inr (by norm_num)))
  · rcases hS with rfl | rfl
    · exact nonSingleton_segment_fin2 (hne 10 0 10 2 (Or.inr (by norm_num)))
    · exact nonSingleton_segment_fin2 (hne 11 0 11 2 (Or.inr (by norm_num)))
  · rcases hS with rfl | rfl
    · exact nonSingleton_segment_fin2 (hne 12 0 12 2 (Or.inr (by norm_num)))
    · exact nonSingleton_segment_fin2 (hne 13 0 13 2 (Or.inr (by norm_num)))
  · rcases hS with rfl | rfl
    · exact nonSingleton_segment_fin2 (hne 14 0 14 2 (Or.inr (by norm_num)))
    · exact nonSingleton_segment_fin2 (hne 15 0 15 2 (Or.inr (by norm_num)))

private lemma colorfulT4Witness_hasLineTransversal :
    ∀ A : Fin 4 → Set (EuclideanSpace ℝ (Fin 2)),
      (∀ j, A j ∈ colorfulT4Witness j) → HasLineTransversal (Set.range A) := by
  intro A hA
  let u : EuclideanSpace ℝ (Fin 2) := !₂[0, 1]
  have hu : u ≠ 0 := fun hu0 ↦ by
    have h1 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) hu0
    simp [u] at h1
  obtain ⟨L₀, hL₀, hL₀_eq⟩ := isAffineLine_setOf_inner_eq hu 0
  obtain ⟨L₁, hL₁, hL₁_eq⟩ := isAffineLine_setOf_inner_eq hu 1
  have hL₀_mem : ∀ x₀ : ℝ, (!₂[x₀, 0] : EuclideanSpace ℝ (Fin 2)) ∈ (L₀ : Set _) := fun x₀ ↦ by
    rw [hL₀_eq, Set.mem_ofPred_eq, inner_fin2_eq]
    simp [u]
  have hL₁_mem : ∀ x₀ : ℝ, (!₂[x₀, 1] : EuclideanSpace ℝ (Fin 2)) ∈ (L₁ : Set _) := fun x₀ ↦ by
    rw [hL₁_eq, Set.mem_ofPred_eq, inner_fin2_eq]
    simp [u]
  have hvert : ∀ x₀ : ℝ,
      (segment ℝ !₂[x₀, 0] !₂[x₀, 2] ∩ (L₀ : Set _)).Nonempty ∧
      (segment ℝ !₂[x₀, 0] !₂[x₀, 2] ∩ (L₁ : Set _)).Nonempty := fun x₀ ↦
    ⟨⟨!₂[x₀, 0], left_mem_segment ℝ _ _, hL₀_mem x₀⟩,
      ⟨!₂[x₀, 1], mid_mem_vertical_segment x₀, hL₁_mem x₀⟩⟩
  have hhit_tail : ∀ j : Fin 4, j ≠ 0 →
      (A j ∩ (L₀ : Set _)).Nonempty ∧ (A j ∩ (L₁ : Set _)).Nonempty := by
    intro j hj
    have hj_mem := hA j
    fin_cases j
    · exact absurd rfl hj
    · rcases hj_mem with h | h <;> rw [h] <;> exact hvert _
    · rcases hj_mem with h | h <;> rw [h] <;> exact hvert _
    · rcases hj_mem with h | h <;> rw [h] <;> exact hvert _
  have hA0 := hA 0
  simp only [colorfulT4Witness, Set.mem_insert_iff, Set.mem_singleton_iff] at hA0
  rw [hasLineTransversal_iff]
  rcases hA0 with h0 | h0 | h0
  · refine ⟨L₀, hL₀, ?_⟩
    rintro _ ⟨j, rfl⟩
    by_cases hj : j = 0
    · subst hj; exact ⟨!₂[1, 0], h0 ▸ left_mem_segment ℝ _ _, hL₀_mem 1⟩
    · exact (hhit_tail j hj).1
  · refine ⟨L₀, hL₀, ?_⟩
    rintro _ ⟨j, rfl⟩
    by_cases hj : j = 0
    · subst hj; exact ⟨!₂[3, 0], h0 ▸ left_mem_segment ℝ _ _, hL₀_mem 3⟩
    · exact (hhit_tail j hj).1
  · refine ⟨L₁, hL₁, ?_⟩
    rintro _ ⟨j, rfl⟩
    by_cases hj : j = 0
    · subst hj; exact ⟨!₂[0, 1], h0 ▸ left_mem_segment ℝ _ _, hL₁_mem 0⟩
    · exact (hhit_tail j hj).2

private lemma not_isPiercedByLines_one_colorfulT4Witness_zero :
    ¬ IsPiercedByLines 1 (colorfulT4Witness 0) := by
  rw [isPiercedByLines_iff]
  rintro ⟨L, hL, hcov⟩
  obtain ⟨u, hu, c, hL_eq⟩ := (hL 0).exists_inner_eq
  have hhit₁ : (segment ℝ (!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) !₂[2, 0] ∩
      (L 0 : Set _)).Nonempty := by
    obtain ⟨i, hi⟩ := hcov (segment ℝ (!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) !₂[2, 0])
      (by simp [colorfulT4Witness])
    rwa [Fin.eq_zero i] at hi
  have hhit₂ : (segment ℝ (!₂[(3 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) !₂[4, 0] ∩
      (L 0 : Set _)).Nonempty := by
    obtain ⟨i, hi⟩ := hcov (segment ℝ (!₂[(3 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) !₂[4, 0])
      (by simp [colorfulT4Witness])
    rwa [Fin.eq_zero i] at hi
  have hhit₃ : (segment ℝ (!₂[(0 : ℝ), 1] : EuclideanSpace ℝ (Fin 2)) !₂[0, 2] ∩
      (L 0 : Set _)).Nonempty := by
    obtain ⟨i, hi⟩ := hcov (segment ℝ (!₂[(0 : ℝ), 1] : EuclideanSpace ℝ (Fin 2)) !₂[0, 2])
      (by simp [colorfulT4Witness])
    rwa [Fin.eq_zero i] at hi
  have hcoord : ∀ {p₁ p₂ : EuclideanSpace ℝ (Fin 2)} {z : EuclideanSpace ℝ (Fin 2)}
      (hz : z ∈ segment ℝ p₁ p₂), ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a + b = 1 ∧
      z 0 = a * p₁ 0 + b * p₂ 0 ∧ z 1 = a * p₁ 1 + b * p₂ 1 := by
    rintro p₁ p₂ z ⟨a, b, ha, hb, hab, hz⟩
    refine ⟨a, b, ha, hb, hab, ?_, ?_⟩
    · rw [← hz]; simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    · rw [← hz]; simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  obtain ⟨z₁, hz₁, hz₁L⟩ := hhit₁
  obtain ⟨z₂, hz₂, hz₂L⟩ := hhit₂
  obtain ⟨z₃, hz₃, hz₃L⟩ := hhit₃
  obtain ⟨a₁, b₁, ha₁, hb₁, hab₁, hz₁_0, hz₁_1⟩ := hcoord hz₁
  obtain ⟨a₂, b₂, ha₂, hb₂, hab₂, hz₂_0, hz₂_1⟩ := hcoord hz₂
  obtain ⟨a₃, b₃, ha₃, hb₃, hab₃, hz₃_0, hz₃_1⟩ := hcoord hz₃
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    mul_zero, mul_one, add_zero] at hz₁_0 hz₁_1 hz₂_0 hz₂_1 hz₃_0 hz₃_1
  rw [hL_eq, Set.mem_ofPred_eq, inner_fin2_eq] at hz₁L hz₂L hz₃L
  have hz₁_le : z₁ 0 ≤ 2 := by linarith
  have hz₂_ge : 3 ≤ z₂ 0 := by linarith
  have hz₃_ge : 1 ≤ z₃ 1 := by linarith
  rw [hz₁_1, mul_zero, add_zero] at hz₁L
  rw [hz₂_1, mul_zero, add_zero] at hz₂L
  rw [hz₃_0, mul_zero, zero_add] at hz₃L
  have hu0 : u 0 = 0 := by nlinarith
  rw [hu0, zero_mul] at hz₁L
  have hc : c = 0 := hz₁L.symm
  rw [hc] at hz₃L
  have hu1 : u 1 = 0 := (mul_eq_zero.mp hz₃L).resolve_right (by linarith)
  apply hu
  ext i; fin_cases i <;> simp [hu0, hu1]

private lemma mem_vertical_segment_coord0 {x₀ : ℝ} {z : EuclideanSpace ℝ (Fin 2)}
    (hz : z ∈ segment ℝ !₂[x₀, 0] !₂[x₀, 2]) : z 0 = x₀ := by
  rcases hz with ⟨a, b, -, -, hab, rfl⟩
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero]
  linear_combination x₀ * hab

private lemma colorfulT4Witness_ne_of_lt {i j : Fin 4} (hij : i < j) :
    colorfulT4Witness i ≠ colorfulT4Witness j := by
  intro h
  have check_pair : ∀ {p q : EuclideanSpace ℝ (Fin 2)} {x₁ x₂ : ℝ},
      segment ℝ p q ∈ colorfulT4Witness i →
      colorfulT4Witness j =
        {segment ℝ !₂[x₁, 0] !₂[x₁, 2], segment ℝ !₂[x₂, 0] !₂[x₂, 2]} →
      p 0 ≠ x₁ → p 0 ≠ x₂ → False := by
    intro p q x₁ x₂ hmem hj hx₁ hx₂
    rw [h, hj] at hmem
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    have hp := left_mem_segment ℝ p q
    rcases hmem with hS | hS <;> rw [hS] at hp
    · exact hx₁ (mem_vertical_segment_coord0 hp)
    · exact hx₂ (mem_vertical_segment_coord0 hp)
  fin_cases i <;> fin_cases j <;>
    first
    | exact absurd hij (by decide)
    | exact check_pair (Set.mem_insert _ _) rfl
        (by simp only [Matrix.cons_val_zero]; norm_num)
        (by simp only [Matrix.cons_val_zero]; norm_num)

private lemma colorfulT4Witness_pairwise_ne :
    ∀ i j : Fin 4, i ≠ j → colorfulT4Witness i ≠ colorfulT4Witness j := fun _ _ hij ↦
  (lt_or_gt_of_ne hij).elim colorfulT4Witness_ne_of_lt fun h ↦
    (colorfulT4Witness_ne_of_lt h).symm

/-- Every set in `Papers.arxiv_2103_05565.colorfulT4Witness` is non-singleton, compact, and
connected, the four families are pairwise distinct, every transversal selection admits a line
transversal, and `colorfulT4Witness 0` is not $1$-pierceable while some family is $2$-pierceable
by `Papers.arxiv_2103_05565.colorful_t4_pierced_by_two`. -/
theorem colorfulT4Witness_nonVacuous_and_tight :
    (∀ j, ∀ S ∈ colorfulT4Witness j, IsCompact S ∧ IsConnected S ∧
      ∃ x ∈ S, ∃ y ∈ S, x ≠ y) ∧
    (∀ i j : Fin 4, i ≠ j → colorfulT4Witness i ≠ colorfulT4Witness j) ∧
    (∀ A : Fin 4 → Set (EuclideanSpace ℝ (Fin 2)),
      (∀ j, A j ∈ colorfulT4Witness j) → HasLineTransversal (Set.range A)) ∧
    ¬ IsPiercedByLines 1 (colorfulT4Witness 0) ∧
    ∃ j : Fin 4, IsPiercedByLines 2 (colorfulT4Witness j) :=
  ⟨fun j S hS ↦ ⟨colorfulT4Witness_isCompact j S hS, colorfulT4Witness_isConnected j S hS,
      colorfulT4Witness_nonSingleton j S hS⟩,
    colorfulT4Witness_pairwise_ne,
    colorfulT4Witness_hasLineTransversal,
    not_isPiercedByLines_one_colorfulT4Witness_zero,
    colorful_t4_pierced_by_two colorfulT4Witness colorfulT4Witness_isCompact
      colorfulT4Witness_isConnected colorfulT4Witness_hasLineTransversal⟩

end ColorfulT4

/-! ### Dropping compactness for finite connected families -/

section FiniteNonCompact

private lemma exists_finset_witness_of_isTightTriple
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    {A B C : Set E} (h : IsTightTriple A B C) :
    ∃ T : Finset E, ∀ {X : Finset E}, T ⊆ X →
      IsTightTriple (convexHull ℝ (A ∩ (X : Set E))) (convexHull ℝ (B ∩ (X : Set E)))
        (convexHull ℝ (C ∩ (X : Set E))) := by
  classical
  rw [isTightTriple_iff] at h
  obtain ⟨w, ⟨hwAB, hwAC⟩, hwBC⟩ := h
  rw [convexHull_eq_union_convexHull_finite_subsets, Set.mem_iUnion₂] at hwAB hwAC hwBC
  obtain ⟨T₁₂, hT₁₂_sub, hwT₁₂⟩ := hwAB
  obtain ⟨T₁₃, hT₁₃_sub, hwT₁₃⟩ := hwAC
  obtain ⟨T₂₃, hT₂₃_sub, hwT₂₃⟩ := hwBC
  refine ⟨T₁₂ ∪ T₁₃ ∪ T₂₃, fun {X} hTX ↦ ?_⟩
  have h12 : (T₁₂ : Set E) ⊆ convexHull ℝ (A ∩ (X : Set E)) ∪ convexHull ℝ (B ∩ (X : Set E)) := by
    intro z hz
    have hzX : z ∈ (X : Set E) := Finset.mem_coe.mpr (hTX (Finset.mem_union_left _
      (Finset.mem_union_left _ (Finset.mem_coe.mp hz))))
    rcases hT₁₂_sub hz with hzA | hzB
    · exact Or.inl (subset_convexHull ℝ _ ⟨hzA, hzX⟩)
    · exact Or.inr (subset_convexHull ℝ _ ⟨hzB, hzX⟩)
  have h13 : (T₁₃ : Set E) ⊆ convexHull ℝ (A ∩ (X : Set E)) ∪ convexHull ℝ (C ∩ (X : Set E)) := by
    intro z hz
    have hzX : z ∈ (X : Set E) := Finset.mem_coe.mpr (hTX (Finset.mem_union_left _
      (Finset.mem_union_right _ (Finset.mem_coe.mp hz))))
    rcases hT₁₃_sub hz with hzA | hzC
    · exact Or.inl (subset_convexHull ℝ _ ⟨hzA, hzX⟩)
    · exact Or.inr (subset_convexHull ℝ _ ⟨hzC, hzX⟩)
  have h23 : (T₂₃ : Set E) ⊆ convexHull ℝ (B ∩ (X : Set E)) ∪ convexHull ℝ (C ∩ (X : Set E)) := by
    intro z hz
    have hzX : z ∈ (X : Set E) := Finset.mem_coe.mpr (hTX (Finset.mem_union_right _
      (Finset.mem_coe.mp hz)))
    rcases hT₂₃_sub hz with hzB | hzC
    · exact Or.inl (subset_convexHull ℝ _ ⟨hzB, hzX⟩)
    · exact Or.inr (subset_convexHull ℝ _ ⟨hzC, hzX⟩)
  rw [isTightTriple_iff]
  exact ⟨w, ⟨convexHull_mono h12 hwT₁₂, convexHull_mono h13 hwT₁₃⟩, convexHull_mono h23 hwT₂₃⟩

/-- **Remark 2 (Dropping compactness when each family is finite)**: let $\mathcal{F}_0, \dots,
\mathcal{F}_5$ be finite families of connected sets in $\mathbb{R}^2$ (with no compactness
hypothesis) such that every triple from three distinct families forms a tight triple. Then there
exists $j$ such that $\mathcal{F}_j$ is pierced by $3$ affine lines. -/
theorem colorful_tight_triples_pierced_by_three_of_finite_connected
    (F : Fin 6 → Set (Set (EuclideanSpace ℝ (Fin 2))))
    (hfin : ∀ j, (F j).Finite)
    (hconn : ∀ j, ∀ S ∈ F j, IsConnected S)
    (htight : ∀ i₁ i₂ i₃ : Fin 6, i₁ < i₂ → i₂ < i₃ →
      ∀ A₁ ∈ F i₁, ∀ A₂ ∈ F i₂, ∀ A₃ ∈ F i₃, IsTightTriple A₁ A₂ A₃) :
    ∃ j : Fin 6, IsPiercedByLines 3 (F j) := by
  classical
  let Fj : Fin 6 → Finset (Set (EuclideanSpace ℝ (Fin 2))) := fun j ↦ (hfin j).toFinset
  let pickPt : Set (EuclideanSpace ℝ (Fin 2)) → EuclideanSpace ℝ (Fin 2) :=
    fun S ↦ if h : S.Nonempty then h.some else 0
  let tripleWitness : Set (EuclideanSpace ℝ (Fin 2)) → Set (EuclideanSpace ℝ (Fin 2)) →
      Set (EuclideanSpace ℝ (Fin 2)) → Finset (EuclideanSpace ℝ (Fin 2)) := fun A B C ↦
    if h : IsTightTriple A B C then (exists_finset_witness_of_isTightTriple h).choose else ∅
  let X₀ : Finset (EuclideanSpace ℝ (Fin 2)) :=
    Finset.univ.biUnion fun j : Fin 6 ↦ (Fj j).image pickPt
  let X₁ : Finset (EuclideanSpace ℝ (Fin 2)) :=
    Finset.univ.biUnion fun i₁ : Fin 6 ↦ Finset.univ.biUnion fun i₂ : Fin 6 ↦
      Finset.univ.biUnion fun i₃ : Fin 6 ↦ (Fj i₁).biUnion fun A₁ ↦
        (Fj i₂).biUnion fun A₂ ↦ (Fj i₃).biUnion fun A₃ ↦ tripleWitness A₁ A₂ A₃
  let X : Finset (EuclideanSpace ℝ (Fin 2)) := X₀ ∪ X₁
  let F' : Fin 6 → Set (Set (EuclideanSpace ℝ (Fin 2))) :=
    fun j ↦ (fun S ↦ convexHull ℝ (S ∩ (X : Set _))) '' F j
  have hfin' : ∀ j, (F' j).Finite := fun j ↦ (hfin j).image _
  have hcomp' : ∀ j, ∀ S' ∈ F' j, IsCompact S' := by
    rintro j _ ⟨S, -, rfl⟩
    exact (X.finite_toSet.subset Set.inter_subset_right).isCompact_convexHull ℝ
  have hconn' : ∀ j, ∀ S' ∈ F' j, IsConnected S' := by
    rintro j _ ⟨S, hS, rfl⟩
    have hSne : S.Nonempty := (hconn j S hS).nonempty
    have hptS : pickPt S ∈ S := by
      simp only [pickPt, hSne, ↓reduceDIte]
      exact hSne.some_mem
    have hptX : pickPt S ∈ (X : Set (EuclideanSpace ℝ (Fin 2))) := by
      refine Finset.mem_coe.mpr (Finset.mem_union_left _ ?_)
      refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, Finset.mem_image.mpr ?_⟩
      exact ⟨S, (hfin j).mem_toFinset.mpr hS, rfl⟩
    exact (convex_convexHull ℝ _).isConnected ⟨pickPt S, subset_convexHull ℝ _ ⟨hptS, hptX⟩⟩
  have htight' : ∀ i₁ i₂ i₃ : Fin 6, i₁ < i₂ → i₂ < i₃ →
      ∀ A₁' ∈ F' i₁, ∀ A₂' ∈ F' i₂, ∀ A₃' ∈ F' i₃, IsTightTriple A₁' A₂' A₃' := by
    rintro i₁ i₂ i₃ h12 h23 _ ⟨A₁, hA₁, rfl⟩ _ ⟨A₂, hA₂, rfl⟩ _ ⟨A₃, hA₃, rfl⟩
    have hT : IsTightTriple A₁ A₂ A₃ := htight i₁ i₂ i₃ h12 h23 A₁ hA₁ A₂ hA₂ A₃ hA₃
    have hsubX : (exists_finset_witness_of_isTightTriple hT).choose ⊆ X := by
      refine Finset.Subset.trans ?_ Finset.subset_union_right
      have heq : tripleWitness A₁ A₂ A₃ = (exists_finset_witness_of_isTightTriple hT).choose := by
        dsimp only [tripleWitness]
        split_ifs
        rfl
      intro z hz
      rw [← heq] at hz
      exact Finset.mem_biUnion.mpr ⟨i₁, Finset.mem_univ _,
        Finset.mem_biUnion.mpr ⟨i₂, Finset.mem_univ _,
          Finset.mem_biUnion.mpr ⟨i₃, Finset.mem_univ _,
            Finset.mem_biUnion.mpr ⟨A₁, (hfin i₁).mem_toFinset.mpr hA₁,
              Finset.mem_biUnion.mpr ⟨A₂, (hfin i₂).mem_toFinset.mpr hA₂,
                Finset.mem_biUnion.mpr ⟨A₃, (hfin i₃).mem_toFinset.mpr hA₃, hz⟩⟩⟩⟩⟩⟩
    exact (exists_finset_witness_of_isTightTriple hT).choose_spec hsubX
  let U' : Set (EuclideanSpace ℝ (Fin 2)) := ⋃ j : Fin 6, ⋃ S' ∈ F' j, S'
  have hU'_comp : IsCompact U' := isCompact_iUnion_fin_family hfin' hcomp'
  have hK'_comp : IsCompact (convexHull ℝ U') := hU'_comp.convexHull
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_ball 0).mp hK'_comp.isBounded
  let q : EuclideanSpace ℝ (Fin 2) := !₂[max R 0 + 1, 0]
  have hq : q ∉ convexHull ℝ U' := fun hqK ↦ by
    have hball : ‖q‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hR hqK
    have hq_norm : ‖q‖ = max R 0 + 1 := by
      have hsq : ‖q‖ ^ 2 = (max R 0 + 1) ^ 2 := by
        rw [norm_sq_fin2_eq]
        simp [q]
      nlinarith [norm_nonneg q, le_max_right R 0]
    linarith [le_max_left R 0]
  obtain ⟨j, hj⟩ :=
    colorful_tight_triples_pierced_by_three_through_of_finite F' hfin' hcomp' hconn' htight' hq
  have hj_lines := isPiercedByLines_of_isPiercedByLinesThrough hj
  rw [isPiercedByLines_iff] at hj_lines
  obtain ⟨L, hL, hcov⟩ := hj_lines
  refine ⟨j, ?_⟩
  rw [isPiercedByLines_iff]
  refine ⟨L, hL, fun S hS ↦ ?_⟩
  obtain ⟨i, hi⟩ := hcov (convexHull ℝ (S ∩ (X : Set _))) ⟨S, hS, rfl⟩
  have hconv_hit : (convexHull ℝ S ∩ (L i : Set _)).Nonempty :=
    hi.mono (Set.inter_subset_inter_left _ (convexHull_mono Set.inter_subset_left))
  exact ⟨i, nonempty_inter_of_nonempty_inter_convexHull (hconn j S hS) (hL i) hconv_hit⟩

/-- **Remark 2 (Dropping compactness when each family is finite, line-piercing number)**: let
$\mathcal{F}_0, \dots, \mathcal{F}_5$ be finite families of connected sets in $\mathbb{R}^2$ (with
no compactness hypothesis) such that every triple from three distinct families forms a tight triple.
Then there exists $j$ such that $\mathcal{F}_j$ has line-piercing number at most $3$. -/
theorem colorful_tight_triples_linePiercingNumber_le_three_of_finite_connected
    (F : Fin 6 → Set (Set (EuclideanSpace ℝ (Fin 2))))
    (hfin : ∀ j, (F j).Finite)
    (hconn : ∀ j, ∀ S ∈ F j, IsConnected S)
    (htight : ∀ i₁ i₂ i₃ : Fin 6, i₁ < i₂ → i₂ < i₃ →
      ∀ A₁ ∈ F i₁, ∀ A₂ ∈ F i₂, ∀ A₃ ∈ F i₃, IsTightTriple A₁ A₂ A₃) :
    ∃ j : Fin 6, linePiercingNumber (F j) ≤ 3 :=
  Exists.imp (fun _ ↦ linePiercingNumber_le_of_isPiercedByLines)
    (colorful_tight_triples_pierced_by_three_of_finite_connected F hfin hconn htight)

end FiniteNonCompact

end Papers.arxiv_2103_05565
