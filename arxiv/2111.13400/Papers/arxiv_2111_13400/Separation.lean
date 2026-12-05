module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Markus Leitner, Ivana Ljubić, Michele
   Monaci, Markus Sinnl, Kübra Tanınmış, "An Exact Method for Fortification Games",
   arXiv:2111.13400, https://arxiv.org/abs/2111.13400, DOI:
   https://doi.org/10.1016/j.ejor.2022.10.038. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Extreme
public import Papers.arxiv_2111_13400.FortificationCut

import Mathlib.Analysis.Convex.Strict.Extreme

/-!
# Three-Level 0-1 Fortification Games: Separation of Fortification Cuts

Separation models `(SEP)` and `(SEP-L)` for fortification cuts and the optimal attacker response
check from Section 2.4 (*Separation of Fortification Cuts*) and Section 3.2 of Markus Leitner,
Ivana Ljubić, Michele Monaci, Markus Sinnl, and Kübra Tanınmış, *An Exact Method for Fortification
Games* (`arXiv:2111.13400v2`, `main_v2.tex`).

## Main declarations

- **Separation definitions and API**: `FortificationGame.extremePointsRecourse`,
  `FortificationGame.sepCutRHS`, `FortificationGame.sepCutRHS_eq_recourseObj`,
  `FortificationGame.sepFeasible`, `FortificationGame.sepOptVal`,
  `FortificationGame.liftedSepRHS`, `FortificationGame.liftedSepFeasible`,
  `FortificationGame.liftedSepOptVal`.
- **Extreme-point and convex-hull equivalence**:
  `FortificationGame.extremePoints_convexHull_eq_self`,
  `FortificationGame.extremePointsRecourse_eq`,
  `FortificationGame.interdictVal_eq_sInf_extremePoints`,
  `FortificationGame.interdictVal_eq_sInf_convexHull`.
- **Exact separation model `(SEP)`**: `FortificationGame.exists_isGreatest_sep`,
  `FortificationGame.sepOptVal_eq_fortVal`, `FortificationGame.sepOptVal_eq_fortVal_of_le_one`,
  `FortificationGame.sepOptVal_gt_iff_exists_violated_fortCut`,
  `FortificationGame.sepOptVal_gt_iff_exists_violated_fortCut_of_isBinaryVec`,
  `FortificationGame.isValueFuncFeasible_and_isFortCutFeasible_of_sepOptVal_le`.
- **Lifted separation `(SEP-L)` and optimal attacker response**:
  `FortificationGame.liftedSepRHS_le_sepCutRHS`, `FortificationGame.exists_isGreatest_liftedSep`,
  `FortificationGame.liftedSepOptVal_le_fortVal`,
  `FortificationGame.fortVal_gt_of_liftedSepOptVal_gt`,
  `FortificationGame.interdictVal_ge_of_mem_liftedSepFeasible`,
  `FortificationGame.violated_fortCut_of_mem_liftedSepFeasible`,
  `FortificationGame.liftedSepOptVal_gt_iff_fortVal_gt`,
  `FortificationGame.fortVal_le_of_liftedSepOptVal_le`,
  `FortificationGame.isValueFuncFeasible_and_isFortCutFeasible_of_liftedSepOptVal_le`,
  `FortificationGame.liftedSepOptVal_mono_bound`,
  `FortificationGame.isMaxOn_interdictVal_of_fortCutFeasible`,
  `FortificationGame.fortVal_eq_of_mem_interdictSetAt_of_fortCutFeasible`.
- **Witness verification**: `FortificationGame.twoAssetKnapsackGame_extremePointsRecourse`,
  `FortificationGame.twoAssetKnapsackGame_sep_witness`,
  `FortificationGame.twoAssetKnapsackGame_fractional_sep_witness`.

## Source correspondence

Covers `main_v2.tex`:
- Section 2.4 (`\label{section:separation}`, lines 596–655) and `\eqref{eq:thetaF}`,
  `\eqref{eq:interCut}`–`\eqref{eq:SepBinary}`: `extremePointsRecourse`,
  `extremePoints_convexHull_eq_self`, `extremePointsRecourse_eq`,
  `interdictVal_eq_sInf_extremePoints`, `interdictVal_eq_sInf_convexHull`, `sepCutRHS`,
  `sepFeasible`, `sepOptVal`, `exists_isGreatest_sep`, `sepOptVal_eq_fortVal`,
  `sepOptVal_gt_iff_exists_violated_fortCut`,
  `isValueFuncFeasible_and_isFortCutFeasible_of_sepOptVal_le`.
- Section 2.4, Theorem 4 and `\eqref{eq:lifted_interCut}` (lines 668–707): `liftedSepRHS`,
  `liftedSepFeasible`, `liftedSepOptVal`, `liftedSepRHS_le_sepCutRHS`,
  `exists_isGreatest_liftedSep`, `liftedSepOptVal_le_fortVal`,
  `fortVal_gt_of_liftedSepOptVal_gt`, `violated_fortCut_of_mem_liftedSepFeasible`,
  `liftedSepOptVal_gt_iff_fortVal_gt`, `fortVal_le_of_liftedSepOptVal_le`,
  `isValueFuncFeasible_and_isFortCutFeasible_of_liftedSepOptVal_le`, `liftedSepOptVal_mono_bound`.
- Section 3.2 (line 833): `isMaxOn_interdictVal_of_fortCutFeasible` and
  `fortVal_eq_of_mem_interdictSetAt_of_fortCutFeasible`.

## Formalization notes

Section 2.4 and Theorem 4 (`lines 616, 653–654, 679` of `arXiv:2111.13400v2`) state that when
`Φ_F(w^*) ≤ θ^*` or `Φ_F^ℓ(w^*) ≤ θ^*`, the candidate `(w^*, θ^*)` is feasible for `(0-1 FG)` /
`(2)–(3)` even when `(w^*, θ^*)` comes from an LP relaxation.
That conclusion requires `w^* ∈ G.fortSet` (integer `w^*`, as explicitly assumed in Section 3.2,
`lines 784–785`). In contrast, separation of violated fortification cuts in `G.interdictSetAt w^*`
and the implication `Φ_F^ℓ(w^*) ≤ θ^* → Φ_F(w^*) ≤ θ^*` hold for all `w^*` with
`(G.interdictSetAt w^*).Nonempty` (including `[0, 1]^N`), as established in
`fortVal_le_of_liftedSepOptVal_le` and demonstrated at a fractional point on
`twoAssetKnapsackGame_fractional_sep_witness`.
-/

@[expose] public section

namespace Papers.arxiv_2111_13400

namespace FortificationGame

/-! ### Separation definitions and API -/

section Definitions

variable {N : Type*}

/-- Set `\hat{Y}` of extreme points of the convex hull of `G.recourseSet`. -/
def extremePointsRecourse (G : FortificationGame N) : Set (N → ℝ) :=
  (convexHull ℝ G.recourseSet).extremePoints ℝ

lemma extremePointsRecourse_def (G : FortificationGame N) :
    G.extremePointsRecourse = (convexHull ℝ G.recourseSet).extremePoints ℝ := rfl

@[simp, grind =]
lemma mem_extremePointsRecourse_iff (G : FortificationGame N) {y : N → ℝ} :
    y ∈ G.extremePointsRecourse ↔ y ∈ (convexHull ℝ G.recourseSet).extremePoints ℝ := Iff.rfl

/-- Right-hand side `c ⬝ᵥ y + ∑ i, d_i y_i x_i` of the interdiction cut in `(SEP)` for
recourse vector `y` and interdiction vector `x`. -/
noncomputable def sepCutRHS [Fintype N] (G : FortificationGame N) (y x : N → ℝ) : ℝ :=
  G.recourseCost ⬝ᵥ y + ∑ i, G.deprecCost i * y i * x i

lemma sepCutRHS_def [Fintype N] (G : FortificationGame N) (y x : N → ℝ) :
    G.sepCutRHS y x = G.recourseCost ⬝ᵥ y + ∑ i, G.deprecCost i * y i * x i := rfl

@[simp, grind =]
lemma sepCutRHS_apply [Fintype N] (G : FortificationGame N) (y x : N → ℝ) :
    G.sepCutRHS y x = G.recourseCost ⬝ᵥ y + ∑ i, G.deprecCost i * y i * x i := rfl

/-- The interdiction-cut right-hand side `G.sepCutRHS y x` coincides with `G.recourseObj x y`. -/
theorem sepCutRHS_eq_recourseObj [Fintype N] (G : FortificationGame N) (y x : N → ℝ) :
    G.sepCutRHS y x = G.recourseObj x y := by
  rw [sepCutRHS_apply, recourseObj_apply]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Feasible region of `(SEP)` at fortification `wStar`: pairs `(x, t)` with `x ∈ X(w^*)` and
`t ≤ G.sepCutRHS y x` for every extreme recourse vector `y ∈ \hat{Y}`. -/
def sepFeasible [Fintype N] (G : FortificationGame N) (wStar : N → ℝ) :
    Set ((N → ℝ) × ℝ) :=
  {p | p.1 ∈ G.interdictSetAt wStar ∧ ∀ y ∈ G.extremePointsRecourse, p.2 ≤ G.sepCutRHS y p.1}

lemma sepFeasible_def [Fintype N] (G : FortificationGame N) (wStar : N → ℝ) :
    G.sepFeasible wStar =
      {p | p.1 ∈ G.interdictSetAt wStar ∧ ∀ y ∈ G.extremePointsRecourse, p.2 ≤ G.sepCutRHS y p.1} :=
  rfl

@[simp, grind =]
lemma mem_sepFeasible_iff [Fintype N] (G : FortificationGame N) {wStar : N → ℝ}
    {p : (N → ℝ) × ℝ} :
    p ∈ G.sepFeasible wStar ↔
      p.1 ∈ G.interdictSetAt wStar ∧ ∀ y ∈ G.extremePointsRecourse, p.2 ≤ G.sepCutRHS y p.1 :=
  Iff.rfl

/-- Optimal objective value `sSup (Prod.snd '' G.sepFeasible wStar)` of `(SEP)`. -/
noncomputable def sepOptVal [Fintype N] (G : FortificationGame N) (wStar : N → ℝ) : ℝ :=
  sSup (Prod.snd '' G.sepFeasible wStar)

lemma sepOptVal_def [Fintype N] (G : FortificationGame N) (wStar : N → ℝ) :
    G.sepOptVal wStar = sSup (Prod.snd '' G.sepFeasible wStar) := rfl

@[simp, grind =]
lemma sepOptVal_apply [Fintype N] (G : FortificationGame N) (wStar : N → ℝ) :
    G.sepOptVal wStar = sSup (Prod.snd '' G.sepFeasible wStar) := rfl

/-- Right-hand side `c ⬝ᵥ y + ∑ i, min (max (l - c ⬝ᵥ y) 0) d_i * y_i * x_i` of the lifted
interdiction cut in `(SEP-L)`. -/
noncomputable def liftedSepRHS [Fintype N] (G : FortificationGame N) (l : ℝ) (y x : N → ℝ) :
    ℝ :=
  G.recourseCost ⬝ᵥ y + ∑ i, min (max (l - G.recourseCost ⬝ᵥ y) 0) (G.deprecCost i) * y i * x i

lemma liftedSepRHS_def [Fintype N] (G : FortificationGame N) (l : ℝ) (y x : N → ℝ) :
    G.liftedSepRHS l y x =
      G.recourseCost ⬝ᵥ y +
        ∑ i, min (max (l - G.recourseCost ⬝ᵥ y) 0) (G.deprecCost i) * y i * x i :=
  rfl

@[simp, grind =]
lemma liftedSepRHS_apply [Fintype N] (G : FortificationGame N) (l : ℝ) (y x : N → ℝ) :
    G.liftedSepRHS l y x =
      G.recourseCost ⬝ᵥ y +
        ∑ i, min (max (l - G.recourseCost ⬝ᵥ y) 0) (G.deprecCost i) * y i * x i :=
  rfl

/-- Feasible region of `(SEP-L)` at fortification `wStar` and bound `l`: pairs `(x, t)` with
`x ∈ X(w^*)` and `t ≤ G.liftedSepRHS l y x` for every `y ∈ \hat{Y}`. -/
def liftedSepFeasible [Fintype N] (G : FortificationGame N) (wStar : N → ℝ) (l : ℝ) :
    Set ((N → ℝ) × ℝ) :=
  {p | p.1 ∈ G.interdictSetAt wStar ∧
    ∀ y ∈ G.extremePointsRecourse, p.2 ≤ G.liftedSepRHS l y p.1}

lemma liftedSepFeasible_def [Fintype N] (G : FortificationGame N) (wStar : N → ℝ) (l : ℝ) :
    G.liftedSepFeasible wStar l =
      {p | p.1 ∈ G.interdictSetAt wStar ∧
        ∀ y ∈ G.extremePointsRecourse, p.2 ≤ G.liftedSepRHS l y p.1} :=
  rfl

@[simp, grind =]
lemma mem_liftedSepFeasible_iff [Fintype N] (G : FortificationGame N) {wStar : N → ℝ} {l : ℝ}
    {p : (N → ℝ) × ℝ} :
    p ∈ G.liftedSepFeasible wStar l ↔
      p.1 ∈ G.interdictSetAt wStar ∧
        ∀ y ∈ G.extremePointsRecourse, p.2 ≤ G.liftedSepRHS l y p.1 :=
  Iff.rfl

/-- Optimal objective value `sSup (Prod.snd '' G.liftedSepFeasible wStar l)` of `(SEP-L)`. -/
noncomputable def liftedSepOptVal [Fintype N] (G : FortificationGame N) (wStar : N → ℝ)
    (l : ℝ) : ℝ :=
  sSup (Prod.snd '' G.liftedSepFeasible wStar l)

lemma liftedSepOptVal_def [Fintype N] (G : FortificationGame N) (wStar : N → ℝ) (l : ℝ) :
    G.liftedSepOptVal wStar l = sSup (Prod.snd '' G.liftedSepFeasible wStar l) := rfl

@[simp, grind =]
lemma liftedSepOptVal_apply [Fintype N] (G : FortificationGame N) (wStar : N → ℝ) (l : ℝ) :
    G.liftedSepOptVal wStar l = sSup (Prod.snd '' G.liftedSepFeasible wStar l) := rfl

end Definitions

/-! ### Extreme-point and convex-hull equivalence -/

section ExtremePoints

variable {N : Type*}

/-- Every subset `Y ⊆ {0, 1}^N` coincides with the extreme points of its convex hull. -/
theorem extremePoints_convexHull_eq_self {Y : Set (N → ℝ)}
    (hY : ∀ y ∈ Y, Optimization.IsBinaryVec y) :
    (convexHull ℝ Y).extremePoints ℝ = Y := by
  refine Set.Subset.antisymm extremePoints_convexHull_subset fun y hy ↦ ?_
  let cube : Set (N → ℝ) := Set.univ.pi fun _ ↦ Set.Icc (0 : ℝ) 1
  have hY_cube : Y ⊆ cube := fun z hz i _ ↦ (hY z hz i).mem_Icc
  have hconv_cube : Convex ℝ cube := convex_pi fun _ _ ↦ convex_Icc 0 1
  have hhull_cube : convexHull ℝ Y ⊆ cube := convexHull_min hY_cube hconv_cube
  have hy_hull : y ∈ convexHull ℝ Y := subset_convexHull ℝ Y hy
  have hy_ext : y ∈ cube.extremePoints ℝ := by
    rw [extremePoints_pi]
    intro i _
    rw [Set.extremePoints_Icc zero_le_one]
    exact (Optimization.isBinary_iff (y i)).mp (hY y hy i)
  exact inter_extremePoints_subset_extremePoints_of_subset hhull_cube ⟨hy_hull, hy_ext⟩

/-- For any binary recourse set `G.recourseSet`, `G.extremePointsRecourse = G.recourseSet`. -/
theorem extremePointsRecourse_eq (G : FortificationGame N)
    (hY : ∀ y ∈ G.recourseSet, Optimization.IsBinaryVec y) :
    G.extremePointsRecourse = G.recourseSet := by
  rw [extremePointsRecourse_def]
  exact extremePoints_convexHull_eq_self hY

private lemma sepCutRHS_sum_smul {ι : Type*} [Fintype N] [Fintype ι] (G : FortificationGame N)
    (x : N → ℝ) (w : ι → ℝ) (y : ι → N → ℝ) :
    G.sepCutRHS (∑ k, w k • y k) x = ∑ k, w k * G.sepCutRHS (y k) x := by
  rw [sepCutRHS_apply]
  have hdot : G.recourseCost ⬝ᵥ (∑ k, w k • y k) = ∑ k, w k * (G.recourseCost ⬝ᵥ y k) := by
    simp only [dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    calc
      ∑ i, G.recourseCost i * ∑ k, w k * y k i
          = ∑ i, ∑ k, w k * (G.recourseCost i * y k i) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ by ring
      _ = ∑ k, ∑ i, w k * (G.recourseCost i * y k i) := Finset.sum_comm
      _ = ∑ k, w k * ∑ i, G.recourseCost i * y k i := by
            refine Finset.sum_congr rfl fun k _ ↦ (Finset.mul_sum _ _ _).symm
  have hpen : ∑ i, G.deprecCost i * (∑ k, w k • y k) i * x i =
      ∑ k, w k * ∑ i, G.deprecCost i * y k i * x i := by
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    calc
      ∑ i, G.deprecCost i * (∑ k, w k * y k i) * x i
          = ∑ i, ∑ k, w k * (G.deprecCost i * y k i * x i) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun k _ ↦ by ring
      _ = ∑ k, ∑ i, w k * (G.deprecCost i * y k i * x i) := Finset.sum_comm
      _ = ∑ k, w k * ∑ i, G.deprecCost i * y k i * x i := by
            refine Finset.sum_congr rfl fun k _ ↦ (Finset.mul_sum _ _ _).symm
  rw [hdot, hpen, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ by
    rw [sepCutRHS_apply]
    ring

/-- The interdiction value `G.interdictVal x` equals the infimum of `G.sepCutRHS y x` over the
extreme points `y ∈ G.extremePointsRecourse`. -/
theorem interdictVal_eq_sInf_extremePoints [Fintype N] (G : FortificationGame N)
    (hY : ∀ y ∈ G.recourseSet, Optimization.IsBinaryVec y) (x : N → ℝ) :
    G.interdictVal x = sInf ((fun y ↦ G.sepCutRHS y x) '' G.extremePointsRecourse) := by
  rw [interdictVal_apply, G.extremePointsRecourse_eq hY]
  refine congrArg sInf (Set.image_congr fun y _ ↦ (G.sepCutRHS_eq_recourseObj y x).symm)

/-- The interdiction value `G.interdictVal x` equals the infimum of `G.sepCutRHS y x` over the
entire convex hull `convexHull ℝ G.recourseSet`. -/
theorem interdictVal_eq_sInf_convexHull [Fintype N] (G : FortificationGame N)
    (hY : ∀ y ∈ G.recourseSet, Optimization.IsBinaryVec y)
    (hYne : G.recourseSet.Nonempty) (x : N → ℝ) :
    G.interdictVal x = sInf ((fun y ↦ G.sepCutRHS y x) '' convexHull ℝ G.recourseSet) := by
  have hle_hull : ∀ z ∈ convexHull ℝ G.recourseSet, G.interdictVal x ≤ G.sepCutRHS z x := by
    intro z hz
    rw [mem_convexHull_iff_exists_fintype] at hz
    obtain ⟨ι, _, w, y, hw0, hw1, hy_mem, rfl⟩ := hz
    rw [sepCutRHS_sum_smul G x w y]
    calc
      G.interdictVal x = (∑ k, w k) * G.interdictVal x := by rw [hw1, one_mul]
      _ = ∑ k, w k * G.interdictVal x := Finset.sum_mul _ _ _
      _ ≤ ∑ k, w k * G.sepCutRHS (y k) x := by
        refine Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left ?_ (hw0 k)
        rw [sepCutRHS_eq_recourseObj]
        exact G.interdictVal_le_recourseObj hY x (hy_mem k)
  have hne_img : ((fun y ↦ G.sepCutRHS y x) '' convexHull ℝ G.recourseSet).Nonempty :=
    hYne.convexHull.image _
  have hbdd : BddBelow ((fun y ↦ G.sepCutRHS y x) '' convexHull ℝ G.recourseSet) :=
    ⟨G.interdictVal x, by rintro _ ⟨z, hz, rfl⟩; exact hle_hull z hz⟩
  refine le_antisymm ?_ ?_
  · refine le_csInf hne_img ?_
    rintro _ ⟨z, hz, rfl⟩
    exact hle_hull z hz
  · refine G.le_interdictVal hYne x fun y hy ↦ ?_
    rw [← sepCutRHS_eq_recourseObj]
    exact csInf_le hbdd ⟨y, subset_convexHull ℝ G.recourseSet hy, rfl⟩

end ExtremePoints

/-! ### Exact separation model `(SEP)` -/

section SeparationModel

variable {N : Type*} [Fintype N] (G : FortificationGame N)

/-- The separation model `(SEP)` attains its maximum whenever `G.recourseSet` is binary and
nonempty and `G.interdictSetAt wStar` is nonempty. -/
theorem exists_isGreatest_sep (hY : ∀ y ∈ G.recourseSet, Optimization.IsBinaryVec y)
    (hYne : G.recourseSet.Nonempty) {wStar : N → ℝ} (hne : (G.interdictSetAt wStar).Nonempty) :
    ∃ p ∈ G.sepFeasible wStar, IsGreatest (Prod.snd '' G.sepFeasible wStar) p.2 := by
  obtain ⟨xStar, hxStar, hmax⟩ := G.exists_isMaxOn_interdictVal hne
  have hp_mem : (xStar, G.interdictVal xStar) ∈ G.sepFeasible wStar := by
    rw [mem_sepFeasible_iff]
    refine ⟨hxStar, fun y hy ↦ ?_⟩
    rw [G.extremePointsRecourse_eq hY] at hy
    rw [sepCutRHS_eq_recourseObj]
    exact G.interdictVal_le_recourseObj hY xStar hy
  refine ⟨(xStar, G.interdictVal xStar), hp_mem, ⟨⟨_, hp_mem, rfl⟩, ?_⟩⟩
  rintro _ ⟨p, hp, rfl⟩
  rw [mem_sepFeasible_iff] at hp
  have hp_le : p.2 ≤ G.interdictVal p.1 := by
    refine G.le_interdictVal hYne p.1 fun y hy ↦ ?_
    rw [← sepCutRHS_eq_recourseObj]
    refine hp.2 y ?_
    rwa [G.extremePointsRecourse_eq hY]
  exact hp_le.trans (hmax hp.1)

/-- The optimal value of `(SEP)` equals `G.fortVal wStar` whenever `G.recourseSet` is binary and
nonempty and `G.interdictSetAt wStar` is nonempty. -/
theorem sepOptVal_eq_fortVal (hY : ∀ y ∈ G.recourseSet, Optimization.IsBinaryVec y)
    (hYne : G.recourseSet.Nonempty) {wStar : N → ℝ} (hne : (G.interdictSetAt wStar).Nonempty) :
    G.sepOptVal wStar = G.fortVal wStar := by
  obtain ⟨p, hp, hgreat⟩ := G.exists_isGreatest_sep hY hYne hne
  rw [sepOptVal_apply, hgreat.csSup_eq]
  rw [mem_sepFeasible_iff] at hp
  have hp_le : p.2 ≤ G.interdictVal p.1 := by
    refine G.le_interdictVal hYne p.1 fun y hy ↦ ?_
    rw [← sepCutRHS_eq_recourseObj]
    refine hp.2 y ?_
    rwa [G.extremePointsRecourse_eq hY]
  have hp_ge : G.interdictVal p.1 ≤ p.2 := by
    obtain ⟨xMax, hxMax, hmax⟩ := G.exists_isMaxOn_interdictVal hne
    have hmem : (xMax, G.interdictVal xMax) ∈ G.sepFeasible wStar := by
      rw [mem_sepFeasible_iff]
      refine ⟨hxMax, fun y hy ↦ ?_⟩
      rw [G.extremePointsRecourse_eq hY] at hy
      rw [sepCutRHS_eq_recourseObj]
      exact G.interdictVal_le_recourseObj hY xMax hy
    have hle := hgreat.2 ⟨(xMax, G.interdictVal xMax), hmem, rfl⟩
    exact (hmax hp.1).trans hle
  have hval : p.2 = G.interdictVal p.1 := le_antisymm hp_le hp_ge
  have hismax : IsMaxOn G.interdictVal (G.interdictSetAt wStar) p.1 := by
    intro x hx
    have hmem : (x, G.interdictVal x) ∈ G.sepFeasible wStar := by
      rw [mem_sepFeasible_iff]
      refine ⟨hx, fun y hy ↦ ?_⟩
      rw [G.extremePointsRecourse_eq hY] at hy
      rw [sepCutRHS_eq_recourseObj]
      exact G.interdictVal_le_recourseObj hY x hy
    have hle := hgreat.2 ⟨(x, G.interdictVal x), hmem, rfl⟩
    exact hle.trans_eq hval
  have hfort : IsGreatest (G.interdictVal '' G.interdictSetAt wStar) (G.interdictVal p.1) :=
    ⟨⟨p.1, hp.1, rfl⟩, by rintro _ ⟨x, hx, rfl⟩; exact hismax hx⟩
  rw [hval, fortVal_apply, hfort.csSup_eq]

/-- Specialization of `sepOptVal_eq_fortVal` when `0 ≤ G.interdictBudget` and `∀ i, wStar i ≤ 1`. -/
theorem sepOptVal_eq_fortVal_of_le_one (hBi : 0 ≤ G.interdictBudget)
    (hY : ∀ y ∈ G.recourseSet, Optimization.IsBinaryVec y) (hYne : G.recourseSet.Nonempty)
    {wStar : N → ℝ} (hw : ∀ i, wStar i ≤ 1) :
    G.sepOptVal wStar = G.fortVal wStar :=
  G.sepOptVal_eq_fortVal hY hYne ⟨0, G.zero_mem_interdictSetAt hBi hw⟩

/-- For any `wStar ∈ [0, 1]^N` (in particular, any LP-relaxation fortification vector),
`θStar < G.sepOptVal wStar` holds if and only if some `x ∈ G.interdictSetAt wStar` (hence
`x ∈ G.interdictSet`) yields a violated fortification cut `θStar < G.fortCutRHS x wStar`. -/
theorem sepOptVal_gt_iff_exists_violated_fortCut (hBi : 0 ≤ G.interdictBudget)
    (hY : ∀ y ∈ G.recourseSet, Optimization.IsBinaryVec y) (hYne : G.recourseSet.Nonempty)
    {wStar : N → ℝ} (hw0 : ∀ i, 0 ≤ wStar i) (hw1 : ∀ i, wStar i ≤ 1) (θStar : ℝ) :
    θStar < G.sepOptVal wStar ↔
      ∃ x ∈ G.interdictSetAt wStar, θStar < G.fortCutRHS x wStar := by
  have hne : (G.interdictSetAt wStar).Nonempty := ⟨0, G.zero_mem_interdictSetAt hBi hw1⟩
  rw [G.sepOptVal_eq_fortVal hY hYne hne]
  constructor
  · intro hlt
    obtain ⟨x, hx, hmax⟩ := G.exists_isMaxOn_interdictVal hne
    have hfort : G.fortVal wStar = G.interdictVal x := by
      have hg : IsGreatest (G.interdictVal '' G.interdictSetAt wStar) (G.interdictVal x) :=
        ⟨⟨x, hx, rfl⟩, by rintro _ ⟨x', hx', rfl⟩; exact hmax hx'⟩
      rw [fortVal_apply, hg.csSup_eq]
    refine ⟨x, hx, ?_⟩
    rw [G.fortCutRHS_eq_interdictVal_of_mem_interdictSetAt hx hw0, ← hfort]
    exact hlt
  · rintro ⟨x, hx, hlt⟩
    rw [G.fortCutRHS_eq_interdictVal_of_mem_interdictSetAt hx hw0] at hlt
    exact hlt.trans_le (G.interdictVal_le_fortVal hx)

/-- When `wStar` is binary and interdiction/depreciation costs are nonnegative,
`θStar < G.sepOptVal wStar` is equivalent to the existence of a violated fortification cut over the
full interdiction set `G.interdictSet`. -/
theorem sepOptVal_gt_iff_exists_violated_fortCut_of_isBinaryVec (hBi : 0 ≤ G.interdictBudget)
    (hg : ∀ i, 0 ≤ G.interdictCost i) (hd : ∀ i, 0 ≤ G.deprecCost i)
    (hY : ∀ y ∈ G.recourseSet, Optimization.IsBinaryVec y) (hYne : G.recourseSet.Nonempty)
    {wStar : N → ℝ} (hw : Optimization.IsBinaryVec wStar) (θStar : ℝ) :
    θStar < G.sepOptVal wStar ↔
      ∃ x ∈ G.interdictSet, θStar < G.fortCutRHS x wStar := by
  rw [G.sepOptVal_gt_iff_exists_violated_fortCut hBi hY hYne
    (fun i ↦ (hw i).nonneg) (fun i ↦ (hw i).le_one) θStar]
  constructor
  · rintro ⟨x, hx, hlt⟩
    exact ⟨x, G.interdictSetAt_subset_interdictSet wStar hx, hlt⟩
  · rintro ⟨x, hx, hlt⟩
    have hxBin := ((G.mem_interdictSet_iff).mp hx).1
    have hres_mem : residualInterdict x wStar ∈ G.interdictSetAt wStar :=
      G.residualInterdict_mem_interdictSetAt hg hx hw
    have hres_val : G.fortCutRHS x wStar ≤ G.fortCutRHS (residualInterdict x wStar) wStar := by
      rw [G.fortCutRHS_eq_interdictVal_of_mem_interdictSetAt hres_mem (fun i ↦ (hw i).nonneg)]
      exact G.interdictVal_residual_ge_fortCutRHS hd hY hYne
        (fun i ↦ (hxBin i).nonneg) (fun i ↦ (hw i).nonneg)
    exact ⟨residualInterdict x wStar, hres_mem, hlt.trans_le hres_val⟩

/-- If `wStar ∈ G.fortSet` and `G.sepOptVal wStar ≤ θStar`, then `(wStar, θStar)` is feasible for
both the value-function reformulation and the fortification-cut reformulation. -/
theorem isValueFuncFeasible_and_isFortCutFeasible_of_sepOptVal_le
    (hBi : 0 ≤ G.interdictBudget) (hg : ∀ i, 0 ≤ G.interdictCost i)
    (hd : ∀ i, 0 ≤ G.deprecCost i) (hY : ∀ y ∈ G.recourseSet, Optimization.IsBinaryVec y)
    (hYne : G.recourseSet.Nonempty) {wStar : N → ℝ} (hw : wStar ∈ G.fortSet) {θStar : ℝ}
    (hle : G.sepOptVal wStar ≤ θStar) :
    G.IsValueFuncFeasible wStar θStar ∧ G.IsFortCutFeasible wStar θStar := by
  have hwBin : Optimization.IsBinaryVec wStar := ((G.mem_fortSet_iff).mp hw).1
  have hne : (G.interdictSetAt wStar).Nonempty :=
    ⟨0, G.zero_mem_interdictSetAt hBi (fun i ↦ (hwBin i).le_one)⟩
  have hval : G.fortVal wStar ≤ θStar := by
    rwa [← G.sepOptVal_eq_fortVal hY hYne hne]
  have hvf : G.IsValueFuncFeasible wStar θStar :=
    (G.isValueFuncFeasible_iff wStar θStar).mpr ⟨hw, hval⟩
  exact ⟨hvf, (G.isFortCutFeasible_iff_isValueFuncFeasible hBi hg hd hY hYne).mpr hvf⟩

end SeparationModel

/-! ### Lifted separation `(SEP-L)` and optimal attacker response -/

section LiftedSeparation

variable {N : Type*} [Fintype N] (G : FortificationGame N)

/-- For nonnegative `y` and `x`, the lifted interdiction-cut right-hand side is bounded above by
the unlifted interdiction-cut right-hand side. -/
theorem liftedSepRHS_le_sepCutRHS (l : ℝ) {y x : N → ℝ} (hy : ∀ i, 0 ≤ y i)
    (hx : ∀ i, 0 ≤ x i) :
    G.liftedSepRHS l y x ≤ G.sepCutRHS y x := by
  rw [liftedSepRHS_apply, sepCutRHS_apply]
  refine add_le_add le_rfl (Finset.sum_le_sum fun i _ ↦ ?_)
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (hy i)) (hx i)
  exact min_le_right _ _

private noncomputable def liftedSepXVal (G : FortificationGame N) (l : ℝ) (x : N → ℝ) : ℝ :=
  sInf ((fun y ↦ G.liftedSepRHS l y x) '' G.extremePointsRecourse)

private lemma liftedSepXVal_isLeast (hY : ∀ y ∈ G.recourseSet, Optimization.IsBinaryVec y)
    (hYne : G.recourseSet.Nonempty) (l : ℝ) (x : N → ℝ) :
    IsLeast ((fun y ↦ G.liftedSepRHS l y x) '' G.extremePointsRecourse)
      (G.liftedSepXVal l x) := by
  have heq : G.extremePointsRecourse = G.recourseSet := G.extremePointsRecourse_eq hY
  have hne : G.extremePointsRecourse.Nonempty := heq ▸ hYne
  have hfin : G.extremePointsRecourse.Finite := heq ▸ G.finite_recourseSet hY
  exact (hne.image _).isLeast_csInf (hfin.image _)

/-- The lifted separation model `(SEP-L)` attains its maximum whenever `G.recourseSet` is binary
and nonempty and `G.interdictSetAt wStar` is nonempty. -/
theorem exists_isGreatest_liftedSep (hY : ∀ y ∈ G.recourseSet, Optimization.IsBinaryVec y)
    (hYne : G.recourseSet.Nonempty) {wStar : N → ℝ} (hne : (G.interdictSetAt wStar).Nonempty)
    (l : ℝ) :
    ∃ p ∈ G.liftedSepFeasible wStar l,
      IsGreatest (Prod.snd '' G.liftedSepFeasible wStar l) p.2 := by
  obtain ⟨xStar, hxStar, hmax⟩ :=
    Set.exists_max_image (G.interdictSetAt wStar) (G.liftedSepXVal l)
      (G.finite_interdictSetAt wStar) hne
  have hleast : IsLeast ((fun y ↦ G.liftedSepRHS l y xStar) '' G.extremePointsRecourse)
      (G.liftedSepXVal l xStar) :=
    G.liftedSepXVal_isLeast hY hYne l xStar
  have hp_mem : (xStar, G.liftedSepXVal l xStar) ∈ G.liftedSepFeasible wStar l := by
    rw [mem_liftedSepFeasible_iff]
    exact ⟨hxStar, fun y hy ↦ hleast.2 ⟨y, hy, rfl⟩⟩
  refine ⟨(xStar, G.liftedSepXVal l xStar), hp_mem, ⟨⟨_, hp_mem, rfl⟩, ?_⟩⟩
  rintro _ ⟨p, hp, rfl⟩
  rw [mem_liftedSepFeasible_iff] at hp
  have heq : G.extremePointsRecourse = G.recourseSet := G.extremePointsRecourse_eq hY
  have hneY : G.extremePointsRecourse.Nonempty := heq ▸ hYne
  have hp_le : p.2 ≤ G.liftedSepXVal l p.1 := by
    refine le_csInf (hneY.image _) ?_
    rintro _ ⟨y, hy, rfl⟩
    exact hp.2 y hy
  exact hp_le.trans (hmax p.1 hp.1)

/-- The optimal objective value of `(SEP-L)` is at most `G.fortVal wStar`. -/
theorem liftedSepOptVal_le_fortVal (hY : ∀ y ∈ G.recourseSet, Optimization.IsBinaryVec y)
    (hYne : G.recourseSet.Nonempty) {wStar : N → ℝ} (hne : (G.interdictSetAt wStar).Nonempty)
    (l : ℝ) :
    G.liftedSepOptVal wStar l ≤ G.fortVal wStar := by
  obtain ⟨p, hp, hgreat⟩ := G.exists_isGreatest_liftedSep hY hYne hne l
  rw [liftedSepOptVal_apply, hgreat.csSup_eq]
  rw [mem_liftedSepFeasible_iff] at hp
  have hxBin := ((G.mem_interdictSet_iff).mp ((G.mem_interdictSetAt_iff).mp hp.1).1).1
  have hp_le : p.2 ≤ G.interdictVal p.1 := by
    refine G.le_interdictVal hYne p.1 fun y hy ↦ ?_
    rw [← sepCutRHS_eq_recourseObj]
    have hyExt : y ∈ G.extremePointsRecourse := by
      rwa [G.extremePointsRecourse_eq hY]
    exact (hp.2 y hyExt).trans
      (G.liftedSepRHS_le_sepCutRHS l (fun i ↦ (hY y hy i).nonneg) (fun i ↦ (hxBin i).nonneg))
  exact hp_le.trans (G.interdictVal_le_fortVal hp.1)

/-- Strict exceedance of `θStar` by `(SEP-L)` implies strict exceedance of `θStar` by
`G.fortVal wStar`. -/
theorem fortVal_gt_of_liftedSepOptVal_gt (hY : ∀ y ∈ G.recourseSet, Optimization.IsBinaryVec y)
    (hYne : G.recourseSet.Nonempty) {wStar : N → ℝ} (hne : (G.interdictSetAt wStar).Nonempty)
    {l θStar : ℝ} (hgt : θStar < G.liftedSepOptVal wStar l) :
    θStar < G.fortVal wStar :=
  hgt.trans_le (G.liftedSepOptVal_le_fortVal hY hYne hne l)

/-- Any `(xStar, tStar)` feasible for `(SEP-L)` satisfies `tStar ≤ G.interdictVal xStar`. -/
theorem interdictVal_ge_of_mem_liftedSepFeasible
    (hY : ∀ y ∈ G.recourseSet, Optimization.IsBinaryVec y) (hYne : G.recourseSet.Nonempty)
    {wStar : N → ℝ} {l : ℝ} {xStar : N → ℝ} {tStar : ℝ}
    (hmem : (xStar, tStar) ∈ G.liftedSepFeasible wStar l) :
    tStar ≤ G.interdictVal xStar := by
  rw [mem_liftedSepFeasible_iff] at hmem
  have hxBin := ((G.mem_interdictSet_iff).mp ((G.mem_interdictSetAt_iff).mp hmem.1).1).1
  refine G.le_interdictVal hYne xStar fun y hy ↦ ?_
  rw [← sepCutRHS_eq_recourseObj]
  have hyExt : y ∈ G.extremePointsRecourse := by
    rwa [G.extremePointsRecourse_eq hY]
  exact (hmem.2 y hyExt).trans
    (G.liftedSepRHS_le_sepCutRHS l (fun i ↦ (hY y hy i).nonneg) (fun i ↦ (hxBin i).nonneg))

/-- Any feasible `(xStar, tStar)` for `(SEP-L)` with `θStar < tStar` yields a violated
fortification cut when `∀ i, 0 ≤ wStar i`: `xStar ∈ G.interdictSet`,
`tStar ≤ G.interdictVal xStar`, `θStar < G.interdictVal xStar`, and
`θStar < G.fortCutRHS xStar wStar`. -/
theorem violated_fortCut_of_mem_liftedSepFeasible
    (hY : ∀ y ∈ G.recourseSet, Optimization.IsBinaryVec y) (hYne : G.recourseSet.Nonempty)
    {wStar : N → ℝ} (hw0 : ∀ i, 0 ≤ wStar i) {l θStar : ℝ} {xStar : N → ℝ} {tStar : ℝ}
    (hmem : (xStar, tStar) ∈ G.liftedSepFeasible wStar l) (hgt : θStar < tStar) :
    xStar ∈ G.interdictSet ∧ tStar ≤ G.interdictVal xStar ∧
      θStar < G.interdictVal xStar ∧ θStar < G.fortCutRHS xStar wStar := by
  have hx_at : xStar ∈ G.interdictSetAt wStar := ((G.mem_liftedSepFeasible_iff).mp hmem).1
  have hx_int : xStar ∈ G.interdictSet := G.interdictSetAt_subset_interdictSet wStar hx_at
  have ht_le : tStar ≤ G.interdictVal xStar :=
    G.interdictVal_ge_of_mem_liftedSepFeasible hY hYne hmem
  have hval_gt : θStar < G.interdictVal xStar := hgt.trans_le ht_le
  have hcut_gt : θStar < G.fortCutRHS xStar wStar := by
    rwa [G.fortCutRHS_eq_interdictVal_of_mem_interdictSetAt hx_at hw0]
  exact ⟨hx_int, ht_le, hval_gt, hcut_gt⟩

/-- Exact threshold equivalence for `(SEP-L)`: when `G.recourseSet` is binary and
nonempty, `G.deprecCost ≥ 0`, `G.interdictSetAt wStar` is nonempty, and `θStar < l`,
`θStar < G.liftedSepOptVal wStar l` holds if and only if `θStar < G.fortVal wStar`. -/
theorem liftedSepOptVal_gt_iff_fortVal_gt (hY : ∀ y ∈ G.recourseSet, Optimization.IsBinaryVec y)
    (hYne : G.recourseSet.Nonempty) (hd : ∀ i, 0 ≤ G.deprecCost i)
    {wStar : N → ℝ} (hne : (G.interdictSetAt wStar).Nonempty) {l θStar : ℝ} (hl : θStar < l) :
    θStar < G.liftedSepOptVal wStar l ↔ θStar < G.fortVal wStar := by
  constructor
  · exact G.fortVal_gt_of_liftedSepOptVal_gt hY hYne hne
  · intro hfort
    obtain ⟨xStar, hxStar, hmax⟩ := G.exists_isMaxOn_interdictVal hne
    have hfort_eq : G.fortVal wStar = G.interdictVal xStar := by
      have hg : IsGreatest (G.interdictVal '' G.interdictSetAt wStar) (G.interdictVal xStar) :=
        ⟨⟨xStar, hxStar, rfl⟩, by rintro _ ⟨x', hx', rfl⟩; exact hmax hx'⟩
      rw [fortVal_apply, hg.csSup_eq]
    have hx_gt : θStar < G.interdictVal xStar := hfort_eq ▸ hfort
    let tStar : ℝ := min (G.interdictVal xStar) l
    have ht_gt : θStar < tStar := lt_min hx_gt hl
    have hxBin := ((G.mem_interdictSet_iff).mp ((G.mem_interdictSetAt_iff).mp hxStar).1).1
    have hmem : (xStar, tStar) ∈ G.liftedSepFeasible wStar l := by
      rw [mem_liftedSepFeasible_iff]
      refine ⟨hxStar, fun y hy ↦ ?_⟩
      rw [G.extremePointsRecourse_eq hY] at hy
      by_cases hdrop : ∃ i₀ : N,
          y i₀ * xStar i₀ ≠ 0 ∧ max (l - G.recourseCost ⬝ᵥ y) 0 < G.deprecCost i₀
      · obtain ⟨i₀, hnz, hlt⟩ := hdrop
        have hy1 : y i₀ = 1 := by
          rcases (Optimization.isBinary_iff (y i₀)).mp (hY y hy i₀) with h0 | h1
          · exfalso; apply hnz; simp [h0]
          · exact h1
        have hx1 : xStar i₀ = 1 := by
          rcases (Optimization.isBinary_iff (xStar i₀)).mp (hxBin i₀) with h0 | h1
          · exfalso; apply hnz; simp [h0]
          · exact h1
        have hterm : max (l - G.recourseCost ⬝ᵥ y) 0 ≤
            ∑ i, min (max (l - G.recourseCost ⬝ᵥ y) 0) (G.deprecCost i) * y i * xStar i := by
          have hsingle : min (max (l - G.recourseCost ⬝ᵥ y) 0) (G.deprecCost i₀) *
              y i₀ * xStar i₀ = max (l - G.recourseCost ⬝ᵥ y) 0 := by
            rw [hy1, hx1, mul_one, mul_one, min_eq_left hlt.le]
          have hsum :
              min (max (l - G.recourseCost ⬝ᵥ y) 0) (G.deprecCost i₀) * y i₀ * xStar i₀ ≤
                ∑ i, min (max (l - G.recourseCost ⬝ᵥ y) 0) (G.deprecCost i) * y i * xStar i :=
            Finset.single_le_sum (fun i _ ↦ mul_nonneg (mul_nonneg
              (le_min (le_max_right _ _) (hd i)) (hY y hy i).nonneg) (hxBin i).nonneg)
              (Finset.mem_univ i₀)
          exact hsingle.symm.trans_le hsum
        have hl_le : l ≤ G.liftedSepRHS l y xStar := by
          rw [liftedSepRHS_apply]
          linarith [le_max_left (l - G.recourseCost ⬝ᵥ y) 0]
        exact (min_le_right _ _).trans hl_le
      · push Not at hdrop
        have hsum_eq :
            ∑ i, min (max (l - G.recourseCost ⬝ᵥ y) 0) (G.deprecCost i) * y i * xStar i =
              ∑ i, G.deprecCost i * y i * xStar i := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          by_cases hzero : y i * xStar i = 0
          · rw [mul_assoc, hzero, mul_zero, mul_assoc, hzero, mul_zero]
          · have hle : G.deprecCost i ≤ max (l - G.recourseCost ⬝ᵥ y) 0 := hdrop i hzero
            rw [min_eq_right hle]
        have hrhs_eq : G.liftedSepRHS l y xStar = G.recourseObj xStar y := by
          rw [liftedSepRHS_apply, hsum_eq, ← sepCutRHS_apply, sepCutRHS_eq_recourseObj]
        rw [hrhs_eq]
        exact (min_le_left _ _).trans (G.interdictVal_le_recourseObj hY xStar hy)
    obtain ⟨p, _, hgreat⟩ := G.exists_isGreatest_liftedSep hY hYne hne l
    have hbdd : BddAbove (Prod.snd '' G.liftedSepFeasible wStar l) :=
      ⟨p.2, hgreat.2⟩
    have ht_le : tStar ≤ G.liftedSepOptVal wStar l := by
      rw [liftedSepOptVal_apply]
      exact le_csSup hbdd ⟨(xStar, tStar), hmem, rfl⟩
    exact ht_gt.trans_le ht_le

/-- If `G.liftedSepOptVal wStar l ≤ θStar` with `θStar < l` and `(G.interdictSetAt wStar).Nonempty`,
then `G.fortVal wStar ≤ θStar` (holding for fractional `wStar ∈ [0, 1]^N` as well as binary
`wStar`). -/
theorem fortVal_le_of_liftedSepOptVal_le (hY : ∀ y ∈ G.recourseSet, Optimization.IsBinaryVec y)
    (hYne : G.recourseSet.Nonempty) (hd : ∀ i, 0 ≤ G.deprecCost i)
    {wStar : N → ℝ} (hne : (G.interdictSetAt wStar).Nonempty) {l θStar : ℝ} (hl : θStar < l)
    (hle : G.liftedSepOptVal wStar l ≤ θStar) :
    G.fortVal wStar ≤ θStar := by
  by_contra! hlt
  exact absurd ((G.liftedSepOptVal_gt_iff_fortVal_gt hY hYne hd hne hl).mpr hlt)
    (not_lt.mpr hle)

/-- When `wStar ∈ G.fortSet` (integer fortification), `θStar < l`, and
`G.liftedSepOptVal wStar l ≤ θStar`, `(wStar, θStar)` is feasible for both the value-function and
fortification-cut single-level reformulations. -/
theorem isValueFuncFeasible_and_isFortCutFeasible_of_liftedSepOptVal_le
    (hBi : 0 ≤ G.interdictBudget) (hg : ∀ i, 0 ≤ G.interdictCost i)
    (hd : ∀ i, 0 ≤ G.deprecCost i) (hY : ∀ y ∈ G.recourseSet, Optimization.IsBinaryVec y)
    (hYne : G.recourseSet.Nonempty) {wStar : N → ℝ} (hw : wStar ∈ G.fortSet) {l θStar : ℝ}
    (hl : θStar < l) (hle : G.liftedSepOptVal wStar l ≤ θStar) :
    G.IsValueFuncFeasible wStar θStar ∧ G.IsFortCutFeasible wStar θStar := by
  have hwBin : Optimization.IsBinaryVec wStar := ((G.mem_fortSet_iff).mp hw).1
  have hne : (G.interdictSetAt wStar).Nonempty :=
    ⟨0, G.zero_mem_interdictSetAt hBi (fun i ↦ (hwBin i).le_one)⟩
  have hval : G.fortVal wStar ≤ θStar :=
    G.fortVal_le_of_liftedSepOptVal_le hY hYne hd hne hl hle
  have hvf : G.IsValueFuncFeasible wStar θStar :=
    (G.isValueFuncFeasible_iff wStar θStar).mpr ⟨hw, hval⟩
  exact ⟨hvf, (G.isFortCutFeasible_iff_isValueFuncFeasible hBi hg hd hY hYne).mpr hvf⟩

/-- Monotonicity of `(SEP-L)` in the artificial bound `l`: tightening `l₁ ≤ l₂` gives
`G.liftedSepOptVal wStar l₁ ≤ G.liftedSepOptVal wStar l₂`. -/
theorem liftedSepOptVal_mono_bound (hY : ∀ y ∈ G.recourseSet, Optimization.IsBinaryVec y)
    (hYne : G.recourseSet.Nonempty) {wStar : N → ℝ} (hne : (G.interdictSetAt wStar).Nonempty)
    {l₁ l₂ : ℝ} (hl : l₁ ≤ l₂) :
    G.liftedSepOptVal wStar l₁ ≤ G.liftedSepOptVal wStar l₂ := by
  have hsub : G.liftedSepFeasible wStar l₁ ⊆ G.liftedSepFeasible wStar l₂ := by
    intro p hp
    rw [mem_liftedSepFeasible_iff] at hp ⊢
    refine ⟨hp.1, fun y hy ↦ (hp.2 y hy).trans ?_⟩
    have hxBin := ((G.mem_interdictSet_iff).mp ((G.mem_interdictSetAt_iff).mp hp.1).1).1
    rw [G.extremePointsRecourse_eq hY] at hy
    rw [liftedSepRHS_apply, liftedSepRHS_apply]
    refine add_le_add le_rfl (Finset.sum_le_sum fun i _ ↦ ?_)
    have hcoeff : min (max (l₁ - G.recourseCost ⬝ᵥ y) 0) (G.deprecCost i) ≤
        min (max (l₂ - G.recourseCost ⬝ᵥ y) 0) (G.deprecCost i) :=
      min_le_min_right _ (max_le_max_right _ (sub_le_sub_right hl _))
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hcoeff (hY y hy i).nonneg) (hxBin i).nonneg
  obtain ⟨p₁, hp₁, _⟩ := G.exists_isGreatest_liftedSep hY hYne hne l₁
  obtain ⟨p₂, _, hgreat₂⟩ := G.exists_isGreatest_liftedSep hY hYne hne l₂
  have hne₁ : (Prod.snd '' G.liftedSepFeasible wStar l₁).Nonempty := ⟨p₁.2, p₁, hp₁, rfl⟩
  have hbdd₂ : BddAbove (Prod.snd '' G.liftedSepFeasible wStar l₂) := ⟨p₂.2, hgreat₂.2⟩
  rw [liftedSepOptVal_apply, liftedSepOptVal_apply]
  exact csSup_le_csSup hbdd₂ hne₁ (Set.image_mono hsub)

/-- Optimal attacker response check: if `(wStar, θStar)` is feasible for the fortification-cut
reformulation and `G.interdictVal xHat = θStar`, then `xHat` maximizes `G.interdictVal` over
`G.interdictSetAt wStar`. -/
theorem isMaxOn_interdictVal_of_fortCutFeasible {wStar xHat : N → ℝ} {θStar : ℝ}
    (hfeas : G.IsFortCutFeasible wStar θStar) (heq : G.interdictVal xHat = θStar) :
    IsMaxOn G.interdictVal (G.interdictSetAt wStar) xHat := by
  have hfort := (G.isFortCutFeasible_iff wStar θStar).mp hfeas
  have hwBin : Optimization.IsBinaryVec wStar := ((G.mem_fortSet_iff).mp hfort.1).1
  rw [isMaxOn_iff]
  intro x hx
  rw [heq, ← G.fortCutRHS_eq_interdictVal_of_mem_interdictSetAt hx (fun i ↦ (hwBin i).nonneg)]
  exact hfort.2 x (G.interdictSetAt_subset_interdictSet wStar hx)

/-- When `(wStar, θStar)` is fortification-cut feasible and `xHat ∈ G.interdictSetAt wStar`
attains `G.interdictVal xHat = θStar`, `G.fortVal wStar` equals `θStar`. -/
theorem fortVal_eq_of_mem_interdictSetAt_of_fortCutFeasible {wStar xHat : N → ℝ} {θStar : ℝ}
    (hfeas : G.IsFortCutFeasible wStar θStar) (hxHat : xHat ∈ G.interdictSetAt wStar)
    (heq : G.interdictVal xHat = θStar) :
    G.fortVal wStar = θStar := by
  have hmax : IsMaxOn G.interdictVal (G.interdictSetAt wStar) xHat :=
    G.isMaxOn_interdictVal_of_fortCutFeasible hfeas heq
  refine le_antisymm ?_ ?_
  · exact G.fortVal_le ⟨xHat, hxHat⟩ fun x hx ↦ heq ▸ hmax hx
  · exact heq ▸ G.interdictVal_le_fortVal hxHat

end LiftedSeparation

/-! ### Intended-domain witness verification -/

section Witness

private lemma twoAsset_rec0 :
    (fun i : Fin 2 ↦ if i = 0 then (0 : ℝ) else 1) ∈ twoAssetKnapsackGame.recourseSet := by
  rw [twoAssetKnapsackGame_recourseSet, Set.mem_ofPred_eq]
  exact ⟨fun i ↦ by fin_cases i <;> simp, by norm_num⟩

private lemma twoAsset_rec1 :
    (fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else 0) ∈ twoAssetKnapsackGame.recourseSet := by
  rw [twoAssetKnapsackGame_recourseSet, Set.mem_ofPred_eq]
  exact ⟨fun i ↦ by fin_cases i <;> simp, by norm_num⟩

private lemma twoAsset_interdictVal_xStar :
    let xStar : Fin 2 → ℝ := fun i ↦ if i = 0 then 0 else 1
    twoAssetKnapsackGame.interdictVal xStar = -2 := by
  intro xStar
  have hspec := twoAssetKnapsackGame_spec
  have hYne := hspec.2.2.2.2.2.2.2.1
  have hYbin := hspec.2.2.2.2.2.2.2.2.1
  refine le_antisymm ?_ ?_
  · refine (twoAssetKnapsackGame.interdictVal_le_recourseObj hYbin xStar twoAsset_rec1).trans ?_
    rw [recourseObj_apply, twoAssetKnapsackGame_recourseCost, twoAssetKnapsackGame_deprecCost]
    simp [dotProduct, xStar]
  · refine twoAssetKnapsackGame.le_interdictVal hYne xStar fun y hy ↦ ?_
    rw [twoAssetKnapsackGame_recourseSet, Set.mem_ofPred_eq] at hy
    rw [recourseObj_apply, twoAssetKnapsackGame_recourseCost, twoAssetKnapsackGame_deprecCost]
    simp only [dotProduct, Fin.sum_univ_two, xStar]
    norm_num
    have hy0 := (hy.1 0).le_one
    linarith

private lemma twoAsset_interdictVal_zero :
    twoAssetKnapsackGame.interdictVal 0 = -3 := by
  have hspec := twoAssetKnapsackGame_spec
  have hYne := hspec.2.2.2.2.2.2.2.1
  have hYbin := hspec.2.2.2.2.2.2.2.2.1
  refine le_antisymm ?_ ?_
  · refine (twoAssetKnapsackGame.interdictVal_le_recourseObj hYbin 0 twoAsset_rec0).trans ?_
    rw [recourseObj_apply, twoAssetKnapsackGame_recourseCost, twoAssetKnapsackGame_deprecCost]
    simp [dotProduct, Fin.sum_univ_two]
  · refine twoAssetKnapsackGame.le_interdictVal hYne 0 fun y hy ↦ ?_
    rw [twoAssetKnapsackGame_recourseSet, Set.mem_ofPred_eq] at hy
    rw [recourseObj_apply, twoAssetKnapsackGame_recourseCost, twoAssetKnapsackGame_deprecCost]
    simp only [dotProduct, Fin.sum_univ_two]
    norm_num
    rcases (Optimization.isBinary_iff (y 0)).mp (hy.1 0) with h0 | h0 <;>
      rcases (Optimization.isBinary_iff (y 1)).mp (hy.1 1) with h1 | h1
    · linarith
    · linarith
    · linarith
    · exfalso; linarith [hy.2]

private lemma twoAsset_xStar_interdictSetAt_zero :
    let xStar : Fin 2 → ℝ := fun i ↦ if i = 0 then 0 else 1
    xStar ∈ twoAssetKnapsackGame.interdictSetAt 0 := by
  intro xStar
  rw [mem_interdictSetAt_iff, mem_interdictSet_iff, twoAssetKnapsackGame_interdictCost,
    twoAssetKnapsackGame_interdictBudget]
  exact ⟨⟨fun i ↦ by fin_cases i <;> simp [xStar], by simp [dotProduct, Fin.sum_univ_two, xStar]⟩,
    fun i ↦ by fin_cases i <;> norm_num [xStar]⟩

private lemma twoAsset_fortVal_zero : twoAssetKnapsackGame.fortVal 0 = -2 := by
  let xStar : Fin 2 → ℝ := fun i ↦ if i = 0 then 0 else 1
  have hYbin := twoAssetKnapsackGame_spec.2.2.2.2.2.2.2.2.1
  refine le_antisymm ?_
    (twoAsset_interdictVal_xStar ▸
      twoAssetKnapsackGame.interdictVal_le_fortVal twoAsset_xStar_interdictSetAt_zero)
  refine twoAssetKnapsackGame.fortVal_le ⟨xStar, twoAsset_xStar_interdictSetAt_zero⟩ fun x hx ↦ ?_
  have hx_int := (twoAssetKnapsackGame.mem_interdictSet_iff).mp
    ((twoAssetKnapsackGame.mem_interdictSetAt_iff).mp hx).1
  have hdot : x 0 + x 1 ≤ 1 := by
    have hb := hx_int.2
    rw [twoAssetKnapsackGame_interdictCost, twoAssetKnapsackGame_interdictBudget] at hb
    simpa [dotProduct, Fin.sum_univ_two] using hb
  rcases (Optimization.isBinary_iff (x 0)).mp (hx_int.1 0) with hx0 | hx0 <;>
    rcases (Optimization.isBinary_iff (x 1)).mp (hx_int.1 1) with hx1 | hx1
  · refine (twoAssetKnapsackGame.interdictVal_le_recourseObj hYbin x twoAsset_rec0).trans ?_
    rw [recourseObj_apply, twoAssetKnapsackGame_recourseCost, twoAssetKnapsackGame_deprecCost]
    simp [dotProduct, Fin.sum_univ_two, hx1]; norm_num
  · refine (twoAssetKnapsackGame.interdictVal_le_recourseObj hYbin x twoAsset_rec1).trans ?_
    rw [recourseObj_apply, twoAssetKnapsackGame_recourseCost, twoAssetKnapsackGame_deprecCost]
    simp [dotProduct, hx0]
  · refine (twoAssetKnapsackGame.interdictVal_le_recourseObj hYbin x twoAsset_rec0).trans ?_
    rw [recourseObj_apply, twoAssetKnapsackGame_recourseCost, twoAssetKnapsackGame_deprecCost]
    simp [dotProduct, Fin.sum_univ_two, hx1]; norm_num
  · exfalso; linarith

/-- On `twoAssetKnapsackGame`, the extreme points of the convex hull of `recourseSet` coincide
with `recourseSet`. -/
theorem twoAssetKnapsackGame_extremePointsRecourse :
    twoAssetKnapsackGame.extremePointsRecourse = twoAssetKnapsackGame.recourseSet :=
  twoAssetKnapsackGame.extremePointsRecourse_eq twoAssetKnapsackGame_spec.2.2.2.2.2.2.2.2.1

private lemma twoAsset_lifted_mem {l : ℝ} (hl1 : l ≤ -2) :
    let xStar : Fin 2 → ℝ := fun i ↦ if i = 0 then 0 else 1
    (xStar, l) ∈ twoAssetKnapsackGame.liftedSepFeasible 0 l := by
  intro xStar
  rw [mem_liftedSepFeasible_iff]
  refine ⟨twoAsset_xStar_interdictSetAt_zero, fun y hy ↦ ?_⟩
  rw [twoAssetKnapsackGame_extremePointsRecourse, twoAssetKnapsackGame_recourseSet,
    Set.mem_ofPred_eq] at hy
  rw [liftedSepRHS_apply, twoAssetKnapsackGame_recourseCost, twoAssetKnapsackGame_deprecCost]
  simp only [dotProduct, Fin.sum_univ_two, xStar]
  rcases (Optimization.isBinary_iff (y 0)).mp (hy.1 0) with h0 | h0 <;>
    rcases (Optimization.isBinary_iff (y 1)).mp (hy.1 1) with h1 | h1
  · norm_num [h0, h1]; linarith
  · norm_num [h0, h1]; exact ⟨Or.inl (by linarith), by linarith⟩
  · norm_num [h0, h1]; linarith
  · exfalso; linarith [hy.2]

private lemma twoAsset_lifted_m25_val :
    twoAssetKnapsackGame.liftedSepOptVal 0 (-5 / 2) = -5 / 2 := by
  let xStar : Fin 2 → ℝ := fun i ↦ if i = 0 then 0 else 1
  have hYne := twoAssetKnapsackGame_spec.2.2.2.2.2.2.2.1
  have hYbin := twoAssetKnapsackGame_spec.2.2.2.2.2.2.2.2.1
  obtain ⟨p, hp, hgreat⟩ := twoAssetKnapsackGame.exists_isGreatest_liftedSep hYbin hYne
    ⟨xStar, twoAsset_xStar_interdictSetAt_zero⟩ (-5 / 2)
  refine le_antisymm ?_ ?_
  · rw [liftedSepOptVal_apply, hgreat.csSup_eq]
    have hy2 : xStar ∈ twoAssetKnapsackGame.extremePointsRecourse := by
      rw [twoAssetKnapsackGame_extremePointsRecourse]
      exact twoAsset_rec0
    have hp_le := ((twoAssetKnapsackGame.mem_liftedSepFeasible_iff).mp hp).2 xStar hy2
    have hxBin := ((twoAssetKnapsackGame.mem_interdictSet_iff).mp
      ((twoAssetKnapsackGame.mem_interdictSetAt_iff).mp
        ((twoAssetKnapsackGame.mem_liftedSepFeasible_iff).mp hp).1).1).1
    rw [liftedSepRHS_apply, twoAssetKnapsackGame_recourseCost, twoAssetKnapsackGame_deprecCost]
      at hp_le
    simp only [dotProduct, Fin.sum_univ_two, xStar] at hp_le
    norm_num at hp_le
    have hx1 : (1 / 2 : ℝ) * p.1 1 ≤ 1 / 2 :=
      mul_le_of_le_one_right (by norm_num) (hxBin 1).le_one
    linarith
  · rw [liftedSepOptVal_apply]
    exact le_csSup ⟨p.2, hgreat.2⟩ ⟨(xStar, (-5 / 2 : ℝ)), twoAsset_lifted_mem (by norm_num), rfl⟩

private lemma twoAsset_fortVal_xStar_le :
    let xStar : Fin 2 → ℝ := fun i ↦ if i = 0 then 0 else 1
    twoAssetKnapsackGame.fortVal xStar ≤ -3 := by
  intro xStar
  have hBi := twoAssetKnapsackGame_spec.2.2.2.2.2.1
  have hYbin := twoAssetKnapsackGame_spec.2.2.2.2.2.2.2.2.1
  have h0_at : (0 : Fin 2 → ℝ) ∈ twoAssetKnapsackGame.interdictSetAt xStar :=
    twoAssetKnapsackGame.zero_mem_interdictSetAt hBi (fun i ↦ by fin_cases i <;> norm_num [xStar])
  refine twoAssetKnapsackGame.fortVal_le ⟨0, h0_at⟩ fun x hx ↦ ?_
  have hx' := (twoAssetKnapsackGame.mem_interdictSetAt_iff).mp hx
  have hxBin := ((twoAssetKnapsackGame.mem_interdictSet_iff).mp hx'.1).1
  have hx1 : x 1 = 0 := by
    have hle := hx'.2 1
    have h0 := (hxBin 1).nonneg
    have hxStar1 : xStar 1 = 1 := by simp [xStar]
    linarith
  refine (twoAssetKnapsackGame.interdictVal_le_recourseObj hYbin x twoAsset_rec0).trans ?_
  rw [recourseObj_apply, twoAssetKnapsackGame_recourseCost, twoAssetKnapsackGame_deprecCost]
  simp [dotProduct, Fin.sum_univ_two, hx1]

/-- Witness verification of `(SEP)`, `(SEP-L)`, strict projection gap (`tHat < Φ_I(xHat)`),
monotonicity in the artificial bound, and the optimal attacker response check on
`twoAssetKnapsackGame`:
1. At `w = 0`, `θStar = -3`, and `l = -2`: `xStar = ![0, 1]` yields
   `(xStar, -2) ∈ sepFeasible 0`, `(xStar, -2) ∈ liftedSepFeasible 0 (-2)`,
   `sepOptVal 0 = fortVal 0 = liftedSepOptVal 0 (-2) = -2`, and `-3 < fortCutRHS xStar 0`.
2. At `l = -5 / 2` (`-3 < -5 / 2`): `(xStar, -5 / 2) ∈ liftedSepFeasible 0 (-5 / 2)` and
   `liftedSepOptVal 0 (-5 / 2) = -5 / 2`, demonstrating both the strict gap
   `tHat = -5 / 2 < -2 = interdictVal xStar` and strict monotonicity
   `liftedSepOptVal 0 (-5 / 2) < liftedSepOptVal 0 (-2)`.
3. For the optimal fortification `w₁ = ![0, 1]` and `θStar = -3`: `IsFortCutFeasible w₁ (-3)`,
   `0 ∈ interdictSetAt w₁`, `interdictVal 0 = -3`, `IsMaxOn interdictVal (interdictSetAt w₁) 0`,
   and `fortVal w₁ = -3`. -/
theorem twoAssetKnapsackGame_sep_witness :
    let xStar : Fin 2 → ℝ := fun i ↦ if i = 0 then 0 else 1
    (xStar, (-2 : ℝ)) ∈ twoAssetKnapsackGame.sepFeasible 0 ∧
    (xStar, (-2 : ℝ)) ∈ twoAssetKnapsackGame.liftedSepFeasible 0 (-2) ∧
    twoAssetKnapsackGame.sepOptVal 0 = -2 ∧
    twoAssetKnapsackGame.fortVal 0 = -2 ∧
    twoAssetKnapsackGame.liftedSepOptVal 0 (-2) = -2 ∧
    (-3 : ℝ) < twoAssetKnapsackGame.fortCutRHS xStar 0 ∧
    (xStar, (-5 / 2 : ℝ)) ∈ twoAssetKnapsackGame.liftedSepFeasible 0 (-5 / 2) ∧
    twoAssetKnapsackGame.liftedSepOptVal 0 (-5 / 2) = -5 / 2 ∧
    ((-3 : ℝ) < -5 / 2 ∧ (-5 / 2 : ℝ) < twoAssetKnapsackGame.interdictVal xStar) ∧
    twoAssetKnapsackGame.liftedSepOptVal 0 (-5 / 2) <
      twoAssetKnapsackGame.liftedSepOptVal 0 (-2) ∧
    twoAssetKnapsackGame.IsFortCutFeasible xStar (-3) ∧
    (0 : Fin 2 → ℝ) ∈ twoAssetKnapsackGame.interdictSetAt xStar ∧
    twoAssetKnapsackGame.interdictVal 0 = -3 ∧
    IsMaxOn twoAssetKnapsackGame.interdictVal (twoAssetKnapsackGame.interdictSetAt xStar) 0 ∧
    twoAssetKnapsackGame.fortVal xStar = -3 := by
  intro xStar
  have hspec := twoAssetKnapsackGame_spec
  have hg := hspec.2.1; have hd := hspec.2.2.1; have hBi := hspec.2.2.2.2.2.1
  have hYne := hspec.2.2.2.2.2.2.2.1; have hYbin := hspec.2.2.2.2.2.2.2.2.1
  have hxStar_at0 : xStar ∈ twoAssetKnapsackGame.interdictSetAt 0 :=
    twoAsset_xStar_interdictSetAt_zero
  have hxStar_val : twoAssetKnapsackGame.interdictVal xStar = -2 := twoAsset_interdictVal_xStar
  have hsep_mem : (xStar, (-2 : ℝ)) ∈ twoAssetKnapsackGame.sepFeasible 0 := by
    rw [mem_sepFeasible_iff]
    refine ⟨hxStar_at0, fun y hy ↦ ?_⟩
    rw [twoAssetKnapsackGame_extremePointsRecourse] at hy
    rw [sepCutRHS_eq_recourseObj, ← hxStar_val]
    exact twoAssetKnapsackGame.interdictVal_le_recourseObj hYbin xStar hy
  have hfort0_eq : twoAssetKnapsackGame.fortVal 0 = -2 := twoAsset_fortVal_zero
  have hsep_val : twoAssetKnapsackGame.sepOptVal 0 = -2 := by
    rw [twoAssetKnapsackGame.sepOptVal_eq_fortVal hYbin hYne ⟨xStar, hxStar_at0⟩, hfort0_eq]
  have hcut_gt : (-3 : ℝ) < twoAssetKnapsackGame.fortCutRHS xStar 0 := by
    rw [twoAssetKnapsackGame.fortCutRHS_eq_interdictVal_of_mem_interdictSetAt hxStar_at0
      (fun _ ↦ le_rfl), hxStar_val]
    norm_num
  have hlifted_m2_mem : (xStar, (-2 : ℝ)) ∈ twoAssetKnapsackGame.liftedSepFeasible 0 (-2) :=
    twoAsset_lifted_mem le_rfl
  have hlifted_m2_val : twoAssetKnapsackGame.liftedSepOptVal 0 (-2) = -2 := by
    obtain ⟨p, _, hgreat⟩ := twoAssetKnapsackGame.exists_isGreatest_liftedSep hYbin hYne
      ⟨xStar, hxStar_at0⟩ (-2)
    refine le_antisymm
      ((twoAssetKnapsackGame.liftedSepOptVal_le_fortVal hYbin hYne
        ⟨xStar, hxStar_at0⟩ (-2)).trans hfort0_eq.le) ?_
    rw [liftedSepOptVal_apply]
    exact le_csSup ⟨p.2, hgreat.2⟩ ⟨(xStar, (-2 : ℝ)), hlifted_m2_mem, rfl⟩
  have hlifted_m25_mem :
      (xStar, (-5 / 2 : ℝ)) ∈ twoAssetKnapsackGame.liftedSepFeasible 0 (-5 / 2) :=
    twoAsset_lifted_mem (by norm_num)
  have hlifted_m25_val : twoAssetKnapsackGame.liftedSepOptVal 0 (-5 / 2) = -5 / 2 :=
    twoAsset_lifted_m25_val
  have hgap : (-3 : ℝ) < -5 / 2 ∧ (-5 / 2 : ℝ) < twoAssetKnapsackGame.interdictVal xStar := by
    rw [hxStar_val]; norm_num
  have hmono : twoAssetKnapsackGame.liftedSepOptVal 0 (-5 / 2) <
      twoAssetKnapsackGame.liftedSepOptVal 0 (-2) := by
    rw [hlifted_m25_val, hlifted_m2_val]; norm_num
  have hxStar_fort : xStar ∈ twoAssetKnapsackGame.fortSet := by
    rw [mem_fortSet_iff, twoAssetKnapsackGame_fortCost, twoAssetKnapsackGame_fortBudget]
    exact ⟨fun i ↦ by fin_cases i <;> simp [xStar], by simp [dotProduct, Fin.sum_univ_two, xStar]⟩
  have h0_at_xStar : (0 : Fin 2 → ℝ) ∈ twoAssetKnapsackGame.interdictSetAt xStar :=
    twoAssetKnapsackGame.zero_mem_interdictSetAt hBi (fun i ↦ by fin_cases i <;> norm_num [xStar])
  have h0_val : twoAssetKnapsackGame.interdictVal 0 = -3 := twoAsset_interdictVal_zero
  have hfc : twoAssetKnapsackGame.IsFortCutFeasible xStar (-3) :=
    (twoAssetKnapsackGame.isFortCutFeasible_iff_isValueFuncFeasible hBi hg hd hYbin hYne).mpr
      ((twoAssetKnapsackGame.isValueFuncFeasible_iff xStar (-3)).mpr
        ⟨hxStar_fort, twoAsset_fortVal_xStar_le⟩)
  exact ⟨hsep_mem, hlifted_m2_mem, hsep_val, hfort0_eq, hlifted_m2_val, hcut_gt,
    hlifted_m25_mem, hlifted_m25_val, hgap, hmono, hfc, h0_at_xStar, h0_val,
    twoAssetKnapsackGame.isMaxOn_interdictVal_of_fortCutFeasible hfc h0_val,
    twoAssetKnapsackGame.fortVal_eq_of_mem_interdictSetAt_of_fortCutFeasible hfc h0_at_xStar
      h0_val⟩

/-- Fractional LP-relaxation witness on `twoAssetKnapsackGame` at `wFrac = ![0, 1 / 2]` and
`θStar = -3`: `(wFrac, -3)` satisfies `wFrac ∈ [0, 1]^2`, the fortification budget, and every
fortification cut, with `sepOptVal wFrac ≤ -3`, `liftedSepOptVal wFrac (-2) ≤ -3`, and
`fortVal wFrac ≤ -3`, yet `(wFrac, -3)` is infeasible for `(0-1 FG)` because
`wFrac ∉ twoAssetKnapsackGame.fortSet`. -/
theorem twoAssetKnapsackGame_fractional_sep_witness :
    let wFrac : Fin 2 → ℝ := fun i ↦ if i = 0 then 0 else 1 / 2
    Optimization.IsUnitIntervalVec wFrac ∧
    twoAssetKnapsackGame.fortCost ⬝ᵥ wFrac ≤ twoAssetKnapsackGame.fortBudget ∧
    (∀ x ∈ twoAssetKnapsackGame.interdictSet,
      twoAssetKnapsackGame.fortCutRHS x wFrac ≤ -3) ∧
    twoAssetKnapsackGame.sepOptVal wFrac ≤ -3 ∧
    twoAssetKnapsackGame.liftedSepOptVal wFrac (-2) ≤ -3 ∧
    twoAssetKnapsackGame.fortVal wFrac ≤ -3 ∧
    ¬ twoAssetKnapsackGame.IsValueFuncFeasible wFrac (-3) ∧
    ¬ twoAssetKnapsackGame.IsFortCutFeasible wFrac (-3) := by
  intro wFrac
  have hspec := twoAssetKnapsackGame_spec
  have hBi := hspec.2.2.2.2.2.1
  have hYne := hspec.2.2.2.2.2.2.2.1
  have hYbin := hspec.2.2.2.2.2.2.2.2.1
  have hw_unit : Optimization.IsUnitIntervalVec wFrac := by
    intro i
    fin_cases i <;> norm_num [wFrac]
  have hw_budget :
      twoAssetKnapsackGame.fortCost ⬝ᵥ wFrac ≤ twoAssetKnapsackGame.fortBudget := by
    rw [twoAssetKnapsackGame_fortCost, twoAssetKnapsackGame_fortBudget]
    simp only [dotProduct, Fin.sum_univ_two, wFrac]
    norm_num
  have hcuts : ∀ x ∈ twoAssetKnapsackGame.interdictSet,
      twoAssetKnapsackGame.fortCutRHS x wFrac ≤ -3 := by
    intro x hx
    rw [mem_interdictSet_iff, twoAssetKnapsackGame_interdictCost,
      twoAssetKnapsackGame_interdictBudget] at hx
    have hxBin := hx.1
    have hdot : x 0 + x 1 ≤ 1 := by
      simpa [dotProduct, Fin.sum_univ_two] using hx.2
    rw [fortCutRHS_apply]
    rcases (Optimization.isBinary_iff (x 0)).mp (hxBin 0) with hx0 | hx0 <;>
      rcases (Optimization.isBinary_iff (x 1)).mp (hxBin 1) with hx1 | hx1
    · have hval : twoAssetKnapsackGame.interdictVal x ≤ -3 := by
        refine (twoAssetKnapsackGame.interdictVal_le_recourseObj hYbin x twoAsset_rec0).trans ?_
        rw [recourseObj_apply, twoAssetKnapsackGame_recourseCost, twoAssetKnapsackGame_deprecCost]
        simp [dotProduct, Fin.sum_univ_two, hx1]
      have hpen : ∑ i : Fin 2, twoAssetKnapsackGame.deprecCost i * x i * wFrac i = 0 := by
        rw [twoAssetKnapsackGame_deprecCost]
        simp [Fin.sum_univ_two, hx0, hx1]
      linarith
    · have hval : twoAssetKnapsackGame.interdictVal x ≤ -2 := by
        refine (twoAssetKnapsackGame.interdictVal_le_recourseObj hYbin x twoAsset_rec1).trans ?_
        rw [recourseObj_apply, twoAssetKnapsackGame_recourseCost, twoAssetKnapsackGame_deprecCost]
        simp [dotProduct, hx0]
      have hpen : ∑ i : Fin 2, twoAssetKnapsackGame.deprecCost i * x i * wFrac i = 3 / 2 := by
        rw [twoAssetKnapsackGame_deprecCost]
        simp [Fin.sum_univ_two, hx1, wFrac]
        norm_num
      linarith
    · have hval : twoAssetKnapsackGame.interdictVal x ≤ -3 := by
        refine (twoAssetKnapsackGame.interdictVal_le_recourseObj hYbin x twoAsset_rec0).trans ?_
        rw [recourseObj_apply, twoAssetKnapsackGame_recourseCost, twoAssetKnapsackGame_deprecCost]
        simp [dotProduct, Fin.sum_univ_two, hx1]
      have hpen : ∑ i : Fin 2, twoAssetKnapsackGame.deprecCost i * x i * wFrac i = 0 := by
        rw [twoAssetKnapsackGame_deprecCost]
        simp [Fin.sum_univ_two, hx1, wFrac]
      linarith
    · exfalso; linarith
  have hne : (twoAssetKnapsackGame.interdictSetAt wFrac).Nonempty :=
    ⟨0, twoAssetKnapsackGame.zero_mem_interdictSetAt hBi (fun i ↦ (hw_unit i).2)⟩
  have hfort_le : twoAssetKnapsackGame.fortVal wFrac ≤ -3 := by
    refine twoAssetKnapsackGame.fortVal_le hne fun x hx ↦ ?_
    rw [← twoAssetKnapsackGame.fortCutRHS_eq_interdictVal_of_mem_interdictSetAt hx
      (fun i ↦ (hw_unit i).1)]
    exact hcuts x (twoAssetKnapsackGame.interdictSetAt_subset_interdictSet wFrac hx)
  have hsep_le : twoAssetKnapsackGame.sepOptVal wFrac ≤ -3 := by
    rw [twoAssetKnapsackGame.sepOptVal_eq_fortVal hYbin hYne hne]
    exact hfort_le
  have hlifted_le : twoAssetKnapsackGame.liftedSepOptVal wFrac (-2) ≤ -3 :=
    (twoAssetKnapsackGame.liftedSepOptVal_le_fortVal hYbin hYne hne (-2)).trans hfort_le
  have hnot_fort : wFrac ∉ twoAssetKnapsackGame.fortSet := by
    intro hw
    have hw1 := (Optimization.isBinary_iff (wFrac 1)).mp (((mem_fortSet_iff _).mp hw).1 1)
    rcases hw1 with h | h <;> norm_num [wFrac] at h
  have hnot_vf : ¬ twoAssetKnapsackGame.IsValueFuncFeasible wFrac (-3) :=
    fun h ↦ hnot_fort ((twoAssetKnapsackGame.isValueFuncFeasible_iff wFrac (-3)).mp h).1
  have hnot_fc : ¬ twoAssetKnapsackGame.IsFortCutFeasible wFrac (-3) :=
    fun h ↦ hnot_fort ((twoAssetKnapsackGame.isFortCutFeasible_iff wFrac (-3)).mp h).1
  exact ⟨hw_unit, hw_budget, hcuts, hsep_le, hlifted_le, hfort_le, hnot_vf, hnot_fc⟩

end Witness

end FortificationGame

end Papers.arxiv_2111_13400
