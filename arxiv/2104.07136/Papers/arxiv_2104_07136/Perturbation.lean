module

/- Source paper attribution (adapted work):
   Adapted from: Alirio Gómez Gómez and Pedro L. Kaufmann,
   "On the Vapnik-Chervonenkis dimension of products of intervals in $\mathbb{R}^d$",
   arXiv:2104.07136 (2021-04-14), https://arxiv.org/abs/2104.07136.
   Copyright (c) 2021 Alirio Gómez Gómez and Pedro L. Kaufmann, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (Section 5 of CC BY 4.0). Modifications: AI-generated Lean 4
   formalization adapted from the source preprint; no endorsement by the
   original authors is implied.
-/

public import Papers.arxiv_2104_07136.Defs

/-!
# Coordinate-Injective Perturbation of Shattered Sets in $\ell_\infty^d$

Formalization of the coordinate-perturbation proposition (``) for
Alirio Gómez Gómez and Pedro L. Kaufmann, *On the Vapnik-Chervonenkis dimension of products of
intervals in $\mathbb{R}^d$* (`arxiv.tex`, arXiv:2104.07136).
Every finite subset $A \subset \ell_\infty^d$ shattered by either the closed ball class
$\mathcal{C}_d$ or the degenerate ball class $\mathcal{D}_d^F$ (for any $F \subseteq \ell_\infty^d$)
can be perturbed into a shattered set $A'$ of the same cardinality on which every coordinate
projection $\pi_j$ is injective.

## Main declarations

- `Papers.arxiv_2104_07136.exists_shattersSet_card_eq_injOn_linftyBallClass`:
  coordinate-injective perturbation of finite $\mathcal{C}_d$-shattered sets (`Set.InjOn` form).
- `Papers.arxiv_2104_07136.exists_shattersSet_card_eq_injOn_coord_linftyBallClass`:
  coordinate-injective perturbation of finite $\mathcal{C}_d$-shattered sets (`Finset.image`
  cardinality form).
- `Papers.arxiv_2104_07136.exists_shattersSet_card_eq_injOn_degenerateBallClassContaining`:
  coordinate-injective perturbation of finite $\mathcal{D}_d^F$-shattered sets for arbitrary
  $F \subseteq \ell_\infty^d$ (`Set.InjOn` form).
- `Papers.arxiv_2104_07136.exists_shattersSet_card_eq_injOn_coord_degenerateBallClassContaining`:
  coordinate-injective perturbation of finite $\mathcal{D}_d^F$-shattered sets for arbitrary
  $F \subseteq \ell_\infty^d$ (`Finset.image` cardinality form).
- `Papers.arxiv_2104_07136.nondegenerateRectClass`,
  `Papers.arxiv_2104_07136.exists_shattersSet_card_eq_injOn_nondegenerateRectClass`,
  `Papers.arxiv_2104_07136.exists_shattersSet_card_eq_injOn_coord_nondegenerateRectClass`,
  `Papers.arxiv_2104_07136.exists_shattersSet_card_eq_injOn_nondegenerateIntervalBox`,
  `Papers.arxiv_2104_07136.exists_shattersSet_card_eq_injOn_closedBall`,
  `Papers.arxiv_2104_07136.exists_shattersSet_card_eq_injOn_coord_closedBall`:
  coordinate-injective perturbation for non-degenerate rectangles (bounded and possibly unbounded)
  and closed balls with respect to any norm on $\mathbb{R}^d$.

## Source correspondence

Corresponds to `arxiv.tex` (arXiv:2104.07136, 2021-04-14):
- Section 2, Proposition 2 (``):
  `exists_shattersSet_card_eq_injOn_linftyBallClass`,
  `exists_shattersSet_card_eq_injOn_coord_linftyBallClass`,
  `exists_shattersSet_card_eq_injOn_degenerateBallClassContaining`,
  `exists_shattersSet_card_eq_injOn_coord_degenerateBallClassContaining`.
- Section 2, Remark after Proposition 2:
  `nondegenerateRectClass`,
  `exists_shattersSet_card_eq_injOn_nondegenerateRectClass`,
  `exists_shattersSet_card_eq_injOn_coord_nondegenerateRectClass`,
  `exists_shattersSet_card_eq_injOn_nondegenerateIntervalBox`,
  `exists_shattersSet_card_eq_injOn_closedBall`,
  `exists_shattersSet_card_eq_injOn_coord_closedBall`.

## Formalization Notes

Minor typographical slips in `` of `arxiv.tex`:
- The statement writes $A' \subset \mathbb{R}$ where $A' \subset \mathbb{R}^d$ ($\ell_\infty^d$)
  is intended (as $\pi_j : \mathbb{R}^d \to \mathbb{R}$ acts on $A'$).
- The proof writes $d(A \setminus \{\mathbf{x}\}, C_j) > 0$ for $\mathbf{x} \in C_j$, whereas the
  positive separation is between $A \setminus C_j$ and $C_j$.
- The proof writes $\pi_j(\mathbf{x}) \notin \pi_j(A \setminus \{\mathbf{x}\})$ where the
  perturbed point $\mathbf{x}'$ is intended.
-/

@[expose] public section

namespace Papers.arxiv_2104_07136

open ProbabilityTheory

/-! ### 1. Open-Neighborhood Perturbation Machinery -/

section PerturbationHelpers

private lemma mem_iff_mem_of_inter_eq {α : Type*} {A T : Finset α} {C : Set α}
    (hAC : (A : Set α) ∩ C = (T : Set α)) {y : α} (hyA : y ∈ A) :
    y ∈ C ↔ y ∈ T := by
  constructor
  · intro hyC
    have hyAC : y ∈ (A : Set α) ∩ C := ⟨Finset.mem_coe.mpr hyA, hyC⟩
    rw [hAC] at hyAC
    exact Finset.mem_coe.mp hyAC
  · intro hyT
    have hyAC : y ∈ (A : Set α) ∩ C := hAC.symm ▸ Finset.mem_coe.mpr hyT
    exact hyAC.2

private lemma exists_perturb_point_of_open_pert {d : ℕ} {E : Type*} [TopologicalSpace E]
    [DecidableEq E] (e : E ≃ₜ (Fin d → ℝ)) {𝒞 : Set (Set E)} {A : Finset E} {x : E}
    (hxA : x ∈ A)
    (hpert : ∀ T ∈ A.powerset, ∃ C ∈ 𝒞, ∃ V : Set E,
      IsOpen V ∧ x ∈ V ∧ (∀ y ∈ A.erase x, y ∈ C ↔ y ∈ T) ∧
        (x ∈ T → V ⊆ C) ∧ (x ∉ T → Disjoint V C)) :
    ∃ x' : E,
      x' ∉ A.erase x ∧
      (∀ j : Fin d, e x' j ∉ (A.erase x).image (fun y : E ↦ e y j)) ∧
      ShattersSet 𝒞 ((insert x' (A.erase x) : Finset E) : Set E) := by
  classical
  have hchoice : ∀ T : A.powerset,
      ∃ p : Set E × Set E,
        p.1 ∈ 𝒞 ∧ IsOpen p.2 ∧ x ∈ p.2 ∧
          (∀ y ∈ A.erase x, y ∈ p.1 ↔ y ∈ T.1) ∧
          (x ∈ T.1 → p.2 ⊆ p.1) ∧
          (x ∉ T.1 → Disjoint p.2 p.1) := fun T ↦ by
    obtain ⟨C, hC, V, hVopen, hxV, hmem, hin, hout⟩ := hpert T.1 T.2
    exact ⟨(C, V), hC, hVopen, hxV, hmem, hin, hout⟩
  let C_of : A.powerset → Set E := fun T ↦ (Classical.choose (hchoice T)).1
  let V_of : A.powerset → Set E := fun T ↦ (Classical.choose (hchoice T)).2
  have hspec : ∀ T : A.powerset,
      C_of T ∈ 𝒞 ∧ IsOpen (V_of T) ∧ x ∈ V_of T ∧
        (∀ y ∈ A.erase x, y ∈ C_of T ↔ y ∈ T.1) ∧
        (x ∈ T.1 → V_of T ⊆ C_of T) ∧
        (x ∉ T.1 → Disjoint (V_of T) (C_of T)) :=
    fun T ↦ Classical.choose_spec (hchoice T)
  let V : Set E := ⋂ T : A.powerset, V_of T
  have hVopen : IsOpen V := isOpen_iInter_of_finite fun T ↦ (hspec T).2.1
  have hxV : x ∈ V := Set.mem_iInter.mpr fun T ↦ (hspec T).2.2.1
  let U : Set (Fin d → ℝ) := e.symm ⁻¹' V
  have hUopen : IsOpen U := hVopen.preimage e.symm.continuous
  have hxU : e x ∈ U := by simpa [U] using hxV
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp (hUopen.mem_nhds hxU)
  let s : ℝ := r / 2
  have hs_pos : 0 < s := half_pos hr_pos
  have hcoord : ∀ j : Fin d,
      ∃ a ∈ Set.Ioo (e x j - s) (e x j + s),
        a ∉ (A.erase x).image (fun y : E ↦ e y j) :=
    fun j ↦ (Set.Ioo_infinite (by linarith : e x j - s < e x j + s)).exists_notMem_finset _
  let y' : Fin d → ℝ := fun j ↦ Classical.choose (hcoord j)
  let x' : E := e.symm y'
  have hx'_mem : ∀ j : Fin d, e x' j ∈ Set.Ioo (e x j - s) (e x j + s) := fun j ↦ by
    simpa [x', y'] using (Classical.choose_spec (hcoord j)).1
  have hx'_coord : ∀ j : Fin d, e x' j ∉ (A.erase x).image (fun y : E ↦ e y j) :=
    fun j ↦ by simpa [x', y'] using (Classical.choose_spec (hcoord j)).2
  have hx'_not : x' ∉ A.erase x := by
    intro hmem
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · have hxeq : x' = x := e.injective (funext fun j ↦ Fin.elim0 j)
      exact (Finset.mem_erase.mp hmem).1 hxeq
    · exact hx'_coord ⟨0, hd⟩ (Finset.mem_image_of_mem _ hmem)
  have hy'_ball : y' ∈ Metric.ball (e x) r := by
    rw [Metric.mem_ball, dist_pi_lt_iff hr_pos]
    intro j
    obtain ⟨h1, h2⟩ := by simpa [x'] using hx'_mem j
    dsimp [s] at h1 h2
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  have hx'_V : x' ∈ V := by
    have hy'U : y' ∈ U := hr_sub hy'_ball
    simpa [U, x'] using hy'U
  refine ⟨x', hx'_not, hx'_coord, shattersSet_iff.mpr fun S hS ↦ ?_⟩
  let T₀ : Finset E := (A.erase x).filter (fun y ↦ y ∈ S)
  let T : Finset E := if x' ∈ S then insert x T₀ else T₀
  have hT₀_sub : T₀ ⊆ A.erase x := Finset.filter_subset _ _
  have hT_sub : T ⊆ A := by
    by_cases hx'S : x' ∈ S
    · simp only [T, hx'S, ↓reduceIte]
      exact Finset.insert_subset_iff.mpr ⟨hxA, hT₀_sub.trans (Finset.erase_subset x A)⟩
    · simp only [T, hx'S, ↓reduceIte]
      exact hT₀_sub.trans (Finset.erase_subset x A)
  let pT : A.powerset := ⟨T, Finset.mem_powerset.mpr hT_sub⟩
  have hx_not_T₀ : x ∉ T₀ := fun hxT₀ ↦ Finset.notMem_erase x A (hT₀_sub hxT₀)
  have hx_mem_T : x ∈ T ↔ x' ∈ S := by
    by_cases hx'S : x' ∈ S <;> simp [T, hx'S, hx_not_T₀]
  have hy_mem_T : ∀ y ∈ A.erase x, y ∈ T ↔ y ∈ S := fun y hy ↦ by
    have hyx : y ≠ x := (Finset.mem_erase.mp hy).1
    by_cases hx'S : x' ∈ S <;> simp [T, T₀, hx'S, hy, hyx]
  obtain ⟨hC, _, _, hmem_C, hin_C, hout_C⟩ := hspec pT
  have hx'_Vp : x' ∈ V_of pT := Set.mem_iInter.mp hx'_V pT
  have hx'_mem_C : x' ∈ C_of pT ↔ x' ∈ S := by
    constructor
    · intro hx'C
      by_contra hx'S
      have hx_not_T : x ∉ pT.1 := fun hxT ↦ hx'S (hx_mem_T.mp hxT)
      exact Set.disjoint_left.mp (hout_C hx_not_T) hx'_Vp hx'C
    · intro hx'S
      exact hin_C (hx_mem_T.mpr hx'S) hx'_Vp
  refine ⟨C_of pT, hC, Set.Subset.antisymm ?_ ?_⟩
  · rintro z ⟨hz_ins, hzC⟩
    rcases Finset.mem_insert.mp (Finset.mem_coe.mp hz_ins) with rfl | hz_erase
    · exact hx'_mem_C.mp hzC
    · exact (hy_mem_T z hz_erase).mp ((hmem_C z hz_erase).mp hzC)
  · intro z hzS
    have hz_ins : z ∈ insert x' (A.erase x) := Finset.mem_coe.mp (hS hzS)
    refine ⟨Finset.mem_coe.mpr hz_ins, ?_⟩
    rcases Finset.mem_insert.mp hz_ins with rfl | hz_erase
    · exact hx'_mem_C.mpr hzS
    · exact (hmem_C z hz_erase).mpr ((hy_mem_T z hz_erase).mpr hzS)

private lemma exists_shattersSet_card_eq_injOn_of_open_pert {d : ℕ} {E : Type*}
    [TopologicalSpace E] [DecidableEq E] (e : E ≃ₜ (Fin d → ℝ)) {𝒞 : Set (Set E)}
    (hpert : ∀ (A : Finset E) (x : E),
      x ∈ A → ShattersSet 𝒞 (A : Set E) →
      ∀ T ∈ A.powerset, ∃ C ∈ 𝒞, ∃ V : Set E,
        IsOpen V ∧ x ∈ V ∧ (∀ y ∈ A.erase x, y ∈ C ↔ y ∈ T) ∧
          (x ∈ T → V ⊆ C) ∧ (x ∉ T → Disjoint V C))
    {A : Finset E} (hA : ShattersSet 𝒞 (A : Set E)) :
    ∃ A' : Finset E,
      A'.card = A.card ∧
      ShattersSet 𝒞 (A' : Set E) ∧
      ∀ j : Fin d, Set.InjOn (fun x : E ↦ e x j) (A' : Set E) := by
  classical
  have hstep : ∀ (R G : Finset E),
      Disjoint G R →
      ShattersSet 𝒞 ((G ∪ R : Finset E) : Set E) →
      (∀ j : Fin d, Set.InjOn (fun y : E ↦ e y j) (G : Set E)) →
      ∃ A' : Finset E,
        A'.card = (G ∪ R).card ∧
        ShattersSet 𝒞 (A' : Set E) ∧
        ∀ j : Fin d, Set.InjOn (fun y : E ↦ e y j) (A' : Set E) := by
    intro R
    induction R using Finset.induction_on with
    | empty =>
      intro G _ hS hG
      exact ⟨G, by simp, by simpa using hS, hG⟩
    | @insert r R₀ hr ih =>
      intro G hdisj hS hG
      let A_cur : Finset E := G ∪ insert r R₀
      have hrA : r ∈ A_cur := Finset.mem_union_right G (Finset.mem_insert_self r R₀)
      obtain ⟨r', hr'not, hr'coord, hr'shat⟩ :=
        exists_perturb_point_of_open_pert e hrA (hpert A_cur r hrA hS)
      have hrG : r ∉ G := Finset.disjoint_right.mp hdisj (Finset.mem_insert_self r R₀)
      have hrGR₀ : r ∉ G ∪ R₀ := by simp [hrG, hr]
      have hA_cur_eq : A_cur = insert r (G ∪ R₀) := by dsimp [A_cur]; rw [Finset.union_insert]
      have herase : A_cur.erase r = G ∪ R₀ := by
        rw [hA_cur_eq, Finset.erase_insert hrGR₀]
      rw [herase] at hr'not hr'coord hr'shat
      let G' : Finset E := insert r' G
      have hdisj' : Disjoint G' R₀ := by
        refine Finset.disjoint_insert_left.mpr ⟨?_, ?_⟩
        · exact fun hr'R₀ ↦ hr'not (Finset.mem_union_right G hr'R₀)
        · exact hdisj.mono_right (Finset.subset_insert r R₀)
      have hunion' : G' ∪ R₀ = insert r' (G ∪ R₀) := Finset.insert_union r' G R₀
      have hS' : ShattersSet 𝒞 ((G' ∪ R₀ : Finset E) : Set E) := by
        rw [hunion']
        exact hr'shat
      have hG' :
          ∀ j : Fin d, Set.InjOn (fun y : E ↦ e y j) (G' : Set E) := by
        intro j y₁ hy₁ y₂ hy₂ heq
        rcases Finset.mem_insert.mp (Finset.mem_coe.mp hy₁) with rfl | hy₁G <;>
          rcases Finset.mem_insert.mp (Finset.mem_coe.mp hy₂) with rfl | hy₂G
        · rfl
        · exact False.elim
            (hr'coord j (Finset.mem_image.mpr ⟨y₂, Finset.mem_union_left R₀ hy₂G, heq.symm⟩))
        · exact False.elim
            (hr'coord j (Finset.mem_image.mpr ⟨y₁, Finset.mem_union_left R₀ hy₁G, heq⟩))
        · exact hG j (Finset.mem_coe.mpr hy₁G) (Finset.mem_coe.mpr hy₂G) heq
      obtain ⟨A', hcard', hshat', hinj'⟩ := ih G' hdisj' hS' hG'
      refine ⟨A', ?_, hshat', hinj'⟩
      rw [hcard', hunion', Finset.card_insert_of_notMem hr'not, Finset.union_insert,
        Finset.card_insert_of_notMem hrGR₀]
  obtain ⟨A', hcard, hshat, hinj⟩ :=
    hstep A ∅ (Finset.disjoint_empty_left A) (by simpa using hA) (fun _ ↦ by simp)
  exact ⟨A', by simpa using hcard, hshat, hinj⟩

private noncomputable def linftyHomeomorph (d : ℕ) : LinftySpace d ≃ₜ (Fin d → ℝ) :=
  PiLp.homeomorph ⊤ (fun _ : Fin d ↦ ℝ)

private lemma linftyHomeomorph_apply {d : ℕ} (x : LinftySpace d) (j : Fin d) :
    linftyHomeomorph d x j = x j := rfl

end PerturbationHelpers

/-! ### 2. Perturbation for Closed Balls in $\ell_\infty^d$ and Arbitrary Normed $\mathbb{R}^d$ -/

section ClosedBalls

private lemma closedBall_open_pert {E : Type*} [MetricSpace E] [DecidableEq E]
    (A : Finset E) (x : E) (hxA : x ∈ A)
    (hA : ShattersSet
      { C : Set E | ∃ (c : E) (r : ℝ), 0 ≤ r ∧ Metric.closedBall c r = C } (A : Set E))
    (T : Finset E) (hTA : T ∈ A.powerset) :
    ∃ C ∈ { C : Set E | ∃ (c : E) (r : ℝ), 0 ≤ r ∧ Metric.closedBall c r = C },
      ∃ V : Set E, IsOpen V ∧ x ∈ V ∧ (∀ y ∈ A.erase x, y ∈ C ↔ y ∈ T) ∧
        (x ∈ T → V ⊆ C) ∧ (x ∉ T → Disjoint V C) := by
  classical
  obtain ⟨C, ⟨c, r, hr, rfl⟩, hAC⟩ :=
    shattersSet_iff.mp hA (Finset.coe_subset.mpr (Finset.mem_powerset.mp hTA))
  by_cases hxT : x ∈ T
  · have hxC : x ∈ Metric.closedBall c r := (mem_iff_mem_of_inter_eq hAC hxA).mpr hxT
    let B : Finset E := A.filter (fun y ↦ y ∉ Metric.closedBall c r)
    have hδ : ∃ δ : ℝ, 0 < δ ∧ ∀ y ∈ B, r + δ < dist y c := by
      rcases B.eq_empty_or_nonempty with hB | hB
      · exact ⟨1, zero_lt_one, fun y hy ↦ by simp [hB] at hy⟩
      · let dists : Finset ℝ := B.image (fun y ↦ dist y c - r)
        have hd_ne : dists.Nonempty := hB.image _
        have hm_pos : 0 < dists.min' hd_ne := by
          obtain ⟨y, hyB, hy_eq⟩ := Finset.mem_image.mp (Finset.min'_mem dists hd_ne)
          have hynot : y ∉ Metric.closedBall c r := (Finset.mem_filter.mp hyB).2
          have hlt : r < dist y c := lt_of_not_ge (Metric.mem_closedBall.not.mp hynot)
          linarith
        refine ⟨dists.min' hd_ne / 2, half_pos hm_pos, fun y hyB ↦ ?_⟩
        have hle : dists.min' hd_ne ≤ dist y c - r :=
          Finset.min'_le dists _ (Finset.mem_image_of_mem _ hyB)
        linarith
    obtain ⟨δ, hδ_pos, hδ_lt⟩ := hδ
    refine ⟨Metric.closedBall c (r + δ), ⟨c, r + δ, by linarith, rfl⟩,
      Metric.ball c (r + δ), Metric.isOpen_ball, ?_, ?_, fun _ ↦ Metric.ball_subset_closedBall,
      fun hxnot ↦ absurd hxT hxnot⟩
    · exact Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hxC).trans_lt (by linarith))
    · intro y hy
      have hyA : y ∈ A := (Finset.mem_erase.mp hy).2
      rw [← mem_iff_mem_of_inter_eq hAC hyA]
      constructor
      · intro hyC'
        by_contra hynot
        have hyB : y ∈ B := Finset.mem_filter.mpr ⟨hyA, hynot⟩
        have hdist : r + δ < dist y c := hδ_lt y hyB
        linarith [Metric.mem_closedBall.mp hyC']
      · intro hyC
        exact Metric.mem_closedBall.mpr ((Metric.mem_closedBall.mp hyC).trans (by linarith))
  · have hx_not_C : x ∉ Metric.closedBall c r :=
      fun hxC ↦ hxT ((mem_iff_mem_of_inter_eq hAC hxA).mp hxC)
    refine ⟨Metric.closedBall c r, ⟨c, r, hr, rfl⟩,
      (Metric.closedBall c r)ᶜ, Metric.isClosed_closedBall.isOpen_compl, hx_not_C, ?_,
      fun hxmem ↦ absurd hxmem hxT, fun _ ↦ disjoint_compl_left⟩
    intro y hy
    exact mem_iff_mem_of_inter_eq hAC (Finset.mem_erase.mp hy).2

/-- Every finite subset $A \subset \ell_\infty^d$ shattered by $\mathcal{C}_d$ can be perturbed
to a $\mathcal{C}_d$-shattered finite set $A'$ of the same cardinality such that every coordinate
projection $x \mapsto x_j$ is injective on $A'$. -/
theorem exists_shattersSet_card_eq_injOn_linftyBallClass
    {d : ℕ} {A : Finset (LinftySpace d)}
    (hA : ShattersSet (linftyBallClass d) (A : Set (LinftySpace d))) :
    ∃ A' : Finset (LinftySpace d),
      A'.card = A.card ∧
      ShattersSet (linftyBallClass d) (A' : Set (LinftySpace d)) ∧
      ∀ j : Fin d, Set.InjOn (fun x : LinftySpace d ↦ x j) (A' : Set (LinftySpace d)) := by
  classical
  simpa only [linftyHomeomorph_apply, linftyBallClass_def] using
    exists_shattersSet_card_eq_injOn_of_open_pert (linftyHomeomorph d) closedBall_open_pert hA

/-- Every finite subset $A \subset \ell_\infty^d$ shattered by $\mathcal{C}_d$ can be perturbed
to a $\mathcal{C}_d$-shattered finite set $A'$ of the same cardinality such that every coordinate
projection image has cardinality $|A'|$. -/
theorem exists_shattersSet_card_eq_injOn_coord_linftyBallClass
    {d : ℕ} {A : Finset (LinftySpace d)}
    (hA : ShattersSet (linftyBallClass d) (A : Set (LinftySpace d))) :
    ∃ A' : Finset (LinftySpace d),
      A'.card = A.card ∧
      ShattersSet (linftyBallClass d) (A' : Set (LinftySpace d)) ∧
      ∀ j : Fin d, (A'.image fun x : LinftySpace d ↦ x j).card = A'.card := by
  obtain ⟨A', hcard, hshat, hinj⟩ := exists_shattersSet_card_eq_injOn_linftyBallClass hA
  exact ⟨A', hcard, hshat, fun j ↦ Finset.card_image_of_injOn (hinj j)⟩

/-- Coordinate-injective perturbation for closed balls with respect to any norm on
$\mathbb{R}^d$ (`Set.InjOn` form): if $E$ is a real normed space linearly isomorphic to
$\mathbb{R}^d$ via $e : E \simeq_{\mathbb{R}} \mathbb{R}^d$ and $A \subset E$ is finitely
shattered by the family of closed balls of nonnegative radius in $E$, then there exists a shattered
set $A' \subset E$ of the same cardinality on which every coordinate functional $x \mapsto (e x)_j$
is injective. -/
theorem exists_shattersSet_card_eq_injOn_closedBall
    {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : E ≃ₗ[ℝ] (Fin d → ℝ)) {A : Finset E}
    (hA : ShattersSet
      { C : Set E | ∃ (c : E) (r : ℝ), 0 ≤ r ∧ Metric.closedBall c r = C } (A : Set E)) :
    ∃ A' : Finset E,
      A'.card = A.card ∧
      ShattersSet
        { C : Set E | ∃ (c : E) (r : ℝ), 0 ≤ r ∧ Metric.closedBall c r = C } (A' : Set E) ∧
      ∀ j : Fin d, Set.InjOn (fun x : E ↦ e x j) (A' : Set E) := by
  classical
  let _ : FiniteDimensional ℝ E := e.symm.finiteDimensional
  let he : E ≃ₜ (Fin d → ℝ) := e.toContinuousLinearEquiv.toHomeomorph
  simpa [he] using exists_shattersSet_card_eq_injOn_of_open_pert he closedBall_open_pert hA

/-- Coordinate-injective perturbation for closed balls with respect to any norm on
$\mathbb{R}^d$ (`Finset.image` cardinality form). -/
theorem exists_shattersSet_card_eq_injOn_coord_closedBall
    {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : E ≃ₗ[ℝ] (Fin d → ℝ)) {A : Finset E}
    (hA : ShattersSet
      { C : Set E | ∃ (c : E) (r : ℝ), 0 ≤ r ∧ Metric.closedBall c r = C } (A : Set E)) :
    ∃ A' : Finset E,
      A'.card = A.card ∧
      ShattersSet
        { C : Set E | ∃ (c : E) (r : ℝ), 0 ≤ r ∧ Metric.closedBall c r = C } (A' : Set E) ∧
      ∀ j : Fin d, (A'.image fun x : E ↦ e x j).card = A'.card := by
  obtain ⟨A', hcard, hshat, hinj⟩ := exists_shattersSet_card_eq_injOn_closedBall e hA
  exact ⟨A', hcard, hshat, fun j ↦ Finset.card_image_of_injOn (hinj j)⟩

end ClosedBalls

/-! ### 3. Perturbation for Degenerate Balls ($\mathcal{D}_d^F$) -/

section DegenerateBalls

private lemma exists_widen_closedUnboundedInterval (S : Finset ℝ) {I₀ : Set ℝ}
    (hI₀ : IsClosedUnboundedInterval I₀) :
    ∃ I' : Set ℝ,
      IsClosedUnboundedInterval I' ∧ I₀ ⊆ interior I' ∧ ∀ t ∈ S, t ∈ I' ↔ t ∈ I₀ := by
  classical
  rcases isClosedUnboundedInterval_iff.mp hI₀ with ⟨a, rfl⟩ | ⟨a, rfl⟩ | rfl
  · let B : Finset ℝ := S.filter (fun t ↦ a < t)
    have hδ : ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ B, a + δ < t := by
      rcases B.eq_empty_or_nonempty with hB | hB
      · exact ⟨1, zero_lt_one, fun t ht ↦ by simp [hB] at ht⟩
      · have hm : a < B.min' hB := (Finset.mem_filter.mp (Finset.min'_mem B hB)).2
        refine ⟨(B.min' hB - a) / 2, by linarith, fun t ht ↦ ?_⟩
        have hle : B.min' hB ≤ t := Finset.min'_le B t ht
        linarith
    obtain ⟨δ, hδ_pos, hδ_lt⟩ := hδ
    refine ⟨Set.Iic (a + δ), isClosedUnboundedInterval_Iic (a + δ), ?_, ?_⟩
    · rw [interior_Iic]
      intro t ht
      exact lt_of_le_of_lt (Set.mem_Iic.mp ht) (by linarith)
    · intro t htS
      simp only [Set.mem_Iic]
      refine ⟨fun hle ↦ ?_, fun hle ↦ by linarith⟩
      by_contra! hlt
      have htB : t ∈ B := Finset.mem_filter.mpr ⟨htS, hlt⟩
      linarith [hδ_lt t htB]
  · let B : Finset ℝ := S.filter (fun t ↦ t < a)
    have hδ : ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ B, t < a - δ := by
      rcases B.eq_empty_or_nonempty with hB | hB
      · exact ⟨1, zero_lt_one, fun t ht ↦ by simp [hB] at ht⟩
      · have hm : B.max' hB < a := (Finset.mem_filter.mp (Finset.max'_mem B hB)).2
        refine ⟨(a - B.max' hB) / 2, by linarith, fun t ht ↦ ?_⟩
        have hle : t ≤ B.max' hB := Finset.le_max' B t ht
        linarith
    obtain ⟨δ, hδ_pos, hδ_lt⟩ := hδ
    refine ⟨Set.Ici (a - δ), isClosedUnboundedInterval_Ici (a - δ), ?_, ?_⟩
    · rw [interior_Ici]
      intro t ht
      exact lt_of_lt_of_le (by linarith) (Set.mem_Ici.mp ht)
    · intro t htS
      simp only [Set.mem_Ici]
      refine ⟨fun hle ↦ ?_, fun hle ↦ by linarith⟩
      by_contra! hlt
      have htB : t ∈ B := Finset.mem_filter.mpr ⟨htS, hlt⟩
      linarith [hδ_lt t htB]
  · exact ⟨Set.univ, isClosedUnboundedInterval_univ, by simp [interior_univ], fun _ _ ↦ Iff.rfl⟩

private lemma degenerateBallClassContaining_open_pert {d : ℕ}
    [DecidableEq (LinftySpace d)]
    (F : Set (LinftySpace d)) (A : Finset (LinftySpace d)) (x : LinftySpace d)
    (hxA : x ∈ A)
    (hA : ShattersSet (degenerateBallClassContaining d F) (A : Set (LinftySpace d)))
    (T : Finset (LinftySpace d)) (hTA : T ∈ A.powerset) :
    ∃ D ∈ degenerateBallClassContaining d F, ∃ V : Set (LinftySpace d),
      IsOpen V ∧ x ∈ V ∧ (∀ y ∈ A.erase x, y ∈ D ↔ y ∈ T) ∧
        (x ∈ T → V ⊆ D) ∧ (x ∉ T → Disjoint V D) := by
  classical
  obtain ⟨D, hD, hAD⟩ :=
    shattersSet_iff.mp hA (Finset.coe_subset.mpr (Finset.mem_powerset.mp hTA))
  obtain ⟨hDdeg, hFD⟩ := mem_degenerateBallClassContaining_iff.mp hD
  obtain ⟨I, hI, rfl⟩ := isDegenerateBall_iff.mp hDdeg
  by_cases hxT : x ∈ T
  · have hxD : ∀ i : Fin d, x i ∈ I i := (mem_iff_mem_of_inter_eq hAD hxA).mpr hxT
    have hwiden : ∀ i : Fin d, ∃ I' : Set ℝ,
        IsClosedUnboundedInterval I' ∧ I i ⊆ interior I' ∧
          ∀ t ∈ A.image (fun y : LinftySpace d ↦ y i), t ∈ I' ↔ t ∈ I i :=
      fun i ↦ exists_widen_closedUnboundedInterval (A.image (fun y : LinftySpace d ↦ y i)) (hI i)
    let I' : Fin d → Set ℝ := fun i ↦ Classical.choose (hwiden i)
    have hI'_int : ∀ i : Fin d, IsClosedUnboundedInterval (I' i) :=
      fun i ↦ (Classical.choose_spec (hwiden i)).1
    have hI'_sub : ∀ i : Fin d, I i ⊆ interior (I' i) :=
      fun i ↦ (Classical.choose_spec (hwiden i)).2.1
    have hI'_iff : ∀ i : Fin d,
        ∀ t ∈ A.image (fun y : LinftySpace d ↦ y i), t ∈ I' i ↔ t ∈ I i :=
      fun i ↦ (Classical.choose_spec (hwiden i)).2.2
    let D' : Set (LinftySpace d) := { y : LinftySpace d | ∀ i, y i ∈ I' i }
    let V : Set (LinftySpace d) :=
      ⋂ i : Fin d, (fun y : LinftySpace d ↦ y i) ⁻¹' interior (I' i)
    refine ⟨D', mem_degenerateBallClassContaining_iff.mpr
        ⟨isDegenerateBall_pi hI'_int, fun z hzF i ↦ interior_subset (hI'_sub i (hFD hzF i))⟩,
      V, isOpen_iInter_of_finite fun i ↦ isOpen_interior.preimage (PiLp.continuous_apply ⊤ _ i),
      Set.mem_iInter.mpr fun i ↦ hI'_sub i (hxD i), ?_,
      fun _ y hyV i ↦ interior_subset (Set.mem_iInter.mp hyV i),
      fun hxnot ↦ absurd hxT hxnot⟩
    intro y hy
    have hyA : y ∈ A := (Finset.mem_erase.mp hy).2
    have hyD'_iff : y ∈ D' ↔ ∀ i, y i ∈ I i :=
      forall_congr' fun i ↦ hI'_iff i (y i) (Finset.mem_image_of_mem _ hyA)
    exact hyD'_iff.trans (mem_iff_mem_of_inter_eq hAD hyA)
  · let D₀ : Set (LinftySpace d) := { y : LinftySpace d | ∀ i, y i ∈ I i }
    have hx_not_D : x ∉ D₀ := fun hxD ↦ hxT ((mem_iff_mem_of_inter_eq hAD hxA).mp hxD)
    have hD₀_closed : IsClosed D₀ :=
      isClosed_of_mem_degenerateBallClass (mem_degenerateBallClass_iff.mpr (isDegenerateBall_pi hI))
    refine ⟨D₀, mem_degenerateBallClassContaining_iff.mpr ⟨isDegenerateBall_pi hI, hFD⟩,
      D₀ᶜ, hD₀_closed.isOpen_compl, hx_not_D, ?_,
      fun hxmem ↦ absurd hxmem hxT, fun _ ↦ disjoint_compl_left⟩
    intro y hy
    exact mem_iff_mem_of_inter_eq hAD (Finset.mem_erase.mp hy).2

/-- Every finite subset $A \subset \ell_\infty^d$ shattered by $\mathcal{D}_d^F$ (for arbitrary
$F \subseteq \ell_\infty^d$) can be perturbed to a $\mathcal{D}_d^F$-shattered finite set $A'$ of
the same cardinality such that every coordinate projection $x \mapsto x_j$ is injective on $A'$. -/
theorem exists_shattersSet_card_eq_injOn_degenerateBallClassContaining
    {d : ℕ} {F : Set (LinftySpace d)} {A : Finset (LinftySpace d)}
    (hA : ShattersSet (degenerateBallClassContaining d F) (A : Set (LinftySpace d))) :
    ∃ A' : Finset (LinftySpace d),
      A'.card = A.card ∧
      ShattersSet (degenerateBallClassContaining d F) (A' : Set (LinftySpace d)) ∧
      ∀ j : Fin d, Set.InjOn (fun x : LinftySpace d ↦ x j) (A' : Set (LinftySpace d)) := by
  classical
  simpa only [linftyHomeomorph_apply] using
    exists_shattersSet_card_eq_injOn_of_open_pert (linftyHomeomorph d)
      (degenerateBallClassContaining_open_pert F) hA

/-- Every finite subset $A \subset \ell_\infty^d$ shattered by $\mathcal{D}_d^F$ (for arbitrary
$F \subseteq \ell_\infty^d$) can be perturbed to a $\mathcal{D}_d^F$-shattered finite set $A'$ of
the same cardinality such that every coordinate projection image has cardinality $|A'|$. -/
theorem exists_shattersSet_card_eq_injOn_coord_degenerateBallClassContaining
    {d : ℕ} {F : Set (LinftySpace d)} {A : Finset (LinftySpace d)}
    (hA : ShattersSet (degenerateBallClassContaining d F) (A : Set (LinftySpace d))) :
    ∃ A' : Finset (LinftySpace d),
      A'.card = A.card ∧
      ShattersSet (degenerateBallClassContaining d F) (A' : Set (LinftySpace d)) ∧
      ∀ j : Fin d, (A'.image fun x : LinftySpace d ↦ x j).card = A'.card := by
  obtain ⟨A', hcard, hshat, hinj⟩ :=
    exists_shattersSet_card_eq_injOn_degenerateBallClassContaining hA
  exact ⟨A', hcard, hshat, fun j ↦ Finset.card_image_of_injOn (hinj j)⟩

end DegenerateBalls

/-! ### 4. Perturbation for Non-Degenerate Rectangles in $\ell_\infty^d$ -/

section NondegenerateRectangles

/-- Concept class of bounded closed non-degenerate rectangles
$\prod_{i=1}^d [a_i, b_i] \subseteq \ell_\infty^d$ with $a_i < b_i$ for every coordinate $i$. -/
def nondegenerateRectClass (d : ℕ) : Set (Set (LinftySpace d)) :=
  { R | ∃ a b : Fin d → ℝ, (∀ i, a i < b i) ∧ R = { x | ∀ i, x i ∈ Set.Icc (a i) (b i) } }

/-- Definitional expansion of `nondegenerateRectClass`. -/
lemma nondegenerateRectClass_def (d : ℕ) :
    nondegenerateRectClass d =
      { R | ∃ a b : Fin d → ℝ, (∀ i, a i < b i) ∧ R = { x | ∀ i, x i ∈ Set.Icc (a i) (b i) } } :=
  rfl

/-- Membership characterization for `nondegenerateRectClass`. -/
@[simp, grind =]
theorem mem_nondegenerateRectClass_iff {d : ℕ} {R : Set (LinftySpace d)} :
    R ∈ nondegenerateRectClass d ↔
      ∃ a b : Fin d → ℝ, (∀ i, a i < b i) ∧ R = { x | ∀ i, x i ∈ Set.Icc (a i) (b i) } :=
  Iff.rfl

private lemma exists_widen_Icc (S : Finset ℝ) {a b : ℝ} (hab : a ≤ b) :
    ∃ a' b' : ℝ,
      a' < a ∧ b < b' ∧ a' < b' ∧
      Set.Icc a b ⊆ interior (Set.Icc a' b') ∧
      ∀ t ∈ S, t ∈ Set.Icc a' b' ↔ t ∈ Set.Icc a b := by
  classical
  let Blo : Finset ℝ := S.filter (fun t ↦ t < a)
  let Bhi : Finset ℝ := S.filter (fun t ↦ b < t)
  have hδ₁ : ∃ δ₁ : ℝ, 0 < δ₁ ∧ ∀ t ∈ Blo, t < a - δ₁ := by
    rcases Blo.eq_empty_or_nonempty with hB | hB
    · exact ⟨1, zero_lt_one, fun t ht ↦ by simp [hB] at ht⟩
    · have hm : Blo.max' hB < a := (Finset.mem_filter.mp (Finset.max'_mem Blo hB)).2
      refine ⟨(a - Blo.max' hB) / 2, by linarith, fun t ht ↦ ?_⟩
      have hle : t ≤ Blo.max' hB := Finset.le_max' Blo t ht
      linarith
  have hδ₂ : ∃ δ₂ : ℝ, 0 < δ₂ ∧ ∀ t ∈ Bhi, b + δ₂ < t := by
    rcases Bhi.eq_empty_or_nonempty with hB | hB
    · exact ⟨1, zero_lt_one, fun t ht ↦ by simp [hB] at ht⟩
    · have hm : b < Bhi.min' hB := (Finset.mem_filter.mp (Finset.min'_mem Bhi hB)).2
      refine ⟨(Bhi.min' hB - b) / 2, by linarith, fun t ht ↦ ?_⟩
      have hle : Bhi.min' hB ≤ t := Finset.min'_le Bhi t ht
      linarith
  obtain ⟨δ₁, hδ₁_pos, hδ₁_lt⟩ := hδ₁
  obtain ⟨δ₂, hδ₂_pos, hδ₂_lt⟩ := hδ₂
  refine ⟨a - δ₁, b + δ₂, by linarith, by linarith, by linarith, ?_, ?_⟩
  · rw [interior_Icc]
    intro t ht
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  · intro t htS
    simp only [Set.mem_Icc]
    refine ⟨fun ⟨h1, h2⟩ ↦ ⟨?_, ?_⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
    · by_contra! hlt
      have htB : t ∈ Blo := Finset.mem_filter.mpr ⟨htS, hlt⟩
      linarith [hδ₁_lt t htB]
    · by_contra! hlt
      have htB : t ∈ Bhi := Finset.mem_filter.mpr ⟨htS, hlt⟩
      linarith [hδ₂_lt t htB]

private lemma nondegenerateRectClass_open_pert {d : ℕ} [DecidableEq (LinftySpace d)]
    (A : Finset (LinftySpace d)) (x : LinftySpace d) (hxA : x ∈ A)
    (hA : ShattersSet (nondegenerateRectClass d) (A : Set (LinftySpace d)))
    (T : Finset (LinftySpace d)) (hTA : T ∈ A.powerset) :
    ∃ R ∈ nondegenerateRectClass d, ∃ V : Set (LinftySpace d),
      IsOpen V ∧ x ∈ V ∧ (∀ y ∈ A.erase x, y ∈ R ↔ y ∈ T) ∧
        (x ∈ T → V ⊆ R) ∧ (x ∉ T → Disjoint V R) := by
  classical
  obtain ⟨R, hR, hAR⟩ :=
    shattersSet_iff.mp hA (Finset.coe_subset.mpr (Finset.mem_powerset.mp hTA))
  obtain ⟨a, b, hab, rfl⟩ := mem_nondegenerateRectClass_iff.mp hR
  by_cases hxT : x ∈ T
  · have hxR : ∀ i : Fin d, x i ∈ Set.Icc (a i) (b i) := (mem_iff_mem_of_inter_eq hAR hxA).mpr hxT
    have hwiden : ∀ i : Fin d, ∃ p : ℝ × ℝ,
        p.1 < p.2 ∧ Set.Icc (a i) (b i) ⊆ interior (Set.Icc p.1 p.2) ∧
          ∀ t ∈ A.image (fun y : LinftySpace d ↦ y i),
            t ∈ Set.Icc p.1 p.2 ↔ t ∈ Set.Icc (a i) (b i) := fun i ↦ by
      obtain ⟨a', b', _, _, hab', hint, hiff⟩ :=
        exists_widen_Icc (A.image (fun y : LinftySpace d ↦ y i)) (hab i).le
      exact ⟨(a', b'), hab', hint, hiff⟩
    let a' : Fin d → ℝ := fun i ↦ (Classical.choose (hwiden i)).1
    let b' : Fin d → ℝ := fun i ↦ (Classical.choose (hwiden i)).2
    have hab' : ∀ i : Fin d, a' i < b' i := fun i ↦ (Classical.choose_spec (hwiden i)).1
    have hsub : ∀ i : Fin d, Set.Icc (a i) (b i) ⊆ interior (Set.Icc (a' i) (b' i)) :=
      fun i ↦ (Classical.choose_spec (hwiden i)).2.1
    have hiff : ∀ i : Fin d, ∀ t ∈ A.image (fun y : LinftySpace d ↦ y i),
        t ∈ Set.Icc (a' i) (b' i) ↔ t ∈ Set.Icc (a i) (b i) :=
      fun i ↦ (Classical.choose_spec (hwiden i)).2.2
    let R' : Set (LinftySpace d) := { y : LinftySpace d | ∀ i, y i ∈ Set.Icc (a' i) (b' i) }
    let V : Set (LinftySpace d) :=
      ⋂ i : Fin d, (fun y : LinftySpace d ↦ y i) ⁻¹' interior (Set.Icc (a' i) (b' i))
    refine ⟨R', mem_nondegenerateRectClass_iff.mpr ⟨a', b', hab', rfl⟩, V,
      isOpen_iInter_of_finite fun i ↦ isOpen_interior.preimage (PiLp.continuous_apply ⊤ _ i),
      Set.mem_iInter.mpr fun i ↦ hsub i (hxR i), ?_,
      fun _ y hyV i ↦ interior_subset (Set.mem_iInter.mp hyV i),
      fun hxnot ↦ absurd hxT hxnot⟩
    intro y hy
    have hyA : y ∈ A := (Finset.mem_erase.mp hy).2
    have hyR'_iff : y ∈ R' ↔ ∀ i, y i ∈ Set.Icc (a i) (b i) :=
      forall_congr' fun i ↦ hiff i (y i) (Finset.mem_image_of_mem _ hyA)
    exact hyR'_iff.trans (mem_iff_mem_of_inter_eq hAR hyA)
  · let R₀ : Set (LinftySpace d) := { y : LinftySpace d | ∀ i, y i ∈ Set.Icc (a i) (b i) }
    have hx_not_R : x ∉ R₀ := fun hxR ↦ hxT ((mem_iff_mem_of_inter_eq hAR hxA).mp hxR)
    have hR₀_closed : IsClosed R₀ := by
      have heq : R₀ = ⋂ i : Fin d, (fun y : LinftySpace d ↦ y i) ⁻¹' Set.Icc (a i) (b i) := by
        ext y
        simp [R₀]
      rw [heq]
      exact isClosed_iInter fun i ↦ isClosed_Icc.preimage (PiLp.continuous_apply ⊤ _ i)
    refine ⟨R₀, mem_nondegenerateRectClass_iff.mpr ⟨a, b, hab, rfl⟩,
      R₀ᶜ, hR₀_closed.isOpen_compl, hx_not_R, ?_,
      fun hxmem ↦ absurd hxmem hxT, fun _ ↦ disjoint_compl_left⟩
    intro y hy
    exact mem_iff_mem_of_inter_eq hAR (Finset.mem_erase.mp hy).2

/-- Every finite subset $A \subset \ell_\infty^d$ shattered by bounded non-degenerate closed
rectangles can be perturbed to a shattered finite set $A'$ of the same cardinality such that every
coordinate projection $x \mapsto x_j$ is injective on $A'$. -/
theorem exists_shattersSet_card_eq_injOn_nondegenerateRectClass
    {d : ℕ} {A : Finset (LinftySpace d)}
    (hA : ShattersSet (nondegenerateRectClass d) (A : Set (LinftySpace d))) :
    ∃ A' : Finset (LinftySpace d),
      A'.card = A.card ∧
      ShattersSet (nondegenerateRectClass d) (A' : Set (LinftySpace d)) ∧
      ∀ j : Fin d, Set.InjOn (fun x : LinftySpace d ↦ x j) (A' : Set (LinftySpace d)) := by
  classical
  simpa only [linftyHomeomorph_apply] using
    exists_shattersSet_card_eq_injOn_of_open_pert (linftyHomeomorph d)
      nondegenerateRectClass_open_pert hA

/-- Every finite subset $A \subset \ell_\infty^d$ shattered by bounded non-degenerate closed
rectangles can be perturbed to a shattered finite set $A'$ of the same cardinality such that every
coordinate projection image has cardinality $|A'|$. -/
theorem exists_shattersSet_card_eq_injOn_coord_nondegenerateRectClass
    {d : ℕ} {A : Finset (LinftySpace d)}
    (hA : ShattersSet (nondegenerateRectClass d) (A : Set (LinftySpace d))) :
    ∃ A' : Finset (LinftySpace d),
      A'.card = A.card ∧
      ShattersSet (nondegenerateRectClass d) (A' : Set (LinftySpace d)) ∧
      ∀ j : Fin d, (A'.image fun x : LinftySpace d ↦ x j).card = A'.card := by
  obtain ⟨A', hcard, hshat, hinj⟩ := exists_shattersSet_card_eq_injOn_nondegenerateRectClass hA
  exact ⟨A', hcard, hshat, fun j ↦ Finset.card_image_of_injOn (hinj j)⟩

private lemma exists_widen_closed_ordConnected_nonempty_interior (S : Finset ℝ) {I₀ : Set ℝ}
    (hcl : IsClosed I₀) (hord : Set.OrdConnected I₀) (hint : (interior I₀).Nonempty) :
    ∃ I' : Set ℝ,
      IsClosed I' ∧ Set.OrdConnected I' ∧ (interior I').Nonempty ∧
      I₀ ⊆ interior I' ∧ ∀ t ∈ S, t ∈ I' ↔ t ∈ I₀ := by
  by_cases hunb : ¬ BddBelow I₀ ∨ ¬ BddAbove I₀
  · obtain ⟨I', hI', hsub, hiff⟩ :=
      exists_widen_closedUnboundedInterval S ⟨hcl, hord, hunb⟩
    have hint' : (interior I').Nonempty := by
      rcases isClosedUnboundedInterval_iff.mp hI' with ⟨a, rfl⟩ | ⟨a, rfl⟩ | rfl
      · exact ⟨a - 1, by rw [interior_Iic]; simp⟩
      · exact ⟨a + 1, by rw [interior_Ici]; simp⟩
      · exact ⟨0, by simp [interior_univ]⟩
    exact ⟨I', hI'.isClosed, hI'.ordConnected, hint', hsub, hiff⟩
  · push Not at hunb
    obtain ⟨hbb, hba⟩ := hunb
    have hne : I₀.Nonempty := let ⟨z, hz⟩ := hint; ⟨z, interior_subset hz⟩
    have hI₀_eq : I₀ = Set.Icc (sInf I₀) (sSup I₀) := by
      refine Set.Subset.antisymm (subset_Icc_csInf_csSup hbb hba) fun x hx ↦ ?_
      exact hord.out (hcl.csInf_mem hne hbb) (hcl.csSup_mem hne hba) hx
    have hle : sInf I₀ ≤ sSup I₀ := by
      obtain ⟨z, hz⟩ := hne
      exact (csInf_le hbb hz).trans (le_csSup hba hz)
    obtain ⟨a', b', ha', hb', hab', hsub, hiff⟩ := exists_widen_Icc S hle
    refine ⟨Set.Icc a' b', isClosed_Icc, Set.ordConnected_Icc,
      ⟨(a' + b') / 2, by rw [interior_Icc]; exact ⟨by linarith, by linarith⟩⟩,
      ?_, ?_⟩
    · rw [hI₀_eq]
      exact hsub
    · intro t htS
      rw [hI₀_eq]
      exact hiff t htS

private lemma nondegenerateIntervalBox_open_pert {d : ℕ} [DecidableEq (LinftySpace d)]
    (A : Finset (LinftySpace d)) (x : LinftySpace d) (hxA : x ∈ A)
    (hA : ShattersSet
      { R : Set (LinftySpace d) | ∃ I : Fin d → Set ℝ,
        (∀ i, IsClosed (I i) ∧ Set.OrdConnected (I i) ∧ (interior (I i)).Nonempty) ∧
        R = { y | ∀ i, y i ∈ I i } }
      (A : Set (LinftySpace d)))
    (T : Finset (LinftySpace d)) (hTA : T ∈ A.powerset) :
    ∃ R ∈ { R : Set (LinftySpace d) | ∃ I : Fin d → Set ℝ,
        (∀ i, IsClosed (I i) ∧ Set.OrdConnected (I i) ∧ (interior (I i)).Nonempty) ∧
        R = { y | ∀ i, y i ∈ I i } },
      ∃ V : Set (LinftySpace d), IsOpen V ∧ x ∈ V ∧ (∀ y ∈ A.erase x, y ∈ R ↔ y ∈ T) ∧
        (x ∈ T → V ⊆ R) ∧ (x ∉ T → Disjoint V R) := by
  classical
  obtain ⟨R, ⟨I, hI, rfl⟩, hAR⟩ :=
    shattersSet_iff.mp hA (Finset.coe_subset.mpr (Finset.mem_powerset.mp hTA))
  by_cases hxT : x ∈ T
  · have hxR : ∀ i : Fin d, x i ∈ I i := (mem_iff_mem_of_inter_eq hAR hxA).mpr hxT
    have hwiden : ∀ i : Fin d, ∃ I' : Set ℝ,
        IsClosed I' ∧ Set.OrdConnected I' ∧ (interior I').Nonempty ∧
        I i ⊆ interior I' ∧
        ∀ t ∈ A.image (fun y : LinftySpace d ↦ y i), t ∈ I' ↔ t ∈ I i := fun i ↦
      exists_widen_closed_ordConnected_nonempty_interior
        (A.image (fun y : LinftySpace d ↦ y i)) (hI i).1 (hI i).2.1 (hI i).2.2
    let I' : Fin d → Set ℝ := fun i ↦ Classical.choose (hwiden i)
    have hI'_spec : ∀ i : Fin d,
        IsClosed (I' i) ∧ Set.OrdConnected (I' i) ∧ (interior (I' i)).Nonempty := fun i ↦
      let h := Classical.choose_spec (hwiden i)
      ⟨h.1, h.2.1, h.2.2.1⟩
    have hI'_sub : ∀ i : Fin d, I i ⊆ interior (I' i) :=
      fun i ↦ (Classical.choose_spec (hwiden i)).2.2.2.1
    have hI'_iff : ∀ i : Fin d,
        ∀ t ∈ A.image (fun y : LinftySpace d ↦ y i), t ∈ I' i ↔ t ∈ I i :=
      fun i ↦ (Classical.choose_spec (hwiden i)).2.2.2.2
    let R' : Set (LinftySpace d) := { y : LinftySpace d | ∀ i, y i ∈ I' i }
    let V : Set (LinftySpace d) :=
      ⋂ i : Fin d, (fun y : LinftySpace d ↦ y i) ⁻¹' interior (I' i)
    refine ⟨R', ⟨I', hI'_spec, rfl⟩, V,
      isOpen_iInter_of_finite fun i ↦ isOpen_interior.preimage (PiLp.continuous_apply ⊤ _ i),
      Set.mem_iInter.mpr fun i ↦ hI'_sub i (hxR i), ?_,
      fun _ y hyV i ↦ interior_subset (Set.mem_iInter.mp hyV i),
      fun hxnot ↦ absurd hxT hxnot⟩
    intro y hy
    have hyA : y ∈ A := (Finset.mem_erase.mp hy).2
    have hyR'_iff : y ∈ R' ↔ ∀ i, y i ∈ I i :=
      forall_congr' fun i ↦ hI'_iff i (y i) (Finset.mem_image_of_mem _ hyA)
    exact hyR'_iff.trans (mem_iff_mem_of_inter_eq hAR hyA)
  · let R₀ : Set (LinftySpace d) := { y : LinftySpace d | ∀ i, y i ∈ I i }
    have hx_not_R : x ∉ R₀ := fun hxR ↦ hxT ((mem_iff_mem_of_inter_eq hAR hxA).mp hxR)
    have hR₀_closed : IsClosed R₀ := by
      have heq : R₀ = ⋂ i : Fin d, (fun y : LinftySpace d ↦ y i) ⁻¹' I i := by
        ext y
        simp [R₀]
      rw [heq]
      exact isClosed_iInter fun i ↦ (hI i).1.preimage (PiLp.continuous_apply ⊤ _ i)
    refine ⟨R₀, ⟨I, hI, rfl⟩,
      R₀ᶜ, hR₀_closed.isOpen_compl, hx_not_R, ?_,
      fun hxmem ↦ absurd hxmem hxT, fun _ ↦ disjoint_compl_left⟩
    intro y hy
    exact mem_iff_mem_of_inter_eq hAR (Finset.mem_erase.mp hy).2

/-- Every finite subset $A \subset \ell_\infty^d$ shattered by products of closed (possibly
unbounded) intervals with nonempty interior can be perturbed to a shattered finite set $A'$ of the
same cardinality such that every coordinate projection $x \mapsto x_j$ is injective on $A'$. -/
theorem exists_shattersSet_card_eq_injOn_nondegenerateIntervalBox
    {d : ℕ} {A : Finset (LinftySpace d)}
    (hA : ShattersSet
      { R : Set (LinftySpace d) | ∃ I : Fin d → Set ℝ,
        (∀ i, IsClosed (I i) ∧ Set.OrdConnected (I i) ∧ (interior (I i)).Nonempty) ∧
        R = { y | ∀ i, y i ∈ I i } }
      (A : Set (LinftySpace d))) :
    ∃ A' : Finset (LinftySpace d),
      A'.card = A.card ∧
      ShattersSet
        { R : Set (LinftySpace d) | ∃ I : Fin d → Set ℝ,
          (∀ i, IsClosed (I i) ∧ Set.OrdConnected (I i) ∧ (interior (I i)).Nonempty) ∧
          R = { y | ∀ i, y i ∈ I i } }
        (A' : Set (LinftySpace d)) ∧
      ∀ j : Fin d, Set.InjOn (fun x : LinftySpace d ↦ x j) (A' : Set (LinftySpace d)) := by
  classical
  simpa only [linftyHomeomorph_apply] using
    exists_shattersSet_card_eq_injOn_of_open_pert (linftyHomeomorph d)
      nondegenerateIntervalBox_open_pert hA

end NondegenerateRectangles

end Papers.arxiv_2104_07136
