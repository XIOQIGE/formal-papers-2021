module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Li Dai, "Minimum leader selection for
   Structural Controllability of Undirected Graphs with Leader-follower Framework",
   arXiv:2112.01169, https://arxiv.org/abs/2112.01169. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2112_01169.Defs

import PaperLib.Optimization.Control.Controllability.Hautus
import Mathlib.Tactic.FinCases

/-!
# Critical Sets, Minimal Perfect Critical Sets, and Small-Cardinality Characterizations

This module formalizes the general controllability criteria and small-cardinality critical-set
theorems from Sections 1.2 and 2 of Li Dai's *Minimum leader selection for Structural
Controllability of Undirected Graphs with Leader-follower Framework* (`arXiv:2112.01169`),
along with the benchmark graphs of Figures 1 and 3.

## Main declarations

- `Papers.arxiv_2112_01169.isLeaderControllable_iff_forall_eigenvector`: spectral eigenvector
  characterization of leader-follower controllability.
- `Papers.arxiv_2112_01169.isLeaderControllable_iff_forall_mpcs`: MPCS hitting-set
  characterization of leader-follower controllability.
- `Papers.arxiv_2112_01169.two_le_card_of_isCriticalSet` and
  `isLeaderControllable_of_card_eq_one`: lower bound `|S| ≥ 2` for critical sets and
  single-follower controllability.
- `Papers.arxiv_2112_01169.isCriticalSet_of_neighborsIn_empty_or_eq`: twin/all-or-nothing
  neighborhood sufficient condition for critical sets.
- `Papers.arxiv_2112_01169.card_neighborsIn_ne_one_of_isPerfectCriticalSet` and
  `card_neighborsIn_ne_one_and_ne_sub_one`: forbidden `1` and `k - 1` neighbor counts outside a
  perfect critical `k`-set.
- `Papers.arxiv_2112_01169.isMinimalPerfectCriticalKSet_two_iff`: exact graphical
  characterization of minimal perfect critical 2-sets.
- `Papers.arxiv_2112_01169.not_isMinimalPerfectCriticalSet_of_card_eq_three` and
  `not_isMinimalPerfectCriticalKSet_three`: nonexistence of minimal perfect critical 3-sets.
- Benchmark examples `fig1Graph`, `fig3GraphA`, and `fig3GraphB` (Figures 1 and 3).

## Source correspondence

- `main.tex` §1.2 (L99-102): `\label{proposition2}`.
- `main.tex` §2 (L119-175): `\label{figureForDifferentMPCS}`,
  `\label{proposition3}`.
- `main.tex` §2.2 (L189-302): `\label{lemma1}`,
  `\label{PerfectCriticalVertexSetIsCloselyRelatedTo}`.

## Formalization Notes

None beyond the `definition2` notation clarification documented in
`Papers/arxiv_2112_01169/Defs.lean`.
-/

public section

namespace Papers.arxiv_2112_01169

open scoped Matrix

section SpectralControllability

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

private lemma lapMatrix_map_mulVec_extend (F : Finset V) (z : {v : V // v ∈ F} → ℂ) (i : V) :
    ((G.lapMatrix ℝ).map (algebraMap ℝ ℂ) *ᵥ
        fun v ↦ if hv : v ∈ F then z ⟨v, hv⟩ else 0) i =
      ∑ j : {v : V // v ∈ F}, (G.lapMatrix ℝ i j.1 : ℂ) * z j := by
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.coe_algebraMap]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ F)]
  have hzero :
      ∑ j ∈ Finset.univ.filter (· ∉ F),
        (G.lapMatrix ℝ i j : ℂ) * (if hv : j ∈ F then z ⟨j, hv⟩ else 0) = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hjF : j ∉ F := (Finset.mem_filter.mp hj).2
    simp [hjF]
  rw [hzero, add_zero]
  refine Finset.sum_bij (fun (j : V) hj ↦ ⟨j, (Finset.mem_filter.mp hj).2⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun a₁ _ a₂ _ h ↦ congrArg Subtype.val h)
    (fun b _ ↦ ⟨b.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2⟩, rfl⟩)
    (fun j hj ↦ ?_)
  have hjF : j ∈ F := (Finset.mem_filter.mp hj).2
  simp [hjF]

private lemma followerStateMatrix_transpose_map_mulVec (F : Finset V)
    (z : {v : V // v ∈ F} → ℂ) (i : {v : V // v ∈ F}) :
    (((followerStateMatrix G F)ᵀ).map (algebraMap ℝ ℂ) *ᵥ z) i =
      ∑ j : {v : V // v ∈ F}, (G.lapMatrix ℝ i.1 j.1 : ℂ) * z j := by
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.transpose_apply,
    followerStateMatrix_apply, Complex.coe_algebraMap]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.IsSymm.apply (G.isSymm_lapMatrix ℝ) j.1 i.1]

private lemma followerInputMatrix_transpose_map_mulVec (F : Finset V)
    (z : {v : V // v ∈ F} → ℂ) (i : {v : V // v ∈ Fᶜ}) :
    (((followerInputMatrix G F)ᵀ).map (algebraMap ℝ ℂ) *ᵥ z) i =
      ∑ j : {v : V // v ∈ F}, (G.lapMatrix ℝ i.1 j.1 : ℂ) * z j := by
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.transpose_apply,
    followerInputMatrix_apply, Complex.coe_algebraMap]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.IsSymm.apply (G.isSymm_lapMatrix ℝ) j.1 i.1]

/-- **Proposition 2**: An undirected graph `G` is controllable under
leader set `Fᶜ` (with follower set `F`) if and only if no real Laplacian eigenvector of `G`
vanishes identically on `Fᶜ`. -/
theorem isLeaderControllable_iff_forall_eigenvector (F : Finset V) :
    IsLeaderControllable G F ↔
      ∀ (μ : ℝ) (y : V → ℝ), IsLaplacianEigenvector G μ y → ∃ v ∈ Fᶜ, y v ≠ 0 := by
  rw [isLeaderControllable_iff, Matrix.isControllable_real_iff_pbh]
  constructor
  · intro hpbh μ y hy
    by_contra hvan
    push Not at hvan
    have hyF : ∀ v ∉ F, y v = 0 := fun v hv ↦ hvan v (Finset.mem_compl.mpr hv)
    let z : {v : V // v ∈ F} → ℂ := fun v ↦ (y v.1 : ℂ)
    have hz_ne : z ≠ 0 := by
      intro hz0
      apply hy.ne_zero
      funext v
      by_cases hv : v ∈ F
      · have hv0 := congrFun hz0 ⟨v, hv⟩
        simpa [z] using hv0
      · exact hyF v hv
    have hAz :
        (((followerStateMatrix G F)ᵀ).map (algebraMap ℝ ℂ)) *ᵥ z = (μ : ℂ) • z := by
      ext i
      rw [followerStateMatrix_transpose_map_mulVec]
      have hre : (∑ j : {v : V // v ∈ F}, (G.lapMatrix ℝ i.1 j.1 : ℂ) * z j) =
          (((G.lapMatrix ℝ *ᵥ y) i.1 : ℝ) : ℂ) := by
        have hsum :
            ((G.lapMatrix ℝ).map (algebraMap ℝ ℂ) *ᵥ
              fun v ↦ if hv : v ∈ F then z ⟨v, hv⟩ else 0) i.1 =
              (((G.lapMatrix ℝ *ᵥ y) i.1 : ℝ) : ℂ) := by
          have heq : (fun v ↦ if hv : v ∈ F then z ⟨v, hv⟩ else 0) = fun v ↦ (y v : ℂ) := by
            funext v
            by_cases hv : v ∈ F
            · simp [z, hv]
            · simp [hv, hyF v hv]
          rw [heq]
          simp [Matrix.mulVec, dotProduct]
        rw [← lapMatrix_map_mulVec_extend G F z i.1]
        exact hsum
      rw [hre, hy.mulVec_eq]
      simp [z]
    have hBz : (((followerInputMatrix G F)ᵀ).map (algebraMap ℝ ℂ)) *ᵥ z = 0 := by
      ext i
      rw [followerInputMatrix_transpose_map_mulVec]
      have hre : (∑ j : {v : V // v ∈ F}, (G.lapMatrix ℝ i.1 j.1 : ℂ) * z j) =
          (((G.lapMatrix ℝ *ᵥ y) i.1 : ℝ) : ℂ) := by
        have heq : (fun v ↦ if hv : v ∈ F then z ⟨v, hv⟩ else 0) = fun v ↦ (y v : ℂ) := by
          funext v
          by_cases hv : v ∈ F
          · simp [z, hv]
          · simp [hv, hyF v hv]
        have hsum :
            ((G.lapMatrix ℝ).map (algebraMap ℝ ℂ) *ᵥ
              fun v ↦ if hv : v ∈ F then z ⟨v, hv⟩ else 0) i.1 =
              (((G.lapMatrix ℝ *ᵥ y) i.1 : ℝ) : ℂ) := by
          rw [heq]
          simp [Matrix.mulVec, dotProduct]
        rw [← lapMatrix_map_mulVec_extend G F z i.1]
        exact hsum
      rw [hre, hy.mulVec_eq, Pi.smul_apply, smul_eq_mul, hvan i.1 i.2, mul_zero]
      simp
    exact hpbh (μ : ℂ) z hz_ne hAz hBz
  · intro heig lam z hz hAz hBz
    let zExt : V → ℂ := fun v ↦ if hv : v ∈ F then z ⟨v, hv⟩ else 0
    have hzExt_ne : zExt ≠ 0 := by
      intro h0
      apply hz
      funext i
      have hi := congrFun h0 i.1
      simpa [zExt, i.2] using hi
    have hLap : ((G.lapMatrix ℝ).map (algebraMap ℝ ℂ)) *ᵥ zExt = lam • zExt := by
      ext v
      rw [lapMatrix_map_mulVec_extend]
      by_cases hv : v ∈ F
      · have hAv := congrFun hAz ⟨v, hv⟩
        rw [followerStateMatrix_transpose_map_mulVec] at hAv
        simpa [zExt, hv] using hAv
      · have hv' : v ∈ Fᶜ := Finset.mem_compl.mpr hv
        have hBv := congrFun hBz ⟨v, hv'⟩
        rw [followerInputMatrix_transpose_map_mulVec] at hBv
        simpa [zExt, hv] using hBv
    obtain ⟨_, y, hy_ne, hy_eig, hy_zero⟩ :=
      exists_real_eigenvector_of_complex_symm (G.isSymm_lapMatrix ℝ) hzExt_ne hLap
    have hy : IsLaplacianEigenvector G lam.re y :=
      (isLaplacianEigenvector_iff G lam.re y).mpr ⟨hy_ne, hy_eig⟩
    obtain ⟨v, hv_compl, hv_ne⟩ := heig lam.re y hy
    have hvF : v ∉ F := Finset.mem_compl.mp hv_compl
    have hzExt_v : zExt v = 0 := by simp [zExt, hvF]
    exact hv_ne (hy_zero v hzExt_v)

private lemma exists_mpcs_subset_of_isPerfectCriticalSet :
    ∀ n : ℕ, ∀ S : Finset V, S.card = n → IsPerfectCriticalSet G S →
      ∃ T : Finset V, T ⊆ S ∧ IsMinimalPerfectCriticalSet G T := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro S hcard hS
    by_cases hmin : IsMinimalPerfectCriticalSet G S
    · exact ⟨S, Finset.Subset.refl S, hmin⟩
    · rw [isMinimalPerfectCriticalSet_iff] at hmin
      push Not at hmin
      obtain ⟨U, hUS, hU⟩ := hmin hS
      have hU_lt : U.card < n := hcard ▸ Finset.card_lt_card hUS
      obtain ⟨T, hTU, hT⟩ := ih U.card hU_lt U rfl hU
      exact ⟨T, hTU.trans hUS.subset, hT⟩

/-- **Remark on Proposition 2**: An undirected
graph `G` is controllable under leader set `Fᶜ` if and only if `Fᶜ` intersects every minimal
perfect critical set of `G`. -/
theorem isLeaderControllable_iff_forall_mpcs (F : Finset V) :
    IsLeaderControllable G F ↔
      ∀ S : Finset V, IsMinimalPerfectCriticalSet G S → (S ∩ Fᶜ).Nonempty := by
  rw [isLeaderControllable_iff_forall_eigenvector]
  constructor
  · intro heig S hS
    rw [isMinimalPerfectCriticalSet_iff, isPerfectCriticalSet_iff] at hS
    obtain ⟨⟨_, μ, y, hy, hzero, _⟩, _⟩ := hS
    obtain ⟨v, hvF, hyv⟩ := heig μ y hy
    refine ⟨v, Finset.mem_inter.mpr ⟨?_, hvF⟩⟩
    by_contra hvS
    exact hyv (hzero v hvS)
  · intro hmpcs μ y hy
    let S₀ : Finset V := Finset.univ.filter fun v ↦ y v ≠ 0
    have hS₀_ne : S₀.Nonempty := by
      have hex : ∃ v : V, y v ≠ 0 := by
        by_contra h0
        push Not at h0
        exact hy.ne_zero (funext h0)
      obtain ⟨v, hv⟩ := hex
      exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩⟩
    have hS₀_pcs : IsPerfectCriticalSet G S₀ := by
      rw [isPerfectCriticalSet_iff]
      refine ⟨hS₀_ne, μ, y, hy, ?_, ?_⟩
      · intro v hv
        have hv' := Finset.mem_filter.not.mp hv
        simpa [S₀] using hv'
      · intro v hv
        exact (Finset.mem_filter.mp hv).2
    obtain ⟨S, hSS₀, hS_mpcs⟩ :=
      exists_mpcs_subset_of_isPerfectCriticalSet G S₀.card S₀ rfl hS₀_pcs
    obtain ⟨v, hv⟩ := hmpcs S hS_mpcs
    rw [Finset.mem_inter] at hv
    refine ⟨v, hv.2, ?_⟩
    exact (Finset.mem_filter.mp (hSS₀ hv.1)).2

variable {G}

/-- **Equation (2)**: In any connected graph on at least `2`
vertices, every critical set has cardinality at least `2`. -/
theorem two_le_card_of_isCriticalSet (hconn : G.Connected) (hnontriv : 2 ≤ Fintype.card V)
    {S : Finset V} (hS : IsCriticalSet G S) : 2 ≤ S.card := by
  rw [isCriticalSet_iff] at hS
  obtain ⟨hne, μ, y, hy, hzero⟩ := hS
  by_contra hlt
  have h1 : S.card = 1 := by
    have hpos : 1 ≤ S.card := Finset.card_pos.mpr hne
    omega
  obtain ⟨v₀, rfl⟩ := Finset.card_eq_one.mp h1
  have hex : ∃ w : V, w ∉ ({v₀} : Finset V) := by
    by_contra hall
    push Not at hall
    have huniv : ({v₀} : Finset V) = Finset.univ :=
      Finset.eq_univ_of_forall hall
    have hcard : ({v₀} : Finset V).card = Fintype.card V := by
      rw [huniv, Finset.card_univ]
    rw [Finset.card_singleton] at hcard
    omega
  obtain ⟨w, hw⟩ := hex
  have hsum : ∑ v : V, y v = 0 :=
    (hy.sum_eq_zero_of_exists_zero hconn ⟨w, hzero w hw⟩).2
  have hsumS : ∑ v : V, y v = y v₀ := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ ({v₀} : Finset V))]
    have hrest : ∑ v ∈ Finset.univ.filter (· ∉ ({v₀} : Finset V)), y v = 0 := by
      refine Finset.sum_eq_zero fun v hv ↦ ?_
      exact hzero v (Finset.mem_filter.mp hv).2
    have hfilt : Finset.univ.filter (· ∈ ({v₀} : Finset V)) = {v₀} := by
      ext v
      simp
    rw [hrest, add_zero, hfilt, Finset.sum_singleton]
  have hy0 : y v₀ = 0 := hsumS.symm.trans hsum
  apply hy.ne_zero
  funext v
  by_cases hv : v = v₀
  · subst hv; exact hy0
  · exact hzero v (by simp [hv])

/-- Single-follower controllability (L171): any connected graph on at least `2` vertices is
controllable under the complement of any singleton follower set `F`. -/
theorem isLeaderControllable_of_card_eq_one (hconn : G.Connected)
    (hnontriv : 2 ≤ Fintype.card V) {F : Finset V} (hF : F.card = 1) :
    IsLeaderControllable G F := by
  rw [isLeaderControllable_iff_forall_mpcs]
  intro S hS
  rw [isMinimalPerfectCriticalSet_iff] at hS
  have h2 : 2 ≤ S.card := two_le_card_of_isCriticalSet hconn hnontriv hS.1.isCriticalSet
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty] at hemp
  have hsub : S ⊆ F := by
    intro v hv
    by_contra hvF
    have hmem : v ∈ S ∩ Fᶜ := Finset.mem_inter.mpr ⟨hv, Finset.mem_compl.mpr hvF⟩
    rw [hemp] at hmem
    exact Finset.notMem_empty v hmem
  have hle : S.card ≤ F.card := Finset.card_le_card hsub
  omega

end SpectralControllability

section CriticalSetCriteria

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- **Proposition 3**: A vertex subset `S` of cardinality at least `2`
such that every vertex outside `S` is adjacent either to no vertex in `S` or to every vertex in
`S` is a critical set. -/
theorem isCriticalSet_of_neighborsIn_empty_or_eq {S : Finset V} (hS : 2 ≤ S.card)
    (hN : ∀ v ∉ S, neighborsIn G S v = ∅ ∨ neighborsIn G S v = S) :
    IsCriticalSet G S := by
  obtain ⟨μ₀, y₀, hy₀_ne, hy₀_eig, hy₀_sum⟩ := exists_eigenvector_induce_sum_zero G hS
  let y : V → ℝ := fun v ↦ if hv : v ∈ S then y₀ ⟨v, hv⟩ else 0
  let commonSet : Finset V := Finset.univ.filter fun w ↦ w ∉ S ∧ neighborsIn G S w = S
  let m : ℕ := commonSet.card
  let μ : ℝ := μ₀ + (m : ℝ)
  have hne : S.Nonempty := Finset.card_pos.mp (by omega)
  refine (isCriticalSet_iff G S).mpr ⟨hne, μ, y, ?_, fun v hv ↦ ?_⟩
  · rw [isLaplacianEigenvector_iff]
    refine ⟨?_, ?_⟩
    · intro hy0
      apply hy₀_ne
      funext ⟨u, hu⟩
      have hu0 := congrFun hy0 u
      simpa [y, hu] using hu0
    · funext v
      rw [SimpleGraph.lapMatrix_mulVec_apply', Pi.smul_apply, smul_eq_mul]
      have hfull :
          (∑ u ∈ G.neighborFinset v, (y v - y u)) =
            ∑ u : V, if G.Adj v u then y v - y u else 0 := by
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext u
        simp [SimpleGraph.mem_neighborFinset]
      rw [hfull, ← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ S)]
      by_cases hv : v ∈ S
      · have hS_eq :
            (∑ u ∈ Finset.univ.filter (· ∈ S), if G.Adj v u then y v - y u else 0) =
              ((G.induce (S : Set V)).lapMatrix ℝ *ᵥ y₀) ⟨v, hv⟩ := by
          rw [SimpleGraph.lapMatrix_mulVec_apply']
          have hsub :
              (∑ u ∈ (G.induce (S : Set V)).neighborFinset ⟨v, hv⟩,
                (y₀ ⟨v, hv⟩ - y₀ u)) =
                ∑ u : S, if (G.induce (S : Set V)).Adj ⟨v, hv⟩ u then
                  y₀ ⟨v, hv⟩ - y₀ u else 0 := by
            rw [← Finset.sum_filter]
            refine Finset.sum_congr ?_ fun _ _ ↦ rfl
            ext u
            simp [SimpleGraph.mem_neighborFinset]
          rw [hsub]
          refine Finset.sum_bij (fun (u : V) hu ↦ ⟨u, (Finset.mem_filter.mp hu).2⟩)
            (fun _ _ ↦ Finset.mem_univ _)
            (fun a₁ _ a₂ _ h ↦ congrArg Subtype.val h)
            (fun b _ ↦ ⟨b.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2⟩, rfl⟩)
            (fun u hu ↦ ?_)
          have huS : u ∈ S := (Finset.mem_filter.mp hu).2
          simp [y, hv, huS]
        have hcomp_eq :
            (∑ u ∈ Finset.univ.filter (· ∉ S), if G.Adj v u then y v - y u else 0) =
              (m : ℝ) * y₀ ⟨v, hv⟩ := by
          have hterm :
              (∑ u ∈ Finset.univ.filter (· ∉ S), if G.Adj v u then y v - y u else 0) =
                ∑ u ∈ Finset.univ.filter (· ∉ S),
                  if neighborsIn G S u = S then y₀ ⟨v, hv⟩ else 0 := by
            refine Finset.sum_congr rfl fun u hu ↦ ?_
            have huS : u ∉ S := (Finset.mem_filter.mp hu).2
            have hyu : y u = 0 := by simp [y, huS]
            rw [hyu, sub_zero]
            rcases hN u huS with h0 | hfull_u
            · have hnadj : ¬ G.Adj v u := by
                intro hadj
                have hv_mem : v ∈ neighborsIn G S u :=
                  (mem_neighborsIn_iff G S u v).mpr ⟨hadj.symm, hv⟩
                rw [h0] at hv_mem
                exact Finset.notMem_empty v hv_mem
              have hne_S : neighborsIn G S u ≠ S := by
                intro heq
                rw [heq] at h0
                exact hne.ne_empty h0
              simp [hnadj, hne_S, y]
            · have hadj : G.Adj v u := by
                have hv_mem : v ∈ neighborsIn G S u := hfull_u.symm ▸ hv
                exact ((mem_neighborsIn_iff G S u v).mp hv_mem).1.symm
              simp [hadj, hfull_u, y, hv]
          rw [hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
            nsmul_eq_mul]
          have hcard :
              (Finset.univ.filter (· ∉ S) |>.filter (fun a ↦ neighborsIn G S a = S)).card = m :=
            congrArg Finset.card (by ext u; simp [commonSet])
          rw [hcard]
        rw [hS_eq, hcomp_eq, hy₀_eig, Pi.smul_apply, smul_eq_mul]
        simp only [μ, y, hv, ↓reduceDIte]
        ring
      · have hy_v : y v = 0 := by simp [y, hv]
        have hcomp0 :
            (∑ u ∈ Finset.univ.filter (· ∉ S), if G.Adj v u then y v - y u else 0) = 0 := by
          refine Finset.sum_eq_zero fun u hu ↦ ?_
          have huS : u ∉ S := (Finset.mem_filter.mp hu).2
          have hy_u : y u = 0 := by simp [y, huS]
          simp [hy_v, hy_u]
        have hS_sum :
            (∑ u ∈ Finset.univ.filter (· ∈ S), if G.Adj v u then y v - y u else 0) =
              - ∑ u ∈ neighborsIn G S v, y u := by
          rw [hy_v]
          have hrewrite :
              (∑ u ∈ Finset.univ.filter (· ∈ S), if G.Adj v u then 0 - y u else 0) =
                - ∑ u ∈ Finset.univ.filter (· ∈ S), if G.Adj v u then y u else 0 := by
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun u _ ↦ ?_
            split_ifs <;> ring
          rw [hrewrite, ← Finset.sum_filter]
          congr 1
          refine Finset.sum_congr ?_ fun _ _ ↦ rfl
          ext u
          simp [mem_neighborsIn_iff, and_comm]
        rw [hS_sum, hcomp0, add_zero, hy_v, mul_zero]
        rcases hN v hv with h0 | hfull_v
        · simp [h0]
        · rw [hfull_v]
          have hSy : ∑ u ∈ S, y u = ∑ u : S, y₀ u := by
            refine Finset.sum_bij (fun u hu ↦ ⟨u, hu⟩) (fun _ _ ↦ Finset.mem_univ _)
              (fun _ _ _ _ h ↦ congrArg Subtype.val h)
              (fun b _ ↦ ⟨b.1, b.2, rfl⟩) (fun u hu ↦ by simp [y, hu])
          rw [hSy, hy₀_sum, neg_zero]
  · simp [y, hv]

/-- First half of **Lemma 1**: No vertex outside a perfect critical set `S`
can have exactly one neighbor in `S` (no connectivity hypothesis needed). -/
theorem card_neighborsIn_ne_one_of_isPerfectCriticalSet {S : Finset V}
    (hS : IsPerfectCriticalSet G S) {v : V} (hv : v ∉ S) :
    (neighborsIn G S v).card ≠ 1 := by
  rw [isPerfectCriticalSet_iff] at hS
  obtain ⟨_, μ, y, hy, hzero, hnz⟩ := hS
  have hsum : ∑ u ∈ G.neighborFinset v, y u = 0 :=
    hy.sum_neighbors_eq_zero (hzero v hv)
  have hsum_in : ∑ u ∈ neighborsIn G S v, y u = 0 := by
    have hsplit := Finset.sum_filter_add_sum_filter_not (G.neighborFinset v) (· ∈ S) (f := y)
    have hfilter_eq : (G.neighborFinset v).filter (· ∈ S) = neighborsIn G S v := by
      ext u
      simp [neighborsIn_def]
    have hcomp0 : ∑ u ∈ (G.neighborFinset v).filter (· ∉ S), y u = 0 :=
      Finset.sum_eq_zero fun u hu ↦ hzero u (Finset.mem_filter.mp hu).2
    rw [hfilter_eq, hcomp0, add_zero] at hsplit
    exact hsplit.trans hsum
  intro hcard1
  obtain ⟨u₀, hu₀⟩ := Finset.card_eq_one.mp hcard1
  rw [hu₀, Finset.sum_singleton] at hsum_in
  have hu₀_in : u₀ ∈ neighborsIn G S v := hu₀ ▸ Finset.mem_singleton_self u₀
  have hu₀_S : u₀ ∈ S := ((mem_neighborsIn_iff G S v u₀).mp hu₀_in).2
  exact hnz u₀ hu₀_S hsum_in

/-- **Lemma 1**: For any connected graph `G` and any perfect critical `k`-set
`S`, every vertex `v ∉ S` satisfies `|N_S(v)| ≠ 1` and `|N_S(v)| ≠ k - 1`. -/
theorem card_neighborsIn_ne_one_and_ne_sub_one (hconn : G.Connected) {S : Finset V} {k : ℕ}
    (hS : IsPerfectCriticalKSet G S k) {v : V} (hv : v ∉ S) :
    (neighborsIn G S v).card ≠ 1 ∧ (neighborsIn G S v).card ≠ k - 1 := by
  rw [isPerfectCriticalKSet_iff] at hS
  obtain ⟨hPCS, hk⟩ := hS
  refine ⟨card_neighborsIn_ne_one_of_isPerfectCriticalSet hPCS hv, ?_⟩
  rw [isPerfectCriticalSet_iff] at hPCS
  obtain ⟨hne, μ, y, hy, hzero, hnz⟩ := hPCS
  have hsum_in : ∑ u ∈ neighborsIn G S v, y u = 0 := by
    have hsum : ∑ u ∈ G.neighborFinset v, y u = 0 :=
      hy.sum_neighbors_eq_zero (hzero v hv)
    have hsplit := Finset.sum_filter_add_sum_filter_not (G.neighborFinset v) (· ∈ S) (f := y)
    have hfilter_eq : (G.neighborFinset v).filter (· ∈ S) = neighborsIn G S v := by
      ext u
      simp [neighborsIn_def]
    have hcomp0 : ∑ u ∈ (G.neighborFinset v).filter (· ∉ S), y u = 0 :=
      Finset.sum_eq_zero fun u hu ↦ hzero u (Finset.mem_filter.mp hu).2
    rw [hfilter_eq, hcomp0, add_zero] at hsplit
    exact hsplit.trans hsum
  have hsum_all : ∑ u : V, y u = 0 :=
    (hy.sum_eq_zero_of_exists_zero hconn ⟨v, hzero v hv⟩).2
  have hsum_S : ∑ u ∈ S, y u = 0 := by
    have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ S) (f := y)
    have hfiltS : Finset.univ.filter (· ∈ S) = S := by ext u; simp
    have hcomp0 : ∑ u ∈ Finset.univ.filter (· ∉ S), y u = 0 :=
      Finset.sum_eq_zero fun u hu ↦ hzero u (Finset.mem_filter.mp hu).2
    rw [hfiltS, hcomp0, add_zero] at hsplit
    exact hsplit.trans hsum_all
  intro hsub1
  have hsub : neighborsIn G S v ⊆ S := by
    intro u hu
    exact ((mem_neighborsIn_iff G S v u).mp hu).2
  have hk_pos : 1 ≤ k := hk ▸ Finset.card_pos.mpr hne
  have hdiff_card : (S \ neighborsIn G S v).card = 1 := by
    rw [Finset.card_sdiff_of_subset hsub, hk, hsub1]
    omega
  obtain ⟨u₀, hu₀⟩ := Finset.card_eq_one.mp hdiff_card
  have hsplit_S : ∑ u ∈ S \ neighborsIn G S v, y u + ∑ u ∈ neighborsIn G S v, y u =
      ∑ u ∈ S, y u := Finset.sum_sdiff hsub
  rw [hu₀, Finset.sum_singleton, hsum_in, add_zero, hsum_S] at hsplit_S
  have hu₀_mem : u₀ ∈ S \ neighborsIn G S v := hu₀ ▸ Finset.mem_singleton_self u₀
  exact hnz u₀ (Finset.mem_sdiff.mp hu₀_mem).1 hsplit_S

private lemma isPerfectCriticalSet_of_isCriticalSet_card_two (hconn : G.Connected)
    {S : Finset V} (hcard : S.card = 2) (hCS : IsCriticalSet G S) :
    IsPerfectCriticalSet G S := by
  have hnontriv : 2 ≤ Fintype.card V := hcard ▸ Finset.card_le_univ S
  rw [isCriticalSet_iff] at hCS
  obtain ⟨hne, μ, y, hy, hzero⟩ := hCS
  rw [isPerfectCriticalSet_iff]
  refine ⟨hne, μ, y, hy, hzero, ?_⟩
  intro u huS hyu
  let T : Finset V := S.erase u
  have hT_card : T.card = 1 := by
    rw [Finset.card_erase_of_mem huS, hcard]
  have hT_ne : T.Nonempty := Finset.card_pos.mp (by omega)
  have hT_cs : IsCriticalSet G T := by
    rw [isCriticalSet_iff]
    refine ⟨hT_ne, μ, y, hy, fun w hw ↦ ?_⟩
    by_cases hwS : w ∈ S
    · have hwu : w = u := by
        by_contra hne_wu
        exact hw (Finset.mem_erase.mpr ⟨hne_wu, hwS⟩)
      exact hwu ▸ hyu
    · exact hzero w hwS
  have h2 : 2 ≤ T.card := two_le_card_of_isCriticalSet hconn hnontriv hT_cs
  omega

/-- **Theorem 3**: In a connected graph `G`, a 2-element vertex subset `S`
is a minimal perfect critical 2-set if and only if every vertex `v ∉ S` satisfies `N_S(v) = ∅`
or `N_S(v) = S`. -/
theorem isMinimalPerfectCriticalKSet_two_iff (hconn : G.Connected) {S : Finset V}
    (hcard : S.card = 2) :
    IsMinimalPerfectCriticalKSet G S 2 ↔
      ∀ v ∉ S, neighborsIn G S v = ∅ ∨ neighborsIn G S v = S := by
  constructor
  · intro hS v hv
    rw [isMinimalPerfectCriticalKSet_iff, isMinimalPerfectCriticalSet_iff] at hS
    have hPCS : IsPerfectCriticalKSet G S 2 :=
      (isPerfectCriticalKSet_iff G S 2).mpr ⟨hS.1.1, hS.2⟩
    have hcard_ne := (card_neighborsIn_ne_one_and_ne_sub_one hconn hPCS hv).1
    have hsub : neighborsIn G S v ⊆ S := by
      intro u hu
      exact ((mem_neighborsIn_iff G S v u).mp hu).2
    have hle : (neighborsIn G S v).card ≤ 2 := hcard ▸ Finset.card_le_card hsub
    have hcases : (neighborsIn G S v).card = 0 ∨ (neighborsIn G S v).card = 2 := by omega
    rcases hcases with h0 | h2
    · left
      exact Finset.card_eq_zero.mp h0
    · right
      exact Finset.eq_of_subset_of_card_le hsub (by omega)
  · intro hN
    have hnontriv : 2 ≤ Fintype.card V := hcard ▸ Finset.card_le_univ S
    have hCS : IsCriticalSet G S := isCriticalSet_of_neighborsIn_empty_or_eq (by omega) hN
    have hPCS : IsPerfectCriticalSet G S :=
      isPerfectCriticalSet_of_isCriticalSet_card_two hconn hcard hCS
    rw [isMinimalPerfectCriticalKSet_iff, isMinimalPerfectCriticalSet_iff]
    refine ⟨⟨hPCS, fun T hTS hTPCS ↦ ?_⟩, hcard⟩
    have h2 : 2 ≤ T.card := two_le_card_of_isCriticalSet hconn hnontriv hTPCS.isCriticalSet
    have hlt : T.card < S.card := Finset.card_lt_card hTS
    omega

private lemma exists_erase_neighborsIn_empty_or_eq_of_card_three {S : Finset V}
    (hcard : S.card = 3) :
    ∃ u ∈ S, neighborsIn G (S.erase u) u = ∅ ∨ neighborsIn G (S.erase u) u = S.erase u := by
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hcard
  have hmem_a : a ∈ ({a, b, c} : Finset V) := by simp
  have hmem_b : b ∈ ({a, b, c} : Finset V) := by simp
  have hmem_c : c ∈ ({a, b, c} : Finset V) := by simp
  have herase_a : ({a, b, c} : Finset V).erase a = {b, c} :=
    Finset.erase_insert (by simp [hab, hac])
  have herase_b : ({a, b, c} : Finset V).erase b = {a, c} := by
    rw [Finset.insert_comm a b]
    exact Finset.erase_insert (by simp [hab.symm, hbc])
  have herase_c : ({a, b, c} : Finset V).erase c = {a, b} := by
    ext x
    simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hxc, rfl | rfl | rfl⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact absurd rfl hxc
    · rintro (rfl | rfl)
      · exact ⟨hac, Or.inl rfl⟩
      · exact ⟨hbc, Or.inr (Or.inl rfl)⟩
  by_cases h1 : G.Adj a b <;> by_cases h2 : G.Adj a c <;> by_cases h3 : G.Adj b c
  · refine ⟨a, hmem_a, Or.inr ?_⟩
    rw [herase_a]
    ext x
    simp only [mem_neighborsIn_iff, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun ⟨_, hx⟩ ↦ hx, fun hx ↦ ⟨by rcases hx with rfl | rfl <;> assumption, hx⟩⟩
  · refine ⟨a, hmem_a, Or.inr ?_⟩
    rw [herase_a]
    ext x
    simp only [mem_neighborsIn_iff, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun ⟨_, hx⟩ ↦ hx, fun hx ↦ ⟨by rcases hx with rfl | rfl <;> assumption, hx⟩⟩
  · refine ⟨b, hmem_b, Or.inr ?_⟩
    rw [herase_b]
    ext x
    simp only [mem_neighborsIn_iff, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun ⟨_, hx⟩ ↦ hx,
      fun hx ↦ ⟨by rcases hx with rfl | rfl <;> first | exact h1.symm | exact h3, hx⟩⟩
  · refine ⟨c, hmem_c, Or.inl ?_⟩
    rw [herase_c]
    ext x
    simp only [mem_neighborsIn_iff, Finset.mem_insert, Finset.mem_singleton,
      Finset.notMem_empty, iff_false]
    rintro ⟨hadj, rfl | rfl⟩
    · exact h2 hadj.symm
    · exact h3 hadj.symm
  · refine ⟨c, hmem_c, Or.inr ?_⟩
    rw [herase_c]
    ext x
    simp only [mem_neighborsIn_iff, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun ⟨_, hx⟩ ↦ hx,
      fun hx ↦ ⟨by rcases hx with rfl | rfl <;> first | exact h2.symm | exact h3.symm, hx⟩⟩
  · refine ⟨b, hmem_b, Or.inl ?_⟩
    rw [herase_b]
    ext x
    simp only [mem_neighborsIn_iff, Finset.mem_insert, Finset.mem_singleton,
      Finset.notMem_empty, iff_false]
    rintro ⟨hadj, rfl | rfl⟩
    · exact h1 hadj.symm
    · exact h3 hadj
  · refine ⟨a, hmem_a, Or.inl ?_⟩
    rw [herase_a]
    ext x
    simp only [mem_neighborsIn_iff, Finset.mem_insert, Finset.mem_singleton,
      Finset.notMem_empty, iff_false]
    rintro ⟨hadj, rfl | rfl⟩
    · exact h1 hadj
    · exact h2 hadj
  · refine ⟨a, hmem_a, Or.inl ?_⟩
    rw [herase_a]
    ext x
    simp only [mem_neighborsIn_iff, Finset.mem_insert, Finset.mem_singleton,
      Finset.notMem_empty, iff_false]
    rintro ⟨hadj, rfl | rfl⟩
    · exact h1 hadj
    · exact h2 hadj

/-- **Theorem 4**: No connected graph admits a minimal perfect critical
set of cardinality `3`. -/
theorem not_isMinimalPerfectCriticalSet_of_card_eq_three (hconn : G.Connected) {S : Finset V}
    (hcard : S.card = 3) : ¬ IsMinimalPerfectCriticalSet G S := by
  intro hMPCS
  rw [isMinimalPerfectCriticalSet_iff] at hMPCS
  obtain ⟨hPCS, hmin⟩ := hMPCS
  have hPCS3 : IsPerfectCriticalKSet G S 3 := (isPerfectCriticalKSet_iff G S 3).mpr ⟨hPCS, hcard⟩
  have hS_neigh : ∀ v ∉ S, neighborsIn G S v = ∅ ∨ neighborsIn G S v = S := by
    intro v hv
    have hne := card_neighborsIn_ne_one_and_ne_sub_one hconn hPCS3 hv
    have hsub : neighborsIn G S v ⊆ S := fun u hu ↦ ((mem_neighborsIn_iff G S v u).mp hu).2
    have hle : (neighborsIn G S v).card ≤ 3 := hcard ▸ Finset.card_le_card hsub
    have hcases : (neighborsIn G S v).card = 0 ∨ (neighborsIn G S v).card = 3 := by omega
    rcases hcases with h0 | h3
    · exact Or.inl (Finset.card_eq_zero.mp h0)
    · exact Or.inr (Finset.eq_of_subset_of_card_le hsub (by omega))
  obtain ⟨u, huS, huN⟩ := exists_erase_neighborsIn_empty_or_eq_of_card_three (G := G) hcard
  let T : Finset V := S.erase u
  have hT_card : T.card = 2 := by rw [Finset.card_erase_of_mem huS, hcard]
  have hT_N : ∀ v ∉ T, neighborsIn G T v = ∅ ∨ neighborsIn G T v = T := by
    intro v hv
    by_cases hvu : v = u
    · subst hvu; exact huN
    · have hvS : v ∉ S := fun hvS ↦ hv (Finset.mem_erase.mpr ⟨hvu, hvS⟩)
      rcases hS_neigh v hvS with h0 | hfull
      · left
        ext w
        simp only [Finset.notMem_empty, iff_false]
        intro hw
        have hw' := (mem_neighborsIn_iff G T v w).mp hw
        have hwS : w ∈ neighborsIn G S v :=
          (mem_neighborsIn_iff G S v w).mpr ⟨hw'.1, Finset.erase_subset u S hw'.2⟩
        rw [h0] at hwS
        exact Finset.notMem_empty w hwS
      · right
        ext w
        rw [mem_neighborsIn_iff]
        constructor
        · intro hw; exact hw.2
        · intro hwT
          have hwS : w ∈ S := Finset.erase_subset u S hwT
          have hw_mem : w ∈ neighborsIn G S v := hfull.symm ▸ hwS
          exact ⟨((mem_neighborsIn_iff G S v w).mp hw_mem).1, hwT⟩
  have hT_CS : IsCriticalSet G T := isCriticalSet_of_neighborsIn_empty_or_eq (by omega) hT_N
  have hT_PCS : IsPerfectCriticalSet G T :=
    isPerfectCriticalSet_of_isCriticalSet_card_two hconn hT_card hT_CS
  exact hmin T (Finset.erase_ssubset huS) hT_PCS

/-- No connected graph admits a minimal perfect critical 3-set. -/
theorem not_isMinimalPerfectCriticalKSet_three (hconn : G.Connected) (S : Finset V) :
    ¬ IsMinimalPerfectCriticalKSet G S 3 := by
  intro hS
  rw [isMinimalPerfectCriticalKSet_iff] at hS
  exact not_isMinimalPerfectCriticalSet_of_card_eq_three hconn hS.2 hS.1

/-- From Section 2 (L118): for any nonempty finite graph `G`, the full vertex set `Finset.univ` is
a minimal perfect critical set if and only if `G` is controllable under every singleton leader set
(i.e. `G` is omnicontrollable). -/
theorem isMinimalPerfectCriticalSet_univ_iff [Nonempty V] :
    IsMinimalPerfectCriticalSet G Finset.univ ↔
      ∀ v : V, IsLeaderControllable G ({v}ᶜ : Finset V) := by
  constructor
  · intro hMPCS v
    rw [isLeaderControllable_iff_forall_mpcs]
    intro S hS
    rw [compl_compl]
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hv_notS : v ∉ S := fun hvS ↦
      Finset.notMem_empty v
        (hemp ▸ Finset.mem_inter.mpr ⟨hvS, Finset.mem_singleton_self v⟩)
    have hssub : S ⊂ Finset.univ :=
      Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.subset_univ S, fun heq ↦ hv_notS (heq ▸ Finset.mem_univ v)⟩
    exact ((isMinimalPerfectCriticalSet_iff G Finset.univ).mp hMPCS).2 S hssub
      ((isMinimalPerfectCriticalSet_iff G S).mp hS).1
  · intro homni
    rw [isMinimalPerfectCriticalSet_iff]
    refine ⟨isPerfectCriticalSet_univ G, fun T hT hTPCS ↦ ?_⟩
    obtain ⟨S, hST, hS_mpcs⟩ :=
      exists_mpcs_subset_of_isPerfectCriticalSet G T.card T rfl hTPCS
    have hS_ssub : S ⊂ Finset.univ := lt_of_le_of_lt hST hT
    obtain ⟨v, _, hvS⟩ := Finset.exists_of_ssubset hS_ssub
    have hhit :=
      ((isLeaderControllable_iff_forall_mpcs G ({v}ᶜ : Finset V)).mp (homni v))
        S hS_mpcs
    rw [compl_compl] at hhit
    obtain ⟨w, hw⟩ := hhit
    rw [Finset.mem_inter, Finset.mem_singleton] at hw
    exact hvS (hw.2 ▸ hw.1)

end CriticalSetCriteria

section BenchmarkExamples

private lemma lapMatrix_mulVec_apply_univ {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (y : V → ℝ) (v : V) :
    (G.lapMatrix ℝ *ᵥ y) v = ∑ u : V, if G.Adj v u then y v - y u else 0 := by
  rw [SimpleGraph.lapMatrix_mulVec_apply', ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext u
  simp [SimpleGraph.mem_neighborFinset]

private lemma sum_univ_adj_eq_zero {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {μ : ℝ} {y : V → ℝ}
    (hy : IsLaplacianEigenvector G μ y) {v : V} (hv : y v = 0) :
    ∑ u : V, (if G.Adj v u then y u else 0) = 0 := by
  have h := hy.sum_neighbors_eq_zero hv
  rwa [← Finset.sum_filter,
    show (Finset.univ.filter fun u ↦ G.Adj v u) = G.neighborFinset v by
      ext u; simp [SimpleGraph.mem_neighborFinset]]

/-- The 7-vertex graph of Figure 1, with vertices `0..6`
corresponding to `v_1..v_7` and edges `{0-3, 1-3, 2-3, 3-4, 3-6, 4-5, 5-6}`. -/
def fig1Graph : SimpleGraph (Fin 7) where
  Adj u v :=
    (min u v = 0 ∧ max u v = 3) ∨ (min u v = 1 ∧ max u v = 3) ∨
    (min u v = 2 ∧ max u v = 3) ∨ (min u v = 3 ∧ max u v = 4) ∨
    (min u v = 3 ∧ max u v = 6) ∨ (min u v = 4 ∧ max u v = 5) ∨
    (min u v = 5 ∧ max u v = 6)
  symm := ⟨fun _ _ h ↦ by simpa only [min_comm, max_comm] using h⟩
  loopless := ⟨fun u h ↦ by fin_cases u <;> simp at h⟩

/-- Adjacency characterization of `fig1Graph`. -/
@[simp]
lemma fig1Graph_adj (u v : Fin 7) :
    fig1Graph.Adj u v ↔
      (min u v = 0 ∧ max u v = 3) ∨ (min u v = 1 ∧ max u v = 3) ∨
      (min u v = 2 ∧ max u v = 3) ∨ (min u v = 3 ∧ max u v = 4) ∨
      (min u v = 3 ∧ max u v = 6) ∨ (min u v = 4 ∧ max u v = 5) ∨
      (min u v = 5 ∧ max u v = 6) :=
  Iff.rfl

instance instDecidableRelFig1GraphAdj : DecidableRel fig1Graph.Adj :=
  fun u v ↦ decidable_of_iff' _ (fig1Graph_adj u v)

/-- `fig1Graph` is connected. -/
theorem fig1Graph_connected : fig1Graph.Connected := by
  refine ⟨fun u v ↦ ?_⟩
  have h3 : ∀ x : Fin 7, fig1Graph.Reachable x 3 := by
    intro x
    fin_cases x
    · exact SimpleGraph.Adj.reachable (by simp)
    · exact SimpleGraph.Adj.reachable (by simp)
    · exact SimpleGraph.Adj.reachable (by simp)
    · exact SimpleGraph.Reachable.refl 3
    · exact SimpleGraph.Adj.reachable (by simp)
    · exact (SimpleGraph.Adj.reachable (by simp : fig1Graph.Adj 5 4)).trans
        (SimpleGraph.Adj.reachable (by simp : fig1Graph.Adj 4 3))
    · exact SimpleGraph.Adj.reachable (by simp)
  exact (h3 u).trans (h3 v).symm

/-- In `fig1Graph`, `{0, 4}` (`{v_1, v_5}`) is not a critical set. -/
theorem not_isCriticalSet_fig1_pair04 : ¬ IsCriticalSet fig1Graph ({0, 4} : Finset (Fin 7)) := by
  intro hCS
  rw [isCriticalSet_iff] at hCS
  obtain ⟨_, μ, y, hy, hzero⟩ := hCS
  have h1 : y 1 = 0 := hzero 1 (by decide)
  have h2 : y 2 = 0 := hzero 2 (by decide)
  have h3 : y 3 = 0 := hzero 3 (by decide)
  have h5 : y 5 = 0 := hzero 5 (by decide)
  have h6 : y 6 = 0 := hzero 6 (by decide)
  have heq5 := sum_univ_adj_eq_zero hy h5
  simp only [Fin.sum_univ_seven, Fin.isValue, fig1Graph_adj] at heq5
  simp only [h6] at heq5
  have hy4 : y 4 = 0 := by
    norm_num at heq5
    exact heq5
  have heq3 := sum_univ_adj_eq_zero hy h3
  simp only [Fin.sum_univ_seven, Fin.isValue, fig1Graph_adj] at heq3
  simp only [h1, h2, hy4, h6] at heq3
  have hy0 : y 0 = 0 := by
    norm_num at heq3
    exact heq3
  apply hy.ne_zero
  funext v
  fin_cases v <;> simp [hy0, h1, h2, h3, hy4, h5, h6]

/-- In `fig1Graph`, `{0, 1, 2, 3}` (`{v_1, v_2, v_3, v_4}`) is a critical set. -/
theorem isCriticalSet_fig1_0123 : IsCriticalSet fig1Graph ({0, 1, 2, 3} : Finset (Fin 7)) := by
  let y : Fin 7 → ℝ := fun v ↦ if v = 0 then 1 else if v = 1 then -1 else 0
  rw [isCriticalSet_iff]
  refine ⟨by decide, 1, y, (isLaplacianEigenvector_iff fig1Graph 1 y).mpr ⟨?_, ?_⟩, ?_⟩
  · intro h0
    have ha := congrFun h0 0
    simp [y] at ha
  · funext v
    rw [lapMatrix_mulVec_apply_univ, Pi.smul_apply, smul_eq_mul, one_mul]
    fin_cases v <;> simp [Fin.sum_univ_seven, y]
  · intro v hv
    fin_cases v <;> first | (exfalso; revert hv; decide) | simp [y]

/-- In `fig1Graph`, `{0, 1, 2, 3}` (`{v_1, v_2, v_3, v_4}`) is not a perfect critical set. -/
theorem not_isPerfectCriticalSet_fig1_0123 :
    ¬ IsPerfectCriticalSet fig1Graph ({0, 1, 2, 3} : Finset (Fin 7)) := by
  intro hPCS
  rw [isPerfectCriticalSet_iff] at hPCS
  obtain ⟨_, μ, y, hy, hzero, hnz⟩ := hPCS
  have h4 : y 4 = 0 := hzero 4 (by decide)
  have h5 : y 5 = 0 := hzero 5 (by decide)
  have heq4 := sum_univ_adj_eq_zero hy h4
  simp only [Fin.sum_univ_seven, Fin.isValue, fig1Graph_adj] at heq4
  simp only [h5] at heq4
  have hy3 : y 3 = 0 := by
    norm_num at heq4
    exact heq4
  exact hnz 3 (by decide) hy3

/-- In `fig1Graph`, `{0, 1, 2}` (`{v_1, v_2, v_3}`) is a perfect critical set. -/
theorem isPerfectCriticalSet_fig1_012 :
    IsPerfectCriticalSet fig1Graph ({0, 1, 2} : Finset (Fin 7)) := by
  let y : Fin 7 → ℝ := fun v ↦
    if v = 0 then 1 else if v = 1 then 1 else if v = 2 then -2 else 0
  rw [isPerfectCriticalSet_iff]
  refine ⟨by decide, 1, y, (isLaplacianEigenvector_iff fig1Graph 1 y).mpr ⟨?_, ?_⟩, ?_, ?_⟩
  · intro h0
    have ha := congrFun h0 0
    simp [y] at ha
  · funext v
    rw [lapMatrix_mulVec_apply_univ, Pi.smul_apply, smul_eq_mul, one_mul]
    fin_cases v <;> simp [Fin.sum_univ_seven, y]
    norm_num
  · intro v hv
    fin_cases v <;> first | (exfalso; revert hv; decide) | simp [y]
  · intro v hv
    fin_cases v <;> first | (exfalso; revert hv; decide) | simp [y]

private lemma isMinimalPerfectCriticalSet_fig1_pair {S : Finset (Fin 7)} (hcard : S.card = 2)
    (hN : ∀ v ∉ S, neighborsIn fig1Graph S v = ∅ ∨ neighborsIn fig1Graph S v = S) :
    IsMinimalPerfectCriticalSet fig1Graph S :=
  ((isMinimalPerfectCriticalKSet_iff fig1Graph S 2).mp
    ((isMinimalPerfectCriticalKSet_two_iff fig1Graph_connected hcard).mpr hN)).1

/-- In `fig1Graph`, `{0, 1}` (`{v_1, v_2}`) is a minimal perfect critical set. -/
theorem isMinimalPerfectCriticalSet_fig1_01 :
    IsMinimalPerfectCriticalSet fig1Graph ({0, 1} : Finset (Fin 7)) := by
  refine isMinimalPerfectCriticalSet_fig1_pair (by decide) fun v hv ↦ ?_
  fin_cases v <;> first
    | (exfalso; revert hv; decide)
    | (left; ext w; fin_cases w <;> simp [mem_neighborsIn_iff]; done)
    | (right; ext w; fin_cases w <;> simp [mem_neighborsIn_iff])

/-- In `fig1Graph`, `{0, 2}` (`{v_1, v_3}`) is a minimal perfect critical set. -/
theorem isMinimalPerfectCriticalSet_fig1_02 :
    IsMinimalPerfectCriticalSet fig1Graph ({0, 2} : Finset (Fin 7)) := by
  refine isMinimalPerfectCriticalSet_fig1_pair (by decide) fun v hv ↦ ?_
  fin_cases v <;> first
    | (exfalso; revert hv; decide)
    | (left; ext w; fin_cases w <;> simp [mem_neighborsIn_iff]; done)
    | (right; ext w; fin_cases w <;> simp [mem_neighborsIn_iff])

/-- In `fig1Graph`, `{1, 2}` (`{v_2, v_3}`) is a minimal perfect critical set. -/
theorem isMinimalPerfectCriticalSet_fig1_12 :
    IsMinimalPerfectCriticalSet fig1Graph ({1, 2} : Finset (Fin 7)) := by
  refine isMinimalPerfectCriticalSet_fig1_pair (by decide) fun v hv ↦ ?_
  fin_cases v <;> first
    | (exfalso; revert hv; decide)
    | (left; ext w; fin_cases w <;> simp [mem_neighborsIn_iff]; done)
    | (right; ext w; fin_cases w <;> simp [mem_neighborsIn_iff])

/-- In `fig1Graph`, `{4, 6}` (`{v_5, v_7}`) is a minimal perfect critical set. -/
theorem isMinimalPerfectCriticalSet_fig1_46 :
    IsMinimalPerfectCriticalSet fig1Graph ({4, 6} : Finset (Fin 7)) := by
  refine isMinimalPerfectCriticalSet_fig1_pair (by decide) fun v hv ↦ ?_
  fin_cases v <;> first
    | (exfalso; revert hv; decide)
    | (left; ext w; fin_cases w <;> simp [mem_neighborsIn_iff]; done)
    | (right; ext w; fin_cases w <;> simp [mem_neighborsIn_iff])

/-- In `fig1Graph`, `{0, 1, 2}` (`{v_1, v_2, v_3}`) is not a minimal perfect critical set. -/
theorem not_isMinimalPerfectCriticalSet_fig1_012 :
    ¬ IsMinimalPerfectCriticalSet fig1Graph ({0, 1, 2} : Finset (Fin 7)) :=
  not_isMinimalPerfectCriticalSet_of_card_eq_three fig1Graph_connected (by decide)

private lemma card_ge_three_of_isLeaderControllable_fig1 {L : Finset (Fin 7)}
    (hctrl : IsLeaderControllable fig1Graph Lᶜ) : 3 ≤ L.card := by
  rw [isLeaderControllable_iff_forall_mpcs] at hctrl
  have h01 := hctrl ({0, 1} : Finset (Fin 7)) isMinimalPerfectCriticalSet_fig1_01
  have h02 := hctrl ({0, 2} : Finset (Fin 7)) isMinimalPerfectCriticalSet_fig1_02
  have h12 := hctrl ({1, 2} : Finset (Fin 7)) isMinimalPerfectCriticalSet_fig1_12
  have h46 := hctrl ({4, 6} : Finset (Fin 7)) isMinimalPerfectCriticalSet_fig1_46
  simp only [compl_compl, Finset.Nonempty, Finset.mem_inter] at h01 h02 h12 h46
  have h2_012 : 2 ≤ (L ∩ {0, 1, 2}).card := by
    rcases h01 with ⟨a, haS, haL⟩
    rcases h02 with ⟨b, hbS, hbL⟩
    rcases h12 with ⟨c, hcS, hcL⟩
    have ha01 : a = 0 ∨ a = 1 := by simpa using haS
    have hb02 : b = 0 ∨ b = 2 := by simpa using hbS
    have hc12 : c = 1 ∨ c = 2 := by simpa using hcS
    rcases ha01 with rfl | rfl <;> rcases hb02 with rfl | rfl <;> rcases hc12 with rfl | rfl
    · exact Finset.one_lt_card.mpr ⟨0, Finset.mem_inter.mpr ⟨haL, by decide⟩,
        1, Finset.mem_inter.mpr ⟨hcL, by decide⟩, by decide⟩
    · exact Finset.one_lt_card.mpr ⟨0, Finset.mem_inter.mpr ⟨haL, by decide⟩,
        2, Finset.mem_inter.mpr ⟨hcL, by decide⟩, by decide⟩
    · exact Finset.one_lt_card.mpr ⟨0, Finset.mem_inter.mpr ⟨haL, by decide⟩,
        2, Finset.mem_inter.mpr ⟨hbL, by decide⟩, by decide⟩
    · exact Finset.one_lt_card.mpr ⟨0, Finset.mem_inter.mpr ⟨haL, by decide⟩,
        2, Finset.mem_inter.mpr ⟨hbL, by decide⟩, by decide⟩
    · exact Finset.one_lt_card.mpr ⟨1, Finset.mem_inter.mpr ⟨haL, by decide⟩,
        0, Finset.mem_inter.mpr ⟨hbL, by decide⟩, by decide⟩
    · exact Finset.one_lt_card.mpr ⟨1, Finset.mem_inter.mpr ⟨haL, by decide⟩,
        0, Finset.mem_inter.mpr ⟨hbL, by decide⟩, by decide⟩
    · exact Finset.one_lt_card.mpr ⟨1, Finset.mem_inter.mpr ⟨haL, by decide⟩,
        2, Finset.mem_inter.mpr ⟨hbL, by decide⟩, by decide⟩
    · exact Finset.one_lt_card.mpr ⟨1, Finset.mem_inter.mpr ⟨haL, by decide⟩,
        2, Finset.mem_inter.mpr ⟨hbL, by decide⟩, by decide⟩
  have h1_46 : 1 ≤ (L ∩ {4, 6}).card := by
    obtain ⟨d, hdS, hdL⟩ := h46
    exact Finset.card_pos.mpr ⟨d, Finset.mem_inter.mpr ⟨hdL, by simpa using hdS⟩⟩
  have hdisj : Disjoint (L ∩ {0, 1, 2}) (L ∩ {4, 6}) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    have h1 := (Finset.mem_inter.mp hx1).2
    have h2 := (Finset.mem_inter.mp hx2).2
    fin_cases x <;> revert h1 h2 <;> decide
  have hsum : (L ∩ {0, 1, 2}).card + (L ∩ {4, 6}).card ≤ L.card := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_card (Finset.union_subset Finset.inter_subset_left
      Finset.inter_subset_left)
  omega

/-- No leader set of cardinality `< 3` renders `fig1Graph` controllable. -/
theorem not_isLeaderControllable_fig1_of_card_lt_three (L : Finset (Fin 7))
    (hL : L.card < 3) : ¬ IsLeaderControllable fig1Graph Lᶜ :=
  fun hctrl ↦ by have := card_ge_three_of_isLeaderControllable_fig1 hctrl; omega

/-- In `fig1Graph`, `{0, 1, 4}` (`{v_1, v_2, v_5}`) is a minimum leader set of cardinality `3`. -/
theorem isMinimumLeaderSet_fig1_014 :
    IsMinimumLeaderSet fig1Graph ({0, 1, 4} : Finset (Fin 7)) := by
  rw [isMinimumLeaderSet_iff]
  refine ⟨?_, fun L' hL' ↦ ?_⟩
  · rw [isLeaderControllable_iff_forall_eigenvector]
    intro μ y hy
    by_contra hvan
    push Not at hvan
    have h0 : y 0 = 0 := hvan 0 (by decide)
    have h1 : y 1 = 0 := hvan 1 (by decide)
    have h4 : y 4 = 0 := hvan 4 (by decide)
    have heq0 := sum_univ_adj_eq_zero hy h0
    simp only [Fin.sum_univ_seven, Fin.isValue, fig1Graph_adj] at heq0
    have hy3 : y 3 = 0 := by
      norm_num at heq0
      exact heq0
    have heq4 := sum_univ_adj_eq_zero hy h4
    simp only [Fin.sum_univ_seven, Fin.isValue, fig1Graph_adj] at heq4
    simp only [hy3] at heq4
    have hy5 : y 5 = 0 := by
      norm_num at heq4
      exact heq4
    have heq5 := sum_univ_adj_eq_zero hy hy5
    simp only [Fin.sum_univ_seven, Fin.isValue, fig1Graph_adj] at heq5
    simp only [h4] at heq5
    have hy6 : y 6 = 0 := by
      norm_num at heq5
      exact heq5
    have heq3 := sum_univ_adj_eq_zero hy hy3
    simp only [Fin.sum_univ_seven, Fin.isValue, fig1Graph_adj] at heq3
    simp only [h0, h1, h4, hy6] at heq3
    have hy2 : y 2 = 0 := by
      norm_num at heq3
      exact heq3
    apply hy.ne_zero
    funext v
    fin_cases v <;> simp [h0, h1, hy2, hy3, h4, hy5, hy6]
  · simpa [show ({0, 1, 4} : Finset (Fin 7)).card = 3 by decide] using
      card_ge_three_of_isLeaderControllable_fig1 hL'

/-- The 6-vertex graph of Figure 3(a),
with `0..3` representing `b_1..b_4 ∈ S_1` and `4, 5` representing `w_1, w_2 ∉ S_1`, having edges
`4-{0,1,2,3}`, `5-{2,3}`, `0-2`, and `1-3`. -/
def fig3GraphA : SimpleGraph (Fin 6) where
  Adj u v :=
    (min u v = 0 ∧ max u v = 2) ∨ (min u v = 1 ∧ max u v = 3) ∨
    (min u v = 0 ∧ max u v = 4) ∨ (min u v = 1 ∧ max u v = 4) ∨
    (min u v = 2 ∧ max u v = 4) ∨ (min u v = 3 ∧ max u v = 4) ∨
    (min u v = 2 ∧ max u v = 5) ∨ (min u v = 3 ∧ max u v = 5)
  symm := ⟨fun _ _ h ↦ by simpa only [min_comm, max_comm] using h⟩
  loopless := ⟨fun u h ↦ by fin_cases u <;> simp at h⟩

/-- Adjacency characterization of `fig3GraphA`. -/
@[simp]
lemma fig3GraphA_adj (u v : Fin 6) :
    fig3GraphA.Adj u v ↔
      (min u v = 0 ∧ max u v = 2) ∨ (min u v = 1 ∧ max u v = 3) ∨
      (min u v = 0 ∧ max u v = 4) ∨ (min u v = 1 ∧ max u v = 4) ∨
      (min u v = 2 ∧ max u v = 4) ∨ (min u v = 3 ∧ max u v = 4) ∨
      (min u v = 2 ∧ max u v = 5) ∨ (min u v = 3 ∧ max u v = 5) :=
  Iff.rfl

instance instDecidableRelFig3GraphAAdj : DecidableRel fig3GraphA.Adj :=
  fun u v ↦ decidable_of_iff' _ (fig3GraphA_adj u v)

/-- `fig3GraphA` is connected. -/
theorem fig3GraphA_connected : fig3GraphA.Connected := by
  refine ⟨fun u v ↦ ?_⟩
  have h4 : ∀ x : Fin 6, fig3GraphA.Reachable x 4 := by
    intro x
    fin_cases x
    · exact SimpleGraph.Adj.reachable (by simp)
    · exact SimpleGraph.Adj.reachable (by simp)
    · exact SimpleGraph.Adj.reachable (by simp)
    · exact SimpleGraph.Adj.reachable (by simp)
    · exact SimpleGraph.Reachable.refl 4
    · exact (SimpleGraph.Adj.reachable (by simp : fig3GraphA.Adj 5 2)).trans
        (SimpleGraph.Adj.reachable (by simp : fig3GraphA.Adj 2 4))
  exact (h4 u).trans (h4 v).symm

/-- In Figure 3(a), `S_1 = {0, 1, 2, 3}` is an explicit minimal perfect critical 4-set. -/
theorem isMinimalPerfectCriticalKSet_fig3A :
    IsMinimalPerfectCriticalKSet fig3GraphA ({0, 1, 2, 3} : Finset (Fin 6)) 4 := by
  let r : ℝ := Real.sqrt 5
  have hr2 : r ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hr_ne1 : r ≠ 1 := by
    intro h1
    have : r ^ 2 = 1 := by rw [h1]; norm_num
    linarith
  let μ : ℝ := (5 - r) / 2
  let y : Fin 6 → ℝ := fun v ↦
    if v = 0 then 1 else if v = 1 then -1 else
      if v = 2 then (r - 1) / 2 else if v = 3 then (1 - r) / 2 else 0
  have hPCS : IsPerfectCriticalSet fig3GraphA ({0, 1, 2, 3} : Finset (Fin 6)) := by
    rw [isPerfectCriticalSet_iff]
    refine ⟨by decide, μ, y, (isLaplacianEigenvector_iff fig3GraphA μ y).mpr ⟨?_, ?_⟩, ?_, ?_⟩
    · intro h0
      have ha := congrFun h0 0
      simp [y] at ha
    · funext v
      rw [lapMatrix_mulVec_apply_univ, Pi.smul_apply, smul_eq_mul]
      fin_cases v <;>
        simp [Fin.sum_univ_six, y, μ] <;>
        nlinarith [hr2]
    · intro v hv
      fin_cases v <;> first | (exfalso; revert hv; decide) | simp [y]
    · intro v hv
      fin_cases v
      · simp [y]
      · simp [y]
      · intro h; simp [y] at h; exact hr_ne1 (by linarith)
      · intro h; simp [y] at h; exact hr_ne1 (by linarith)
      · exfalso; revert hv; decide
      · exfalso; revert hv; decide
  rw [isMinimalPerfectCriticalKSet_iff, isMinimalPerfectCriticalSet_iff]
  refine ⟨⟨hPCS, fun T hTS hTPCS ↦ ?_⟩, by decide⟩
  have hT_sub : T ⊆ ({0, 1, 2, 3} : Finset (Fin 6)) := hTS.subset
  have h4T : (4 : Fin 6) ∉ T := fun h4 ↦ by simpa using hT_sub h4
  have h5T : (5 : Fin 6) ∉ T := fun h5 ↦ by simpa using hT_sub h5
  rw [isPerfectCriticalSet_iff] at hTPCS
  obtain ⟨hT_ne, ν, z, hz, hz0, hznz⟩ := hTPCS
  have hz4 : z 4 = 0 := hz0 4 h4T
  have hz5 : z 5 = 0 := hz0 5 h5T
  have heq4 := sum_univ_adj_eq_zero hz hz4
  simp only [Fin.sum_univ_six, Fin.isValue, fig3GraphA_adj] at heq4
  have heq5 := sum_univ_adj_eq_zero hz hz5
  simp only [Fin.sum_univ_six, Fin.isValue, fig3GraphA_adj] at heq5
  by_cases h2T : (2 : Fin 6) ∈ T
  · have hz2 : z 2 ≠ 0 := hznz 2 h2T
    have hz3 : z 3 ≠ 0 := by
      intro h3
      norm_num [h3] at heq5
      exact hz2 heq5
    have h3T : (3 : Fin 6) ∈ T := by
      by_contra h3
      exact hz3 (hz0 3 h3)
    have h0T : (0 : Fin 6) ∈ T := by
      by_contra h0
      have heq0 := sum_univ_adj_eq_zero hz (hz0 0 h0)
      simp only [Fin.sum_univ_six, Fin.isValue, fig3GraphA_adj] at heq0
      simp only [hz4] at heq0
      norm_num at heq0
      exact hz2 heq0
    have h1T : (1 : Fin 6) ∈ T := by
      by_contra h1
      have heq1 := sum_univ_adj_eq_zero hz (hz0 1 h1)
      simp only [Fin.sum_univ_six, Fin.isValue, fig3GraphA_adj] at heq1
      simp only [hz4] at heq1
      norm_num at heq1
      exact hz3 heq1
    have hsub_all : ({0, 1, 2, 3} : Finset (Fin 6)) ⊆ T := by
      intro x hx
      fin_cases x <;> first
        | exact h0T
        | exact h1T
        | exact h2T
        | exact h3T
        | (exfalso; revert hx; decide)
    exact hTS.not_subset hsub_all
  · have hz2 : z 2 = 0 := hz0 2 h2T
    have heq2 := sum_univ_adj_eq_zero hz hz2
    simp only [Fin.sum_univ_six, Fin.isValue, fig3GraphA_adj] at heq2
    simp only [hz4, hz5] at heq2
    have hz0_val : z 0 = 0 := by
      norm_num at heq2
      exact heq2
    have hz3 : z 3 = 0 := by
      norm_num [hz2] at heq5
      exact heq5
    have hz1 : z 1 = 0 := by
      norm_num [hz0_val, hz2, hz3] at heq4
      exact heq4
    obtain ⟨u, huT⟩ := hT_ne
    have huS := hT_sub huT
    have hzu := hznz u huT
    fin_cases u <;> first
      | exact absurd hz0_val hzu
      | exact absurd hz1 hzu
      | exact absurd hz2 hzu
      | exact absurd hz3 hzu
      | (exfalso; revert huS; decide)

/-- The 6-vertex graph of Figure 3(b),
with `0..3` representing `b_1..b_4 ∈ S_2` and `4, 5` representing `w_1, w_2 ∉ S_2`, having edges
`4-{0,1,2,3}`, `5-{2,3}`, and `1-3` (missing `0-2`). -/
def fig3GraphB : SimpleGraph (Fin 6) where
  Adj u v :=
    (min u v = 1 ∧ max u v = 3) ∨
    (min u v = 0 ∧ max u v = 4) ∨ (min u v = 1 ∧ max u v = 4) ∨
    (min u v = 2 ∧ max u v = 4) ∨ (min u v = 3 ∧ max u v = 4) ∨
    (min u v = 2 ∧ max u v = 5) ∨ (min u v = 3 ∧ max u v = 5)
  symm := ⟨fun _ _ h ↦ by simpa only [min_comm, max_comm] using h⟩
  loopless := ⟨fun u h ↦ by fin_cases u <;> simp at h⟩

/-- Adjacency characterization of `fig3GraphB`. -/
@[simp]
lemma fig3GraphB_adj (u v : Fin 6) :
    fig3GraphB.Adj u v ↔
      (min u v = 1 ∧ max u v = 3) ∨
      (min u v = 0 ∧ max u v = 4) ∨ (min u v = 1 ∧ max u v = 4) ∨
      (min u v = 2 ∧ max u v = 4) ∨ (min u v = 3 ∧ max u v = 4) ∨
      (min u v = 2 ∧ max u v = 5) ∨ (min u v = 3 ∧ max u v = 5) :=
  Iff.rfl

instance instDecidableRelFig3GraphBAdj : DecidableRel fig3GraphB.Adj :=
  fun u v ↦ decidable_of_iff' _ (fig3GraphB_adj u v)

/-- `fig3GraphB` is connected. -/
theorem fig3GraphB_connected : fig3GraphB.Connected := by
  refine ⟨fun u v ↦ ?_⟩
  have h4 : ∀ x : Fin 6, fig3GraphB.Reachable x 4 := by
    intro x
    fin_cases x
    · exact SimpleGraph.Adj.reachable (by simp)
    · exact SimpleGraph.Adj.reachable (by simp)
    · exact SimpleGraph.Adj.reachable (by simp)
    · exact SimpleGraph.Adj.reachable (by simp)
    · exact SimpleGraph.Reachable.refl 4
    · exact (SimpleGraph.Adj.reachable (by simp : fig3GraphB.Adj 5 2)).trans
        (SimpleGraph.Adj.reachable (by simp : fig3GraphB.Adj 2 4))
  exact (h4 u).trans (h4 v).symm

/-- In Figure 3(b), `S_2 = {0, 1, 2, 3}` is not a critical set. -/
theorem not_isCriticalSet_fig3B : ¬ IsCriticalSet fig3GraphB ({0, 1, 2, 3} : Finset (Fin 6)) := by
  intro hCS
  rw [isCriticalSet_iff] at hCS
  obtain ⟨_, μ, y, hy, hzero⟩ := hCS
  have h4 : y 4 = 0 := hzero 4 (by decide)
  have h5 : y 5 = 0 := hzero 5 (by decide)
  have heq0 := congrFun hy.mulVec_eq 0
  have heq1 := congrFun hy.mulVec_eq 1
  have heq2 := congrFun hy.mulVec_eq 2
  have heq4 := congrFun hy.mulVec_eq 4
  have heq5 := congrFun hy.mulVec_eq 5
  simp only [lapMatrix_mulVec_apply_univ, Pi.smul_apply, smul_eq_mul,
    Fin.sum_univ_six, Fin.isValue, fig3GraphB_adj] at heq0 heq1 heq2 heq4 heq5
  simp only [h4, h5] at heq0 heq1 heq2 heq4 heq5
  norm_num at heq0 heq1 heq2 heq4 heq5
  have hy3 : y 3 = - y 2 := by linarith
  have hy1 : y 1 = - y 0 := by linarith
  rw [hy3, hy1] at heq1
  have hy20 : y 2 = y 0 := by linarith
  rw [hy20] at heq2
  have hy0 : y 0 = 0 := by linarith
  have hy2 : y 2 = 0 := by linarith
  have hy1' : y 1 = 0 := by linarith
  have hy3' : y 3 = 0 := by linarith
  apply hy.ne_zero
  funext v
  fin_cases v <;> simp [hy0, hy1', hy2, hy3', h4, h5]

end BenchmarkExamples

end Papers.arxiv_2112_01169
