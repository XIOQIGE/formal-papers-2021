module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Megan Johnson and Jae-Hun Jung,
   "Instability of the Betti Sequence for Persistent Homology and a Stabilized Version of the
   Betti Sequence", arXiv:2109.09218 (v1), https://arxiv.org/abs/2109.09218. Original paper
   copyright (c) 2021 Megan Johnson and Jae-Hun Jung, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicTopology.PersistentHomology.DiagramWasserstein
public import Papers.arxiv_2109_09218.BettiSequence

/-!
# Instability of the Betti Sequence under Wasserstein and Bottleneck Distances

Formalization of Section 2.3 of Megan Johnson and Jae-Hun Jung, *Instability of the Betti Sequence
for Persistent Homology and a Stabilized Version of the Betti Sequence* (`arXiv:2109.09218v1`):
the $p$-Wasserstein and $L^\infty$ bottleneck distances on persistence diagrams, the explicit
$N$-interval perturbation family $B_\varepsilon, B'_\varepsilon$ across a shared region boundary
$\tau_{j+1}$, exact evaluation $\|\vec{v}(B_\varepsilon) - \vec{v}(B'_\varepsilon)\|_\infty = 1$
and $W_1(B_\varepsilon, B'_\varepsilon) = \varepsilon$, and non-existence of a uniform Lipschitz
stability constant under $W_1$, $W_p$ ($p \ge 1$), and the bottleneck distance $d_\infty$.

## Main declarations

- `Papers.«arxiv-2109.09218».instabilityDiagramBase`,
  `Papers.«arxiv-2109.09218».instabilityDiagramPerturbed`: explicit $N$-interval persistence
  diagram family ($N \ge 2$, $j + 1 < N$, $0 < \varepsilon < \Delta\tau / 2$) shifting the $j$-th
  death coordinate across $\tau_{j+1}$ from $\tau_{j+1} - \varepsilon/2$ to
  $\tau_{j+1} + \varepsilon/2$.
- `Papers.«arxiv-2109.09218».diagramBettiSequence_instabilityDiagramBase`,
  `Papers.«arxiv-2109.09218».diagramBettiSequence_instabilityDiagramPerturbed`,
  `Papers.«arxiv-2109.09218».seqLInfDist_instabilityDiagrams`: exact Betti sequence vectors
  $\vec{v}(B_\varepsilon) = \langle 1, \dots, 1 \rangle$ and
  $\vec{v}(B'_\varepsilon) = \langle 1, \dots, 1, 2, 1, \dots, 1 \rangle$ with $L^\infty$
  distance $1$.
- `Papers.«arxiv-2109.09218».diagramWassersteinDist_one_instabilityDiagrams`: exact $1$-Wasserstein
  distance $W_1(B_\varepsilon, B'_\varepsilon) = \varepsilon$.
- `Papers.«arxiv-2109.09218».not_diagramBettiSequence_lipschitz_wasserstein`,
  `Papers.«arxiv-2109.09218».not_planarDiagramBettiSequence_lipschitz_wasserstein`,
  `Papers.«arxiv-2109.09218».not_diagramBettiSequence_lipschitz_wasserstein_rpow`,
  `Papers.«arxiv-2109.09218».not_diagramBettiSequence_lipschitz_bottleneck`: instability of the
  Betti sequence with respect to $W_1$, $W_p$ ($p \ge 1$), and $d_\infty$.

## Source correspondence

- Source: `Betti_Sequence_arXiv.tex` (`arXiv:2109.09218v1`).
- Section 2.3, Definition 2.4: `AlgebraicTopology.diagramWassersteinDist`,
  `AlgebraicTopology.PlanarDiagramSpace.wassersteinDist`,
  `AlgebraicTopology.tendsto_diagramWassersteinDist_atTop`.
- Section 2.3, Theorem 2.5 (Figure 3): `instabilityDiagramBase`,
  `instabilityDiagramPerturbed`, `diagramBettiSequence_instabilityDiagramBase`,
  `diagramBettiSequence_instabilityDiagramPerturbed`, `seqLInfDist_instabilityDiagrams`,
  `diagramWassersteinDist_one_instabilityDiagrams`,
  `not_diagramBettiSequence_lipschitz_wasserstein`,
  `not_planarDiagramBettiSequence_lipschitz_wasserstein`.
- Section 2.3, Remark 2.6 (bottleneck / $W_p$ instability):
  `not_diagramBettiSequence_lipschitz_wasserstein_rpow`,
  `not_diagramBettiSequence_lipschitz_bottleneck`.
-/

@[expose] public section

namespace Papers.arxiv_2109_09218

open AlgebraicTopology

section InstabilityFamily

/-- Base $N$-interval persistence diagram
$B_\varepsilon : \mathrm{Fin}\,N \to \mathbb{R} \times \mathbb{R}$ placing
$x_k = (\tau_k + \frac{1}{4}\Delta\tau,\, \tau_k + \frac{3}{4}\Delta\tau) \in T_k$ for $k \neq j$
and $x_j = (\tau_j + \frac{1}{4}\Delta\tau,\, \tau_{j+1} - \varepsilon / 2) \in T_j$. -/
noncomputable def instabilityDiagramBase (τMax : ℝ) (N : ℕ) (j : Fin N) (ε : ℝ)
    (k : Fin N) : ℝ × ℝ :=
  if k = j then
    (filtrationNode τMax N j.val + filtrationStep τMax N / 4,
      filtrationNode τMax N (j.val + 1) - ε / 2)
  else
    (filtrationNode τMax N k.val + filtrationStep τMax N / 4,
      filtrationNode τMax N k.val + 3 * filtrationStep τMax N / 4)

/-- Perturbed $N$-interval persistence diagram
$B'_\varepsilon : \mathrm{Fin}\,N \to \mathbb{R} \times \mathbb{R}$ obtained from
`instabilityDiagramBase` by shifting $d_j$ by $+\varepsilon$ across $\tau_{j+1}$ to
$d'_j = \tau_{j+1} + \varepsilon / 2$. -/
noncomputable def instabilityDiagramPerturbed (τMax : ℝ) (N : ℕ) (j : Fin N) (ε : ℝ)
    (k : Fin N) : ℝ × ℝ :=
  if k = j then
    (filtrationNode τMax N j.val + filtrationStep τMax N / 4,
      filtrationNode τMax N (j.val + 1) + ε / 2)
  else
    (filtrationNode τMax N k.val + filtrationStep τMax N / 4,
      filtrationNode τMax N k.val + 3 * filtrationStep τMax N / 4)

lemma instabilityDiagramBase_apply_eq (τMax : ℝ) (N : ℕ) (j : Fin N) (ε : ℝ) :
    instabilityDiagramBase τMax N j ε j =
      (filtrationNode τMax N j.val + filtrationStep τMax N / 4,
        filtrationNode τMax N (j.val + 1) - ε / 2) := by
  simp [instabilityDiagramBase]

lemma instabilityDiagramBase_apply_ne (τMax : ℝ) (N : ℕ) (j : Fin N) (ε : ℝ) {k : Fin N}
    (hk : k ≠ j) : instabilityDiagramBase τMax N j ε k =
      (filtrationNode τMax N k.val + filtrationStep τMax N / 4,
        filtrationNode τMax N k.val + 3 * filtrationStep τMax N / 4) := by
  simp [instabilityDiagramBase, hk]

lemma instabilityDiagramPerturbed_apply_eq (τMax : ℝ) (N : ℕ) (j : Fin N) (ε : ℝ) :
    instabilityDiagramPerturbed τMax N j ε j =
      (filtrationNode τMax N j.val + filtrationStep τMax N / 4,
        filtrationNode τMax N (j.val + 1) + ε / 2) := by
  simp [instabilityDiagramPerturbed]

lemma instabilityDiagramPerturbed_apply_ne (τMax : ℝ) (N : ℕ) (j : Fin N) (ε : ℝ) {k : Fin N}
    (hk : k ≠ j) : instabilityDiagramPerturbed τMax N j ε k =
      instabilityDiagramBase τMax N j ε k := by
  simp [instabilityDiagramPerturbed, instabilityDiagramBase, hk]

/-- Every point of `instabilityDiagramBase` lies in the exclusive triangle $T_k$ when
$0 < \tau_{\max}$ and $0 < \varepsilon < \Delta\tau$. -/
theorem instabilityDiagramBase_mem_diagramTriangleRegion {τMax : ℝ} (hτ : 0 < τMax) {N : ℕ}
    (j : Fin N) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < filtrationStep τMax N) (k : Fin N) :
    instabilityDiagramBase τMax N j ε k ∈ diagramTriangleRegion τMax N k := by
  have hΔ : 0 < filtrationStep τMax N := filtrationStep_pos hτ k.pos
  have hsucc := filtrationNode_succ τMax N k.val
  rw [mem_diagramTriangleRegion_iff]
  by_cases hkj : k = j
  · subst hkj; rw [instabilityDiagramBase_apply_eq]; refine ⟨by linarith, by linarith, by linarith⟩
  · rw [instabilityDiagramBase_apply_ne _ _ _ _ hkj]
    refine ⟨by linarith, by linarith, by linarith⟩

/-- The Betti sequence of `instabilityDiagramBase` equals $\langle 1, \dots, 1 \rangle$. -/
theorem diagramBettiSequence_instabilityDiagramBase {τMax : ℝ} (hτ : 0 < τMax) {N : ℕ}
    (j : Fin N) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < filtrationStep τMax N) (i : Fin N) :
    diagramBettiSequence (instabilityDiagramBase τMax N j ε) τMax N i = 1 :=
  diagramBettiSequence_eq_one_of_mem_diagramTriangleRegion
    (instabilityDiagramBase_mem_diagramTriangleRegion hτ j hε0 hε1) i

/-- In `instabilityDiagramPerturbed` (with $j + 1 < N$ and $0 < \varepsilon < \Delta\tau$), the
perturbed point $B'_\varepsilon(j)$ lies in $D_j \cap D_{j+1}$ and in no other $D_i$. -/
theorem instabilityDiagramPerturbed_j_mem_diagramRegion_iff {τMax : ℝ} (hτ : 0 < τMax) {N : ℕ}
    {j : Fin N} (hj : j.val + 1 < N) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < filtrationStep τMax N)
    (i : Fin N) :
    instabilityDiagramPerturbed τMax N j ε j ∈ diagramRegion τMax N i ↔
      i = j ∨ i = ⟨j.val + 1, hj⟩ := by
  have hΔ : 0 < filtrationStep τMax N := filtrationStep_pos hτ j.pos
  have hsucc := filtrationNode_succ τMax N j.val
  have hsucc2 := filtrationNode_succ τMax N (j.val + 1)
  have h0j := filtrationNode_nonneg hτ.le N j.val
  have h0j1 := filtrationNode_nonneg hτ.le N (j.val + 1)
  rw [instabilityDiagramPerturbed_apply_eq, mem_diagramRegion_iff, mem_diagramBoxRegion_iff,
    mem_diagramCornerCutout_iff]
  constructor
  · rintro ⟨⟨_, hbR, hdL⟩, _⟩
    have hi_gt : j.val < i.val + 1 := by
      by_contra hle
      linarith [filtrationNode_mono hτ.le N (not_lt.mp hle)]
    have hi_lt : i.val < j.val + 2 := by
      by_contra hge
      linarith [filtrationNode_mono hτ.le N (not_lt.mp hge)]
    have hcases : i.val = j.val ∨ i.val = j.val + 1 := by omega
    rcases hcases with h1 | h2
    · exact Or.inl (Fin.ext h1)
    · exact Or.inr (Fin.ext h2)
  · rintro (rfl | rfl)
    · refine ⟨⟨by linarith, by linarith, by linarith⟩, ?_⟩
      rintro ⟨_, _, _, hlt⟩; linarith
    · refine ⟨⟨by linarith, by linarith, by linarith⟩, ?_⟩
      rintro ⟨_, _, _, hlt⟩; linarith

/-- The Betti sequence of `instabilityDiagramPerturbed` equals
$\langle 1, \dots, 1, 2, 1, \dots, 1 \rangle$, with entry $2$ at index $j + 1$ and $1$ elsewhere. -/
theorem diagramBettiSequence_instabilityDiagramPerturbed {τMax : ℝ} (hτ : 0 < τMax) {N : ℕ}
    {j : Fin N} (hj : j.val + 1 < N) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < filtrationStep τMax N)
    (i : Fin N) :
    diagramBettiSequence (instabilityDiagramPerturbed τMax N j ε) τMax N i =
      if i = ⟨j.val + 1, hj⟩ then 2 else 1 := by
  classical
  have hΔ : 0 < filtrationStep τMax N := filtrationStep_pos hτ j.pos
  have hsucc := filtrationNode_succ τMax N j.val
  have hoff_j : (instabilityDiagramPerturbed τMax N j ε j).1 ≠
      (instabilityDiagramPerturbed τMax N j ε j).2 := by
    rw [instabilityDiagramPerturbed_apply_eq]; dsimp only; linarith
  have hoff_ne {k : Fin N} (hk : k ≠ j) :
      (instabilityDiagramPerturbed τMax N j ε k).1 ≠
        (instabilityDiagramPerturbed τMax N j ε k).2 := by
    rw [instabilityDiagramPerturbed_apply_ne _ _ _ _ hk,
      instabilityDiagramBase_apply_ne _ _ _ _ hk]
    dsimp only; linarith
  have hmem_ne {k : Fin N} (hk : k ≠ j) :
      instabilityDiagramPerturbed τMax N j ε k ∈ diagramRegion τMax N i ↔ k = i := by
    rw [instabilityDiagramPerturbed_apply_ne _ _ _ _ hk]
    have htri := instabilityDiagramBase_mem_diagramTriangleRegion hτ j hε0 hε1 k
    refine ⟨fun hm ↦ ?_, fun hki ↦ hki ▸ diagramTriangleRegion_subset_diagramRegion τMax N k htri⟩
    by_contra hne
    exact notMem_diagramRegion_of_mem_diagramTriangleRegion_ne hne htri hm
  rw [diagramBettiSequence_apply]
  let P : Fin N → Prop := fun k ↦
    (instabilityDiagramPerturbed τMax N j ε k).1 ≠
      (instabilityDiagramPerturbed τMax N j ε k).2 ∧
    instabilityDiagramPerturbed τMax N j ε k ∈ diagramRegion τMax N i
  have hcard_eq : (Nat.card {k : Fin N // P k} : ℝ) =
      ∑ k : Fin N, if P k then (1 : ℝ) else 0 := by
    rw [Nat.subtype_card (Finset.univ.filter P) (fun _ ↦ by simp), Finset.card_filter,
      Nat.cast_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
  rw [hcard_eq, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
  have hrest : (∑ k ∈ Finset.univ.erase j, if P k then (1 : ℝ) else 0) =
      ∑ k ∈ Finset.univ.erase j, if k = i then (1 : ℝ) else 0 := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
    dsimp only [P]
    simp [hoff_ne hkj, hmem_ne hkj]
  rw [hrest]
  have hj_term : (if P j then (1 : ℝ) else 0) =
      if i = j ∨ i = ⟨j.val + 1, hj⟩ then 1 else 0 := by
    dsimp only [P]
    simp [hoff_j, instabilityDiagramPerturbed_j_mem_diagramRegion_iff hτ hj hε0 hε1 i]
  rw [hj_term]
  by_cases hij : i = j
  · subst hij
    have hne_succ : (i : Fin N) ≠ ⟨i.val + 1, hj⟩ := fun h ↦ by
      have := congrArg Fin.val h; dsimp at this; omega
    simp [hne_succ]
  · have herase : (∑ k ∈ Finset.univ.erase j, if k = i then (1 : ℝ) else 0) = 1 := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hki; simp [hki]
      · intro hi_not; exact absurd (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩) hi_not
    rw [herase]
    by_cases hisucc : i = ⟨j.val + 1, hj⟩ <;> simp [hij, hisucc]; norm_num

/-- The $L^\infty$ norm $\|\vec{v}(B_\varepsilon) - \vec{v}(B'_\varepsilon)\|_\infty$ equals $1$. -/
theorem seqLInfDist_instabilityDiagrams {τMax : ℝ} (hτ : 0 < τMax) {N : ℕ}
    {j : Fin N} (hj : j.val + 1 < N) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < filtrationStep τMax N) :
    seqLInfDist (diagramBettiSequence (instabilityDiagramBase τMax N j ε) τMax N)
      (diagramBettiSequence (instabilityDiagramPerturbed τMax N j ε) τMax N) = 1 := by
  let i₁ : Fin N := ⟨j.val + 1, hj⟩
  apply le_antisymm
  · rw [seqLInfDist_def, seqSupDist_le_iff]
    refine ⟨zero_le_one, fun i ↦ ?_⟩
    rw [diagramBettiSequence_instabilityDiagramBase hτ j hε0 hε1 i,
      diagramBettiSequence_instabilityDiagramPerturbed hτ hj hε0 hε1 i]
    split_ifs <;> norm_num
  · calc
      (1 : ℝ) = |diagramBettiSequence (instabilityDiagramBase τMax N j ε) τMax N i₁ -
          diagramBettiSequence (instabilityDiagramPerturbed τMax N j ε) τMax N i₁| := by
        rw [diagramBettiSequence_instabilityDiagramBase hτ j hε0 hε1 i₁,
          diagramBettiSequence_instabilityDiagramPerturbed hτ hj hε0 hε1 i₁]
        simp [i₁]; norm_num
      _ ≤ seqLInfDist (diagramBettiSequence (instabilityDiagramBase τMax N j ε) τMax N)
            (diagramBettiSequence (instabilityDiagramPerturbed τMax N j ε) τMax N) :=
        abs_sub_le_seqLInfDist _ _ i₁

/-- Exact $1$-Wasserstein distance $W_1(B_\varepsilon, B'_\varepsilon) = \varepsilon$ for
$0 < \varepsilon < \Delta\tau / 4$. -/
theorem diagramWassersteinDist_one_instabilityDiagrams {τMax : ℝ} (hτ : 0 < τMax) {N : ℕ}
    (j : Fin N) {ε : ℝ} (hε0 : 0 < ε) (hε_quarter : ε < filtrationStep τMax N / 4) :
    diagramWassersteinDist 1 (instabilityDiagramBase τMax N j ε)
      (instabilityDiagramPerturbed τMax N j ε) = ε := by
  have hΔ : 0 < filtrationStep τMax N := filtrationStep_pos hτ j.pos
  have hε1 : ε < filtrationStep τMax N := by linarith
  let B := instabilityDiagramBase τMax N j ε
  let B' := instabilityDiagramPerturbed τMax N j ε
  have hdist_jj : dist (B j) (B' j) = ε := by
    dsimp only [B, B']
    rw [Prod.dist_eq, instabilityDiagramBase_apply_eq, instabilityDiagramPerturbed_apply_eq,
      Real.dist_eq, Real.dist_eq]
    have hx : |(filtrationNode τMax N j.val + filtrationStep τMax N / 4) -
        (filtrationNode τMax N j.val + filtrationStep τMax N / 4)| = 0 := by simp
    have hy : |(filtrationNode τMax N (j.val + 1) - ε / 2) -
        (filtrationNode τMax N (j.val + 1) + ε / 2)| = ε := by
      rw [show (filtrationNode τMax N (j.val + 1) - ε / 2) -
          (filtrationNode τMax N (j.val + 1) + ε / 2) = -ε by ring, abs_neg, abs_of_pos hε0]
    rw [hx, hy]; exact max_eq_right hε0.le
  apply le_antisymm
  · refine (diagramWassersteinDist_le_diagramWassersteinCost 1 B B' (PEquiv.refl (Fin N))).trans ?_
    rw [diagramWassersteinCost_one_eq, PEquiv.symm_refl]
    simp only [PEquiv.refl_apply, Finset.sum_const_zero, add_zero]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
    have hL_j : diagramBottleneckLeftCost B B' (PEquiv.refl (Fin N)) j = ε := by
      rw [diagramBottleneckLeftCost_of_eq_some _ _ _ (PEquiv.refl_apply j), hdist_jj]
    have hL_rest : (∑ k ∈ Finset.univ.erase j,
        diagramBottleneckLeftCost B B' (PEquiv.refl (Fin N)) k) = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
        rw [diagramBottleneckLeftCost_of_eq_some _ _ _ (PEquiv.refl_apply k)]
        dsimp only [B, B']
        rw [instabilityDiagramPerturbed_apply_ne _ _ _ _ hkj, dist_self]
    rw [hL_j, hL_rest, add_zero]
  · rw [le_diagramWassersteinDist_iff]; intro m
    rw [diagramWassersteinCost_one_eq]
    have hL_ge : ε ≤ diagramBottleneckLeftCost B B' m j := by
      rcases hm : m j with _ | k
      · rw [diagramBottleneckLeftCost_of_eq_none _ _ _ hm, dist_diagonalProj]
        dsimp only [B]
        rw [instabilityDiagramBase_apply_eq]
        have hsucc := filtrationNode_succ τMax N j.val
        have hsub : ((filtrationNode τMax N (j.val + 1) - ε / 2) -
            (filtrationNode τMax N j.val + filtrationStep τMax N / 4)) =
            3 * filtrationStep τMax N / 4 - ε / 2 := by linarith
        dsimp only; rw [hsub, abs_of_pos (by linarith)]; linarith
      · rw [diagramBottleneckLeftCost_of_eq_some _ _ _ hm]
        by_cases hkj : k = j
        · subst hkj; exact hdist_jj.ge
        · dsimp only [B, B']
          rw [Prod.dist_eq, instabilityDiagramBase_apply_eq,
            instabilityDiagramPerturbed_apply_ne _ _ _ _ hkj,
            instabilityDiagramBase_apply_ne _ _ _ _ hkj, Real.dist_eq]
          refine le_trans ?_ (le_max_left _ _)
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hkj) with hlt | hgt
          · have hmono := filtrationNode_mono hτ.le N (Nat.succ_le_of_lt hlt)
            have hsucc := filtrationNode_succ τMax N k.val
            rw [abs_of_pos (by linarith)]; linarith
          · have hmono := filtrationNode_mono hτ.le N (Nat.succ_le_of_lt hgt)
            have hsucc := filtrationNode_succ τMax N j.val
            rw [abs_of_neg (by linarith)]; linarith
    refine le_add_of_le_of_nonneg ?_ (Finset.sum_nonneg fun k _ ↦ by
      cases m.symm k <;> [exact dist_nonneg; exact le_rfl])
    exact (Finset.single_le_sum (fun k _ ↦ diagramBottleneckLeftCost_nonneg B B' m k)
      (Finset.mem_univ j)).trans' hL_ge

end InstabilityFamily

section MainInstabilityTheorems

/-- **Instability of the Betti sequence under $W_1$**: for any $\tau_{\max} > 0$ and $N \ge 2$,
there is no constant $C \ge 0$ such that
$\|\vec{v}(B) - \vec{v}(B')\|_\infty \le C \cdot W_1(B, B')$ for all finite off-diagonal
persistence diagrams $B, B' : \mathrm{Fin}\,N \to \mathbb{R} \times \mathbb{R}$. -/
theorem not_diagramBettiSequence_lipschitz_wasserstein {τMax : ℝ} (hτ : 0 < τMax) {N : ℕ}
    (hN : 2 ≤ N) :
    ¬ ∃ C : ℝ, 0 ≤ C ∧ ∀ (B B' : Fin N → ℝ × ℝ),
      (∀ k : Fin N, (B k).1 ≠ (B k).2) → (∀ k : Fin N, (B' k).1 ≠ (B' k).2) →
      seqLInfDist (diagramBettiSequence B τMax N) (diagramBettiSequence B' τMax N) ≤
        C * diagramWassersteinDist 1 B B' := by
  rintro ⟨C, hC0, hC⟩
  have hN0 : 0 < N := by omega
  let j : Fin N := ⟨0, hN0⟩
  have hj : j.val + 1 < N := by dsimp [j]; omega
  have hΔ : 0 < filtrationStep τMax N := filtrationStep_pos hτ hN0
  let ε : ℝ := min (filtrationStep τMax N / 5) (1 / (C + 1))
  have hε0 : 0 < ε := lt_min (by positivity) (by positivity)
  have hε_quarter : ε < filtrationStep τMax N / 4 :=
    (min_le_left _ _).trans_lt (by linarith)
  have hε1 : ε < filtrationStep τMax N := by linarith
  let B := instabilityDiagramBase τMax N j ε
  let B' := instabilityDiagramPerturbed τMax N j ε
  have hoffB : ∀ k : Fin N, (B k).1 ≠ (B k).2 := fun k ↦
    ((mem_diagramTriangleRegion_iff.mp
      (instabilityDiagramBase_mem_diagramTriangleRegion hτ j hε0 hε1 k)).2.1).ne
  have hoffB' : ∀ k : Fin N, (B' k).1 ≠ (B' k).2 := by
    intro k; by_cases hkj : k = j
    · subst k; dsimp [B']; rw [instabilityDiagramPerturbed_apply_eq]
      have hsucc := filtrationNode_succ τMax N j.val; dsimp only; linarith
    · dsimp [B']; rw [instabilityDiagramPerturbed_apply_ne _ _ _ _ hkj]; exact hoffB k
  have hbound := hC B B' hoffB hoffB'
  rw [seqLInfDist_instabilityDiagrams hτ hj hε0 hε1,
    diagramWassersteinDist_one_instabilityDiagrams hτ j hε0 hε_quarter] at hbound
  have hε_le : ε ≤ 1 / (C + 1) := min_le_right _ _
  have hmul : C * ε ≤ C * (1 / (C + 1)) := mul_le_mul_of_nonneg_left hε_le hC0
  have hlt1 : C * (1 / (C + 1)) < 1 := by
    rw [mul_one_div, div_lt_one (by linarith)]; linarith
  linarith

/-- **Quotient-level $W_1$-instability on `PlanarDiagramSpace`**: for any $\tau_{\max} > 0$ and
$N \ge 2$, there is no constant $C \ge 0$ bounding
$\|\vec{v}(X) - \vec{v}(Y)\|_\infty \le C \cdot W_1(X, Y)$ on `PlanarDiagramSpace`. -/
theorem not_planarDiagramBettiSequence_lipschitz_wasserstein {τMax : ℝ} (hτ : 0 < τMax) {N : ℕ}
    (hN : 2 ≤ N) :
    ¬ ∃ C : ℝ, 0 ≤ C ∧ ∀ X Y : PlanarDiagramSpace,
      seqLInfDist (planarDiagramBettiSequence X τMax N) (planarDiagramBettiSequence Y τMax N) ≤
        C * PlanarDiagramSpace.wassersteinDist 1 X Y := by
  rintro ⟨C, hC0, hC⟩
  refine not_diagramBettiSequence_lipschitz_wasserstein hτ hN ⟨C, hC0, fun B B' _ _ ↦ ?_⟩
  have h := hC (PlanarDiagramSpace.ofFamily B) (PlanarDiagramSpace.ofFamily B')
  rwa [planarDiagramBettiSequence_ofFamily, planarDiagramBettiSequence_ofFamily,
    PlanarDiagramSpace.wassersteinDist_ofFamily zero_lt_one] at h

/-- **$W_p$-instability of the Betti sequence for all $p \ge 1$**: for any $\tau_{\max} > 0$,
$N \ge 2$, and $p \ge 1$, no non-negative constant $C$ satisfies
$\|\vec{v}(B) - \vec{v}(B')\|_\infty \le C \cdot W_p(B, B')$. -/
theorem not_diagramBettiSequence_lipschitz_wasserstein_rpow {τMax : ℝ} (hτ : 0 < τMax) {N : ℕ}
    (hN : 2 ≤ N) {p : ℝ} (hp : 1 ≤ p) :
    ¬ ∃ C : ℝ, 0 ≤ C ∧ ∀ (B B' : Fin N → ℝ × ℝ),
      (∀ k : Fin N, (B k).1 ≠ (B k).2) → (∀ k : Fin N, (B' k).1 ≠ (B' k).2) →
      seqLInfDist (diagramBettiSequence B τMax N) (diagramBettiSequence B' τMax N) ≤
        C * diagramWassersteinDist p B B' := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  rintro ⟨C, hC0, hC⟩
  have hN0 : 0 < N := by omega
  let j : Fin N := ⟨0, hN0⟩
  have hj : j.val + 1 < N := by dsimp [j]; omega
  have hΔ : 0 < filtrationStep τMax N := filtrationStep_pos hτ hN0
  let ε : ℝ := min (filtrationStep τMax N / 4) (1 / (C + 1))
  have hε0 : 0 < ε := lt_min (by positivity) (by positivity)
  have hε_half : ε < filtrationStep τMax N / 2 :=
    (min_le_left _ _).trans_lt (by linarith)
  have hε1 : ε < filtrationStep τMax N := by linarith
  let B := instabilityDiagramBase τMax N j ε
  let B' := instabilityDiagramPerturbed τMax N j ε
  have hoffB : ∀ k : Fin N, (B k).1 ≠ (B k).2 := fun k ↦
    ((mem_diagramTriangleRegion_iff.mp
      (instabilityDiagramBase_mem_diagramTriangleRegion hτ j hε0 hε1 k)).2.1).ne
  have hoffB' : ∀ k : Fin N, (B' k).1 ≠ (B' k).2 := by
    intro k; by_cases hkj : k = j
    · subst k; dsimp [B']; rw [instabilityDiagramPerturbed_apply_eq]
      have hsucc := filtrationNode_succ τMax N j.val; dsimp only; linarith
    · dsimp [B']; rw [instabilityDiagramPerturbed_apply_ne _ _ _ _ hkj]; exact hoffB k
  have hwp_le : diagramWassersteinDist p B B' ≤ ε := by
    refine (diagramWassersteinDist_le_diagramBijectionWassersteinDist hp0 B B').trans ?_
    refine (diagramBijectionWassersteinDist_le_diagramBijectionWassersteinCost p B B'
      (Equiv.refl (Fin N))).trans ?_
    rw [diagramBijectionWassersteinCost_def,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
    have h_j : dist (B j) (B' ((Equiv.refl (Fin N)) j)) ^ p = ε ^ p := by
      rw [Equiv.refl_apply]
      dsimp only [B, B']
      rw [Prod.dist_eq, instabilityDiagramBase_apply_eq,
        instabilityDiagramPerturbed_apply_eq, Real.dist_eq, Real.dist_eq]
      have hx : |(filtrationNode τMax N j.val + filtrationStep τMax N / 4) -
          (filtrationNode τMax N j.val + filtrationStep τMax N / 4)| = 0 := by simp
      have hy : |(filtrationNode τMax N (j.val + 1) - ε / 2) -
          (filtrationNode τMax N (j.val + 1) + ε / 2)| = ε := by
        rw [show (filtrationNode τMax N (j.val + 1) - ε / 2) -
            (filtrationNode τMax N (j.val + 1) + ε / 2) = -ε by ring, abs_neg, abs_of_pos hε0]
      rw [hx, hy, max_eq_right hε0.le]
    have h_rest : (∑ k ∈ Finset.univ.erase j,
        dist (B k) (B' ((Equiv.refl (Fin N)) k)) ^ p) = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
        dsimp only [B, B']
        simp [instabilityDiagramPerturbed_apply_ne _ _ _ _ hkj, hp0.ne']
    rw [h_j, h_rest, add_zero, Real.rpow_rpow_inv hε0.le hp0.ne']
  have hbound := hC B B' hoffB hoffB'
  rw [seqLInfDist_instabilityDiagrams hτ hj hε0 hε1] at hbound
  have hε_le : ε ≤ 1 / (C + 1) := min_le_right _ _
  have hmul : C * diagramWassersteinDist p B B' ≤ C * (1 / (C + 1)) :=
    mul_le_mul_of_nonneg_left (hwp_le.trans hε_le) hC0
  have hlt1 : C * (1 / (C + 1)) < 1 := by
    rw [mul_one_div, div_lt_one (by linarith)]; linarith
  linarith

/-- **Bottleneck ($L^\infty$) instability of the Betti sequence**: for any $\tau_{\max} > 0$ and
$N \ge 2$, no non-negative constant $C$ satisfies
$\|\vec{v}(B) - \vec{v}(B')\|_\infty \le C \cdot d_\infty(B, B')$. -/
theorem not_diagramBettiSequence_lipschitz_bottleneck {τMax : ℝ} (hτ : 0 < τMax) {N : ℕ}
    (hN : 2 ≤ N) :
    ¬ ∃ C : ℝ, 0 ≤ C ∧ ∀ (B B' : Fin N → ℝ × ℝ),
      (∀ k : Fin N, (B k).1 ≠ (B k).2) → (∀ k : Fin N, (B' k).1 ≠ (B' k).2) →
      seqLInfDist (diagramBettiSequence B τMax N) (diagramBettiSequence B' τMax N) ≤
        C * diagramBottleneckDist B B' := by
  rintro ⟨C, hC0, hC⟩
  refine not_diagramBettiSequence_lipschitz_wasserstein hτ hN ⟨C, hC0, fun B B' hB hB' ↦ ?_⟩
  exact (hC B B' hB hB').trans (mul_le_mul_of_nonneg_left
    (diagramBottleneckDist_le_diagramWassersteinDist le_rfl B B') hC0)

end MainInstabilityTheorems

end Papers.arxiv_2109_09218
