module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pawan K. Mishra, Gautam K. Das,
   "Approximation Algorithms For The Euclidean Dispersion Problems", arXiv:2105.09217,
   https://arxiv.org/abs/2105.09217. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_09217.Framework

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Section 4.3: `2`-Factor Approximation for `1`-Dispersion in `ℝ²`

This module formalizes Section 4.3 (`main.tex:393–464`, `arXiv:2105.09217`):

- Lemma 4.11 (`\label{lemma1_1disp}`, `main.tex:400`): for `ρ = cost₁(S*) / 2`, every open disk of
  radius `ρ` contains at most `1` point of `S*`.
- Lemma 4.12 (`\label{lemma2_1disp}`, `main.tex:406`): no point of `ℝ²` is properly contained in
  the intersection of two optimal disks `Dₐ ∩ D_b`.
- Corollary 4.13 (`\label{cor11}`, `main.tex:415`): sharp repaired version (`|D'| ≤ 2`, and if
  `|D'| = 2` then `s` lies on the boundary of both disks) together with a concrete counterexample
  `cor11_literal_counterexample` to the literal statement omitting `|D'| = 2`.
- Corollary 4.14 (`\label{cor12}`, `main.tex:421`): at most `1` disk in `D*` properly contains `s`.
- Lemma 4.15 (`\label{lemma1displast}`, `main.tex:428`): for `|M| < k`, some optimal disk `Dⱼ ∈ D*`
  properly contains no point of `M` (and `pⱼ ∉ M`).
- Theorem 4.16 (`main.tex:435`): Algorithm 2 (`γ = 1`, `λ = 2`) produces a `2`-factor
  approximation for the `1`-dispersion problem in `ℝ²` in polynomial time.
-/

public section

namespace Papers.arxiv_2105_09217

section PlaneOneDispersion

/-- **Lemma 4.11** (`\label{lemma1_1disp}`, `main.tex:400`): for `ρ = cost₁(S*) / 2` (`2 ≤ k`) and
any point `s ∈ ℝ²`, the open disk `{q | dist s q < ρ}` contains at most `1` point of `S*`. -/
theorem lemma_oneDisp_openDisk_inter_opt_card_le_one
    {P Sstar : Finset (EuclideanSpace ℝ (Fin 2))} {k : ℕ} (hk : 2 ≤ k)
    (hopt : IsOptimalDispersion 1 P k Sstar) (s : EuclideanSpace ℝ (Fin 2)) :
    (openDiskPoints s (dispersionCost 1 Sstar / 2) Sstar).card ≤ 1 := by
  have hle : 2 * (dispersionCost 1 Sstar / 2) ≤ dispersionCost 1 Sstar := by linarith
  exact openDiskPoints_card_le_one_of_oneDisp (by rw [hopt.card_eq]; exact hk) hle

/-- **Lemma 4.12** (`\label{lemma2_1disp}`, `main.tex:406`): for any two distinct optimal points
`pₐ, p_b ∈ S*`, there does not exist `s ∈ ℝ²` properly contained in `Dₐ ∩ D_b`. -/
theorem lemma_oneDisp_no_point_in_two_openDisks
    {P Sstar : Finset (EuclideanSpace ℝ (Fin 2))} {k : ℕ} (hk : 2 ≤ k)
    (hopt : IsOptimalDispersion 1 P k Sstar)
    {pₐ p_b : EuclideanSpace ℝ (Fin 2)} (ha : pₐ ∈ Sstar) (hb : p_b ∈ Sstar) (hab : pₐ ≠ p_b) :
    ¬ ∃ s : EuclideanSpace ℝ (Fin 2),
      dist pₐ s < dispersionCost 1 Sstar / 2 ∧ dist p_b s < dispersionCost 1 Sstar / 2 := by
  rintro ⟨s, hsa, hsb⟩
  have hle1 := lemma_oneDisp_openDisk_inter_opt_card_le_one hk hopt s
  have hgt1 : 1 < (openDiskPoints s (dispersionCost 1 Sstar / 2) Sstar).card :=
    Finset.one_lt_card.mpr ⟨pₐ, mem_openDiskPoints.mpr ⟨ha, by rwa [dist_comm]⟩,
      p_b, mem_openDiskPoints.mpr ⟨hb, by rwa [dist_comm]⟩, hab⟩
  omega

/-- **Corollary 4.13 (sharp repair)** (`\label{cor11}`, `main.tex:415`): for `ρ = cost₁(S*) / 2`
(`2 ≤ k`) and any point `s ∈ ℝ²`, at most `2` closed disks centered at points of `S*` contain `s`,
and if `2` such disks contain `s` then `s` lies on the boundary of both. -/
theorem cor11_repaired
    {P Sstar : Finset (EuclideanSpace ℝ (Fin 2))} {k : ℕ} (hk : 2 ≤ k)
    (hopt : IsOptimalDispersion 1 P k Sstar) (s : EuclideanSpace ℝ (Fin 2)) :
    let ρ := dispersionCost 1 Sstar / 2
    (closedDiskPoints s ρ Sstar).card ≤ 2 ∧
      ((closedDiskPoints s ρ Sstar).card = 2 →
        ∀ q ∈ closedDiskPoints s ρ Sstar, dist q s = ρ) := by
  have hρ : 0 ≤ dispersionCost 1 Sstar / 2 :=
    div_nonneg (dispersionCost_nonneg 1 Sstar) (by norm_num)
  have hle : 2 * (dispersionCost 1 Sstar / 2) ≤ dispersionCost 1 Sstar := by linarith
  have ⟨hcard, hbd⟩ := closedDiskPoints_card_le_two_and_boundary_oneDisp (S := Sstar) (p := s)
    hρ (by rw [hopt.card_eq]; exact hk) hle
  exact ⟨hcard, fun h2 q hq ↦ by rw [dist_comm]; exact hbd h2 q hq⟩

private noncomputable def pt2One (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![x, y]

private theorem dist_pt2One (x₁ y₁ x₂ y₂ : ℝ) :
    dist (pt2One x₁ y₁) (pt2One x₂ y₂) = Real.sqrt ((x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2) := by
  rw [EuclideanSpace.dist_eq]
  simp [pt2One, Fin.sum_univ_two, Real.dist_eq]

private theorem pt2One_ne_of_fst {x₁ y₁ x₂ y₂ : ℝ} (h : x₁ ≠ x₂) :
    pt2One x₁ y₁ ≠ pt2One x₂ y₂ := by
  intro heq
  have h0 : (pt2One x₁ y₁) 0 = (pt2One x₂ y₂) 0 :=
    congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq
  exact h (by simpa [pt2One] using h0)

/-- **Counterexample to the literal statement of Corollary 4.13** (`\label{cor11}`, `main.tex:415`):
there exists a non-degenerate `3`-point set `P ⊂ ℝ²`, `k = 2`, optimal solution `S*`, and a point
`s ∈ P \ S*` contained in a closed disk `D_q` (`q ∈ S*`) of radius `ρ = cost₁(S*) / 2` such that
`s` does not lie on the boundary of `D_q` (`dist q s < ρ`). -/
theorem cor11_literal_counterexample :
    ∃ (P Sstar : Finset (EuclideanSpace ℝ (Fin 2))) (s q : EuclideanSpace ℝ (Fin 2)),
      P.card = 3 ∧ IsOptimalDispersion 1 P 2 Sstar ∧
      s ∈ P ∧ s ∉ Sstar ∧
      q ∈ closedDiskPoints s (dispersionCost 1 Sstar / 2) Sstar ∧
      dist q s ≠ dispersionCost 1 Sstar / 2 := by
  classical
  let p₀ := pt2One 0 0
  let p₁ := pt2One 4 0
  let p₂ := pt2One 1 0
  have h01 : p₀ ≠ p₁ := pt2One_ne_of_fst (by norm_num)
  have h02 : p₀ ≠ p₂ := pt2One_ne_of_fst (by norm_num)
  have h12 : p₁ ≠ p₂ := pt2One_ne_of_fst (by norm_num)
  have hd01 : dist p₀ p₁ = 4 := by
    rw [dist_pt2One]; norm_num
    rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hd02 : dist p₀ p₂ = 1 := by rw [dist_pt2One]; norm_num
  have hd12 : dist p₁ p₂ = 3 := by
    rw [dist_pt2One]; norm_num
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  let P : Finset (EuclideanSpace ℝ (Fin 2)) := {p₀, p₁, p₂}
  let Sstar : Finset (EuclideanSpace ℝ (Fin 2)) := {p₀, p₁}
  have hPcard : P.card = 3 := by simp [P, h01, h02, h12]
  have hScard : Sstar.card = 2 := Finset.card_pair h01
  have hcostS : dispersionCost 1 Sstar = 4 := by
    dsimp [Sstar]; rw [dispersionCost_one_pair h01, hd01]
  have hopt : IsOptimalDispersion 1 P 2 Sstar := by
    refine ⟨by intro x hx; simp [P, Sstar] at hx ⊢; tauto, hScard, fun T hTP hTcard ↦ ?_⟩
    rw [hcostS]
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hTcard
    rw [dispersionCost_one_pair hab]
    have haP : a ∈ P := hTP (by simp)
    have hbP : b ∈ P := hTP (by simp)
    simp only [P, Finset.mem_insert, Finset.mem_singleton] at haP hbP
    rcases haP with rfl | rfl | rfl <;> rcases hbP with rfl | rfl | rfl
    · exact absurd rfl hab
    · linarith
    · linarith
    · rw [dist_comm]; linarith
    · exact absurd rfl hab
    · linarith
    · rw [dist_comm]; linarith
    · rw [dist_comm]; linarith
    · exact absurd rfl hab
  refine ⟨P, Sstar, p₂, p₀, hPcard, hopt, by simp [P], by simp [Sstar, h02.symm, h12.symm], ?_, ?_⟩
  · exact mem_closedDiskPoints.mpr ⟨by simp [Sstar], by rw [dist_comm, hd02, hcostS]; norm_num⟩
  · rw [hd02, hcostS]; norm_num

/-- **Corollary 4.14** (`\label{cor12}`, `main.tex:421`): for any point `s ∈ ℝ²`, at most `1` disk
in `D*` properly contains `s`. -/
theorem cor12_oneDisp_openDisks_containing_card_le_one
    {P Sstar : Finset (EuclideanSpace ℝ (Fin 2))} {k : ℕ} (hk : 2 ≤ k)
    (hopt : IsOptimalDispersion 1 P k Sstar) (s : EuclideanSpace ℝ (Fin 2)) :
    (openDiskPoints s (dispersionCost 1 Sstar / 2) Sstar).card ≤ 1 :=
  lemma_oneDisp_openDisk_inter_opt_card_le_one hk hopt s

/-- **Lemma 4.15** (`\label{lemma1displast}`, `main.tex:428`, generalized by dropping the unused
cost hypothesis): for any `M ⊆ P` with `|M| < k`, there exists `pⱼ ∈ S*` (automatically outside
`M`) whose open disk of radius `cost₁(S*) / 2` contains no point of `M`. -/
theorem lemma_oneDisp_exists_opt_openDisk_disjoint
    {P Sstar M : Finset (EuclideanSpace ℝ (Fin 2))} {k : ℕ} (hk : 2 ≤ k)
    (hopt : IsOptimalDispersion 1 P k Sstar) (hcard : M.card < k) :
    ∃ q ∈ Sstar, q ∉ M ∧
      openDiskPoints q (dispersionCost 1 Sstar / 2) M = ∅ := by
  classical
  set ρ := dispersionCost 1 Sstar / 2
  have hpos : 0 < dispersionCost 1 Sstar :=
    dispersionCost_pos (by omega) (by rw [hopt.card_eq]; exact hk)
  have hρpos : 0 < ρ := div_pos hpos (by norm_num)
  have hcard' : M.card < Sstar.card := by rw [hopt.card_eq]; exact hcard
  have hres := exists_mem_card_filter_lt_of_bipartite (S := M) (Sstar := Sstar)
    (R := fun u v ↦ dist u v < ρ) (d := 1) (by omega) hcard'
    (fun u v ↦ by rw [dist_comm])
    (fun u _ ↦ by
      have heq : Sstar.filter (fun v ↦ dist u v < ρ) = openDiskPoints u ρ Sstar := by
        ext v; simp [mem_openDiskPoints]
      rw [heq]
      exact cor12_oneDisp_openDisks_containing_card_le_one hk hopt u)
  rcases hres with ⟨q, hqSstar, hlt⟩
  have heq : openDiskPoints q ρ M = M.filter (fun u ↦ dist q u < ρ) := by
    ext u; simp [mem_openDiskPoints]
  have hempty : openDiskPoints q ρ M = ∅ := by
    rw [heq]
    exact Finset.card_eq_zero.mp (by omega)
  have hqnotM : q ∉ M := by
    intro hqM
    have hmem : q ∈ openDiskPoints q ρ M := mem_openDiskPoints.mpr ⟨hqM, by simpa using hρpos⟩
    rw [hempty] at hmem
    exact Finset.notMem_empty q hmem
  exact ⟨q, hqSstar, hqnotM, hempty⟩

/-- **Theorem 4.16** (`main.tex:435`): Algorithm 2 (`dispersionAlgorithm` with `γ = 1` and
`λ = 2 = dispersionFactor 1 false`) produces a `2`-factor approximation for the Euclidean
`1`-dispersion problem in `ℝ²` in polynomial time. -/
theorem theorem_dispersionAlgorithm_one_plane_approx
    {P : List (EuclideanSpace ℝ (Fin 2))} (hnd : P.Nodup) {k : ℕ}
    (hk2 : 2 ≤ k)
    {Sstar : Finset (EuclideanSpace ℝ (Fin 2))}
    (hopt : IsOptimalDispersion 1 (listToFinset P) k Sstar) :
    let res := dispersionAlgorithm P k 1 (dispersionFactor 1 false)
    res.ret.1 ⊆ listToFinset P ∧ res.ret.1.card = k ∧
      0 < dispersionCost 1 res.ret.1 ∧
      dispersionCost 1 Sstar ≤ 2 * dispersionCost 1 res.ret.1 ∧
      res.time ≤ P.length.choose 2 * (6 + k * (P.length * (k ^ 2 + k + 4))) := by
  classical
  have hlam_eq : dispersionFactor 1 false = 2 := dispersionFactor_one_plane
  have hlam1 : (1 : ℝ) ≤ 2 := by norm_num
  obtain ⟨s₀, sᵣ, hsol⟩ :=
    exists_isOneSolutionPoint (S := Sstar) (by rw [hopt.card_eq]; exact hk2)
  let S₂ : Finset (EuclideanSpace ℝ (Fin 2)) := {s₀, sᵣ}
  have hS₂P : S₂ ⊆ listToFinset P := by
    intro x hx
    simp only [S₂, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hopt.subset hsol.mem_s₀
    · exact hopt.subset hsol.mem_sᵣ
  have hS₂card : S₂.card = 2 := Finset.card_pair hsol.sᵣ_ne_s₀.symm
  have hS₂cost : dispersionCost 1 S₂ = dispersionCost 1 Sstar := hsol.dispersionCost_pair
  have hS₂pos : 0 < dispersionCost 1 S₂ := dispersionCost_pos (by omega) (by rw [hS₂card])
  set ρ := dispersionCost 1 S₂ / 2
  have hρ_eq : ρ = dispersionCost 1 Sstar / 2 := by dsimp [ρ]; rw [hS₂cost]
  have hInv₀ : ρ ≤ dispersionCost 1 S₂ := div_le_self (dispersionCost_nonneg 1 S₂) hlam1
  obtain ⟨Sk, hSk, _⟩ := dispersionInnerLoopM_isSome_of_invariant
    (P := P) (γ := 1) (ρ := ρ) (Inv := fun S ↦ ρ ≤ dispersionCost 1 S) (k - 2) hS₂P hInv₀
    (fun S hIS _ hlo hhi ↦ by
      have hSk_lt : S.card < k := by rw [hS₂card] at hhi; omega
      obtain ⟨q, hqSstar, hqnotS, hempty⟩ :=
        lemma_oneDisp_exists_opt_openDisk_disjoint hk2 hopt hSk_lt
      have hqP : q ∈ P := mem_listToFinset.mp (hopt.subset hqSstar)
      have hfeas : ρ ≤ dispersionCost 1 (insert q S) := by
        rw [hρ_eq] at hIS ⊢
        exact dispersionCost_one_insert_ge_of_openDiskPoints_empty
          (by rw [hS₂card] at hlo; exact hlo) hIS hqnotS hempty
      exact ⟨⟨q, hqP, hqnotS, hfeas⟩, fun _ _ _ hpfeas _ ↦ hpfeas⟩)
  have hsucc : (dispersionInnerLoopM P 1 ρ (k - 2) S₂).ret.isSome := by rw [hSk]; rfl
  have hspec := dispersionAlgorithm_spec hnd hk2 hlam1 hS₂P hS₂card hS₂pos hsucc
  have htime := dispersionAlgorithm_time_le (lam := 2) hnd hk2
  rw [hlam_eq]
  refine ⟨hspec.1, hspec.2.1, dispersionCost_pos (by omega) (by rw [hspec.2.1]; exact hk2), ?_, ?_⟩
  · have hge : dispersionCost 1 Sstar / 2 ≤
        dispersionCost 1 (dispersionAlgorithm P k 1 2).ret.1 := by
      rw [← hS₂cost]
      exact hspec.2.2.1.trans hspec.2.2.2
    linarith
  · simpa using htime

/-- Joint non-vacuity witness for `theorem_dispersionAlgorithm_one_plane_approx` on a concrete
non-degenerate `3`-point configuration in `ℝ²` with `k = 2`. -/
theorem witness_one_plane_nonvacuous :
    ∃ (P : List (EuclideanSpace ℝ (Fin 2))) (k : ℕ)
      (Sstar : Finset (EuclideanSpace ℝ (Fin 2))),
      P.Nodup ∧ 2 ≤ k ∧ k ≤ P.length ∧
      IsOptimalDispersion 1 (listToFinset P) k Sstar ∧
      0 < dispersionCost 1 Sstar := by
  let p₀ := pt2One 0 0
  let p₁ := pt2One 4 0
  let p₂ := pt2One 1 3
  have h01 : p₀ ≠ p₁ := pt2One_ne_of_fst (by norm_num)
  have h02 : p₀ ≠ p₂ := pt2One_ne_of_fst (by norm_num)
  have h12 : p₁ ≠ p₂ := pt2One_ne_of_fst (by norm_num)
  let P : List (EuclideanSpace ℝ (Fin 2)) := [p₀, p₁, p₂]
  have hnd : P.Nodup := by simp [P, h01, h02, h12]
  have hlen : 2 ≤ (listToFinset P).card := by rw [card_listToFinset_of_nodup hnd]; simp [P]
  obtain ⟨Sstar, hopt⟩ := exists_isOptimalDispersion (γ := 1) hlen
  exact ⟨P, 2, Sstar, hnd, le_rfl, by simp [P], hopt,
    dispersionCost_pos (by omega) (by rw [hopt.card_eq])⟩

end PlaneOneDispersion

end Papers.arxiv_2105_09217
