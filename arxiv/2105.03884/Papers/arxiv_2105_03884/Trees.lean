module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruiling Zheng and Xian'an Jin,
   "Arithmetic-Geometric Spectral Radius of Trees and Unicyclic Graphs", arXiv:2105.03884 (v1),
   https://arxiv.org/abs/2105.03884. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_03884.Defs

import PaperLib.Combinatorics.Caterpillar.Basic
import PaperLib.Combinatorics.SimpleGraph.PendantPruning
import PaperLib.Combinatorics.SpectralGraph.SpectralRadius
import PaperLib.Combinatorics.WeightedSpectrum.Graphs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Papers.arxiv_2105_03884.Lemmas
import TauCeti.Combinatorics.SimpleGraph.PathGraph

/-!
# Arithmetic-Geometric Spectral Radius of Trees

This module formalizes Section 3 (Theorem 3.1) of Ruiling Zheng and Xian'an Jin,
*Arithmetic-Geometric Spectral Radius of Trees and Unicyclic Graphs* (`arXiv:2105.03884v1`).

For any tree $T$ of order $n \ge 2$, we establish:
1. **Upper bound & star equality**: $\rho_{ag}(T) \le \rho_{ag}(S_n) = \frac{n}{2}$, with
   equality if and only if $T \cong S_n$.
2. **Path lower bound & strictness for $n \ge 3$**:
   $2 \cos \frac{\pi}{n + 1} \le \rho_{ag}(P_n)$ for all $n \ge 2$ (with equality at $n = 2$,
   where $\rho_{ag}(P_2) = 1 = 2 \cos \frac{\pi}{3}$), and
   $2 \cos \frac{\pi}{n + 1} < \rho_{ag}(P_n)$ for all $n \ge 3$.
3. **Strict upper bound on paths**: $\rho_{ag}(P_n) < 2$ for all $n \ge 2$.
4. **Lower bound on non-path trees & path equality**: $2 \le \rho_{ag}(T)$ whenever
   $T \not\cong P_n$, hence $\rho_{ag}(P_n) \le \rho_{ag}(T)$ for every tree $T$ of order
   $n \ge 2$, with equality if and only if $T \cong P_n$.
5. **Intended-domain non-vacuity witness on `Fin 5`**: a concrete tree $T_2$ on `Fin 5`
   ($T_2 \not\cong P_5$, $T_2 \not\cong S_5$) satisfying
   $2 \cos \frac{\pi}{6} < \rho_{ag}(P_5) < 2 \le \rho_{ag}(T_2) < \rho_{ag}(S_5) = \frac{5}{2}$.

## Main declarations

- **Upper bound (`Papers.arxiv_2105_03884`)**:
  `agSpectralRadius_le_half_of_isTree`,
  `agSpectralRadius_eq_half_iff_iso_starGraph_of_isTree`.
- **Path bounds & $n = 2$ sharpness**:
  `two_mul_cos_le_agSpectralRadius_pathGraph`,
  `agSpectralRadius_pathGraph_two_eq_two_mul_cos`,
  `two_mul_cos_lt_agSpectralRadius_pathGraph`,
  `agSpectralRadius_pathGraph_lt_two`.
- **Non-path lower bound & combined tree bounds**:
  `two_le_agSpectralRadius_of_isTree_of_not_iso_pathGraph`,
  `agSpectralRadius_pathGraph_le_of_isTree`,
  `agSpectralRadius_eq_pathGraph_iff_iso_of_isTree`,
  `agSpectralRadius_bounds_of_isTree`,
  `exists_isTree_strict_agSpectralRadius_bounds_fin_five`.

## Source correspondence

Corresponds to Section 3
(`Arithmetic-Geometric_Spectral_Radius_of_Trees_and_Unicyclic_Graphs.tex`, lines 270–610)
of `arXiv:2105.03884v1`:
- Theorem 3.1: `agSpectralRadius_le_half_of_isTree`,
  `agSpectralRadius_eq_half_iff_iso_starGraph_of_isTree`,
  `two_mul_cos_le_agSpectralRadius_pathGraph`,
  `two_mul_cos_lt_agSpectralRadius_pathGraph`,
  `agSpectralRadius_pathGraph_lt_two`,
  `two_le_agSpectralRadius_of_isTree_of_not_iso_pathGraph`,
  `agSpectralRadius_pathGraph_le_of_isTree`,
  `agSpectralRadius_eq_pathGraph_iff_iso_of_isTree`,
  `agSpectralRadius_bounds_of_isTree`.

## Formalization Notes

In `arXiv:2105.03884v1`, Section 3, Theorem 3.1 (lines 273–276 and line 293) states strict
inequality $2\cos\frac{\pi}{n+1} < \rho_{ag}(P_n)$ for all $n \ge 2$ (whereas Abstract line 84
and Introduction line 183 state $2\cos\frac{\pi}{n+1} \le \rho_{ag}(P_n)$). For $n = 2$,
$P_2 \cong K_2$ is $1$-regular and satisfies $\rho_{ag}(P_2) = 1 = 2\cos\frac{\pi}{3}$
(`agSpectralRadius_pathGraph_two_eq_two_mul_cos`), whereas strict inequality holds for all
$n \ge 3$ (`two_mul_cos_lt_agSpectralRadius_pathGraph`). See `README.md#formalization-notes`.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2105_03884

open SimpleGraph Matrix

/-! ### 1. Upper Bound and Star Equality for Trees -/

section TreeUpperBound

private lemma zhengTianCuiBound_tree_eq_half {n : ℕ} (hn : 2 ≤ n) :
    zhengTianCuiBound n (n - 1) = (n : ℝ) / 2 := by
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hs_pos : 0 < Real.sqrt ((n : ℝ) - 1) := Real.sqrt_pos.mpr hn1
  rw [zhengTianCuiBound_def]
  have hrad : 2 * ((n - 1 : ℕ) : ℝ) - (n : ℝ) + 1 = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    ring
  rw [hrad]
  field_simp [hs_pos.ne']
  have hsq : Real.sqrt ((n : ℝ) - 1) ^ 2 = (n : ℝ) - 1 := Real.sq_sqrt hn1.le
  linarith

/-- For every finite tree `T` of order `n ≥ 2`, `agSpectralRadius T ≤ n / 2`. -/
theorem agSpectralRadius_le_half_of_isTree {V : Type*} [Fintype V] {T : SimpleGraph V}
    [DecidableRel T.Adj] (hT : T.IsTree) (hn : 2 ≤ Fintype.card V) :
    agSpectralRadius T ≤ (Fintype.card V : ℝ) / 2 := by
  have hle := connected_agSpectralRadius_le_zhengTianCui hT.connected hn
  have hcard : T.edgeFinset.card = Fintype.card V - 1 := by
    have := hT.card_edgeFinset
    omega
  rwa [hcard, zhengTianCuiBound_tree_eq_half hn] at hle

/-- For a finite tree `T` of order `n ≥ 2`, `agSpectralRadius T = n / 2` holds if and only if
`T` is isomorphic to `starGraph (0 : Fin n)`. -/
theorem agSpectralRadius_eq_half_iff_iso_starGraph_of_isTree {V : Type*} [Fintype V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) (hn : 2 ≤ Fintype.card V) :
    agSpectralRadius T = (Fintype.card V : ℝ) / 2 ↔
      Nonempty (T ≃g starGraph (⟨0, by omega⟩ : Fin (Fintype.card V))) := by
  have hiff := connected_agSpectralRadius_eq_zhengTianCui_iff_iso_starGraph hT.connected hn
  have hcard : T.edgeFinset.card = Fintype.card V - 1 := by
    have := hT.card_edgeFinset
    omega
  rwa [hcard, zhengTianCuiBound_tree_eq_half hn] at hiff

end TreeUpperBound

/-! ### 2. Spectral Radius Bounds for Path Graphs $P_n$ -/

section PathBounds

/-- For every `n ≥ 2`, `2 * cos (π / (n + 1)) ≤ agSpectralRadius (pathGraph n)`. -/
theorem two_mul_cos_le_agSpectralRadius_pathGraph {n : ℕ} (hn : 2 ≤ n) :
    2 * Real.cos (Real.pi / ((n : ℝ) + 1)) ≤ agSpectralRadius (pathGraph n) := by
  rw [← adjSpectralRadius_pathGraph (by omega : n ≠ 0)]
  exact adjSpectralRadius_le_agSpectralRadius (pathGraph n)

/-- At `n = 2`, equality holds in the cosine lower bound:
`agSpectralRadius (pathGraph 2) = 2 * cos (π / 3) = 1`. -/
theorem agSpectralRadius_pathGraph_two_eq_two_mul_cos :
    agSpectralRadius (pathGraph 2) = 2 * Real.cos (Real.pi / ((2 : ℝ) + 1)) ∧
      agSpectralRadius (pathGraph 2) = 1 := by
  have hreg : (pathGraph 2).IsRegularOfDegree 1 := by
    intro v
    fin_cases v <;> decide
  have h1 : agSpectralRadius (pathGraph 2) = (pathGraph 2).adjSpectralRadius :=
    agSpectralRadius_eq_adjSpectralRadius_of_isRegularOfDegree le_rfl hreg
  have h2 : (pathGraph 2).adjSpectralRadius = 2 * Real.cos (Real.pi / ((2 : ℝ) + 1)) :=
    adjSpectralRadius_pathGraph (by omega)
  have hcos : 2 * Real.cos (Real.pi / ((2 : ℝ) + 1)) = 1 := by
    rw [show (2 : ℝ) + 1 = 3 by norm_num, Real.cos_pi_div_three]
    ring
  exact ⟨h1.trans h2, (h1.trans h2).trans hcos⟩

private lemma degree_pathGraph_zero {n : ℕ} (hn : 2 ≤ n) :
    (pathGraph n).degree ⟨0, by omega⟩ = 1 := by
  rw [← card_neighborFinset_eq_degree]
  have hnbr : (pathGraph n).neighborFinset ⟨0, by omega⟩ = {⟨1, by omega⟩} := by
    ext v
    simp only [mem_neighborFinset, pathGraph_adj, Finset.mem_singleton, Fin.ext_iff]
    omega
  rw [hnbr, Finset.card_singleton]

private lemma degree_pathGraph_last {n : ℕ} (hn : 2 ≤ n) :
    (pathGraph n).degree ⟨n - 1, by omega⟩ = 1 := by
  rw [← card_neighborFinset_eq_degree]
  have hnbr : (pathGraph n).neighborFinset ⟨n - 1, by omega⟩ = {⟨n - 2, by omega⟩} := by
    ext v
    simp only [mem_neighborFinset, pathGraph_adj, Finset.mem_singleton, Fin.ext_iff]
    omega
  rw [hnbr, Finset.card_singleton]

private lemma degree_pathGraph_interior {n : ℕ} {i : Fin n} (hi0 : 1 ≤ i.val)
    (hi1 : i.val + 1 < n) :
    (pathGraph n).degree i = 2 := by
  rw [← card_neighborFinset_eq_degree]
  have hnbr : (pathGraph n).neighborFinset i =
      {⟨i.val - 1, by omega⟩, ⟨i.val + 1, by omega⟩} := by
    ext v
    simp only [mem_neighborFinset, pathGraph_adj, Finset.mem_insert, Finset.mem_singleton,
      Fin.ext_iff]
    omega
  rw [hnbr, Finset.card_pair (by simp [Fin.ext_iff])]

/-- For every `n ≥ 3`, strict inequality `2 * cos (π / (n + 1)) < agSpectralRadius (pathGraph n)`
holds. -/
theorem two_mul_cos_lt_agSpectralRadius_pathGraph {n : ℕ} (hn : 3 ≤ n) :
    2 * Real.cos (Real.pi / ((n : ℝ) + 1)) < agSpectralRadius (pathGraph n) := by
  rw [← adjSpectralRadius_pathGraph (by omega : n ≠ 0)]
  have hconn : (pathGraph n).Connected := connected_pathGraph.mpr (by omega)
  obtain ⟨v, hv_pos, hv1, heig⟩ := hconn.exists_pos_unit_eigenvector_adjSpectralRadius
  let v0 : Fin n := ⟨0, by omega⟩
  let v1 : Fin n := ⟨1, by omega⟩
  have hadj01 : (pathGraph n).Adj v0 v1 := by simp [pathGraph_adj, v0, v1]
  have hd0 : ((pathGraph n).degree v0 : ℝ) = 1 := by
    rw [degree_pathGraph_zero (by omega), Nat.cast_one]
  have hd1 : ((pathGraph n).degree v1 : ℝ) = 2 := by
    rw [degree_pathGraph_interior (by dsimp [v1]; omega) (by dsimp [v1]; omega)]
    norm_num
  have hgt01 :
      v v0 * ((pathGraph n).adjMatrix ℝ v0 v1 * v v1) <
        v v0 * (agMatrix (pathGraph n) v0 v1 * v v1) := by
    refine mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right ?_ (hv_pos v1)) (hv_pos v0)
    simp only [adjMatrix_apply, agMatrix_apply, hadj01, ↓reduceIte, hd0, hd1, agWeight_def]
    have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    norm_num
    rw [one_lt_div (by positivity)]
    nlinarith
  have hray_adj : (pathGraph n).adjSpectralRadius = v ⬝ᵥ ((pathGraph n).adjMatrix ℝ *ᵥ v) := by
    rw [heig, dotProduct_smul, smul_eq_mul, hv1, mul_one]
  have hstrict :
      v ⬝ᵥ ((pathGraph n).adjMatrix ℝ *ᵥ v) < v ⬝ᵥ (agMatrix (pathGraph n) *ᵥ v) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨v0, Finset.mem_univ v0, ?_⟩
    · exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (adjMatrix_le_agMatrix (pathGraph n) i j) (hv_pos j).le)
        (hv_pos i).le
    · exact Finset.sum_lt_sum
        (fun j _ ↦ mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (adjMatrix_le_agMatrix (pathGraph n) v0 j) (hv_pos j).le)
          (hv_pos v0).le)
        ⟨v1, Finset.mem_univ v1, hgt01⟩
  have hup := agSpectralRadius_dotProduct_mulVec_le (pathGraph n) v
  rw [hv1, mul_one] at hup
  linarith

/-- For every `n ≥ 2`, the path graph `pathGraph n` satisfies
`agSpectralRadius (pathGraph n) < 2`. -/
theorem agSpectralRadius_pathGraph_lt_two {n : ℕ} (hn : 2 ≤ n) :
    agSpectralRadius (pathGraph n) < 2 := by
  by_cases hn2 : n = 2
  · subst hn2
    linarith [agSpectralRadius_pathGraph_two_eq_two_mul_cos.2]
  · have hn3 : 3 ≤ n := by omega
    have hconn : (pathGraph n).Connected := connected_pathGraph.mpr (by omega)
    obtain ⟨u, hu_pos, -, hu_eig⟩ := connected_exists_pos_unit_eigenvector_agSpectralRadius hconn
    let x : Fin n → ℝ := fun i ↦ if i.val = 0 ∨ i.val = n - 1 then (11 / 20 : ℝ) else 1
    have hx_pos : ∀ i : Fin n, 0 < x i := fun i ↦ by
      dsimp only [x]
      split_ifs <;> norm_num
    have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hw12_eq : agWeight 1 2 = 3 / (2 * Real.sqrt 2) := by
      rw [agWeight_def]
      norm_num
    have hw12_lt1 : agWeight 1 2 < 22 / 20 := by
      rw [hw12_eq, div_lt_iff₀ (by positivity)]
      nlinarith
    have hw12_lt2 : agWeight 1 2 * (11 / 20) < 1 := by
      rw [hw12_eq, div_mul_eq_mul_div, div_lt_one (by positivity)]
      nlinarith
    have hd0 : ((pathGraph n).degree ⟨0, by omega⟩ : ℝ) = 1 := by
      rw [degree_pathGraph_zero (by omega), Nat.cast_one]
    have hdn : ((pathGraph n).degree ⟨n - 1, by omega⟩ : ℝ) = 1 := by
      rw [degree_pathGraph_last (by omega), Nat.cast_one]
    have hrow0_lt : (agMatrix (pathGraph n) *ᵥ x) ⟨0, by omega⟩ < 2 * x ⟨0, by omega⟩ := by
      rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single ⟨1, by omega⟩]
      · have hadj : (pathGraph n).Adj ⟨0, by omega⟩ ⟨1, by omega⟩ := by simp [pathGraph_adj]
        have hd1 : ((pathGraph n).degree ⟨1, by omega⟩ : ℝ) = 2 := by
          rw [degree_pathGraph_interior (by dsimp; omega) (by dsimp; omega)]
          norm_num
        have hx1 : x ⟨1, by omega⟩ = 1 := by simp [x]; omega
        have hx0 : x ⟨0, by omega⟩ = 11 / 20 := by simp [x]
        simp only [agMatrix_apply, hadj, ↓reduceIte, hd0, hd1, hx1, hx0, mul_one]
        linarith
      · intro j _ hj1
        have hnadj : ¬ (pathGraph n).Adj ⟨0, by omega⟩ j := by
          have hj1' : j.val ≠ 1 := fun h ↦ hj1 (Fin.ext h)
          simp only [pathGraph_adj]
          dsimp
          omega
        simp [agMatrix_apply, hnadj]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hrow_le : ∀ i : Fin n, (agMatrix (pathGraph n) *ᵥ x) i ≤ 2 * x i := fun i ↦ by
      by_cases hi0 : i.val = 0
      · rw [show i = ⟨0, by omega⟩ from Fin.ext hi0]
        exact hrow0_lt.le
      · rw [Matrix.mulVec, dotProduct]
        by_cases hin : i.val = n - 1
        · have hi_eq : i = ⟨n - 1, by omega⟩ := Fin.ext hin
          rw [hi_eq, Finset.sum_eq_single ⟨n - 2, by omega⟩]
          · have hadj : (pathGraph n).Adj ⟨n - 1, by omega⟩ ⟨n - 2, by omega⟩ := by
              simp only [pathGraph_adj]
              omega
            have hdn2 : ((pathGraph n).degree ⟨n - 2, by omega⟩ : ℝ) = 2 := by
              rw [degree_pathGraph_interior (by dsimp; omega) (by dsimp; omega)]
              norm_num
            have hxn2 : x ⟨n - 2, by omega⟩ = 1 := by simp [x]; omega
            have hxn1 : x ⟨n - 1, by omega⟩ = 11 / 20 := by simp [x]
            simp only [agMatrix_apply, hadj, ↓reduceIte, hdn, hdn2, hxn2, hxn1, mul_one]
            linarith
          · intro j _ hjn2
            have hnadj : ¬ (pathGraph n).Adj ⟨n - 1, by omega⟩ j := by
              have hjn2' : j.val ≠ n - 2 := fun h ↦ hjn2 (Fin.ext h)
              simp only [pathGraph_adj]
              omega
            simp [agMatrix_apply, hnadj]
          · intro h; exact absurd (Finset.mem_univ _) h
        · have hi_int : 1 ≤ i.val ∧ i.val + 1 < n := ⟨by omega, by omega⟩
          let il : Fin n := ⟨i.val - 1, by omega⟩
          let ir : Fin n := ⟨i.val + 1, by omega⟩
          have hil_ne : il ≠ ir := by simp [il, ir, Fin.ext_iff]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ il),
            ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hil_ne.symm, Finset.mem_univ ir⟩)]
          have hrest : ∑ j ∈ (Finset.univ.erase il).erase ir,
              agMatrix (pathGraph n) i j * x j = 0 :=
            Finset.sum_eq_zero fun j hj ↦ by
              have hjr : j.val ≠ i.val + 1 := fun h ↦ (Finset.mem_erase.mp hj).1 (Fin.ext h)
              have hjl : j.val ≠ i.val - 1 := fun h ↦
                (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1 (Fin.ext h)
              have hnadj : ¬ (pathGraph n).Adj i j := by
                simp only [pathGraph_adj]
                omega
              simp [agMatrix_apply, hnadj]
          have hdi : ((pathGraph n).degree i : ℝ) = 2 := by
            rw [degree_pathGraph_interior hi_int.1 hi_int.2]
            norm_num
          have hadj_term : ∀ k : Fin n, (pathGraph n).Adj i k →
              agMatrix (pathGraph n) i k * x k ≤ 1 := fun k hik ↦ by
            by_cases hk0 : k.val = 0
            · have hk_eq : k = ⟨0, by omega⟩ := Fin.ext hk0
              have hadj0 : (pathGraph n).Adj i ⟨0, by omega⟩ := hk_eq ▸ hik
              have hx0 : x ⟨0, by omega⟩ = 11 / 20 := by simp [x]
              rw [hk_eq]
              simp only [agMatrix_apply, hadj0, ↓reduceIte, hdi, hd0, agWeight_comm, hx0]
              exact hw12_lt2.le
            · by_cases hkn : k.val = n - 1
              · have hk_eq : k = ⟨n - 1, by omega⟩ := Fin.ext hkn
                have hadjn : (pathGraph n).Adj i ⟨n - 1, by omega⟩ := hk_eq ▸ hik
                have hxn1 : x ⟨n - 1, by omega⟩ = 11 / 20 := by simp [x]
                rw [hk_eq]
                simp only [agMatrix_apply, hadjn, ↓reduceIte, hdi, hdn, agWeight_comm, hxn1]
                exact hw12_lt2.le
              · have hdk : ((pathGraph n).degree k : ℝ) = 2 := by
                  have := k.isLt
                  rw [degree_pathGraph_interior (by omega) (by omega)]
                  norm_num
                have hxk : x k = 1 := by simp [x, hk0, hkn]
                simp only [agMatrix_apply, hik, ↓reduceIte, hdi, hdk,
                  agWeight_self (by norm_num : (0 : ℝ) < 2), hxk]
                norm_num
          have hadj_l : (pathGraph n).Adj i il := by simp only [pathGraph_adj, il]; omega
          have hadj_r : (pathGraph n).Adj i ir := by simp [pathGraph_adj, ir]
          have hxi : x i = 1 := by simp [x, hi0, hin]
          rw [hrest, add_zero, hxi]
          linarith [hadj_term il hadj_l, hadj_term ir hadj_r]
    have hsym : u ⬝ᵥ (agMatrix (pathGraph n) *ᵥ x) =
        agSpectralRadius (pathGraph n) * (u ⬝ᵥ x) := by
      rw [(isSymm_agMatrix (pathGraph n)).dotProduct_mulVec_comm, hu_eig, dotProduct_smul,
        smul_eq_mul, dotProduct_comm]
    have hdot_lt : u ⬝ᵥ (agMatrix (pathGraph n) *ᵥ x) < 2 * (u ⬝ᵥ x) := by
      simp only [dotProduct, Finset.mul_sum]
      refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨⟨0, by omega⟩, Finset.mem_univ _, ?_⟩
      · have := mul_le_mul_of_nonneg_left (hrow_le i) (hu_pos i).le
        linarith
      · have := mul_lt_mul_of_pos_left hrow0_lt (hu_pos ⟨0, by omega⟩)
        linarith
    have hux_pos : 0 < u ⬝ᵥ x :=
      Finset.sum_pos (fun i _ ↦ mul_pos (hu_pos i) (hx_pos i)) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    rw [hsym] at hdot_lt
    exact lt_of_mul_lt_mul_right hdot_lt hux_pos.le

end PathBounds

/-! ### 3. Non-Path Tree Lower Bound ($2 \le \rho_{ag}(T)$) and Theorem 3.1 -/

section NonPathTrees

private lemma two_le_agSpectralRadius_of_submatrix_bound {V κ : Type*} [Fintype V] [Fintype κ]
    {T : SimpleGraph V} [DecidableRel T.Adj] (f : κ → V) (hf : Function.Injective f)
    {M : Matrix κ κ ℝ} (hM_nn : ∀ a b, 0 ≤ M a b)
    (hM_le : ∀ a b, M a b ≤ agMatrix T (f a) (f b))
    {x : κ → ℝ} (hx_nn : ∀ a, 0 ≤ x a) (hx_ne : x ≠ 0) (hMx : (2 : ℝ) • x ≤ M *ᵥ x) :
    2 ≤ agSpectralRadius T := by
  have h2_le_M : 2 ≤ M.realSpectralRadius :=
    le_realSpectralRadius_of_nonneg_smul_le_mulVec hM_nn hx_nn hx_ne hMx
  have hM_le_sub : M.realSpectralRadius ≤ ((agMatrix T).submatrix f f).realSpectralRadius :=
    realSpectralRadius_mono_of_nonneg hM_nn fun a b ↦ hM_le a b
  have hsub_le_T : ((agMatrix T).submatrix f f).realSpectralRadius ≤ agSpectralRadius T :=
    realSpectralRadius_submatrix_le_of_nonneg (agMatrix_nonneg T) hf
  linarith

private lemma not_adj_of_adj_of_adj_of_isAcyclic {V : Type*} {T : SimpleGraph V}
    (hacyc : T.IsAcyclic) {a b c : V} (hab : T.Adj a b) (hbc : T.Adj b c) :
    ¬ T.Adj a c := by
  classical
  intro hac
  refine hacyc.cliqueFree_three ({a, b, c} : Finset V) ?_
  rw [is3Clique_triple_iff]
  exact ⟨hab, hac, hbc⟩

private lemma ne_of_four_edges_of_isAcyclic {V : Type*} {T : SimpleGraph V}
    (hacyc : T.IsAcyclic) {a b c d e : V} (hab : T.Adj a b) (hbc : T.Adj b c)
    (hcd : T.Adj c d) (hde : T.Adj d e) (hac : a ≠ c) (hbd : b ≠ d) :
    a ≠ e := by
  intro hae
  subst hae
  let p : T.Path a c := ⟨Walk.cons hab (Walk.cons hbc .nil), by
    rw [Walk.isPath_def]
    simp [T.ne_of_adj hab, T.ne_of_adj hbc, hac]⟩
  let q : T.Path a c := ⟨Walk.cons hde.symm (Walk.cons hcd.symm .nil), by
    rw [Walk.isPath_def]
    simp [T.ne_of_adj hde.symm, T.ne_of_adj hcd.symm, hac]⟩
  have hsup : p.1.support = q.1.support :=
    congrArg (fun x : T.Path a c ↦ x.1.support)
      (@Subsingleton.elim _ (hacyc.subsingleton_path a c) p q)
  change [a, b, c] = [a, d, c] at hsup
  exact hbd (List.cons.inj (List.cons.inj hsup).2).1

/-- If a finite tree `T` has two adjacent vertices `p, q` with `3 ≤ T.degree p` and
`3 ≤ T.degree q`, then `2 ≤ agSpectralRadius T` via an embedded double star
$DT(\deg(p) - 1, \deg(q) - 1)$. -/
private lemma two_le_agSpectralRadius_of_adj_three_le_degree {V : Type*} [Fintype V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) {p q : V} (hpq : T.Adj p q)
    (hp3 : 3 ≤ T.degree p) (hq3 : 3 ≤ T.degree q) :
    2 ≤ agSpectralRadius T := by
  classical
  set a : ℕ := T.degree p - 1
  set b : ℕ := T.degree q - 1
  have ha2 : 2 ≤ a := by omega
  have hb2 : 2 ≤ b := by omega
  let Sp : Finset V := (T.neighborFinset p).erase q
  let Sq : Finset V := (T.neighborFinset q).erase p
  have hcard_Sp : Sp.card = a := by
    rw [Finset.card_erase_of_mem ((T.mem_neighborFinset p q).mpr hpq),
      card_neighborFinset_eq_degree]
  have hcard_Sq : Sq.card = b := by
    rw [Finset.card_erase_of_mem ((T.mem_neighborFinset q p).mpr hpq.symm),
      card_neighborFinset_eq_degree]
  let ep : Fin a ≃ Sp := (Fintype.equivFinOfCardEq (by simp [hcard_Sp])).symm
  let eq : Fin b ≃ Sq := (Fintype.equivFinOfCardEq (by simp [hcard_Sq])).symm
  have hep_adj : ∀ i : Fin a, T.Adj p (ep i).1 := fun i ↦
    (T.mem_neighborFinset p _).mp (Finset.mem_of_mem_erase (ep i).2)
  have hep_ne_q : ∀ i : Fin a, (ep i).1 ≠ q := fun i ↦
    Finset.ne_of_mem_erase (ep i).2
  have heq_adj : ∀ j : Fin b, T.Adj q (eq j).1 := fun j ↦
    (T.mem_neighborFinset q _).mp (Finset.mem_of_mem_erase (eq j).2)
  have heq_ne_p : ∀ j : Fin b, (eq j).1 ≠ p := fun j ↦
    Finset.ne_of_mem_erase (eq j).2
  have hpq_ne : p ≠ q := T.ne_of_adj hpq
  have hep_ne_eq : ∀ (i : Fin a) (j : Fin b), (ep i).1 ≠ (eq j).1 := fun i j heq ↦
    not_adj_of_adj_of_adj_of_isAcyclic hT.isAcyclic (hep_adj i) (heq ▸ (heq_adj j).symm) hpq
  let f : Option (Fin a) ⊕ Option (Fin b) → V := fun u ↦
    match u with
    | .inl none => p
    | .inl (some i) => (ep i).1
    | .inr none => q
    | .inr (some j) => (eq j).1
  have hf_inj : Function.Injective f := by
    rintro ((_ | i₁) | (_ | j₁)) ((_ | i₂) | (_ | j₂)) h <;> dsimp [f] at h
    · rfl
    · exact absurd h (T.ne_of_adj (hep_adj i₂))
    · exact absurd h hpq_ne
    · exact absurd h (heq_ne_p j₂).symm
    · exact absurd h (T.ne_of_adj (hep_adj i₁)).symm
    · exact congrArg (Sum.inl ∘ Option.some) (ep.injective (Subtype.ext h))
    · exact absurd h (hep_ne_q i₁)
    · exact absurd h (hep_ne_eq i₁ j₂)
    · exact absurd h hpq_ne.symm
    · exact absurd h (hep_ne_q i₂).symm
    · rfl
    · exact absurd h (T.ne_of_adj (heq_adj j₂))
    · exact absurd h (heq_ne_p j₁)
    · exact absurd h (hep_ne_eq i₂ j₁).symm
    · exact absurd h (T.ne_of_adj (heq_adj j₁)).symm
    · exact congrArg (Sum.inr ∘ Option.some) (eq.injective (Subtype.ext h))
  have hM_nn : ∀ u v, 0 ≤ (doubleStar a b).adjMatrix ℝ u v := fun u v ↦ by
    simp only [adjMatrix_apply]; split_ifs <;> norm_num
  have hM_le : ∀ u v, (doubleStar a b).adjMatrix ℝ u v ≤ agMatrix T (f u) (f v) := fun u v ↦ by
    by_cases huv : (doubleStar a b).Adj u v
    · simp only [adjMatrix_apply, huv, ↓reduceIte]
      refine one_le_agMatrix_of_adj T ?_
      rcases u with (_ | i) | (_ | j) <;> rcases v with (_ | i') | (_ | j') <;>
        simp [doubleStar_adj_inl_inl, doubleStar_adj_inr_inr, doubleStar_adj_inl_inr,
          doubleStar_adj_inr_inl] at huv
      · exact hep_adj i'
      · exact hpq
      · exact (hep_adj i).symm
      · exact hpq.symm
      · exact heq_adj j'
      · exact (heq_adj j).symm
    · simp only [adjMatrix_apply, huv, ↓reduceIte]; exact agMatrix_nonneg T _ _
  have hdt_ge : 2 ≤ (doubleStar a b).adjSpectralRadius := by
    rw [adjSpectralRadius_doubleStar (by omega) (by omega)]
    have haR : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha2
    have hbR : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb2
    have h9 : (9 : ℝ) ≤ ((a : ℝ) + (b : ℝ) + 1) ^ 2 - 4 * (a : ℝ) * (b : ℝ) := by
      have hdisc : ((a : ℝ) + (b : ℝ) + 1) ^ 2 - 4 * (a : ℝ) * (b : ℝ) =
          ((a : ℝ) - (b : ℝ)) ^ 2 + 2 * (a : ℝ) + 2 * (b : ℝ) + 1 := by ring
      rw [hdisc]; nlinarith [sq_nonneg ((a : ℝ) - (b : ℝ))]
    have hsq3 : (3 : ℝ) ≤ Real.sqrt (((a : ℝ) + (b : ℝ) + 1) ^ 2 - 4 * (a : ℝ) * (b : ℝ)) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3), show (3 : ℝ) ^ 2 = 9 by norm_num]
      exact Real.sqrt_le_sqrt h9
    exact (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)).symm.trans_le
      (Real.sqrt_le_sqrt (by linarith))
  have hdt_le_sub : (doubleStar a b).adjSpectralRadius ≤
      ((agMatrix T).submatrix f f).realSpectralRadius := by
    rw [SimpleGraph.adjSpectralRadius_def]
    exact realSpectralRadius_mono_of_nonneg hM_nn hM_le
  have hsub_le_T : ((agMatrix T).submatrix f f).realSpectralRadius ≤ agSpectralRadius T := by
    rw [agSpectralRadius_def]
    exact realSpectralRadius_submatrix_le_of_nonneg (agMatrix_nonneg T) hf_inj
  linarith

/-- If a finite tree `T` has a vertex `v₁` with `4 ≤ T.degree v₁`, then `2 ≤ agSpectralRadius T`
via an embedded $K_{1, 4}$. -/
private lemma two_le_agSpectralRadius_of_four_le_degree {V : Type*} [Fintype V]
    {T : SimpleGraph V} [DecidableRel T.Adj] {v₁ : V} (hv₁ : 4 ≤ T.degree v₁) :
    2 ≤ agSpectralRadius T := by
  classical
  have hcard : 4 ≤ (T.neighborFinset v₁).card := by
    rw [card_neighborFinset_eq_degree]
    exact hv₁
  obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq hcard
  let eS : Fin 4 ≃ S := (Fintype.equivFinOfCardEq (by simp [hS_card])).symm
  let f : Fin 5 → V := fun i ↦ if h0 : i.val = 0 then v₁ else (eS ⟨i.val - 1, by omega⟩).1
  have hadj_f : ∀ k : Fin 4, T.Adj v₁ (f ⟨k.val + 1, by omega⟩) := fun k ↦ by
    simp only [f, show k.val + 1 ≠ 0 by omega, ↓reduceDIte, Nat.add_sub_cancel]
    exact (T.mem_neighborFinset v₁ _).mp (hS_sub (eS k).2)
  have hf_inj : Function.Injective f := by
    intro i j hij
    by_cases hi0 : i.val = 0 <;> by_cases hj0 : j.val = 0
    · exact Fin.ext (hi0.trans hj0.symm)
    · have hij' : v₁ = (eS ⟨j.val - 1, by omega⟩).1 := by
        simp only [f, hi0, hj0, ↓reduceDIte] at hij; exact hij
      exact absurd (hij' ▸ (T.mem_neighborFinset v₁ _).mp
        (hS_sub (eS ⟨j.val - 1, by omega⟩).2)) (T.loopless.irrefl v₁)
    · have hij' : (eS ⟨i.val - 1, by omega⟩).1 = v₁ := by
        simp only [f, hi0, hj0, ↓reduceDIte] at hij; exact hij
      exact absurd (hij' ▸ (T.mem_neighborFinset v₁ _).mp
        (hS_sub (eS ⟨i.val - 1, by omega⟩).2)) (T.loopless.irrefl v₁)
    · simp only [f, hi0, hj0, ↓reduceDIte] at hij
      have hval := congrArg Fin.val (eS.injective (Subtype.ext hij))
      dsimp at hval
      exact Fin.ext (by omega)
  let M : Matrix (Fin 5) (Fin 5) ℝ := (starGraph (0 : Fin 5)).adjMatrix ℝ
  have hM_nn : ∀ a b, 0 ≤ M a b := fun a b ↦ by
    simp only [M, adjMatrix_apply]
    split_ifs <;> norm_num
  have hM_le : ∀ a b, M a b ≤ agMatrix T (f a) (f b) := fun a b ↦ by
    by_cases hab : (starGraph (0 : Fin 5)).Adj a b
    · simp only [M, adjMatrix_apply, hab, ↓reduceIte]
      refine one_le_agMatrix_of_adj T ?_
      rw [starGraph_adj] at hab
      rcases hab with ⟨hne, ha0 | hb0⟩
      · have hb_ne : b.val ≠ 0 := fun h ↦ hne (ha0.trans (Fin.ext h).symm)
        rw [ha0, show b = ⟨(b.val - 1) + 1, by omega⟩ from Fin.ext (by dsimp; omega)]
        simpa [f] using hadj_f ⟨b.val - 1, by omega⟩
      · have ha_ne : a.val ≠ 0 := fun h ↦ hne ((Fin.ext h).trans hb0.symm)
        rw [hb0, show a = ⟨(a.val - 1) + 1, by omega⟩ from Fin.ext (by dsimp; omega)]
        exact (by simpa [f] using hadj_f ⟨a.val - 1, by omega⟩ : T.Adj _ _).symm
    · simp only [M, adjMatrix_apply, hab, ↓reduceIte]; exact agMatrix_nonneg T _ _
  let x : Fin 5 → ℝ := ![2, 1, 1, 1, 1]
  have hx_nn : ∀ a, 0 ≤ x a := fun a ↦ by fin_cases a <;> norm_num [x]
  have hx_ne : x ≠ 0 := Function.ne_iff.mpr ⟨0, by norm_num [x]⟩
  refine two_le_agSpectralRadius_of_submatrix_bound f hf_inj hM_nn hM_le hx_nn hx_ne fun i ↦ ?_
  fin_cases i <;>
    simp [M, x, Matrix.mulVec, dotProduct, Fin.sum_univ_five, adjMatrix_apply,
      starGraph_adj]
  norm_num

private lemma agWeight_three_one :
    agWeight ((3 : ℕ) : ℝ) ((1 : ℕ) : ℝ) = 2 / Real.sqrt 3 := by
  rw [agWeight_def]; norm_num; ring

private lemma agWeight_one_three :
    agWeight ((1 : ℕ) : ℝ) ((3 : ℕ) : ℝ) = 2 / Real.sqrt 3 :=
  (agWeight_comm _ _).trans agWeight_three_one

private lemma agWeight_three_two :
    agWeight ((3 : ℕ) : ℝ) ((2 : ℕ) : ℝ) = 5 / (2 * Real.sqrt 6) := by
  rw [agWeight_def]; norm_num

private lemma agWeight_two_three :
    agWeight ((2 : ℕ) : ℝ) ((3 : ℕ) : ℝ) = 5 / (2 * Real.sqrt 6) :=
  (agWeight_comm _ _).trans agWeight_three_two

private lemma agWeight_two_one :
    agWeight ((2 : ℕ) : ℝ) ((1 : ℕ) : ℝ) = 3 / (2 * Real.sqrt 2) := by
  rw [agWeight_def]; norm_num

private lemma agWeight_one_two :
    agWeight ((1 : ℕ) : ℝ) ((2 : ℕ) : ℝ) = 3 / (2 * Real.sqrt 2) :=
  (agWeight_comm _ _).trans agWeight_two_one

private lemma agWeight_le_agMatrix {V : Type*} [Fintype V] {T : SimpleGraph V}
    [DecidableRel T.Adj] {u v : V} {du dv : ℕ} {w : ℝ} (huv : T.Adj u v)
    (hdu : T.degree u = du) (hdv : T.degree v = dv) (hw : agWeight (du : ℝ) (dv : ℝ) = w) :
    w ≤ agMatrix T u v := by
  simp only [agMatrix_apply, huv, ↓reduceIte, hdu, hdv, hw, le_rfl]

private lemma sqrt_two_mul_three : Real.sqrt 2 * Real.sqrt 3 = Real.sqrt 6 := by
  rw [← Real.sqrt_mul (by norm_num)]; norm_num

private lemma sqrt_two_mul_six : Real.sqrt 2 * Real.sqrt 6 = 2 * Real.sqrt 3 := by
  have h : (2 : ℝ) * 6 = 2 ^ 2 * 3 := by norm_num
  rw [← Real.sqrt_mul (by norm_num), h, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]

private lemma sqrt_two_div_sqrt_three : Real.sqrt 2 / Real.sqrt 3 = Real.sqrt 6 / 3 := by
  rw [div_eq_div_iff (Real.sqrt_ne_zero'.mpr (by norm_num)) (by norm_num)]
  calc Real.sqrt 2 * 3 = Real.sqrt 2 * (Real.sqrt 3 * Real.sqrt 3) := by
        rw [Real.mul_self_sqrt (by norm_num)]
    _ = Real.sqrt 6 * Real.sqrt 3 := by rw [← mul_assoc, sqrt_two_mul_three]

private lemma sqrt_six_div_sqrt_three : Real.sqrt 6 / Real.sqrt 3 = Real.sqrt 2 := by
  rw [div_eq_iff (Real.sqrt_ne_zero'.mpr (by norm_num)), sqrt_two_mul_three]

private def fin5Map {V : Type*} (v₁ v₂ v₃ v₄ v₅ : V) (i : Fin 5) : V :=
  if i = 0 then v₁ else if i = 1 then v₂ else if i = 2 then v₃ else if i = 3 then v₄ else v₅

private def fin6Map {V : Type*} (v₁ v₂ v₃ v₄ v₅ v₆ : V) (i : Fin 6) : V :=
  if i = 0 then v₁ else if i = 1 then v₂ else if i = 2 then v₃
  else if i = 3 then v₄ else if i = 4 then v₅ else v₆

private def fin7Map {V : Type*} (v₁ v₂ v₃ v₄ v₅ v₆ v₇ : V) (i : Fin 7) : V :=
  if i = 0 then v₁ else if i = 1 then v₂ else if i = 2 then v₃
  else if i = 3 then v₄ else if i = 4 then v₅ else if i = 5 then v₆ else v₇

private lemma injective_finMap_of_nodup {V : Type*} {n : ℕ} (f : Fin n → V) (l : List V)
    (hl : l.length = n) (hnodup : l.Nodup)
    (heq : ∀ i : Fin n, f i = l[i.val]'(hl ▸ i.isLt)) :
    Function.Injective f := by
  intro i j hij
  have hinj : Function.Injective (fun k : Fin l.length ↦ l[k.val]) :=
    List.nodup_iff_injective_getElem.mp hnodup
  have hval : (⟨i.val, hl ▸ i.isLt⟩ : Fin l.length) = ⟨j.val, hl ▸ j.isLt⟩ :=
    hinj ((heq i).symm.trans (hij.trans (heq j)))
  exact Fin.ext (congrArg (fun k : Fin l.length ↦ k.val) hval)

/-- Any graph containing the 5-vertex tree $T_2$ with vertex degrees `(3, 1, 1, 2, 1)` satisfies
`2 ≤ agSpectralRadius T`. -/
private lemma two_le_agSpectralRadius_of_T2_submatrix {V : Type*} [Fintype V]
    {T : SimpleGraph V} [DecidableRel T.Adj]
    {v₁ v₂ v₃ v₄ v₅ : V}
    (h12 : T.Adj v₁ v₂) (h13 : T.Adj v₁ v₃) (h14 : T.Adj v₁ v₄) (h45 : T.Adj v₄ v₅)
    (hd1 : T.degree v₁ = 3) (hd2 : T.degree v₂ = 1) (hd3 : T.degree v₃ = 1)
    (hd4 : T.degree v₄ = 2) (hd5 : T.degree v₅ = 1)
    (hnodup : [v₁, v₂, v₃, v₄, v₅].Nodup) :
    2 ≤ agSpectralRadius T := by
  let f := fin5Map v₁ v₂ v₃ v₄ v₅
  have hf_inj : Function.Injective f :=
    injective_finMap_of_nodup f [v₁, v₂, v₃, v₄, v₅] rfl hnodup fun i ↦ by fin_cases i <;> rfl
  let w31 : ℝ := 2 / Real.sqrt 3
  let w32 : ℝ := 5 / (2 * Real.sqrt 6)
  let w21 : ℝ := 3 / (2 * Real.sqrt 2)
  let M : Matrix (Fin 5) (Fin 5) ℝ :=
    Matrix.of fun a b ↦
      if (a = 0 ∧ (b = 1 ∨ b = 2)) ∨ ((a = 1 ∨ a = 2) ∧ b = 0) then w31
      else if (a = 0 ∧ b = 3) ∨ (a = 3 ∧ b = 0) then w32
      else if (a = 3 ∧ b = 4) ∨ (a = 4 ∧ b = 3) then w21
      else 0
  have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs6_pos : 0 < Real.sqrt 6 := Real.sqrt_pos.mpr (by norm_num)
  have hM_nn : ∀ a b, 0 ≤ M a b := fun a b ↦ by
    dsimp [M, w31, w32, w21]; split_ifs <;> positivity
  have hM_le : ∀ a b, M a b ≤ agMatrix T (f a) (f b) := fun a b ↦ by
    dsimp [M]
    by_cases h1 : (a = 0 ∧ (b = 1 ∨ b = 2)) ∨ ((a = 1 ∨ a = 2) ∧ b = 0)
    · simp only [h1, ↓reduceIte]
      rcases h1 with ⟨rfl, rfl | rfl⟩ | ⟨rfl | rfl, rfl⟩
      · exact agWeight_le_agMatrix h12 hd1 hd2 agWeight_three_one
      · exact agWeight_le_agMatrix h13 hd1 hd3 agWeight_three_one
      · exact agWeight_le_agMatrix h12.symm hd2 hd1 agWeight_one_three
      · exact agWeight_le_agMatrix h13.symm hd3 hd1 agWeight_one_three
    · simp only [h1, ↓reduceIte]
      by_cases h2 : (a = 0 ∧ b = 3) ∨ (a = 3 ∧ b = 0)
      · simp only [h2, ↓reduceIte]
        rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact agWeight_le_agMatrix h14 hd1 hd4 agWeight_three_two
        · exact agWeight_le_agMatrix h14.symm hd4 hd1 agWeight_two_three
      · simp only [h2, ↓reduceIte]
        by_cases h3 : (a = 3 ∧ b = 4) ∨ (a = 4 ∧ b = 3)
        · simp only [h3, ↓reduceIte]
          rcases h3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact agWeight_le_agMatrix h45 hd4 hd5 agWeight_two_one
          · exact agWeight_le_agMatrix h45.symm hd5 hd4 agWeight_one_two
        · simp only [h3, ↓reduceIte]; exact agMatrix_nonneg T _ _
  let x : Fin 5 → ℝ := fun i ↦
    if i = 0 then 1 else if i = 1 ∨ i = 2 then 1 / Real.sqrt 3
    else if i = 3 then 111 / (64 * Real.sqrt 6) else 333 / (512 * Real.sqrt 3)
  have hx_nn : ∀ a, 0 ≤ x a := fun _ ↦ by dsimp [x]; split_ifs <;> positivity
  have hx_ne : x ≠ 0 := Function.ne_iff.mpr ⟨0, by simp [x]⟩
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsq6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  refine two_le_agSpectralRadius_of_submatrix_bound f hf_inj hM_nn hM_le hx_nn hx_ne fun i ↦ ?_
  fin_cases i <;>
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_five, M, x, w31, w32, w21,
      Matrix.of_apply, Pi.smul_apply, smul_eq_mul, zero_mul, zero_add, add_zero,
      mul_one, one_div, Fin.ext_iff, Fin.coe_ofNat_eq_mod, Nat.reduceMod,
      Nat.reduceEqDiff, false_and, true_and, or_false, false_or, or_true, ↓reduceIte]
  · have h1 : 2 / Real.sqrt 3 * (Real.sqrt 3)⁻¹ = 2 / 3 := by
      field_simp [hs3_pos.ne']; nlinarith [hsq3]
    have h2 : 5 / (2 * Real.sqrt 6) * (111 / (64 * Real.sqrt 6)) = 555 / 768 := by
      field_simp [hs6_pos.ne']; nlinarith [hsq6]
    linarith
  · rw [div_eq_mul_inv]
  · rw [div_eq_mul_inv]
  · have hterm :
        3 / (2 * Real.sqrt 2) * (333 / (512 * Real.sqrt 3)) = 999 / (1024 * Real.sqrt 6) := by
      rw [div_mul_div_comm, show (2 * Real.sqrt 2) * (512 * Real.sqrt 3) =
        1024 * (Real.sqrt 2 * Real.sqrt 3) by ring, sqrt_two_mul_three]
      ring
    rw [hterm]
    have hpos : (0 : ℝ) < 7 / (1024 * Real.sqrt 6) := by positivity
    have hid : 2 * (111 / (64 * Real.sqrt 6)) + 7 / (1024 * Real.sqrt 6) =
        5 / (2 * Real.sqrt 6) + 999 / (1024 * Real.sqrt 6) := by
      field_simp [hs6_pos.ne']; ring
    linarith
  · have hterm : 3 / (2 * Real.sqrt 2) * (111 / (64 * Real.sqrt 6)) =
        333 / (256 * Real.sqrt 3) := by
      rw [div_mul_div_comm, show (2 * Real.sqrt 2) * (64 * Real.sqrt 6) =
        128 * (Real.sqrt 2 * Real.sqrt 6) by ring, sqrt_two_mul_six]
      ring
    rw [hterm]; ring_nf; exact le_rfl

/-- Any graph containing the 7-vertex tree $T_3$ satisfies $\rho(A(T_3)) = 2 \le \rho_{ag}(T)$. -/
private lemma two_le_agSpectralRadius_of_T3_submatrix {V : Type*} [Fintype V]
    {T : SimpleGraph V} [DecidableRel T.Adj]
    {v₁ v₂ v₃ v₄ v₅ v₆ v₇ : V}
    (h12 : T.Adj v₁ v₂) (h13 : T.Adj v₁ v₃) (h14 : T.Adj v₁ v₄)
    (h45 : T.Adj v₄ v₅) (h36 : T.Adj v₃ v₆) (h27 : T.Adj v₂ v₇)
    (hnodup : [v₁, v₂, v₃, v₄, v₅, v₆, v₇].Nodup) :
    2 ≤ agSpectralRadius T := by
  let f := fin7Map v₁ v₂ v₃ v₄ v₅ v₆ v₇
  have hf_inj : Function.Injective f :=
    injective_finMap_of_nodup f [v₁, v₂, v₃, v₄, v₅, v₆, v₇] rfl hnodup
      fun i ↦ by fin_cases i <;> rfl
  let M : Matrix (Fin 7) (Fin 7) ℝ :=
    Matrix.of fun a b ↦
      if (a = 0 ∧ (b = 1 ∨ b = 2 ∨ b = 3)) ∨ (a = 1 ∧ (b = 0 ∨ b = 6)) ∨
          (a = 2 ∧ (b = 0 ∨ b = 5)) ∨ (a = 3 ∧ (b = 0 ∨ b = 4)) ∨
          (a = 4 ∧ b = 3) ∨ (a = 5 ∧ b = 2) ∨ (a = 6 ∧ b = 1) then 1
      else 0
  have hM_nn : ∀ a b, 0 ≤ M a b := fun a b ↦ by dsimp [M]; split_ifs <;> norm_num
  have hM_le : ∀ a b, M a b ≤ agMatrix T (f a) (f b) := fun a b ↦ by
    dsimp [M]
    by_cases h : (a = 0 ∧ (b = 1 ∨ b = 2 ∨ b = 3)) ∨ (a = 1 ∧ (b = 0 ∨ b = 6)) ∨
        (a = 2 ∧ (b = 0 ∨ b = 5)) ∨ (a = 3 ∧ (b = 0 ∨ b = 4)) ∨
        (a = 4 ∧ b = 3) ∨ (a = 5 ∧ b = 2) ∨ (a = 6 ∧ b = 1)
    · simp only [h, ↓reduceIte]
      rcases h with ⟨rfl, rfl | rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ |
          ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        exact one_le_agMatrix_of_adj T (by
          first | exact h12 | exact h12.symm | exact h13 | exact h13.symm | exact h14 |
            exact h14.symm | exact h45 | exact h45.symm | exact h36 | exact h36.symm |
            exact h27 | exact h27.symm)
    · simp only [h, ↓reduceIte]; exact agMatrix_nonneg T _ _
  let x : Fin 7 → ℝ := fun i ↦ if i = 0 then 3 else if i = 1 ∨ i = 2 ∨ i = 3 then 2 else 1
  have hx_nn : ∀ a, 0 ≤ x a := fun _ ↦ by dsimp [x]; split_ifs <;> norm_num
  have hx_ne : x ≠ 0 := Function.ne_iff.mpr ⟨0, by simp [x]⟩
  refine two_le_agSpectralRadius_of_submatrix_bound f hf_inj hM_nn hM_le hx_nn hx_ne fun i ↦ ?_
  fin_cases i <;>
    simp only [M, x, Matrix.mulVec, dotProduct, Fin.sum_univ_seven, Matrix.of_apply,
      Pi.smul_apply, smul_eq_mul, Fin.ext_iff, Fin.coe_ofNat_eq_mod, Nat.reduceMod,
      Nat.reduceEqDiff, false_and, true_and, or_false, false_or, or_true, ↓reduceIte] <;>
    norm_num

/-- Any graph containing the 6-vertex configuration $T_4$ satisfies `2 ≤ agSpectralRadius T`. -/
private lemma two_le_agSpectralRadius_of_T4_submatrix {V : Type*} [Fintype V]
    {T : SimpleGraph V} [DecidableRel T.Adj]
    {v₁ v₂ v₃ v₄ v₅ v₆ : V}
    (h12 : T.Adj v₁ v₂) (h13 : T.Adj v₁ v₃) (h14 : T.Adj v₁ v₄)
    (h45 : T.Adj v₄ v₅) (h36 : T.Adj v₃ v₆)
    (hd1 : T.degree v₁ = 3) (hd2 : T.degree v₂ = 1)
    (hd3 : T.degree v₃ = 2) (hd4 : T.degree v₄ = 2)
    (_hd5 : 1 ≤ T.degree v₅) (_hd6 : 1 ≤ T.degree v₆)
    (hnodup : [v₁, v₂, v₃, v₄, v₅, v₆].Nodup) :
    2 ≤ agSpectralRadius T := by
  let f := fin6Map v₁ v₂ v₃ v₄ v₅ v₆
  have hf_inj : Function.Injective f :=
    injective_finMap_of_nodup f [v₁, v₂, v₃, v₄, v₅, v₆] rfl hnodup
      fun i ↦ by fin_cases i <;> rfl
  let w31 : ℝ := 2 / Real.sqrt 3
  let w32 : ℝ := 5 / (2 * Real.sqrt 6)
  let M : Matrix (Fin 6) (Fin 6) ℝ :=
    Matrix.of fun a b ↦
      if (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) then w31
      else if (a = 0 ∧ (b = 2 ∨ b = 3)) ∨ ((a = 2 ∨ a = 3) ∧ b = 0) then w32
      else if (a = 2 ∧ b = 5) ∨ (a = 5 ∧ b = 2) ∨ (a = 3 ∧ b = 4) ∨ (a = 4 ∧ b = 3) then 1
      else 0
  have hs6_pos : 0 < Real.sqrt 6 := Real.sqrt_pos.mpr (by norm_num)
  have hM_nn : ∀ a b, 0 ≤ M a b := fun a b ↦ by
    dsimp [M, w31, w32]; split_ifs <;> positivity
  have hM_le : ∀ a b, M a b ≤ agMatrix T (f a) (f b) := fun a b ↦ by
    dsimp [M]
    by_cases h1 : (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0)
    · simp only [h1, ↓reduceIte]
      rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact agWeight_le_agMatrix h12 hd1 hd2 agWeight_three_one
      · exact agWeight_le_agMatrix h12.symm hd2 hd1 agWeight_one_three
    · simp only [h1, ↓reduceIte]
      by_cases h2 : (a = 0 ∧ (b = 2 ∨ b = 3)) ∨ ((a = 2 ∨ a = 3) ∧ b = 0)
      · simp only [h2, ↓reduceIte]
        rcases h2 with ⟨rfl, rfl | rfl⟩ | ⟨rfl | rfl, rfl⟩
        · exact agWeight_le_agMatrix h13 hd1 hd3 agWeight_three_two
        · exact agWeight_le_agMatrix h14 hd1 hd4 agWeight_three_two
        · exact agWeight_le_agMatrix h13.symm hd3 hd1 agWeight_two_three
        · exact agWeight_le_agMatrix h14.symm hd4 hd1 agWeight_two_three
      · simp only [h2, ↓reduceIte]
        by_cases h3 : (a = 2 ∧ b = 5) ∨ (a = 5 ∧ b = 2) ∨ (a = 3 ∧ b = 4) ∨ (a = 4 ∧ b = 3)
        · simp only [h3, ↓reduceIte]
          rcases h3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            exact one_le_agMatrix_of_adj T (by
              first | exact h36 | exact h36.symm | exact h45 | exact h45.symm)
        · simp only [h3, ↓reduceIte]; exact agMatrix_nonneg T _ _
  let x : Fin 6 → ℝ := fun i ↦
    if i = 0 then 6 * Real.sqrt 6 / 5 else if i = 1 then 6 * Real.sqrt 2 / 5
    else if i = 2 ∨ i = 3 then 2 else 1
  have hx_nn : ∀ a, 0 ≤ x a := fun _ ↦ by dsimp [x]; split_ifs <;> positivity
  have hx_ne : x ≠ 0 :=
    Function.ne_iff.mpr ⟨0, ne_of_gt (by rw [show x 0 = 6 * Real.sqrt 6 / 5 from rfl]; positivity)⟩
  have hsq6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have h32_6 : 5 / (2 * Real.sqrt 6) * (6 * Real.sqrt 6 / 5) = 3 := by
    field_simp [hs6_pos.ne']; norm_num
  refine two_le_agSpectralRadius_of_submatrix_bound f hf_inj hM_nn hM_le hx_nn hx_ne fun i ↦ ?_
  fin_cases i <;>
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_six, M, x, w31, w32, Matrix.of_apply,
      Pi.smul_apply, smul_eq_mul, zero_mul, zero_add, add_zero, one_mul,
      Fin.ext_iff, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff,
      false_and, true_and, or_false, false_or, or_true, ↓reduceIte]
  · have h1 : 2 / Real.sqrt 3 * (6 * Real.sqrt 2 / 5) = 4 * Real.sqrt 6 / 5 := by
      calc 2 / Real.sqrt 3 * (6 * Real.sqrt 2 / 5)
          = 12 / 5 * (Real.sqrt 2 / Real.sqrt 3) := by ring
        _ = 12 / 5 * (Real.sqrt 6 / 3) := by rw [sqrt_two_div_sqrt_three]
        _ = 4 * Real.sqrt 6 / 5 := by ring
    have h2 : 5 / (2 * Real.sqrt 6) * 2 = 5 * Real.sqrt 6 / 6 := by
      field_simp [hs6_pos.ne']; nlinarith [hsq6]
    rw [h1, h2]
    have : (0 : ℝ) < Real.sqrt 6 / 15 := by positivity
    linarith
  · have h1 : 2 / Real.sqrt 3 * (6 * Real.sqrt 6 / 5) = 12 * Real.sqrt 2 / 5 := by
      calc 2 / Real.sqrt 3 * (6 * Real.sqrt 6 / 5)
          = 12 / 5 * (Real.sqrt 6 / Real.sqrt 3) := by ring
        _ = 12 * Real.sqrt 2 / 5 := by rw [sqrt_six_div_sqrt_three]; ring
    rw [h1]; ring_nf; exact le_rfl
  · rw [h32_6]; norm_num
  · rw [h32_6]; norm_num
  · norm_num
  · norm_num

/-- Any graph containing the 7-vertex tree $T_5$ satisfies $\rho(A(T_5)) = 2 \le \rho_{ag}(T)$. -/
private lemma two_le_agSpectralRadius_of_T5_submatrix {V : Type*} [Fintype V]
    {T : SimpleGraph V} [DecidableRel T.Adj]
    {v₁ v₂ v₃ v₄ v₅ v₆ v₇ : V}
    (h12 : T.Adj v₁ v₂) (h13 : T.Adj v₁ v₃) (h14 : T.Adj v₁ v₄)
    (h45 : T.Adj v₄ v₅) (h56 : T.Adj v₅ v₆) (h57 : T.Adj v₅ v₇)
    (hnodup : [v₁, v₂, v₃, v₄, v₅, v₆, v₇].Nodup) :
    2 ≤ agSpectralRadius T := by
  let f := fin7Map v₁ v₂ v₃ v₄ v₅ v₆ v₇
  have hf_inj : Function.Injective f :=
    injective_finMap_of_nodup f [v₁, v₂, v₃, v₄, v₅, v₆, v₇] rfl hnodup
      fun i ↦ by fin_cases i <;> rfl
  let M : Matrix (Fin 7) (Fin 7) ℝ :=
    Matrix.of fun a b ↦
      if (a = 0 ∧ (b = 1 ∨ b = 2 ∨ b = 3)) ∨ ((a = 1 ∨ a = 2) ∧ b = 0) ∨
          (a = 3 ∧ (b = 0 ∨ b = 4)) ∨ (a = 4 ∧ (b = 3 ∨ b = 5 ∨ b = 6)) ∨
          ((a = 5 ∨ a = 6) ∧ b = 4) then 1
      else 0
  have hM_nn : ∀ a b, 0 ≤ M a b := fun a b ↦ by dsimp [M]; split_ifs <;> norm_num
  have hM_le : ∀ a b, M a b ≤ agMatrix T (f a) (f b) := fun a b ↦ by
    dsimp [M]
    by_cases h : (a = 0 ∧ (b = 1 ∨ b = 2 ∨ b = 3)) ∨ ((a = 1 ∨ a = 2) ∧ b = 0) ∨
        (a = 3 ∧ (b = 0 ∨ b = 4)) ∨ (a = 4 ∧ (b = 3 ∨ b = 5 ∨ b = 6)) ∨
        ((a = 5 ∨ a = 6) ∧ b = 4)
    · simp only [h, ↓reduceIte]
      rcases h with ⟨rfl, rfl | rfl | rfl⟩ | ⟨rfl | rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ |
          ⟨rfl, rfl | rfl | rfl⟩ | ⟨rfl | rfl, rfl⟩ <;>
        exact one_le_agMatrix_of_adj T (by
          first | exact h12 | exact h12.symm | exact h13 | exact h13.symm | exact h14 |
            exact h14.symm | exact h45 | exact h45.symm | exact h56 | exact h56.symm |
            exact h57 | exact h57.symm)
    · simp only [h, ↓reduceIte]; exact agMatrix_nonneg T _ _
  let x : Fin 7 → ℝ := fun i ↦ if i = 0 ∨ i = 3 ∨ i = 4 then 2 else 1
  have hx_nn : ∀ a, 0 ≤ x a := fun _ ↦ by dsimp [x]; split_ifs <;> norm_num
  have hx_ne : x ≠ 0 := Function.ne_iff.mpr ⟨0, by simp [x]⟩
  refine two_le_agSpectralRadius_of_submatrix_bound f hf_inj hM_nn hM_le hx_nn hx_ne fun i ↦ ?_
  fin_cases i <;>
    simp only [M, x, Matrix.mulVec, dotProduct, Fin.sum_univ_seven, Matrix.of_apply,
      Pi.smul_apply, smul_eq_mul, Fin.ext_iff, Fin.coe_ofNat_eq_mod, Nat.reduceMod,
      Nat.reduceEqDiff, false_and, true_and, or_false, false_or, or_true, ↓reduceIte] <;>
    norm_num

/-- Any graph containing the 6-vertex configuration $T_8$ satisfies `2 ≤ agSpectralRadius T`. -/
private lemma two_le_agSpectralRadius_of_T8_submatrix {V : Type*} [Fintype V]
    {T : SimpleGraph V} [DecidableRel T.Adj]
    {v₁ v₂ v₃ v₄ v₅ v₆ : V}
    (h12 : T.Adj v₁ v₂) (h13 : T.Adj v₁ v₃) (h14 : T.Adj v₁ v₄)
    (h45 : T.Adj v₄ v₅) (h56 : T.Adj v₅ v₆)
    (hd1 : T.degree v₁ = 3) (hd2 : T.degree v₂ = 1) (hd3 : T.degree v₃ = 1)
    (hd4 : T.degree v₄ = 2) (_hd5 : T.degree v₅ = 2) (_hd6 : 1 ≤ T.degree v₆)
    (hnodup : [v₁, v₂, v₃, v₄, v₅, v₆].Nodup) :
    2 ≤ agSpectralRadius T := by
  let f := fin6Map v₁ v₂ v₃ v₄ v₅ v₆
  have hf_inj : Function.Injective f :=
    injective_finMap_of_nodup f [v₁, v₂, v₃, v₄, v₅, v₆] rfl hnodup
      fun i ↦ by fin_cases i <;> rfl
  let w31 : ℝ := 2 / Real.sqrt 3
  let w32 : ℝ := 5 / (2 * Real.sqrt 6)
  let M : Matrix (Fin 6) (Fin 6) ℝ :=
    Matrix.of fun a b ↦
      if (a = 0 ∧ (b = 1 ∨ b = 2)) ∨ ((a = 1 ∨ a = 2) ∧ b = 0) then w31
      else if (a = 0 ∧ b = 3) ∨ (a = 3 ∧ b = 0) then w32
      else if (a = 3 ∧ b = 4) ∨ (a = 4 ∧ (b = 3 ∨ b = 5)) ∨ (a = 5 ∧ b = 4) then 1
      else 0
  have hs6_pos : 0 < Real.sqrt 6 := Real.sqrt_pos.mpr (by norm_num)
  have hM_nn : ∀ a b, 0 ≤ M a b := fun a b ↦ by
    dsimp [M, w31, w32]; split_ifs <;> positivity
  have hM_le : ∀ a b, M a b ≤ agMatrix T (f a) (f b) := fun a b ↦ by
    dsimp [M]
    by_cases h1 : (a = 0 ∧ (b = 1 ∨ b = 2)) ∨ ((a = 1 ∨ a = 2) ∧ b = 0)
    · simp only [h1, ↓reduceIte]
      rcases h1 with ⟨rfl, rfl | rfl⟩ | ⟨rfl | rfl, rfl⟩
      · exact agWeight_le_agMatrix h12 hd1 hd2 agWeight_three_one
      · exact agWeight_le_agMatrix h13 hd1 hd3 agWeight_three_one
      · exact agWeight_le_agMatrix h12.symm hd2 hd1 agWeight_one_three
      · exact agWeight_le_agMatrix h13.symm hd3 hd1 agWeight_one_three
    · simp only [h1, ↓reduceIte]
      by_cases h2 : (a = 0 ∧ b = 3) ∨ (a = 3 ∧ b = 0)
      · simp only [h2, ↓reduceIte]
        rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact agWeight_le_agMatrix h14 hd1 hd4 agWeight_three_two
        · exact agWeight_le_agMatrix h14.symm hd4 hd1 agWeight_two_three
      · simp only [h2, ↓reduceIte]
        by_cases h3 : (a = 3 ∧ b = 4) ∨ (a = 4 ∧ (b = 3 ∨ b = 5)) ∨ (a = 5 ∧ b = 4)
        · simp only [h3, ↓reduceIte]
          rcases h3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ <;>
            exact one_le_agMatrix_of_adj T (by
              first | exact h45 | exact h45.symm | exact h56 | exact h56.symm)
        · simp only [h3, ↓reduceIte]; exact agMatrix_nonneg T _ _
  let x : Fin 6 → ℝ := fun i ↦
    if i = 0 then 8 * Real.sqrt 6 / 5 else if i = 1 ∨ i = 2 then 8 * Real.sqrt 2 / 5
    else if i = 3 then 3 else if i = 4 then 2 else 1
  have hx_nn : ∀ a, 0 ≤ x a := fun _ ↦ by dsimp [x]; split_ifs <;> positivity
  have hx_ne : x ≠ 0 :=
    Function.ne_iff.mpr ⟨0, ne_of_gt (by rw [show x 0 = 8 * Real.sqrt 6 / 5 from rfl]; positivity)⟩
  have hsq6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have h_leaf : 2 / Real.sqrt 3 * (8 * Real.sqrt 6 / 5) = 16 * Real.sqrt 2 / 5 := by
    calc 2 / Real.sqrt 3 * (8 * Real.sqrt 6 / 5)
        = 16 / 5 * (Real.sqrt 6 / Real.sqrt 3) := by ring
      _ = 16 * Real.sqrt 2 / 5 := by rw [sqrt_six_div_sqrt_three]; ring
  refine two_le_agSpectralRadius_of_submatrix_bound f hf_inj hM_nn hM_le hx_nn hx_ne fun i ↦ ?_
  fin_cases i <;>
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_six, M, x, w31, w32, Matrix.of_apply,
      Pi.smul_apply, smul_eq_mul, zero_mul, zero_add, add_zero, one_mul,
      Fin.ext_iff, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff,
      false_and, true_and, or_false, false_or, or_true, ↓reduceIte]
  · have h1 : 2 / Real.sqrt 3 * (8 * Real.sqrt 2 / 5) = 16 * Real.sqrt 6 / 15 := by
      calc 2 / Real.sqrt 3 * (8 * Real.sqrt 2 / 5)
          = 16 / 5 * (Real.sqrt 2 / Real.sqrt 3) := by ring
        _ = 16 / 5 * (Real.sqrt 6 / 3) := by rw [sqrt_two_div_sqrt_three]
        _ = 16 * Real.sqrt 6 / 15 := by ring
    have h2 : 5 / (2 * Real.sqrt 6) * 3 = 5 * Real.sqrt 6 / 4 := by
      field_simp [hs6_pos.ne']; nlinarith [hsq6]
    rw [h1, h2]
    have : (0 : ℝ) < 11 * Real.sqrt 6 / 60 := by positivity
    linarith
  · rw [h_leaf]; ring_nf; exact le_rfl
  · rw [h_leaf]; ring_nf; exact le_rfl
  · have h1 : 5 / (2 * Real.sqrt 6) * (8 * Real.sqrt 6 / 5) = 4 := by
      field_simp [hs6_pos.ne']; norm_num
    rw [h1]; norm_num
  · norm_num
  · norm_num


private lemma exists_other_neighbor_of_degree_eq_two {V : Type*} [Fintype V]
    {T : SimpleGraph V} [DecidableRel T.Adj] {u p : V} (hup : T.Adj u p)
    (hdu : T.degree u = 2) :
    ∃ w : V, T.Adj u w ∧ w ≠ p ∧ ∀ z : V, T.Adj u z ↔ z = p ∨ z = w := by
  classical
  have hcard : ((T.neighborFinset u).erase p).card = 1 := by
    rw [Finset.card_erase_of_mem ((T.mem_neighborFinset u p).mpr hup),
      card_neighborFinset_eq_degree, hdu]
  obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hcard
  have hw_mem : w ∈ (T.neighborFinset u).erase p := hw ▸ Finset.mem_singleton_self w
  refine ⟨w, (T.mem_neighborFinset u w).mp (Finset.mem_of_mem_erase hw_mem),
    Finset.ne_of_mem_erase hw_mem, fun z ↦ ?_⟩
  rw [← T.mem_neighborFinset, ← Finset.insert_erase ((T.mem_neighborFinset u p).mpr hup), hw,
    Finset.mem_insert, Finset.mem_singleton]

private lemma card_le_of_closed_finset {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hconn : T.Connected) {S : Finset V} (hSne : S.Nonempty)
    (hclosed : ∀ u ∈ S, ∀ v : V, T.Adj u v → v ∈ S) :
    Finset.univ ⊆ S := by
  obtain ⟨u₀, hu₀⟩ := hSne
  intro w _
  obtain ⟨p⟩ := hconn u₀ w
  suffices ∀ {a b : V}, T.Walk a b → a ∈ S → b ∈ S from this p hu₀
  intro a b q
  induction q with
  | nil => exact id
  | @cons x y _ hxy _ ih => exact fun hx ↦ ih (hclosed x hx y hxy)

/-- Tree Case 2.2 with `|V| ≤ 5`: `V = {v₁, v₂, v₃, v₄, v₅}` yields `2 ≤ agSpectralRadius T`
via `T₂`. -/
private lemma two_le_agSpectralRadius_of_tree_T2 {V : Type*} [Fintype V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree)
    {v₁ v₂ v₃ v₄ v₅ : V} (h12 : T.Adj v₁ v₂) (h13 : T.Adj v₁ v₃) (h14 : T.Adj v₁ v₄)
    (h45 : T.Adj v₄ v₅) (hv₁_3 : T.degree v₁ = 3) (hd4 : T.degree v₄ = 2)
    (h15_ne : v₁ ≠ v₅) (h24 : v₂ ≠ v₄) (h34 : v₃ ≠ v₄)
    (hnodup5 : [v₁, v₂, v₃, v₄, v₅].Nodup) (hcard5 : Fintype.card V ≤ 5) :
    2 ≤ agSpectralRadius T := by
  classical
  let S5 : Finset V := {v₁, v₂, v₃, v₄, v₅}
  have hcard_S5 : S5.card = 5 := by simpa [S5] using List.toFinset_card_of_nodup hnodup5
  have hS5_univ : S5 = Finset.univ :=
    Finset.eq_univ_of_card S5 (by have := Finset.card_le_univ S5; omega)
  have hn15 : ¬ T.Adj v₁ v₅ := not_adj_of_adj_of_adj_of_isAcyclic hT.isAcyclic h14 h45
  have hn23 : ¬ T.Adj v₂ v₃ := not_adj_of_adj_of_adj_of_isAcyclic hT.isAcyclic h12.symm h13
  have hn24 : ¬ T.Adj v₂ v₄ := not_adj_of_adj_of_adj_of_isAcyclic hT.isAcyclic h12.symm h14
  have hn34 : ¬ T.Adj v₃ v₄ := not_adj_of_adj_of_adj_of_isAcyclic hT.isAcyclic h13.symm h14
  have hn25 : ¬ T.Adj v₂ v₅ := fun h ↦
    ne_of_four_edges_of_isAcyclic hT.isAcyclic h12.symm h14 h45 h.symm h24 h15_ne rfl
  have hn35 : ¬ T.Adj v₃ v₅ := fun h ↦
    ne_of_four_edges_of_isAcyclic hT.isAcyclic h13.symm h14 h45 h.symm h34 h15_ne rfl
  have hw_cases : ∀ w : V, w = v₁ ∨ w = v₂ ∨ w = v₃ ∨ w = v₄ ∨ w = v₅ := fun w ↦ by
    have hw : w ∈ S5 := hS5_univ ▸ Finset.mem_univ w
    simpa [S5] using hw
  have hnbr2 : T.neighborFinset v₂ = {v₁} := by
    ext w; simp only [mem_neighborFinset, Finset.mem_singleton]
    refine ⟨fun h ↦ ?_, fun h ↦ h ▸ h12.symm⟩
    rcases hw_cases w with hw | hw | hw | hw | hw
    exacts [hw, absurd (hw ▸ h) (T.loopless.irrefl v₂), absurd (hw ▸ h) hn23,
      absurd (hw ▸ h) hn24, absurd (hw ▸ h) hn25]
  have hnbr3 : T.neighborFinset v₃ = {v₁} := by
    ext w; simp only [mem_neighborFinset, Finset.mem_singleton]
    refine ⟨fun h ↦ ?_, fun h ↦ h ▸ h13.symm⟩
    rcases hw_cases w with hw | hw | hw | hw | hw
    exacts [hw, absurd (hw ▸ h).symm hn23, absurd (hw ▸ h) (T.loopless.irrefl v₃),
      absurd (hw ▸ h) hn34, absurd (hw ▸ h) hn35]
  have hnbr5 : T.neighborFinset v₅ = {v₄} := by
    ext w; simp only [mem_neighborFinset, Finset.mem_singleton]
    refine ⟨fun h ↦ ?_, fun h ↦ h ▸ h45.symm⟩
    rcases hw_cases w with hw | hw | hw | hw | hw
    exacts [absurd (hw ▸ h).symm hn15, absurd (hw ▸ h).symm hn25,
      absurd (hw ▸ h).symm hn35, hw, absurd (hw ▸ h) (T.loopless.irrefl v₅)]
  have hd2 : T.degree v₂ = 1 := by
    rw [← card_neighborFinset_eq_degree, hnbr2, Finset.card_singleton]
  have hd3 : T.degree v₃ = 1 := by
    rw [← card_neighborFinset_eq_degree, hnbr3, Finset.card_singleton]
  have hd5 : T.degree v₅ = 1 := by
    rw [← card_neighborFinset_eq_degree, hnbr5, Finset.card_singleton]
  exact two_le_agSpectralRadius_of_T2_submatrix h12 h13 h14 h45 hv₁_3 hd2 hd3 hd4 hd5 hnodup5

/-- Tree Subcase 2.2.1 (`T₂₁`): `v₁` of degree `3` has neighbor `v₄` of degree `2` and another
neighbor of degree `2`. -/
private lemma two_le_agSpectralRadius_of_tree_T21 {V : Type*} [Fintype V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree)
    {v₁ v₂ v₃ v₄ v₅ : V} (h12 : T.Adj v₁ v₂) (h13 : T.Adj v₁ v₃) (h14 : T.Adj v₁ v₄)
    (h45 : T.Adj v₄ v₅) (hv₁_3 : T.degree v₁ = 3) (hd4 : T.degree v₄ = 2)
    (hd2_le2 : T.degree v₂ ≤ 2) (hd3_le2 : T.degree v₃ ≤ 2)
    (h14_ne : v₁ ≠ v₄) (h15_ne : v₁ ≠ v₅) (h23 : v₂ ≠ v₃) (h24 : v₂ ≠ v₄) (h34 : v₃ ≠ v₄)
    (h45_ne : v₄ ≠ v₅) (h_deg_ge1 : ∀ z : V, 1 ≤ T.degree z)
    (h21 : T.degree v₂ = 2 ∨ T.degree v₃ = 2) :
    2 ≤ agSpectralRadius T := by
  obtain ⟨u₂, u₃, hu12, hu13, hu23, hu24, hu34, hdu2_le2, hdu3⟩ :
      ∃ u₂ u₃ : V, T.Adj v₁ u₂ ∧ T.Adj v₁ u₃ ∧ u₂ ≠ u₃ ∧ u₂ ≠ v₄ ∧ u₃ ≠ v₄ ∧
        T.degree u₂ ≤ 2 ∧ T.degree u₃ = 2 := by
    by_cases hd3 : T.degree v₃ = 2
    · exact ⟨v₂, v₃, h12, h13, h23, h24, h34, hd2_le2, hd3⟩
    · exact ⟨v₃, v₂, h13, h12, h23.symm, h34, h24, hd3_le2, h21.resolve_right hd3⟩
  obtain ⟨v₆, h36, h61, _⟩ := exists_other_neighbor_of_degree_eq_two hu13.symm hdu3
  have h1u2_ne : v₁ ≠ u₂ := T.ne_of_adj hu12
  have h1u3_ne : v₁ ≠ u₃ := T.ne_of_adj hu13
  have h16_ne : v₁ ≠ v₆ := h61.symm
  have h36_ne : u₃ ≠ v₆ := T.ne_of_adj h36
  have hu25_ne : u₂ ≠ v₅ := fun h ↦
    not_adj_of_adj_of_adj_of_isAcyclic hT.isAcyclic h14 (h ▸ h45) hu12
  have hu35_ne : u₃ ≠ v₅ := fun h ↦
    not_adj_of_adj_of_adj_of_isAcyclic hT.isAcyclic h14 (h ▸ h45) hu13
  have hu26_ne : u₂ ≠ v₆ := fun h ↦
    not_adj_of_adj_of_adj_of_isAcyclic hT.isAcyclic hu13 (h ▸ h36) hu12
  have h46_ne : v₄ ≠ v₆ := fun h ↦
    not_adj_of_adj_of_adj_of_isAcyclic hT.isAcyclic hu13 (h ▸ h36) h14
  have h56_ne : v₅ ≠ v₆ :=
    ne_of_four_edges_of_isAcyclic hT.isAcyclic h45.symm h14.symm hu13 h36 h15_ne.symm hu34.symm
  have hnodup6 : [v₁, u₂, u₃, v₄, v₅, v₆].Nodup := by
    simp [h1u2_ne, h1u3_ne, h14_ne, h15_ne, h16_ne, hu23, hu24, hu25_ne, hu26_ne,
      hu34, hu35_ne, h36_ne, h45_ne, h46_ne, h56_ne]
  by_cases hdu2 : T.degree u₂ = 2
  · obtain ⟨v₇, h27, h71, _⟩ := exists_other_neighbor_of_degree_eq_two hu12.symm hdu2
    have h17_ne : v₁ ≠ v₇ := h71.symm
    have h27_ne : u₂ ≠ v₇ := T.ne_of_adj h27
    have h37_ne : u₃ ≠ v₇ := fun h ↦
      not_adj_of_adj_of_adj_of_isAcyclic hT.isAcyclic hu12 (h ▸ h27) hu13
    have h47_ne : v₄ ≠ v₇ := fun h ↦
      not_adj_of_adj_of_adj_of_isAcyclic hT.isAcyclic hu12 (h ▸ h27) h14
    have h57_ne : v₅ ≠ v₇ :=
      ne_of_four_edges_of_isAcyclic hT.isAcyclic h45.symm h14.symm hu12 h27 h15_ne.symm hu24.symm
    have h67_ne : v₆ ≠ v₇ :=
      ne_of_four_edges_of_isAcyclic hT.isAcyclic h36.symm hu13.symm hu12 h27 h16_ne.symm hu23.symm
    have hnodup7 : [v₁, u₂, u₃, v₄, v₅, v₆, v₇].Nodup := by
      rw [show [v₁, u₂, u₃, v₄, v₅, v₆, v₇] =
          [v₁, u₂, u₃, v₄, v₅, v₆] ++ [v₇] from rfl, List.nodup_append]
      refine ⟨hnodup6, List.nodup_singleton v₇, fun x hx y hy ↦ ?_⟩
      rw [List.mem_singleton.mp hy]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
    exact two_le_agSpectralRadius_of_T3_submatrix hu12 hu13 h14 h45 h36 h27 hnodup7
  · have hdu2_1 : T.degree u₂ = 1 := by have := h_deg_ge1 u₂; omega
    exact two_le_agSpectralRadius_of_T4_submatrix hu12 hu13 h14 h45 h36
      hv₁_3 hdu2_1 hdu3 hd4 (h_deg_ge1 v₅) (h_deg_ge1 v₆) hnodup6

/-- Tree Subcase 2.2.2 (`T₂₂`): `6 ≤ |V|`, `v₁` of degree `3` has neighbor `v₄` of degree `2`
and leaf neighbors `v₂, v₃`. -/
private lemma two_le_agSpectralRadius_of_tree_T22 {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree)
    {v₁ v₂ v₃ v₄ v₅ : V} (h12 : T.Adj v₁ v₂) (h13 : T.Adj v₁ v₃) (h14 : T.Adj v₁ v₄)
    (h45 : T.Adj v₄ v₅) (hv₁_3 : T.degree v₁ = 3) (hd4 : T.degree v₄ = 2)
    (hd2 : T.degree v₂ = 1) (hd3 : T.degree v₃ = 1)
    (hnbr1 : T.neighborFinset v₁ = {v₂, v₃, v₄})
    (hnbr4 : ∀ z : V, T.Adj v₄ z ↔ z = v₁ ∨ z = v₅)
    (h12_ne : v₁ ≠ v₂) (h13_ne : v₁ ≠ v₃) (h14_ne : v₁ ≠ v₄) (h15_ne : v₁ ≠ v₅)
    (h23 : v₂ ≠ v₃) (h24 : v₂ ≠ v₄) (h25_ne : v₂ ≠ v₅) (h34 : v₃ ≠ v₄) (h35_ne : v₃ ≠ v₅)
    (h45_ne : v₄ ≠ v₅) (h_deg_ge1 : ∀ z : V, 1 ≤ T.degree z) (hn6 : 6 ≤ Fintype.card V) :
    2 ≤ agSpectralRadius T := by
  have h_leaf : ∀ {u p w : V}, T.degree u = 1 → T.Adj u p → T.Adj u w → w = p := by
    intro u p w hdu hup huw
    obtain ⟨_, _, hz⟩ := degree_eq_one_iff_existsUnique_adj.mp hdu
    exact (hz w huw).trans (hz p hup).symm
  have hd5_ge2 : 2 ≤ T.degree v₅ := by
    by_contra hlt2
    have hd5_1 : T.degree v₅ = 1 := by have := h_deg_ge1 v₅; omega
    let S5 : Finset V := {v₁, v₂, v₃, v₄, v₅}
    have hclosed : ∀ u ∈ S5, ∀ w : V, T.Adj u w → w ∈ S5 := by
      intro u hu w huw
      simp only [S5, Finset.mem_insert, Finset.mem_singleton] at hu ⊢
      rcases hu with hu1 | hu2 | hu3 | hu4 | hu5
      · have hw_mem : w ∈ T.neighborFinset v₁ := (T.mem_neighborFinset v₁ w).mpr (hu1 ▸ huw)
        rw [hnbr1] at hw_mem
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw_mem
        rcases hw_mem with rfl | rfl | rfl <;> simp
      · exact Or.inl (h_leaf hd2 h12.symm (hu2 ▸ huw))
      · exact Or.inl (h_leaf hd3 h13.symm (hu3 ▸ huw))
      · rcases (hnbr4 w).mp (hu4 ▸ huw) with rfl | rfl <;> simp
      · simp [h_leaf hd5_1 h45.symm (hu5 ▸ huw)]
    have huniv_sub := card_le_of_closed_finset hT.connected ⟨v₁, by simp [S5]⟩ hclosed
    have hcard_le := Finset.card_le_card huniv_sub
    rw [Finset.card_univ] at hcard_le
    have hS5_eq : S5 = [v₁, v₂, v₃, v₄, v₅].toFinset := by ext; simp [S5]
    have hS5_le : S5.card ≤ 5 := hS5_eq ▸ List.toFinset_card_le [v₁, v₂, v₃, v₄, v₅]
    omega
  by_cases hd5_3 : 3 ≤ T.degree v₅
  · have hcard_er : ((T.neighborFinset v₅).erase v₄).card ≥ 2 := by
      rw [Finset.card_erase_of_mem ((T.mem_neighborFinset v₅ v₄).mpr h45.symm),
        card_neighborFinset_eq_degree]
      omega
    obtain ⟨S2, hS2_sub, hS2_card⟩ := Finset.exists_subset_card_eq hcard_er
    obtain ⟨v₆, v₇, h67, hS2_eq⟩ := Finset.card_eq_two.mp hS2_card
    have hv6_mem : v₆ ∈ (T.neighborFinset v₅).erase v₄ := hS2_sub (hS2_eq ▸ by simp)
    have hv7_mem : v₇ ∈ (T.neighborFinset v₅).erase v₄ := hS2_sub (hS2_eq ▸ by simp)
    have h56 : T.Adj v₅ v₆ := (T.mem_neighborFinset v₅ v₆).mp (Finset.mem_of_mem_erase hv6_mem)
    have h57 : T.Adj v₅ v₇ := (T.mem_neighborFinset v₅ v₇).mp (Finset.mem_of_mem_erase hv7_mem)
    have h46_ne : v₄ ≠ v₆ := (Finset.ne_of_mem_erase hv6_mem).symm
    have h47_ne : v₄ ≠ v₇ := (Finset.ne_of_mem_erase hv7_mem).symm
    have h56_ne : v₅ ≠ v₆ := T.ne_of_adj h56
    have h57_ne : v₅ ≠ v₇ := T.ne_of_adj h57
    have h16_ne : v₁ ≠ v₆ := fun h ↦
      not_adj_of_adj_of_adj_of_isAcyclic hT.isAcyclic h45 (h ▸ h56) h14.symm
    have h17_ne : v₁ ≠ v₇ := fun h ↦
      not_adj_of_adj_of_adj_of_isAcyclic hT.isAcyclic h45 (h ▸ h57) h14.symm
    have h26_ne : v₂ ≠ v₆ :=
      ne_of_four_edges_of_isAcyclic hT.isAcyclic h12.symm h14 h45 h56 h24 h15_ne
    have h36_ne : v₃ ≠ v₆ :=
      ne_of_four_edges_of_isAcyclic hT.isAcyclic h13.symm h14 h45 h56 h34 h15_ne
    have h27_ne : v₂ ≠ v₇ :=
      ne_of_four_edges_of_isAcyclic hT.isAcyclic h12.symm h14 h45 h57 h24 h15_ne
    have h37_ne : v₃ ≠ v₇ :=
      ne_of_four_edges_of_isAcyclic hT.isAcyclic h13.symm h14 h45 h57 h34 h15_ne
    have hnodup7 : [v₁, v₂, v₃, v₄, v₅, v₆, v₇].Nodup := by
      simp [h12_ne, h13_ne, h14_ne, h15_ne, h16_ne, h17_ne,
        h23, h24, h25_ne, h26_ne, h27_ne, h34, h35_ne, h36_ne, h37_ne,
        h45_ne, h46_ne, h47_ne, h56_ne, h57_ne, h67]
    exact two_le_agSpectralRadius_of_T5_submatrix h12 h13 h14 h45 h56 h57 hnodup7
  · have hd5 : T.degree v₅ = 2 := by omega
    obtain ⟨v₆, h56, h64, _⟩ := exists_other_neighbor_of_degree_eq_two h45.symm hd5
    have h46_ne : v₄ ≠ v₆ := h64.symm
    have h56_ne : v₅ ≠ v₆ := T.ne_of_adj h56
    have h16_ne : v₁ ≠ v₆ := fun h ↦
      not_adj_of_adj_of_adj_of_isAcyclic hT.isAcyclic h45 (h ▸ h56) h14.symm
    have h26_ne : v₂ ≠ v₆ :=
      ne_of_four_edges_of_isAcyclic hT.isAcyclic h12.symm h14 h45 h56 h24 h15_ne
    have h36_ne : v₃ ≠ v₆ :=
      ne_of_four_edges_of_isAcyclic hT.isAcyclic h13.symm h14 h45 h56 h34 h15_ne
    have hnodup6 : [v₁, v₂, v₃, v₄, v₅, v₆].Nodup := by
      simp [h12_ne, h13_ne, h14_ne, h15_ne, h16_ne,
        h23, h24, h25_ne, h26_ne, h34, h35_ne, h36_ne, h45_ne, h46_ne, h56_ne]
    exact two_le_agSpectralRadius_of_T8_submatrix h12 h13 h14 h45 h56
      hv₁_3 hd2 hd3 hd4 hd5 (h_deg_ge1 v₆) hnodup6

/-- If a connected graph `T` has a vertex `v₁` of degree `3` whose three neighbors `v₂, v₃, v₄`
all have degree `1`, then `T = starGraph v₁` on `4` vertices and `agSpectralRadius T = 2`. -/
private lemma two_le_agSpectralRadius_of_deg3_all_leaves {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hconn : T.Connected)
    {v₁ v₂ v₃ v₄ : V} (h12 : T.Adj v₁ v₂) (h13 : T.Adj v₁ v₃) (h14 : T.Adj v₁ v₄)
    (h23 : v₂ ≠ v₃) (h24 : v₂ ≠ v₄) (h34 : v₃ ≠ v₄)
    (hd2 : T.degree v₂ = 1) (hd3 : T.degree v₃ = 1) (hd4 : T.degree v₄ = 1)
    (hnbr1 : T.neighborFinset v₁ = {v₂, v₃, v₄}) :
    2 ≤ agSpectralRadius T := by
  have h_leaf : ∀ {u p w : V}, T.degree u = 1 → T.Adj u p → T.Adj u w → w = p := by
    intro u p w hdu hup huw
    obtain ⟨_, _, hz⟩ := degree_eq_one_iff_existsUnique_adj.mp hdu
    exact (hz w huw).trans (hz p hup).symm
  let S4 : Finset V := {v₁, v₂, v₃, v₄}
  have hclosed : ∀ u ∈ S4, ∀ w : V, T.Adj u w → w ∈ S4 := by
    intro u hu w huw
    simp only [S4, Finset.mem_insert, Finset.mem_singleton] at hu ⊢
    rcases hu with hu1 | hu2 | hu3 | hu4
    · have hw_mem : w ∈ T.neighborFinset v₁ := (T.mem_neighborFinset v₁ w).mpr (hu1 ▸ huw)
      rw [hnbr1] at hw_mem
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw_mem
      rcases hw_mem with rfl | rfl | rfl <;> simp
    · exact Or.inl (h_leaf hd2 h12.symm (hu2 ▸ huw))
    · exact Or.inl (h_leaf hd3 h13.symm (hu3 ▸ huw))
    · exact Or.inl (h_leaf hd4 h14.symm (hu4 ▸ huw))
  have huniv_sub := card_le_of_closed_finset hconn ⟨v₁, by simp [S4]⟩ hclosed
  have hS4_eq : S4 = [v₁, v₂, v₃, v₄].toFinset := by ext; simp [S4]
  have hcard_le : Fintype.card V ≤ 4 :=
    (Finset.card_le_card huniv_sub).trans (hS4_eq ▸ List.toFinset_card_le [v₁, v₂, v₃, v₄])
  have hnodup4 : [v₁, v₂, v₃, v₄].Nodup := by
    simp [T.ne_of_adj h12, T.ne_of_adj h13, T.ne_of_adj h14, h23, h24, h34]
  have hcard_4 : Fintype.card V = 4 := by
    have hc4 : S4.card = 4 := hS4_eq ▸ List.toFinset_card_of_nodup hnodup4
    have := hc4 ▸ Finset.card_le_univ S4
    omega
  have hT_star : T = starGraph v₁ := by
    ext x y
    rw [starGraph_adj]
    refine ⟨fun hxy ↦ ⟨T.ne_of_adj hxy, ?_⟩, fun ⟨hne, hor⟩ ↦ ?_⟩
    · by_contra hnv1
      push Not at hnv1
      have hx_in : x ∈ S4 := huniv_sub (Finset.mem_univ x)
      simp only [S4, Finset.mem_insert, Finset.mem_singleton] at hx_in
      rcases hx_in with rfl | rfl | rfl | rfl
      · exact hnv1.1 rfl
      · exact hnv1.2 (h_leaf hd2 h12.symm hxy)
      · exact hnv1.2 (h_leaf hd3 h13.symm hxy)
      · exact hnv1.2 (h_leaf hd4 h14.symm hxy)
    · rcases hor with rfl | rfl
      · have hy_in : y ∈ S4 := huniv_sub (Finset.mem_univ y)
        simp only [S4, Finset.mem_insert, Finset.mem_singleton] at hy_in
        rcases hy_in with rfl | rfl | rfl | rfl <;> first | exact absurd rfl hne | assumption
      · have hx_in : x ∈ S4 := huniv_sub (Finset.mem_univ x)
        simp only [S4, Finset.mem_insert, Finset.mem_singleton] at hx_in
        rcases hx_in with rfl | rfl | rfl | rfl
        · exact absurd rfl hne
        · exact h12.symm
        · exact h13.symm
        · exact h14.symm
  subst hT_star
  rw [agSpectralRadius_starGraph (by omega) v₁, hcard_4]
  norm_num

/-- **Lower bound for non-path trees**: if `T` is a finite tree of order `n ≥ 2` that is not
isomorphic to `pathGraph n`, then `2 ≤ agSpectralRadius T`. -/
theorem two_le_agSpectralRadius_of_isTree_of_not_iso_pathGraph {V : Type*} [Fintype V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) (hn : 2 ≤ Fintype.card V)
    (hniso : ¬ Nonempty (T ≃g pathGraph (Fintype.card V))) :
    2 ≤ agSpectralRadius T := by
  classical
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hex_deg3 : ∃ v : V, 3 ≤ T.degree v := by
    by_contra hall
    push Not at hall
    exact hniso (hT.nonempty_iso_pathGraph_of_degree_le_two fun v ↦ by have := hall v; omega)
  by_cases hcase1 : ∃ p q : V, T.Adj p q ∧ 3 ≤ T.degree p ∧ 3 ≤ T.degree q
  · obtain ⟨p, q, hpq, hp3, hq3⟩ := hcase1
    exact two_le_agSpectralRadius_of_adj_three_le_degree hT hpq hp3 hq3
  · push Not at hcase1
    obtain ⟨v₁, hv₁_ge⟩ := hex_deg3
    by_cases hv₁_4 : 4 ≤ T.degree v₁
    · exact two_le_agSpectralRadius_of_four_le_degree hv₁_4
    · have hv₁_3 : T.degree v₁ = 3 := by omega
      have hcard_n1 : (T.neighborFinset v₁).card = 3 := by
        rw [card_neighborFinset_eq_degree, hv₁_3]
      obtain ⟨a, b, c, hab, hac, hbc, hnbr_v1⟩ := Finset.card_eq_three.mp hcard_n1
      have h_adj : ∀ z ∈ ({a, b, c} : Finset V), T.Adj v₁ z := fun z hz ↦
        (T.mem_neighborFinset v₁ z).mp (hnbr_v1 ▸ hz)
      have h_deg_le2 : ∀ z ∈ ({a, b, c} : Finset V), T.degree z ≤ 2 := fun z hz ↦ by
        have := hcase1 v₁ z (h_adj z hz) hv₁_ge; omega
      have h_deg_ge1 : ∀ z : V, 1 ≤ T.degree z := fun z ↦
        hT.connected.preconnected.degree_pos_of_nontrivial z
      obtain ⟨v₂, v₃, v₄, h23, h24, h34, hv234_set, hv₄_pref⟩ :
          ∃ v₂ v₃ v₄ : V, v₂ ≠ v₃ ∧ v₂ ≠ v₄ ∧ v₃ ≠ v₄ ∧
            ({v₂, v₃, v₄} : Finset V) = {a, b, c} ∧
            ((T.degree a = 2 ∨ T.degree b = 2 ∨ T.degree c = 2) → T.degree v₄ = 2) := by
        by_cases hca : T.degree c = 2
        · exact ⟨a, b, c, hab, hac, hbc, rfl, fun _ ↦ hca⟩
        · by_cases hba : T.degree b = 2
          · refine ⟨a, c, b, hac, hab, hbc.symm, ?_, fun _ ↦ hba⟩
            ext x; simp [or_comm]
          · refine ⟨b, c, a, hbc, hab.symm, hac.symm, ?_, fun hor ↦ ?_⟩
            · ext x; simp [or_left_comm, or_comm]
            · rcases hor with ha2 | hb2 | hc2
              · exact ha2
              · exact absurd hb2 hba
              · exact absurd hc2 hca
      have h12 : T.Adj v₁ v₂ := h_adj v₂ (hv234_set ▸ by simp)
      have h13 : T.Adj v₁ v₃ := h_adj v₃ (hv234_set ▸ by simp)
      have h14 : T.Adj v₁ v₄ := h_adj v₄ (hv234_set ▸ by simp)
      have hd2_le2 : T.degree v₂ ≤ 2 := h_deg_le2 v₂ (hv234_set ▸ by simp)
      have hd3_le2 : T.degree v₃ ≤ 2 := h_deg_le2 v₃ (hv234_set ▸ by simp)
      have hnbr1 : T.neighborFinset v₁ = {v₂, v₃, v₄} := hnbr_v1.trans hv234_set.symm
      by_cases hex2 : T.degree a = 2 ∨ T.degree b = 2 ∨ T.degree c = 2
      · have hd4 : T.degree v₄ = 2 := hv₄_pref hex2
        obtain ⟨v₅, h45, h51, hnbr4⟩ := exists_other_neighbor_of_degree_eq_two h14.symm hd4
        have h12_ne : v₁ ≠ v₂ := T.ne_of_adj h12
        have h13_ne : v₁ ≠ v₃ := T.ne_of_adj h13
        have h14_ne : v₁ ≠ v₄ := T.ne_of_adj h14
        have h15_ne : v₁ ≠ v₅ := h51.symm
        have h45_ne : v₄ ≠ v₅ := T.ne_of_adj h45
        have h25_ne : v₂ ≠ v₅ := fun h ↦
          not_adj_of_adj_of_adj_of_isAcyclic hT.isAcyclic h14 (h ▸ h45) h12
        have h35_ne : v₃ ≠ v₅ := fun h ↦
          not_adj_of_adj_of_adj_of_isAcyclic hT.isAcyclic h14 (h ▸ h45) h13
        have hnodup5 : [v₁, v₂, v₃, v₄, v₅].Nodup := by
          simp [h12_ne, h13_ne, h14_ne, h15_ne, h23, h24, h25_ne, h34, h35_ne, h45_ne]
        by_cases hcard5 : Fintype.card V ≤ 5
        · exact two_le_agSpectralRadius_of_tree_T2 hT h12 h13 h14 h45 hv₁_3 hd4
            h15_ne h24 h34 hnodup5 hcard5
        · by_cases h21 : T.degree v₂ = 2 ∨ T.degree v₃ = 2
          · exact two_le_agSpectralRadius_of_tree_T21 hT h12 h13 h14 h45 hv₁_3 hd4
              hd2_le2 hd3_le2 h14_ne h15_ne h23 h24 h34 h45_ne h_deg_ge1 h21
          · push Not at h21
            have hd2 : T.degree v₂ = 1 := by have := h_deg_ge1 v₂; omega
            have hd3 : T.degree v₃ = 1 := by have := h_deg_ge1 v₃; omega
            exact two_le_agSpectralRadius_of_tree_T22 hT h12 h13 h14 h45 hv₁_3 hd4
              hd2 hd3 hnbr1 hnbr4 h12_ne h13_ne h14_ne h15_ne h23 h24 h25_ne h34 h35_ne
              h45_ne h_deg_ge1 (by omega)
      · push Not at hex2
        have h_ne2 : ∀ z ∈ ({v₂, v₃, v₄} : Finset V), T.degree z ≠ 2 := fun z hz ↦ by
          rw [hv234_set] at hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl <;> [exact hex2.1; exact hex2.2.1; exact hex2.2.2]
        have hd4_le2 : T.degree v₄ ≤ 2 := h_deg_le2 v₄ (hv234_set ▸ by simp)
        have hd2 : T.degree v₂ = 1 := by
          have := h_deg_ge1 v₂; have := h_ne2 v₂ (by simp); omega
        have hd3 : T.degree v₃ = 1 := by
          have := h_deg_ge1 v₃; have := h_ne2 v₃ (by simp); omega
        have hd4 : T.degree v₄ = 1 := by
          have := h_deg_ge1 v₄; have := h_ne2 v₄ (by simp); omega
        exact two_le_agSpectralRadius_of_deg3_all_leaves hT.connected
          h12 h13 h14 h23 h24 h34 hd2 hd3 hd4 hnbr1

/-- **Sharp lower bound on $\rho_{ag}(T)$ for trees**: every finite tree `T` of order `n ≥ 2`
satisfies `agSpectralRadius (pathGraph n) ≤ agSpectralRadius T`. -/
theorem agSpectralRadius_pathGraph_le_of_isTree {V : Type*} [Fintype V] {T : SimpleGraph V}
    [DecidableRel T.Adj] (hT : T.IsTree) (hn : 2 ≤ Fintype.card V) :
    agSpectralRadius (pathGraph (Fintype.card V)) ≤ agSpectralRadius T := by
  by_cases hiso : Nonempty (T ≃g pathGraph (Fintype.card V))
  · obtain ⟨e⟩ := hiso
    exact (iso_agSpectralRadius_eq e).ge
  · exact (agSpectralRadius_pathGraph_lt_two hn).le.trans
      (two_le_agSpectralRadius_of_isTree_of_not_iso_pathGraph hT hn hiso)

/-- **Lower-bound equality characterization for trees**: for a finite tree `T` of order `n ≥ 2`,
`agSpectralRadius T = agSpectralRadius (pathGraph n)` holds if and only if `T` is isomorphic
to `pathGraph n`. -/
theorem agSpectralRadius_eq_pathGraph_iff_iso_of_isTree {V : Type*} [Fintype V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) (hn : 2 ≤ Fintype.card V) :
    agSpectralRadius T = agSpectralRadius (pathGraph (Fintype.card V)) ↔
      Nonempty (T ≃g pathGraph (Fintype.card V)) := by
  refine ⟨fun heq ↦ ?_, fun ⟨e⟩ ↦ iso_agSpectralRadius_eq e⟩
  by_contra hniso
  have hlt := agSpectralRadius_pathGraph_lt_two hn
  have hge := two_le_agSpectralRadius_of_isTree_of_not_iso_pathGraph hT hn hniso
  linarith

/-- **Combined extremal characterization of $\rho_{ag}(T)$ on trees**: for any tree `T` of order
`n ≥ 2`,
$$2\cos\frac{\pi}{n+1} \le \rho_{ag}(P_n) \le \rho_{ag}(T) \le \rho_{ag}(S_n) = \frac{n}{2},$$
with strict inequality $2\cos\frac{\pi}{n+1} < \rho_{ag}(P_n)$ whenever $n \ge 3$, lower equality
iff $T \cong P_n$, and upper equality iff $T \cong S_n$. -/
theorem agSpectralRadius_bounds_of_isTree {V : Type*} [Fintype V] {T : SimpleGraph V}
    [DecidableRel T.Adj] (hT : T.IsTree) (hn : 2 ≤ Fintype.card V) :
    2 * Real.cos (Real.pi / ((Fintype.card V : ℝ) + 1)) ≤
        agSpectralRadius (pathGraph (Fintype.card V)) ∧
      (3 ≤ Fintype.card V →
        2 * Real.cos (Real.pi / ((Fintype.card V : ℝ) + 1)) <
          agSpectralRadius (pathGraph (Fintype.card V))) ∧
      agSpectralRadius (pathGraph (Fintype.card V)) ≤ agSpectralRadius T ∧
      agSpectralRadius T ≤ (Fintype.card V : ℝ) / 2 ∧
      agSpectralRadius (starGraph (⟨0, by omega⟩ : Fin (Fintype.card V))) =
        (Fintype.card V : ℝ) / 2 ∧
      (agSpectralRadius T = agSpectralRadius (pathGraph (Fintype.card V)) ↔
        Nonempty (T ≃g pathGraph (Fintype.card V))) ∧
      (agSpectralRadius T = (Fintype.card V : ℝ) / 2 ↔
        Nonempty (T ≃g starGraph (⟨0, by omega⟩ : Fin (Fintype.card V)))) := by
  exact ⟨two_mul_cos_le_agSpectralRadius_pathGraph hn,
    fun hn3 ↦ two_mul_cos_lt_agSpectralRadius_pathGraph hn3,
    agSpectralRadius_pathGraph_le_of_isTree hT hn,
    agSpectralRadius_le_half_of_isTree hT hn,
    by simpa [Fintype.card_fin] using
      agSpectralRadius_starGraph (by simpa [Fintype.card_fin] using hn)
        (⟨0, by omega⟩ : Fin (Fintype.card V)),
    agSpectralRadius_eq_pathGraph_iff_iso_of_isTree hT hn,
    agSpectralRadius_eq_half_iff_iso_starGraph_of_isTree hT hn⟩

/-- **Intended-domain non-vacuity witness on `Fin 5`**: the 5-vertex tree $T_2$ obtained by
attaching two pendant leaves (`1, 2`) and one 2-edge branch (`3 - 4`) to vertex `0` is a genuine
non-path, non-star tree satisfying strict interior inequalities
$$2\cos\frac{\pi}{6} < \rho_{ag}(P_5) < 2 \le \rho_{ag}(T_2) < \rho_{ag}(S_5) = \frac{5}{2}.$$ -/
theorem exists_isTree_strict_agSpectralRadius_bounds_fin_five :
    ∃ (T : SimpleGraph (Fin 5)) (_ : DecidableRel T.Adj),
      T.IsTree ∧
        2 * Real.cos (Real.pi / 6) < agSpectralRadius (pathGraph 5) ∧
        agSpectralRadius (pathGraph 5) < 2 ∧
        2 ≤ agSpectralRadius T ∧
        agSpectralRadius T < (5 : ℝ) / 2 := by
  let edgesT2 : List (Sym2 (Fin 5)) := [s(0, 1), s(0, 2), s(0, 3), s(3, 4)]
  let T : SimpleGraph (Fin 5) :=
    { Adj := fun u v ↦ s(u, v) ∈ edgesT2 ∧ u ≠ v
      symm := ⟨fun u v ⟨hmem, hne⟩ ↦ ⟨by simpa [Sym2.eq_swap] using hmem, hne.symm⟩⟩
      loopless := ⟨fun _ ⟨_, hne⟩ ↦ hne rfl⟩ }
  let _ : DecidableRel T.Adj := fun u v ↦
    inferInstanceAs (Decidable (s(u, v) ∈ edgesT2 ∧ u ≠ v))
  have hcard_e : T.edgeFinset.card = 4 := by decide
  have hconn : T.Connected := by
    have hr : ∀ v : Fin 5, T.Reachable 0 v := fun v ↦ by
      fin_cases v
      · exact .refl 0
      · exact Adj.reachable (by decide : T.Adj 0 1)
      · exact Adj.reachable (by decide : T.Adj 0 2)
      · exact Adj.reachable (by decide : T.Adj 0 3)
      · exact (Adj.reachable (by decide : T.Adj 0 3)).trans
          (Adj.reachable (by decide : T.Adj 3 4))
    exact ⟨fun u v ↦ (hr u).symm.trans (hr v)⟩
  have hcard_nat : Nat.card ↑T.edgeSet + 1 = Nat.card (Fin 5) := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← Set.toFinset_card]
    change T.edgeFinset.card + 1 = Fintype.card (Fin 5)
    rw [hcard_e, Fintype.card_fin]
  have htree : T.IsTree := isTree_iff_connected_and_card.mpr ⟨hconn, hcard_nat⟩
  have hdeg0 : T.degree 0 = 3 := by decide
  have hdeg_all : ∀ v : Fin 5, T.degree v ≤ 3 := fun v ↦ by fin_cases v <;> decide
  have hniso_path : ¬ Nonempty (T ≃g pathGraph (Fintype.card (Fin 5))) := by
    classical
    rintro ⟨e⟩
    change T ≃g pathGraph 5 at e
    have hdeg_e0 : (pathGraph 5).degree (e 0) ≤ 2 := by
      by_cases h0 : (e 0).val = 0
      · rw [show e 0 = ⟨0, by omega⟩ from Fin.ext h0, degree_pathGraph_zero (by omega)]
        norm_num
      · by_cases h4 : (e 0).val = 4
        · rw [show e 0 = ⟨5 - 1, by omega⟩ from Fin.ext h4, degree_pathGraph_last (by omega)]
          norm_num
        · have := (e 0).isLt
          rw [degree_pathGraph_interior (by omega) (by omega)]
    have heq : (pathGraph 5).degree (e 0) = 3 := by
      convert (e.degree_eq 0).trans hdeg0
    omega
  have hniso_star :
      ¬ Nonempty (T ≃g starGraph (⟨0, Fintype.card_pos⟩ : Fin (Fintype.card (Fin 5)))) := by
    classical
    rintro ⟨e⟩
    change T ≃g starGraph (0 : Fin 5) at e
    let hv : Fin 5 := e.symm 0
    have hdeg_star : (starGraph (0 : Fin 5)).degree 0 = 4 := by
      rw [degree_starGraph_center, Fintype.card_fin]
    have heq : T.degree hv = 4 := by
      have h1 : T.degree hv = (starGraph (0 : Fin 5)).degree (e hv) := (e.degree_eq hv).symm
      rw [show e hv = 0 from e.apply_symm_apply 0, hdeg_star] at h1
      convert h1
    have hle : T.degree hv ≤ 3 := by convert hdeg_all hv
    omega
  refine ⟨T, inferInstance, htree, ?_, agSpectralRadius_pathGraph_lt_two (by norm_num),
    two_le_agSpectralRadius_of_isTree_of_not_iso_pathGraph htree (by norm_num) hniso_path, ?_⟩
  · rw [show (6 : ℝ) = ((5 : ℕ) : ℝ) + 1 by norm_num]
    exact two_mul_cos_lt_agSpectralRadius_pathGraph (n := 5) (by norm_num)
  · have hle := agSpectralRadius_le_half_of_isTree htree (by norm_num)
    have hne : agSpectralRadius T ≠ (5 : ℝ) / 2 := fun heq ↦
      hniso_star
        ((agSpectralRadius_eq_half_iff_iso_starGraph_of_isTree htree (by norm_num)).mp heq)
    simpa [Fintype.card_fin] using lt_of_le_of_ne hle hne

end NonPathTrees

end Papers.arxiv_2105_03884
