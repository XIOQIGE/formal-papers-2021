module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan M. Keith, Greg Markowsky, "Binary
   sequences with a Ces\`aro limit", arXiv:2107.01020, https://arxiv.org/abs/2107.01020.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_01020.Basic
public import Papers.arxiv_2107_01020.CesaroLimits
public import Papers.arxiv_2107_01020.DyadicChain

import Mathlib.Data.Nat.Find
import Mathlib.Topology.Compactness.Compact

/-!
# Uniform Convergence of Chains in $\mathcal{F}$ (Section 3)

This module formalizes Section 3 (`\ref{uniform_convergence_section}`) of `arXiv:2107.01020`:

- Theorem `uniformconvergence` (`\ref{uniformconvergence}`): equivalence of
  1. `UniformChainClosed T` ($\mathcal{T}_* \subseteq \mathcal{F}$ and $\nu$ preserves arbitrary
     unions and intersections of subcollections of $\mathcal{T}$),
  2. `HasDenseChainExtension T` (existence of a chain $\mathcal{U} \subseteq \mathcal{F}$ with
     $\mathcal{T} \subseteq \mathcal{U}$ and $\nu(\mathcal{U})$ dense in $[0, 1]$), and
  3. `UniformCesaroConv T` (uniform convergence $\nu_N(A) \to \nu(A)$ over $A \in \mathcal{T}$),
  together with the "Moreover" conclusions `uniformconvergence_moreover` for $\mathcal{U}_*$.
- Corollary `uniformconvergencesequence` (`\ref{uniformconvergencesequence}`): countable
  additivity of $\nu$ on a pairwise disjoint sequence $\{A_k\} \subseteq \mathcal{F}$ is
  equivalent to uniform convergence of $\nu_N(B_k) \to \nu(B_k)$ on the partial unions
  $B_k = \bigcup_{i \le k} A_i$, together with `uniformconvergencesequence_moreover` giving
  $|\nu_N(\bigcup_k A_k) - \nu(\bigcup_k A_k)| \le \varepsilon$ for all $N \ge N_\varepsilon$.
- Corollary `maximal_chains` (`\ref{maximal_chains}`): a chain $\mathcal{T} \subseteq \mathcal{F}$
  satisfies the equivalent conditions of `uniformconvergence` if and only if it extends to a
  maximal chain $\mathcal{U}_{**} \subseteq \mathcal{F}$ in $\mathcal{P}(\mathbb{N})$ with
  $\nu(\mathcal{U}_{**}) = [0, 1]$.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source correspondence

- `main.tex` (`arXiv:2107.01020`, Section 3):
  - `thm:uniformconvergence`: `UniformChainClosed`, `HasDenseChainExtension`, `UniformCesaroConv`,
    `uniformconvergence`, `uniformconvergence_moreover`
  - `cor:uniformconvergencesequence`: `partialUnion`, `uniformconvergencesequence`,
    `uniformconvergencesequence_moreover`
  - `cor:maximal_chains`: `maximal_chains`

## Formalization Notes

None in this module; see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2107_01020

open Filter Set
open scoped Topology

/-! ### Characterization Predicates for Well-Behaved Chains in $\mathcal{F}$ -/

/-- Condition (1) of Theorem `uniformconvergence`: $\mathcal{T}_* \subseteq \mathcal{F}$ and
$\nu$ commutes with arbitrary unions and intersections of subcollections of $\mathcal{T}$. -/
@[expose] def UniformChainClosed (T : Set (Set ℕ)) : Prop :=
  chainClosure T ⊆ cesaroFamily ∧
    ∀ C ⊆ T, cesaroLimit (⋃₀ C) = unitSup (cesaroLimit '' C) ∧
      cesaroLimit (⋂₀ C) = unitInf (cesaroLimit '' C)

lemma uniformChainClosed_def (T : Set (Set ℕ)) :
    UniformChainClosed T ↔
      chainClosure T ⊆ cesaroFamily ∧
        ∀ C ⊆ T, cesaroLimit (⋃₀ C) = unitSup (cesaroLimit '' C) ∧
          cesaroLimit (⋂₀ C) = unitInf (cesaroLimit '' C) :=
  Iff.rfl

/-- Condition (2) of Theorem `uniformconvergence`: existence of a chain
$\mathcal{U} \subseteq \mathcal{F}$ containing $\mathcal{T}$ with $\nu(\mathcal{U})$ dense in
$[0, 1]$. -/
@[expose] def HasDenseChainExtension (T : Set (Set ℕ)) : Prop :=
  ∃ U : Set (Set ℕ), U ⊆ cesaroFamily ∧ IsChain (· ⊆ ·) U ∧ T ⊆ U ∧
    Set.Icc (0 : ℝ) 1 ⊆ closure (cesaroLimit '' U)

lemma hasDenseChainExtension_def (T : Set (Set ℕ)) :
    HasDenseChainExtension T ↔
      ∃ U : Set (Set ℕ), U ⊆ cesaroFamily ∧ IsChain (· ⊆ ·) U ∧ T ⊆ U ∧
        Set.Icc (0 : ℝ) 1 ⊆ closure (cesaroLimit '' U) :=
  Iff.rfl

/-- Condition (3) of Theorem `uniformconvergence`: uniform convergence of $\nu_N(A)$ to $\nu(A)$
over all $A \in \mathcal{T}$. -/
@[expose] def UniformCesaroConv (T : Set (Set ℕ)) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ Nε : ℕ, ∀ A ∈ T, ∀ N : ℕ, Nε < N → |partialAvg A N - cesaroLimit A| < ε

lemma uniformCesaroConv_def (T : Set (Set ℕ)) :
    UniformCesaroConv T ↔
      ∀ ε : ℝ, 0 < ε → ∃ Nε : ℕ, ∀ A ∈ T, ∀ N : ℕ, Nε < N → |partialAvg A N - cesaroLimit A| < ε :=
  Iff.rfl

/-! ### Theorem `uniformconvergence` and Its "Moreover" Conclusions -/

private lemma uniformChainClosed_imp_hasDenseChainExtension {T : Set (Set ℕ)}
    (hTF : T ⊆ cesaroFamily) (hT : IsChain (· ⊆ ·) T) (h1 : UniformChainClosed T) :
    HasDenseChainExtension T :=
  exists_dense_chain_extension hTF hT h1.1
    (fun C hC ↦ (h1.2 C hC).1) (fun C hC ↦ (h1.2 C hC).2)

private lemma hasDenseChainExtension_imp_uniformCesaroConv_self {U : Set (Set ℕ)}
    (hUF : U ⊆ cesaroFamily) (hU : IsChain (· ⊆ ·) U)
    (hdense : Set.Icc (0 : ℝ) 1 ⊆ closure (cesaroLimit '' U)) :
    UniformCesaroConv U := by
  classical
  intro ε hε
  let U' : Set (Set ℕ) := insert ∅ (insert Set.univ U)
  have hU'F : U' ⊆ cesaroFamily := by
    rintro X (rfl | rfl | hXU)
    · exact empty_mem_cesaroFamily
    · exact univ_mem_cesaroFamily
    · exact hUF hXU
  have hU'chain : IsChain (· ⊆ ·) U' := by
    rintro X (rfl | rfl | hXU) Y (rfl | rfl | hYU) hne
    · exact (hne rfl).elim
    · exact Or.inl (Set.empty_subset _)
    · exact Or.inl (Set.empty_subset _)
    · exact Or.inr (Set.empty_subset _)
    · exact (hne rfl).elim
    · exact Or.inr (Set.subset_univ _)
    · exact Or.inr (Set.empty_subset _)
    · exact Or.inl (Set.subset_univ _)
    · exact hU hXU hYU hne
  have hUsubU' : U ⊆ U' := fun X hXU ↦ Or.inr (Or.inr hXU)
  have hdense' : Set.Icc (0 : ℝ) 1 ⊆ closure (cesaroLimit '' U') :=
    hdense.trans (closure_mono (Set.image_mono hUsubU'))
  have hcover : Set.Icc (0 : ℝ) 1 ⊆
      ⋃ B ∈ U', Metric.ball (cesaroLimit B) (ε / 8) := by
    intro x hx
    obtain ⟨y, ⟨B, hBU', rfl⟩, hdist⟩ :=
      Metric.mem_closure_iff.mp (hdense' hx) (ε / 8) (by positivity)
    exact Set.mem_iUnion₂.mpr ⟨B, hBU', Metric.mem_ball.mpr hdist⟩
  obtain ⟨S₀, hS₀U', hS₀fin, hS₀cov⟩ :=
    isCompact_Icc.elim_finite_subcover_image
      (fun B _ ↦ Metric.isOpen_ball) hcover
  let S₀_fin : Finset (Set ℕ) := hS₀fin.toFinset
  let S : Finset (Set ℕ) := insert ∅ (insert Set.univ S₀_fin)
  have hSU' : (S : Set (Set ℕ)) ⊆ U' := by
    intro X hXS
    simp only [S, Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe, S₀_fin,
      Set.Finite.mem_toFinset] at hXS
    rcases hXS with rfl | rfl | hXS₀
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact hS₀U' hXS₀
  have hS_fin : ∀ B ∈ S, ∃ N_B : ℕ, ∀ N : ℕ, N_B < N →
      |partialAvg B N - cesaroLimit B| < ε / 2 := fun B hBS ↦ by
    have ht := Metric.tendsto_atTop.mp
      (tendsto_partialAvg_cesaroLimit (hU'F (hSU' hBS))) (ε / 2) (half_pos hε)
    obtain ⟨N_B, hNB⟩ := ht
    exact ⟨N_B, fun N hN ↦ by simpa [Real.dist_eq] using hNB N hN.le⟩
  choose N_of hN_of using hS_fin
  let N_fn : Set ℕ → ℕ := fun B ↦ if hBS : B ∈ S then N_of B hBS else 0
  have hN_of_le : ∀ B (hBS : B ∈ S), N_of B hBS ≤ S.sup N_fn := fun B hBS ↦ by
    have h1 : N_fn B ≤ S.sup N_fn := Finset.le_sup hBS
    simpa [N_fn, hBS] using h1
  refine ⟨S.sup N_fn, fun A hAU N hN ↦ ?_⟩
  have hAU' : A ∈ U' := hUsubU' hAU
  have hx0 : 0 ≤ cesaroLimit A := cesaroLimit_nonneg A
  have hx1 : cesaroLimit A ≤ 1 := cesaroLimit_le_one A
  have hbracket : ∃ A_lo ∈ S, ∃ A_hi ∈ S,
      A_lo ⊆ A ∧ A ⊆ A_hi ∧
      cesaroLimit A - cesaroLimit A_lo < ε / 2 ∧
      cesaroLimit A_hi - cesaroLimit A < ε / 2 := by
    have hex_lo : ∃ A_lo ∈ S, A_lo ⊆ A ∧ cesaroLimit A - cesaroLimit A_lo < ε / 2 := by
      rcases eq_or_lt_of_le hx0 with hx0' | hx0_pos
      · refine ⟨∅, by simp [S], Set.empty_subset A, ?_⟩
        rw [← hx0', cesaroLimit_empty, sub_zero]
        exact half_pos hε
      · let Slo : Finset (Set ℕ) :=
          insert ∅ (S.filter (fun B ↦ cesaroLimit B < cesaroLimit A))
        have hSlo_ne : Slo.Nonempty := ⟨∅, Finset.mem_insert_self _ _⟩
        let b : ℝ := Slo.sup' hSlo_ne cesaroLimit
        obtain ⟨A_lo, hA_lo_mem, hA_lo_eq⟩ := Finset.exists_mem_eq_sup' hSlo_ne cesaroLimit
        have hb_eq : b = cesaroLimit A_lo := hA_lo_eq
        have hA_lo_S : A_lo ∈ S := by
          simp only [Slo, Finset.mem_insert, Finset.mem_filter] at hA_lo_mem
          rcases hA_lo_mem with rfl | ⟨hB, _⟩
          · simp [S]
          · exact hB
        have hA_lo_sub : A_lo ⊆ A := by
          simp only [Slo, Finset.mem_insert, Finset.mem_filter] at hA_lo_mem
          rcases hA_lo_mem with rfl | ⟨hBS, hlt⟩
          · exact Set.empty_subset A
          · by_cases hEq : A_lo = A
            · exact hEq.le
            · rcases hU'chain (hSU' hBS) hAU' hEq with hsub | hsup
              · exact hsub
              · exact (not_lt_of_ge (cesaroLimit_mono (hU'F hAU') (hU'F (hSU' hBS)) hsup)
                  hlt).elim
        have hb_lt_x : b < cesaroLimit A := by
          rw [hb_eq]
          simp only [Slo, Finset.mem_insert, Finset.mem_filter] at hA_lo_mem
          rcases hA_lo_mem with rfl | ⟨_, hlt⟩
          · simpa using hx0_pos
          · exact hlt
        have hb_nonneg : 0 ≤ b := by
          rw [hb_eq]; exact cesaroLimit_nonneg A_lo
        have hb_close : cesaroLimit A - b < ε / 2 := by
          by_contra hfar
          rw [not_lt] at hfar
          let m : ℝ := (b + cesaroLimit A) / 2
          have hm_mem : m ∈ Set.Icc (0 : ℝ) 1 := ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
          obtain ⟨B_m, hB_m_S₀, hm_ball⟩ := Set.mem_iUnion₂.mp (hS₀cov hm_mem)
          have hB_m_S : B_m ∈ S := by
            simp only [S, Finset.mem_insert, S₀_fin, Set.Finite.mem_toFinset]
            exact Or.inr (Or.inr hB_m_S₀)
          rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hm_ball
          have hBm_gt_b : b < cesaroLimit B_m := by
            dsimp [m] at hm_ball; linarith
          have hBm_lt_x : cesaroLimit B_m < cesaroLimit A := by
            dsimp [m] at hm_ball; linarith
          have hBm_Slo : B_m ∈ Slo := by
            simp only [Slo, Finset.mem_insert, Finset.mem_filter]
            exact Or.inr ⟨hB_m_S, hBm_lt_x⟩
          exact not_lt_of_ge (Finset.le_sup' cesaroLimit hBm_Slo) hBm_gt_b
        exact ⟨A_lo, hA_lo_S, hA_lo_sub, hA_lo_eq.symm ▸ hb_close⟩
    have hex_hi : ∃ A_hi ∈ S, A ⊆ A_hi ∧ cesaroLimit A_hi - cesaroLimit A < ε / 2 := by
      rcases eq_or_lt_of_le hx1 with hx1' | hx1_lt
      · refine ⟨Set.univ, by simp [S], Set.subset_univ A, ?_⟩
        rw [hx1', cesaroLimit_univ, sub_self]
        exact half_pos hε
      · let Shi : Finset (Set ℕ) :=
          insert Set.univ (S.filter (fun C ↦ cesaroLimit A < cesaroLimit C))
        have hShi_ne : Shi.Nonempty := ⟨Set.univ, Finset.mem_insert_self _ _⟩
        let c : ℝ := Shi.inf' hShi_ne cesaroLimit
        obtain ⟨A_hi, hA_hi_mem, hA_hi_eq⟩ := Finset.exists_mem_eq_inf' hShi_ne cesaroLimit
        have hA_hi_S : A_hi ∈ S := by
          simp only [Shi, Finset.mem_insert, Finset.mem_filter] at hA_hi_mem
          rcases hA_hi_mem with rfl | ⟨hC, _⟩
          · simp [S]
          · exact hC
        have hA_hi_sup : A ⊆ A_hi := by
          simp only [Shi, Finset.mem_insert, Finset.mem_filter] at hA_hi_mem
          rcases hA_hi_mem with rfl | ⟨hCS, hlt⟩
          · exact Set.subset_univ A
          · by_cases hEq : A = A_hi
            · exact hEq.le
            · rcases hU'chain hAU' (hSU' hCS) hEq with hsub | hsup
              · exact hsub
              · exact (not_lt_of_ge (cesaroLimit_mono (hU'F (hSU' hCS)) (hU'F hAU') hsup)
                  hlt).elim
        have hx_lt_c : cesaroLimit A < c := by
          change cesaroLimit A < Shi.inf' hShi_ne cesaroLimit
          rw [hA_hi_eq]
          simp only [Shi, Finset.mem_insert, Finset.mem_filter] at hA_hi_mem
          rcases hA_hi_mem with rfl | ⟨_, hlt⟩
          · simpa using hx1_lt
          · exact hlt
        have hc_le_one : c ≤ 1 := by
          change Shi.inf' hShi_ne cesaroLimit ≤ 1
          rw [hA_hi_eq]; exact cesaroLimit_le_one A_hi
        have hc_close : c - cesaroLimit A < ε / 2 := by
          by_contra hfar
          rw [not_lt] at hfar
          let m : ℝ := (cesaroLimit A + c) / 2
          have hm_mem : m ∈ Set.Icc (0 : ℝ) 1 := ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
          obtain ⟨B_m, hB_m_S₀, hm_ball⟩ := Set.mem_iUnion₂.mp (hS₀cov hm_mem)
          have hB_m_S : B_m ∈ S := by
            simp only [S, Finset.mem_insert, S₀_fin, Set.Finite.mem_toFinset]
            exact Or.inr (Or.inr hB_m_S₀)
          rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hm_ball
          have hBm_gt_x : cesaroLimit A < cesaroLimit B_m := by
            dsimp [m] at hm_ball; linarith
          have hBm_lt_c : cesaroLimit B_m < c := by
            dsimp [m] at hm_ball; linarith
          have hBm_Shi : B_m ∈ Shi := by
            simp only [Shi, Finset.mem_insert, Finset.mem_filter]
            exact Or.inr ⟨hB_m_S, hBm_gt_x⟩
          exact not_lt_of_ge (Finset.inf'_le cesaroLimit hBm_Shi) hBm_lt_c
        exact ⟨A_hi, hA_hi_S, hA_hi_sup, hA_hi_eq ▸ hc_close⟩
    obtain ⟨A_lo, hloS, hlo_sub, hlo_close⟩ := hex_lo
    obtain ⟨A_hi, hhiS, hhi_sup, hhi_close⟩ := hex_hi
    exact ⟨A_lo, hloS, A_hi, hhiS, hlo_sub, hhi_sup, hlo_close, hhi_close⟩
  obtain ⟨A_lo, hloS, A_hi, hhiS, hlo_sub, hhi_sup, hlo_close, hhi_close⟩ := hbracket
  have hN_lo : N_of A_lo hloS < N := lt_of_le_of_lt (hN_of_le A_lo hloS) hN
  have hN_hi : N_of A_hi hhiS < N := lt_of_le_of_lt (hN_of_le A_hi hhiS) hN
  have havg_lo := abs_lt.mp (hN_of A_lo hloS N hN_lo)
  have havg_hi := abs_lt.mp (hN_of A_hi hhiS N hN_hi)
  have hmono_lo : partialAvg A_lo N ≤ partialAvg A N := partialAvg_mono hlo_sub N
  have hmono_hi : partialAvg A N ≤ partialAvg A_hi N := partialAvg_mono hhi_sup N
  rw [abs_lt]
  constructor <;> linarith

private lemma hasDenseChainExtension_imp_uniformCesaroConv {T : Set (Set ℕ)}
    (h2 : HasDenseChainExtension T) : UniformCesaroConv T := by
  obtain ⟨U, hUF, hU, hTU, hdense⟩ := h2
  intro ε hε
  obtain ⟨Nε, hNε⟩ := hasDenseChainExtension_imp_uniformCesaroConv_self hUF hU hdense ε hε
  exact ⟨Nε, fun A hAT N hN ↦ hNε A (hTU hAT) N hN⟩

private lemma chain_sUnion_inter_Icc_eq_local {C : Set (Set ℕ)} (hne : C.Nonempty)
    (hC : IsChain (· ⊆ ·) C) (N : ℕ) :
    ∃ A ∈ C, (⋃₀ C) ∩ Set.Icc 1 N = A ∩ Set.Icc 1 N := by
  have hfin : ((⋃₀ C) ∩ Set.Icc 1 N).Finite := (Set.finite_Icc 1 N).subset Set.inter_subset_right
  have hcover : ∀ F : Finset ℕ, (F : Set ℕ) ⊆ ⋃₀ C → ∃ A ∈ C, (F : Set ℕ) ⊆ A := fun F hFC ↦ by
    induction F using Finset.induction_on with
    | empty => obtain ⟨A, hA⟩ := hne; exact ⟨A, hA, by simp⟩
    | @insert x t hxt ih =>
        have hxmem : x ∈ (insert x t : Finset ℕ) := Finset.mem_insert_self x t
        obtain ⟨Ax, hAxC, hxAx⟩ := Set.mem_sUnion.mp (hFC (Finset.mem_coe.mpr hxmem))
        obtain ⟨At, hAtC, htAt⟩ :=
          ih ((Finset.coe_subset.mpr (Finset.subset_insert x t)).trans hFC)
        by_cases hEq : Ax = At
        · refine ⟨Ax, hAxC, fun y hy ↦ ?_⟩
          rcases Finset.mem_insert.mp (Finset.mem_coe.mp hy) with hxy | hyt
          · rw [hxy]; exact hxAx
          · exact hEq ▸ htAt hyt
        · rcases hC.total hAxC hAtC with hsub | hsub
          · refine ⟨At, hAtC, fun y hy ↦ ?_⟩
            rcases Finset.mem_insert.mp (Finset.mem_coe.mp hy) with hxy | hyt
            · rw [hxy]; exact hsub hxAx
            · exact htAt hyt
          · refine ⟨Ax, hAxC, fun y hy ↦ ?_⟩
            rcases Finset.mem_insert.mp (Finset.mem_coe.mp hy) with hxy | hyt
            · rw [hxy]; exact hxAx
            · exact hsub (htAt hyt)
  obtain ⟨A, hAC, hsub⟩ := hcover hfin.toFinset (by simp)
  exact ⟨A, hAC, Subset.antisymm (fun x hx ↦ ⟨hsub (by simpa using hx), hx.2⟩)
    (Set.inter_subset_inter_left _ (Set.subset_sUnion_of_mem hAC))⟩

private lemma uniformCesaroConv_imp_sUnion_limit {T : Set (Set ℕ)}
    (hTF : T ⊆ cesaroFamily) (hT : IsChain (· ⊆ ·) T) (h3 : UniformCesaroConv T)
    {C : Set (Set ℕ)} (hCT : C ⊆ T) :
    ⋃₀ C ∈ cesaroFamily ∧ cesaroLimit (⋃₀ C) = unitSup (cesaroLimit '' C) := by
  classical
  by_cases hne : C.Nonempty
  · let v : ℝ := unitSup (cesaroLimit '' C)
    have himg_ne : (cesaroLimit '' C).Nonempty := hne.image cesaroLimit
    have hbdd : BddAbove (cesaroLimit '' C) :=
      ⟨1, by rintro _ ⟨X, _, rfl⟩; exact cesaroLimit_le_one X⟩
    have hv_eq : v = sSup (cesaroLimit '' C) := unitSup_of_nonempty himg_ne
    have htend : Tendsto (partialAvg (⋃₀ C)) atTop (𝓝 v) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨_, ⟨C₁, hC₁C, rfl⟩, hC₁_gt⟩ :=
        exists_lt_of_lt_csSup himg_ne (show v - ε / 2 < sSup (cesaroLimit '' C) by linarith)
      obtain ⟨Nε, hNε⟩ := h3 (ε / 2) (half_pos hε)
      refine ⟨Nε + 1, fun N hN ↦ ?_⟩
      obtain ⟨C₀, hC₀C, hinter₀⟩ := chain_sUnion_inter_Icc_eq_local hne (hT.mono hCT) N
      have hcomp : C₁ ⊆ C₀ ∨ C₀ ⊆ C₁ := by
        by_cases hEq : C₁ = C₀
        · exact Or.inl hEq.le
        · exact hT (hCT hC₁C) (hCT hC₀C) hEq
      let C₂ : Set ℕ := if C₁ ⊆ C₀ then C₀ else C₁
      have hC₂C : C₂ ∈ C := by
        dsimp [C₂]; split_ifs <;> assumption
      have hC₁C₂ : C₁ ⊆ C₂ := by
        dsimp [C₂]; split_ifs with h10
        · exact h10
        · exact Subset.rfl
      have hC₀C₂ : C₀ ⊆ C₂ := by
        dsimp [C₂]; split_ifs with h10
        · exact Subset.rfl
        · exact hcomp.resolve_left h10
      have hinter₂ : (⋃₀ C) ∩ Set.Icc 1 N = C₂ ∩ Set.Icc 1 N :=
        Subset.antisymm
          (hinter₀.subset.trans (Set.inter_subset_inter_left _ hC₀C₂))
          (Set.inter_subset_inter_left _ (Set.subset_sUnion_of_mem hC₂C))
      have havg_eq : partialAvg (⋃₀ C) N = partialAvg C₂ N :=
        partialAvg_eq_of_inter_Icc_eq hinter₂
      have hC₂_lo : cesaroLimit C₁ ≤ cesaroLimit C₂ :=
        cesaroLimit_mono (hTF (hCT hC₁C)) (hTF (hCT hC₂C)) hC₁C₂
      have hC₂_hi : cesaroLimit C₂ ≤ v :=
        le_unitSup hbdd (Set.mem_image_of_mem cesaroLimit hC₂C)
      have hC₂_avg := abs_lt.mp (hNε C₂ (hCT hC₂C) N (by omega))
      rw [Real.dist_eq, havg_eq, abs_lt]
      constructor <;> linarith
    exact mem_cesaroFamily_and_cesaroLimit_eq_of_tendsto htend
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Set.sUnion_empty, Set.image_empty, unitSup_empty]
    exact ⟨empty_mem_cesaroFamily, cesaroLimit_empty⟩

private lemma uniformCesaroConv_imp_uniformChainClosed {T : Set (Set ℕ)}
    (hTF : T ⊆ cesaroFamily) (hT : IsChain (· ⊆ ·) T) (h3 : UniformCesaroConv T) :
    UniformChainClosed T := by
  have hUnion : ∀ C ⊆ T, ⋃₀ C ∈ cesaroFamily ∧
      cesaroLimit (⋃₀ C) = unitSup (cesaroLimit '' C) := fun C hCT ↦
    uniformCesaroConv_imp_sUnion_limit hTF hT h3 hCT
  let Tc : Set (Set ℕ) := compl '' T
  have hTcF : Tc ⊆ cesaroFamily := by
    rintro _ ⟨A, hAT, rfl⟩; exact compl_mem_cesaroFamily (hTF hAT)
  have hTc : IsChain (· ⊆ ·) Tc := by
    rintro _ ⟨A, hAT, rfl⟩ _ ⟨B, hBT, rfl⟩ hne
    have hAB : A ≠ B := fun h ↦ hne (congrArg compl h)
    rcases hT hAT hBT hAB with hsub | hsup
    · exact Or.inr (Set.compl_subset_compl.mpr hsub)
    · exact Or.inl (Set.compl_subset_compl.mpr hsup)
  have h3c : UniformCesaroConv Tc := by
    intro ε hε
    obtain ⟨Nε, hNε⟩ := h3 ε hε
    refine ⟨Nε, ?_⟩
    rintro _ ⟨A, hAT, rfl⟩ N hN
    have hN1 : 1 ≤ N := by omega
    rw [partialAvg_compl hN1, cesaroLimit_compl (hTF hAT)]
    have hdiff : |(1 - partialAvg A N) - (1 - cesaroLimit A)| =
        |partialAvg A N - cesaroLimit A| := by
      rw [show (1 - partialAvg A N) - (1 - cesaroLimit A) = -(partialAvg A N - cesaroLimit A) by
        ring, abs_neg]
    rw [hdiff]
    exact hNε A hAT N hN
  have hInter : ∀ C ⊆ T, ⋂₀ C ∈ cesaroFamily ∧
      cesaroLimit (⋂₀ C) = unitInf (cesaroLimit '' C) := fun C hCT ↦ by
    have hCcTc : compl '' C ⊆ Tc := Set.image_mono hCT
    obtain ⟨hmem_u, hlim_u⟩ := uniformCesaroConv_imp_sUnion_limit hTcF hTc h3c hCcTc
    have heq : ⋂₀ C = (⋃₀ (compl '' C))ᶜ := by
      ext x; simp
    have hmem : ⋂₀ C ∈ cesaroFamily := heq ▸ compl_mem_cesaroFamily hmem_u
    have himg : cesaroLimit '' (compl '' C) = (fun x ↦ 1 - x) '' (cesaroLimit '' C) := by
      ext y; simp only [Set.mem_image]
      constructor
      · rintro ⟨_, ⟨A, hAC, rfl⟩, rfl⟩
        exact ⟨cesaroLimit A, ⟨A, hAC, rfl⟩, (cesaroLimit_compl (hTF (hCT hAC))).symm⟩
      · rintro ⟨_, ⟨A, hAC, rfl⟩, rfl⟩
        exact ⟨Aᶜ, ⟨A, hAC, rfl⟩, cesaroLimit_compl (hTF (hCT hAC))⟩
    have hbounds : ∀ x ∈ cesaroLimit '' C, 0 ≤ x ∧ x ≤ 1 := by
      rintro _ ⟨A, _, rfl⟩; exact ⟨cesaroLimit_nonneg A, cesaroLimit_le_one A⟩
    have hlim : cesaroLimit (⋂₀ C) = unitInf (cesaroLimit '' C) := by
      rw [heq, cesaroLimit_compl hmem_u, hlim_u, himg, unitSup_image_one_sub hbounds]
      ring
    exact ⟨hmem, hlim⟩
  refine ⟨?_, fun C hCT ↦ ⟨(hUnion C hCT).2, (hInter C hCT).2⟩⟩
  rintro B (⟨C, hCT, rfl⟩ | ⟨C, hCT, rfl⟩)
  · exact (hUnion C hCT).1
  · exact (hInter C hCT).1

/-- **Theorem `uniformconvergence` (`main.tex:390-396`)**: For any chain $\mathcal{T} \subseteq
\mathcal{F}$, `UniformChainClosed T`, `HasDenseChainExtension T`, and `UniformCesaroConv T` are
pairwise logically equivalent. -/
theorem uniformconvergence {T : Set (Set ℕ)} (hTF : T ⊆ cesaroFamily) (hT : IsChain (· ⊆ ·) T) :
    (UniformChainClosed T ↔ HasDenseChainExtension T) ∧
      (HasDenseChainExtension T ↔ UniformCesaroConv T) ∧
      (UniformChainClosed T ↔ UniformCesaroConv T) := by
  have h12 : UniformChainClosed T → HasDenseChainExtension T :=
    uniformChainClosed_imp_hasDenseChainExtension hTF hT
  have h23 : HasDenseChainExtension T → UniformCesaroConv T :=
    hasDenseChainExtension_imp_uniformCesaroConv
  have h31 : UniformCesaroConv T → UniformChainClosed T :=
    uniformCesaroConv_imp_uniformChainClosed hTF hT
  exact ⟨⟨h12, fun h2 ↦ h31 (h23 h2)⟩, ⟨h23, fun h3 ↦ h12 (h31 h3)⟩,
    ⟨fun h1 ↦ h23 (h12 h1), h31⟩⟩

/-- **"Moreover" conclusions of Theorem `uniformconvergence` (`main.tex:397-402`)**: Whenever
$\mathcal{U} \subseteq \mathcal{F}$ is a chain with $\nu(\mathcal{U})$ dense in $[0, 1]$, its
closure $\mathcal{U}_*$ satisfies `UniformChainClosed U_*`, $\nu(\mathcal{U}_*) = [0, 1]$, and
`UniformCesaroConv U_*`. -/
theorem uniformconvergence_moreover {U : Set (Set ℕ)} (hUF : U ⊆ cesaroFamily)
    (hU : IsChain (· ⊆ ·) U) (hdense : Set.Icc (0 : ℝ) 1 ⊆ closure (cesaroLimit '' U)) :
    UniformChainClosed (chainClosure U) ∧
      cesaroLimit '' chainClosure U = Set.Icc (0 : ℝ) 1 ∧
      UniformCesaroConv (chainClosure U) := by
  have hU_dense : HasDenseChainExtension U := ⟨U, hUF, hU, Subset.rfl, hdense⟩
  have hU_closed : UniformChainClosed U :=
    ((uniformconvergence hUF hU).1).mpr hU_dense
  have hUstar_F : chainClosure U ⊆ cesaroFamily := hU_closed.1
  have hUstar_chain : IsChain (· ⊆ ·) (chainClosure U) := (basicfacts_isChain hU).2.2
  have himg : cesaroLimit '' chainClosure U = Set.Icc (0 : ℝ) 1 := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨A, _, rfl⟩
      exact ⟨cesaroLimit_nonneg A, cesaroLimit_le_one A⟩
    · intro x hx
      let C_x : Set (Set ℕ) := {A ∈ U | cesaroLimit A ≤ x}
      let A_x : Set ℕ := ⋃₀ C_x
      have hCxU : C_x ⊆ U := fun _ h ↦ h.1
      have hAx_mem : A_x ∈ chainClosure U := Or.inl ⟨C_x, hCxU, rfl⟩
      have hAx_lim : cesaroLimit A_x = unitSup (cesaroLimit '' C_x) :=
        (hU_closed.2 C_x hCxU).1
      have hle : cesaroLimit A_x ≤ x := by
        rw [hAx_lim]
        refine unitSup_le hx.1 ?_
        rintro _ ⟨A, hA, rfl⟩
        exact hA.2
      have hge : x ≤ cesaroLimit A_x := by
        rcases eq_or_lt_of_le hx.1 with hx0 | hx_pos
        · rw [← hx0]; exact cesaroLimit_nonneg A_x
        · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
          let δ : ℝ := min (ε / 2) (x / 2)
          have hδ_pos : 0 < δ := lt_min (half_pos hε) (half_pos hx_pos)
          have hδ_le_x : δ ≤ x := (min_le_right _ _).trans (by linarith)
          have hm_mem : x - δ ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [hx.2]⟩
          obtain ⟨y, ⟨A, hAU, rfl⟩, hdist⟩ :=
            Metric.mem_closure_iff.mp (hdense hm_mem) δ hδ_pos
          rw [Real.dist_eq, abs_lt] at hdist
          have hACx : A ∈ C_x := ⟨hAU, by linarith⟩
          have hbdd : BddAbove (cesaroLimit '' C_x) :=
            ⟨1, by rintro _ ⟨B, _, rfl⟩; exact cesaroLimit_le_one B⟩
          have hA_le : cesaroLimit A ≤ cesaroLimit A_x := by
            rw [hAx_lim]; exact le_unitSup hbdd (Set.mem_image_of_mem cesaroLimit hACx)
          have hδ_le_eps : δ ≤ ε / 2 := min_le_left _ _
          linarith
      exact ⟨A_x, hAx_mem, le_antisymm hle hge⟩
  have hUstar_dense : HasDenseChainExtension (chainClosure U) :=
    ⟨chainClosure U, hUstar_F, hUstar_chain, Subset.rfl, himg ▸ subset_closure⟩
  exact ⟨((uniformconvergence hUstar_F hUstar_chain).1).mpr hUstar_dense,
    himg, ((uniformconvergence hUstar_F hUstar_chain).2.1).mp hUstar_dense⟩

/-! ### Corollary `uniformconvergencesequence` -/

/-- Finite partial union $B_k := \bigcup_{i \le k} A_i$ of a sequence of sets. -/
@[expose] def partialUnion (A : ℕ → Set ℕ) (k : ℕ) : Set ℕ :=
  ⋃ i ≤ k, A i

lemma partialUnion_def (A : ℕ → Set ℕ) (k : ℕ) :
    partialUnion A k = ⋃ i ≤ k, A i := rfl

lemma partialUnion_eq_biUnion_Iic (A : ℕ → Set ℕ) (k : ℕ) :
    partialUnion A k = ⋃ i ∈ Finset.Iic k, A i := by
  ext x; simp [partialUnion_def]

lemma partialUnion_mono (A : ℕ → Set ℕ) {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    partialUnion A k₁ ⊆ partialUnion A k₂ := by
  intro x hx
  simp only [partialUnion_def, Set.mem_iUnion, exists_prop] at hx ⊢
  obtain ⟨i, hik, hxi⟩ := hx
  exact ⟨i, hik.trans h, hxi⟩

lemma partialUnion_mem_cesaroFamily {A : ℕ → Set ℕ}
    (hd : Pairwise fun i j ↦ Disjoint (A i) (A j))
    (hAF : ∀ k, A k ∈ cesaroFamily) (k : ℕ) :
    partialUnion A k ∈ cesaroFamily ∧
      cesaroLimit (partialUnion A k) = ∑ i ∈ Finset.Iic k, cesaroLimit (A i) := by
  rw [partialUnion_eq_biUnion_Iic]
  exact calFproperties_7 (Finset.Iic k) (fun a _ b _ hab ↦ hd hab) (fun i _ ↦ hAF i)

lemma iUnion_partialUnion (A : ℕ → Set ℕ) :
    (⋃ k, partialUnion A k) = ⋃ k, A k := by
  ext x
  simp only [Set.mem_iUnion, partialUnion_def, exists_prop]
  exact ⟨fun ⟨_, i, _, hxi⟩ ↦ ⟨i, hxi⟩, fun ⟨i, hxi⟩ ↦ ⟨i, i, le_rfl, hxi⟩⟩

/-- **Corollary `uniformconvergencesequence` (`main.tex:438-447`)**: For pairwise disjoint
$\{A_k\}_{k \in \mathbb{N}} \subseteq \mathcal{F}$ with partial unions
$B_k = \bigcup_{i \le k} A_i$, countable additivity $\bigcup_k A_k \in \mathcal{F}$ with
$\nu(\bigcup_k A_k) = \sum_{k=0}^\infty \nu(A_k)$ is equivalent to uniform convergence of
$\nu_N(B_k)$ to $\nu(B_k)$ across all $k$. -/
theorem uniformconvergencesequence {A : ℕ → Set ℕ}
    (hd : Pairwise fun i j ↦ Disjoint (A i) (A j))
    (hAF : ∀ k, A k ∈ cesaroFamily) :
    ((⋃ k, A k) ∈ cesaroFamily ∧ cesaroLimit (⋃ k, A k) = ∑' k, cesaroLimit (A k)) ↔
      (∀ ε : ℝ, 0 < ε → ∃ Nε : ℕ, ∀ N ≥ Nε, ∀ k : ℕ,
        |partialAvg (partialUnion A k) N - cesaroLimit (partialUnion A k)| < ε) := by
  let T : Set (Set ℕ) := Set.range (partialUnion A)
  have hTF : T ⊆ cesaroFamily := by
    rintro _ ⟨k, rfl⟩; exact (partialUnion_mem_cesaroFamily hd hAF k).1
  have hT : IsChain (· ⊆ ·) T := by
    rintro _ ⟨k₁, rfl⟩ _ ⟨k₂, rfl⟩ _
    rcases le_total k₁ k₂ with h12 | h21
    · exact Or.inl (partialUnion_mono A h12)
    · exact Or.inr (partialUnion_mono A h21)
  have hsum : Summable (fun k ↦ cesaroLimit (A k)) := (calFproperties_8.2 hd hAF).1
  have htsum_sup : unitSup (cesaroLimit '' T) = ∑' k, cesaroLimit (A k) := by
    refine le_antisymm (unitSup_le (tsum_nonneg fun k ↦ cesaroLimit_nonneg (A k)) ?_) ?_
    · rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
      rw [(partialUnion_mem_cesaroFamily hd hAF k).2,
        show Finset.Iic k = Finset.range (k + 1) by ext; simp]
      exact hsum.sum_le_tsum (Finset.range (k + 1)) fun j _ ↦ cesaroLimit_nonneg (A j)
    · have ht := ((hsum.hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)).congr fun k ↦ by
        change ∑ i ∈ Finset.range (k + 1), cesaroLimit (A i) = cesaroLimit (partialUnion A k)
        rw [(partialUnion_mem_cesaroFamily hd hAF k).2]; congr 1; ext x; simp
      refine le_of_tendsto ht (Eventually.of_forall fun k ↦ le_unitSup
        ⟨1, by rintro _ ⟨X, _, rfl⟩; exact cesaroLimit_le_one X⟩
        ⟨partialUnion A k, ⟨k, rfl⟩, rfl⟩)
  have hclosed_iff : UniformChainClosed T ↔
      (⋃ k, A k) ∈ cesaroFamily ∧ cesaroLimit (⋃ k, A k) = ∑' k, cesaroLimit (A k) := by
    constructor
    · intro h1
      have hsub : T ⊆ T := Subset.rfl
      have hmem : ⋃₀ T ∈ cesaroFamily := h1.1 (Or.inl ⟨T, hsub, rfl⟩)
      obtain ⟨hlim, _⟩ := h1.2 T hsub
      have hU_eq : ⋃₀ T = ⋃ k, A k := (Set.sUnion_range (partialUnion A)).trans
        (iUnion_partialUnion A)
      rw [hU_eq] at hmem hlim
      exact ⟨hmem, hlim.trans htsum_sup⟩
    · rintro ⟨hBmem, hBlim⟩
      have hU_case : ∀ C ⊆ T, ⋃₀ C ∈ cesaroFamily ∧
          cesaroLimit (⋃₀ C) = unitSup (cesaroLimit '' C) := by
        classical
        intro C hCT
        by_cases hne : C.Nonempty
        · by_cases hbdd : ∃ K : ℕ, ∀ k : ℕ, partialUnion A k ∈ C → k ≤ K
          · obtain ⟨K, hK⟩ := hbdd
            let S : Finset ℕ := (Finset.Iic K).filter (fun k ↦ partialUnion A k ∈ C)
            obtain ⟨X₀, hX₀C⟩ := hne
            obtain ⟨k₀, rfl⟩ := hCT hX₀C
            have hSne : S.Nonempty :=
              ⟨k₀, Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr (hK k₀ hX₀C), hX₀C⟩⟩
            let m : ℕ := S.max' hSne
            have hmC : partialUnion A m ∈ C := (Finset.mem_filter.mp (Finset.max'_mem S hSne)).2
            have heq : ⋃₀ C = partialUnion A m := by
              refine Subset.antisymm (Set.sUnion_subset ?_) (Set.subset_sUnion_of_mem hmC)
              intro X hXC
              obtain ⟨k, rfl⟩ := hCT hXC
              have hkS : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr (hK k hXC), hXC⟩
              exact partialUnion_mono A (Finset.le_max' S k hkS)
            have hmF : partialUnion A m ∈ cesaroFamily := hTF (hCT hmC)
            refine ⟨heq ▸ hmF, le_antisymm ?_ ?_⟩
            · rw [heq]
              exact le_unitSup ⟨1, by rintro _ ⟨X, _, rfl⟩; exact cesaroLimit_le_one X⟩
                (Set.mem_image_of_mem cesaroLimit hmC)
            · refine unitSup_le (cesaroLimit_nonneg _) ?_
              rintro _ ⟨X, hXC, rfl⟩
              rw [heq]
              exact cesaroLimit_mono (hTF (hCT hXC)) hmF
                ((Set.subset_sUnion_of_mem hXC).trans heq.subset)
          · push Not at hbdd
            have heq : ⋃₀ C = ⋃ k, A k := by
              refine Subset.antisymm ?_ ?_
              · rw [← iUnion_partialUnion, ← Set.sUnion_range]
                exact Set.sUnion_mono hCT
              · intro x hx
                obtain ⟨k₀, hxk₀⟩ := Set.mem_iUnion.mp hx
                obtain ⟨k, hkC, hk_gt⟩ := hbdd k₀
                exact Set.mem_sUnion.mpr ⟨partialUnion A k, hkC,
                  partialUnion_mono A hk_gt.le (Set.mem_iUnion₂.mpr ⟨k₀, le_rfl, hxk₀⟩)⟩
            have hsupC : unitSup (cesaroLimit '' C) = ∑' k, cesaroLimit (A k) := by
              refine le_antisymm ((unitSup_le (tsum_nonneg fun k ↦ cesaroLimit_nonneg (A k)) ?_)) ?_
              · rintro _ ⟨X, hXC, rfl⟩
                rw [← htsum_sup]
                exact le_unitSup ⟨1, by rintro _ ⟨Y, _, rfl⟩; exact cesaroLimit_le_one Y⟩
                  (Set.mem_image_of_mem cesaroLimit (hCT hXC))
              · have ht := ((hsum.hasSum.tendsto_sum_nat).comp
                    (tendsto_add_atTop_nat 1)).congr fun k ↦ by
                  change ∑ i ∈ Finset.range (k + 1), cesaroLimit (A i) =
                    cesaroLimit (partialUnion A k)
                  rw [(partialUnion_mem_cesaroFamily hd hAF k).2]; congr 1; ext x; simp
                refine le_of_tendsto ht (Eventually.of_forall fun k₀ ↦ ?_)
                obtain ⟨k, hkC, hk_gt⟩ := hbdd k₀
                exact (cesaroLimit_mono (hTF ⟨k₀, rfl⟩) (hTF (hCT hkC))
                  (partialUnion_mono A hk_gt.le)).trans
                  (le_unitSup ⟨1, by rintro _ ⟨Y, _, rfl⟩; exact cesaroLimit_le_one Y⟩
                    (Set.mem_image_of_mem cesaroLimit hkC))
            rw [heq, hsupC]
            exact ⟨hBmem, hBlim⟩
        · rw [Set.not_nonempty_iff_eq_empty.mp hne, Set.sUnion_empty, Set.image_empty,
            unitSup_empty]
          exact ⟨empty_mem_cesaroFamily, cesaroLimit_empty⟩
      have hI_case : ∀ C ⊆ T, ⋂₀ C ∈ cesaroFamily ∧
          cesaroLimit (⋂₀ C) = unitInf (cesaroLimit '' C) := by
        classical
        intro C hCT
        by_cases hne : C.Nonempty
        · have hex : ∃ k : ℕ, partialUnion A k ∈ C := by
            obtain ⟨X, hXC⟩ := hne
            obtain ⟨k, rfl⟩ := hCT hXC
            exact ⟨k, hXC⟩
          let k₀ : ℕ := Nat.find hex
          have hk₀C : partialUnion A k₀ ∈ C := Nat.find_spec hex
          have heq : ⋂₀ C = partialUnion A k₀ := by
            refine Subset.antisymm (Set.sInter_subset_of_mem hk₀C) (Set.subset_sInter ?_)
            intro X hXC
            obtain ⟨k, rfl⟩ := hCT hXC
            exact partialUnion_mono A (Nat.find_min' hex hXC)
          have hk₀F : partialUnion A k₀ ∈ cesaroFamily := hTF (hCT hk₀C)
          refine ⟨heq ▸ hk₀F, le_antisymm ?_ ?_⟩
          · refine le_unitInf (cesaroLimit_le_one _) ?_
            rintro _ ⟨X, hXC, rfl⟩
            rw [heq]
            exact cesaroLimit_mono hk₀F (hTF (hCT hXC))
              (heq.symm.subset.trans (Set.sInter_subset_of_mem hXC))
          · rw [heq]
            exact unitInf_le ⟨0, by rintro _ ⟨X, _, rfl⟩; exact cesaroLimit_nonneg X⟩
              (Set.mem_image_of_mem cesaroLimit hk₀C)
        · rw [Set.not_nonempty_iff_eq_empty.mp hne, Set.sInter_empty, Set.image_empty,
            unitInf_empty]
          exact ⟨univ_mem_cesaroFamily, cesaroLimit_univ⟩
      refine ⟨?_, fun C hCT ↦ ⟨(hU_case C hCT).2, (hI_case C hCT).2⟩⟩
      rintro B (⟨C, hCT, rfl⟩ | ⟨C, hCT, rfl⟩)
      · exact (hU_case C hCT).1
      · exact (hI_case C hCT).1
  have hunif_iff : UniformCesaroConv T ↔
      (∀ ε : ℝ, 0 < ε → ∃ Nε : ℕ, ∀ N ≥ Nε, ∀ k : ℕ,
        |partialAvg (partialUnion A k) N - cesaroLimit (partialUnion A k)| < ε) := by
    constructor
    · intro h3 ε hε
      obtain ⟨Nε, hNε⟩ := h3 ε hε
      exact ⟨Nε + 1, fun N hN k ↦ hNε (partialUnion A k) ⟨k, rfl⟩ N (by omega)⟩
    · intro h2 ε hε
      obtain ⟨Nε, hNε⟩ := h2 ε hε
      refine ⟨Nε, ?_⟩
      rintro _ ⟨k, rfl⟩ N hN
      exact hNε N hN.le k
  exact hclosed_iff.symm.trans (((uniformconvergence hTF hT).2.2).trans hunif_iff)

/-- **"Moreover" conclusion of Corollary `uniformconvergencesequence` (`main.tex:448`)**:
whenever countable additivity holds on $\{A_k\}$ and uniform convergence holds on the partial
unions $B_k$ with threshold $N_\varepsilon$, every $N \ge N_\varepsilon$ satisfies
$|\nu_N(\bigcup_{k=0}^\infty A_k) - \nu(\bigcup_{k=0}^\infty A_k)| \le \varepsilon$. -/
theorem uniformconvergencesequence_moreover {A : ℕ → Set ℕ}
    (hd : Pairwise fun i j ↦ Disjoint (A i) (A j))
    (hAF : ∀ k, A k ∈ cesaroFamily)
    (hadd : (⋃ k, A k) ∈ cesaroFamily ∧ cesaroLimit (⋃ k, A k) = ∑' k, cesaroLimit (A k))
    {ε : ℝ} {Nε : ℕ}
    (hNε : ∀ N ≥ Nε, ∀ k : ℕ,
      |partialAvg (partialUnion A k) N - cesaroLimit (partialUnion A k)| < ε) :
    ∀ N ≥ Nε, |partialAvg (⋃ k, A k) N - cesaroLimit (⋃ k, A k)| ≤ ε := by
  obtain ⟨_, hBlim⟩ := hadd
  have hsum : Summable (fun k ↦ cesaroLimit (A k)) := (calFproperties_8.2 hd hAF).1
  intro N hN
  let B : Set ℕ := ⋃ k, A k
  have hfin : (B ∩ Set.Icc 1 N).Finite := (Set.finite_Icc 1 N).subset Set.inter_subset_right
  have hcover : ∀ F : Finset ℕ, (F : Set ℕ) ⊆ B → ∃ K : ℕ, (F : Set ℕ) ⊆ partialUnion A K := by
    intro F hFB
    induction F using Finset.induction_on with
    | empty => exact ⟨0, by simp⟩
    | @insert x t hxt ih =>
        obtain ⟨kx, hxk⟩ :=
          Set.mem_iUnion.mp (hFB (Finset.mem_coe.mpr (Finset.mem_insert_self x t)))
        obtain ⟨kt, hkt⟩ := ih ((Finset.coe_subset.mpr (Finset.subset_insert x t)).trans hFB)
        refine ⟨max kx kt, fun y hy ↦ ?_⟩
        rcases Finset.mem_insert.mp (Finset.mem_coe.mp hy) with hxy | hyt
        · rw [hxy]
          exact partialUnion_mono A (le_max_left kx kt) (Set.mem_iUnion₂.mpr ⟨kx, le_rfl, hxk⟩)
        · exact partialUnion_mono A (le_max_right kx kt) (hkt hyt)
  obtain ⟨K, hK⟩ := hcover hfin.toFinset (by simp [B])
  have havg_eq : ∀ k ≥ K, partialAvg B N = partialAvg (partialUnion A k) N := by
    intro k hk
    refine partialAvg_eq_of_inter_Icc_eq (Subset.antisymm ?_ ?_)
    · intro x hx
      exact ⟨partialUnion_mono A hk (hK (by simpa using hx)), hx.2⟩
    · refine Set.inter_subset_inter_left _ ?_
      dsimp [B]
      rw [← iUnion_partialUnion]
      exact Set.subset_iUnion (partialUnion A) k
  have htend_lim : Tendsto (fun k ↦ cesaroLimit (partialUnion A k)) atTop (𝓝 (cesaroLimit B)) := by
    rw [hBlim]
    exact ((hsum.hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)).congr fun k ↦ by
      change ∑ i ∈ Finset.range (k + 1), cesaroLimit (A i) = cesaroLimit (partialUnion A k)
      rw [(partialUnion_mem_cesaroFamily hd hAF k).2]; congr 1; ext x; simp
  have htend_dist : Tendsto (fun k ↦ |partialAvg B N - cesaroLimit (partialUnion A k)|)
      atTop (𝓝 |partialAvg B N - cesaroLimit B|) :=
    (tendsto_const_nhds.sub htend_lim).abs
  refine le_of_tendsto htend_dist (eventually_atTop.mpr ⟨K, fun k hk ↦ ?_⟩)
  rw [havg_eq k hk]
  exact (hNε N hN k).le

/-! ### Corollary `maximal_chains` -/

private def chainLowerGap (U : Set (Set ℕ)) (k : ℕ) : Set ℕ :=
  ⋃₀ {A ∈ U | k ∉ A}

private def chainUpperGap (U : Set (Set ℕ)) (k : ℕ) : Set ℕ :=
  ⋂₀ {A ∈ U | k ∈ A}

private def chainAtom (U : Set (Set ℕ)) (k : ℕ) : Set ℕ :=
  chainUpperGap U k \ chainLowerGap U k

private lemma chainLowerGap_mem {U : Set (Set ℕ)}
    (hclosed : ∀ C ⊆ U, ⋃₀ C ∈ U ∧ ⋂₀ C ∈ U) (k : ℕ) :
    chainLowerGap U k ∈ U :=
  (hclosed {A ∈ U | k ∉ A} (fun _ h ↦ h.1)).1

private lemma chainUpperGap_mem {U : Set (Set ℕ)}
    (hclosed : ∀ C ⊆ U, ⋃₀ C ∈ U ∧ ⋂₀ C ∈ U) (k : ℕ) :
    chainUpperGap U k ∈ U :=
  (hclosed {A ∈ U | k ∈ A} (fun _ h ↦ h.1)).2

private lemma notMem_chainLowerGap (U : Set (Set ℕ)) (k : ℕ) :
    k ∉ chainLowerGap U k := by
  rintro ⟨A, ⟨_, hkA⟩, hkA'⟩
  exact hkA hkA'

private lemma mem_chainUpperGap (U : Set (Set ℕ)) (k : ℕ) :
    k ∈ chainUpperGap U k := fun _ ⟨_, hkA⟩ ↦ hkA

private lemma chainLowerGap_subset_chainUpperGap {U : Set (Set ℕ)}
    (hU : IsChain (· ⊆ ·) U) (hclosed : ∀ C ⊆ U, ⋃₀ C ∈ U ∧ ⋂₀ C ∈ U) (k : ℕ) :
    chainLowerGap U k ⊆ chainUpperGap U k := by
  by_cases hEq : chainLowerGap U k = chainUpperGap U k
  · exact hEq.le
  · rcases hU (chainLowerGap_mem hclosed k) (chainUpperGap_mem hclosed k) hEq with hsub | hsup
    · exact hsub
    · exact (notMem_chainLowerGap U k (hsup (mem_chainUpperGap U k))).elim

private lemma mem_chainAtom_self (U : Set (Set ℕ)) (k : ℕ) :
    k ∈ chainAtom U k :=
  ⟨mem_chainUpperGap U k, notMem_chainLowerGap U k⟩

private lemma subset_chainLowerGap_or_chainUpperGap_subset {U : Set (Set ℕ)}
    {A : Set ℕ} (hAU : A ∈ U) (k : ℕ) :
    A ⊆ chainLowerGap U k ∨ chainUpperGap U k ⊆ A := by
  by_cases hk : k ∈ A
  · exact Or.inr (Set.sInter_subset_of_mem ⟨hAU, hk⟩)
  · exact Or.inl (Set.subset_sUnion_of_mem ⟨hAU, hk⟩)

private lemma chainGap_eq_or_eq_of_between {U : Set (Set ℕ)}
    {A : Set ℕ} (hAU : A ∈ U) {k : ℕ}
    (hlo : chainLowerGap U k ⊆ A) (hhi : A ⊆ chainUpperGap U k) :
    A = chainLowerGap U k ∨ A = chainUpperGap U k := by
  rcases subset_chainLowerGap_or_chainUpperGap_subset hAU k with h1 | h2
  · exact Or.inl (Subset.antisymm h1 hlo)
  · exact Or.inr (Subset.antisymm hhi h2)

private lemma chainAtom_eq_of_mem {U : Set (Set ℕ)}
    (hU : IsChain (· ⊆ ·) U) (hclosed : ∀ C ⊆ U, ⋃₀ C ∈ U ∧ ⋂₀ C ∈ U)
    {k k' : ℕ} (hk' : k' ∈ chainAtom U k) :
    chainLowerGap U k' = chainLowerGap U k ∧
      chainUpperGap U k' = chainUpperGap U k ∧
      chainAtom U k' = chainAtom U k := by
  have hB_le : chainLowerGap U k ⊆ chainLowerGap U k' :=
    Set.subset_sUnion_of_mem ⟨chainLowerGap_mem hclosed k, hk'.2⟩
  have hC_le : chainUpperGap U k' ⊆ chainUpperGap U k :=
    Set.sInter_subset_of_mem ⟨chainUpperGap_mem hclosed k, hk'.1⟩
  have hBC' : chainLowerGap U k' ⊆ chainUpperGap U k' :=
    chainLowerGap_subset_chainUpperGap hU hclosed k'
  have hB_eq : chainLowerGap U k' = chainLowerGap U k := by
    rcases chainGap_eq_or_eq_of_between (chainLowerGap_mem hclosed k')
      hB_le (hBC'.trans hC_le) with h1 | h2
    · exact h1
    · exact (notMem_chainLowerGap U k' (h2 ▸ hk'.1)).elim
  have hC_eq : chainUpperGap U k' = chainUpperGap U k := by
    rcases chainGap_eq_or_eq_of_between (chainUpperGap_mem hclosed k')
      (hB_le.trans hBC') hC_le with h1 | h2
    · exact (hk'.2 (h1 ▸ mem_chainUpperGap U k')).elim
    · exact h2
  exact ⟨hB_eq, hC_eq, by simp [chainAtom, hB_eq, hC_eq]⟩

private lemma chainUpperGap_subset_chainLowerGap_of_notMem {U : Set (Set ℕ)}
    (hU : IsChain (· ⊆ ·) U) (hclosed : ∀ C ⊆ U, ⋃₀ C ∈ U ∧ ⋂₀ C ∈ U)
    {k k' : ℕ} (hnot : k' ∉ chainAtom U k) :
    chainUpperGap U k ⊆ chainLowerGap U k' ∨ chainUpperGap U k' ⊆ chainLowerGap U k := by
  rcases subset_chainLowerGap_or_chainUpperGap_subset (chainLowerGap_mem hclosed k') k with h1 | h2
  · rcases subset_chainLowerGap_or_chainUpperGap_subset
      (chainUpperGap_mem hclosed k') k with h3 | h4
    · exact Or.inr h3
    · have hBC : chainLowerGap U k ⊆ chainUpperGap U k :=
        chainLowerGap_subset_chainUpperGap hU hclosed k
      rcases chainGap_eq_or_eq_of_between (chainLowerGap_mem hclosed k)
        h1 (hBC.trans h4) with hB | hB
      · rcases chainGap_eq_or_eq_of_between (chainUpperGap_mem hclosed k)
          (h1.trans hBC) h4 with hC | hC
        · exact (notMem_chainLowerGap U k (h1 (hC ▸ mem_chainUpperGap U k))).elim
        · have hatom : chainAtom U k = chainAtom U k' := by
            simp [chainAtom, hB, hC]
          exact (hnot (hatom ▸ mem_chainAtom_self U k')).elim
      · exact (notMem_chainLowerGap U k (hB.symm ▸ h4 (mem_chainUpperGap U k))).elim
  · exact Or.inl h2

/-- **Corollary `maximal_chains` (`main.tex:469-471`)**: A chain $\mathcal{T} \subseteq
\mathcal{F}$ satisfies the equivalent conditions of Theorem `uniformconvergence` if and only if
there exists a maximal chain $\mathcal{U}_{**} \subseteq \mathcal{F}$ in $\mathcal{P}(\mathbb{N})$
containing $\mathcal{T}$ such that $\nu(\mathcal{U}_{**}) = [0, 1]$. -/
theorem maximal_chains {T : Set (Set ℕ)} (hTF : T ⊆ cesaroFamily) (hT : IsChain (· ⊆ ·) T) :
    UniformChainClosed T ↔
      ∃ U_max : Set (Set ℕ), IsChain (· ⊆ ·) U_max ∧
        (∀ V : Set (Set ℕ), IsChain (· ⊆ ·) V → U_max ⊆ V → U_max = V) ∧
        U_max ⊆ cesaroFamily ∧ T ⊆ U_max ∧
        cesaroLimit '' U_max = Set.Icc (0 : ℝ) 1 := by
  classical
  constructor
  · intro h1
    obtain ⟨U, hUF, hU, hTU, hdense⟩ :=
      ((uniformconvergence hTF hT).1).mp h1
    obtain ⟨_, himg_Ustar, _⟩ := uniformconvergence_moreover hUF hU hdense
    let Ustar : Set (Set ℕ) := chainClosure U
    have hUstar_F : Ustar ⊆ cesaroFamily :=
      (((uniformconvergence hUF hU).1).mpr ⟨U, hUF, hU, Subset.rfl, hdense⟩).1
    have hUstar_chain : IsChain (· ⊆ ·) Ustar := (basicfacts_isChain hU).2.2
    have hUstar_closed : ∀ C ⊆ Ustar, ⋃₀ C ∈ Ustar ∧ ⋂₀ C ∈ Ustar :=
      fun _ hC ↦ basicfacts_closed hU hC
    let B : ℕ → Set ℕ := chainLowerGap Ustar
    let C : ℕ → Set ℕ := chainUpperGap Ustar
    let D : ℕ → Set ℕ := chainAtom Ustar
    let seg : ℕ → ℕ → Set ℕ := fun k m ↦ B k ∪ {x ∈ D k | x ≤ m}
    let Umax : Set (Set ℕ) :=
      Ustar ∪ {E : Set ℕ | ∃ k : ℕ, ∃ m ∈ D k, E = seg k m}
    have hseg_mem_F : ∀ k m : ℕ, seg k m ∈ cesaroFamily := fun k m ↦ by
      have hfin : {x ∈ D k | x ≤ m}.Finite :=
        (Set.finite_Iic m).subset fun _ h ↦ h.2
      dsimp [seg]
      rw [Set.union_comm]
      exact union_mem_cesaroFamily_of_null (finite_mem_nullSets hfin)
        (hUstar_F (chainLowerGap_mem hUstar_closed k))
    refine ⟨Umax, ?_, ?_, ?_, ?_, ?_⟩
    · have hseg_Ustar : ∀ (E : Set ℕ) (k m : ℕ), E ∈ Ustar → m ∈ D k →
          E ⊆ seg k m ∨ seg k m ⊆ E := by
        intro E k m hEU _
        rcases subset_chainLowerGap_or_chainUpperGap_subset hEU k with hsub | hsup
        · exact Or.inl (hsub.trans Set.subset_union_left)
        · refine Or.inr (Set.union_subset ?_ ?_)
          · exact (chainLowerGap_subset_chainUpperGap hUstar_chain hUstar_closed k).trans hsup
          · exact Set.Subset.trans (fun _ hx ↦ hx.1.1) hsup
      rintro E (hEU | ⟨k, m, hm, rfl⟩) F (hFU | ⟨k', m', hm', rfl⟩) hne
      · exact hUstar_chain hEU hFU hne
      · exact hseg_Ustar E k' m' hEU hm'
      · exact (hseg_Ustar F k m hFU hm).symm
      · by_cases hk' : k' ∈ D k
        · obtain ⟨hB_eq, _, hD_eq⟩ := chainAtom_eq_of_mem hUstar_chain hUstar_closed hk'
          have hB_eq' : B k' = B k := hB_eq
          have hD_eq' : D k' = D k := hD_eq
          rcases le_total m m' with hle | hle
          · left
            dsimp [seg]
            rw [hB_eq', hD_eq']
            exact Set.union_subset_union_right _ fun x ⟨hxD, hxm⟩ ↦ ⟨hxD, hxm.trans hle⟩
          · right
            dsimp [seg]
            rw [hB_eq', hD_eq']
            exact Set.union_subset_union_right _ fun x ⟨hxD, hxm⟩ ↦ ⟨hxD, hxm.trans hle⟩
        · rcases chainUpperGap_subset_chainLowerGap_of_notMem hUstar_chain hUstar_closed hk' with
            h12 | h21
          · left
            refine Set.union_subset ?_ ?_
            · exact ((chainLowerGap_subset_chainUpperGap hUstar_chain hUstar_closed k).trans
                h12).trans Set.subset_union_left
            · exact Set.Subset.trans (Set.Subset.trans (fun _ hx ↦ hx.1.1) h12)
                Set.subset_union_left
          · right
            refine Set.union_subset ?_ ?_
            · exact ((chainLowerGap_subset_chainUpperGap hUstar_chain hUstar_closed k').trans
                h21).trans Set.subset_union_left
            · exact Set.Subset.trans (Set.Subset.trans (fun _ hx ↦ hx.1.1) h21)
                Set.subset_union_left
    · intro V hV hUV
      refine Subset.antisymm hUV fun E hEV ↦ ?_
      by_cases hall : ∀ k ∈ E, C k ⊆ E
      · have hEq : E = ⋃₀ (C '' E) := by
          refine Subset.antisymm (fun k hkE ↦ Set.mem_sUnion.mpr ⟨C k, ⟨k, hkE, rfl⟩,
            mem_chainUpperGap Ustar k⟩) (Set.sUnion_subset ?_)
          rintro _ ⟨k, hkE, rfl⟩
          exact hall k hkE
        have hCE : C '' E ⊆ Ustar := by
          rintro _ ⟨k, _, rfl⟩; exact chainUpperGap_mem hUstar_closed k
        exact Or.inl (hEq ▸ (hUstar_closed (C '' E) hCE).1)
      · push Not at hall
        obtain ⟨k, hkE, hnotCk⟩ := hall
        have hBkV : B k ∈ V := hUV (Or.inl (chainLowerGap_mem hUstar_closed k))
        have hCkV : C k ∈ V := hUV (Or.inl (chainUpperGap_mem hUstar_closed k))
        have hBkE : B k ⊆ E := by
          by_cases hEq : B k = E
          · exact hEq.le
          · rcases hV hBkV hEV hEq with hsub | hsup
            · exact hsub
            · exact (notMem_chainLowerGap Ustar k (hsup hkE)).elim
        have hECk : E ⊆ C k := by
          by_cases hEq : E = C k
          · exact hEq.le
          · rcases hV hEV hCkV hEq with hsub | hsup
            · exact hsub
            · exact (hnotCk hsup).elim
        let F : Set ℕ := E \ B k
        have hFDk : F ⊆ D k := fun x ⟨hxE, hxB⟩ ↦ ⟨hECk hxE, hxB⟩
        have hkF : k ∈ F := ⟨hkE, notMem_chainLowerGap Ustar k⟩
        have hF_ne_Dk : F ≠ D k := by
          intro hEq
          have hECk' : E = C k := by
            have h1 : B k ∪ F = E := Set.union_sdiff_cancel hBkE
            have h2 : B k ∪ D k = C k :=
              Set.union_sdiff_cancel
                (chainLowerGap_subset_chainUpperGap hUstar_chain hUstar_closed k)
            rw [← h1, hEq, h2]
          exact hnotCk hECk'.ge
        have hdiff_ne : (D k \ F).Nonempty := by
          by_contra hemp
          rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
          exact hF_ne_Dk (Subset.antisymm hFDk hemp)
        let y : ℕ := Nat.find hdiff_ne
        have hy_spec : y ∈ D k ∧ y ∉ F := Nat.find_spec hdiff_ne
        have hF_lt_y : ∀ x ∈ F, x < y := by
          intro x hxF
          by_contra hge
          rw [not_lt] at hge
          have hne_xy : y ≠ x := fun hxy ↦ hy_spec.2 (hxy ▸ hxF)
          have hlt_yx : y < x := lt_of_le_of_ne hge hne_xy
          have hsegV : seg k y ∈ V := hUV (Or.inr ⟨k, y, hy_spec.1, rfl⟩)
          have hnot_seg_E : ¬ (seg k y ⊆ E) := by
            intro hsub
            have hyE : y ∈ E := hsub (Or.inr ⟨hy_spec.1, le_rfl⟩)
            exact hy_spec.2 ⟨hyE, hy_spec.1.2⟩
          have hnot_E_seg : ¬ (E ⊆ seg k y) := by
            intro hsub
            rcases hsub hxF.1 with hxB | ⟨_, hxy⟩
            · exact hxF.2 hxB
            · exact not_lt_of_ge hxy hlt_yx
          by_cases hEq : E = seg k y
          · exact hnot_E_seg hEq.le
          · rcases hV hEV hsegV hEq with h1 | h2
            · exact hnot_E_seg h1
            · exact hnot_seg_E h2
        have hF_fin : F.Finite := (Set.finite_Iio y).subset fun x hxF ↦ hF_lt_y x hxF
        let S_F : Finset ℕ := hF_fin.toFinset
        have hSF_ne : S_F.Nonempty := ⟨k, hF_fin.mem_toFinset.mpr hkF⟩
        let m : ℕ := S_F.max' hSF_ne
        have hmF : m ∈ F := hF_fin.mem_toFinset.mp (Finset.max'_mem S_F hSF_ne)
        have hF_eq : F = {z ∈ D k | z ≤ m} := by
          ext z
          simp only [Set.mem_ofPred_eq]
          refine ⟨fun hzF ↦ ⟨hFDk hzF, Finset.le_max' S_F z (hF_fin.mem_toFinset.mpr hzF)⟩, ?_⟩
          rintro ⟨hzD, hzm⟩
          by_contra hzF
          have hy_le : y ≤ z := Nat.find_min' hdiff_ne ⟨hzD, hzF⟩
          have hm_lt : m < y := hF_lt_y m hmF
          omega
        have hE_eq : E = seg k m := by
          dsimp [seg]
          rw [← hF_eq]
          exact (Set.union_sdiff_cancel hBkE).symm
        exact Or.inr ⟨k, m, hFDk hmF, hE_eq⟩
    · rintro E (hEU | ⟨k, m, _, rfl⟩)
      · exact hUstar_F hEU
      · exact hseg_mem_F k m
    · exact hTU.trans ((subset_chainClosure U).trans Set.subset_union_left)
    · refine Subset.antisymm ?_ ?_
      · rintro _ ⟨E, _, rfl⟩
        exact ⟨cesaroLimit_nonneg E, cesaroLimit_le_one E⟩
      · rw [← himg_Ustar]
        exact Set.image_mono Set.subset_union_left
  · rintro ⟨Umax, hUmax_chain, _, hUmax_F, hTUmax, himg⟩
    exact ((uniformconvergence hTF hT).1).mpr
      ⟨Umax, hUmax_F, hUmax_chain, hTUmax, himg ▸ subset_closure⟩

end Papers.arxiv_2107_01020
