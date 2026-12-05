module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bjørn Kjos-Hanssen, David J. Webb,
   "KL-randomness and effective dimension under strong reducibility", arXiv:2104.13511,
   https://arxiv.org/abs/2104.13511. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_13511.Defs
public import Papers.arxiv_2104_13511.DoubleSegment

import PaperLib.Computability.Simple.Cohesive

/-!
# Arithmetical Dimension Hierarchy Collapse and Separation Theorems

This module formalizes the arithmetical dimension hierarchy theorems from Section 3 of Bjørn
Kjos-Hanssen and David J. Webb, *KL-randomness and effective dimension under strong reducibility*
(`arXiv:2104.13511`):

- Collapse of $\Sigma^0_n$ and $\Delta^0_n$ dimensions for both `dimIS` (`main.tex:317-318`) and
  `dimSI` (`\ref{sigeqdelsi}`), including relativized versions for arbitrary oracle `Z`.
- Separation of $\Pi^0_n$ and $\Delta^0_n$ dimensions for all `n ≥ 1` (`\ref{pidelsepsi}` repaired
  to `1 ≤ n`, and the repaired `main.tex:416` separation `dimIS Δ⁰ₙ = 1` vs `dimIS Π⁰ₙ = 0`).
- Lemma `\ref{piim}` and separation of $\Delta^0_{n+1}$ and $\Pi^0_n$ dimensions for all `n ≥ 1`
  (`\ref{pidelsepsin+1}` and `\ref{pidelsepisn+1}`).

## Main declarations

- `Papers.arxiv_2104_13511.dimIS_sigma_eq_dimIS_delta_rel`,
  `Papers.arxiv_2104_13511.dimIS_sigma_eq_dimIS_delta`,
  `Papers.arxiv_2104_13511.dimSI_sigma_eq_dimSI_delta_rel`,
  `Papers.arxiv_2104_13511.dimSI_sigma_eq_dimSI_delta`.
- `Papers.arxiv_2104_13511.pi_delta_si_separation`,
  `Papers.arxiv_2104_13511.pi_delta_is_separation`,
  `Papers.arxiv_2104_13511.exists_delta_succ_pi_immune`,
  `Papers.arxiv_2104_13511.delta_succ_pi_si_separation`,
  `Papers.arxiv_2104_13511.pi_delta_succ_is_separation`.

## Source correspondence

Corresponds to Section 3 of `main.tex` (`arXiv:2104.13511`):
- `main.tex:317-318` and `` (line 333).
- `` (lines 400–413), `main.tex:416`, `` (line 421),
  `` (line 427), and `` (line 435).

## Formalization Notes

See `README.md#formalization-notes` and `Papers/arxiv_2104_13511/SourceCounterexamples.lean`
for statement repairs to `\ref{pidelsepsi}` (`n ≥ 1`, failing at `n = 0`) and `main.tex:416`
(where `Π⁰ₙ` and `Δ⁰ₙ` were written in reversed order).
-/

@[expose] public section

namespace Papers.arxiv_2104_13511

section SigmaDeltaCollapse

/-- Relativized `is`-dimension collapse: for every oracle `Z : Set ℕ`, `A : ℕ → Bool`, and
`n : ℕ`, `dimIS (Set.infiniteSigmaClass Z n) A = dimIS (Set.infiniteDeltaClass Z n) A`. -/
theorem dimIS_sigma_eq_dimIS_delta_rel (Z : Set ℕ) (A : ℕ → Bool) (n : ℕ) :
    dimIS (Set.infiniteSigmaClass Z n) A = dimIS (Set.infiniteDeltaClass Z n) A := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hEq : Set.infiniteSigmaClass Z 0 = Set.infiniteDeltaClass Z 0 := by
      ext N
      simp [TauCeti.ArithmeticalHierarchy.isDelta_zero_iff]
    rw [hEq]
  · refine le_antisymm ?_ ?_
    · exact dimIS_anti (Set.infiniteDeltaClass_subset_infiniteSigmaClass Z n)
        ⟨Set.univ, Set.univ_mem_infiniteDeltaClass Z n⟩ (fun _ hN ↦ hN.1) A
    · rw [dimIS_def, dimIS_def]
      refine le_csInf ⟨_, Set.univ,
        (Set.infiniteDeltaClass_subset_infiniteSigmaClass Z n)
          (Set.univ_mem_infiniteDeltaClass Z n), rfl⟩ ?_
      rintro _ ⟨N, hN, rfl⟩
      obtain ⟨C, hCN, hCinf, hCdelta⟩ := Set.exists_isDelta_subset_of_isSigma hn hN.1 hN.2
      have hCmem : C ∈ Set.infiniteDeltaClass Z n := ⟨hCinf, hCdelta⟩
      have hle_sup : sSup (prefixComplexityRatio A '' (C \ {0})) ≤
          sSup (prefixComplexityRatio A '' (N \ {0})) := by
        obtain ⟨k, hk⟩ := (hCinf.sdiff (Set.finite_singleton 0)).nonempty
        refine csSup_le ⟨prefixComplexityRatio A k, k, hk, rfl⟩ ?_
        rintro _ ⟨m, ⟨hmC, hm0⟩, rfl⟩
        exact le_csSup (bddAbove_prefixComplexityRatio_image A (N \ {0}))
          ⟨m, ⟨hCN hmC, hm0⟩, rfl⟩
      have hinf_le : sInf ((fun M : Set ℕ ↦ sSup (prefixComplexityRatio A '' (M \ {0}))) ''
          Set.infiniteDeltaClass Z n) ≤ sSup (prefixComplexityRatio A '' (C \ {0})) :=
        csInf_le ⟨0, by
          rintro _ ⟨M, hM, rfl⟩
          exact zero_le_sSup_prefixComplexityRatio hM.1⟩ ⟨C, hCmem, rfl⟩
      exact hinf_le.trans hle_sup

/-- Inescapable-dimension collapse over the empty oracle: for all `A : ℕ → Bool` and `n : ℕ`,
`dimIS (Set.infiniteSigmaClass ∅ n) A = dimIS (Set.infiniteDeltaClass ∅ n) A`. -/
theorem dimIS_sigma_eq_dimIS_delta (A : ℕ → Bool) (n : ℕ) :
    dimIS (Set.infiniteSigmaClass ∅ n) A = dimIS (Set.infiniteDeltaClass ∅ n) A :=
  dimIS_sigma_eq_dimIS_delta_rel ∅ A n

/-- Relativized `si`-dimension collapse: for every oracle `Z : Set ℕ`, `A : ℕ → Bool`, and
`n : ℕ`, `dimSI (Set.infiniteSigmaClass Z n) A = dimSI (Set.infiniteDeltaClass Z n) A`. -/
theorem dimSI_sigma_eq_dimSI_delta_rel (Z : Set ℕ) (A : ℕ → Bool) (n : ℕ) :
    dimSI (Set.infiniteSigmaClass Z n) A = dimSI (Set.infiniteDeltaClass Z n) A := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hEq : Set.infiniteSigmaClass Z 0 = Set.infiniteDeltaClass Z 0 := by
      ext N
      simp [TauCeti.ArithmeticalHierarchy.isDelta_zero_iff]
    rw [hEq]
  · refine le_antisymm ?_ ?_
    · rw [dimSI_def, dimSI_def]
      refine csSup_le ⟨_, Set.univ,
        (Set.infiniteDeltaClass_subset_infiniteSigmaClass Z n)
          (Set.univ_mem_infiniteDeltaClass Z n), rfl⟩ ?_
      rintro _ ⟨N, hN, rfl⟩
      obtain ⟨C, hCN, hCinf, hCdelta⟩ := Set.exists_isDelta_subset_of_isSigma hn hN.1 hN.2
      have hCmem : C ∈ Set.infiniteDeltaClass Z n := ⟨hCinf, hCdelta⟩
      have h_inf_le : sInf (prefixComplexityRatio A '' (N \ {0})) ≤
          sInf (prefixComplexityRatio A '' (C \ {0})) := by
        obtain ⟨k, hk⟩ := (hCinf.sdiff (Set.finite_singleton 0)).nonempty
        refine le_csInf ⟨prefixComplexityRatio A k, k, hk, rfl⟩ ?_
        rintro _ ⟨m, ⟨hmC, hm0⟩, rfl⟩
        exact csInf_le (bddBelow_prefixComplexityRatio_image A (N \ {0}))
          ⟨m, ⟨hCN hmC, hm0⟩, rfl⟩
      exact h_inf_le.trans (le_csSup ⟨1, by
        rintro _ ⟨M, hM, rfl⟩
        exact sInf_prefixComplexityRatio_le_one hM.1⟩ ⟨C, hCmem, rfl⟩)
    · exact dimSI_mono (Set.infiniteDeltaClass_subset_infiniteSigmaClass Z n)
        ⟨Set.univ, Set.univ_mem_infiniteDeltaClass Z n⟩ (fun _ hN ↦ hN.1) A

/-- Complex-packing-type `si`-dimension collapse over the empty oracle: for all `A : ℕ → Bool`
and `n : ℕ`, `dimSI (Set.infiniteSigmaClass ∅ n) A = dimSI (Set.infiniteDeltaClass ∅ n) A`. -/
theorem dimSI_sigma_eq_dimSI_delta (A : ℕ → Bool) (n : ℕ) :
    dimSI (Set.infiniteSigmaClass ∅ n) A = dimSI (Set.infiniteDeltaClass ∅ n) A :=
  dimSI_sigma_eq_dimSI_delta_rel ∅ A n

end SigmaDeltaCollapse

section HierarchySeparations

/-- Separation of `Π⁰ₙ` and `Δ⁰ₙ` `si`-dimensions: for every `n ≥ 1`, there exists `A : ℕ → Bool`
with `dimSI (Set.infinitePiClass ∅ n) A = 1` and `dimSI (Set.infiniteDeltaClass ∅ n) A = 0`. -/
theorem pi_delta_si_separation {n : ℕ} (hn : 1 ≤ n) :
    ∃ A : ℕ → Bool,
      dimSI (Set.infinitePiClass ∅ n) A = 1 ∧ dimSI (Set.infiniteDeltaClass ∅ n) A = 0 := by
  obtain ⟨S₀, hS₀_inf, hS₀_pi, hS₀_imm⟩ := Set.exists_isPi_and_classImmune_delta ∅ hn
  exact exists_dimSI_eq_one_and_dimSI_eq_zero
    (fun _ hN ↦ hN.1) (isFiniteRemovalClosed_infinitePiClass ∅ n)
    (isComputableBoundImageClosed_infinitePiClass ∅ n)
    ⟨Set.univ, Set.univ_mem_infiniteDeltaClass ∅ n⟩ (fun _ hN ↦ hN.1)
    (isFiniteRemovalClosed_infiniteDeltaClass ∅ n)
    (isComputableBoundImageClosed_infiniteDeltaClass ∅ n)
    ⟨hS₀_inf, hS₀_pi⟩ hS₀_imm

/-- Separation of `Δ⁰ₙ` and `Π⁰ₙ` `is`-dimensions: for every `n ≥ 1`, there exists `B : ℕ → Bool`
with `dimIS (Set.infiniteDeltaClass ∅ n) B = 1` and `dimIS (Set.infinitePiClass ∅ n) B = 0`. -/
theorem pi_delta_is_separation {n : ℕ} (hn : 1 ≤ n) :
    ∃ B : ℕ → Bool,
      dimIS (Set.infiniteDeltaClass ∅ n) B = 1 ∧ dimIS (Set.infinitePiClass ∅ n) B = 0 := by
  obtain ⟨S₀, hS₀_inf, hS₀_pi, hS₀_imm⟩ := Set.exists_isPi_and_classImmune_delta ∅ hn
  exact exists_dimIS_eq_one_and_dimIS_eq_zero
    (fun _ hN ↦ hN.1) (isFiniteRemovalClosed_infinitePiClass ∅ n)
    (isComputableBoundImageClosed_infinitePiClass ∅ n)
    ⟨Set.univ, Set.univ_mem_infiniteDeltaClass ∅ n⟩ (fun _ hN ↦ hN.1)
    (isFiniteRemovalClosed_infiniteDeltaClass ∅ n)
    (isComputableBoundImageClosed_infiniteDeltaClass ∅ n)
    ⟨hS₀_inf, hS₀_pi⟩ hS₀_imm

/-- Existence of `Π⁰ₙ`-immune infinite `Δ⁰_{n+1}` sets: for every `n ≥ 1`, there exists an
infinite `Δ⁰_{n+1}` set `S` that is `Π⁰ₙ`-immune. -/
theorem exists_delta_succ_pi_immune {n : ℕ} (hn : 1 ≤ n) :
    ∃ S : Set ℕ, S.Infinite ∧ TauCeti.ArithmeticalHierarchy.IsDelta ∅ (n + 1) (· ∈ S) ∧
      Set.ClassImmune (Set.infinitePiClass ∅ n) S :=
  Set.exists_isDelta_succ_and_classImmune_pi ∅ hn

/-- Separation of `Δ⁰_{n+1}` and `Π⁰ₙ` `si`-dimensions: for every `n ≥ 1`, there exists
`A : ℕ → Bool` with `dimSI (Set.infiniteDeltaClass ∅ (n + 1)) A = 1` and
`dimSI (Set.infinitePiClass ∅ n) A = 0`. -/
theorem delta_succ_pi_si_separation {n : ℕ} (hn : 1 ≤ n) :
    ∃ A : ℕ → Bool,
      dimSI (Set.infiniteDeltaClass ∅ (n + 1)) A = 1 ∧
        dimSI (Set.infinitePiClass ∅ n) A = 0 := by
  obtain ⟨S₀, hS₀_inf, hS₀_delta, hS₀_imm⟩ := exists_delta_succ_pi_immune hn
  exact exists_dimSI_eq_one_and_dimSI_eq_zero
    (fun _ hN ↦ hN.1) (isFiniteRemovalClosed_infiniteDeltaClass ∅ (n + 1))
    (isComputableBoundImageClosed_infiniteDeltaClass ∅ (n + 1))
    ⟨Set.univ, (Set.infiniteDeltaClass_subset_infinitePiClass ∅ n)
      (Set.univ_mem_infiniteDeltaClass ∅ n)⟩
    (fun _ hN ↦ hN.1) (isFiniteRemovalClosed_infinitePiClass ∅ n)
    (isComputableBoundImageClosed_infinitePiClass ∅ n)
    ⟨hS₀_inf, hS₀_delta⟩ hS₀_imm

/-- Separation of `Π⁰ₙ` and `Δ⁰_{n+1}` `is`-dimensions: for every `n ≥ 1`, there exists
`B : ℕ → Bool` with `dimIS (Set.infinitePiClass ∅ n) B = 1` and
`dimIS (Set.infiniteDeltaClass ∅ (n + 1)) B = 0`. -/
theorem pi_delta_succ_is_separation {n : ℕ} (hn : 1 ≤ n) :
    ∃ B : ℕ → Bool,
      dimIS (Set.infinitePiClass ∅ n) B = 1 ∧
        dimIS (Set.infiniteDeltaClass ∅ (n + 1)) B = 0 := by
  obtain ⟨S₀, hS₀_inf, hS₀_delta, hS₀_imm⟩ := exists_delta_succ_pi_immune hn
  exact exists_dimIS_eq_one_and_dimIS_eq_zero
    (fun _ hN ↦ hN.1) (isFiniteRemovalClosed_infiniteDeltaClass ∅ (n + 1))
    (isComputableBoundImageClosed_infiniteDeltaClass ∅ (n + 1))
    ⟨Set.univ, (Set.infiniteDeltaClass_subset_infinitePiClass ∅ n)
      (Set.univ_mem_infiniteDeltaClass ∅ n)⟩
    (fun _ hN ↦ hN.1) (isFiniteRemovalClosed_infinitePiClass ∅ n)
    (isComputableBoundImageClosed_infinitePiClass ∅ n)
    ⟨hS₀_inf, hS₀_delta⟩ hS₀_imm

end HierarchySeparations

end Papers.arxiv_2104_13511

end
