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

import PaperLib.Computability.AlgorithmicRandomness.WeakGenericity
import PaperLib.Computability.TuringDegree.DeltaTwo
import PaperLib.Computability.KolmogorovComplexity.UpperBound
import PaperLib.Computability.Simple.Cohesive
import PaperLib.Computability.Simple.Hypersimple
import TauCeti.Computability.Hierarchy.Closure
import TauCeti.Computability.Primrec.Bitwise

/-!
# Counterexamples Documenting Compiled-Source Statement Repairs

This module provides compiling Lean 4 counterexamples on canonical carriers for every statement
repair documented in `README.md#formalization-notes` for
`main.tex` (`arXiv:2104.13511`):

1. **Sequence Lemma `\ref{seqlem}` (`main.tex:341-353`)**: `{Set.univ}` is a class of infinite sets
   downward closed under finite-to-one reducibility (`Set.IsFiniteToOneDownwardClosed {Set.univ}`),
   yet both `\ref{seqlem}(1)` and `\ref{seqlem}(2)` fail on `N = Set.univ` because `Set.univ \ F`
   leaves `{Set.univ}`.
2. **Double Segment Lemma `\ref{dslem}(1)` (`main.tex:357-358`)**: even for the standard class
   `ℬ = Set.infiniteDeltaClass ∅ 1` (`Set.IsFiniteToOneDownwardClosed`), there exist a
   `ℬ`-immune set `X₀ : Set ℕ` and `A : ℕ → Bool` such that the literal construction
   `X = X₀.turingJoin X₀` with `oddSegIndex blockScale` (`k_n = max {odd k | s_k ≤ n}`) satisfies
   `dimSI ℬ B ≥ 1 / 4 > 0`.
3. **Double Segment Lemma `\ref{dslem}(2)` (`main.tex:359`, and `main.tex:415`)**: for *every*
   selector `X : Set ℕ` and *every* sequence `R : ℕ → Bool` (including Martin-Löf random `R`),
   both the literal odd-index shifted construction (`literalDoubleSegSeq`) and the all-index
   shifted construction (`segSeq`) satisfy `dimIS (Set.infiniteDeltaClass ∅ 1) B ≤ 3 / 4 < 1`.
4. **Theorem `\ref{pidelsepsi}` at `n = 0` (`main.tex:400-402`)** and **`main.tex:416` class
   order**: at `n = 0`, `Π⁰₀ = Δ⁰₀` forces `dimSI Π⁰₀ A = dimSI Δ⁰₀ A`; and for all `n : ℕ` and
   `B : ℕ → Bool`, `Δ⁰ₙ ⊆ Π⁰ₙ` implies `dimIS Π⁰ₙ B ≤ dimIS Δ⁰ₙ B`, refuting
   `(dimIS Π⁰ₙ B = 1 ∧ dimIS Δ⁰ₙ B = 0)`.

## Main declarations

- `Papers.arxiv_2104_13511.counterexample_sequence_lemma_si_singleton_univ`,
  `Papers.arxiv_2104_13511.counterexample_sequence_lemma_is_singleton_univ`.
- `Papers.arxiv_2104_13511.oddSegIndex`, `Papers.arxiv_2104_13511.literalDoubleSegSeq`,
  `Papers.arxiv_2104_13511.counterexample_literal_double_segment_si`.
- `Papers.arxiv_2104_13511.counterexample_shifted_double_segment_is`,
  `Papers.arxiv_2104_13511.counterexample_literal_shifted_double_segment_is`.
- `Papers.arxiv_2104_13511.counterexample_pi_delta_si_zero`,
  `Papers.arxiv_2104_13511.counterexample_pi_delta_is_literal_order`.

## Source correspondence

Documents the repairs in `README.md#formalization-notes` for ``, ``,
``, and `main.tex:416`.

## Formalization Notes

See `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2104_13511

section SequenceLemmaCounterexamples

private lemma isFiniteToOneDownwardClosed_singleton_univ :
    Set.IsFiniteToOneDownwardClosed ({Set.univ} : Set (Set ℕ)) := by
  refine ⟨?_, ?_⟩
  · rintro _ rfl
    exact Set.infinite_univ
  · rintro A _ _ rfl ⟨f, -, -, hf⟩
    rw [Set.mem_singleton_iff]
    ext x
    simp [hf x]

private lemma prefixComplexity_pos (σ : List Bool) : 0 < Computability.prefixComplexity σ := by
  rw [Computability.prefixComplexity_def, Computability.prefixComplexityCond_def]
  obtain ⟨p, hp_len, hp_mem⟩ :=
    @Nat.find_spec
      (fun n ↦ ∃ p : List Bool, p.length = n ∧ σ ∈ Computability.univPrefixMachine p [])
      (Classical.decPred _) (Computability.exists_len_univPrefixMachine_eq σ [])
  have hp_ne : p ≠ [] := Computability.ne_nil_of_mem_univPrefixMachine hp_mem
  have hp_pos : 0 < p.length := List.length_pos_iff.mpr hp_ne
  omega

/-- `{Set.univ}` is a class of infinite sets downward closed under finite-to-one reducibility with
`Set.univ ∈ {Set.univ}`, yet there exists `X : ℕ → Bool` satisfying `K(X ↾ n) / n → 1` along
`Set.univ` while `dimSI {Set.univ} X ≠ 1`. -/
theorem counterexample_sequence_lemma_si_singleton_univ :
    Set.IsFiniteToOneDownwardClosed ({Set.univ} : Set (Set ℕ)) ∧
      Set.univ ∈ ({Set.univ} : Set (Set ℕ)) ∧
      ∃ X : ℕ → Bool,
        Filter.Tendsto (prefixComplexityRatio X)
          (Filter.atTop ⊓ Filter.principal Set.univ) (nhds 1) ∧
        dimSI ({Set.univ} : Set (Set ℕ)) X ≠ 1 := by
  refine ⟨isFiniteToOneDownwardClosed_singleton_univ, Set.mem_singleton _, ?_⟩
  obtain ⟨R, hR⟩ := Computability.exists_isMartinLofRandom
  obtain ⟨c_rep, hc_rep⟩ := Computability.prefixComplexity_replicate_false_le
  let m : ℕ := 2 ^ max 4 (c_rep + 3)
  have hm_pos : 0 < m := pow_pos (by decide) _
  have hm_K_lt : Computability.prefixComplexity (List.replicate m false) < m := by
    have hlog : Nat.log2 m = max 4 (c_rep + 3) := by
      have h0 : (2 : ℕ) ^ max 4 (c_rep + 3) ≠ 0 := pow_ne_zero _ (by decide)
      exact le_antisymm
        (Nat.le_of_not_lt fun hlt ↦ ((Nat.le_log2 h0).mp hlt).not_gt
          (Nat.pow_lt_pow_right (by decide) (Nat.lt_add_one _)))
        ((Nat.le_log2 h0).mpr le_rfl)
    set E : ℕ := max 4 (c_rep + 3)
    have hE4 : 4 ≤ E := le_max_left 4 _
    have hEc : c_rep + 3 ≤ E := le_max_right 4 _
    have hsq : ∀ n : ℕ, 4 ≤ n → n * n ≤ 2 ^ n := by
      intro n hn4
      induction n, hn4 using Nat.le_induction with
      | base => decide
      | succ k _ ih =>
        have hq : 2 * k + 1 ≤ k * k := by nlinarith
        calc (k + 1) * (k + 1) = k * k + (2 * k + 1) := by ring
          _ ≤ 2 * (k * k) := by omega
          _ ≤ 2 * 2 ^ k := Nat.mul_le_mul_left 2 ih
          _ = 2 ^ (k + 1) := by rw [Nat.pow_succ']
    have h2E : 2 * E + c_rep < E * E := by nlinarith
    have h1 := hc_rep m
    rw [hlog] at h1
    exact lt_of_le_of_lt h1 (h2E.trans_le (hsq E hE4))
  let X : ℕ → Bool := fun i ↦ if i < m then false else R (i - m)
  refine ⟨X, ?_, ?_⟩
  · rw [Filter.principal_univ, inf_top_eq, Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨m₀, hm₀⟩ := tendsto_prefixComplexityRatio_le_one X (ε / 2) (half_pos hε)
    obtain ⟨q, hq⟩ := exists_nat_one_div_lt hε
    obtain ⟨c_sh, hc_sh⟩ := prefixComplexity_prefixWord_ge_of_shifted_random_slice hR
    let N₀ : ℕ := max m₀ (max (m + 1) ((3 * m + c_sh) * (q + 1) + 1))
    rw [Filter.eventually_atTop]
    refine ⟨N₀, fun n hn ↦ ?_⟩
    have hnm : m ≤ n := (Nat.le_add_right m 1).trans
      (((le_max_left _ _).trans (le_max_right m₀ _)).trans hn)
    have hn_pos : 0 < n := lt_of_lt_of_le hm_pos hnm
    have hlow := hc_sh X m n hnm fun j hj₁ _ ↦ by simp [X, not_lt.mpr hj₁]
    have hprod_le : (3 * m + c_sh) * (q + 1) ≤ n :=
      ((Nat.le_add_right _ 1).trans ((le_max_right _ _).trans (le_max_right m₀ _))).trans hn
    have hmulNat :
        q * n ≤ (q + 1) * Computability.prefixComplexity (Computability.prefixWord X n) := by
      have h1 : (q + 1) * n ≤
          (q + 1) * Computability.prefixComplexity (Computability.prefixWord X n) +
            (3 * m + c_sh) * (q + 1) := by
        calc (q + 1) * n
            ≤ (q + 1) * (Computability.prefixComplexity (Computability.prefixWord X n) +
                (3 * m + c_sh)) := Nat.mul_le_mul_left _ (by omega)
          _ = (q + 1) * Computability.prefixComplexity (Computability.prefixWord X n) +
                (3 * m + c_sh) * (q + 1) := by ring
      have h2 : q * n + n = (q + 1) * n := by ring
      omega
    have hq_pos : (0 : ℝ) < (q : ℝ) + 1 := by positivity
    have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
    have hcast : (q : ℝ) * (n : ℝ) ≤
        ((q : ℝ) + 1) * (Computability.prefixComplexity (Computability.prefixWord X n) : ℝ) := by
      exact_mod_cast hmulNat
    have hge : 1 - 1 / ((q : ℝ) + 1) ≤ prefixComplexityRatio X n := by
      rw [prefixComplexityRatio_def, le_div_iff₀ hnR]
      calc (1 - 1 / ((q : ℝ) + 1)) * (n : ℝ)
          = ((q : ℝ) * (n : ℝ)) / ((q : ℝ) + 1) := by field_simp [hq_pos.ne']; ring
        _ ≤ (Computability.prefixComplexity (Computability.prefixWord X n) : ℝ) := by
            rw [div_le_iff₀' hq_pos]; exact hcast
    have hle : prefixComplexityRatio X n ≤ 1 + ε / 2 := hm₀ n ((le_max_left m₀ _).trans hn)
    rw [Real.dist_eq, abs_sub_lt_iff]
    constructor <;> linarith
  · have hpref_eq : Computability.prefixWord X m = List.replicate m false := by
      refine List.ext_getElem (by simp) fun i hi₁ _ ↦ ?_
      rw [Computability.length_prefixWord] at hi₁
      simp [Computability.getElem_prefixWord, X, hi₁]
    have hratio_lt : prefixComplexityRatio X m < 1 := by
      rw [prefixComplexityRatio_def, hpref_eq, div_lt_one (by exact_mod_cast hm_pos)]
      exact_mod_cast hm_K_lt
    have hm_mem : m ∈ (Set.univ : Set ℕ) \ {0} :=
      ⟨Set.mem_univ m, Set.notMem_singleton_iff.mpr hm_pos.ne'⟩
    have hdim_le : dimSI ({Set.univ} : Set (Set ℕ)) X ≤ prefixComplexityRatio X m := by
      rw [dimSI_def, Set.image_singleton, csSup_singleton]
      exact csInf_le (bddBelow_prefixComplexityRatio_image X _) ⟨m, hm_mem, rfl⟩
    exact (hdim_le.trans_lt hratio_lt).ne

/-- `{Set.univ}` is a class of infinite sets downward closed under finite-to-one reducibility with
`Set.univ ∈ {Set.univ}`, yet `X = fun _ ↦ false` satisfies `K(X ↾ n) / n → 0` along `Set.univ`
while `dimIS {Set.univ} X ≠ 0`. -/
theorem counterexample_sequence_lemma_is_singleton_univ :
    Set.IsFiniteToOneDownwardClosed ({Set.univ} : Set (Set ℕ)) ∧
      Set.univ ∈ ({Set.univ} : Set (Set ℕ)) ∧
      ∃ X : ℕ → Bool,
        Filter.Tendsto (prefixComplexityRatio X)
          (Filter.atTop ⊓ Filter.principal Set.univ) (nhds 0) ∧
        dimIS ({Set.univ} : Set (Set ℕ)) X ≠ 0 := by
  refine ⟨isFiniteToOneDownwardClosed_singleton_univ, Set.mem_singleton _, ?_⟩
  let X : ℕ → Bool := fun _ ↦ false
  refine ⟨X, ?_, ?_⟩
  · rw [Filter.principal_univ, inf_top_eq, Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨q, hq⟩ := exists_nat_one_div_lt hε
    obtain ⟨c, hc⟩ := Computability.prefixComplexity_replicate_false_le
    let E := max 4 (max (2 * (q + 1) + 1) (c * (q + 1) + 1))
    rw [Filter.eventually_atTop]
    refine ⟨2 ^ E, fun n hn ↦ ?_⟩
    have h16 : 16 ≤ 2 ^ E :=
      (show 16 = 2 ^ 4 by decide) ▸ Nat.pow_le_pow_right (by decide) (le_max_left 4 _)
    have hn_pos : 0 < n := by omega
    have hEn : E ≤ Nat.log2 n := (Nat.le_log2 hn_pos.ne').mpr hn
    have h4 : 4 ≤ Nat.log2 n := (le_max_left 4 _).trans hEn
    have hA : 2 * (q + 1) + 1 ≤ Nat.log2 n :=
      ((le_max_left _ _).trans (le_max_right 4 _)).trans hEn
    have hB : c * (q + 1) + 1 ≤ Nat.log2 n :=
      ((le_max_right _ _).trans (le_max_right 4 _)).trans hEn
    have hsq_gen : ∀ m : ℕ, 4 ≤ m → m * m ≤ 2 ^ m := by
      intro m hm4
      induction m, hm4 using Nat.le_induction with
      | base => decide
      | succ k _ ih =>
        have hquad : 2 * k + 1 ≤ k * k := by nlinarith
        calc (k + 1) * (k + 1) = k * k + (2 * k + 1) := by ring
          _ ≤ 2 * (k * k) := by omega
          _ ≤ 2 * 2 ^ k := Nat.mul_le_mul_left 2 ih
          _ = 2 ^ (k + 1) := by rw [Nat.pow_succ']
    have hsq : Nat.log2 n * Nat.log2 n ≤ 2 ^ Nat.log2 n := hsq_gen (Nat.log2 n) h4
    have hlog : 2 ^ Nat.log2 n ≤ n := Nat.log2_self_le hn_pos.ne'
    have hpref : Computability.prefixWord X n = List.replicate n false := by
      refine List.ext_getElem (by simp) fun i _ _ ↦ by simp [Computability.getElem_prefixWord, X]
    have hK : Computability.prefixComplexity (Computability.prefixWord X n) ≤
        2 * Nat.log2 n + c := by rw [hpref]; exact hc n
    have hmul : (q + 1) * Computability.prefixComplexity (Computability.prefixWord X n) ≤ n := by
      have h1 : (q + 1) * (2 * Nat.log2 n + c) ≤ Nat.log2 n * Nat.log2 n := by
        have hprod : (Nat.log2 n - 1) * Nat.log2 n + Nat.log2 n = Nat.log2 n * Nat.log2 n := by
          calc (Nat.log2 n - 1) * Nat.log2 n + Nat.log2 n
              = (Nat.log2 n - 1 + 1) * Nat.log2 n := by ring
            _ = Nat.log2 n * Nat.log2 n := by rw [Nat.sub_add_cancel (by omega)]
        have hm1 : 2 * (q + 1) * Nat.log2 n ≤ (Nat.log2 n - 1) * Nat.log2 n :=
          Nat.mul_le_mul_right _ (by omega)
        nlinarith
      exact (Nat.mul_le_mul_left (q + 1) hK).trans (h1.trans (hsq.trans hlog))
    have hq_pos : (0 : ℝ) < (q : ℝ) + 1 := by positivity
    have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
    have hcast : ((q : ℝ) + 1) *
        (Computability.prefixComplexity (Computability.prefixWord X n) : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast hmul
    have hle : prefixComplexityRatio X n ≤ 1 / ((q : ℝ) + 1) := by
      rw [prefixComplexityRatio_def, div_le_iff₀ hnR]
      calc (Computability.prefixComplexity (Computability.prefixWord X n) : ℝ)
          ≤ (n : ℝ) / ((q : ℝ) + 1) := by rw [le_div_iff₀' hq_pos]; exact hcast
        _ = (1 / ((q : ℝ) + 1)) * (n : ℝ) := by ring
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (prefixComplexityRatio_nonneg X n)]
    linarith
  · have h1_mem : (1 : ℕ) ∈ (Set.univ : Set ℕ) \ {0} :=
      ⟨Set.mem_univ 1, Set.notMem_singleton_iff.mpr one_ne_zero⟩
    have hratio1 : 1 ≤ prefixComplexityRatio X 1 := by
      rw [prefixComplexityRatio_def, Nat.cast_one, div_one]
      exact_mod_cast prefixComplexity_pos (Computability.prefixWord X 1)
    have hdim_ge : 1 ≤ dimIS ({Set.univ} : Set (Set ℕ)) X := by
      rw [dimIS_def, Set.image_singleton]
      have hsing : ∀ r : ℝ, sInf ({r} : Set ℝ) = r := fun r ↦
        le_antisymm (csInf_le ⟨r, fun _ hx ↦ hx.symm.le⟩ (Set.mem_singleton r))
          (le_csInf ⟨r, Set.mem_singleton r⟩ fun _ hx ↦ hx.symm.le)
      rw [hsing]
      exact hratio1.trans (le_csSup (bddAbove_prefixComplexityRatio_image X _) ⟨1, h1_mem, rfl⟩)
    linarith

end SequenceLemmaCounterexamples

section DoubleSegmentCounterexamples

/-- Odd-only segment index `k_n = max {odd k | s_k ≤ n}`. -/
noncomputable def oddSegIndex (s : ℕ → ℕ) (n : ℕ) : ℕ :=
  sSup {k : ℕ | k % 2 = 1 ∧ s k ≤ n}

/-- Odd-index double-segment sequence `A(n - s_{k_n}) · 1_P(k_n)` using `oddSegIndex`
(`n ≥ s 1`). -/
noncomputable def literalDoubleSegSeq (s : ℕ → ℕ) (P : ℕ → Prop) (A : ℕ → Bool) (n : ℕ) : Bool :=
  @ite Bool (s 1 ≤ n ∧ P (oddSegIndex s n)) (Classical.propDecidable _)
    (A (n - s (oddSegIndex s n))) false

private lemma oddSegIndex_eq_of_Ico {s : ℕ → ℕ} (hs : StrictMono s) {j n : ℕ}
    (hlo : s (2 * j + 1) ≤ n) (hhi : n < s (2 * j + 3)) :
    oddSegIndex s n = 2 * j + 1 := by
  have hmem : 2 * j + 1 ∈ {k : ℕ | k % 2 = 1 ∧ s k ≤ n} := ⟨by omega, hlo⟩
  have hbdd : BddAbove {k : ℕ | k % 2 = 1 ∧ s k ≤ n} := ⟨2 * j + 1, by
    rintro k ⟨hk_odd, hsk⟩
    by_contra! hgt
    have hk_ge : 2 * j + 3 ≤ k := by omega
    exact (hsk.trans_lt hhi).not_ge (hs.monotone hk_ge)⟩
  exact le_antisymm (csSup_le ⟨2 * j + 1, hmem⟩ fun k ⟨hk_odd, hsk⟩ ↦ by
      by_contra! hgt
      exact (hsk.trans_lt hhi).not_ge (hs.monotone (by omega)))
    (le_csSup hbdd hmem)

private def walk23 : List Bool → ℕ
  | [] => 0
  | b :: σ => (if b then 2 else 3) + walk23 σ

private lemma walk23_append (σ τ : List Bool) : walk23 (σ ++ τ) = walk23 σ + walk23 τ := by
  induction σ with
  | nil => simp [walk23]
  | cons b σ ih => simp [walk23, ih, Nat.add_assoc]

private lemma primrec_walk23 : Primrec walk23 := by
  let step : List Bool → Bool × List Bool × ℕ → ℕ :=
    fun _ p ↦ (if p.1 then 2 else 3) + p.2.2
  have hstep : Primrec₂ step :=
    Primrec₂.mk <| Primrec.nat_add.comp
      (Primrec.ite (Primrec.eq.comp (Primrec.fst.comp Primrec.snd) (Primrec.const true))
        (Primrec.const 2) (Primrec.const 3))
      (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  exact (Primrec.list_rec Primrec.id (Primrec.const 0) hstep).of_eq fun σ ↦ by
    induction σ with
    | nil => rfl
    | cons b σ ih =>
      exact congrArg ((if b then 2 else 3) + ·) ih

private lemma exists_walk23_eq : ∀ d : ℕ, 2 ≤ d → ∃ τ : List Bool, walk23 τ = d := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro hd
    rcases eq_or_lt_of_le hd with rfl | hgt2
    · exact ⟨[true], rfl⟩
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hgt2) with rfl | hgt3
      · exact ⟨[false], rfl⟩
      · obtain ⟨τ, hτ⟩ := ih (d - 2) (by omega) (by omega)
        exact ⟨true :: τ, by simp [walk23, hτ]; omega⟩

private lemma exists_immune_no_consecutive_compl :
    ∃ X₀ : Set ℕ, Set.ClassImmune (Set.infiniteDeltaClass ∅ 1) X₀ ∧
      ∀ j : ℕ, 1 ≤ j → j ∈ X₀ ∨ j - 1 ∈ X₀ := by
  obtain ⟨Y, hY⟩ := Computability.exists_isWeaklyGeneric 2
  let z : ℕ → ℕ := fun m ↦ walk23 (Computability.prefixWord Y m)
  have hz_step : ∀ m : ℕ, z (m + 1) = z m + (if Y m then 2 else 3) := fun m ↦ by
    simp only [z, Computability.prefixWord_succ, walk23_append, walk23]
    cases Y m <;> simp
  have hz_gap : ∀ m : ℕ, z m + 2 ≤ z (m + 1) := fun m ↦ by
    rw [hz_step m]; cases Y m <;> simp
  have hz_mono : StrictMono z := strictMono_nat_of_lt_succ fun m ↦ by
    have := hz_gap m; omega
  let X₀ : Set ℕ := (Set.range z)ᶜ
  have hno_consec : ∀ j : ℕ, 1 ≤ j → j ∈ X₀ ∨ j - 1 ∈ X₀ := by
    intro j hj
    by_contra hboth
    push Not at hboth
    have h1 : j ∈ Set.range z := by simpa [X₀] using hboth.1
    have h2 : j - 1 ∈ Set.range z := by simpa [X₀] using hboth.2
    obtain ⟨m₁, hm₁⟩ := h1
    obtain ⟨m₂, hm₂⟩ := h2
    rcases lt_trichotomy m₂ m₁ with hlt | rfl | hgt
    · have hgap : z m₂ + 2 ≤ z m₁ :=
        (hz_gap m₂).trans (hz_mono.monotone (Nat.succ_le_of_lt hlt))
      omega
    · omega
    · have hle := hz_mono hgt
      omega
  have hX₀_inf : X₀.Infinite := by
    let f : ℕ → ℕ := fun m ↦ z m + 1
    have hf_inj : Function.Injective f := fun a b hab ↦
      hz_mono.injective (by dsimp [f] at hab; omega)
    refine (Set.infinite_range_of_injective hf_inj).mono ?_
    rintro _ ⟨m, rfl⟩ ⟨k, hk⟩
    rcases le_or_gt k m with hkm | hmk
    · have hle := hz_mono.monotone hkm
      dsimp [f] at hk; omega
    · have hge := (hz_gap m).trans (hz_mono.monotone (Nat.succ_le_of_lt hmk))
      dsimp [f] at hk; omega
  refine ⟨X₀, ⟨hX₀_inf, fun C hC hCinf hCX₀ ↦ ?_⟩, hno_consec⟩
  have hCcomp : ComputablePred (· ∈ C) :=
    PaperLib.ArithmeticalHierarchy.isDelta_one_empty_iff_computablePred.mp hC.2
  let S : Set (List Bool) := {σ | walk23 σ ∈ C}
  have hS_dense : Computability.IsDenseStrings S := by
    rw [Computability.isDenseStrings_iff]
    intro σ
    obtain ⟨c, hcC, hc_gt⟩ := hCinf.exists_gt (walk23 σ + 2)
    obtain ⟨τ, hτ⟩ := exists_walk23_eq (c - walk23 σ) (by omega)
    refine ⟨σ ++ τ, ?_, List.prefix_append σ τ⟩
    change walk23 (σ ++ τ) ∈ C
    rw [walk23_append, hτ, Nat.add_sub_cancel' (by omega)]
    exact hcC
  have hS_sigma2 : TauCeti.ArithmeticalHierarchy.IsSigma ∅ 2 (· ∈ S) := by
    have hS_comp : ComputablePred (· ∈ S) := by
      obtain ⟨b, hb, hbeq⟩ := ComputablePred.computable_iff.mp hCcomp
      exact ComputablePred.computable_iff.mpr
        ⟨b ∘ walk23, hb.comp primrec_walk23.to_comp, funext fun σ ↦ by
          simpa [S] using congrFun hbeq (walk23 σ)⟩
    have hdelta1 : TauCeti.ArithmeticalHierarchy.IsDelta ∅ 1 (· ∈ S) :=
      PaperLib.ArithmeticalHierarchy.isDelta_one_empty_iff_computablePred.mpr hS_comp
    exact (TauCeti.ArithmeticalHierarchy.isDelta_iff.mp (hdelta1.of_le (by decide : 1 ≤ 2))).1
  have hmeets := hY S hS_dense hS_sigma2
  obtain ⟨m, hm⟩ := Computability.meetsStrings_iff_exists_prefixWord.mp hmeets
  exact hCX₀ hm ⟨m, rfl⟩

/-- For the standard class `ℬ = Set.infiniteDeltaClass ∅ 1` (downward closed under finite-to-one
reducibility), there exist a `ℬ`-immune set `X₀ : Set ℕ` and `A : ℕ → Bool` such that
`literalDoubleSegSeq blockScale (fun k ↦ k ∈ X₀.turingJoin X₀) A` satisfies `dimSI ℬ B ≠ 0`. -/
theorem counterexample_literal_double_segment_si :
    Set.IsFiniteToOneDownwardClosed (Set.infiniteDeltaClass ∅ 1) ∧
      ∃ (X₀ : Set ℕ) (A : ℕ → Bool),
        Set.ClassImmune (Set.infiniteDeltaClass ∅ 1) X₀ ∧
        dimSI (Set.infiniteDeltaClass ∅ 1)
          (literalDoubleSegSeq blockScale (fun k ↦ k ∈ X₀.turingJoin X₀) A) ≠ 0 := by
  refine ⟨Set.isFiniteToOneDownwardClosed_infiniteDeltaClass ∅ 1, ?_⟩
  obtain ⟨X₀, hX₀_imm, hX₀_consec⟩ := exists_immune_no_consecutive_compl
  obtain ⟨R, hR⟩ := Computability.exists_isMartinLofRandom
  set B : ℕ → Bool := literalDoubleSegSeq blockScale (fun k ↦ k ∈ X₀.turingJoin X₀) R
  refine ⟨X₀, R, hX₀_imm, ?_⟩
  obtain ⟨c_R, hc_R⟩ := Computability.isMartinLofRandom_iff_isPrefixComplexRandom.mp hR
  obtain ⟨c_sh, hc_sh⟩ := prefixComplexity_prefixWord_ge_of_shifted_random_slice hR
  have hcomp_drop : Computable (fun w : List Bool ↦ w.drop (w.length / 2)) :=
    (Primrec.list_drop.comp (Primrec.nat_div.comp Primrec.list_length (Primrec.const 2))
      Primrec.id).to_comp
  have hcomp_take : Computable (fun w : List Bool ↦ w.take (w.length / 2)) :=
    (Primrec.list_take.comp (Primrec.nat_div.comp Primrec.list_length (Primrec.const 2))
      Primrec.id).to_comp
  obtain ⟨c_dr, hc_dr⟩ := Computability.prefixComplexity_map_le hcomp_drop
  obtain ⟨c_tk, hc_tk⟩ := Computability.prefixComplexity_map_le hcomp_take
  let M : ℕ := 8 * (c_R + c_dr + c_tk + c_sh + 4) + 2
  let f : ℕ → ℕ := fun k ↦ 2 * blockScale (2 * (k + M) + 1)
  have hf_mono : StrictMono f := by
    refine strictMono_nat_of_lt_succ fun k ↦ ?_
    have h := strictMono_blockScale (show 2 * (k + M) + 1 < 2 * (k + 1 + M) + 1 by omega)
    dsimp [f]; omega
  have hf_comp : Computable f := by
    have hs : Computable blockScale :=
      (Primrec.nat_pow.comp (Primrec.const 2) (Primrec.nat_mul.comp Primrec.id
        Primrec.id)).to_comp.of_eq fun _ ↦ rfl
    exact Primrec.nat_mul.to_comp.comp (Computable.const 2)
      (hs.comp (Primrec.nat_add.to_comp.comp
        (Primrec.nat_mul.to_comp.comp (Computable.const 2)
          (Primrec.nat_add.to_comp.comp Computable.id (Computable.const M)))
        (Computable.const 1)))
  let N : Set ℕ := Set.range f
  have hN_mem : N ∈ Set.infiniteDeltaClass ∅ 1 :=
    ⟨Set.infinite_range_of_injective hf_mono.injective,
      PaperLib.ArithmeticalHierarchy.isDelta_one_empty_iff_computablePred.mpr
        (hf_mono.computablePred_mem_range hf_comp)⟩
  have h_inf_ge : (1 / 4 : ℝ) ≤ sInf (prefixComplexityRatio B '' (N \ {0})) := by
    obtain ⟨n₀, hn₀⟩ := (hN_mem.1.sdiff (Set.finite_singleton 0)).nonempty
    refine le_csInf ⟨prefixComplexityRatio B n₀, n₀, hn₀, rfl⟩ ?_
    rintro _ ⟨n, ⟨⟨k, rfl⟩, -⟩, rfl⟩
    let j := k + M
    have hj1 : 1 ≤ j := by omega
    let s₁ := blockScale (2 * j + 1)
    have hs₁_ge : M ≤ s₁ := by
      have hle : M ≤ 2 * j + 1 := by omega
      have hpow : 2 * j + 1 ≤ 2 ^ ((2 * j + 1) * (2 * j + 1)) :=
        (Nat.le_mul_self (2 * j + 1)).trans Nat.lt_two_pow_self.le
      simpa [s₁, blockScale_def] using hle.trans hpow
    have h2s_lt : 2 * s₁ < blockScale (2 * j + 3) := by
      have h1 : 2 * s₁ ≤ blockScale (2 * j + 2) := by
        dsimp [s₁]
        rw [← two_pow_mul_blockScale (2 * j + 1)]
        have hp : 2 ≤ 2 ^ (2 * (2 * j + 1) + 1) := by
          simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2)
            (show 1 ≤ 2 * (2 * j + 1) + 1 by omega)
        exact Nat.mul_le_mul_right _ hp
      exact h1.trans_lt (strictMono_blockScale (by omega))
    have hfn_pos : 0 < f k := Nat.mul_pos (by decide) (blockScale_pos _)
    have h4K : f k ≤ 4 * Computability.prefixComplexity (Computability.prefixWord B (f k)) := by
      rcases hX₀_consec j hj1 with hj_in | hj1_in
      · have hk_in : 2 * j + 1 ∈ X₀.turingJoin X₀ := Set.two_mul_add_one_mem_turingJoin.mpr hj_in
        have hB_eq : ∀ i, s₁ ≤ i → i < 2 * s₁ → B i = R (i - s₁) := by
          intro i hilo hihi
          have hodd : oddSegIndex blockScale i = 2 * j + 1 :=
            oddSegIndex_eq_of_Ico strictMono_blockScale hilo (hihi.trans h2s_lt)
          have hs1 : blockScale 1 ≤ i :=
            (strictMono_blockScale.monotone (Nat.le_add_left 1 (2 * j))).trans hilo
          dsimp [B, literalDoubleSegSeq]
          rw [hodd]
          simp [hs1, hk_in, s₁]
        have hdrop : (Computability.prefixWord B (2 * s₁)).drop
            ((Computability.prefixWord B (2 * s₁)).length / 2) =
            Computability.prefixWord R s₁ := by
          have hdiv : (Computability.prefixWord B (2 * s₁)).length / 2 = s₁ := by
            rw [Computability.length_prefixWord]; omega
          rw [hdiv, ← seqSlice_def, seqSlice_eq_prefixWord_of_shifted hB_eq]
          have hsub : 2 * s₁ - s₁ = s₁ := by omega
          rw [hsub]
        have h1 := hc_R s₁
        have h2 := hc_dr (Computability.prefixWord B (2 * s₁))
        rw [hdrop] at h2
        change 2 * s₁ ≤ 4 * Computability.prefixComplexity (Computability.prefixWord B (2 * s₁))
        have hM_def : M = 8 * (c_R + c_dr + c_tk + c_sh + 4) + 2 := rfl
        omega
      · have hk_in : 2 * (j - 1) + 1 ∈ X₀.turingJoin X₀ :=
          Set.two_mul_add_one_mem_turingJoin.mpr hj1_in
        let s₀ := blockScale (2 * (j - 1) + 1)
        have h2j1 : 2 * (j - 1) + 3 = 2 * j + 1 := by omega
        have hB_eq : ∀ i, s₀ ≤ i → i < s₁ → B i = R (i - s₀) := by
          intro i hilo hihi
          have hodd : oddSegIndex blockScale i = 2 * (j - 1) + 1 :=
            oddSegIndex_eq_of_Ico strictMono_blockScale hilo (by simpa [h2j1, s₁] using hihi)
          have hs1 : blockScale 1 ≤ i :=
            (strictMono_blockScale.monotone (Nat.le_add_left 1 (2 * (j - 1)))).trans hilo
          dsimp [B, literalDoubleSegSeq]
          rw [hodd]
          simp [hs1, hk_in, s₀]
        have hs₀_lt : 8 * s₀ ≤ s₁ := by
          have hstep1 : 8 * s₀ ≤ blockScale (2 * (j - 1) + 2) := by
            dsimp [s₀]
            rw [← two_pow_mul_blockScale (2 * (j - 1) + 1)]
            have hp : 8 ≤ 2 ^ (2 * (2 * (j - 1) + 1) + 1) := by
              have h3 : 2 ^ 3 ≤ 2 ^ (2 * (2 * (j - 1) + 1) + 1) :=
                Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega)
              simpa using h3
            exact Nat.mul_le_mul_right _ hp
          exact hstep1.trans (strictMono_blockScale.monotone (by omega))
        have htake : (Computability.prefixWord B (2 * s₁)).take
            ((Computability.prefixWord B (2 * s₁)).length / 2) =
            Computability.prefixWord B s₁ := by
          have hdiv : (Computability.prefixWord B (2 * s₁)).length / 2 = s₁ := by
            rw [Computability.length_prefixWord]; omega
          rw [hdiv, Computability.take_prefixWord B (by omega : s₁ ≤ 2 * s₁)]
        have hlow := hc_sh B s₀ s₁ (by omega) hB_eq
        have htk := hc_tk (Computability.prefixWord B (2 * s₁))
        rw [htake] at htk
        change 2 * s₁ ≤ 4 * Computability.prefixComplexity (Computability.prefixWord B (2 * s₁))
        have hM_def : M = 8 * (c_R + c_dr + c_tk + c_sh + 4) + 2 := rfl
        omega
    have hfkR : (0 : ℝ) < (f k : ℝ) := by exact_mod_cast hfn_pos
    have hcast : (f k : ℝ) ≤
        4 * (Computability.prefixComplexity (Computability.prefixWord B (f k)) : ℝ) := by
      exact_mod_cast h4K
    rw [prefixComplexityRatio_def, le_div_iff₀ hfkR]
    linarith
  have hdim_ge : (1 / 4 : ℝ) ≤ dimSI (Set.infiniteDeltaClass ∅ 1) B := by
    rw [dimSI_def]
    exact h_inf_ge.trans (le_csSup ⟨1, by
      rintro _ ⟨M', hM', rfl⟩
      exact sInf_prefixComplexityRatio_le_one hM'.1⟩ ⟨N, hN_mem, rfl⟩)
  linarith

private def combineTwoSlices (p : List Bool × List Bool) : List Bool :=
  let u := p.1
  let v := p.2
  let w := u.drop 2
  let b₀ := u.headI
  let b₁ := u.tail.headI
  let d := v.length - w.length
  let seg₀ := if b₀ then v.take d else (List.range d).map (fun _ ↦ false)
  let seg₁ := if b₁ then v else (List.range v.length).map (fun _ ↦ false)
  w ++ seg₀ ++ seg₁

private lemma primrec_combineTwoSlices : Primrec combineTwoSlices := by
  have hu : Primrec (fun p : List Bool × List Bool ↦ p.1) := Primrec.fst
  have hv : Primrec (fun p : List Bool × List Bool ↦ p.2) := Primrec.snd
  have hw : Primrec (fun p : List Bool × List Bool ↦ p.1.drop 2) :=
    Primrec.list_drop.comp (Primrec.const 2) hu
  have hb₀ : Primrec (fun p : List Bool × List Bool ↦ p.1.headI) :=
    Primrec.list_headI.comp hu
  have hb₁ : Primrec (fun p : List Bool × List Bool ↦ p.1.tail.headI) :=
    Primrec.list_headI.comp (Primrec.list_tail.comp hu)
  have hd : Primrec (fun p : List Bool × List Bool ↦ p.2.length - (p.1.drop 2).length) :=
    Primrec.nat_sub.comp (Primrec.list_length.comp hv) (Primrec.list_length.comp hw)
  have hrep_d : Primrec (fun p : List Bool × List Bool ↦
      (List.range (p.2.length - (p.1.drop 2).length)).map (fun _ ↦ false)) :=
    Primrec.list_map (Primrec.list_range.comp hd) (Primrec₂.const false)
  have hrep_v : Primrec (fun p : List Bool × List Bool ↦
      (List.range p.2.length).map (fun _ ↦ false)) :=
    Primrec.list_map (Primrec.list_range.comp (Primrec.list_length.comp hv))
      (Primrec₂.const false)
  have hseg₀ : Primrec (fun p : List Bool × List Bool ↦
      if p.1.headI then p.2.take (p.2.length - (p.1.drop 2).length)
      else (List.range (p.2.length - (p.1.drop 2).length)).map (fun _ ↦ false)) :=
    Primrec.ite (Primrec.eq.comp hb₀ (Primrec.const true))
      (Primrec.list_take.comp hd hv) hrep_d
  have hseg₁ : Primrec (fun p : List Bool × List Bool ↦
      if p.1.tail.headI then p.2 else (List.range p.2.length).map (fun _ ↦ false)) :=
    Primrec.ite (Primrec.eq.comp hb₁ (Primrec.const true)) hv hrep_v
  exact (Primrec.list_append.comp (Primrec.list_append.comp hw hseg₀) hseg₁).of_eq fun p ↦ by
    simp [combineTwoSlices]

private lemma map_range_const_eq_replicate (m : ℕ) :
    (List.range m).map (fun _ ↦ false) = List.replicate m false := by
  refine List.ext_getElem (by simp) fun i hi _ ↦ by simp

private lemma dimIS_le_three_quarters_of_two_slices (B R : ℕ → Bool)
    (s₀_fn : ℕ → ℕ) (hs₀_bound : ∀ j : ℕ, 16 * s₀_fn j ≤ blockScale (2 * j + 3))
    (hb : ∀ j : ℕ, ∃ b₀ b₁ : Bool,
      (∀ i, s₀_fn j ≤ i → i < blockScale (2 * j + 3) →
        B i = if b₀ then R (i - s₀_fn j) else false) ∧
      (∀ i, blockScale (2 * j + 3) ≤ i → i < 2 * blockScale (2 * j + 3) →
        B i = if b₁ then R (i - blockScale (2 * j + 3)) else false)) :
    dimIS (Set.infiniteDeltaClass ∅ 1) B ≤ 3 / 4 := by
  obtain ⟨c_cb, hc_cb⟩ := Computability.prefixComplexity_map₂_le primrec_combineTwoSlices
  obtain ⟨c_lg, hc_lg⟩ := Computability.prefixComplexity_le_length_add_two_log
  let c_bd := Computability.prefixComplexityBoundConst
  let M : ℕ := 16 * (4 + c_bd + c_lg + c_cb + 8) + 2
  let f : ℕ → ℕ := fun k ↦ 2 * blockScale (2 * (k + M) + 3)
  have hf_mono : StrictMono f := by
    refine strictMono_nat_of_lt_succ fun k ↦ ?_
    have h := strictMono_blockScale (show 2 * (k + M) + 3 < 2 * (k + 1 + M) + 3 by omega)
    dsimp [f]; omega
  have hf_comp : Computable f := by
    have hs : Computable blockScale :=
      (Primrec.nat_pow.comp (Primrec.const 2) (Primrec.nat_mul.comp Primrec.id
        Primrec.id)).to_comp.of_eq fun _ ↦ rfl
    exact Primrec.nat_mul.to_comp.comp (Computable.const 2)
      (hs.comp (Primrec.nat_add.to_comp.comp
        (Primrec.nat_mul.to_comp.comp (Computable.const 2)
          (Primrec.nat_add.to_comp.comp Computable.id (Computable.const M)))
        (Computable.const 3)))
  let N : Set ℕ := Set.range f
  have hN_mem : N ∈ Set.infiniteDeltaClass ∅ 1 :=
    ⟨Set.infinite_range_of_injective hf_mono.injective,
      PaperLib.ArithmeticalHierarchy.isDelta_one_empty_iff_computablePred.mpr
        (hf_mono.computablePred_mem_range hf_comp)⟩
  have h_sup_le : sSup (prefixComplexityRatio B '' (N \ {0})) ≤ 3 / 4 := by
    obtain ⟨n₀, hn₀⟩ := (hN_mem.1.sdiff (Set.finite_singleton 0)).nonempty
    refine csSup_le ⟨prefixComplexityRatio B n₀, n₀, hn₀, rfl⟩ ?_
    rintro _ ⟨n, ⟨⟨k, rfl⟩, -⟩, rfl⟩
    let j := k + M
    let s₀ := s₀_fn j
    let s₁ := blockScale (2 * j + 3)
    have hs₀_le : 16 * s₀ ≤ s₁ := hs₀_bound j
    obtain ⟨b₀, b₁, hslice₀, hslice₁⟩ := hb j
    let u : List Bool := b₀ :: b₁ :: Computability.prefixWord B s₀
    let v : List Bool := Computability.prefixWord R s₁
    have hcomb_eq : combineTwoSlices (u, v) = Computability.prefixWord B (2 * s₁) := by
      have hw : u.drop 2 = Computability.prefixWord B s₀ := rfl
      have hb₀_eq : u.headI = b₀ := rfl
      have hb₁_eq : u.tail.headI = b₁ := rfl
      have hd_eq : v.length - (Computability.prefixWord B s₀).length = s₁ - s₀ := by
        simp [v, Computability.length_prefixWord]
      have hseg₀_eq : (if b₀ then v.take (s₁ - s₀) else
          (List.range (s₁ - s₀)).map (fun _ ↦ false)) = seqSlice B s₀ s₁ := by
        cases b₀
        · simp only [Bool.false_eq_true, ↓reduceIte, map_range_const_eq_replicate]
          refine (seqSlice_eq_replicate_false fun i h₁ h₂ ↦ ?_).symm
          simpa using hslice₀ i h₁ h₂
        · simp only [↓reduceIte, v, Computability.take_prefixWord R (by omega : s₁ - s₀ ≤ s₁)]
          refine (seqSlice_eq_prefixWord_of_shifted fun i h₁ h₂ ↦ ?_).symm
          change B i = R (i - s₀_fn j)
          simpa using hslice₀ i h₁ h₂
      have hseg₁_eq : (if b₁ then v else (List.range v.length).map (fun _ ↦ false)) =
          seqSlice B s₁ (2 * s₁) := by
        cases b₁
        · simp only [Bool.false_eq_true, ↓reduceIte, v, Computability.length_prefixWord,
            map_range_const_eq_replicate]
          have hrep := seqSlice_eq_replicate_false (A := B) (m := s₁) (n := 2 * s₁)
            fun i h₁ h₂ ↦ by simpa using hslice₁ i h₁ h₂
          have hsub : 2 * s₁ - s₁ = s₁ := by omega
          rw [hrep, hsub]
        · simp only [↓reduceIte, v]
          have hsh := seqSlice_eq_prefixWord_of_shifted (B := B) (R := R) (m := s₁) (n := 2 * s₁)
            fun i h₁ h₂ ↦ by
              change B i = R (i - blockScale (2 * j + 3))
              simpa using hslice₁ i h₁ h₂
          have hsub : 2 * s₁ - s₁ = s₁ := by omega
          rw [hsh, hsub]
      dsimp [combineTwoSlices]
      rw [hw, hb₀_eq, hb₁_eq, hd_eq, hseg₀_eq, hseg₁_eq]
      rw [← prefixWord_eq_append_seqSlice B (by omega : s₀ ≤ s₁),
        ← prefixWord_eq_append_seqSlice B (by omega : s₁ ≤ 2 * s₁)]
    have hKu : Computability.prefixComplexity u ≤ 2 * s₀ + 4 + c_bd := by
      have h := Computability.prefixComplexityBoundConst_spec u
      have hlen : u.length = s₀ + 2 := by simp [u, Computability.length_prefixWord]
      rw [hlen] at h
      dsimp [c_bd]; omega
    set E : ℕ := (2 * j + 3) * (2 * j + 3)
    have hKv : Computability.prefixComplexity v ≤ s₁ + 2 * E + c_lg := by
      have h := hc_lg v
      have hlen : v.length = s₁ := Computability.length_prefixWord R s₁
      have hlog : Nat.log2 s₁ = E := by
        dsimp [s₁]
        rw [blockScale_def]
        have h0 : (2 : ℕ) ^ E ≠ 0 := pow_ne_zero _ (by decide)
        exact le_antisymm
          (Nat.le_of_not_lt fun hlt ↦ ((Nat.le_log2 h0).mp hlt).not_gt
            (Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_add_one _)))
          ((Nat.le_log2 h0).mpr le_rfl)
      rw [hlen, hlog] at h
      exact h
    have hK_tot : Computability.prefixComplexity (Computability.prefixWord B (2 * s₁)) ≤
        s₁ + 2 * s₀ + 2 * E + (4 + c_bd + c_lg + c_cb) := by
      have hcb := hc_cb u v
      rw [hcomb_eq] at hcb
      omega
    have hquad_small : 16 * (2 * E + (4 + c_bd + c_lg + c_cb)) ≤ 2 * s₁ := by
      have hE_ge : max 9 M ≤ E := by
        have hM : M ≤ 2 * j + 3 := by omega
        have h9 : 9 ≤ (2 * j + 3) * (2 * j + 3) := by nlinarith
        exact max_le h9 (hM.trans (Nat.le_mul_self _))
      have hE9 : 9 ≤ E := (le_max_left 9 M).trans hE_ge
      have hEM : M ≤ E := (le_max_right 9 M).trans hE_ge
      have hpow_gen : ∀ m : ℕ, 9 ≤ m → 33 * m ≤ 2 ^ m := by
        intro m hm9
        induction m, hm9 using Nat.le_induction with
        | base => decide
        | succ r _ ih =>
          have h1 : 33 * (r + 1) ≤ 2 * (33 * r) := by omega
          calc 33 * (r + 1) ≤ 2 * (33 * r) := h1
            _ ≤ 2 * 2 ^ r := Nat.mul_le_mul_left 2 ih
            _ = 2 ^ (r + 1) := by rw [Nat.pow_succ']
      have hpow : 33 * E ≤ 2 ^ E := hpow_gen E hE9
      have hs₁E : s₁ = 2 ^ E := rfl
      have hconst : 16 * (4 + c_bd + c_lg + c_cb) ≤ E := by
        have hM_def : M = 16 * (4 + c_bd + c_lg + c_cb + 8) + 2 := rfl
        omega
      rw [hs₁E]
      omega
    have h4K : 4 * Computability.prefixComplexity (Computability.prefixWord B (f k)) ≤
        3 * f k := by
      change 4 * Computability.prefixComplexity (Computability.prefixWord B (2 * s₁)) ≤ 3 * (2 * s₁)
      omega
    have hfk_pos : (0 : ℝ) < (f k : ℝ) := by
      exact_mod_cast Nat.mul_pos (by decide) (blockScale_pos _)
    have hcast : 4 * (Computability.prefixComplexity (Computability.prefixWord B (f k)) : ℝ) ≤
        3 * (f k : ℝ) := by exact_mod_cast h4K
    rw [prefixComplexityRatio_def, div_le_iff₀ hfk_pos]
    linarith
  rw [dimIS_def]
  have hbdd_below : BddBelow
      ((fun M' : Set ℕ ↦ sSup (prefixComplexityRatio B '' (M' \ {0}))) ''
        Set.infiniteDeltaClass ∅ 1) :=
    ⟨0, by rintro _ ⟨M', hM', rfl⟩; exact zero_le_sSup_prefixComplexityRatio hM'.1⟩
  exact (csInf_le hbdd_below ⟨N, hN_mem, rfl⟩).trans h_sup_le

/-- For every selector `P : ℕ → Prop` and every sequence `R : ℕ → Bool` (including Martin-Löf
random `R`), the shifted sequence `B = segSeq blockScale P R` (`B(n) = R(n - s_{k_n}) · 1_P(k_n)`)
satisfies `dimIS (Set.infiniteDeltaClass ∅ 1) B ≤ 3 / 4` because `R ↾ s_{2j+3}` is reused on both
`[s_{2j+2}, s_{2j+3})` and `[s_{2j+3}, 2 s_{2j+3})`. -/
theorem counterexample_shifted_double_segment_is (P : ℕ → Prop) (R : ℕ → Bool) :
    dimIS (Set.infiniteDeltaClass ∅ 1) (segSeq blockScale P R) ≤ 3 / 4 := by
  classical
  refine dimIS_le_three_quarters_of_two_slices (segSeq blockScale P R) R
    (fun j ↦ blockScale (2 * j + 2)) (fun j ↦ ?_) (fun j ↦ ?_)
  · rw [← two_pow_mul_blockScale (2 * j + 2)]
    have hp : 16 ≤ 2 ^ (2 * (2 * j + 2) + 1) := by
      have h4 : 2 ^ 4 ≤ 2 ^ (2 * (2 * j + 2) + 1) :=
        Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega)
      simpa using h4
    exact Nat.mul_le_mul_right _ hp
  · refine ⟨decide (P (2 * j + 2)), decide (P (2 * j + 3)), ?_, ?_⟩
    · intro i hlo hhi
      by_cases hP : P (2 * j + 2)
      · simp [hP, segSeq_eq_shifted_of_mem strictMono_blockScale R hlo hhi hP]
      · simp [hP, segSeq_eq_false_of_not_mem strictMono_blockScale R hlo hhi hP]
    · intro i hlo hhi
      have hhi' : i < blockScale (2 * j + 4) := by
        have h2 : 2 * blockScale (2 * j + 3) ≤ blockScale (2 * j + 4) := by
          rw [← two_pow_mul_blockScale (2 * j + 3)]
          have hp : 2 ≤ 2 ^ (2 * (2 * j + 3) + 1) := by
            simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2)
              (show 1 ≤ 2 * (2 * j + 3) + 1 by omega)
          exact Nat.mul_le_mul_right _ hp
        exact hhi.trans_le h2
      by_cases hP : P (2 * j + 3)
      · simp [hP, segSeq_eq_shifted_of_mem strictMono_blockScale R hlo hhi' hP]
      · simp [hP, segSeq_eq_false_of_not_mem strictMono_blockScale R hlo hhi' hP]

/-- For every selector `P : ℕ → Prop` and every sequence `R : ℕ → Bool`, the odd-index shifted
sequence `literalDoubleSegSeq blockScale P R` satisfies
`dimIS (Set.infiniteDeltaClass ∅ 1) (literalDoubleSegSeq blockScale P R) ≤ 3 / 4`. -/
theorem counterexample_literal_shifted_double_segment_is (P : ℕ → Prop) (R : ℕ → Bool) :
    dimIS (Set.infiniteDeltaClass ∅ 1) (literalDoubleSegSeq blockScale P R) ≤ 3 / 4 := by
  classical
  refine dimIS_le_three_quarters_of_two_slices (literalDoubleSegSeq blockScale P R) R
    (fun j ↦ blockScale (2 * j + 1)) (fun j ↦ ?_) (fun j ↦ ?_)
  · have h1 : blockScale (2 * j + 1) ≤ blockScale (2 * j + 2) :=
      strictMono_blockScale.monotone (by omega)
    have h2 : 16 * blockScale (2 * j + 2) ≤ blockScale (2 * j + 3) := by
      rw [← two_pow_mul_blockScale (2 * j + 2)]
      have hp : 16 ≤ 2 ^ (2 * (2 * j + 2) + 1) := by
        have h4 : 2 ^ 4 ≤ 2 ^ (2 * (2 * j + 2) + 1) :=
          Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega)
        simpa using h4
      exact Nat.mul_le_mul_right _ hp
    exact (Nat.mul_le_mul_left 16 h1).trans h2
  · refine ⟨decide (P (2 * j + 1)), decide (P (2 * j + 3)), ?_, ?_⟩
    · intro i hlo hhi
      have hodd : oddSegIndex blockScale i = 2 * j + 1 :=
        oddSegIndex_eq_of_Ico strictMono_blockScale hlo hhi
      have hs1 : blockScale 1 ≤ i :=
        (strictMono_blockScale.monotone (Nat.le_add_left 1 (2 * j))).trans hlo
      dsimp [literalDoubleSegSeq]
      rw [hodd]
      by_cases hP : P (2 * j + 1) <;> simp [hs1, hP]
    · intro i hlo hhi
      have hhi' : i < blockScale (2 * j + 5) := by
        have h2 : 2 * blockScale (2 * j + 3) ≤ blockScale (2 * j + 4) := by
          rw [← two_pow_mul_blockScale (2 * j + 3)]
          have hp : 2 ≤ 2 ^ (2 * (2 * j + 3) + 1) := by
            simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2)
              (show 1 ≤ 2 * (2 * j + 3) + 1 by omega)
          exact Nat.mul_le_mul_right _ hp
        exact (hhi.trans_le h2).trans (strictMono_blockScale (by omega))
      have hodd : oddSegIndex blockScale i = 2 * j + 3 := by
        have hlo' : blockScale (2 * (j + 1) + 1) ≤ i := by
          simpa [show 2 * (j + 1) + 1 = 2 * j + 3 by ring] using hlo
        have hhi'' : i < blockScale (2 * (j + 1) + 3) := by
          simpa [show 2 * (j + 1) + 3 = 2 * j + 5 by ring] using hhi'
        simpa [show 2 * (j + 1) + 1 = 2 * j + 3 by ring] using
          oddSegIndex_eq_of_Ico (j := j + 1) strictMono_blockScale hlo' hhi''
      have h13 : 1 ≤ 2 * j + 3 := Nat.le_trans (by decide : 1 ≤ 3) (Nat.le_add_left 3 (2 * j))
      have hs1 : blockScale 1 ≤ i := (strictMono_blockScale.monotone h13).trans hlo
      dsimp [literalDoubleSegSeq]
      rw [hodd]
      by_cases hP : P (2 * j + 3) <;> simp [hs1, hP]

end DoubleSegmentCounterexamples

section HierarchyCounterexamples

/-- Because `Π⁰₀ = Δ⁰₀`, `dimSI (Set.infinitePiClass ∅ 0) A = dimSI (Set.infiniteDeltaClass ∅ 0) A`
for all `A : ℕ → Bool`, so no `A` satisfies `dimSI Π⁰₀ A = 1 ∧ dimSI Δ⁰₀ A = 0`. -/
theorem counterexample_pi_delta_si_zero :
    (∀ A : ℕ → Bool,
      dimSI (Set.infinitePiClass ∅ 0) A = dimSI (Set.infiniteDeltaClass ∅ 0) A) ∧
    ¬ ∃ A : ℕ → Bool,
      dimSI (Set.infinitePiClass ∅ 0) A = 1 ∧ dimSI (Set.infiniteDeltaClass ∅ 0) A = 0 := by
  have heq : Set.infinitePiClass ∅ 0 = Set.infiniteDeltaClass ∅ 0 := by
    ext N
    simp [TauCeti.ArithmeticalHierarchy.isPi_zero_iff,
      TauCeti.ArithmeticalHierarchy.isDelta_zero_iff]
  refine ⟨fun A ↦ by rw [heq], ?_⟩
  rintro ⟨A, h1, h0⟩
  rw [heq] at h1
  linarith

/-- Because `Δ⁰ₙ ⊆ Π⁰ₙ`, antitonicity of `dimIS` (`dimIS_anti`) yields
`dimIS (Set.infinitePiClass ∅ n) B ≤ dimIS (Set.infiniteDeltaClass ∅ n) B` for all `n : ℕ` and
`B : ℕ → Bool`, so no `B` satisfies `dimIS Π⁰ₙ B = 1 ∧ dimIS Δ⁰ₙ B = 0`. -/
theorem counterexample_pi_delta_is_literal_order (n : ℕ) :
    (∀ B : ℕ → Bool,
      dimIS (Set.infinitePiClass ∅ n) B ≤ dimIS (Set.infiniteDeltaClass ∅ n) B) ∧
    ¬ ∃ B : ℕ → Bool,
      dimIS (Set.infinitePiClass ∅ n) B = 1 ∧ dimIS (Set.infiniteDeltaClass ∅ n) B = 0 := by
  have hle : ∀ B : ℕ → Bool,
      dimIS (Set.infinitePiClass ∅ n) B ≤ dimIS (Set.infiniteDeltaClass ∅ n) B :=
    fun B ↦ dimIS_anti (Set.infiniteDeltaClass_subset_infinitePiClass ∅ n)
      ⟨Set.univ, Set.univ_mem_infiniteDeltaClass ∅ n⟩ (fun _ hN ↦ hN.1) B
  refine ⟨hle, ?_⟩
  rintro ⟨B, h1, h0⟩
  have := hle B
  linarith

end HierarchyCounterexamples

end Papers.arxiv_2104_13511

end
