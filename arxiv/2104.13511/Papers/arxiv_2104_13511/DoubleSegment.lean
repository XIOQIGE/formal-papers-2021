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

public import Mathlib.Data.Nat.Nth
public import Papers.arxiv_2104_13511.Defs
public import Papers.arxiv_2104_13511.Incomparability

import PaperLib.Computability.Simple.Cohesive
import TauCeti.Computability.Primrec.Bitwise

/-!
# Sequence Lemma, Double Segment Lemma, and General Separation Infrastructure

This module formalizes the Sequence Lemma (`\ref{seqlem}`), the Double Segment Lemma
(`\ref{dslem}`), and the shared block-endpoint convergence and separation lemmas used in both
the arithmetical dimension hierarchy (`DimensionHierarchy.lean`) and the Turing-degree embeddings
and wtt-nonreduction theorems (`EmbeddingWtt.lean`) of Bjørn Kjos-Hanssen and David J. Webb,
*KL-randomness and effective dimension under strong reducibility* (`arXiv:2104.13511`).

## Main declarations

- `Papers.arxiv_2104_13511.IsFiniteRemovalClosed`,
  `Papers.arxiv_2104_13511.isFiniteRemovalClosed_of_finiteToOne`,
  `Papers.arxiv_2104_13511.IsComputableBoundImageClosed`: closure properties on index-set
  families `ℬ : Set (Set ℕ)` satisfied by all infinite arithmetical pointclasses.
- `Papers.arxiv_2104_13511.sequence_lemma_si`,
  `Papers.arxiv_2104_13511.sequence_lemma_is`,
  `Papers.arxiv_2104_13511.sequence_lemma_si_of_seq`,
  `Papers.arxiv_2104_13511.sequence_lemma_is_of_seq`: the Sequence Lemma (`\ref{seqlem}`),
  repaired with explicit finite-removal closure.
- `Papers.arxiv_2104_13511.unshiftedSegSeq`,
  `Papers.arxiv_2104_13511.computable_segIndex`,
  `Papers.arxiv_2104_13511.exists_infinitely_many_not_mem_of_classImmune`: computable segment
  indexing and immunity sampling along arbitrary monotone computable bounds `u n ≥ n`.
- `Papers.arxiv_2104_13511.double_segment_lemma_si`,
  `Papers.arxiv_2104_13511.double_segment_lemma_is`: the Double Segment Lemma (`\ref{dslem}`)
  in its repaired form (`X = {2 * j | j ∈ X₀}`, `k_n = segIndex blockScale n`, unshifted `R n`
  for `dimIS`, and computable-bound image closure).
- `Papers.arxiv_2104_13511.tendsto_segSeq_random_right_endpoints`,
  `Papers.arxiv_2104_13511.exists_dimSI_eq_one_and_dimSI_eq_zero`,
  `Papers.arxiv_2104_13511.exists_dimIS_eq_one_and_dimIS_eq_zero`: shared separation lemmas for
  infinite `𝒞` vs. `ℬ`-immune `S₀ ∈ 𝒞`.

## Source correspondence

Corresponds to Section 3 of `main.tex` (`arXiv:2104.13511`):
- `` (lines 341–353) and `` (lines 357–395).

## Formalization Notes

See `README.md#formalization-notes` and `Papers/arxiv_2104_13511/SourceCounterexamples.lean`
for statement repairs and counterexamples to literal `\ref{seqlem}` and `\ref{dslem}`.
-/

@[expose] public section

namespace Papers.arxiv_2104_13511

section ClosureAndSequenceLemma

/-- A family `ℬ : Set (Set ℕ)` is closed under finite removals when `N \ F ∈ ℬ` for every
`N ∈ ℬ` and finite `F : Set ℕ`. -/
def IsFiniteRemovalClosed (ℬ : Set (Set ℕ)) : Prop :=
  ∀ ⦃N F : Set ℕ⦄, N ∈ ℬ → F.Finite → N \ F ∈ ℬ

/-- Definitional unfolding of `Papers.arxiv_2104_13511.IsFiniteRemovalClosed`. -/
lemma isFiniteRemovalClosed_def (ℬ : Set (Set ℕ)) :
    IsFiniteRemovalClosed ℬ = (∀ ⦃N F : Set ℕ⦄, N ∈ ℬ → F.Finite → N \ F ∈ ℬ) := rfl

/-- Any family `ℬ` downward closed under `Set.FiniteToOneReducible` is closed under finite
removals as soon as finite removals from `Set.univ` remain in `ℬ` (when `Set.univ ∈ ℬ`). -/
lemma isFiniteRemovalClosed_of_finiteToOne {ℬ : Set (Set ℕ)}
    (hdown : Set.IsFiniteToOneDownwardClosed ℬ)
    (huniv : Set.univ ∈ ℬ → ∀ F : Set ℕ, F.Finite → Set.univ \ F ∈ ℬ) :
    IsFiniteRemovalClosed ℬ := by
  classical
  intro N F hN hF
  by_cases hNu : N = Set.univ
  · subst hNu
    exact huniv hN F hF
  · have hne : Nᶜ.Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hempty
      exact hNu hempty
    obtain ⟨a, haN⟩ := hne
    let Ffin := hF.toFinset
    let f : ℕ → ℕ := fun x ↦ if x ∈ Ffin.toList then a else x
    have hfComp : Computable f := by
      have hp : ∀ l : List ℕ, Primrec fun x : ℕ ↦ if x ∈ l then a else x := fun l ↦ by
        induction l with
        | nil => exact Primrec.id.of_eq fun _ ↦ rfl
        | cons y l ih =>
          exact (Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const y))
            (Primrec.const a) ih).of_eq fun x ↦ by
            by_cases hxy : x = y
            · subst hxy; simp
            · simp [hxy]
      exact (hp Ffin.toList).to_comp
    have hfib : ∀ y : ℕ, (f ⁻¹' {y}).Finite := fun y ↦ by
      refine ((hF.union (Set.finite_singleton y)).subset fun x hx ↦ ?_)
      simp only [Set.mem_preimage, Set.mem_singleton_iff, f] at hx
      by_cases hxF : x ∈ Ffin.toList
      · exact Or.inl (hF.mem_toFinset.mp (Finset.mem_toList.mp hxF))
      · simp only [hxF, ↓reduceIte] at hx
        exact Or.inr hx
    have hred : Set.FiniteToOneReducible (N \ F) N := by
      refine ⟨f, hfComp, hfib, fun x ↦ ?_⟩
      by_cases hxF : x ∈ Ffin.toList
      · have hxF' : x ∈ F := hF.mem_toFinset.mp (Finset.mem_toList.mp hxF)
        have haN' : a ∉ N := haN
        simp only [f, hxF, ↓reduceIte]
        exact ⟨fun h ↦ False.elim (((Set.mem_sdiff _).mp h).2 hxF'),
          fun h ↦ False.elim (haN' h)⟩
      · have hxF' : x ∉ F := fun hx ↦ hxF (Finset.mem_toList.mpr (hF.mem_toFinset.mpr hx))
        simp only [f, hxF, ↓reduceIte]
        exact ⟨fun h ↦ ((Set.mem_sdiff _).mp h).1,
          fun h ↦ (Set.mem_sdiff _).mpr ⟨h, hxF'⟩⟩
    exact hdown.2 ((hdown.1 N hN).sdiff hF) hN hred

/-- A family `ℬ : Set (Set ℕ)` is closed under computably bounded forward images when `g '' N ∈ ℬ`
for every `N ∈ ℬ`, computable `g : ℕ → ℕ`, and computable fiber bound `B : ℕ → ℕ`. -/
def IsComputableBoundImageClosed (ℬ : Set (Set ℕ)) : Prop :=
  ∀ ⦃N : Set ℕ⦄ {g B : ℕ → ℕ},
    N ∈ ℬ → Computable g → Computable B → (∀ m : ℕ, m < B (g m)) → g '' N ∈ ℬ

/-- Definitional unfolding of `Papers.arxiv_2104_13511.IsComputableBoundImageClosed`. -/
lemma isComputableBoundImageClosed_def (ℬ : Set (Set ℕ)) :
    IsComputableBoundImageClosed ℬ = (∀ ⦃N : Set ℕ⦄ {g B : ℕ → ℕ},
      N ∈ ℬ → Computable g → Computable B → (∀ m : ℕ, m < B (g m)) → g '' N ∈ ℬ) := rfl

lemma isFiniteRemovalClosed_infiniteDeltaClass (Z : Set ℕ) (n : ℕ) :
    IsFiniteRemovalClosed (Set.infiniteDeltaClass Z n) :=
  fun _ _ hN hF ↦ Set.infiniteDeltaClass_diff_finite hN hF

lemma isFiniteRemovalClosed_infiniteSigmaClass (Z : Set ℕ) (n : ℕ) :
    IsFiniteRemovalClosed (Set.infiniteSigmaClass Z n) :=
  fun _ _ hN hF ↦ Set.infiniteSigmaClass_diff_finite hN hF

lemma isFiniteRemovalClosed_infinitePiClass (Z : Set ℕ) (n : ℕ) :
    IsFiniteRemovalClosed (Set.infinitePiClass Z n) :=
  fun _ _ hN hF ↦ Set.infinitePiClass_diff_finite hN hF

lemma isComputableBoundImageClosed_infiniteDeltaClass (Z : Set ℕ) (n : ℕ) :
    IsComputableBoundImageClosed (Set.infiniteDeltaClass Z n) :=
  fun _ _ _ hN hg hB hbound ↦
    Set.infiniteDeltaClass_image_of_computable_bound hN hg.computableIn hB.computableIn hbound

lemma isComputableBoundImageClosed_infiniteSigmaClass (Z : Set ℕ) (n : ℕ) :
    IsComputableBoundImageClosed (Set.infiniteSigmaClass Z n) :=
  fun _ _ _ hN hg hB hbound ↦
    Set.infiniteSigmaClass_image_of_computable_bound hN hg.computableIn hB.computableIn hbound

lemma isComputableBoundImageClosed_infinitePiClass (Z : Set ℕ) (n : ℕ) :
    IsComputableBoundImageClosed (Set.infinitePiClass Z n) :=
  fun _ _ _ hN hg hB hbound ↦
    Set.infinitePiClass_image_of_computable_bound hN hg.computableIn hB.computableIn hbound

/-- Sequence Lemma for `dimSI`: if `ℬ` contains only infinite sets and is closed under finite
removals, `N ∈ ℬ`, and `K(X ↾ n) / n → 1` along `N`, then `dimSI ℬ X = 1`. -/
theorem sequence_lemma_si {ℬ : Set (Set ℕ)} (hinf : ∀ N ∈ ℬ, N.Infinite)
    (hrem : IsFiniteRemovalClosed ℬ) {X : ℕ → Bool} {N : Set ℕ} (hN : N ∈ ℬ)
    (hlim : Filter.Tendsto (prefixComplexityRatio X)
      (Filter.atTop ⊓ Filter.principal N) (nhds 1)) :
    dimSI ℬ X = 1 := by
  have hle : dimSI ℬ X ≤ 1 := dimSI_le_one ⟨N, hN⟩ hinf X
  refine le_antisymm hle (le_of_forall_pos_le_add fun ε hε ↦ ?_)
  rw [Metric.tendsto_nhds] at hlim
  obtain ⟨m, hm⟩ := Filter.eventually_atTop.mp ((Filter.eventually_inf_principal).mp
    (hlim ε hε))
  let Nm : Set ℕ := N \ Set.Iio (max m 1)
  have hNm_mem : Nm ∈ ℬ := hrem hN (Set.finite_Iio (max m 1))
  have hNm_inf : Nm.Infinite := hinf Nm hNm_mem
  have h_inf_ge : 1 - ε ≤ sInf (prefixComplexityRatio X '' (Nm \ {0})) := by
    obtain ⟨n₀, hn₀⟩ := (hNm_inf.sdiff (Set.finite_singleton 0)).nonempty
    refine le_csInf ⟨prefixComplexityRatio X n₀, n₀, hn₀, rfl⟩ ?_
    rintro _ ⟨n, ⟨⟨hnN, hnI⟩, -⟩, rfl⟩
    have hn_ge : m ≤ n := by
      simp only [Set.mem_Iio, not_lt] at hnI
      exact (le_max_left m 1).trans hnI
    have hdist := hm n hn_ge hnN
    rw [Real.dist_eq, abs_lt] at hdist
    linarith
  have hsup : sInf (prefixComplexityRatio X '' (Nm \ {0})) ≤ dimSI ℬ X := by
    rw [dimSI_def]
    exact le_csSup ⟨1, by
      rintro _ ⟨S, hS, rfl⟩
      exact sInf_prefixComplexityRatio_le_one (hinf S hS)⟩ ⟨Nm, hNm_mem, rfl⟩
  linarith

/-- Sequence Lemma for `dimIS`: if `ℬ` contains only infinite sets and is closed under finite
removals, `N ∈ ℬ`, and `K(X ↾ n) / n → 0` along `N`, then `dimIS ℬ X = 0`. -/
theorem sequence_lemma_is {ℬ : Set (Set ℕ)} (hinf : ∀ N ∈ ℬ, N.Infinite)
    (hrem : IsFiniteRemovalClosed ℬ) {X : ℕ → Bool} {N : Set ℕ} (hN : N ∈ ℬ)
    (hlim : Filter.Tendsto (prefixComplexityRatio X)
      (Filter.atTop ⊓ Filter.principal N) (nhds 0)) :
    dimIS ℬ X = 0 := by
  have hge : 0 ≤ dimIS ℬ X := zero_le_dimIS ⟨N, hN⟩ hinf X
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) hge
  rw [Metric.tendsto_nhds] at hlim
  obtain ⟨m, hm⟩ := Filter.eventually_atTop.mp ((Filter.eventually_inf_principal).mp
    (hlim ε hε))
  let Nm : Set ℕ := N \ Set.Iio (max m 1)
  have hNm_mem : Nm ∈ ℬ := hrem hN (Set.finite_Iio (max m 1))
  have hNm_inf : Nm.Infinite := hinf Nm hNm_mem
  have h_sup_le : sSup (prefixComplexityRatio X '' (Nm \ {0})) ≤ ε := by
    obtain ⟨n₀, hn₀⟩ := (hNm_inf.sdiff (Set.finite_singleton 0)).nonempty
    refine csSup_le ⟨prefixComplexityRatio X n₀, n₀, hn₀, rfl⟩ ?_
    rintro _ ⟨n, ⟨⟨hnN, hnI⟩, -⟩, rfl⟩
    have hn_ge : m ≤ n := by
      simp only [Set.mem_Iio, not_lt] at hnI
      exact (le_max_left m 1).trans hnI
    have hdist := hm n hn_ge hnN
    rw [Real.dist_eq, sub_zero, abs_lt] at hdist
    linarith
  have hinf_le : dimIS ℬ X ≤ sSup (prefixComplexityRatio X '' (Nm \ {0})) := by
    rw [dimIS_def]
    exact csInf_le ⟨0, by
      rintro _ ⟨S, hS, rfl⟩
      exact zero_le_sSup_prefixComplexityRatio (hinf S hS)⟩ ⟨Nm, hNm_mem, rfl⟩
  linarith

/-- Helper reducing a limit along an increasing enumeration `Set.range f = N` to a limit along
`Filter.atTop ⊓ Filter.principal N`. -/
lemma tendsto_atTop_principal_of_strictMono_range {g : ℕ → ℝ} {f : ℕ → ℕ} {N : Set ℕ} {L : ℝ}
    (hf_mono : StrictMono f) (hf_range : Set.range f = N)
    (hlim : Filter.Tendsto (fun k ↦ g (f k)) Filter.atTop (nhds L)) :
    Filter.Tendsto g (Filter.atTop ⊓ Filter.principal N) (nhds L) := by
  rw [Metric.tendsto_nhds] at hlim ⊢
  intro ε hε
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp (hlim ε hε)
  rw [Filter.eventually_inf_principal, Filter.eventually_atTop]
  refine ⟨f K, fun n hn hnN ↦ ?_⟩
  rw [← hf_range] at hnN
  obtain ⟨k, rfl⟩ := hnN
  have hKk : K ≤ k := by
    by_contra! hlt
    exact (hf_mono hlt).not_ge hn
  exact hK k hKk

/-- Sequence-enumerated formulation of the Sequence Lemma for `dimSI`: if `f` is strictly monotone
with `Set.range f ∈ ℬ` and `K(X ↾ f k) / f k → 1`, then `dimSI ℬ X = 1`. -/
theorem sequence_lemma_si_of_seq {ℬ : Set (Set ℕ)} (hinf : ∀ N ∈ ℬ, N.Infinite)
    (hrem : IsFiniteRemovalClosed ℬ) {X : ℕ → Bool} {f : ℕ → ℕ} (hf_mono : StrictMono f)
    (hf_mem : Set.range f ∈ ℬ)
    (hlim : Filter.Tendsto (fun k ↦ prefixComplexityRatio X (f k)) Filter.atTop (nhds 1)) :
    dimSI ℬ X = 1 :=
  sequence_lemma_si hinf hrem hf_mem
    (tendsto_atTop_principal_of_strictMono_range hf_mono rfl hlim)

/-- Sequence-enumerated formulation of the Sequence Lemma for `dimIS`: if `f` is strictly monotone
with `Set.range f ∈ ℬ` and `K(X ↾ f k) / f k → 0`, then `dimIS ℬ X = 0`. -/
theorem sequence_lemma_is_of_seq {ℬ : Set (Set ℕ)} (hinf : ∀ N ∈ ℬ, N.Infinite)
    (hrem : IsFiniteRemovalClosed ℬ) {X : ℕ → Bool} {f : ℕ → ℕ} (hf_mono : StrictMono f)
    (hf_mem : Set.range f ∈ ℬ)
    (hlim : Filter.Tendsto (fun k ↦ prefixComplexityRatio X (f k)) Filter.atTop (nhds 0)) :
    dimIS ℬ X = 0 :=
  sequence_lemma_is hinf hrem hf_mem
    (tendsto_atTop_principal_of_strictMono_range hf_mono rfl hlim)

end ClosureAndSequenceLemma

section DoubleSegmentLemma

private lemma log2_mono {a b : ℕ} (hab : a ≤ b) : Nat.log2 a ≤ Nat.log2 b := by
  by_cases ha : a = 0
  · subst ha; exact Nat.zero_le _
  · exact (Nat.le_log2 (by omega)).mpr ((Nat.log2_self_le ha).trans hab)

private lemma nat_sq_le_two_pow_of_four_le {e : ℕ} (he : 4 ≤ e) : e * e ≤ 2 ^ e := by
  induction e, he using Nat.le_induction with
  | base => decide
  | succ k _ ih =>
    have hquad : 2 * k + 1 ≤ k * k := by nlinarith
    calc (k + 1) * (k + 1)
        = k * k + (2 * k + 1) := by ring
      _ ≤ k * k + k * k := Nat.add_le_add_left hquad _
      _ = 2 * (k * k) := by ring
      _ ≤ 2 * 2 ^ k := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (k + 1) := by rw [Nat.pow_succ']

/-- Unshifted segment-alternation sequence `A n · 1_P(k_n)`, used in the repaired `dimIS`
Double Segment Lemma so disjoint segments sample disjoint slices of a Martin-Löf random `R`. -/
noncomputable def unshiftedSegSeq (s : ℕ → ℕ) (P : ℕ → Prop) (A : ℕ → Bool) (n : ℕ) : Bool :=
  @ite Bool (s 0 ≤ n ∧ P (segIndex s n)) (Classical.propDecidable _) (A n) false

/-- Definitional characterization of `Papers.arxiv_2104_13511.unshiftedSegSeq`. -/
lemma unshiftedSegSeq_def (s : ℕ → ℕ) (P : ℕ → Prop) (A : ℕ → Bool) (n : ℕ) :
    unshiftedSegSeq s P A n = @ite Bool (s 0 ≤ n ∧ P (segIndex s n)) (Classical.propDecidable _)
      (A n) false := rfl

lemma unshiftedSegSeq_eq_of_mem {s : ℕ → ℕ} (hs : StrictMono s) {P : ℕ → Prop} (A : ℕ → Bool)
    {k j : ℕ} (hlo : s k ≤ j) (hhi : j < s (k + 1)) (hk : P k) :
    unshiftedSegSeq s P A j = A j := by
  have hk_eq : segIndex s j = k := segIndex_eq_of_mem_Ico hs hlo hhi
  have hs0 : s 0 ≤ j := (hs.monotone (Nat.zero_le k)).trans hlo
  rw [unshiftedSegSeq_def, hk_eq]
  simp [hs0, hk]

lemma unshiftedSegSeq_eq_false_of_not_mem {s : ℕ → ℕ} (hs : StrictMono s) {P : ℕ → Prop}
    (A : ℕ → Bool) {k j : ℕ} (hlo : s k ≤ j) (hhi : j < s (k + 1)) (hk : ¬ P k) :
    unshiftedSegSeq s P A j = false := by
  have hk_eq : segIndex s j = k := segIndex_eq_of_mem_Ico hs hlo hhi
  rw [unshiftedSegSeq_def, hk_eq]
  simp [hk]

/-- Zero-block complexity upper bound for `unshiftedSegSeq`: if `¬ P k` holds and
`s k ≤ n ≤ s (k + 1)`, then
`K(unshiftedSegSeq s P A ↾ n) ≤ 2 * s k + 2 * Nat.log2 (n - s k) + c_zero`. -/
lemma unshiftedSegSeq_zero_slice_upper :
    ∃ c : ℕ, ∀ {s : ℕ → ℕ} (_hs : StrictMono s) {P : ℕ → Prop} (A : ℕ → Bool)
      {k n : ℕ}, s k ≤ n → n ≤ s (k + 1) → ¬ P k →
        Computability.prefixComplexity
            (Computability.prefixWord (unshiftedSegSeq s P A) n) ≤
          2 * s k + 2 * Nat.log2 (n - s k) + c := by
  obtain ⟨c, hc⟩ := prefixComplexity_prefixWord_le_of_zero_slice
  refine ⟨c, fun {s} hs P A k n hlo hhi hk ↦ ?_⟩
  exact hc (unshiftedSegSeq s P A) (s k) n hlo fun j hj₁ hj₂ ↦
    unshiftedSegSeq_eq_false_of_not_mem hs A hj₁ (hj₂.trans_le hhi) hk

private lemma strictMono_le_id {s : ℕ → ℕ} (hs : StrictMono s) : ∀ k : ℕ, k ≤ s k
  | 0 => Nat.zero_le _
  | k + 1 => Nat.succ_le_of_lt ((strictMono_le_id hs k).trans_lt (hs (Nat.lt_succ_self k)))

/-- Computability of `segIndex s` for any computable strictly monotone scale `s : ℕ → ℕ`. -/
lemma computable_segIndex {s : ℕ → ℕ} (hs_mono : StrictMono s) (hs_comp : Computable s) :
    Computable (segIndex s) := by
  let step (n : ℕ) (p : ℕ × ℕ) : ℕ := if s p.1 ≤ n then p.1 else p.2
  let recFn (n m : ℕ) : ℕ := Nat.rec (motive := fun _ ↦ ℕ) 0 (fun k acc ↦ step n (k, acc)) m
  have hstep : Computable₂ step := by
    have hcond : Computable fun q : ℕ × (ℕ × ℕ) ↦ decide (s q.2.1 ≤ q.1) :=
      Primrec.nat_le.decide.to_comp.comp
        (hs_comp.comp (Computable.fst.comp Computable.snd)) Computable.fst
    exact Computable₂.mk ((Computable.cond hcond (Computable.fst.comp Computable.snd)
      (Computable.snd.comp Computable.snd)).of_eq fun q ↦ by
        dsimp [step]; by_cases h : s q.2.1 ≤ q.1 <;> simp [h])
  have hf_comp : Computable fun n ↦ recFn n (n + 1) :=
    Computable.nat_rec Primrec.succ.to_comp (Computable.const 0) hstep
  refine hf_comp.of_eq fun n ↦ ?_
  by_cases hn : s 0 ≤ n
  · have hrec : ∀ m : ℕ,
        s (recFn n m) ≤ n ∧ ∀ k < m, s k ≤ n → k ≤ recFn n m := fun m ↦ by
      induction m with
      | zero => exact ⟨hn, fun _ hk _ ↦ absurd hk (Nat.not_lt_zero _)⟩
      | succ m ih =>
        change s (if s m ≤ n then m else recFn n m) ≤ n ∧
          ∀ k < m + 1, s k ≤ n → k ≤ if s m ≤ n then m else recFn n m
        by_cases hsm : s m ≤ n
        · simp only [hsm, ↓reduceIte]
          exact ⟨trivial, fun k hk _ ↦ Nat.lt_succ_iff.mp hk⟩
        · simp only [hsm, ↓reduceIte]
          exact ⟨ih.1, fun k hk hsk ↦ ih.2 k (lt_of_le_of_ne (Nat.lt_succ_iff.mp hk)
            fun heq ↦ hsm (heq ▸ hsk)) hsk⟩
    obtain ⟨h_le, h_max⟩ := hrec (n + 1)
    have hbdd : BddAbove {k : ℕ | s k ≤ n} :=
      ⟨n, fun k hk ↦ (strictMono_le_id hs_mono k).trans hk⟩
    have hseg_lt : segIndex s n < n + 1 := Nat.lt_succ_of_le
      ((strictMono_le_id hs_mono _).trans (segIndex_spec hs_mono hn).1)
    exact le_antisymm (le_csSup hbdd h_le) (h_max (segIndex s n) hseg_lt
      (segIndex_spec hs_mono hn).1)
  · have hrec0 : ∀ m : ℕ, recFn n m = 0 := fun m ↦ by
      induction m with
      | zero => rfl
      | succ m ih =>
        change (if s m ≤ n then m else recFn n m) = 0
        have hsm : ¬ s m ≤ n := fun h ↦ hn ((hs_mono.monotone (Nat.zero_le m)).trans h)
        simp only [hsm, ↓reduceIte, ih]
    have hempty : {k : ℕ | s k ≤ n} = ∅ := by
      ext k
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      exact fun h ↦ hn ((hs_mono.monotone (Nat.zero_le k)).trans h)
    rw [hrec0 (n + 1), segIndex_def, hempty, csSup_empty]
    rfl

/-- Immunity sampling lemma: if `ℬ` is closed under finite removals and computably bounded forward
images, `X₀` is `ℬ`-immune, `s` is strictly monotone and computable, `d ≥ 1`, and `u : ℕ → ℕ` is
computable with `n ≤ u n`, then every `N ∈ ℬ` contains infinitely many `n` with `s d ≤ u n` and
`segIndex s (u n) / d ∉ X₀`. -/
lemma exists_infinitely_many_not_mem_of_classImmune {ℬ : Set (Set ℕ)}
    (hinf : ∀ N ∈ ℬ, N.Infinite) (hrem : IsFiniteRemovalClosed ℬ)
    (himg : IsComputableBoundImageClosed ℬ) {s : ℕ → ℕ} (hs_mono : StrictMono s)
    (hs_comp : Computable s) (d : ℕ) (hd : 1 ≤ d) {u : ℕ → ℕ} (hu_comp : Computable u)
    (hu_ge : ∀ n : ℕ, n ≤ u n) {X₀ : Set ℕ} (hX₀ : Set.ClassImmune ℬ X₀) {N : Set ℕ}
    (hN : N ∈ ℬ) :
    ({n ∈ N | s d ≤ u n ∧ segIndex s (u n) / d ∉ X₀}).Infinite := by
  by_contra hfin
  rw [Set.not_infinite] at hfin
  let F : Set ℕ := Set.Iio (s d) ∪ {n ∈ N | s d ≤ u n ∧ segIndex s (u n) / d ∉ X₀}
  have hF : F.Finite := (Set.finite_Iio (s d)).union hfin
  let N' : Set ℕ := N \ F
  have hN'_mem : N' ∈ ℬ := hrem hN hF
  have hN'_inf : N'.Infinite := hinf N' hN'_mem
  let g : ℕ → ℕ := fun n ↦ segIndex s (u n) / d
  let B : ℕ → ℕ := fun j ↦ s (d * j + d)
  have hg_comp : Computable g :=
    Primrec.nat_div.to_comp.comp ((computable_segIndex hs_mono hs_comp).comp hu_comp)
      (Computable.const d)
  have hB_comp : Computable B :=
    hs_comp.comp (Primrec.nat_add.to_comp.comp
      (Primrec.nat_mul.to_comp.comp (Computable.const d) Computable.id) (Computable.const d))
  have hbound : ∀ m : ℕ, m < B (g m) := fun m ↦ by
    by_cases hm0 : u m < s 0
    · have h0 : g m = 0 := by
        have hs0 : segIndex s (u m) = 0 := by
          have hempty : {k | s k ≤ u m} = ∅ := by
            ext k
            simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
            intro hk
            exact hm0.not_ge ((hs_mono.monotone (Nat.zero_le k)).trans hk)
          rw [segIndex_def, hempty, csSup_empty]
          rfl
        simp [g, hs0]
      have hd1 : 1 ≤ d * g m + d := by omega
      exact (hu_ge m).trans_lt (hm0.trans (hs_mono (by omega)))
    · obtain ⟨_, hhi⟩ := segIndex_spec hs_mono (not_lt.mp hm0)
      have hdiv : segIndex s (u m) + 1 ≤ d * (segIndex s (u m) / d) + d := by
        have := Nat.div_add_mod (segIndex s (u m)) d
        have hmod : segIndex s (u m) % d < d := Nat.mod_lt _ hd
        omega
      exact (hu_ge m).trans_lt (hhi.trans_le (hs_mono.monotone hdiv))
  have hgN'_mem : g '' N' ∈ ℬ := himg hN'_mem hg_comp hB_comp hbound
  have hgN'_inf : (g '' N').Infinite := hinf _ hgN'_mem
  have hgN'_sub : g '' N' ⊆ X₀ := by
    rintro _ ⟨n, ⟨hnN, hnF⟩, rfl⟩
    by_contra hnX₀
    have hnsd : s d ≤ u n := by
      have hsdn : s d ≤ n := by
        by_contra! hlt
        exact hnF (Or.inl hlt)
      exact hsdn.trans (hu_ge n)
    exact hnF (Or.inr ⟨hnN, hnsd, hnX₀⟩)
  exact hX₀.2 (g '' N') hgN'_mem hgN'_inf hgN'_sub

/-- Double Segment Lemma for `dimSI`: if `ℬ` is a nonempty family of infinite sets closed under
finite removals and computably bounded forward images, `X₀` is `ℬ`-immune, and
`X := {2 * j | j ∈ X₀}`, then `B(n) := A(n - s_{k_n}) · 1_X(k_n)` satisfies `dimSI ℬ B = 0`. -/
theorem double_segment_lemma_si {ℬ : Set (Set ℕ)} (hℬ : ℬ.Nonempty)
    (hinf : ∀ N ∈ ℬ, N.Infinite) (hrem : IsFiniteRemovalClosed ℬ)
    (himg : IsComputableBoundImageClosed ℬ) {X₀ : Set ℕ} (hX₀ : Set.ClassImmune ℬ X₀)
    (A : ℕ → Bool) :
    dimSI ℬ (segSeq blockScale (fun k ↦ k ∈ {2 * j | j ∈ X₀}) A) = 0 := by
  let X : Set ℕ := {2 * j | j ∈ X₀}
  set B : ℕ → Bool := segSeq blockScale (fun k ↦ k ∈ X) A
  have hge : 0 ≤ dimSI ℬ B := zero_le_dimSI hℬ hinf B
  refine le_antisymm ?_ hge
  obtain ⟨N₀, hN₀⟩ := hℬ
  rw [dimSI_def]
  refine csSup_le ⟨_, N₀, hN₀, rfl⟩ ?_
  rintro _ ⟨N, hN, rfl⟩
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨d, hd⟩ := exists_nat_one_div_lt hε
  obtain ⟨c, hc⟩ := segSeq_double_zero_slice_upper
  have hcomp_s : Computable blockScale :=
    (Primrec.nat_pow.comp (Primrec.const 2) (Primrec.nat_mul.comp Primrec.id
      Primrec.id)).to_comp.of_eq fun _ ↦ rfl
  have hinf_bad := exists_infinitely_many_not_mem_of_classImmune hinf hrem himg
    strictMono_blockScale hcomp_s 2 (by decide) Computable.id (fun _ ↦ le_rfl) hX₀ hN
  let M : ℕ := max 4 ((2 + 2 + c) * (d + 1) + 1)
  obtain ⟨n, ⟨hnN, hns2, hn_notX₀⟩, hngt⟩ := hinf_bad.exists_gt (blockScale M)
  have hns0 : blockScale 0 ≤ n :=
    (strictMono_blockScale.monotone (Nat.zero_le 2)).trans hns2
  set k : ℕ := segIndex blockScale n
  have hspec : blockScale k ≤ n ∧ n < blockScale (k + 1) :=
    segIndex_spec strictMono_blockScale hns0
  have hk_ge_M : M ≤ k := by
    by_contra! hlt
    have hlt1 : k + 1 ≤ M := hlt
    have h1 : n < blockScale (k + 1) := hspec.2
    have h2 : blockScale (k + 1) ≤ blockScale M := strictMono_blockScale.monotone hlt1
    omega
  have hk1 : 1 ≤ k := by omega
  have hks_lo : blockScale k ≤ n := hspec.1
  have hks_hi : n < blockScale (k + 1) := hspec.2
  have hk_notX : k ∉ X := by
    rintro ⟨j, hjX₀, hj_eq⟩
    have hj_div : k / 2 = j := by omega
    exact hn_notX₀ (hj_div ▸ hjX₀)
  have hk_prev_notX : k - 1 ∉ X := by
    rintro ⟨j, hjX₀, hj_eq⟩
    have hj_div : k / 2 = j := by omega
    exact hn_notX₀ (hj_div ▸ hjX₀)
  have hup := hc strictMono_blockScale A hk1 hks_lo hks_hi.le hk_prev_notX hk_notX
  change Computability.prefixComplexity (Computability.prefixWord B n) ≤
      2 * blockScale (k - 1) + 2 * Nat.log2 (n - blockScale (k - 1)) + c at hup
  have hlog_le : Nat.log2 (n - blockScale (k - 1)) ≤ (k + 1) * (k + 1) :=
    (log2_mono ((Nat.sub_le _ _).trans hks_hi.le)).trans (log2_blockScale (k + 1)).le
  have hk_ge4 : 4 ≤ k := le_trans (le_max_left 4 _) hk_ge_M
  have hk1_ge4 : 4 ≤ k + 1 := by omega
  have hsq_le : (k + 1) * (k + 1) ≤ blockScale (k - 1) := by
    have hpow1 : (k + 1) * (k + 1) ≤ 2 ^ (k + 1) := nat_sq_le_two_pow_of_four_le hk1_ge4
    have hpow2 : k + 1 ≤ (k - 1) * (k - 1) := by
      have : 4 ≤ k := hk_ge4
      nlinarith [Nat.sub_add_cancel hk1]
    exact hpow1.trans (by simpa [blockScale_def] using Nat.pow_le_pow_right (by decide) hpow2)
  have hstep_pow : (2 + 2 + c) * (d + 1) ≤ 2 ^ (2 * (k - 1) + 1) := by
    have h1 : (2 + 2 + c) * (d + 1) < M := (Nat.lt_succ_self _).trans_le (le_max_right 4 _)
    have h2 : M ≤ 2 * (k - 1) + 1 := by omega
    exact (h1.trans_le h2).le.trans Nat.lt_two_pow_self.le
  have hsk1_pos : 1 ≤ blockScale (k - 1) := blockScale_pos (k - 1)
  have hK_le : Computability.prefixComplexity (Computability.prefixWord B n) ≤
      2 * blockScale (k - 1) + 2 * blockScale (k - 1) + c := by omega
  have hmulNat : (d + 1) * Computability.prefixComplexity (Computability.prefixWord B n) ≤ n := by
    calc (d + 1) * Computability.prefixComplexity (Computability.prefixWord B n)
        ≤ (d + 1) * (2 * blockScale (k - 1) + 2 * blockScale (k - 1) + c) :=
          Nat.mul_le_mul_left _ hK_le
      _ ≤ (d + 1) *
            (2 * blockScale (k - 1) + 2 * blockScale (k - 1) + c * blockScale (k - 1)) := by
          have hcs : c ≤ c * blockScale (k - 1) := Nat.le_mul_of_pos_right c hsk1_pos
          exact Nat.mul_le_mul_left _ (by omega)
      _ = (2 + 2 + c) * (d + 1) * blockScale (k - 1) := by ring
      _ ≤ 2 ^ (2 * (k - 1) + 1) * blockScale (k - 1) := Nat.mul_le_mul_right _ hstep_pow
      _ = blockScale k := by
          have := two_pow_mul_blockScale (k - 1)
          rwa [Nat.sub_add_cancel hk1] at this
      _ ≤ n := hks_lo
  have hn_pos : 0 < n := lt_of_lt_of_le (blockScale_pos k) hks_lo
  have hd_pos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  have hcast : ((d : ℝ) + 1) *
      (Computability.prefixComplexity (Computability.prefixWord B n) : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast hmulNat
  have hratio : prefixComplexityRatio B n ≤ 1 / ((d : ℝ) + 1) := by
    rw [prefixComplexityRatio_def, div_le_iff₀ hnR]
    calc (Computability.prefixComplexity (Computability.prefixWord B n) : ℝ)
        ≤ (n : ℝ) / ((d : ℝ) + 1) := by rw [le_div_iff₀' hd_pos]; exact hcast
      _ = (1 / ((d : ℝ) + 1)) * (n : ℝ) := by ring
  have hn_mem : n ∈ N \ {0} := ⟨hnN, Set.notMem_singleton_iff.mpr hn_pos.ne'⟩
  exact (csInf_le (bddBelow_prefixComplexityRatio_image B (N \ {0})) ⟨n, hn_mem, rfl⟩).trans
    (hratio.trans (by linarith))

/-- Double Segment Lemma for `dimIS`: if `ℬ` is a nonempty family of infinite sets closed under
finite removals and computably bounded forward images, `X₀` is `ℬ`-immune, `R` is Martin-Löf
random, and `X := {2 * j | j ∈ X₀}`, then `B(n) := R(n) · 1_{\overline{X}}(k_n)` satisfies
`dimIS ℬ B = 1`. -/
theorem double_segment_lemma_is {ℬ : Set (Set ℕ)} (hℬ : ℬ.Nonempty)
    (hinf : ∀ N ∈ ℬ, N.Infinite) (hrem : IsFiniteRemovalClosed ℬ)
    (himg : IsComputableBoundImageClosed ℬ) {X₀ : Set ℕ} (hX₀ : Set.ClassImmune ℬ X₀)
    {R : ℕ → Bool} (hR : Computability.IsMartinLofRandom R) :
    dimIS ℬ (unshiftedSegSeq blockScale (fun k ↦ k ∉ {2 * j | j ∈ X₀}) R) = 1 := by
  let X : Set ℕ := {2 * j | j ∈ X₀}
  set B : ℕ → Bool := unshiftedSegSeq blockScale (fun k ↦ k ∉ X) R
  have hle : dimIS ℬ B ≤ 1 := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨N₀, hN₀⟩ := hℬ
    obtain ⟨m₀, hm₀⟩ := tendsto_prefixComplexityRatio_le_one B ε hε
    let Nm : Set ℕ := N₀ \ Set.Iio (max m₀ 1)
    have hNm_mem : Nm ∈ ℬ := hrem hN₀ (Set.finite_Iio (max m₀ 1))
    have hNm_inf : Nm.Infinite := hinf Nm hNm_mem
    have h_sup_le : sSup (prefixComplexityRatio B '' (Nm \ {0})) ≤ 1 + ε := by
      obtain ⟨n₀, hn₀⟩ := (hNm_inf.sdiff (Set.finite_singleton 0)).nonempty
      refine csSup_le ⟨prefixComplexityRatio B n₀, n₀, hn₀, rfl⟩ ?_
      rintro _ ⟨n, ⟨⟨-, hnI⟩, -⟩, rfl⟩
      simp only [Set.mem_Iio, not_lt] at hnI
      exact hm₀ n ((le_max_left m₀ 1).trans hnI)
    have hinf_le : dimIS ℬ B ≤ sSup (prefixComplexityRatio B '' (Nm \ {0})) := by
      rw [dimIS_def]
      exact csInf_le ⟨0, by
        rintro _ ⟨S, hS, rfl⟩
        exact zero_le_sSup_prefixComplexityRatio (hinf S hS)⟩ ⟨Nm, hNm_mem, rfl⟩
    linarith
  refine le_antisymm hle ?_
  obtain ⟨N₀, hN₀⟩ := hℬ
  rw [dimIS_def]
  refine le_csInf ⟨_, N₀, hN₀, rfl⟩ ?_
  rintro _ ⟨N, hN, rfl⟩
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨d, hd⟩ := exists_nat_one_div_lt hε
  obtain ⟨c, hc⟩ := prefixComplexity_prefixWord_ge_of_random_slice hR
  have hcomp_s : Computable blockScale :=
    (Primrec.nat_pow.comp (Primrec.const 2) (Primrec.nat_mul.comp Primrec.id
      Primrec.id)).to_comp.of_eq fun _ ↦ rfl
  have hinf_bad := exists_infinitely_many_not_mem_of_classImmune hinf hrem himg
    strictMono_blockScale hcomp_s 2 (by decide) Computable.id (fun _ ↦ le_rfl) hX₀ hN
  let M : ℕ := (4 + c) * (d + 1) + 2
  obtain ⟨n, ⟨hnN, hns2, hn_notX₀⟩, hngt⟩ := hinf_bad.exists_gt (blockScale M)
  have hns0 : blockScale 0 ≤ n :=
    (strictMono_blockScale.monotone (Nat.zero_le 2)).trans hns2
  set k : ℕ := segIndex blockScale n
  have hspec : blockScale k ≤ n ∧ n < blockScale (k + 1) :=
    segIndex_spec strictMono_blockScale hns0
  have hk_ge_M : M ≤ k := by
    by_contra! hlt
    have h1 : n < blockScale (k + 1) := hspec.2
    have h2 : blockScale (k + 1) ≤ blockScale M := strictMono_blockScale.monotone hlt
    omega
  have hk1 : 1 ≤ k := by omega
  have hks_lo : blockScale k ≤ n := hspec.1
  have hks_hi : n < blockScale (k + 1) := hspec.2
  have hk_notX : k ∉ X := by
    rintro ⟨j, hjX₀, hj_eq⟩
    have hj_div : k / 2 = j := by omega
    exact hn_notX₀ (hj_div ▸ hjX₀)
  have hk_prev_notX : k - 1 ∉ X := by
    rintro ⟨j, hjX₀, hj_eq⟩
    have hj_div : k / 2 = j := by omega
    exact hn_notX₀ (hj_div ▸ hjX₀)
  have hB_eqOn : ∀ j, blockScale (k - 1) ≤ j → j < n → B j = R j := by
    intro j hj₁ hj₂
    by_cases hjk : j < blockScale k
    · have hk_eq : k - 1 + 1 = k := Nat.sub_add_cancel hk1
      exact unshiftedSegSeq_eq_of_mem strictMono_blockScale R hj₁ (hk_eq ▸ hjk) hk_prev_notX
    · exact unshiftedSegSeq_eq_of_mem strictMono_blockScale R (not_lt.mp hjk) (hj₂.trans hks_hi)
        hk_notX
  have hlow := hc B (blockScale (k - 1)) n
    ((strictMono_blockScale.monotone (Nat.sub_le k 1)).trans hks_lo) hB_eqOn
  have hstep_pow : (4 + c) * (d + 1) ≤ 2 ^ (2 * (k - 1) + 1) := by
    have h1 : (4 + c) * (d + 1) < 2 * (k - 1) + 1 := by omega
    exact h1.le.trans Nat.lt_two_pow_self.le
  have hsk1_pos : 1 ≤ blockScale (k - 1) := blockScale_pos (k - 1)
  have hprod_le : (4 * blockScale (k - 1) + c) * (d + 1) ≤ n := by
    calc (4 * blockScale (k - 1) + c) * (d + 1)
        ≤ (4 * blockScale (k - 1) + c * blockScale (k - 1)) * (d + 1) := by
          have hcs : c ≤ c * blockScale (k - 1) := Nat.le_mul_of_pos_right c hsk1_pos
          exact Nat.mul_le_mul_right _ (Nat.add_le_add_left hcs _)
      _ = (4 + c) * (d + 1) * blockScale (k - 1) := by ring
      _ ≤ 2 ^ (2 * (k - 1) + 1) * blockScale (k - 1) := Nat.mul_le_mul_right _ hstep_pow
      _ = blockScale k := by
          have := two_pow_mul_blockScale (k - 1)
          rwa [Nat.sub_add_cancel hk1] at this
      _ ≤ n := hks_lo
  have hmulNat :
      d * n ≤ (d + 1) * Computability.prefixComplexity (Computability.prefixWord B n) := by
    have h1 : (d + 1) * n ≤
        (d + 1) * Computability.prefixComplexity (Computability.prefixWord B n) +
          (4 * blockScale (k - 1) + c) * (d + 1) := by
      calc (d + 1) * n
          ≤ (d + 1) * (Computability.prefixComplexity (Computability.prefixWord B n) +
              (4 * blockScale (k - 1) + c)) := Nat.mul_le_mul_left _ (by omega)
        _ = (d + 1) * Computability.prefixComplexity (Computability.prefixWord B n) +
              (4 * blockScale (k - 1) + c) * (d + 1) := by ring
    have h2 : d * n + n = (d + 1) * n := by ring
    omega
  have hn_pos : 0 < n := lt_of_lt_of_le (blockScale_pos k) hks_lo
  have hd_pos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  have hcast : (d : ℝ) * (n : ℝ) ≤
      ((d : ℝ) + 1) * (Computability.prefixComplexity (Computability.prefixWord B n) : ℝ) := by
    exact_mod_cast hmulNat
  have hratio : 1 - 1 / ((d : ℝ) + 1) ≤ prefixComplexityRatio B n := by
    rw [prefixComplexityRatio_def, le_div_iff₀ hnR]
    calc (1 - 1 / ((d : ℝ) + 1)) * (n : ℝ)
        = ((d : ℝ) * (n : ℝ)) / ((d : ℝ) + 1) := by field_simp [hd_pos.ne']; ring
      _ ≤ (Computability.prefixComplexity (Computability.prefixWord B n) : ℝ) := by
          rw [div_le_iff₀' hd_pos]; exact hcast
  have hn_mem : n ∈ N \ {0} := ⟨hnN, Set.notMem_singleton_iff.mpr hn_pos.ne'⟩
  have hsup := le_csSup (bddAbove_prefixComplexityRatio_image B (N \ {0})) ⟨n, hn_mem, rfl⟩
  linarith

end DoubleSegmentLemma

section EndpointConvergenceAndSeparation

/-- Along any infinite set `S₀`, the right endpoints `s (d * j + r + 1)` of `R`-blocks
satisfy `K(segSeq s P R ↾ n) / n → 1` whenever `s` satisfies `2 ^ (2 * k + 1) * s k ≤ s (k + 1)`
and `P (d * j + r)` holds for every `j ∈ S₀`. -/
lemma tendsto_segSeq_random_right_endpoints {s : ℕ → ℕ} (hs_mono : StrictMono s)
    (hs_pos : ∀ k, 0 < s k) (hs_step : ∀ k, 2 ^ (2 * k + 1) * s k ≤ s (k + 1))
    {d : ℕ} (hd : 1 ≤ d) (r : ℕ) {S₀ : Set ℕ} (hS₀_inf : S₀.Infinite)
    {R : ℕ → Bool} (hR : Computability.IsMartinLofRandom R)
    (P : ℕ → Prop) (hP : ∀ j ∈ S₀, P (d * j + r)) :
    let f : ℕ → ℕ := fun k ↦ s (d * Nat.nth (· ∈ S₀) k + r + 1)
    StrictMono f ∧
      Filter.Tendsto (fun k ↦ prefixComplexityRatio (segSeq s P R) (f k))
        Filter.atTop (nhds 1) := by
  intro f
  have hnth_mono : StrictMono (Nat.nth (· ∈ S₀)) :=
    Nat.nth_strictMono (p := (· ∈ S₀)) hS₀_inf
  have hf_mono : StrictMono f :=
    hs_mono.comp (strictMono_nat_of_lt_succ fun k ↦ by
      have h := hnth_mono (Nat.lt_succ_self k); nlinarith)
  refine ⟨hf_mono, ?_⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨m₀, hm₀⟩ := tendsto_prefixComplexityRatio_le_one (segSeq s P R) (ε / 2) (half_pos hε)
  obtain ⟨q, hq⟩ := exists_nat_one_div_lt hε
  obtain ⟨c, hc⟩ := segSeq_random_slice_lower hR
  let M : ℕ := max m₀ ((3 + c) * (q + 1) + 1)
  rw [Filter.eventually_atTop]
  refine ⟨M, fun k hk ↦ ?_⟩
  let j := Nat.nth (· ∈ S₀) k
  have hj_mem : j ∈ S₀ := Nat.nth_mem_of_infinite (p := (· ∈ S₀)) hS₀_inf k
  have hj_ge : M ≤ j := hk.trans (hnth_mono.id_le k)
  let idx := d * j + r
  have hidx_ge_j : j ≤ idx := (Nat.le_mul_of_pos_left j hd).trans (Nat.le_add_right _ _)
  have hlow := hc hs_mono idx (hP j hj_mem)
  have hpow_gt : (3 + c) * (q + 1) ≤ 2 ^ (2 * idx + 1) := by
    have h1 : (3 + c) * (q + 1) < M := (Nat.lt_succ_self _).trans_le (le_max_right m₀ _)
    have h2 : M ≤ 2 * idx + 1 := by omega
    exact (h1.trans_le h2).le.trans Nat.lt_two_pow_self.le
  have hsk_pos : 1 ≤ s idx := hs_pos idx
  have hprod_le : (3 * s idx + c) * (q + 1) ≤ s (idx + 1) := by
    calc (3 * s idx + c) * (q + 1)
        ≤ (3 * s idx + c * s idx) * (q + 1) := by
          have hcs : c ≤ c * s idx := Nat.le_mul_of_pos_right c hsk_pos
          exact Nat.mul_le_mul_right _ (Nat.add_le_add_left hcs _)
      _ = (3 + c) * (q + 1) * s idx := by ring
      _ ≤ 2 ^ (2 * idx + 1) * s idx := Nat.mul_le_mul_right _ hpow_gt
      _ ≤ s (idx + 1) := hs_step idx
  have hmulNat : q * s (idx + 1) ≤ (q + 1) *
      Computability.prefixComplexity (Computability.prefixWord (segSeq s P R) (s (idx + 1))) := by
    have h1 : (q + 1) * s (idx + 1) ≤
        (q + 1) * Computability.prefixComplexity (Computability.prefixWord (segSeq s P R)
          (s (idx + 1))) + (3 * s idx + c) * (q + 1) := by
      calc (q + 1) * s (idx + 1)
          ≤ (q + 1) * (Computability.prefixComplexity (Computability.prefixWord
              (segSeq s P R) (s (idx + 1))) + (3 * s idx + c)) :=
            Nat.mul_le_mul_left _ (by omega)
        _ = (q + 1) * Computability.prefixComplexity (Computability.prefixWord
              (segSeq s P R) (s (idx + 1))) + (3 * s idx + c) * (q + 1) := by ring
    have h2 : q * s (idx + 1) + s (idx + 1) = (q + 1) * s (idx + 1) := by ring
    omega
  have hq_pos : (0 : ℝ) < (q : ℝ) + 1 := by positivity
  have hs_posR : (0 : ℝ) < (s (idx + 1) : ℝ) := by exact_mod_cast hs_pos (idx + 1)
  have hcast : (q : ℝ) * (s (idx + 1) : ℝ) ≤ ((q : ℝ) + 1) *
      (Computability.prefixComplexity (Computability.prefixWord (segSeq s P R)
        (s (idx + 1))) : ℝ) := by exact_mod_cast hmulNat
  have hge : 1 - 1 / ((q : ℝ) + 1) ≤ prefixComplexityRatio (segSeq s P R) (f k) := by
    change 1 - 1 / ((q : ℝ) + 1) ≤ prefixComplexityRatio (segSeq s P R) (s (idx + 1))
    rw [prefixComplexityRatio_def, le_div_iff₀ hs_posR]
    calc (1 - 1 / ((q : ℝ) + 1)) * (s (idx + 1) : ℝ)
        = ((q : ℝ) * (s (idx + 1) : ℝ)) / ((q : ℝ) + 1) := by field_simp [hq_pos.ne']; ring
      _ ≤ (Computability.prefixComplexity (Computability.prefixWord (segSeq s P R)
            (s (idx + 1))) : ℝ) := by rw [div_le_iff₀' hq_pos]; exact hcast
  have hfk_ge_m₀ : m₀ ≤ f k := by
    change m₀ ≤ s (idx + 1)
    have hidx1_le : idx + 1 ≤ s (idx + 1) := strictMono_le_id hs_mono (idx + 1)
    exact (le_max_left m₀ _).trans (hj_ge.trans (by omega))
  have hle : prefixComplexityRatio (segSeq s P R) (f k) ≤ 1 + ε / 2 := hm₀ (f k) hfk_ge_m₀
  rw [Real.dist_eq, abs_sub_lt_iff]
  constructor <;> linarith

/-- Along any infinite set `S₀`, the right endpoints `blockScale (2 * j + 1)` of zero blocks in
`unshiftedSegSeq` satisfy `K(B ↾ n) / n → 0` when `¬ P (2 * j)` holds for every `j ∈ S₀`. -/
lemma tendsto_unshifted_zero_right_endpoints {S₀ : Set ℕ} (hS₀_inf : S₀.Infinite)
    (R : ℕ → Bool) (P : ℕ → Prop) (hP : ∀ j ∈ S₀, ¬ P (2 * j)) :
    let f : ℕ → ℕ := fun k ↦ blockScale (2 * Nat.nth (· ∈ S₀) k + 1)
    StrictMono f ∧
      Filter.Tendsto (fun k ↦ prefixComplexityRatio (unshiftedSegSeq blockScale P R) (f k))
        Filter.atTop (nhds 0) := by
  intro f
  have hnth_mono : StrictMono (Nat.nth (· ∈ S₀)) :=
    Nat.nth_strictMono (p := (· ∈ S₀)) hS₀_inf
  have hf_mono : StrictMono f :=
    strictMono_blockScale.comp (strictMono_nat_of_lt_succ fun k ↦ by
      have h := hnth_mono (Nat.lt_add_one k); omega)
  refine ⟨hf_mono, ?_⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨q, hq⟩ := exists_nat_one_div_lt hε
  obtain ⟨c, hc⟩ := unshiftedSegSeq_zero_slice_upper
  let M : ℕ := max 3 ((2 + 2 + c) * (q + 1) + 1)
  rw [Filter.eventually_atTop]
  refine ⟨M, fun k hk ↦ ?_⟩
  let j := Nat.nth (· ∈ S₀) k
  have hj_mem : j ∈ S₀ := Nat.nth_mem_of_infinite (p := (· ∈ S₀)) hS₀_inf k
  have hj_ge : M ≤ j := hk.trans (hnth_mono.id_le k)
  let idx := 2 * j
  have hup := hc strictMono_blockScale R (strictMono_blockScale.monotone (Nat.le_add_right idx 1))
    le_rfl (hP j hj_mem)
  have hlog_le : Nat.log2 (blockScale (idx + 1) - blockScale idx) ≤ (idx + 1) * (idx + 1) :=
    (log2_mono (Nat.sub_le _ _)).trans (log2_blockScale (idx + 1)).le
  have hidx1_ge4 : 4 ≤ idx + 1 := by omega
  have hsq_le : (idx + 1) * (idx + 1) ≤ blockScale idx := by
    have hpow1 : (idx + 1) * (idx + 1) ≤ 2 ^ (idx + 1) :=
      nat_sq_le_two_pow_of_four_le hidx1_ge4
    have hpow2 : idx + 1 ≤ idx * idx := by
      have : 3 ≤ idx := by omega
      nlinarith
    exact hpow1.trans (by simpa [blockScale_def] using Nat.pow_le_pow_right (by decide) hpow2)
  have hstep_pow : (2 + 2 + c) * (q + 1) ≤ 2 ^ (2 * idx + 1) := by
    have h1 : (2 + 2 + c) * (q + 1) < M := (Nat.lt_succ_self _).trans_le (le_max_right 3 _)
    have h2 : M ≤ 2 * idx + 1 := by omega
    exact (h1.trans_le h2).le.trans Nat.lt_two_pow_self.le
  have hsk_pos : 1 ≤ blockScale idx := blockScale_pos idx
  have hmulNat : (q + 1) * Computability.prefixComplexity
      (Computability.prefixWord (unshiftedSegSeq blockScale P R) (blockScale (idx + 1))) ≤
      blockScale (idx + 1) := by
    calc (q + 1) * Computability.prefixComplexity
          (Computability.prefixWord (unshiftedSegSeq blockScale P R) (blockScale (idx + 1)))
        ≤ (q + 1) * (2 * blockScale idx + 2 * blockScale idx + c) :=
          Nat.mul_le_mul_left _ (by omega)
      _ ≤ (q + 1) * (2 * blockScale idx + 2 * blockScale idx + c * blockScale idx) := by
          have hcs : c ≤ c * blockScale idx := Nat.le_mul_of_pos_right c hsk_pos
          exact Nat.mul_le_mul_left _ (by omega)
      _ = (2 + 2 + c) * (q + 1) * blockScale idx := by ring
      _ ≤ 2 ^ (2 * idx + 1) * blockScale idx := Nat.mul_le_mul_right _ hstep_pow
      _ = blockScale (idx + 1) := two_pow_mul_blockScale idx
  have hq_pos : (0 : ℝ) < (q : ℝ) + 1 := by positivity
  have hs_posR : (0 : ℝ) < (blockScale (idx + 1) : ℝ) := by exact_mod_cast blockScale_pos (idx + 1)
  have hcast : ((q : ℝ) + 1) * (Computability.prefixComplexity
      (Computability.prefixWord (unshiftedSegSeq blockScale P R) (blockScale (idx + 1))) : ℝ) ≤
      (blockScale (idx + 1) : ℝ) := by exact_mod_cast hmulNat
  have hle : prefixComplexityRatio (unshiftedSegSeq blockScale P R) (f k) ≤ 1 / ((q : ℝ) + 1) := by
    change prefixComplexityRatio (unshiftedSegSeq blockScale P R) (blockScale (idx + 1)) ≤
      1 / ((q : ℝ) + 1)
    rw [prefixComplexityRatio_def, div_le_iff₀ hs_posR]
    calc (Computability.prefixComplexity
          (Computability.prefixWord (unshiftedSegSeq blockScale P R) (blockScale (idx + 1))) : ℝ)
        ≤ (blockScale (idx + 1) : ℝ) / ((q : ℝ) + 1) := by
          rw [le_div_iff₀' hq_pos]; exact hcast
      _ = (1 / ((q : ℝ) + 1)) * (blockScale (idx + 1) : ℝ) := by ring
  have hnn := prefixComplexityRatio_nonneg (unshiftedSegSeq blockScale P R) (f k)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  linarith

private lemma computable_two_mul_add_one_blockScale :
    Computable (fun j : ℕ ↦ blockScale (2 * j + 1)) :=
  (Primrec.nat_pow.comp (Primrec.const 2) (Primrec.nat_mul.comp
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id) (Primrec.const 1))
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id)
      (Primrec.const 1)))).to_comp.of_eq fun _ ↦ rfl

private lemma strictMono_two_mul_add_one_blockScale :
    StrictMono (fun j : ℕ ↦ blockScale (2 * j + 1)) :=
  strictMono_blockScale.comp (strictMono_nat_of_lt_succ fun _ ↦ by omega)

/-- General `si`-dimension separation from an infinite `S₀ ∈ 𝒞` that is `ℬ`-immune. -/
theorem exists_dimSI_eq_one_and_dimSI_eq_zero {𝒞 ℬ : Set (Set ℕ)}
    (h𝒞_inf : ∀ N ∈ 𝒞, N.Infinite) (h𝒞_rem : IsFiniteRemovalClosed 𝒞)
    (h𝒞_img : IsComputableBoundImageClosed 𝒞)
    (hℬ : ℬ.Nonempty) (hℬ_inf : ∀ N ∈ ℬ, N.Infinite) (hℬ_rem : IsFiniteRemovalClosed ℬ)
    (hℬ_img : IsComputableBoundImageClosed ℬ)
    {S₀ : Set ℕ} (hS₀𝒞 : S₀ ∈ 𝒞) (hS₀_imm : Set.ClassImmune ℬ S₀) :
    ∃ A : ℕ → Bool, dimSI 𝒞 A = 1 ∧ dimSI ℬ A = 0 := by
  obtain ⟨R, hR⟩ := Computability.exists_isMartinLofRandom
  let X : Set ℕ := {2 * j | j ∈ S₀}
  let A : ℕ → Bool := segSeq blockScale (fun k ↦ k ∈ X) R
  refine ⟨A, ?_, double_segment_lemma_si hℬ hℬ_inf hℬ_rem hℬ_img hS₀_imm R⟩
  have hS₀_inf : S₀.Infinite := h𝒞_inf S₀ hS₀𝒞
  let g : ℕ → ℕ := fun j ↦ blockScale (2 * j + 1)
  have hg_img_mem : g '' S₀ ∈ 𝒞 :=
    h𝒞_img hS₀𝒞 computable_two_mul_add_one_blockScale Primrec.succ.to_comp fun j ↦
      Nat.lt_succ_of_le (strictMono_le_id strictMono_two_mul_add_one_blockScale j)
  have hg_range : Set.range (fun k ↦ blockScale (2 * Nat.nth (· ∈ S₀) k + 1)) = g '' S₀ := by
    change Set.range (g ∘ Nat.nth (· ∈ S₀)) = g '' S₀
    rw [Set.range_comp, Nat.range_nth_of_infinite (p := (· ∈ S₀)) hS₀_inf]
    rfl
  have hP : ∀ j ∈ S₀, 2 * j + 0 ∈ X := fun j hj ↦ ⟨j, hj, rfl⟩
  obtain ⟨hf_mono, hf_lim⟩ := tendsto_segSeq_random_right_endpoints strictMono_blockScale
    blockScale_pos (fun k ↦ (two_pow_mul_blockScale k).le) (by decide : 1 ≤ 2) 0 hS₀_inf hR
    (fun k ↦ k ∈ X) hP
  exact sequence_lemma_si_of_seq h𝒞_inf h𝒞_rem hf_mono (hg_range ▸ hg_img_mem) hf_lim

/-- General `is`-dimension separation from an infinite `S₀ ∈ 𝒞` that is `ℬ`-immune. -/
theorem exists_dimIS_eq_one_and_dimIS_eq_zero {𝒞 ℬ : Set (Set ℕ)}
    (h𝒞_inf : ∀ N ∈ 𝒞, N.Infinite) (h𝒞_rem : IsFiniteRemovalClosed 𝒞)
    (h𝒞_img : IsComputableBoundImageClosed 𝒞)
    (hℬ : ℬ.Nonempty) (hℬ_inf : ∀ N ∈ ℬ, N.Infinite) (hℬ_rem : IsFiniteRemovalClosed ℬ)
    (hℬ_img : IsComputableBoundImageClosed ℬ)
    {S₀ : Set ℕ} (hS₀𝒞 : S₀ ∈ 𝒞) (hS₀_imm : Set.ClassImmune ℬ S₀) :
    ∃ B : ℕ → Bool, dimIS ℬ B = 1 ∧ dimIS 𝒞 B = 0 := by
  obtain ⟨R, hR⟩ := Computability.exists_isMartinLofRandom
  let X : Set ℕ := {2 * j | j ∈ S₀}
  let B : ℕ → Bool := unshiftedSegSeq blockScale (fun k ↦ k ∉ X) R
  refine ⟨B, double_segment_lemma_is hℬ hℬ_inf hℬ_rem hℬ_img hS₀_imm hR, ?_⟩
  have hS₀_inf : S₀.Infinite := h𝒞_inf S₀ hS₀𝒞
  let g : ℕ → ℕ := fun j ↦ blockScale (2 * j + 1)
  have hg_img_mem : g '' S₀ ∈ 𝒞 :=
    h𝒞_img hS₀𝒞 computable_two_mul_add_one_blockScale Primrec.succ.to_comp fun j ↦
      Nat.lt_succ_of_le (strictMono_le_id strictMono_two_mul_add_one_blockScale j)
  have hg_range : Set.range (fun k ↦ blockScale (2 * Nat.nth (· ∈ S₀) k + 1)) = g '' S₀ := by
    change Set.range (g ∘ Nat.nth (· ∈ S₀)) = g '' S₀
    rw [Set.range_comp, Nat.range_nth_of_infinite (p := (· ∈ S₀)) hS₀_inf]
    rfl
  have hP : ∀ j ∈ S₀, ¬ (2 * j ∉ X) := fun j hj hnot ↦ hnot ⟨j, hj, rfl⟩
  obtain ⟨hf_mono, hf_lim⟩ := tendsto_unshifted_zero_right_endpoints hS₀_inf R (fun k ↦ k ∉ X) hP
  exact sequence_lemma_is_of_seq h𝒞_inf h𝒞_rem hf_mono (hg_range ▸ hg_img_mem) hf_lim

end EndpointConvergenceAndSeparation

end Papers.arxiv_2104_13511

end
