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

import PaperLib.Computability.AlgorithmicRandomness.Basic
import PaperLib.Computability.AlgorithmicRandomness.WeakGenericity
import PaperLib.Computability.TuringDegree.DeltaTwo
import PaperLib.Computability.Simple.Cohesive
import PaperLib.Computability.Simple.Hypersimple
import TauCeti.Computability.Primrec.Bitwise

/-!
# Incomparability of Complex Packing and Inescapable Dimensions

This module develops the general block-segment sequence construction `segSeq` on Cantor space
`ℕ → Bool` and formalizes Section 3 (``, Claims 1–4) of Bjørn Kjos-Hanssen and
David J. Webb, *KL-randomness and effective dimension under strong reducibility*
(`arXiv:2104.13511`), showing that there exist `A, B : ℕ → Bool` with
`dimCP A < dimCP B` and `dimI B < dimI A`.

## Main declarations

- `Papers.arxiv_2104_13511.segIndex`, `Papers.arxiv_2104_13511.segSeq`: general block-index
  and segment-alternation sequence `A(n - s_{k_n}) · 1_P(k_n)` for any strictly monotone scale
  `s : ℕ → ℕ` with `0 < s 0`, shared across `\ref{incomp}`, `\ref{dslem}`, and `\ref{tt}`.
- `Papers.arxiv_2104_13511.blockScale`, `Papers.arxiv_2104_13511.altRandomSeq`: the fast-growing
  quadratic-exponent scale $s_k = 2^{k^2}$ and alternating $R$/$0$-segment sequence $B$.
- `Papers.arxiv_2104_13511.incomp_claim1`, `Papers.arxiv_2104_13511.incomp_claim2`,
  `Papers.arxiv_2104_13511.incomp_claim3`, `Papers.arxiv_2104_13511.incomp_claim4`:
  Claims 1–4 proving $\dim_{cp}(B) = 1$, $\dim_i(B) = 0$, $\dim_{cp}(A) = 0$, and
  $\dim_i(A) = 1$ for Martin-Löf random $R$ and weakly $2$-generic $A$.
- `Papers.arxiv_2104_13511.incomparability_cp_i`: Theorem `\ref{incomp}` separating
  complex packing dimension and inescapable dimension in opposite directions.

## Source correspondence

Corresponds to Section 3 of `main.tex` (`arXiv:2104.13511`):
- ``, ``, ``, and Claims 1–4 (lines 206–301).

## Formalization Notes

None for the results in this module (`Claim 3` on line 291 prints `\sigma \upto m` where `A \upto m`
is intended by context on line 289).
-/

@[expose] public section

namespace Papers.arxiv_2104_13511

section SegmentConstruction

private lemma strictMono_le_apply {s : ℕ → ℕ} (hs : StrictMono s) : ∀ k : ℕ, k ≤ s k
  | 0 => Nat.zero_le _
  | k + 1 => Nat.succ_le_of_lt ((strictMono_le_apply hs k).trans_lt (hs (Nat.lt_succ_self k)))

/-- Given a strictly monotone scale `s : ℕ → ℕ` and `n : ℕ`, the largest index `k` with
`s k ≤ n` (defaulting to `0` when `n < s 0`). -/
noncomputable def segIndex (s : ℕ → ℕ) (n : ℕ) : ℕ :=
  sSup {k : ℕ | s k ≤ n}

/-- Definitional characterization of `Papers.arxiv_2104_13511.segIndex`. -/
lemma segIndex_def (s : ℕ → ℕ) (n : ℕ) : segIndex s n = sSup {k : ℕ | s k ≤ n} := rfl

/-- When `s` is strictly monotone and `s 0 ≤ n`, `segIndex s n` is the unique index `k` with
`s k ≤ n < s (k + 1)`. -/
lemma segIndex_spec {s : ℕ → ℕ} (hs : StrictMono s) {n : ℕ} (hn : s 0 ≤ n) :
    s (segIndex s n) ≤ n ∧ n < s (segIndex s n + 1) := by
  classical
  have hne : ({k : ℕ | s k ≤ n} : Set ℕ).Nonempty := ⟨0, hn⟩
  have hbdd : BddAbove ({k : ℕ | s k ≤ n} : Set ℕ) :=
    ⟨n, fun k hk ↦ (strictMono_le_apply hs k).trans hk⟩
  have hmem : segIndex s n ∈ {k : ℕ | s k ≤ n} := Nat.sSup_mem hne hbdd
  refine ⟨hmem, lt_of_not_ge fun hle ↦ ?_⟩
  have hle_sup : segIndex s n + 1 ≤ segIndex s n := le_csSup hbdd hle
  omega

/-- Unique identification of `segIndex s n` on `[s k, s (k + 1))`. -/
lemma segIndex_eq_of_mem_Ico {s : ℕ → ℕ} (hs : StrictMono s) {k n : ℕ}
    (hlo : s k ≤ n) (hhi : n < s (k + 1)) : segIndex s n = k := by
  have hn0 : s 0 ≤ n := (hs.monotone (Nat.zero_le k)).trans hlo
  obtain ⟨h1, h2⟩ := segIndex_spec hs hn0
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hsucc : segIndex s n + 1 ≤ k := hlt
    exact (hlo.trans_lt h2).not_ge (hs.monotone hsucc)
  · have hsucc : k + 1 ≤ segIndex s n := hgt
    exact (h1.trans_lt hhi).not_ge (hs.monotone hsucc)

/-- Segment-alternation sequence `A(n - s_{k_n}) · 1_P(k_n)` for a scale `s : ℕ → ℕ`, selector
predicate `P : ℕ → Prop`, and source sequence `A : ℕ → Bool`. -/
noncomputable def segSeq (s : ℕ → ℕ) (P : ℕ → Prop) (A : ℕ → Bool) (n : ℕ) : Bool :=
  @ite Bool (s 0 ≤ n ∧ P (segIndex s n)) (Classical.propDecidable _)
    (A (n - s (segIndex s n))) false

/-- Definitional characterization of `Papers.arxiv_2104_13511.segSeq`. -/
lemma segSeq_def (s : ℕ → ℕ) (P : ℕ → Prop) (A : ℕ → Bool) (n : ℕ) :
    segSeq s P A n = @ite Bool (s 0 ≤ n ∧ P (segIndex s n)) (Classical.propDecidable _)
      (A (n - s (segIndex s n))) false := rfl

/-- On `[s k, s (k + 1))`, if `P k` holds then `segSeq s P A j = A (j - s k)`. -/
lemma segSeq_eq_shifted_of_mem {s : ℕ → ℕ} (hs : StrictMono s) {P : ℕ → Prop} (A : ℕ → Bool)
    {k j : ℕ} (hlo : s k ≤ j) (hhi : j < s (k + 1)) (hk : P k) :
    segSeq s P A j = A (j - s k) := by
  have hk_eq : segIndex s j = k := segIndex_eq_of_mem_Ico hs hlo hhi
  have hs0 : s 0 ≤ j := (hs.monotone (Nat.zero_le k)).trans hlo
  rw [segSeq_def, hk_eq]
  simp [hs0, hk]

/-- On `[s k, s (k + 1))`, if `¬ P k` holds then `segSeq s P A j = false`. -/
lemma segSeq_eq_false_of_not_mem {s : ℕ → ℕ} (hs : StrictMono s) {P : ℕ → Prop} (A : ℕ → Bool)
    {k j : ℕ} (hlo : s k ≤ j) (hhi : j < s (k + 1)) (hk : ¬ P k) :
    segSeq s P A j = false := by
  have hk_eq : segIndex s j = k := segIndex_eq_of_mem_Ico hs hlo hhi
  rw [segSeq_def, hk_eq]
  simp [hk]

/-- Below `s 0`, `segSeq s P A j = false`. -/
lemma segSeq_eq_false_of_lt {s : ℕ → ℕ} {P : ℕ → Prop} (A : ℕ → Bool) {j : ℕ}
    (hj : j < s 0) : segSeq s P A j = false := by
  rw [segSeq_def]
  simp [hj.not_ge]

/-- Right-endpoint complexity lower bound: if `R` is Martin-Löf random and `P k` holds, then
`s (k + 1) ≤ K(segSeq s P R ↾ s (k + 1)) + 3 * s k + c_R`. -/
lemma segSeq_random_slice_lower {R : ℕ → Bool} (hR : Computability.IsMartinLofRandom R) :
    ∃ c : ℕ, ∀ {s : ℕ → ℕ} (_hs : StrictMono s) {P : ℕ → Prop} (k : ℕ),
      P k →
        s (k + 1) ≤
          Computability.prefixComplexity (Computability.prefixWord (segSeq s P R) (s (k + 1))) +
            3 * s k + c := by
  obtain ⟨c, hc⟩ := prefixComplexity_prefixWord_ge_of_shifted_random_slice hR
  refine ⟨c, fun {s} hs P k hk ↦ ?_⟩
  exact hc (segSeq s P R) (s k) (s (k + 1)) (hs.monotone (Nat.le_succ k)) fun j hj₁ hj₂ ↦
    segSeq_eq_shifted_of_mem hs R hj₁ hj₂ hk

/-- Zero-block complexity upper bound: if `¬ P k` holds and `s k ≤ n ≤ s (k + 1)`, then
`K(segSeq s P A ↾ n) ≤ 2 * s k + 2 * Nat.log2 (n - s k) + c_zero`. -/
lemma segSeq_zero_slice_upper :
    ∃ c : ℕ, ∀ {s : ℕ → ℕ} (_hs : StrictMono s) {P : ℕ → Prop} (A : ℕ → Bool)
      {k n : ℕ}, s k ≤ n → n ≤ s (k + 1) → ¬ P k →
        Computability.prefixComplexity (Computability.prefixWord (segSeq s P A) n) ≤
          2 * s k + 2 * Nat.log2 (n - s k) + c := by
  obtain ⟨c, hc⟩ := prefixComplexity_prefixWord_le_of_zero_slice
  refine ⟨c, fun {s} hs P A k n hlo hhi hk ↦ ?_⟩
  exact hc (segSeq s P A) (s k) n hlo fun j hj₁ hj₂ ↦
    segSeq_eq_false_of_not_mem hs A hj₁ (hj₂.trans_le hhi) hk

/-- Double zero-block complexity upper bound: if `1 ≤ k`, `¬ P (k - 1)`, `¬ P k`, and
`s k ≤ n ≤ s (k + 1)`, then
`K(segSeq s P A ↾ n) ≤ 2 * s (k - 1) + 2 * Nat.log2 (n - s (k - 1)) + c`. -/
lemma segSeq_double_zero_slice_upper :
    ∃ c : ℕ, ∀ {s : ℕ → ℕ} (_hs : StrictMono s) {P : ℕ → Prop} (A : ℕ → Bool)
      {k n : ℕ}, 1 ≤ k → s k ≤ n → n ≤ s (k + 1) → ¬ P (k - 1) → ¬ P k →
        Computability.prefixComplexity (Computability.prefixWord (segSeq s P A) n) ≤
          2 * s (k - 1) + 2 * Nat.log2 (n - s (k - 1)) + c := by
  obtain ⟨c, hc⟩ := prefixComplexity_prefixWord_le_of_zero_slice
  refine ⟨c, fun {s} hs P A k n hk1 hlo hhi hk_prev hk_cur ↦ ?_⟩
  have hle : s (k - 1) ≤ n := (hs.monotone (Nat.sub_le k 1)).trans hlo
  refine hc (segSeq s P A) (s (k - 1)) n hle fun j hj₁ hj₂ ↦ ?_
  by_cases hjk : j < s k
  · have hk_eq : k - 1 + 1 = k := Nat.sub_add_cancel hk1
    exact segSeq_eq_false_of_not_mem hs A hj₁ (hk_eq ▸ hjk) hk_prev
  · exact segSeq_eq_false_of_not_mem hs A (not_lt.mp hjk) (hj₂.trans_le hhi) hk_cur

end SegmentConstruction

section QuadraticScale

/-- Fast-growing quadratic-exponent scale $s_k = 2^{k^2}$. -/
def blockScale (k : ℕ) : ℕ := 2 ^ (k * k)

/-- Definitional unfolding of `Papers.arxiv_2104_13511.blockScale`. -/
lemma blockScale_def (k : ℕ) : blockScale k = 2 ^ (k * k) := rfl

/-- Positivity of `blockScale k`. -/
lemma blockScale_pos (k : ℕ) : 0 < blockScale k := by
  rw [blockScale_def]
  exact pow_pos (by decide) _

/-- `blockScale` is strictly monotone on `ℕ`. -/
lemma strictMono_blockScale : StrictMono blockScale := by
  refine strictMono_nat_of_lt_succ fun k ↦ ?_
  rw [blockScale_def, blockScale_def]
  exact Nat.pow_lt_pow_right (by decide) (by nlinarith)

/-- Adjacent step ratio of `blockScale`: `2^(2*k + 1) * blockScale k = blockScale (k + 1)`. -/
lemma two_pow_mul_blockScale (k : ℕ) :
    2 ^ (2 * k + 1) * blockScale k = blockScale (k + 1) := by
  rw [blockScale_def, blockScale_def, ← pow_add]
  congr 1
  ring

/-- Logarithm bound `Nat.log2 (blockScale k) = k * k`. -/
lemma log2_blockScale (k : ℕ) : Nat.log2 (blockScale k) = k * k := by
  rw [blockScale_def]
  have h0 : 2 ^ (k * k) ≠ 0 := pow_ne_zero _ (by decide)
  exact le_antisymm
    (Nat.le_of_not_lt fun hlt ↦ ((Nat.le_log2 h0).mp hlt).not_gt
      (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self (k * k))))
    ((Nat.le_log2 h0).mpr le_rfl)

/-- Alternating random/zero sequence `B(n) = R(n - s_{k_n}) · 1_Even(k_n)` on scale `blockScale`. -/
noncomputable def altRandomSeq (R : ℕ → Bool) : ℕ → Bool :=
  segSeq blockScale (fun k ↦ k % 2 = 0) R

/-- Definitional unfolding of `Papers.arxiv_2104_13511.altRandomSeq`. -/
lemma altRandomSeq_def (R : ℕ → Bool) :
    altRandomSeq R = segSeq blockScale (fun k ↦ k % 2 = 0) R := rfl

private lemma primrec_blockScale : Primrec blockScale :=
  (Primrec.nat_pow.comp (Primrec.const 2) (Primrec.nat_mul.comp Primrec.id Primrec.id)).of_eq
    fun _ ↦ rfl

private lemma mem_infiniteComputableSets_range_blockScale (r m : ℕ) :
    Set.range (fun k : ℕ ↦ blockScale (2 * (k + m) + r)) ∈ infiniteComputableSets := by
  rw [infiniteComputableSets_def, Set.mem_infiniteDeltaClass]
  let f : ℕ → ℕ := fun k ↦ blockScale (2 * (k + m) + r)
  have hfMono : StrictMono f := strictMono_blockScale.comp (strictMono_nat_of_lt_succ fun _ ↦ by
    omega)
  have hfComp : Computable f :=
    (primrec_blockScale.comp (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2)
      (Primrec.nat_add.comp Primrec.id (Primrec.const m))) (Primrec.const r))).to_comp
  refine ⟨Set.infinite_range_of_injective hfMono.injective, ?_⟩
  exact PaperLib.ArithmeticalHierarchy.isDelta_one_empty_iff_computablePred.mpr
    (hfMono.computablePred_mem_range hfComp)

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

end QuadraticScale

section ClaimsAndTheorem

/-- If `R : ℕ → Bool` is Martin-Löf random, then the alternating sequence `altRandomSeq R` has
complex packing dimension `dimCP (altRandomSeq R) = 1`. -/
theorem incomp_claim1 {R : ℕ → Bool} (hR : Computability.IsMartinLofRandom R) :
    dimCP (altRandomSeq R) = 1 := by
  have hle : dimCP (altRandomSeq R) ≤ 1 := (dimH_le_dimCP_le_dimP (altRandomSeq R)).2.2.1.trans
    (dimH_le_dimCP_le_dimP (altRandomSeq R)).2.2.2
  refine le_antisymm hle (le_of_forall_pos_le_add fun ε hε ↦ ?_)
  obtain ⟨d, hd⟩ := exists_nat_one_div_lt hε
  obtain ⟨c, hc⟩ := segSeq_random_slice_lower hR
  let M : ℕ := (3 + c) * (d + 1) + 1
  let N : Set ℕ := Set.range fun k : ℕ ↦ blockScale (2 * (k + M) + 1)
  have hN_mem : N ∈ infiniteComputableSets := mem_infiniteComputableSets_range_blockScale 1 M
  have hN_inf : N.Infinite := hN_mem.1
  have h_inf_ge : 1 - 1 / ((d : ℝ) + 1) ≤
      sInf (prefixComplexityRatio (altRandomSeq R) '' (N \ {0})) := by
    obtain ⟨n₀, hn₀⟩ := (hN_inf.sdiff (Set.finite_singleton 0)).nonempty
    refine le_csInf ⟨prefixComplexityRatio (altRandomSeq R) n₀, n₀, hn₀, rfl⟩ ?_
    rintro _ ⟨n, ⟨⟨k, rfl⟩, -⟩, rfl⟩
    let idx := 2 * (k + M)
    have hidx_even : idx % 2 = 0 := by omega
    have hlow : blockScale (idx + 1) ≤
        Computability.prefixComplexity (Computability.prefixWord (altRandomSeq R)
          (blockScale (idx + 1))) + 3 * blockScale idx + c := by
      simpa [altRandomSeq_def] using hc strictMono_blockScale idx hidx_even
    have hpow_gt : (3 + c) * (d + 1) ≤ 2 ^ (2 * idx + 1) := by
      have h1 : (3 + c) * (d + 1) < 2 * idx + 1 := by omega
      exact le_trans h1.le Nat.lt_two_pow_self.le
    have hsk_pos : 1 ≤ blockScale idx := blockScale_pos idx
    have hprod_le : (3 * blockScale idx + c) * (d + 1) ≤ blockScale (idx + 1) := by
      calc (3 * blockScale idx + c) * (d + 1)
          ≤ (3 * blockScale idx + c * blockScale idx) * (d + 1) := by
            have hcs : c ≤ c * blockScale idx := Nat.le_mul_of_pos_right c hsk_pos
            exact Nat.mul_le_mul_right _ (Nat.add_le_add_left hcs _)
        _ = (3 + c) * (d + 1) * blockScale idx := by ring
        _ ≤ 2 ^ (2 * idx + 1) * blockScale idx := Nat.mul_le_mul_right _ hpow_gt
        _ = blockScale (idx + 1) := two_pow_mul_blockScale idx
    have hmulNat : d * blockScale (idx + 1) ≤ (d + 1) *
        Computability.prefixComplexity (Computability.prefixWord (altRandomSeq R)
          (blockScale (idx + 1))) := by
      have h1 : (d + 1) * blockScale (idx + 1) ≤
          (d + 1) * Computability.prefixComplexity (Computability.prefixWord (altRandomSeq R)
            (blockScale (idx + 1))) + (3 * blockScale idx + c) * (d + 1) := by
        calc (d + 1) * blockScale (idx + 1)
            ≤ (d + 1) * (Computability.prefixComplexity (Computability.prefixWord (altRandomSeq R)
                (blockScale (idx + 1))) + (3 * blockScale idx + c)) :=
              Nat.mul_le_mul_left _ (by omega)
          _ = (d + 1) * Computability.prefixComplexity (Computability.prefixWord (altRandomSeq R)
                (blockScale (idx + 1))) + (3 * blockScale idx + c) * (d + 1) := by ring
      have h2 : d * blockScale (idx + 1) + blockScale (idx + 1) =
          (d + 1) * blockScale (idx + 1) := by ring
      omega
    have hd_pos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
    have hs_pos : (0 : ℝ) < (blockScale (idx + 1) : ℝ) := by
      exact_mod_cast blockScale_pos (idx + 1)
    have hcast : (d : ℝ) * (blockScale (idx + 1) : ℝ) ≤ ((d : ℝ) + 1) *
        (Computability.prefixComplexity (Computability.prefixWord (altRandomSeq R)
          (blockScale (idx + 1))) : ℝ) := by
      exact_mod_cast hmulNat
    rw [prefixComplexityRatio_def, le_div_iff₀ hs_pos]
    calc (1 - 1 / ((d : ℝ) + 1)) * (blockScale (idx + 1) : ℝ)
        = ((d : ℝ) * (blockScale (idx + 1) : ℝ)) / ((d : ℝ) + 1) := by
          field_simp [hd_pos.ne']; ring
      _ ≤ (Computability.prefixComplexity (Computability.prefixWord (altRandomSeq R)
            (blockScale (idx + 1))) : ℝ) := by
          rw [div_le_iff₀' hd_pos]; exact hcast
  have hsup : sInf (prefixComplexityRatio (altRandomSeq R) '' (N \ {0})) ≤
      dimCP (altRandomSeq R) := by
    rw [dimCP_def, dimSI_def]
    exact le_csSup ⟨1, by rintro _ ⟨S, hS, rfl⟩; exact sInf_prefixComplexityRatio_le_one hS.1⟩
      ⟨N, hN_mem, rfl⟩
  linarith

/-- For every sequence `R : ℕ → Bool`, the alternating sequence `altRandomSeq R` has inescapable
dimension `dimI (altRandomSeq R) = 0`. -/
theorem incomp_claim2 (R : ℕ → Bool) : dimI (altRandomSeq R) = 0 := by
  have hge : 0 ≤ dimI (altRandomSeq R) := (dimH_le_dimI_le_dimP (altRandomSeq R)).1.trans
    (dimH_le_dimI_le_dimP (altRandomSeq R)).2.1
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) hge
  obtain ⟨d, hd⟩ := exists_nat_one_div_lt hε
  obtain ⟨c, hc⟩ := segSeq_zero_slice_upper
  let M : ℕ := max 4 ((2 + 2 + c) * (d + 1) + 1)
  let N : Set ℕ := Set.range fun k : ℕ ↦ blockScale (2 * (k + M) + 2)
  have hN_mem : N ∈ infiniteComputableSets := mem_infiniteComputableSets_range_blockScale 2 M
  have hN_inf : N.Infinite := hN_mem.1
  have h_sup_le : sSup (prefixComplexityRatio (altRandomSeq R) '' (N \ {0})) ≤
      1 / ((d : ℝ) + 1) := by
    obtain ⟨n₀, hn₀⟩ := (hN_inf.sdiff (Set.finite_singleton 0)).nonempty
    refine csSup_le ⟨prefixComplexityRatio (altRandomSeq R) n₀, n₀, hn₀, rfl⟩ ?_
    rintro _ ⟨n, ⟨⟨k, rfl⟩, -⟩, rfl⟩
    let idx := 2 * (k + M) + 1
    have hidx_odd : idx % 2 ≠ 0 := by omega
    have h_eq : 2 * (k + M) + 2 = idx + 1 := by omega
    dsimp only
    rw [h_eq]
    have hup : Computability.prefixComplexity (Computability.prefixWord (altRandomSeq R)
        (blockScale (idx + 1))) ≤
        2 * blockScale idx + 2 * Nat.log2 (blockScale (idx + 1) - blockScale idx) + c := by
      simpa [altRandomSeq_def] using
        hc strictMono_blockScale R (strictMono_blockScale.monotone (Nat.le_succ idx))
          le_rfl hidx_odd
    have hlog_le : Nat.log2 (blockScale (idx + 1) - blockScale idx) ≤ (idx + 1) * (idx + 1) := by
      refine le_trans ?_ (log2_blockScale (idx + 1)).le
      by_cases h0 : blockScale (idx + 1) - blockScale idx = 0
      · simp [h0]
      · exact (Nat.le_log2 (by omega)).mpr ((Nat.log2_self_le h0).trans (Nat.sub_le _ _))
    have hidx1_ge4 : 4 ≤ idx + 1 := by omega
    have hsq_le_pow : (idx + 1) * (idx + 1) ≤ 2 ^ (idx + 1) :=
      nat_sq_le_two_pow_of_four_le hidx1_ge4
    have hpow_le_step : 2 ^ (idx + 1) ≤ 2 ^ (2 * idx + 1) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have hlog_le_sk : Nat.log2 (blockScale (idx + 1) - blockScale idx) ≤
        blockScale idx * 2 ^ (2 * idx + 1) := by
      have h1 : (idx + 1) * (idx + 1) ≤ blockScale idx := by
        have h4 : 4 ≤ idx * idx := by nlinarith
        have hsq2 : (idx + 1) * (idx + 1) ≤ idx * idx * (idx * idx) := by nlinarith
        have hpow2 : (idx + 1) * (idx + 1) ≤ 2 ^ (idx * idx) := by
          calc (idx + 1) * (idx + 1)
              ≤ 2 ^ (idx + 1) := hsq_le_pow
            _ ≤ 2 ^ (idx * idx) := Nat.pow_le_pow_right (by decide) (by nlinarith)
        simpa [blockScale_def] using hpow2
      exact hlog_le.trans (h1.trans (Nat.le_mul_of_pos_right _ (pow_pos (by decide) _)))
    have hpow_bound : (2 + 2 + c) * (d + 1) ≤ 2 ^ (2 * idx + 1) := by
      have h1 : (2 + 2 + c) * (d + 1) < 2 * idx + 1 := by omega
      exact h1.le.trans Nat.lt_two_pow_self.le
    have hsk_pos : 1 ≤ blockScale idx := blockScale_pos idx
    have hlog_le_sk2 : Nat.log2 (blockScale (idx + 1) - blockScale idx) ≤ blockScale idx := by
      have hpow2 : (idx + 1) * (idx + 1) ≤ 2 ^ (idx * idx) :=
        hsq_le_pow.trans (Nat.pow_le_pow_right (by decide) (by nlinarith))
      simpa [blockScale_def] using hlog_le.trans hpow2
    have hmulNat : (d + 1) * Computability.prefixComplexity (Computability.prefixWord
        (altRandomSeq R) (blockScale (idx + 1))) ≤ blockScale (idx + 1) := by
      calc (d + 1) * Computability.prefixComplexity (Computability.prefixWord
            (altRandomSeq R) (blockScale (idx + 1)))
          ≤ (d + 1) * (2 * blockScale idx + 2 * blockScale idx + c) :=
            Nat.mul_le_mul_left _ (by omega)
        _ ≤ (d + 1) * (2 * blockScale idx + 2 * blockScale idx + c * blockScale idx) := by
            have hcs : c ≤ c * blockScale idx := Nat.le_mul_of_pos_right c hsk_pos
            exact Nat.mul_le_mul_left _ (by omega)
        _ = (2 + 2 + c) * (d + 1) * blockScale idx := by ring
        _ ≤ 2 ^ (2 * idx + 1) * blockScale idx := Nat.mul_le_mul_right _ hpow_bound
        _ = blockScale (idx + 1) := two_pow_mul_blockScale idx
    have hd_pos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
    have hs_pos : (0 : ℝ) < (blockScale (idx + 1) : ℝ) := by
      exact_mod_cast blockScale_pos (idx + 1)
    have hcast : ((d : ℝ) + 1) * (Computability.prefixComplexity (Computability.prefixWord
        (altRandomSeq R) (blockScale (idx + 1))) : ℝ) ≤ (blockScale (idx + 1) : ℝ) := by
      exact_mod_cast hmulNat
    rw [prefixComplexityRatio_def, div_le_iff₀ hs_pos]
    calc (Computability.prefixComplexity (Computability.prefixWord (altRandomSeq R)
          (blockScale (idx + 1))) : ℝ)
        ≤ (blockScale (idx + 1) : ℝ) / ((d : ℝ) + 1) := by
          rw [le_div_iff₀' hd_pos]; exact hcast
      _ = (1 / ((d : ℝ) + 1)) * (blockScale (idx + 1) : ℝ) := by ring
  have hinf : dimI (altRandomSeq R) ≤
      sSup (prefixComplexityRatio (altRandomSeq R) '' (N \ {0})) := by
    rw [dimI_def, dimIS_def]
    exact csInf_le ⟨0, by rintro _ ⟨S, hS, rfl⟩; exact zero_le_sSup_prefixComplexityRatio hS.1⟩
      ⟨N, hN_mem, rfl⟩
  linarith

/-- Every weakly `2`-generic sequence `A : ℕ → Bool` has complex packing dimension `dimCP A = 0`. -/
theorem incomp_claim3 {A : ℕ → Bool} (hA : Computability.IsWeaklyGeneric 2 A) :
    dimCP A = 0 := by
  have hge : 0 ≤ dimCP A := (dimH_le_dimCP_le_dimP A).1.trans (dimH_le_dimCP_le_dimP A).2.1
  refine le_antisymm ?_ hge
  rw [dimCP_def, dimSI_def]
  refine csSup_le ⟨_, Set.Ici 0, Ici_mem_infiniteComputableSets 0, rfl⟩ ?_
  rintro _ ⟨N, hN, rfl⟩
  have hN_inf : N.Infinite := hN.1
  have hN_comp : ComputablePred (· ∈ N) :=
    PaperLib.ArithmeticalHierarchy.isDelta_one_empty_iff_computablePred.mp hN.2
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨n, hnN, hn_pos, hn_lt⟩ :=
    Computability.exists_mem_prefixComplexity_div_lt_inv_of_isWeaklyGeneric hA hN_inf hN_comp
      (Nat.succ_le_succ (Nat.zero_le k))
  have hn_mem : n ∈ N \ {0} := ⟨hnN, Set.notMem_singleton_iff.mpr hn_pos.ne'⟩
  have hratio : prefixComplexityRatio A n < 1 / ((k : ℝ) + 1) := by
    simpa [prefixComplexityRatio_def, Nat.cast_add, Nat.cast_one] using hn_lt
  exact (csInf_le (bddBelow_prefixComplexityRatio_image A (N \ {0})) ⟨n, hn_mem, rfl⟩).trans
    (hratio.le.trans (by linarith))

/-- Every weakly `2`-generic sequence `A : ℕ → Bool` has inescapable dimension `dimI A = 1`. -/
theorem incomp_claim4 {A : ℕ → Bool} (hA : Computability.IsWeaklyGeneric 2 A) :
    dimI A = 1 := by
  have hle : dimI A ≤ 1 := (dimH_le_dimI_le_dimP A).2.2.1.trans (dimH_le_dimI_le_dimP A).2.2.2
  refine le_antisymm hle ?_
  rw [dimI_def, dimIS_def]
  refine le_csInf ⟨_, Set.Ici 0, Ici_mem_infiniteComputableSets 0, rfl⟩ ?_
  rintro _ ⟨N, hN, rfl⟩
  have hN_inf : N.Infinite := hN.1
  have hN_comp : ComputablePred (· ∈ N) :=
    PaperLib.ArithmeticalHierarchy.isDelta_one_empty_iff_computablePred.mp hN.2
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨n, hnN, hn_pos, hn_gt⟩ :=
    Computability.exists_mem_one_sub_inv_lt_prefixComplexity_div_of_isWeaklyGeneric hA hN_inf
      hN_comp (Nat.succ_le_succ (Nat.zero_le k))
  have hn_mem : n ∈ N \ {0} := ⟨hnN, Set.notMem_singleton_iff.mpr hn_pos.ne'⟩
  have hratio : 1 - 1 / ((k : ℝ) + 1) < prefixComplexityRatio A n := by
    simpa [prefixComplexityRatio_def, Nat.cast_add, Nat.cast_one] using hn_gt
  have hle_sup := le_csSup (bddAbove_prefixComplexityRatio_image A (N \ {0})) ⟨n, hn_mem, rfl⟩
  linarith

/-- Complex packing dimension and inescapable dimension are incomparable in opposite directions:
there exist `A, B : ℕ → Bool` with `dimCP A < dimCP B` and `dimI B < dimI A`. -/
theorem incomparability_cp_i :
    ∃ A B : ℕ → Bool, dimCP A < dimCP B ∧ dimI B < dimI A := by
  obtain ⟨A, hA⟩ := Computability.exists_isWeaklyGeneric 2
  obtain ⟨R, hR⟩ := Computability.exists_isMartinLofRandom
  refine ⟨A, altRandomSeq R, ?_, ?_⟩
  · rw [incomp_claim3 hA, incomp_claim1 hR]
    norm_num
  · rw [incomp_claim2 R, incomp_claim4 hA]
    norm_num

end ClaimsAndTheorem

end Papers.arxiv_2104_13511

end
