module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George Barmpalias, Lu Liu, "Irreducibility
   of enumerable betting strategies", arXiv:2112.14416, https://arxiv.org/abs/2112.14416.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_14416.Kastergale
public import Papers.arxiv_2112_14416.MuchgaleApproxClass
public import Papers.arxiv_2112_14416.KastergaleUniversal
public import Papers.arxiv_2112_14416.GameMultiCoordVariance
public import Papers.arxiv_2112_14416.EffectiveMLConstruction
public import PaperLib.Computability.ComputableAnalysis.CauchyReal
public import PaperLib.Computability.ComputableAnalysis.EffectiveEncoding

import TauCeti.Computability.RE

/-!
# Computable $\mathcal{M}$-Gales, Subclass Games, and Joint Irreducibility

Formalizes the computable $\mathcal{M}$-gale representation (Example 4.1), muchgale period and
cumulative variance/catching wins, the repaired index-stabilized reduction of Claim 4.4, and
Theorem 1.5 (joint irreducibility for kastergales and muchgales):

1. **Computable $\mathcal{M}$-gales (`IsMGale`, `IsComputableMGale`)**: characterizes kastergales
   via computable `kastergaleApproxClass`-gales (`isComputableMGale_kastergale_iff`), embeds
   muchgales into computable `(⋃ l, muchgaleApproxClass l)`-gales
   (`isComputableMGale_muchgale_of_isMuchgale`), and separates raw period classes
   (`not_muchgalePeriodClass_subset_succ`).
2. **Muchgale variance and catching wins**: proves `ClassVarianceWins` and `ClassCatchWins` for
   `muchgalePeriodClass l` and `muchgaleApproxClass l`.
3. **Stabilized effective construction (`exists_nonRandom_not_succeedsOn_stabilized`)**: repairs
   Claim 4.4 when strategy `m`'s approximation sequence stabilizes inside `𝓜 (lvlOf m)` for a
   computable level bound `lvlOf : ℕ → ℕ`.
4. **Joint irreducibility (`exists_nonRandom_not_succeedsOn_kastergale_or_muchgale`)**: proves
   Theorem 1.5 (`singth5`), constructing a non-Martin-Löf-random sequence `X : ℕ → Bool` on
   which no kastergale or muchgale succeeds.

## Main declarations

- `Papers.arxiv_2112_14416.IsMGale`, `Papers.arxiv_2112_14416.IsComputableMGale`.
- `Papers.arxiv_2112_14416.isComputableMGale_kastergale_iff`,
  `Papers.arxiv_2112_14416.isComputableMGale_muchgale_of_isMuchgale`,
  `Papers.arxiv_2112_14416.not_muchgalePeriodClass_subset_succ`.
- `Papers.arxiv_2112_14416.muchgalePeriodClass_varianceWins_one`,
  `Papers.arxiv_2112_14416.muchgaleApproxClass_varianceWins_one`,
  `Papers.arxiv_2112_14416.muchgalePeriodClass_catchWins`,
  `Papers.arxiv_2112_14416.muchgaleApproxClass_catchWins`.
- `Papers.arxiv_2112_14416.exists_nonRandom_not_succeedsOn_stabilized`,
  `Papers.arxiv_2112_14416.exists_nonRandom_not_succeedsOn_kastergale_or_muchgale`.

## Source correspondence

Corresponds to `arXiv:2112.14416`:
- `generalizebetting3combine.tex` Example 4.1 (`lines 25–37`): `IsMGale`, `IsComputableMGale`,
  `isComputableMGale_kastergale_iff`, `isComputableMGale_muchgale_of_isMuchgale`,
  `not_muchgalePeriodClass_subset_succ`.
- `generalizebetting3combine.tex` Section `\label{singsecgen}` (`lines 59–193`):
  `muchgalePeriodClass_varianceWins_one`, `muchgaleApproxClass_varianceWins_one`,
  `muchgalePeriodClass_catchWins`, `muchgaleApproxClass_catchWins`,
  `exists_nonRandom_not_succeedsOn_stabilized`,
  `exists_nonRandom_not_succeedsOn_kastergale_or_muchgale`.
- `sidedcombine-main2.tex` Theorem 1.5 (`\label{singth5}`, `lines 419–423`):
  `exists_nonRandom_not_succeedsOn_kastergale_or_muchgale`.

## Formalization notes

- Example 4.1 (`generalizebetting3combine.tex:25–30`): `not_muchgalePeriodClass_subset_succ` shows
  raw `muchgalePeriodClass l` is not monotone in `l` (Example 4.1 makes no monotonicity claim);
  cumulative `muchgaleApproxClass l` satisfies nesting while preserving
  `⋃ l, muchgaleApproxClass l = ⋃ l, muchgalePeriodClass l`.
- Claim 4.4 (`\label{singeqgen1}`, `lines 122–131`): diagonalization fails when finite prefixes
  are not uniformly bounded in level per strategy (`claim4_4_literal_false`), and is repaired in
  `exists_nonRandom_not_succeedsOn_stabilized` under a computable level bound `lvlOf`.
-/

public section

namespace Papers.arxiv_2112_14416

open Computability Weihrauch

/-! ### 1. Computable $\mathcal{M}$-gales -/

/-- A sequence `seq : ℕ → List Bool → ℝ` is an `𝓜`-gale converging to `M` if every finite prefix
`[seq 0, ..., seq t]` lies in `𝓜` and `seq t σ → M σ` pointwise as `t → ∞`. -/
def IsMGale (𝓜 : Set (List (List Bool → ℝ))) (seq : ℕ → List Bool → ℝ)
    (M : List Bool → ℝ) : Prop :=
  (∀ t : ℕ, List.ofFn (fun i : Fin (t + 1) ↦ seq i.1) ∈ 𝓜) ∧
    ∀ σ : List Bool, Filter.Tendsto (fun t ↦ seq t σ) Filter.atTop (nhds (M σ))

/-- Definitional unfolding of `IsMGale`. -/
lemma isMGale_def (𝓜 : Set (List (List Bool → ℝ))) (seq : ℕ → List Bool → ℝ)
    (M : List Bool → ℝ) :
    IsMGale 𝓜 seq M =
      ((∀ t : ℕ, List.ofFn (fun i : Fin (t + 1) ↦ seq i.1) ∈ 𝓜) ∧
        ∀ σ : List Bool, Filter.Tendsto (fun t ↦ seq t σ) Filter.atTop (nhds (M σ))) := by
  rfl

/-- Logical characterization of `IsMGale`. -/
@[simp, grind =] lemma isMGale_iff {𝓜 : Set (List (List Bool → ℝ))}
    {seq : ℕ → List Bool → ℝ} {M : List Bool → ℝ} :
    IsMGale 𝓜 seq M ↔
      (∀ t : ℕ, List.ofFn (fun i : Fin (t + 1) ↦ seq i.1) ∈ 𝓜) ∧
        ∀ σ : List Bool, Filter.Tendsto (fun t ↦ seq t σ) Filter.atTop (nhds (M σ)) :=
  Iff.rfl

/-- A computable `𝓜`-gale converging to `M`: an `𝓜`-gale whose flattened stage-word sequence is
computable in the Cauchy representation `cauchyRepReal`. -/
def IsComputableMGale (𝓜 : Set (List (List Bool → ℝ))) (seq : ℕ → List Bool → ℝ)
    (M : List Bool → ℝ) : Prop :=
  IsMGale 𝓜 seq M ∧
    IsComputableMap Representation.natRep cauchyRepReal
      (fun n : ℕ ↦ seq n.unpair.1 (binaryWordEquiv n.unpair.2))

/-- Definitional unfolding of `IsComputableMGale`. -/
lemma isComputableMGale_def (𝓜 : Set (List (List Bool → ℝ))) (seq : ℕ → List Bool → ℝ)
    (M : List Bool → ℝ) :
    IsComputableMGale 𝓜 seq M =
      (IsMGale 𝓜 seq M ∧
        IsComputableMap Representation.natRep cauchyRepReal
          (fun n : ℕ ↦ seq n.unpair.1 (binaryWordEquiv n.unpair.2))) := by
  rfl

/-- Logical characterization of `IsComputableMGale`. -/
@[simp, grind =] lemma isComputableMGale_iff {𝓜 : Set (List (List Bool → ℝ))}
    {seq : ℕ → List Bool → ℝ} {M : List Bool → ℝ} :
    IsComputableMGale 𝓜 seq M ↔
      IsMGale 𝓜 seq M ∧
        IsComputableMap Representation.natRep cauchyRepReal
          (fun n : ℕ ↦ seq n.unpair.1 (binaryWordEquiv n.unpair.2)) :=
  Iff.rfl

/-! ### 2. Example 4.1: Kastergales, Muchgales, and Non-Nesting of `muchgalePeriodClass` -/

private lemma isKastergale_rat_mul_of_pos {M : List Bool → ℝ} (hM : IsKastergale M)
    {c : ℚ} (hc : 0 < c) : IsKastergale (fun σ ↦ (c : ℝ) * M σ) := by
  obtain ⟨hce, hs⟩ := isKastergale_iff.mp hM
  obtain ⟨p, hprec, hps⟩ := isPartiallyComputablySided_iff.mp hs
  exact isKastergale_iff.mpr
    ⟨hce.rat_mul_of_pos hc, isPartiallyComputablySided_iff.mpr
      ⟨p, hprec, hps.const_mul (Rat.cast_nonneg.mpr hc.le)⟩⟩

private lemma two_inv_pow_cast (ℓ : ℕ) :
    (((2 : ℚ)⁻¹ ^ ℓ : ℚ) : ℝ) = (2 : ℝ) ^ (-(ℓ : ℤ)) := by
  push_cast; rw [zpow_neg, zpow_natCast, inv_pow]

private lemma isLeftCE_of_monotone_cauchy {seq : ℕ → List Bool → ℝ} {M : List Bool → ℝ}
    (htend : ∀ σ, Filter.Tendsto (fun t ↦ seq t σ) Filter.atTop (nhds (M σ)))
    (hmono : ∀ σ, Monotone fun t ↦ seq t σ) {μAt : ℕ → List Bool → ℕ → ℚ}
    (hμ_comp : Computable fun p : (ℕ × List Bool) × ℕ ↦ μAt p.1.1 p.1.2 p.2)
    (hμ_err : ∀ t σ ℓ, |seq t σ - (μAt t σ ℓ : ℝ)| ≤ (2 : ℝ) ^ (-(ℓ : ℤ))) :
    IsLeftCE M := by
  rw [isLeftCE_iff]
  have hpow : Computable fun ℓ : ℕ ↦ (2 : ℚ)⁻¹ ^ ℓ :=
    computable_rat_pow.comp (Computable.const (2 : ℚ)⁻¹) Computable.id
  have hl_n : Computable fun x : (List Bool × ℚ) × ℕ ↦ x.2.unpair.2 :=
    (Primrec.snd.to_comp.comp (Primrec.unpair.to_comp.comp Computable.snd)).of_eq fun _ ↦ rfl
  have ht_n : Computable fun x : (List Bool × ℚ) × ℕ ↦ x.2.unpair.1 :=
    (Primrec.fst.to_comp.comp (Primrec.unpair.to_comp.comp Computable.snd)).of_eq fun _ ↦ rfl
  have hlhs : Computable fun x : (List Bool × ℚ) × ℕ ↦ x.1.2 + (2 : ℚ)⁻¹ ^ x.2.unpair.2 :=
    (computable_rat_add.comp (Computable.snd.comp Computable.fst)
      (hpow.comp hl_n)).of_eq fun _ ↦ rfl
  have hrhs : Computable fun x : (List Bool × ℚ) × ℕ ↦ μAt x.2.unpair.1 x.1.1 x.2.unpair.2 :=
    (hμ_comp.comp ((ht_n.pair (Computable.fst.comp Computable.fst)).pair hl_n)).of_eq
      fun _ ↦ rfl
  let Q (mq : List Bool × ℚ) (n : ℕ) : Prop :=
    mq.2 + (2 : ℚ)⁻¹ ^ n.unpair.2 < μAt n.unpair.1 mq.1 n.unpair.2
  have hQ : ComputablePred fun x : (List Bool × ℚ) × ℕ ↦ Q x.1 x.2 :=
    computablePred_rat_lt_of hlhs hrhs
  refine (ComputablePred.rePred_exists (p := Q) hQ).of_eq fun x ↦ ?_
  rcases x with ⟨σ, q⟩
  dsimp only
  refine ⟨?_, ?_⟩
  · rintro ⟨n, hn⟩
    have hn_r : (q : ℝ) + (2 : ℝ) ^ (-(n.unpair.2 : ℤ)) <
        (μAt n.unpair.1 σ n.unpair.2 : ℝ) := by
      simpa [two_inv_pow_cast] using (Rat.cast_lt (K := ℝ).mpr hn)
    have herr := (abs_le.mp (hμ_err n.unpair.1 σ n.unpair.2)).1
    have hle := (hmono σ).ge_of_tendsto (htend σ) n.unpair.1
    linarith
  · intro hlt
    obtain ⟨t, ht⟩ := ((htend σ).eventually (Ioi_mem_nhds hlt)).exists
    have hgap : (0 : ℝ) < (seq t σ - (q : ℝ)) / 2 := by linarith
    obtain ⟨ℓ, hℓ⟩ := exists_pow_lt_of_lt_one hgap (by norm_num : (2 : ℝ)⁻¹ < 1)
    have hℓ' : (2 : ℝ) ^ (-(ℓ : ℤ)) < (seq t σ - (q : ℝ)) / 2 := by
      simpa [zpow_neg, zpow_natCast, inv_pow] using hℓ
    have herr := (abs_le.mp (hμ_err t σ ℓ)).2
    refine ⟨Nat.pair t ℓ, Rat.cast_lt (K := ℝ).mp ?_⟩
    simp only [Nat.unpair_pair, Rat.cast_add, two_inv_pow_cast]
    linarith

private lemma isPartiallyComputablySided_of_kasterMGale
    {seq : ℕ → List Bool → ℝ} {M : List Bool → ℝ}
    (hL : ∀ t : ℕ, List.ofFn (fun i : Fin (t + 1) ↦ seq i.1) ∈ kastergaleApproxClass)
    (htend : ∀ σ, Filter.Tendsto (fun t ↦ seq t σ) Filter.atTop (nhds (M σ)))
    {μAt : ℕ → List Bool → ℕ → ℚ}
    (hμ_comp : Computable fun p : (ℕ × List Bool) × ℕ ↦ μAt p.1.1 p.1.2 p.2)
    (hμ_err : ∀ t σ ℓ, |seq t σ - (μAt t σ ℓ : ℝ)| ≤ (2 : ℝ) ^ (-(ℓ : ℤ))) :
    IsPartiallyComputablySided M := by
  have hpow : Computable fun ℓ : ℕ ↦ (2 : ℚ)⁻¹ ^ ℓ :=
    computable_rat_pow.comp (Computable.const (2 : ℚ)⁻¹) Computable.id
  have ht_n : Computable fun p : List Bool × ℕ ↦ p.2.unpair.1 :=
    (Primrec.fst.to_comp.comp (Primrec.unpair.to_comp.comp Computable.snd)).of_eq fun _ ↦ rfl
  have hl_n : Computable fun p : List Bool × ℕ ↦ p.2.unpair.2 :=
    (Primrec.snd.to_comp.comp (Primrec.unpair.to_comp.comp Computable.snd)).of_eq fun _ ↦ rfl
  have hμt : Computable fun p : List Bool × ℕ ↦
      μAt p.2.unpair.1 (p.1 ++ [true]) p.2.unpair.2 :=
    (hμ_comp.comp ((ht_n.pair (Computable.list_append.comp Computable.fst
      (Computable.const [true]))).pair hl_n)).of_eq fun _ ↦ rfl
  have hμf : Computable fun p : List Bool × ℕ ↦
      μAt p.2.unpair.1 (p.1 ++ [false]) p.2.unpair.2 :=
    (hμ_comp.comp ((ht_n.pair (Computable.list_append.comp Computable.fst
      (Computable.const [false]))).pair hl_n)).of_eq fun _ ↦ rfl
  let decSep (σ : List Bool) (n : ℕ) : Bool :=
    decide (2 * (2 : ℚ)⁻¹ ^ n.unpair.2 <
      |μAt n.unpair.1 (σ ++ [true]) n.unpair.2 - μAt n.unpair.1 (σ ++ [false]) n.unpair.2|)
  have hdecSep : Computable₂ decSep := by
    have hlhs : Computable fun p : List Bool × ℕ ↦ 2 * (2 : ℚ)⁻¹ ^ p.2.unpair.2 :=
      (computable_rat_mul.comp (Computable.const (2 : ℚ)) (hpow.comp hl_n)).of_eq fun _ ↦ rfl
    have hrhs : Computable fun p : List Bool × ℕ ↦
        |μAt p.2.unpair.1 (p.1 ++ [true]) p.2.unpair.2 -
          μAt p.2.unpair.1 (p.1 ++ [false]) p.2.unpair.2| :=
      (computable_rat_abs.comp (computable_rat_sub.comp hμt hμf)).of_eq fun _ ↦ rfl
    exact Computable₂.mk <| (computable_rat_lt_bool hlhs hrhs).of_eq fun _ ↦ rfl
  let p_part (σ : List Bool) : Part Bool :=
    (Nat.rfind fun n ↦ (decSep σ n : Part Bool)).map fun n ↦
      decide (μAt n.unpair.1 (σ ++ [false]) n.unpair.2 <
        μAt n.unpair.1 (σ ++ [true]) n.unpair.2)
  have hp_rec : Partrec p_part :=
    (Partrec.rfind hdecSep.partrec₂).map
      (Computable₂.mk <| (computable_rat_lt_bool hμf hμt).of_eq fun _ ↦ rfl)
  have hlock : ∀ (σ : List Bool) (b : Bool) (t₀ : ℕ),
      seq t₀ (σ ++ [!b]) < seq t₀ (σ ++ [b]) →
      ∀ t : ℕ, seq t (σ ++ [!b]) ≤ seq t (σ ++ [b]) := by
    intro σ b t₀ hlt₀ t
    have hprop := (mem_kastergaleApproxClass_iff.mp (hL (max t₀ t))).2.2.2 σ
    have ht₀_mem : seq t₀ ∈ List.ofFn fun i : Fin (max t₀ t + 1) ↦ seq i.1 :=
      List.mem_ofFn.mpr ⟨⟨t₀, by omega⟩, rfl⟩
    have ht_mem : seq t ∈ List.ofFn fun i : Fin (max t₀ t + 1) ↦ seq i.1 :=
      List.mem_ofFn.mpr ⟨⟨t, by omega⟩, rfl⟩
    cases b
    · exact hprop ⟨seq t₀, ht₀_mem, hlt₀⟩ (seq t) ht_mem
    · by_contra! hgt
      exact hlt₀.not_ge (hprop ⟨seq t, ht_mem, hgt⟩ (seq t₀) ht₀_mem)
  refine isPartiallyComputablySided_iff.mpr ⟨p_part, hp_rec, isPSided_iff.mpr fun σ ↦ ⟨?_, ?_⟩⟩
  · intro b hb
    obtain ⟨n, hn, rfl⟩ := (Part.mem_map_iff _).mp hb
    have htrue : decSep σ n = true := by simpa using Nat.rfind_spec hn
    have hsep_q : 2 * (2 : ℚ)⁻¹ ^ n.unpair.2 <
        |μAt n.unpair.1 (σ ++ [true]) n.unpair.2 -
          μAt n.unpair.1 (σ ++ [false]) n.unpair.2| := of_decide_eq_true htrue
    have hsep_r : 2 * (2 : ℝ) ^ (-(n.unpair.2 : ℤ)) <
        |(μAt n.unpair.1 (σ ++ [true]) n.unpair.2 : ℝ) -
          (μAt n.unpair.1 (σ ++ [false]) n.unpair.2 : ℝ)| := by
      have h := Rat.cast_lt (K := ℝ).mpr hsep_q
      simpa [Rat.cast_abs, Rat.cast_sub, two_inv_pow_cast] using h
    have hεt := abs_le.mp (hμ_err n.unpair.1 (σ ++ [true]) n.unpair.2)
    have hεf := abs_le.mp (hμ_err n.unpair.1 (σ ++ [false]) n.unpair.2)
    have hstage_lt :
        seq n.unpair.1 (σ ++ [!decide (μAt n.unpair.1 (σ ++ [false]) n.unpair.2 <
            μAt n.unpair.1 (σ ++ [true]) n.unpair.2)]) <
          seq n.unpair.1 (σ ++ [decide (μAt n.unpair.1 (σ ++ [false]) n.unpair.2 <
            μAt n.unpair.1 (σ ++ [true]) n.unpair.2)]) := by
      by_cases hlt_q :
          μAt n.unpair.1 (σ ++ [false]) n.unpair.2 <
            μAt n.unpair.1 (σ ++ [true]) n.unpair.2
      · have hlt_r : (μAt n.unpair.1 (σ ++ [false]) n.unpair.2 : ℝ) <
            (μAt n.unpair.1 (σ ++ [true]) n.unpair.2 : ℝ) := Rat.cast_lt.mpr hlt_q
        rw [abs_of_pos (sub_pos.mpr hlt_r)] at hsep_r
        rw [decide_eq_true hlt_q, Bool.not_true]
        linarith
      · have hle_r : (μAt n.unpair.1 (σ ++ [true]) n.unpair.2 : ℝ) ≤
            (μAt n.unpair.1 (σ ++ [false]) n.unpair.2 : ℝ) :=
          Rat.cast_le.mpr (not_lt.mp hlt_q)
        rw [abs_of_nonpos (sub_nonpos.mpr hle_r)] at hsep_r
        rw [decide_eq_false hlt_q, Bool.not_false]
        linarith
    exact le_of_tendsto_of_tendsto (htend _) (htend _)
      (Filter.Eventually.of_forall (hlock σ _ n.unpair.1 hstage_lt))
  · intro hnd
    have hnd' : ¬ (Nat.rfind fun n ↦ (decSep σ n : Part Bool)).Dom := fun hd ↦
      hnd (Part.dom_iff_mem.mpr <| by
        obtain ⟨n, hn⟩ := Part.dom_iff_mem.mp hd
        exact ⟨_, (Part.mem_map_iff _).mpr ⟨n, hn, rfl⟩⟩)
    have hbound : ∀ (t ℓ : ℕ), |seq t (σ ++ [true]) - seq t (σ ++ [false])| ≤
        4 * (2 : ℝ) ^ (-(ℓ : ℤ)) := fun t ℓ ↦ by
      have hfalse : decSep σ (Nat.pair t ℓ) = false := by
        cases h : decSep σ (Nat.pair t ℓ)
        · rfl
        · obtain ⟨k, hk, _⟩ := Nat.rfind_min' (p := decSep σ) h
          exact False.elim (hnd' (Part.dom_iff_mem.mpr ⟨k, hk⟩))
      have hle_q : |μAt t (σ ++ [true]) ℓ - μAt t (σ ++ [false]) ℓ| ≤ 2 * (2 : ℚ)⁻¹ ^ ℓ :=
        not_lt.mp (of_decide_eq_false (by simpa [decSep] using hfalse))
      have hle_r : |(μAt t (σ ++ [true]) ℓ : ℝ) - (μAt t (σ ++ [false]) ℓ : ℝ)| ≤
          2 * (2 : ℝ) ^ (-(ℓ : ℤ)) := by
        have h := Rat.cast_le (K := ℝ).mpr hle_q
        simpa [Rat.cast_abs, Rat.cast_sub, two_inv_pow_cast] using h
      have hεt := abs_sub_le_iff.mp (hμ_err t (σ ++ [true]) ℓ)
      have hεf := abs_sub_le_iff.mp (hμ_err t (σ ++ [false]) ℓ)
      have hμ_abs := abs_le.mp hle_r
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hM_bound : ∀ ℓ : ℕ, |M (σ ++ [true]) - M (σ ++ [false])| ≤
        4 * (2 : ℝ) ^ (-(ℓ : ℤ)) := fun ℓ ↦
      le_of_tendsto ((htend (σ ++ [true])).sub (htend (σ ++ [false]))).abs
        (Filter.Eventually.of_forall fun t ↦ hbound t ℓ)
    have hzero : M (σ ++ [true]) - M (σ ++ [false]) = 0 := by
      rw [← abs_eq_zero]
      refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (abs_nonneg _)
      obtain ⟨ℓ, hℓ⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < ε / 4 by positivity)
        (by norm_num : (2 : ℝ)⁻¹ < 1)
      have hℓ' : 4 * (2 : ℝ) ^ (-(ℓ : ℤ)) < ε := by
        have : (2 : ℝ) ^ (-(ℓ : ℤ)) = (2 : ℝ)⁻¹ ^ ℓ := by
          rw [zpow_neg, zpow_natCast, inv_pow]
        linarith
      linarith [hM_bound ℓ]
    linarith

private lemma kastergale_of_computableMGale {seq : ℕ → List Bool → ℝ} {M : List Bool → ℝ}
    (hmg : IsMGale kastergaleApproxClass seq M)
    (hcomp : IsComputableMap Representation.natRep cauchyRepReal
      (fun n : ℕ ↦ seq n.unpair.1 (binaryWordEquiv n.unpair.2))) :
    IsKastergale M := by
  have hL := hmg.1
  have hsm_seq : ∀ t : ℕ, IsSupermartingale (seq t) := fun t ↦
    (mem_kastergaleApproxClass_iff.mp (hL t)).2.1 (seq t)
      (List.mem_ofFn.mpr ⟨⟨t, Nat.lt_succ_self t⟩, rfl⟩)
  have hmono_seq : ∀ σ : List Bool, Monotone fun t ↦ seq t σ := fun σ t₁ t₂ hle ↦ by
    have hnd := (mem_kastergaleApproxClass_iff.mp (hL t₂)).2.2.1
    have hget := (isNondecreasingList_iff.mp hnd) t₁ t₂ hle
      (by simp; omega) (by simp) σ
    simp only [List.getElem_ofFn] at hget
    exact hget
  have hsm_M : IsSupermartingale M := isSupermartingale_iff.mpr
    ⟨fun σ ↦ ge_of_tendsto (hmg.2 σ) (Filter.Eventually.of_forall fun t ↦ (hsm_seq t).nonneg σ),
     fun σ ↦ le_of_tendsto_of_tendsto
      ((hmg.2 (σ ++ [false])).add (hmg.2 (σ ++ [true]))) ((hmg.2 σ).const_mul 2)
      (Filter.Eventually.of_forall fun t ↦ (hsm_seq t).step_le σ)⟩
  obtain ⟨μ, hμ, hμ_err⟩ := isComputableMap_nat_cauchyRepReal_iff.mp hcomp
  let μAt (t : ℕ) (σ : List Bool) (ℓ : ℕ) : ℚ := μ (Nat.pair t (binaryWordEquiv.symm σ)) ℓ
  have hμAt_err : ∀ t σ ℓ, |seq t σ - (μAt t σ ℓ : ℝ)| ≤ (2 : ℝ) ^ (-(ℓ : ℤ)) := fun t σ ℓ ↦ by
    simpa [μAt, Nat.unpair_pair, binaryWordEquiv.apply_symm_apply] using
      hμ_err (Nat.pair t (binaryWordEquiv.symm σ)) ℓ
  have hμAt_comp : Computable fun p : (ℕ × List Bool) × ℕ ↦ μAt p.1.1 p.1.2 p.2 :=
    (hμ.comp (Primrec₂.natPair.to_comp.comp (Computable.fst.comp Computable.fst)
      (computable_binaryWordEquiv_symm.comp (Computable.snd.comp Computable.fst)))
      Computable.snd).of_eq fun _ ↦ rfl
  exact isKastergale_iff.mpr
    ⟨isCESupermartingale_iff.mpr
        ⟨hsm_M, isLeftCE_of_monotone_cauchy hmg.2 hmono_seq hμAt_comp hμAt_err⟩,
      isPartiallyComputablySided_of_kasterMGale hL hmg.2 hμAt_comp hμAt_err⟩

/-- **Example 4.1 (`kastergaleApproxClass`)**: a tree function `M : List Bool → ℝ` is a kastergale
if and only if it is the limit of a computable `kastergaleApproxClass`-gale. -/
theorem isComputableMGale_kastergale_iff {M : List Bool → ℝ} :
    (∃ seq : ℕ → List Bool → ℝ, IsComputableMGale kastergaleApproxClass seq M) ↔
      IsKastergale M := by
  refine ⟨fun ⟨seq, hmg, hcomp⟩ ↦ kastergale_of_computableMGale hmg hcomp, fun hM ↦ ?_⟩
  let q : ℚ := ((⌈M []⌉₊ + 1 : ℕ) : ℚ)
  have hq_pos : (0 : ℚ) < q := by dsimp only [q]; positivity
  have hq_rpos : (0 : ℝ) < (q : ℝ) := Rat.cast_pos.mpr hq_pos
  have hnil : ((q⁻¹ : ℚ) : ℝ) * M [] ≤ 1 := by
    rw [Rat.cast_inv, inv_mul_le_iff₀ hq_rpos, mul_one]
    dsimp only [q]
    have hle1 : M [] ≤ ((⌈M []⌉₊ : ℕ) : ℝ) := Nat.le_ceil (M [])
    have hle2 : ((⌈M []⌉₊ : ℕ) : ℝ) ≤ ((⌈M []⌉₊ + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_succ _
    exact hle1.trans hle2
  obtain ⟨e_d, e_p, he⟩ := exists_enumCEKastergale_eq_of_nil_le_one
    (isKastergale_rat_mul_of_pos hM (inv_pos.mpr hq_pos)) hnil
  let seq (t : ℕ) (σ : List Bool) : ℝ := (q : ℝ) * (kasterStageRat e_d e_p t σ : ℝ)
  refine ⟨seq, ⟨fun t ↦ ?_, fun σ ↦ ?_⟩, ?_⟩
  · have hlist : (List.ofFn fun i : Fin (t + 1) ↦ seq i.1) =
        (List.ofFn fun i : Fin (t + 1) ↦ fun σ ↦ (kasterStageRat e_d e_p i.1 σ : ℝ)).map
          (fun f σ ↦ (q : ℝ) * f σ) := by
      rw [List.map_ofFn]; rfl
    rw [hlist]
    exact kastergaleApproxClass_const_mul
      (list_ofFn_kasterStageRat_mem_kastergaleApproxClass e_d e_p t) hq_rpos
  · have htend := (tendsto_kasterStageRat e_d e_p σ).const_mul (q : ℝ)
    rw [he σ, Rat.cast_inv, ← mul_assoc, mul_inv_cancel₀ hq_rpos.ne', one_mul] at htend
    exact htend
  · refine isComputableMap_nat_cauchyRepReal_iff.mpr
      ⟨fun n _ ↦ q * kasterStageRat e_d e_p n.unpair.1 (binaryWordEquiv n.unpair.2), ?_,
        fun n ℓ ↦ ?_⟩
    · refine Computable₂.mk <| (computable_rat_mul.comp (Computable.const q)
        (computable_kasterStageRat.comp ((Computable.const (e_d, e_p)).pair
          ((Primrec.fst.to_comp.comp (Primrec.unpair.to_comp.comp Computable.fst)).pair
            (computable_binaryWordEquiv.comp
              (Primrec.snd.to_comp.comp (Primrec.unpair.to_comp.comp Computable.fst))))))).of_eq
        fun _ ↦ rfl
    · simp only [seq, Rat.cast_mul, sub_self, abs_zero]
      positivity

/-- **Example 4.1 (`muchgaleApproxClass`)**: every muchgale `M` is the limit of a computable
`(⋃ l, muchgaleApproxClass l)`-gale. -/
theorem isComputableMGale_muchgale_of_isMuchgale {M : List Bool → ℝ} (hM : IsMuchgale M) :
    ∃ seq : ℕ → List Bool → ℝ,
      IsComputableMGale (⋃ l : ℕ, muchgaleApproxClass l) seq M := by
  obtain ⟨hce, l, i, hil, hli⟩ := isMuchgale_iff.mp hM
  let q : ℚ := ((⌈M []⌉₊ + 1 : ℕ) : ℚ)
  have hq_pos : (0 : ℚ) < q := by dsimp only [q]; positivity
  have hq_rpos : (0 : ℝ) < (q : ℝ) := Rat.cast_pos.mpr hq_pos
  have hnil : ((q⁻¹ : ℚ) : ℝ) * M [] ≤ 1 := by
    rw [Rat.cast_inv, inv_mul_le_iff₀ hq_rpos, mul_one]
    dsimp only [q]
    have hle1 : M [] ≤ ((⌈M []⌉₊ : ℕ) : ℝ) := Nat.le_ceil (M [])
    have hle2 : ((⌈M []⌉₊ : ℕ) : ℝ) ≤ ((⌈M []⌉₊ + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_succ _
    exact hle1.trans hle2
  obtain ⟨e, he⟩ := exists_enumCELIBetting_eq_of_nil_le_one
    (hce.rat_mul_of_pos (inv_pos.mpr hq_pos))
    (hli.const_mul (Rat.cast_nonneg.mpr (inv_pos.mpr hq_pos).le)) hnil
  let seq (t : ℕ) (σ : List Bool) : ℝ := (q : ℝ) * (liStageRat l i e t σ : ℝ)
  refine ⟨seq, ⟨fun t ↦ Set.mem_iUnion.mpr ⟨l, ?_⟩, fun σ ↦ ?_⟩, ?_⟩
  · have hlist : (List.ofFn fun j : Fin (t + 1) ↦ seq j.1) =
        (List.ofFn fun j : Fin (t + 1) ↦ fun σ ↦ (liStageRat l i e j.1 σ : ℝ)).map
          (fun f σ ↦ (q : ℝ) * f σ) := by
      rw [List.map_ofFn]; rfl
    rw [hlist]
    exact muchgaleApproxClass_const_mul (list_ofFn_liStageRat_mem_muchgaleApproxClass hil e t)
      hq_rpos
  · have htend := (tendsto_liStageRat l i e σ).const_mul (q : ℝ)
    rw [he σ, Rat.cast_inv, ← mul_assoc, mul_inv_cancel₀ hq_rpos.ne', one_mul] at htend
    exact htend
  · refine isComputableMap_nat_cauchyRepReal_iff.mpr
      ⟨fun n _ ↦ q * liStageRat l i e n.unpair.1 (binaryWordEquiv n.unpair.2), ?_,
        fun n ℓ ↦ ?_⟩
    · refine Computable₂.mk <| (computable_rat_mul.comp (Computable.const q)
        (computable_liStageRat.comp ((Computable.const ((l, i), e)).pair
          ((Primrec.fst.to_comp.comp (Primrec.unpair.to_comp.comp Computable.fst)).pair
            (computable_binaryWordEquiv.comp
              (Primrec.snd.to_comp.comp (Primrec.unpair.to_comp.comp Computable.fst))))))).of_eq
        fun _ ↦ rfl
    · simp only [seq, Rat.cast_mul, sub_self, abs_zero]
      positivity

private def oddBet (σ : List Bool) : ℝ :=
  if σ.all (! ·) then (2 : ℝ) ^ (σ.length / 2) else 0

private lemma isSupermartingale_oddBet : IsSupermartingale oddBet := by
  refine isSupermartingale_iff.mpr ⟨fun σ ↦ by dsimp only [oddBet]; split_ifs <;> positivity,
    fun σ ↦ ?_⟩
  have ht : oddBet (σ ++ [true]) = 0 := by simp [oddBet]
  rw [ht, add_zero]
  by_cases hσ : σ.all (! ·) = true
  · have hf : (σ ++ [false]).all (! ·) = true := by simp [hσ]
    simp only [oddBet, hσ, hf, ↓reduceIte, List.length_append, List.length_singleton]
    have hexp : σ.length / 2 + 1 ≥ (σ.length + 1) / 2 := by omega
    calc (2 : ℝ) ^ ((σ.length + 1) / 2)
        ≤ (2 : ℝ) ^ (σ.length / 2 + 1) := pow_le_pow_right₀ (by norm_num) hexp
      _ = 2 * (2 : ℝ) ^ (σ.length / 2) := by rw [pow_succ']
  · have hf : (σ ++ [false]).all (! ·) = false := by simp [hσ]
    simp [oddBet, hσ, hf]

private lemma isLIBetting_two_zero_oddBet : IsLIBetting 2 0 oddBet := by
  rw [isLIBetting_iff]
  intro σ hmod
  have heven : (σ.length + 1) / 2 = σ.length / 2 := by
    have : σ.length % 2 = 0 := hmod
    omega
  have ht : oddBet (σ ++ [true]) = 0 := by simp [oddBet]
  rw [ht, max_eq_left (by dsimp only [oddBet]; split_ifs <;> positivity)]
  by_cases hσ : σ.all (! ·) = true
  · have hf : (σ ++ [false]).all (! ·) = true := by simp [hσ]
    simp [oddBet, hσ, hf, heven]
  · have hf : (σ ++ [false]).all (! ·) = false := by simp [hσ]
    simp [oddBet, hσ, hf]

/-- **Non-nesting of fixed-period muchgale classes**: `muchgalePeriodClass 2` is not contained in
`muchgalePeriodClass 3`, witnessing why `muchgaleApproxClass l` takes a cumulative union. -/
theorem not_muchgalePeriodClass_subset_succ :
    ¬ (muchgalePeriodClass 2 ⊆ muchgalePeriodClass 3) := by
  intro hsub
  have hmem2 : [oddBet] ∈ muchgalePeriodClass 2 := mem_muchgalePeriodClass_iff.mpr
    ⟨by simp, fun M hM ↦ by rw [List.mem_singleton.mp hM]; exact isSupermartingale_oddBet,
      IsNondecreasingList.singleton oddBet, 0, by omega,
      fun M hM ↦ by rw [List.mem_singleton.mp hM]; exact isLIBetting_two_zero_oddBet⟩
  have hmem3 := hsub hmem2
  obtain ⟨i, hi3, hi⟩ := (mem_muchgalePeriodClass_iff.mp hmem3).2.2.2
  have hli := isLIBetting_iff.mp (hi oddBet List.mem_cons_self)
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
  · have h := hli [false, false, false] (by decide)
    have h4 := (le_max_left _ _).trans h
    norm_num [oddBet] at h4
  · have h := hli [false] (by decide)
    have h2 := (le_max_left _ _).trans h
    norm_num [oddBet] at h2
  · have h := hli [false, false, false, false, false] (by decide)
    have h8 := (le_max_left _ _).trans h
    norm_num [oddBet] at h8

/-! ### 3. Variance and Catching Wins for Muchgale Classes -/

private lemma canWinFrom_bind_enum {k : ℕ} {Allowed : List (List Bool) → List Bool → Prop}
    {ValidMove : GameHistory k → List Bool → (Fin k → List Bool → ℝ) → Prop}
    {WinCond : GameHistory k → Prop} {CostOK : List (List Bool) → Prop}
    {α : Type*} {P : α → Prop} {Inv : List α → GameHistory k → Prop}
    (hStep : ∀ (x : α) (done : List α) (h_c : GameHistory k), P x → Inv done h_c → x ∉ done →
      CanWinFrom Allowed ValidMove (fun h' ↦ WinCond h' ∨ Inv (x :: done) h') CostOK h_c)
    {xs done : List α} (hnd : xs.Nodup) (hP : ∀ x ∈ xs, P x) (hdj : ∀ x ∈ xs, x ∉ done)
    {h_c : GameHistory k} (hInv : Inv done h_c)
    (hEnd : ∀ h_end, Inv (xs.reverse ++ done) h_end →
      CanWinFrom Allowed ValidMove WinCond CostOK h_end) :
    CanWinFrom Allowed ValidMove WinCond CostOK h_c := by
  induction xs generalizing done h_c with
  | nil => exact hEnd h_c (by simpa using hInv)
  | cons x rest ih =>
    refine canWinFrom_bind (hStep x done h_c (hP x List.mem_cons_self) hInv
      (hdj x List.mem_cons_self)) fun h' hw' hcost' ↦ ?_
    rcases hw' with hw | hInv'
    · exact CanWinFrom.win hw hcost'
    · have hnd' := List.nodup_cons.mp hnd
      refine ih hnd'.2 (fun y hy ↦ hP y (List.mem_cons_of_mem _ hy)) (fun y hy hm ↦ ?_) hInv'
        fun h_end he ↦ hEnd h_end (by simpa [List.reverse_cons, List.append_assoc] using he)
      exact (List.mem_cons.mp hm).elim (fun e ↦ hnd'.1 (e ▸ hy)) (hdj y (List.mem_cons_of_mem _ hy))

private lemma supermartingale_block_ge_one {M : List Bool → ℝ} (hsm : IsSupermartingale M)
    {ρ : List Bool} {d : ℕ} (hcov : ∀ v ∈ stringsOfLength d, 1 ≤ M (ρ ++ v)) :
    1 ≤ M ρ := by
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
  have hsum_le : ∑ v ∈ stringsOfLength d, M (ρ ++ v) ≤ (2 : ℝ) ^ d * M ρ := by
    simpa [List.append_nil] using (isSupermartingale_shift hsm ρ).sum_stringsOfLength_le d
  have hsum_ge : (2 : ℝ) ^ d * 1 ≤ ∑ v ∈ stringsOfLength d, M (ρ ++ v) := by
    calc (2 : ℝ) ^ d * 1 = ∑ _v ∈ stringsOfLength d, (1 : ℝ) := by
          rw [Finset.sum_const, card_stringsOfLength, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
      _ ≤ _ := Finset.sum_le_sum fun v hv ↦ hcov v hv
  nlinarith

private lemma canWinFrom_variance_erase_allTrue {n : ℕ} (hn : 1 ≤ n)
    {𝓜 : Set (List (List Bool → ℝ))} (a : ℝ) (ha : 0 < a)
    (hmem : ∀ L ∈ 𝓜, (∀ M ∈ L, IsSupermartingale M) ∧
      ∃ m' i : ℕ, i < n ∧ ∀ M ∈ L, IsLIBetting m' i M) :
    ClassVarianceWins ![𝓜] a 1 n := by
  rw [classVarianceWins_iff]
  let allTrue := List.replicate n true
  let xs := (wordsOfLength n).filter (fun w ↦ !decide (w = allTrue))
  have hxs_nodup : xs.Nodup := (nodup_wordsOfLength n).filter _
  have hxs_ne : xs ≠ [] := List.ne_nil_of_mem (a := List.replicate n false)
    (List.mem_filter.mpr ⟨mem_wordsOfLength.mpr List.length_replicate, by
      simp only [Bool.not_eq_true', decide_eq_false_iff_not, allTrue]
      intro h
      have h0 := congr_arg (fun l : List Bool ↦ l[0]?) h
      simp [show 0 < n by omega] at h0⟩)
  let Inv (done : List (List Bool)) (h : GameHistory 1) : Prop :=
    (∀ τ, τ ∈ playedStrings h ↔ τ ∈ done) ∧
    (∀ τ ∈ done, τ ∈ xs) ∧
    (done ≠ [] → ∃ hne : h ≠ [], IsSupermartingale ((h.getLast hne).2 0) ∧
      (∃ m' i : ℕ, i < n ∧ IsLIBetting m' i ((h.getLast hne).2 0)) ∧
      ∀ τ ∈ done, 1 ≤ (h.getLast hne).2 0 τ)
  have hcost_of_sub : ∀ A : List (List Bool), (∀ τ ∈ A, τ ∈ xs) → wordListMeasure n A < 1 := by
    intro A hA
    have hsub : A.toFinset ⊆ (stringsOfLength n).erase allTrue := fun τ hτ ↦ by
      have hmem_xs := List.mem_filter.mp (hA τ (List.mem_toFinset.mp hτ))
      exact Finset.mem_erase.mpr
        ⟨by simpa using hmem_xs.2, mem_stringsOfLength.mpr (mem_wordsOfLength.mp hmem_xs.1)⟩
    have hcard_er : ((stringsOfLength n).erase allTrue).card = 2 ^ n - 1 := by
      rw [Finset.card_erase_of_mem (mem_stringsOfLength.mpr List.length_replicate),
        card_stringsOfLength]
    have hdedup : A.dedup.length ≤ 2 ^ n - 1 := by
      rw [← List.toFinset_card_of_nodup (List.nodup_dedup A)]
      have h1 : A.dedup.toFinset = A.toFinset := by ext x; simp
      rw [h1]
      exact (Finset.card_le_card hsub).trans_eq hcard_er
    have hpow_pos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    have hlt_pow : (A.dedup.length : ℝ) < (2 : ℝ) ^ n := by
      exact_mod_cast (show A.dedup.length < 2 ^ n by omega)
    rw [wordListMeasure_def]
    calc (A.dedup.length : ℝ) * (2 : ℝ)⁻¹ ^ n
        < (2 : ℝ) ^ n * (2 : ℝ)⁻¹ ^ n :=
          mul_lt_mul_of_pos_right hlt_pow (by positivity)
      _ = 1 := by rw [← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow]
  have hEnd : ∀ h_end : GameHistory 1, Inv (xs.reverse ++ []) h_end →
      CanWinFrom (fun A σ ↦ σ.length = n ∧ σ ∉ A)
        (fun h σ M ↦ (∀ j, histCoord h M j ∈ ![𝓜] j) ∧
          ∀ τ ∈ σ :: playedStrings h, 1 ≤ vecL1Norm (fun j ↦ M j τ))
        (fun h ↦ ∃ hne : h ≠ [], 1 - vecL1Norm (fun j ↦ (h.getLast hne).2 j []) ≤
            (1 / a) * (1 - wordListMeasure n (playedStrings h)) ∨
          1 ≤ condVarVec (h.getLast hne).2 (playedStrings h).toFinset)
        (fun A ↦ wordListMeasure n A < 1) h_end := by
    intro h_end ⟨hplay, hsub, hne_ex⟩
    have hrev_ne : xs.reverse ++ [] ≠ [] := by simpa using hxs_ne
    obtain ⟨hne, hsm, ⟨m', i, hin, hli⟩, hge1⟩ := hne_ex hrev_ne
    let M₀ := (h_end.getLast hne).2 0
    have hxs_ge1 : ∀ τ ∈ xs, 1 ≤ M₀ τ := fun τ hτ ↦ hge1 τ (by simp [hτ])
    have hbranch_false : ∀ j : ℕ, j < n → 1 ≤ M₀ (List.replicate j true ++ [false]) := by
      intro j hj
      have hj1 : j + 1 ≤ n := hj
      have hcov : ∀ v ∈ stringsOfLength (n - (j + 1)),
          1 ≤ M₀ ((List.replicate j true ++ [false]) ++ v) := fun v hv ↦ by
        refine hxs_ge1 _ (List.mem_filter.mpr ⟨mem_wordsOfLength.mpr ?_, ?_⟩)
        · rw [List.length_append, List.length_append, List.length_replicate,
            List.length_singleton, mem_stringsOfLength.mp hv]
          omega
        · simp only [Bool.not_eq_true', decide_eq_false_iff_not, allTrue]
          intro heq
          have hjget := congr_arg (fun l : List Bool ↦ l[j]?) heq
          have hfalse : (List.replicate j true ++ [false] ++ v)[j]? = some false := by
            rw [List.append_assoc, List.getElem?_append_right (by simp),
              List.length_replicate, Nat.sub_self]
            rfl
          have htrue : (List.replicate n true)[j]? = some true := by simp [hj]
          rw [hfalse, htrue] at hjget
          cases hjget
      exact supermartingale_block_ge_one hsm hcov
    have hrep_i : 1 ≤ M₀ (List.replicate i true) := by
      have hmod : (List.replicate i true).length ≡ i [MOD m'] := by simp [Nat.ModEq]
      exact (hbranch_false i hin).trans
        ((le_max_left _ _).trans ((isLIBetting_iff.mp hli) (List.replicate i true) hmod))
    have hdown : ∀ d : ℕ, d ≤ i → 1 ≤ M₀ (List.replicate (i - d) true) := by
      intro d hd
      induction d with
      | zero => simpa using hrep_i
      | succ d ih =>
        have hd_le : d ≤ i := by omega
        have ih' := ih hd_le
        let j := i - (d + 1)
        have hj_eq : i - d = j + 1 := by omega
        have hj_lt : j < n := by omega
        rw [hj_eq, List.replicate_succ'] at ih'
        have hstep := hsm.step_le (List.replicate j true)
        have hbf := hbranch_false j hj_lt
        change 1 ≤ M₀ (List.replicate j true)
        linarith
    have hnil_ge1 : 1 ≤ M₀ [] := by simpa using hdown i le_rfl
    have hnorm : vecL1Norm (fun j ↦ (h_end.getLast hne).2 j []) = M₀ [] := by
      rw [vecL1Norm_def, Fin.sum_univ_one]
      exact abs_of_nonneg (hsm.nonneg [])
    have hcost_end : wordListMeasure n (playedStrings h_end) < 1 :=
      hcost_of_sub _ fun τ hτ ↦ hsub τ ((hplay τ).mp hτ)
    have hwin_a : 1 - vecL1Norm (fun j ↦ (h_end.getLast hne).2 j []) ≤
        (1 / a) * (1 - wordListMeasure n (playedStrings h_end)) := by
      rw [hnorm]
      have hrhs : 0 ≤ (1 / a) * (1 - wordListMeasure n (playedStrings h_end)) :=
        mul_nonneg (div_nonneg zero_le_one ha.le) (sub_nonneg.mpr hcost_end.le)
      linarith
    exact CanWinFrom.win ⟨hne, Or.inl hwin_a⟩ hcost_end
  refine canWinFrom_bind_enum (xs := xs) (done := []) (P := fun w ↦ w ∈ xs) (Inv := Inv)
    (fun σ done h_c hσ_xs ⟨hplay, hsub, _⟩ hσ_not_done ↦ ?_) hxs_nodup (fun _ h ↦ h)
    (fun _ _ ↦ List.not_mem_nil) ⟨by simp, by simp, fun h ↦ False.elim (h rfl)⟩ hEnd
  have hσ_mem := List.mem_filter.mp hσ_xs
  have hallow : σ.length = n ∧ σ ∉ playedStrings h_c :=
    ⟨mem_wordsOfLength.mp hσ_mem.1, fun hm ↦ hσ_not_done ((hplay σ).mp hm)⟩
  have hcost : wordListMeasure n (σ :: playedStrings h_c) < 1 :=
    hcost_of_sub _ fun τ hτ ↦ (List.mem_cons.mp hτ).elim (· ▸ hσ_xs)
      fun h ↦ hsub τ ((hplay τ).mp h)
  refine CanWinFrom.step σ hallow hcost fun M ⟨h𝓜, hcatch⟩ ↦ ?_
  have h𝓜₀ : histCoord h_c M 0 ∈ 𝓜 := by simpa using h𝓜 0
  obtain ⟨hsm_L, m', i, hin, hli_L⟩ := hmem _ h𝓜₀
  have hM0_mem : M 0 ∈ histCoord h_c M 0 := by simp [histCoord_def]
  have hM0_sm : IsSupermartingale (M 0) := hsm_L (M 0) hM0_mem
  have hM0_li : IsLIBetting m' i (M 0) := hli_L (M 0) hM0_mem
  let h_next := h_c ++ [(σ, M)]
  have hne_next : h_next ≠ [] := List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
  have hlast_next : (h_next.getLast hne_next).2 0 = M 0 := by
    simp [h_next]
  have hInv_next : Inv (σ :: done) h_next := by
    refine ⟨fun τ ↦ ?_, fun τ hτ ↦ (List.mem_cons.mp hτ).elim (· ▸ hσ_xs) (hsub τ), fun _ ↦ ?_⟩
    · simp only [h_next, playedStrings_append, playedStrings_cons, playedStrings_nil,
        List.mem_append, hplay τ, List.mem_cons]
      tauto
    · refine ⟨hne_next, hlast_next ▸ hM0_sm, ⟨m', i, hin, hlast_next ▸ hM0_li⟩, fun τ hτ ↦ ?_⟩
      have hτ_play : τ ∈ σ :: playedStrings h_c :=
        (List.mem_cons.mp hτ).elim (fun e ↦ e ▸ List.mem_cons_self)
          fun h ↦ List.mem_cons_of_mem _ ((hplay τ).mpr h)
      have h1 := hcatch τ hτ_play
      rw [vecL1Norm_def, Fin.sum_univ_one, abs_of_nonneg (hM0_sm.nonneg τ)] at h1
      rwa [hlast_next]
  exact CanWinFrom.win (Or.inr hInv_next) (hcost_of_sub _ fun τ hτ ↦ hInv_next.2.1 τ
    ((hInv_next.1 τ).mp hτ))

/-- For every `l : ℕ` and `a > 0`, Alice wins the `1`-coordinate variance game for
`muchgalePeriodClass l`. -/
theorem muchgalePeriodClass_varianceWins_one (l : ℕ) {a : ℝ} (ha : 0 < a) :
    ∃ m : ℕ, ∃ Δ > 0, ClassVarianceWins ![muchgalePeriodClass l] a Δ m := by
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · refine ⟨1, 1, one_pos, classVarianceWins_iff.mpr (CanWinFrom.step [false] ⟨rfl, by simp⟩
      (by simp [wordListMeasure_def]; norm_num) fun M ⟨h𝓜, _⟩ ↦ ?_)⟩
    have h0 : histCoord [] M 0 ∈ muchgalePeriodClass 0 := by simpa using h𝓜 0
    simp at h0
  · refine ⟨l, 1, one_pos, canWinFrom_variance_erase_allTrue hl a ha fun L hL ↦ ?_⟩
    obtain ⟨_, hsm, _, i, hil, hli⟩ := mem_muchgalePeriodClass_iff.mp hL
    exact ⟨hsm, l, i, hil, hli⟩

/-- For every `l : ℕ` and `a > 0`, Alice wins the `1`-coordinate variance game for
`muchgaleApproxClass l`. -/
theorem muchgaleApproxClass_varianceWins_one (l : ℕ) {a : ℝ} (ha : 0 < a) :
    ∃ m : ℕ, ∃ Δ > 0, ClassVarianceWins ![muchgaleApproxClass l] a Δ m := by
  refine ⟨l + 1, 1, one_pos, canWinFrom_variance_erase_allTrue (Nat.succ_pos l) a ha
    fun L hL ↦ ?_⟩
  obtain ⟨m', hm', hLm⟩ := mem_muchgaleApproxClass_iff.mp hL
  rw [Finset.mem_Icc] at hm'
  obtain ⟨_, hsm, _, i, him', hli⟩ := mem_muchgalePeriodClass_iff.mp hLm
  exact ⟨hsm, m', i, lt_of_lt_of_le him' hm'.2, hli⟩

/-- Alice wins the `1`-coordinate catching game `ClassCatchWins ![muchgalePeriodClass l] c 1 n ε`
for every `c < 1` and `ε > 0`. -/
theorem muchgalePeriodClass_catchWins (l : ℕ) {c ε : ℝ} (hc : c < 1) (hε : 0 < ε) :
    ∃ n : ℕ, ClassCatchWins ![muchgalePeriodClass l] c 1 n ε := by
  have hsingle : ∀ (j : Fin 1) (a : ℝ), 0 < a →
      ∃ m : ℕ, ∃ Δ > 0, ClassVarianceWins ![((![muchgalePeriodClass l]) j)] a Δ m := by
    intro j a ha
    rw [Fin.eq_zero j]
    exact muchgalePeriodClass_varianceWins_one l ha
  exact classCatchWins_of_fin_one
    (fun j ↦ by rw [Fin.eq_zero j]; exact isSupermartingaleClass_muchgalePeriodClass l)
    (fun j ↦ by rw [Fin.eq_zero j]; exact isNondecreasingClass_muchgalePeriodClass l)
    (fun j ↦ by rw [Fin.eq_zero j]; exact isHomogeneousClass_muchgalePeriodClass l)
    (fun j ↦ by rw [Fin.eq_zero j]; exact isScaleClosedClass_muchgalePeriodClass l)
    (fun j ↦ by rw [Fin.eq_zero j]; exact isSubsequenceClosedClass_muchgalePeriodClass l)
    hsingle c ε hc hε

/-- Alice wins the `1`-coordinate catching game `ClassCatchWins ![muchgaleApproxClass l] c 1 n ε`
for every `c < 1` and `ε > 0`. -/
theorem muchgaleApproxClass_catchWins (l : ℕ) {c ε : ℝ} (hc : c < 1) (hε : 0 < ε) :
    ∃ n : ℕ, ClassCatchWins ![muchgaleApproxClass l] c 1 n ε := by
  have hsingle : ∀ (j : Fin 1) (a : ℝ), 0 < a →
      ∃ m : ℕ, ∃ Δ > 0, ClassVarianceWins ![((![muchgaleApproxClass l]) j)] a Δ m := by
    intro j a ha
    rw [Fin.eq_zero j]
    exact muchgaleApproxClass_varianceWins_one l ha
  exact classCatchWins_of_fin_one
    (fun j ↦ by rw [Fin.eq_zero j]; exact isSupermartingaleClass_muchgaleApproxClass l)
    (fun j ↦ by rw [Fin.eq_zero j]; exact isNondecreasingClass_muchgaleApproxClass l)
    (fun j ↦ by rw [Fin.eq_zero j]; exact isHomogeneousClass_muchgaleApproxClass l)
    (fun j ↦ by rw [Fin.eq_zero j]; exact isScaleClosedClass_muchgaleApproxClass l)
    (fun j ↦ by rw [Fin.eq_zero j]; exact isSubsequenceClosedClass_muchgaleApproxClass l)
    hsingle c ε hc hε

/-! ### 4. Repaired Claim 4.4: Stabilized Non-Random Diagonalization -/

private def cumMaxLevel (lvlOf : ℕ → ℕ) : ℕ → ℕ
  | 0 => lvlOf 0
  | r + 1 => max (cumMaxLevel lvlOf r) (lvlOf (r + 1))

private lemma le_cumMaxLevel (lvlOf : ℕ → ℕ) {j r : ℕ} (hjr : j ≤ r) :
    lvlOf j ≤ cumMaxLevel lvlOf r := by
  induction r with
  | zero =>
    have : j = 0 := by omega
    subst this; exact le_rfl
  | succ r ih =>
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ (Nat.lt_succ_of_le hjr)) with hlt | rfl
    · exact (ih (Nat.lt_succ_iff.mp hlt)).trans (le_max_left _ _)
    · exact le_max_right _ _

private lemma computable_cumMaxLevel {lvlOf : ℕ → ℕ} (hlvl : Computable lvlOf) :
    Computable (cumMaxLevel lvlOf) := by
  have hstep : Computable₂ fun (_ : ℕ) (p : ℕ × ℕ) ↦ max p.2 (lvlOf (p.1 + 1)) :=
    Computable₂.mk <| (Primrec.nat_max.to_comp.comp (Computable.snd.comp Computable.snd)
      (hlvl.comp (Primrec.succ.to_comp.comp (Computable.fst.comp Computable.snd)))).of_eq
      fun _ ↦ rfl
  have hrec := Computable.nat_rec Computable.id (Computable.const (lvlOf 0)) hstep
  refine hrec.of_eq fun r ↦ ?_
  induction r with
  | zero => rfl
  | succ r ih => dsimp only [cumMaxLevel]; rw [← ih]; rfl

/-- **Repaired Claim 4.4 (index-stabilized diagonalization)**: if `g m` is a computable monotone
rational family whose finite prefixes stabilize inside `𝓜 (lvlOf m)` for a computable level bound
`lvlOf : ℕ → ℕ`, and each `𝓜 l` is a uniformly $\Pi^0_1$ closure-complete class winning the
`1`-coordinate variance game for all `a > 0`, then there exists a non-Martin-Löf-random sequence
`X : ℕ → Bool` on which no limit of `g m` succeeds. -/
theorem exists_nonRandom_not_succeedsOn_stabilized
    {lvlOf : ℕ → ℕ} (hlvl : Computable lvlOf)
    {g : ℕ → ℕ → List Bool → ℚ}
    (hg : Computable fun p : (ℕ × ℕ) × List Bool ↦ g p.1.1 p.1.2 p.2)
    (hmono : ∀ (m : ℕ) (σ : List Bool), Monotone fun s ↦ g m s σ)
    (hnil : ∀ (m s : ℕ), g m s [] ≤ 1)
    {𝓜 : ℕ → Set (List (List Bool → ℝ))}
    (hsm : ∀ l, IsSupermartingaleClass (𝓜 l))
    (hnd : ∀ l, IsNondecreasingClass (𝓜 l))
    (hHom : ∀ l, IsHomogeneousClass (𝓜 l))
    (hScale : ∀ l, IsScaleClosedClass (𝓜 l))
    (hSub : ∀ l, IsSubsequenceClosedClass (𝓜 l))
    (hmono𝓜 : ∀ {l₁ l₂ : ℕ}, l₁ ≤ l₂ → 𝓜 l₁ ⊆ 𝓜 l₂)
    (hmem : ∀ (m s : ℕ),
      List.ofFn (fun i : Fin (s + 1) ↦ fun σ ↦ (g m i.1 σ : ℝ)) ∈ 𝓜 (lvlOf m))
    {R : ℕ × ℕ × RatBox (ℕ × List Bool) → Prop} (hR : REPred R)
    (hR_spec : ∀ (l t : ℕ) (L : List (List Bool → ℝ)), L.length = t + 1 →
      (L ∉ 𝓜 l ↔ ∃ B : RatBox (ℕ × List Bool), R (l, t, B) ∧ evalRatBox (approxAt L) B))
    (hwin : ∀ (l : ℕ) (a : ℝ), 0 < a → ∃ m : ℕ, ∃ Δ > 0, ClassVarianceWins ![𝓜 l] a Δ m) :
    ∃ X : ℕ → Bool, ¬ IsMartinLofRandom X ∧
      ∀ (m : ℕ) (M : List Bool → ℝ),
        (∀ σ : List Bool, Filter.Tendsto (fun s ↦ (g m s σ : ℝ)) Filter.atTop (nhds (M σ))) →
        ¬ SucceedsOn M X := by
  let R' : ℕ × ℕ × ℕ × RatBox (ℕ × List Bool) → Prop := fun p ↦ R (p.1, p.2.2.1, p.2.2.2)
  have hR' : REPred R' := Partrec.comp hR
    (Computable.fst.pair (Computable.snd.comp Computable.snd))
  refine exists_nonRandom_not_succeedsOn_of_stageRat
    (lvlOf := cumMaxLevel lvlOf) (computable_cumMaxLevel hlvl)
    hg hmono hnil (𝓜 := fun lvl _ ↦ 𝓜 lvl)
    (fun lvl _ ↦ hsm lvl) (fun lvl _ ↦ hnd lvl) (fun lvl _ ↦ hHom lvl)
    (fun lvl _ ↦ hScale lvl) (fun lvl _ ↦ hSub lvl)
    (fun r j s ↦ hmono𝓜 (le_cumMaxLevel lvlOf (Nat.le_of_lt_succ j.2)) (hmem j.1 s))
    hR' (fun r _ t L hlen ↦ hR_spec (cumMaxLevel lvlOf r) t L hlen)
    fun r c ε hc hε ↦ ?_
  exact classCatchWins_of_fin_one
    (fun _ ↦ hsm (cumMaxLevel lvlOf r))
    (fun _ ↦ hnd (cumMaxLevel lvlOf r))
    (fun _ ↦ hHom (cumMaxLevel lvlOf r))
    (fun _ ↦ hScale (cumMaxLevel lvlOf r))
    (fun _ ↦ hSub (cumMaxLevel lvlOf r))
    (fun _ a ha ↦ hwin (cumMaxLevel lvlOf r) a ha) (c : ℝ) (ε : ℝ)
    (by exact_mod_cast hc) (by exact_mod_cast hε)

private def decodeMuchParams (m : ℕ) : (ℕ × ℕ) × ℕ :=
  (((m / 2).unpair.1 + 1, (m / 2).unpair.2.unpair.1 % ((m / 2).unpair.1 + 1)),
    (m / 2).unpair.2.unpair.2)

private lemma primrec_decodeMuchParams : Primrec decodeMuchParams := by
  have hhalf : Primrec fun m : ℕ ↦ m / 2 := Primrec.nat_div.comp Primrec.id (Primrec.const 2)
  have hu₁ : Primrec fun m : ℕ ↦ (m / 2).unpair.1 := Primrec.fst.comp (Primrec.unpair.comp hhalf)
  have hu₂ : Primrec fun m : ℕ ↦ (m / 2).unpair.2.unpair :=
    Primrec.unpair.comp (Primrec.snd.comp (Primrec.unpair.comp hhalf))
  have hl' : Primrec fun m : ℕ ↦ (m / 2).unpair.1 + 1 := Primrec.succ.comp hu₁
  have hi' : Primrec fun m : ℕ ↦ (m / 2).unpair.2.unpair.1 % ((m / 2).unpair.1 + 1) :=
    Primrec.nat_mod.comp (Primrec.fst.comp hu₂) hl'
  have he' : Primrec fun m : ℕ ↦ (m / 2).unpair.2.unpair.2 := Primrec.snd.comp hu₂
  exact ((hl'.pair hi').pair he').of_eq fun _ ↦ rfl

/-- **Theorem 1.5 (`singth5`)**: there exists a non-Martin-Löf-random binary sequence `X : ℕ → Bool`
on which no kastergale or muchgale succeeds. -/
theorem exists_nonRandom_not_succeedsOn_kastergale_or_muchgale :
    ∃ X : ℕ → Bool, ¬ IsMartinLofRandom X ∧
      ∀ M : List Bool → ℝ, (IsKastergale M ∨ IsMuchgale M) → ¬ SucceedsOn M X := by
  obtain ⟨_, Rk, hRk, hRk_spec⟩ :=
    isUniformPi01ApproxClass_iff.mp isUniformPi01ApproxClass_kastergaleApproxClass
  obtain ⟨Rm, hRm, hRm_spec⟩ := exists_rePred_muchgaleApproxClass
  let g : ℕ → ℕ → List Bool → ℚ := fun m s σ ↦
    if m % 2 = 0 then kasterStageRat (m / 2).unpair.1 (m / 2).unpair.2 s σ
    else liStageRat ((m / 2).unpair.1 + 1)
      ((m / 2).unpair.2.unpair.1 % ((m / 2).unpair.1 + 1)) (m / 2).unpair.2.unpair.2 s σ
  have hm_even : Computable fun p : (ℕ × ℕ) × List Bool ↦ decide (p.1.1 % 2 = 0) :=
    (computablePred_eq
      ((Primrec.nat_mod.comp (Primrec.fst.comp Primrec.fst) (Primrec.const 2)).to_comp)
      (Computable.const 0)).decide
  have hhalf_u : Primrec fun m : ℕ ↦ (m / 2).unpair :=
    Primrec.unpair.comp (Primrec.nat_div.comp Primrec.id (Primrec.const 2))
  have hg_even : Computable fun p : (ℕ × ℕ) × List Bool ↦
      kasterStageRat (p.1.1 / 2).unpair.1 (p.1.1 / 2).unpair.2 p.1.2 p.2 :=
    (computable_kasterStageRat.comp
      ((hhalf_u.to_comp.comp (Computable.fst.comp Computable.fst)).pair
        ((Computable.snd.comp Computable.fst).pair Computable.snd))).of_eq fun _ ↦ rfl
  have hg_odd : Computable fun p : (ℕ × ℕ) × List Bool ↦
      liStageRat ((p.1.1 / 2).unpair.1 + 1)
        ((p.1.1 / 2).unpair.2.unpair.1 % ((p.1.1 / 2).unpair.1 + 1))
        (p.1.1 / 2).unpair.2.unpair.2 p.1.2 p.2 :=
    (computable_liStageRat.comp
      ((primrec_decodeMuchParams.to_comp.comp (Computable.fst.comp Computable.fst)).pair
        ((Computable.snd.comp Computable.fst).pair Computable.snd))).of_eq fun _ ↦ rfl
  have hg : Computable fun p : (ℕ × ℕ) × List Bool ↦ g p.1.1 p.1.2 p.2 := by
    refine (Computable.cond hm_even hg_even hg_odd).of_eq fun ⟨⟨m, s⟩, σ⟩ ↦ ?_
    by_cases hm : m % 2 = 0
    · simp only [g, hm, ↓reduceIte, decide_true, Bool.cond_true]
    · simp only [g, hm, ↓reduceIte, decide_false, Bool.cond_false]
  have hmono : ∀ (m : ℕ) (σ : List Bool), Monotone fun s ↦ g m s σ := fun m σ ↦ by
    by_cases hm : m % 2 = 0
    · simpa only [g, hm, ↓reduceIte] using
        monotone_kasterStageRat (m / 2).unpair.1 (m / 2).unpair.2 σ
    · simpa only [g, hm, ↓reduceIte] using monotone_liStageRat ((m / 2).unpair.1 + 1)
        ((m / 2).unpair.2.unpair.1 % ((m / 2).unpair.1 + 1)) (m / 2).unpair.2.unpair.2 σ
  have hnil : ∀ (m s : ℕ), g m s [] ≤ 1 := fun m s ↦ by
    by_cases hm : m % 2 = 0
    · simpa only [g, hm, ↓reduceIte] using
        kasterStageRat_nil_le_one (m / 2).unpair.1 (m / 2).unpair.2 s
    · simpa only [g, hm, ↓reduceIte] using liStageRat_nil_le_one ((m / 2).unpair.1 + 1)
        ((m / 2).unpair.2.unpair.1 % ((m / 2).unpair.1 + 1)) (m / 2).unpair.2.unpair.2 s
  let 𝓜 : ℕ → ℕ → Set (List (List Bool → ℝ)) := fun _ j ↦
    if j % 2 = 0 then kastergaleApproxClass else muchgaleApproxClass ((j / 2).unpair.1)
  have hsm : ∀ lvl j, IsSupermartingaleClass (𝓜 lvl j) := fun _ j ↦ by
    dsimp only [𝓜]; split_ifs
    · exact isSupermartingaleClass_kastergaleApproxClass
    · exact isSupermartingaleClass_muchgaleApproxClass _
  have hnd : ∀ lvl j, IsNondecreasingClass (𝓜 lvl j) := fun _ j ↦ by
    dsimp only [𝓜]; split_ifs
    · exact isNondecreasingClass_kastergaleApproxClass
    · exact isNondecreasingClass_muchgaleApproxClass _
  have hHom : ∀ lvl j, IsHomogeneousClass (𝓜 lvl j) := fun _ j ↦ by
    dsimp only [𝓜]; split_ifs
    · exact isHomogeneousClass_kastergaleApproxClass
    · exact isHomogeneousClass_muchgaleApproxClass _
  have hScale : ∀ lvl j, IsScaleClosedClass (𝓜 lvl j) := fun _ j ↦ by
    dsimp only [𝓜]; split_ifs
    · exact isScaleClosedClass_kastergaleApproxClass
    · exact isScaleClosedClass_muchgaleApproxClass _
  have hSub : ∀ lvl j, IsSubsequenceClosedClass (𝓜 lvl j) := fun _ j ↦ by
    dsimp only [𝓜]; split_ifs
    · exact isSubsequenceClosedClass_kastergaleApproxClass
    · exact isSubsequenceClosedClass_muchgaleApproxClass _
  have hmem : ∀ r (j : Fin (r + 1)) (s : ℕ),
      List.ofFn (fun i : Fin (s + 1) ↦ fun σ ↦ (g j.1 i.1 σ : ℝ)) ∈ 𝓜 0 j.1 := by
    intro r j s
    by_cases hj : j.1 % 2 = 0
    · simp only [g, 𝓜, hj, ↓reduceIte]
      exact list_ofFn_kasterStageRat_mem_kastergaleApproxClass _ _ s
    · simp only [g, 𝓜, hj, ↓reduceIte]
      exact mem_muchgaleApproxClass_iff.mpr
        ⟨(j.1 / 2).unpair.1 + 1, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩,
          list_ofFn_liStageRat_mem_muchgalePeriodClass (Nat.mod_lt _ (Nat.succ_pos _)) _ s⟩
  let Z := ℕ × ℕ × ℕ × RatBox (ℕ × List Bool)
  let R : Z → Prop := fun z ↦
    (z.2.1 % 2 = 0 ∧ Rk (z.2.2.1, z.2.2.2)) ∨
      (z.2.1 % 2 ≠ 0 ∧ Rm ((z.2.1 / 2).unpair.1, z.2.2.1, z.2.2.2))
  have hj_mod : ComputablePred fun z : Z ↦ z.2.1 % 2 = 0 :=
    computablePred_eq
      ((Primrec.nat_mod.comp (Primrec.fst.comp Primrec.snd) (Primrec.const 2)).to_comp)
      (Computable.const 0)
  have hRk' : REPred fun z : Z ↦ Rk (z.2.2.1, z.2.2.2) :=
    Partrec.comp hRk (Computable.snd.comp Computable.snd)
  have hRm' : REPred fun z : Z ↦ Rm ((z.2.1 / 2).unpair.1, z.2.2.1, z.2.2.2) := by
    have hj_lvl : Computable fun z : Z ↦ (z.2.1 / 2).unpair.1 :=
      (Primrec.fst.comp (hhalf_u.comp (Primrec.fst.comp Primrec.snd))).to_comp
    exact Partrec.comp hRm (hj_lvl.pair (Computable.snd.comp Computable.snd))
  have hR : REPred R :=
    rePred_or (rePred_and hj_mod.to_re hRk') (rePred_and hj_mod.not.to_re hRm')
  have hR_spec : ∀ (r : ℕ) (j : Fin (r + 1)) (t : ℕ) (L : List (List Bool → ℝ)),
      L.length = t + 1 →
      (L ∉ 𝓜 0 j.1 ↔
        ∃ B : RatBox (ℕ × List Bool), R (0, j.1, t, B) ∧ evalRatBox (approxAt L) B) := by
    intro r j t L hlen
    by_cases hj : j.1 % 2 = 0
    · simp only [𝓜, hj, ↓reduceIte]
      refine (hRk_spec t L hlen).trans ⟨fun ⟨B, hB, hev⟩ ↦ ⟨B, Or.inl ⟨hj, hB⟩, hev⟩, ?_⟩
      rintro ⟨B, ⟨_, hB⟩ | ⟨hne, _⟩, hev⟩
      · exact ⟨B, hB, hev⟩
      · exact absurd hj hne
    · simp only [𝓜, hj, ↓reduceIte]
      refine (hRm_spec (j.1 / 2).unpair.1 t L hlen).trans
        ⟨fun ⟨B, hB, hev⟩ ↦ ⟨B, Or.inr ⟨hj, hB⟩, hev⟩, ?_⟩
      rintro ⟨B, ⟨heq, _⟩ | ⟨_, hB⟩, hev⟩
      · exact absurd heq hj
      · exact ⟨B, hB, hev⟩
  have hwin : ∀ (r : ℕ) (c ε : ℚ), c < 1 → 0 < ε →
      ∃ n : ℕ, ClassCatchWins (fun j : Fin (r + 1) ↦ 𝓜 0 j.1) (c : ℝ) 1 n (ε : ℝ) := by
    intro r c ε hc hε
    refine classCatchWins_of_fin_one
      (fun j ↦ hsm 0 j.1) (fun j ↦ hnd 0 j.1) (fun j ↦ hHom 0 j.1)
      (fun j ↦ hScale 0 j.1) (fun j ↦ hSub 0 j.1) (fun j a ha ↦ ?_)
      (c : ℝ) (ε : ℝ) (by exact_mod_cast hc) (by exact_mod_cast hε)
    by_cases hj : j.1 % 2 = 0
    · simpa only [𝓜, hj, ↓reduceIte] using kastergale_varianceWins_one ha
    · simpa only [𝓜, hj, ↓reduceIte] using
        muchgaleApproxClass_varianceWins_one (j.1 / 2).unpair.1 ha
  obtain ⟨X, hX_not_mlr, hX_not_succ⟩ := exists_nonRandom_not_succeedsOn_of_stageRat
    (lvlOf := fun _ ↦ 0) (Computable.const 0) hg hmono hnil
    hsm hnd hHom hScale hSub hmem hR hR_spec hwin
  refine ⟨X, hX_not_mlr, fun M hM hsucc ↦ ?_⟩
  let q : ℚ := ((⌈M []⌉₊ + 1 : ℕ) : ℚ)
  have hq_pos : (0 : ℚ) < q := by dsimp only [q]; positivity
  have hq_inv_pos : (0 : ℚ) < q⁻¹ := inv_pos.mpr hq_pos
  have hq_inv_rpos : (0 : ℝ) < ((q⁻¹ : ℚ) : ℝ) := Rat.cast_pos.mpr hq_inv_pos
  let M' : List Bool → ℝ := fun σ ↦ ((q⁻¹ : ℚ) : ℝ) * M σ
  have hnil_M' : M' [] ≤ 1 := by
    dsimp only [M', q]
    rw [Rat.cast_inv, inv_mul_le_iff₀ (by positivity), mul_one]
    have hle1 : M [] ≤ ((⌈M []⌉₊ : ℕ) : ℝ) := Nat.le_ceil (M [])
    have hle2 : ((⌈M []⌉₊ : ℕ) : ℝ) ≤ ((⌈M []⌉₊ + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_succ _
    exact hle1.trans hle2
  rcases hM with hK | hMu
  · obtain ⟨e_d, e_p, he⟩ := exists_enumCEKastergale_eq_of_nil_le_one
      (isKastergale_rat_mul_of_pos hK hq_inv_pos) hnil_M'
    let m : ℕ := 2 * Nat.pair e_d e_p
    have hm_even : m % 2 = 0 := by omega
    have hm_div : m / 2 = Nat.pair e_d e_p := by omega
    have htend : ∀ σ : List Bool,
        Filter.Tendsto (fun s ↦ (g m s σ : ℝ)) Filter.atTop (nhds (M' σ)) := fun σ ↦ by
      simpa only [g, hm_even, hm_div, Nat.unpair_pair, ↓reduceIte, he σ] using
        tendsto_kasterStageRat e_d e_p σ
    exact hX_not_succ m M' htend (hsucc.mono_const_mul hq_inv_rpos fun _ ↦ le_rfl)
  · obtain ⟨hce, l, i, hil, hli⟩ := isMuchgale_iff.mp hMu
    obtain ⟨e, he⟩ := exists_enumCELIBetting_eq_of_nil_le_one
      (hce.rat_mul_of_pos hq_inv_pos) (hli.const_mul hq_inv_rpos.le) hnil_M'
    let m : ℕ := 2 * Nat.pair (l - 1) (Nat.pair i e) + 1
    have hm_odd : m % 2 ≠ 0 := by omega
    have hm_div : m / 2 = Nat.pair (l - 1) (Nat.pair i e) := by omega
    have hl_eq : l - 1 + 1 = l := Nat.sub_add_cancel hil.bot_lt
    have hi_mod : i % l = i := Nat.mod_eq_of_lt hil
    have htend : ∀ σ : List Bool,
        Filter.Tendsto (fun s ↦ (g m s σ : ℝ)) Filter.atTop (nhds (M' σ)) := fun σ ↦ by
      simpa only [g, hm_odd, hm_div, Nat.unpair_pair, hl_eq, hi_mod, ↓reduceIte, he σ] using
        tendsto_liStageRat l i e σ
    exact hX_not_succ m M' htend (hsucc.mono_const_mul hq_inv_rpos fun _ ↦ le_rfl)

end Papers.arxiv_2112_14416
