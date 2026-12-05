module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aniruddha Biswas, Palash Sarkar, "Influence
   of a Set of Variables on a Boolean Function", arXiv:2107.08676,
   https://arxiv.org/abs/2107.08676. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_08676.HypercubePaths
public import Papers.arxiv_2107_08676.SetInfluence

/-!
# Path Expansion Formula for $t$-Influence

Cut-path expansion of set-variable influence $\mathrm{inf}_f(T)$ and $t$-influence
$t\text{-}\mathrm{inf}(f)$, subset counting for $\alpha \le \chi_T$ among $t$-element
coordinate subsets, the path expansion identity of Theorem `\label{thm-path-expansion}`,
its $t = 1$ edge-expansion specializations via unit boundary cut-paths and
$E(\mathrm{supp}(f), \overline{\mathrm{supp}(f)})$, and concrete witnesses on
$\mathrm{Fin}\,2 \to \mathrm{ZMod}\,2$.

## Main declarations

- `Papers.arxiv_2107_08676.setInf_eq_one_sub_sum_cutPathCount`: intermediate cut-path expansion
  of `Papers.arxiv_2107_08676.setInf` stratified by Hamming weight.
- `Papers.arxiv_2107_08676.card_filter_powersetCard_coordLE_chiVec_of_le`,
  `Papers.arxiv_2107_08676.card_filter_powersetCard_coordLE_chiVec_of_lt`,
  `Papers.arxiv_2107_08676.card_filter_powersetCard_coordLE_chiVec`: exact counts of $t$-element
  coordinate subsets $T \subseteq \iota$ with $\alpha \le \chi_T$.
- `Papers.arxiv_2107_08676.tInf_eq_path_expansion`,
  `Papers.arxiv_2107_08676.tInf_eq_path_expansion_sum_univ`: path expansion theorem for
  $t\text{-}\mathrm{inf}(f)$ in filtered ($\mathrm{wt}_H(\alpha) \le t$) and full-cube
  ($\binom{|\iota| - \mathrm{wt}_H(\alpha)}{|\iota| - t}$) forms.
- `Papers.arxiv_2107_08676.tInf_one_eq_sum_cutPathCount_singleOne`,
  `Papers.arxiv_2107_08676.tInf_one_eq_edgeBoundary_card_div`,
  `Papers.arxiv_2107_08676.totalVarInf_eq_edgeBoundary_card_div`: $t = 1$ edge-expansion
  specializations for $1$-influence and total individual-variable influence.
- `Papers.arxiv_2107_08676.setInf_andTwoZMod_singleton_zero`,
  `Papers.arxiv_2107_08676.tInf_andTwoZMod_one_eq_half_edgeBoundary`,
  `Papers.arxiv_2107_08676.totalVarInf_andTwoZMod`,
  `Papers.arxiv_2107_08676.tInf_andTwoZMod_two_eq_three_fourths_path`: concrete witnesses on
  `andTwoZMod`.

## Source correspondence

- `output.tex`: Subsection `\label{subsec-path}`:
  - `\eqref{eqn-inf_T-n}`: `Papers.arxiv_2107_08676.setInf_eq_one_sub_sum_cutPathCount`.
  - Lines 792–793: `Papers.arxiv_2107_08676.card_filter_powersetCard_coordLE_chiVec_of_le`,
    `Papers.arxiv_2107_08676.card_filter_powersetCard_coordLE_chiVec_of_lt`,
    `Papers.arxiv_2107_08676.card_filter_powersetCard_coordLE_chiVec`.
  - Theorem `\label{thm-path-expansion}` (`\eqref{eqn-path-expansion}`):
    `Papers.arxiv_2107_08676.tInf_eq_path_expansion` and
    `Papers.arxiv_2107_08676.tInf_eq_path_expansion_sum_univ` (valid for all $t \le |\iota|$,
    generalizing $1 \le t \le |\iota|$ to include $t = 0$).
  - Lines 803–804: `Papers.arxiv_2107_08676.tInf_one_eq_sum_cutPathCount_singleOne`,
    `Papers.arxiv_2107_08676.tInf_one_eq_edgeBoundary_card_div`,
    `Papers.arxiv_2107_08676.totalVarInf_eq_edgeBoundary_card_div`.

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2107_08676

open BooleanFunction
open scoped BigOperators Papers.arxiv_2107_08676

private lemma zmod2_eq_zero_or_one : ∀ a : ZMod 2, a = 0 ∨ a = 1
  | ⟨0, _⟩ => Or.inl rfl
  | ⟨1, _⟩ => Or.inr rfl

section CoordHelpers

variable {ι : Type*}

private lemma singleOne_ne_zero (i : ι) : singleOne i ≠ 0 := by
  intro h
  have hi := congrFun h i
  rw [singleOne_apply_same] at hi
  exact one_ne_zero hi

private lemma singleOne_inj : Function.Injective (singleOne (ι := ι)) := by
  intro i j hij
  rw [singleOne_eq_chiVec_singleton, singleOne_eq_chiVec_singleton] at hij
  exact Finset.singleton_injective (chiVec_inj hij)

end CoordHelpers

section FiniteHelpers

variable {ι : Type*} [Fintype ι]

private lemma hammingNorm_le_card (α : ι → ZMod 2) : hammingNorm α ≤ Fintype.card ι := by
  rw [← card_zmodVecSupport_eq_hammingNorm]
  exact Finset.card_le_univ _

private lemma hammingNorm_le_of_coordLE_chiVec {α : ι → ZMod 2} {T : Finset ι}
    (h : coordLE α (chiVec T)) : hammingNorm α ≤ T.card := by
  rw [← card_zmodVecSupport_eq_hammingNorm]
  exact Finset.card_le_card (coordLE_chiVec_iff_subset.mp h)

private lemma cutPathCount_zero (f : (ι → ZMod 2) → ZMod 2) :
    cutPathCount f 0 = 0 := by
  rw [cutPathCount_eq_factorial_mul_card]
  have hfilt : (Finset.univ.filter fun u : ι → ZMod 2 ↦ f u = 1 ∧ f (u + 0) = 0) = ∅ := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
      add_zero]
    rintro ⟨h1, h0⟩
    rw [h1] at h0
    exact one_ne_zero h0
  rw [hfilt, Finset.card_empty, mul_zero]

private lemma hammingNorm_eq_one_iff_exists_singleOne {α : ι → ZMod 2} :
    hammingNorm α = 1 ↔ ∃ i : ι, α = singleOne i := by
  rw [← card_zmodVecSupport_eq_hammingNorm, Finset.card_eq_one]
  constructor
  · rintro ⟨i, hi⟩
    refine ⟨i, ?_⟩
    rw [← chiVec_zmodVecSupport α, hi, singleOne_eq_chiVec_singleton]
  · rintro ⟨i, rfl⟩
    refine ⟨i, ?_⟩
    rw [singleOne_eq_chiVec_singleton, zmodVecSupport_chiVec]

end FiniteHelpers

/-! ### Intermediate Set-Influence Cut-Path Expansion -/

section IntermediateIdentity

variable {ι : Type*} [Fintype ι]

/-- Intermediate cut-path expansion of set-variable influence stratified by Hamming weight:
$\mathrm{inf}_f(T) = 1 - 2^{-|T|} \sum_{k=0}^{|T|}
\sum_{\alpha \le \chi_T,\, \mathrm{wt}_H(\alpha) = k}
\left(1 - \frac{n_\alpha(f)}{k!\, 2^{|\iota| - 2}}\right)$. -/
theorem setInf_eq_one_sub_sum_cutPathCount (f : (ι → ZMod 2) → ZMod 2) (T : Finset ι) :
    setInf f T =
      1 - ((2 : ℝ) ^ T.card)⁻¹ *
        ∑ k ∈ Finset.range (T.card + 1),
          ∑ α ∈ Finset.univ.filter
              (fun α : ι → ZMod 2 ↦ coordLE α (chiVec T) ∧ hammingNorm α = k),
            (1 - (cutPathCount f α : ℝ) /
              ((Nat.factorial k : ℝ) * (2 : ℝ) ^ ((Fintype.card ι : ℤ) - 2))) := by
  rw [setInf_def]
  congr 2
  let s : Finset (ι → ZMod 2) :=
    Finset.univ.filter fun α : ι → ZMod 2 ↦ coordLE α (chiVec T)
  have hmaps : ∀ α ∈ s, hammingNorm α ∈ Finset.range (T.card + 1) := by
    intro α hα
    rw [Finset.mem_range, Nat.lt_succ_iff]
    exact hammingNorm_le_of_coordLE_chiVec (Finset.mem_filter.mp hα).2
  have hfib := Finset.sum_fiberwise_of_maps_to hmaps (zmodAutoCorr f)
  rw [← hfib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hfilt : s.filter (fun α : ι → ZMod 2 ↦ hammingNorm α = k) =
      Finset.univ.filter (fun α : ι → ZMod 2 ↦ coordLE α (chiVec T) ∧ hammingNorm α = k) := by
    ext α
    simp [s, Finset.mem_filter]
  rw [hfilt]
  refine Finset.sum_congr rfl fun α hα ↦ ?_
  have hk : hammingNorm α = k := (Finset.mem_filter.mp hα).2.2
  rw [zmodAutoCorr_eq_one_sub_cutPathCount_div, hk]

end IntermediateIdentity

/-! ### Subset Counting for `coordLE α (chiVec T)` -/

section SubsetCounting

variable {ι : Type*} [Fintype ι]

/-- Number of $t$-element coordinate subsets $T \subseteq \iota$ with $\alpha \le \chi_T$ when
$\mathrm{wt}_H(\alpha) \le t$, equal to
$\binom{|\iota| - \mathrm{wt}_H(\alpha)}{t - \mathrm{wt}_H(\alpha)}$. -/
theorem card_filter_powersetCard_coordLE_chiVec_of_le
    (α : ι → ZMod 2) {t : ℕ} (hα : hammingNorm α ≤ t) :
    (((Finset.univ : Finset ι).powersetCard t).filter
        fun T ↦ coordLE α (chiVec T)).card =
      Nat.choose (Fintype.card ι - hammingNorm α) (t - hammingNorm α) := by
  classical
  let S := zmodVecSupport α
  have hScard : S.card = hammingNorm α := card_zmodVecSupport_eq_hammingNorm α
  rw [← hScard, ← card_complFinset S, ← Finset.card_powersetCard]
  refine Finset.card_bij (fun T _ ↦ T \ S) ?_ ?_ ?_
  · intro T hT
    rw [Finset.mem_filter, Finset.mem_powersetCard] at hT
    have hST : S ⊆ T := coordLE_chiVec_iff_subset.mp hT.2
    rw [Finset.mem_powersetCard]
    refine ⟨?_, ?_⟩
    · intro i hi
      rw [Finset.mem_sdiff] at hi
      exact mem_complFinset.mpr hi.2
    · rw [Finset.card_sdiff_of_subset hST, hT.1.2]
  · intro T₁ hT₁ T₂ hT₂ heq
    have hST₁ : S ⊆ T₁ := coordLE_chiVec_iff_subset.mp (Finset.mem_filter.mp hT₁).2
    have hST₂ : S ⊆ T₂ := coordLE_chiVec_iff_subset.mp (Finset.mem_filter.mp hT₂).2
    rw [← Finset.sdiff_union_of_subset hST₁, ← Finset.sdiff_union_of_subset hST₂, heq]
  · intro U hU
    rw [Finset.mem_powersetCard] at hU
    have hdisj : Disjoint U S := subset_complFinset_iff_disjoint.mp hU.1
    refine ⟨U ∪ S, ?_, Finset.union_sdiff_cancel_right hdisj⟩
    rw [Finset.mem_filter, Finset.mem_powersetCard]
    refine ⟨⟨Finset.subset_univ _, ?_⟩, coordLE_chiVec_iff_subset.mpr Finset.subset_union_right⟩
    rw [Finset.card_union_of_disjoint hdisj, hU.2, hScard]
    exact Nat.sub_add_cancel hα

/-- When $t < \mathrm{wt}_H(\alpha)$, no $t$-element coordinate subset $T \subseteq \iota$
satisfies $\alpha \le \chi_T$. -/
theorem card_filter_powersetCard_coordLE_chiVec_of_lt
    (α : ι → ZMod 2) {t : ℕ} (hα : t < hammingNorm α) :
    (((Finset.univ : Finset ι).powersetCard t).filter
        fun T ↦ coordLE α (chiVec T)).card = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro T hT hle
  have hTcard : T.card = t := (Finset.mem_powersetCard.mp hT).2
  have hnorm := hammingNorm_le_of_coordLE_chiVec hle
  omega

/-- Uniform count of $t$-element coordinate subsets $T \subseteq \iota$ satisfying
$\alpha \le \chi_T$ for $t \le |\iota|$, equal to
$\binom{|\iota| - \mathrm{wt}_H(\alpha)}{|\iota| - t}$ for every
$\alpha : \iota \to \mathrm{ZMod}\,2$ (automatically vanishing when $\mathrm{wt}_H(\alpha) > t$). -/
theorem card_filter_powersetCard_coordLE_chiVec
    (α : ι → ZMod 2) {t : ℕ} (ht : t ≤ Fintype.card ι) :
    (((Finset.univ : Finset ι).powersetCard t).filter
        fun T ↦ coordLE α (chiVec T)).card =
      Nat.choose (Fintype.card ι - hammingNorm α) (Fintype.card ι - t) := by
  have hle_n := hammingNorm_le_card α
  rcases le_or_gt (hammingNorm α) t with hk | hk
  · rw [card_filter_powersetCard_coordLE_chiVec_of_le α hk]
    have hsub : t - hammingNorm α ≤ Fintype.card ι - hammingNorm α := by omega
    rw [← Nat.choose_symm hsub]
    congr 1
    omega
  · rw [card_filter_powersetCard_coordLE_chiVec_of_lt α hk, Nat.choose_eq_zero_of_lt (by omega)]

end SubsetCounting

/-! ### Path Expansion Theorem for $t$-Influence -/

section PathExpansionTheorem

variable {ι : Type*} [Fintype ι]

/-- Path expansion formula for $t$-influence (filtered form over $\mathrm{wt}_H(\alpha) \le t$,
valid for all $t \le |\iota|$):
$t\text{-}\mathrm{inf}(f) = 1 - \frac{1}{2^{|\iota| + t - 2} \binom{|\iota|}{t}}
\sum_{\mathrm{wt}_H(\alpha) \le t}
\binom{|\iota| - \mathrm{wt}_H(\alpha)}{t - \mathrm{wt}_H(\alpha)}
\left(2^{|\iota| - 2} - \frac{n_\alpha(f)}{\mathrm{wt}_H(\alpha)!}\right)$. -/
theorem tInf_eq_path_expansion (f : (ι → ZMod 2) → ZMod 2) {t : ℕ}
    (ht : t ≤ Fintype.card ι) :
    tInf f t =
      1 - ((2 : ℝ) ^ ((Fintype.card ι : ℤ) + (t : ℤ) - 2) *
          (Nat.choose (Fintype.card ι) t : ℝ))⁻¹ *
        ∑ α ∈ Finset.univ.filter (fun α : ι → ZMod 2 ↦ hammingNorm α ≤ t),
          (Nat.choose (Fintype.card ι - hammingNorm α) (t - hammingNorm α) : ℝ) *
            ((2 : ℝ) ^ ((Fintype.card ι : ℤ) - 2) -
              (cutPathCount f α : ℝ) / (Nat.factorial (hammingNorm α) : ℝ)) := by
  let g : (ι → ZMod 2) → ℝ := fun α ↦
    1 - (cutPathCount f α : ℝ) /
      ((Nat.factorial (hammingNorm α) : ℝ) * (2 : ℝ) ^ ((Fintype.card ι : ℤ) - 2))
  have hchoose_ne : (Nat.choose (Fintype.card ι) t : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (Nat.choose_pos ht))
  have h2n2_ne : (2 : ℝ) ^ ((Fintype.card ι : ℤ) - 2) ≠ 0 := by positivity
  have hset : ∀ T ∈ (Finset.univ : Finset ι).powersetCard t,
      setInf f T =
        1 - ((2 : ℝ) ^ t)⁻¹ *
          ∑ k ∈ Finset.range (t + 1),
            ∑ α ∈ Finset.univ.filter
                (fun α : ι → ZMod 2 ↦ coordLE α (chiVec T) ∧ hammingNorm α = k),
              g α := by
    intro T hT
    have hTcard : T.card = t := (Finset.mem_powersetCard.mp hT).2
    rw [setInf_eq_one_sub_sum_cutPathCount, hTcard]
    congr 2
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun α hα ↦ ?_
    have hk : hammingNorm α = k := (Finset.mem_filter.mp hα).2.2
    simp [g, hk]
  have hsum_set :
      (∑ T ∈ (Finset.univ : Finset ι).powersetCard t, setInf f T) =
        (Nat.choose (Fintype.card ι) t : ℝ) -
          ((2 : ℝ) ^ t)⁻¹ *
            ∑ k ∈ Finset.range (t + 1),
              ∑ T ∈ (Finset.univ : Finset ι).powersetCard t,
                ∑ α ∈ Finset.univ.filter
                    (fun α : ι → ZMod 2 ↦ coordLE α (chiVec T) ∧ hammingNorm α = k),
                  g α := by
    rw [Finset.sum_congr rfl hset, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_powersetCard, Finset.card_univ, nsmul_eq_mul, mul_one, ← Finset.mul_sum,
      Finset.sum_comm]
  have hswap :
      (∑ k ∈ Finset.range (t + 1),
          ∑ T ∈ (Finset.univ : Finset ι).powersetCard t,
            ∑ α ∈ Finset.univ.filter
                (fun α : ι → ZMod 2 ↦ coordLE α (chiVec T) ∧ hammingNorm α = k),
              g α) =
        ∑ α ∈ Finset.univ.filter (fun α : ι → ZMod 2 ↦ hammingNorm α ≤ t),
          (Nat.choose (Fintype.card ι - hammingNorm α) (t - hammingNorm α) : ℝ) * g α := by
    have hlevel : ∀ k ∈ Finset.range (t + 1),
        (∑ T ∈ (Finset.univ : Finset ι).powersetCard t,
            ∑ α ∈ Finset.univ.filter
                (fun α : ι → ZMod 2 ↦ coordLE α (chiVec T) ∧ hammingNorm α = k),
              g α) =
          ∑ α ∈ Finset.univ.filter (fun α : ι → ZMod 2 ↦ hammingNorm α = k),
            (Nat.choose (Fintype.card ι - hammingNorm α) (t - hammingNorm α) : ℝ) * g α := by
      intro k hk
      have hk_le : k ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hite : ∀ T : Finset ι,
          (∑ α ∈ Finset.univ.filter
              (fun α : ι → ZMod 2 ↦ coordLE α (chiVec T) ∧ hammingNorm α = k), g α) =
            ∑ α ∈ Finset.univ.filter (fun α : ι → ZMod 2 ↦ hammingNorm α = k),
              if coordLE α (chiVec T) then g α else 0 := by
        intro T
        rw [Finset.sum_filter, Finset.sum_filter]
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        by_cases h1 : coordLE α (chiVec T) <;> by_cases h2 : hammingNorm α = k <;> simp [h1, h2]
      simp_rw [hite]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun α hα ↦ ?_
      have hαk : hammingNorm α ≤ t := (Finset.mem_filter.mp hα).2.symm ▸ hk_le
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
        card_filter_powersetCard_coordLE_chiVec_of_le α hαk]
    rw [Finset.sum_congr rfl hlevel]
    let A := Finset.univ.filter (fun α : ι → ZMod 2 ↦ hammingNorm α ≤ t)
    have hmaps : ∀ α ∈ A, hammingNorm α ∈ Finset.range (t + 1) := fun α hα ↦
      Finset.mem_range.mpr (Nat.lt_succ_iff.mpr (Finset.mem_filter.mp hα).2)
    have hfib := Finset.sum_fiberwise_of_maps_to hmaps
      (fun α ↦ (Nat.choose (Fintype.card ι - hammingNorm α) (t - hammingNorm α) : ℝ) * g α)
    rw [← hfib]
    refine Finset.sum_congr rfl fun k hk ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
    have hk_le : k ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    ext α
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro rfl; exact ⟨hk_le, rfl⟩
    · rintro ⟨_, rfl⟩; rfl
  have hfactor : ∀ α : ι → ZMod 2,
      g α = ((2 : ℝ) ^ ((Fintype.card ι : ℤ) - 2))⁻¹ *
        ((2 : ℝ) ^ ((Fintype.card ι : ℤ) - 2) -
          (cutPathCount f α : ℝ) / (Nat.factorial (hammingNorm α) : ℝ)) := by
    intro α
    dsimp [g]
    field_simp [h2n2_ne]
  have hpow : (2 : ℝ) ^ ((Fintype.card ι : ℤ) + (t : ℤ) - 2) =
      (2 : ℝ) ^ t * (2 : ℝ) ^ ((Fintype.card ι : ℤ) - 2) := by
    have h2 : (2 : ℝ) ≠ 0 := by norm_num
    rw [← zpow_natCast (2 : ℝ) t, ← zpow_add₀ h2]
    exact congrArg ((2 : ℝ) ^ ·) (by ring)
  rw [tInf_def, hsum_set, hswap]
  simp_rw [hfactor, mul_left_comm _ ((2 : ℝ) ^ ((Fintype.card ι : ℤ) - 2))⁻¹, ← Finset.mul_sum]
  rw [sub_div, div_self hchoose_ne, div_eq_mul_inv, hpow, mul_inv_rev, mul_inv_rev]
  ring

/-- Path expansion formula for $t$-influence expressed as a full sum over
$\alpha : \iota \to \mathrm{ZMod}\,2$ using $\binom{|\iota| - \mathrm{wt}_H(\alpha)}{|\iota| - t}$,
which automatically vanishes for $\mathrm{wt}_H(\alpha) > t$. -/
theorem tInf_eq_path_expansion_sum_univ (f : (ι → ZMod 2) → ZMod 2) {t : ℕ}
    (ht : t ≤ Fintype.card ι) :
    tInf f t =
      1 - ((2 : ℝ) ^ ((Fintype.card ι : ℤ) + (t : ℤ) - 2) *
          (Nat.choose (Fintype.card ι) t : ℝ))⁻¹ *
        ∑ α : ι → ZMod 2,
          (Nat.choose (Fintype.card ι - hammingNorm α) (Fintype.card ι - t) : ℝ) *
            ((2 : ℝ) ^ ((Fintype.card ι : ℤ) - 2) -
              (cutPathCount f α : ℝ) / (Nat.factorial (hammingNorm α) : ℝ)) := by
  rw [tInf_eq_path_expansion f ht]
  congr 2
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (ι → ZMod 2))
    (fun α ↦ hammingNorm α ≤ t)]
  have hzero :
      (∑ α ∈ Finset.univ.filter (fun α : ι → ZMod 2 ↦ ¬ hammingNorm α ≤ t),
          (Nat.choose (Fintype.card ι - hammingNorm α) (Fintype.card ι - t) : ℝ) *
            ((2 : ℝ) ^ ((Fintype.card ι : ℤ) - 2) -
              (cutPathCount f α : ℝ) / (Nat.factorial (hammingNorm α) : ℝ))) = 0 := by
    refine Finset.sum_eq_zero fun α hα ↦ ?_
    have hgt : t < hammingNorm α := Nat.lt_of_not_le (Finset.mem_filter.mp hα).2
    have hle_n := hammingNorm_le_card α
    rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul]
  rw [hzero, add_zero]
  refine Finset.sum_congr rfl fun α hα ↦ ?_
  have hk : hammingNorm α ≤ t := (Finset.mem_filter.mp hα).2
  have hsub : t - hammingNorm α ≤ Fintype.card ι - hammingNorm α := by omega
  have hch : Nat.choose (Fintype.card ι - hammingNorm α) (t - hammingNorm α) =
      Nat.choose (Fintype.card ι - hammingNorm α) (Fintype.card ι - t) := by
    rw [← Nat.choose_symm hsub]
    congr 1
    omega
  rw [hch]

end PathExpansionTheorem

/-! ### `t = 1` Edge-Expansion Specializations -/

section EdgeExpansionSpecialization

variable {ι : Type*} [Fintype ι]

/-- $t = 1$ specialization of the path expansion formula: for $|\iota| > 0$,
$1\text{-}\mathrm{inf}(f) = \frac{1}{|\iota|\, 2^{|\iota| - 1}}
\sum_{i \in \iota} n_{\mathbf{e}_i}(f)$. -/
theorem tInf_one_eq_sum_cutPathCount_singleOne (f : (ι → ZMod 2) → ZMod 2)
    (hcard : 0 < Fintype.card ι) :
    tInf f 1 =
      (∑ i : ι, (cutPathCount f (singleOne i) : ℝ)) /
        ((Fintype.card ι : ℝ) * (2 : ℝ) ^ (Fintype.card ι - 1)) := by
  classical
  have hle : 1 ≤ Fintype.card ι := Nat.succ_le_of_lt hcard
  rw [tInf_eq_path_expansion f hle]
  have hfilt :
      Finset.univ.filter (fun α : ι → ZMod 2 ↦ hammingNorm α ≤ 1) =
        insert 0 (Finset.univ.image (singleOne (ι := ι))) := by
    ext α
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_image]
    constructor
    · intro hle1
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with h0 | h1
      · exact Or.inl (hammingNorm_eq_zero.mp h0)
      · exact Or.inr (let ⟨i, hi⟩ := hammingNorm_eq_one_iff_exists_singleOne.mp h1; ⟨i, hi.symm⟩)
    · rintro (rfl | ⟨i, rfl⟩)
      · simp
      · simp
  have hnotmem : (0 : ι → ZMod 2) ∉ Finset.univ.image (singleOne (ι := ι)) := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    rintro ⟨i, hi⟩
    exact singleOne_ne_zero i hi
  rw [hfilt, Finset.sum_insert hnotmem,
    Finset.sum_image (fun i _ j _ hij ↦ singleOne_inj hij)]
  have h0_term :
      (Nat.choose (Fintype.card ι - hammingNorm (0 : ι → ZMod 2))
          (1 - hammingNorm (0 : ι → ZMod 2)) : ℝ) *
          ((2 : ℝ) ^ ((Fintype.card ι : ℤ) - 2) -
            (cutPathCount f 0 : ℝ) / (Nat.factorial (hammingNorm (0 : ι → ZMod 2)) : ℝ)) =
        (Fintype.card ι : ℝ) * (2 : ℝ) ^ ((Fintype.card ι : ℤ) - 2) := by
    simp [cutPathCount_zero, Nat.choose_one_right]
  have h1_term : ∀ i : ι,
      (Nat.choose (Fintype.card ι - hammingNorm (singleOne i))
          (1 - hammingNorm (singleOne i)) : ℝ) *
          ((2 : ℝ) ^ ((Fintype.card ι : ℤ) - 2) -
            (cutPathCount f (singleOne i) : ℝ) /
              (Nat.factorial (hammingNorm (singleOne i)) : ℝ)) =
        (2 : ℝ) ^ ((Fintype.card ι : ℤ) - 2) - (cutPathCount f (singleOne i) : ℝ) := by
    intro i
    simp
  rw [h0_term]
  simp_rw [h1_term, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hzpow1 : (2 : ℝ) ^ ((Fintype.card ι : ℤ) + ((1 : ℕ) : ℤ) - 2) =
      (2 : ℝ) ^ (Fintype.card ι - 1) := by
    rw [← zpow_natCast (2 : ℝ) (Fintype.card ι - 1)]
    congr 1
    omega
  have hzpow2 : 2 * (2 : ℝ) ^ ((Fintype.card ι : ℤ) - 2) = (2 : ℝ) ^ (Fintype.card ι - 1) := by
    have h2 : (2 : ℝ) ≠ 0 := by norm_num
    calc (2 : ℝ) * (2 : ℝ) ^ ((Fintype.card ι : ℤ) - 2)
        = (2 : ℝ) ^ (1 : ℤ) * (2 : ℝ) ^ ((Fintype.card ι : ℤ) - 2) := by rw [zpow_one]
      _ = (2 : ℝ) ^ ((1 : ℤ) + ((Fintype.card ι : ℤ) - 2)) := (zpow_add₀ h2 _ _).symm
      _ = (2 : ℝ) ^ (((Fintype.card ι - 1 : ℕ) : ℤ)) := by congr 1; omega
      _ = (2 : ℝ) ^ (Fintype.card ι - 1) := zpow_natCast _ _
  have hn_ne : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hcard.ne'
  have hpow_ne : (2 : ℝ) ^ (Fintype.card ι - 1) ≠ 0 := by positivity
  rw [hzpow1, Nat.choose_one_right]
  have hcombine :
      (Fintype.card ι : ℝ) * (2 : ℝ) ^ ((Fintype.card ι : ℤ) - 2) +
          ((Fintype.card ι : ℝ) * (2 : ℝ) ^ ((Fintype.card ι : ℤ) - 2) -
            ∑ i : ι, (cutPathCount f (singleOne i) : ℝ)) =
        (Fintype.card ι : ℝ) * (2 : ℝ) ^ (Fintype.card ι - 1) -
          ∑ i : ι, (cutPathCount f (singleOne i) : ℝ) := by
    rw [← hzpow2]
    ring
  rw [hcombine]
  field_simp [hn_ne, hpow_ne]
  ring

/-- Edge-expansion formula for $1$-influence: for $|\iota| > 0$,
$1\text{-}\mathrm{inf}(f) =
\frac{|E(\mathrm{supp}(f), \overline{\mathrm{supp}(f)})|}{|\iota|\, 2^{|\iota| - 1}}$. -/
theorem tInf_one_eq_edgeBoundary_card_div (f : (ι → ZMod 2) → ZMod 2)
    (hcard : 0 < Fintype.card ι) :
    tInf f 1 =
      ((edgeBoundary (zmodFunSupport f)).card : ℝ) /
        ((Fintype.card ι : ℝ) * (2 : ℝ) ^ (Fintype.card ι - 1)) := by
  rw [tInf_one_eq_sum_cutPathCount_singleOne f hcard,
    ← sum_cutPathCount_singleOne_eq_edgeBoundary_card f, Nat.cast_sum]

/-- Edge-expansion property of total individual-variable influence:
$\mathrm{inf}(f) =
\frac{|E(\mathrm{supp}(f), \overline{\mathrm{supp}(f)})|}{2^{|\iota| - 1}}$. -/
theorem totalVarInf_eq_edgeBoundary_card_div (f : (ι → ZMod 2) → ZMod 2) :
    totalVarInf f =
      ((edgeBoundary (zmodFunSupport f)).card : ℝ) / (2 : ℝ) ^ (Fintype.card ι - 1) := by
  by_cases hcard : 0 < Fintype.card ι
  · have h1 := tInf_one_eq_totalVarInf_div_card f
    rw [tInf_one_eq_edgeBoundary_card_div f hcard] at h1
    have hn_ne : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hcard.ne'
    have hpow_ne : (2 : ℝ) ^ (Fintype.card ι - 1) ≠ 0 := by positivity
    field_simp [hn_ne, hpow_ne] at h1 ⊢
    exact h1.symm
  · have h0 : Fintype.card ι = 0 := Nat.eq_zero_of_not_pos hcard
    have huniv : (Finset.univ : Finset ι) = ∅ :=
      Finset.card_eq_zero.mp (Finset.card_univ.trans h0)
    have htot : totalVarInf f = 0 := by
      rw [totalVarInf_def, huniv, Finset.sum_empty]
    have hedge : (edgeBoundary (zmodFunSupport f)).card = 0 := by
      rw [← sum_cutPathCount_singleOne_eq_edgeBoundary_card, huniv, Finset.sum_empty]
    rw [htot, hedge, Nat.cast_zero, zero_div]

end EdgeExpansionSpecialization

/-! ### Concrete Witnesses on `Fin 2 → ZMod 2` -/

section Witnesses

private lemma cutPathCount_andTwoZMod_singleOne_one :
    cutPathCount andTwoZMod (singleOne (1 : Fin 2)) = 1 := by
  have hsum := sum_cutPathCount_singleOne_eq_edgeBoundary_card andTwoZMod
  rw [Fin.sum_univ_two, cutPathCount_andTwoZMod_singleOne_zero,
    card_edgeBoundary_zmodFunSupport_andTwoZMod] at hsum
  omega

/-- Concrete singleton set-influence witness on $\mathrm{Fin}\,2 \to \mathrm{ZMod}\,2$ via
cut-path expansion: $\mathrm{inf}_{\mathrm{andTwoZMod}}(\{0\}) = 1 / 2$. -/
theorem setInf_andTwoZMod_singleton_zero :
    setInf andTwoZMod {0} = 1 / 2 := by
  rw [setInf_eq_one_sub_sum_cutPathCount,
    Subsingleton.elim (instFintypeZModCube (κ := Fin 2)) Pi.instFintype]
  have hf0 :
      Finset.univ.filter (fun α : Fin 2 → ZMod 2 ↦
          coordLE α (chiVec ({0} : Finset (Fin 2))) ∧ hammingNorm α = 0) = {0} := by
    ext α
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      hammingNorm_eq_zero]
    exact ⟨fun ⟨_, h0⟩ ↦ h0, fun h0 ↦ ⟨h0.symm ▸ zero_coordLE _, h0⟩⟩
  have hf1 :
      Finset.univ.filter (fun α : Fin 2 → ZMod 2 ↦
          coordLE α (chiVec ({0} : Finset (Fin 2))) ∧ hammingNorm α = 1) = {singleOne 0} := by
    ext α
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨hle, hnorm⟩
      obtain ⟨i, rfl⟩ := hammingNorm_eq_one_iff_exists_singleOne.mp hnorm
      fin_cases i
      · rfl
      · have h1 := (coordLE_chiVec_iff_forall_notMem.mp hle) 1 (by decide)
        simp at h1
    · rintro rfl
      refine ⟨?_, hammingNorm_singleOne 0⟩
      rw [singleOne_eq_chiVec_singleton]
      exact coordLE_refl _
  rw [Finset.card_singleton, Finset.sum_range_succ, Finset.sum_range_one, hf0, hf1,
    Finset.sum_singleton, Finset.sum_singleton, Fintype.card_fin, cutPathCount_zero,
    cutPathCount_andTwoZMod_singleOne_zero]
  norm_num

/-- Concrete $t = 1$ edge-expansion witness on $\mathrm{Fin}\,2 \to \mathrm{ZMod}\,2$:
$1\text{-}\mathrm{inf}(\mathrm{andTwoZMod}) = 1 / 2$. -/
theorem tInf_andTwoZMod_one_eq_half_edgeBoundary : tInf andTwoZMod 1 = 1 / 2 := by
  rw [tInf_one_eq_edgeBoundary_card_div andTwoZMod (by decide),
    card_edgeBoundary_zmodFunSupport_andTwoZMod, Fintype.card_fin]
  norm_num

/-- Concrete total-influence edge-expansion witness on $\mathrm{Fin}\,2 \to \mathrm{ZMod}\,2$:
$\mathrm{inf}(\mathrm{andTwoZMod}) = 1$. -/
theorem totalVarInf_andTwoZMod : totalVarInf andTwoZMod = 1 := by
  rw [totalVarInf_eq_edgeBoundary_card_div, card_edgeBoundary_zmodFunSupport_andTwoZMod,
    Fintype.card_fin]
  norm_num

/-- Concrete $t = 2$ path-expansion witness on $\mathrm{Fin}\,2 \to \mathrm{ZMod}\,2$:
$2\text{-}\mathrm{inf}(\mathrm{andTwoZMod}) = 3 / 4$. -/
theorem tInf_andTwoZMod_two_eq_three_fourths_path : tInf andTwoZMod 2 = 3 / 4 := by
  rw [tInf_eq_path_expansion andTwoZMod (by decide),
    Subsingleton.elim (instFintypeZModCube (κ := Fin 2)) Pi.instFintype]
  have hfilt :
      Finset.univ.filter (fun α : Fin 2 → ZMod 2 ↦ hammingNorm α ≤ 2) = Finset.univ := by
    ext α
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    simpa [Fintype.card_fin] using hammingNorm_le_card α
  have huniv :
      (Finset.univ : Finset (Fin 2 → ZMod 2)) =
        {0, singleOne 0, singleOne 1, (1 : Fin 2 → ZMod 2)} := by
    ext α
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    rcases zmod2_eq_zero_or_one (α 0) with h0 | h0 <;>
      rcases zmod2_eq_zero_or_one (α 1) with h1 | h1
    · exact Or.inl (funext fun i ↦ by fin_cases i <;> [exact h0; exact h1])
    · refine Or.inr (Or.inr (Or.inl (funext fun i ↦ ?_)))
      fin_cases i <;> simp [h0, h1]
    · refine Or.inr (Or.inl (funext fun i ↦ ?_))
      fin_cases i <;> simp [h0, h1]
    · refine Or.inr (Or.inr (Or.inr (funext fun i ↦ ?_)))
      fin_cases i <;> [exact h0; exact h1]
  have hne01 : (0 : Fin 2 → ZMod 2) ≠ singleOne 0 := (singleOne_ne_zero 0).symm
  have hne02 : (0 : Fin 2 → ZMod 2) ≠ singleOne 1 := (singleOne_ne_zero 1).symm
  have hne03 : (0 : Fin 2 → ZMod 2) ≠ (1 : Fin 2 → ZMod 2) := by
    intro h
    exact zero_ne_one (congrFun h 0)
  have hne12 : singleOne (0 : Fin 2) ≠ singleOne 1 := by
    intro h
    exact absurd (singleOne_inj h) (by decide)
  have hne13 : singleOne (0 : Fin 2) ≠ (1 : Fin 2 → ZMod 2) := by
    intro h
    have := congrFun h 1
    simp at this
  have hne23 : singleOne (1 : Fin 2) ≠ (1 : Fin 2 → ZMod 2) := by
    intro h
    have := congrFun h 0
    simp at this
  have hnorm1 : hammingNorm (1 : Fin 2 → ZMod 2) = 2 := by
    rw [← chiVec_univ, hammingNorm_chiVec, Finset.card_univ, Fintype.card_fin]
  rw [hfilt, huniv,
    Finset.sum_insert (by simp [hne01, hne02, hne03]),
    Finset.sum_insert (by simp [hne12, hne13]),
    Finset.sum_insert (by simp [hne23]),
    Finset.sum_singleton]
  simp only [Fintype.card_fin, hammingNorm_zero, hammingNorm_singleOne, hnorm1,
    cutPathCount_zero, cutPathCount_andTwoZMod_singleOne_zero,
    cutPathCount_andTwoZMod_singleOne_one, cutPathCount_andTwoZMod_one]
  norm_num

end Witnesses

end Papers.arxiv_2107_08676
