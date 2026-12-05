module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giovanni Curi, "Constructive Strong
   Regularity and the extension property of a compactification", arXiv:2105.07457 (Ann. Pure
   Appl. Logic, 2023, DOI: https://doi.org/10.1016/j.apal.2022.103154),
   https://arxiv.org/abs/2105.07457. Original paper copyright (c) 2021-2023 Giovanni Curi,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original author is implied. See README.md. -/

public import PaperLib.Topology.Compactification.Poset
public import Papers.arxiv_2105_07457.CZF
public import Papers.arxiv_2105_07457.Compactification

/-!
# Intended-Domain Witnesses and Classical Regularity Bridges

Classical/Dependent-Choice regularity bridges, topological-to-frame compactification bridges,
concrete non-compact non-Boolean compactification witnesses on `TopologicalSpace.Opens ℝ`, and a
concrete `ZFSet` witness for the coinductive largest interpolative subrelation from Giovanni Curi,
*Constructive Strong Regularity and the extension property of a compactification*
(`arXiv:2105.07457`).

## Main declarations

- **Part 1 (Classical / Dependent Choice bridges, lines 346, 366, 845)**:
  `Papers.arxiv_2105_07457.Order.IsCompletelyRegularOnBasis.isStronglyRegular`,
  `Papers.arxiv_2105_07457.Order.StrongRatherBelow.reallyInside`,
  `Papers.arxiv_2105_07457.Order.strongRatherBelow_iff_reallyInside`,
  `Papers.arxiv_2105_07457.Order.isStronglyRegular_iff_isCompletelyRegularOnBasis`,
  `Papers.arxiv_2105_07457.Order.isCompletelyRegularOnBasis_of_isCompact_of_isRegular`.
- **Part 2 (Topological-to-frame compactification bridge)**:
  `Papers.arxiv_2105_07457.TopologicalSpace.HausdorffCompactification.toFrameCompactification`
  (with definitional codomain equation),
`Papers.arxiv_2105_07457.TopologicalSpace.HausdorffCompactification.toFrameCompactification_hom`,
`Papers.arxiv_2105_07457.TopologicalSpace.HausdorffCompactification.toFrameCompactification_mono`.
- **Part 3 (Concrete non-compact, non-Boolean witnesses on `TopologicalSpace.Opens ℝ`)**:
  `Papers.arxiv_2105_07457.Order.opens_real_noncompact_and_nonboolean`,
  `Papers.arxiv_2105_07457.Order.opens_real_isStronglyRegularBasis`,
  `Papers.arxiv_2105_07457.Order.onePointRealFrameCompactification`,
  `Papers.arxiv_2105_07457.Order.freudenthalRealFrameCompactification`,
  `Papers.arxiv_2105_07457.Order.onePointReal_lt_freudenthalReal_frameCompactification`,
  `Papers.arxiv_2105_07457.Order.extendable_onePointReal_ssubset_freudenthalReal`,
  `Papers.arxiv_2105_07457.Order.gammaExt_opens_real_witness`.
- **Part 4 (Concrete `ZFSet` witness for `\label{largestinterpolativesubrelation}`)**:
  `Papers.arxiv_2105_07457.SetTheory.zfset_largestInterpolative_witness`.

## Source correspondence

- `main.tex` (`arXiv:2105.07457`):
  - Section 3 (lines 346, 366) & Section 5 (line 845):
    `Papers.arxiv_2105_07457.Order.IsCompletelyRegularOnBasis.isStronglyRegular`,
    `Papers.arxiv_2105_07457.Order.StrongRatherBelow.reallyInside`,
    `Papers.arxiv_2105_07457.Order.strongRatherBelow_iff_reallyInside`,
    `Papers.arxiv_2105_07457.Order.isStronglyRegular_iff_isCompletelyRegularOnBasis`,
    `Papers.arxiv_2105_07457.Order.isCompletelyRegularOnBasis_of_isCompact_of_isRegular`.
  - Section 4 (lines 473--833):
`Papers.arxiv_2105_07457.TopologicalSpace.HausdorffCompactification.toFrameCompactification`,
`Papers.arxiv_2105_07457.TopologicalSpace.HausdorffCompactification.toFrameCompactification_mono`,
    `Papers.arxiv_2105_07457.Order.opens_real_noncompact_and_nonboolean`,
    `Papers.arxiv_2105_07457.Order.opens_real_isStronglyRegularBasis`,
    `Papers.arxiv_2105_07457.Order.onePointRealFrameCompactification`,
    `Papers.arxiv_2105_07457.Order.freudenthalRealFrameCompactification`,
    `Papers.arxiv_2105_07457.Order.onePointReal_lt_freudenthalReal_frameCompactification`,
    `Papers.arxiv_2105_07457.Order.extendable_onePointReal_ssubset_freudenthalReal`,
    `Papers.arxiv_2105_07457.Order.gammaExt_opens_real_witness`.
  - Section 1 (`\label{largestinterpolativesubrelation}`, lines 214--220):
    `Papers.arxiv_2105_07457.SetTheory.zfset_largestInterpolative_witness`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2105_07457

open _root_.FormalTopology _root_.Order _root_.SetTheory

/-! ### Part 1: Classical / Dependent Choice Bridge (`main.tex` lines 346, 366, 845) -/

namespace Order

section ClassicalBridge

variable {L : Type*} [Order.Frame L]

private lemma reallyInside_le_strongRatherBelow {y x : L}
    (h : ReallyInside (Set.univ : Set L) y x) : StrongRatherBelow L y x := by
  refine le_strongRatherBelow (Y := ReallyInside (Set.univ : Set L)) ?_ ?_ y x h
  · intro _ _ hr
    exact hr.ratherBelow
  · rw [isInterpolative_iff]
    intro _ _ hr
    obtain ⟨z, _, hyz, hzx⟩ := hr.interpolates
    exact ⟨z, hyz, hzx⟩

/-- Any completely regular basis presentation (`IsCompletelyRegularOnBasis B`) is constructively
strongly regular (`IsStronglyRegular B`), taking `si = ri` via `ReallyInside.ratherBelow`,
`ReallyInside.interpolates`, and `le_strongRatherBelow`. -/
theorem IsCompletelyRegularOnBasis.isStronglyRegular {B : Set L}
    (hcr : IsCompletelyRegularOnBasis B) : IsStronglyRegular B := by
  obtain ⟨ri, hri_sup, hri_scale⟩ := hcr
  refine ⟨ri, hri_sup, fun a b hb ↦ ?_⟩
  exact reallyInside_le_strongRatherBelow (hri_scale a b hb)

section DyadicRefinement

private noncomputable def interpMid (a b : L) : L := by
  classical
  exact if h : StrongRatherBelow L a b then
    (isInterpolative_strongRatherBelow a b h).choose
  else a

private noncomputable def refineList : List L → List L
  | [] => []
  | [a] => [a]
  | a :: b :: t => a :: interpMid a b :: refineList (b :: t)

private lemma refineList_head_eq (a : L) (t : List L) :
    ∃ rest : List L, refineList (a :: t) = a :: rest := by
  cases t with
  | nil => exact ⟨[], rfl⟩
  | cons b t' => exact ⟨_, rfl⟩

private lemma refineList_length (l : List L) (hl : 1 ≤ l.length) :
    (refineList l).length = 2 * l.length - 1 := by
  match l with
  | [] => simp at hl
  | [_] => simp [refineList]
  | _ :: b :: t =>
    have ih := refineList_length (b :: t) (by simp)
    simp only [refineList, List.length_cons] at ih ⊢
    omega

private lemma refineList_getElem_two_mul :
    ∀ (l : List L) (i : ℕ) (hi : i < l.length) (h2 : 2 * i < (refineList l).length),
      (refineList l)[2 * i] = l[i]
  | [_], 0, _, _ => rfl
  | _ :: _ :: _, 0, _, _ => rfl
  | _ :: b :: t, i + 1, hi, h2 => by
    have hlt_sub : i < (b :: t).length := Nat.lt_of_succ_lt_succ hi
    have hlen := refineList_length (b :: t) (Nat.lt_of_le_of_lt (Nat.zero_le _) hlt_sub)
    have h2sub : 2 * i < (refineList (b :: t)).length := by omega
    have ih := refineList_getElem_two_mul (b :: t) i hlt_sub h2sub
    simpa only [refineList, Nat.mul_succ, List.getElem_cons_succ] using ih

private lemma refineList_adj_strongRatherBelow :
    ∀ (l : List L),
      (∀ (i : ℕ) (hi : i + 1 < l.length), StrongRatherBelow L l[i] l[i + 1]) →
      ∀ (i : ℕ) (hi : i + 1 < (refineList l).length),
        StrongRatherBelow L (refineList l)[i] (refineList l)[i + 1]
  | [], _, i, hi => by simp [refineList] at hi
  | [_], _, i, hi => by simp [refineList] at hi
  | a :: b :: t, hchain, i, hi => by
    classical
    have hab : StrongRatherBelow L a b := hchain 0 (by simp)
    have htail : ∀ (j : ℕ) (hj : j + 1 < (b :: t).length),
        StrongRatherBelow L (b :: t)[j] (b :: t)[j + 1] :=
      fun j hj ↦ hchain (j + 1) (Nat.succ_lt_succ hj)
    have ihtail := refineList_adj_strongRatherBelow (b :: t) htail
    obtain ⟨rest, hrest⟩ := refineList_head_eq b t
    have hz := (isInterpolative_strongRatherBelow a b hab).choose_spec
    have hmid : interpMid a b = (isInterpolative_strongRatherBelow a b hab).choose := by
      simp only [interpMid, hab, ↓reduceDIte]
    have href : refineList (a :: b :: t) = a :: interpMid a b :: b :: rest := by
      simp [refineList, hrest]
    have h1 : ∀ (j : ℕ) (hj : j + 1 < (b :: rest).length),
        StrongRatherBelow L (b :: rest)[j] (b :: rest)[j + 1] := by
      simpa only [hrest] using ihtail
    rcases i with _ | _ | k
    · simpa only [href, hmid, List.getElem_cons_zero, List.getElem_cons_succ] using hz.1
    · simpa only [href, hmid, List.getElem_cons_zero, List.getElem_cons_succ] using hz.2
    · have hk : k + 1 < (b :: rest).length := by
        rw [href] at hi
        exact Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hi)
      simpa only [href, List.getElem_cons_succ] using h1 k hk

private noncomputable def dyadicChain (y x : L) (n : ℕ) : List L :=
  (refineList (L := L)^[n]) [y, x]

private lemma dyadicChain_length (y x : L) (n : ℕ) :
    (dyadicChain y x n).length = 2 ^ n + 1 := by
  induction n with
  | zero => simp [dyadicChain]
  | succ n ih =>
    rw [dyadicChain, Function.iterate_succ_apply']
    change (refineList (dyadicChain y x n)).length = 2 ^ (n + 1) + 1
    rw [refineList_length _ (by rw [ih]; exact Nat.le_add_left 1 _), ih, Nat.pow_succ]
    omega

private lemma dyadicChain_lt_length (y x : L) {n k : ℕ} (hk : k ≤ 2 ^ n) :
    k < (dyadicChain y x n).length := by
  rw [dyadicChain_length]
  omega

private lemma dyadicChain_step (y x : L) (n k : ℕ) (hk : k ≤ 2 ^ n) :
    (dyadicChain y x (n + 1))[2 * k]'(dyadicChain_lt_length y x (by rw [Nat.pow_succ]; omega)) =
      (dyadicChain y x n)[k]'(dyadicChain_lt_length y x hk) := by
  have hiter : dyadicChain y x (n + 1) = refineList (dyadicChain y x n) := by
    rw [dyadicChain, Function.iterate_succ_apply']
    rfl
  simp only [hiter]
  exact refineList_getElem_two_mul (dyadicChain y x n) k (dyadicChain_lt_length y x hk) _

private lemma dyadicChain_shift (y x : L) (d n k : ℕ) (hk : k ≤ 2 ^ n) :
    (dyadicChain y x (n + d))[k * 2 ^ d]'(dyadicChain_lt_length y x
        (by rw [Nat.pow_add]; exact Nat.mul_le_mul_right _ hk)) =
      (dyadicChain y x n)[k]'(dyadicChain_lt_length y x hk) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hmul : k * 2 ^ (d + 1) = 2 * (k * 2 ^ d) := by rw [Nat.pow_succ]; ring
    have hk_pow : k * 2 ^ d ≤ 2 ^ (n + d) := by
      rw [Nat.pow_add]
      exact Nat.mul_le_mul_right _ hk
    have hstep := dyadicChain_step y x (n + d) (k * 2 ^ d) hk_pow
    refine Eq.trans ?_ (Eq.trans hstep ih)
    congr 1

private lemma dyadicChain_zero (y x : L) (n : ℕ) :
    (dyadicChain y x n)[0]'(dyadicChain_lt_length y x (Nat.zero_le _)) = y := by
  simpa [dyadicChain] using dyadicChain_shift y x n 0 0 (by simp)

private lemma dyadicChain_top (y x : L) (n : ℕ) :
    (dyadicChain y x n)[2 ^ n]'(dyadicChain_lt_length y x le_rfl) = x := by
  simpa [dyadicChain] using dyadicChain_shift y x n 0 1 (by simp)

private lemma dyadicChain_adj (y x : L) (hyx : StrongRatherBelow L y x) (n : ℕ) :
    ∀ (i : ℕ) (hi : i + 1 < (dyadicChain y x n).length),
      StrongRatherBelow L (dyadicChain y x n)[i] (dyadicChain y x n)[i + 1] := by
  induction n with
  | zero =>
    intro i hi
    have hi0 : i = 0 := by simp [dyadicChain] at hi; omega
    subst hi0
    simpa [dyadicChain] using hyx
  | succ n ih =>
    intro i hi
    have hiter : dyadicChain y x (n + 1) = refineList (dyadicChain y x n) := by
      rw [dyadicChain, Function.iterate_succ_apply']
      rfl
    simp only [hiter] at hi ⊢
    exact refineList_adj_strongRatherBelow (dyadicChain y x n) ih i hi

private lemma dyadicChain_ratherBelow_of_lt {y x : L} (hyx : StrongRatherBelow L y x) (n : ℕ)
    {i j : ℕ} (hij : i < j) (hj : j ≤ 2 ^ n) :
    RatherBelow ((dyadicChain y x n)[i]'(dyadicChain_lt_length y x (hij.le.trans hj)))
      ((dyadicChain y x n)[j]'(dyadicChain_lt_length y x hj)) := by
  induction j with
  | zero => exact absurd hij (Nat.not_lt_zero i)
  | succ j ih =>
    have hj_len : j + 1 < (dyadicChain y x n).length := dyadicChain_lt_length y x hj
    have hadj : RatherBelow ((dyadicChain y x n)[j]'(Nat.lt_of_succ_lt hj_len))
        ((dyadicChain y x n)[j + 1]'hj_len) :=
      (dyadicChain_adj y x hyx n j hj_len).ratherBelow
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hij) with hlt | rfl
    · have hj_le : j ≤ 2 ^ n := Nat.le_of_succ_le hj
      exact hadj.mono (ih hlt hj_le).le le_rfl
    · exact hadj

private lemma dyadicChain_ratherBelow_of_rat_lt {y x : L} (hyx : StrongRatherBelow L y x)
    {n₁ k₁ n₂ k₂ : ℕ} (hk₁ : k₁ ≤ 2 ^ n₁) (hk₂ : k₂ ≤ 2 ^ n₂)
    (hlt : (k₁ : ℚ) / (2 : ℚ) ^ n₁ < (k₂ : ℚ) / (2 : ℚ) ^ n₂) :
    RatherBelow ((dyadicChain y x n₁)[k₁]'(dyadicChain_lt_length y x hk₁))
      ((dyadicChain y x n₂)[k₂]'(dyadicChain_lt_length y x hk₂)) := by
  let N := max n₁ n₂
  have hn₁ : n₁ ≤ N := le_max_left n₁ n₂
  have hn₂ : n₂ ≤ N := le_max_right n₁ n₂
  let j₁ := k₁ * 2 ^ (N - n₁)
  let j₂ := k₂ * 2 ^ (N - n₂)
  have hj₁ : j₁ ≤ 2 ^ N := by
    have : n₁ + (N - n₁) = N := Nat.add_sub_of_le hn₁
    rw [← this, Nat.pow_add]
    exact Nat.mul_le_mul_right _ hk₁
  have hj₂ : j₂ ≤ 2 ^ N := by
    have : n₂ + (N - n₂) = N := Nat.add_sub_of_le hn₂
    rw [← this, Nat.pow_add]
    exact Nat.mul_le_mul_right _ hk₂
  have hj_lt : j₁ < j₂ := by
    have hpow₁ : ((2 : ℚ) ^ N) = (2 : ℚ) ^ n₁ * (2 : ℚ) ^ (N - n₁) := by
      rw [← pow_add, Nat.add_sub_of_le hn₁]
    have hpow₂ : ((2 : ℚ) ^ N) = (2 : ℚ) ^ n₂ * (2 : ℚ) ^ (N - n₂) := by
      rw [← pow_add, Nat.add_sub_of_le hn₂]
    have h1 : (k₁ : ℚ) / (2 : ℚ) ^ n₁ = (j₁ : ℚ) / (2 : ℚ) ^ N := by
      rw [hpow₁]
      push_cast [j₁]
      field_simp
    have h2 : (k₂ : ℚ) / (2 : ℚ) ^ n₂ = (j₂ : ℚ) / (2 : ℚ) ^ N := by
      rw [hpow₂]
      push_cast [j₂]
      field_simp
    rw [h1, h2] at hlt
    exact Nat.cast_lt.mp ((div_lt_div_iff_of_pos_right (by positivity)).mp hlt)
  have hs₁ := dyadicChain_shift y x (N - n₁) n₁ k₁ hk₁
  have hs₂ := dyadicChain_shift y x (N - n₂) n₂ k₂ hk₂
  simp only [Nat.add_sub_of_le hn₁] at hs₁
  simp only [Nat.add_sub_of_le hn₂] at hs₂
  rw [← hs₁, ← hs₂]
  exact dyadicChain_ratherBelow_of_lt hyx N hj_lt hj₂

private lemma dyadicChain_le_of_rat_le {y x : L} (hyx : StrongRatherBelow L y x)
    {n₁ k₁ n₂ k₂ : ℕ} (hk₁ : k₁ ≤ 2 ^ n₁) (hk₂ : k₂ ≤ 2 ^ n₂)
    (hle : (k₁ : ℚ) / (2 : ℚ) ^ n₁ ≤ (k₂ : ℚ) / (2 : ℚ) ^ n₂) :
    (dyadicChain y x n₁)[k₁]'(dyadicChain_lt_length y x hk₁) ≤
      (dyadicChain y x n₂)[k₂]'(dyadicChain_lt_length y x hk₂) := by
  rcases hle.lt_or_eq with hlt | heq
  · exact (dyadicChain_ratherBelow_of_rat_lt hyx hk₁ hk₂ hlt).le
  · let N := max n₁ n₂
    have hn₁ : n₁ ≤ N := le_max_left n₁ n₂
    have hn₂ : n₂ ≤ N := le_max_right n₁ n₂
    let j₁ := k₁ * 2 ^ (N - n₁)
    let j₂ := k₂ * 2 ^ (N - n₂)
    have hpow₁ : ((2 : ℚ) ^ N) = (2 : ℚ) ^ n₁ * (2 : ℚ) ^ (N - n₁) := by
      rw [← pow_add, Nat.add_sub_of_le hn₁]
    have hpow₂ : ((2 : ℚ) ^ N) = (2 : ℚ) ^ n₂ * (2 : ℚ) ^ (N - n₂) := by
      rw [← pow_add, Nat.add_sub_of_le hn₂]
    have h1 : (k₁ : ℚ) / (2 : ℚ) ^ n₁ = (j₁ : ℚ) / (2 : ℚ) ^ N := by
      rw [hpow₁]; push_cast [j₁]; field_simp
    have h2 : (k₂ : ℚ) / (2 : ℚ) ^ n₂ = (j₂ : ℚ) / (2 : ℚ) ^ N := by
      rw [hpow₂]; push_cast [j₂]; field_simp
    rw [h1, h2] at heq
    have hj_eq : j₁ = j₂ := Nat.cast_injective ((div_left_inj₀ (by positivity)).mp heq)
    have hs₁ := dyadicChain_shift y x (N - n₁) n₁ k₁ hk₁
    have hs₂ := dyadicChain_shift y x (N - n₂) n₂ k₂ hk₂
    simp only [Nat.add_sub_of_le hn₁] at hs₁
    simp only [Nat.add_sub_of_le hn₂] at hs₂
    rw [← hs₁, ← hs₂]
    exact le_of_eq (by congr 1)

end DyadicRefinement

/-- Classical / Dependent Choice bridge (`main.tex` lines 346, 366, 845): every strongly
rather-below pair `StrongRatherBelow L y x` admits an explicit `FrameScale Set.univ y x` (hence
`ReallyInside Set.univ y x`), constructed via iterated midpoint refinement sequences `[y, x]`. -/
theorem StrongRatherBelow.reallyInside {y x : L} (h : StrongRatherBelow L y x) :
    ReallyInside Set.univ y x := by
  let val : Set.Icc (0 : ℚ) 1 → L := fun p ↦
    if p.1 = 0 then y
    else if p.1 = 1 then x
    else sSup {z : L | ∃ (n k : ℕ) (hk : k ≤ 2 ^ n), (k : ℚ) / (2 : ℚ) ^ n < p.1 ∧
      z = (dyadicChain y x n)[k]'(dyadicChain_lt_length y x hk)}
  refine ⟨{
    toFun := val
    mem_set' := fun _ ↦ Set.mem_univ _
    map_zero' := by
      dsimp only [val]
      split_ifs <;> first | rfl | contradiction
    map_one' := by
      dsimp only [val]
      split_ifs with h0
      · exact absurd h0 one_ne_zero
      · rfl
      · contradiction
    ratherBelow' := fun {p q} hpq ↦ ?_
  }⟩
  have hpq' : p.1 < q.1 := Subtype.mk_lt_mk.mp hpq
  have hdiff : 0 < q.1 - p.1 := sub_pos.mpr hpq'
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / (q.1 - p.1))
  have hN_pow : (2 : ℚ) / (q.1 - p.1) < (2 : ℚ) ^ N :=
    hN.trans (by exact_mod_cast Nat.lt_two_pow_self (n := N))
  have htwo_pow : (2 : ℚ) / (2 : ℚ) ^ N < q.1 - p.1 := by
    rw [div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ hdiff] at hN_pow
    linarith
  let k₁ : ℕ := ⌊p.1 * (2 : ℚ) ^ N⌋₊ + 1
  let k₂ : ℕ := k₁ + 1
  have hp_nonneg : 0 ≤ p.1 * (2 : ℚ) ^ N := mul_nonneg p.2.1 (by positivity)
  have hk₁_gt : p.1 < (k₁ : ℚ) / (2 : ℚ) ^ N := by
    rw [lt_div_iff₀ (by positivity)]
    push_cast [k₁]
    exact Nat.lt_floor_add_one _
  have hk₁_le : (k₁ : ℚ) / (2 : ℚ) ^ N ≤ p.1 + 1 / (2 : ℚ) ^ N := by
    rw [div_le_iff₀ (by positivity), add_mul, one_div_mul_cancel (by positivity)]
    push_cast [k₁]
    linarith [Nat.floor_le hp_nonneg]
  have hk₂_lt : (k₂ : ℚ) / (2 : ℚ) ^ N < q.1 := by
    have hk₂_eq : (k₂ : ℚ) / (2 : ℚ) ^ N = (k₁ : ℚ) / (2 : ℚ) ^ N + 1 / (2 : ℚ) ^ N := by
      push_cast [k₂]; ring
    have h2_eq : (2 : ℚ) / (2 : ℚ) ^ N = 1 / (2 : ℚ) ^ N + 1 / (2 : ℚ) ^ N := by ring
    linarith
  have hk₂_lt_one : (k₂ : ℚ) / (2 : ℚ) ^ N < 1 := hk₂_lt.trans_le q.2.2
  have hk₂_le : k₂ ≤ 2 ^ N := by
    have hltq : (k₂ : ℚ) < (2 : ℚ) ^ N := (div_lt_one (by positivity)).mp hk₂_lt_one
    exact Nat.le_of_lt (by exact_mod_cast hltq)
  have hk₁_lt_k₂ : k₁ < k₂ := Nat.lt_succ_self k₁
  have hk₁_le_pow : k₁ ≤ 2 ^ N := hk₁_lt_k₂.le.trans hk₂_le
  have hp_le : val p ≤ (dyadicChain y x N)[k₁]'(dyadicChain_lt_length y x hk₁_le_pow) := by
    dsimp only [val]
    split_ifs with hp0 hp1
    · calc y = (dyadicChain y x N)[0]'(dyadicChain_lt_length y x (Nat.zero_le _)) :=
          (dyadicChain_zero y x N).symm
        _ ≤ (dyadicChain y x N)[k₁]'(dyadicChain_lt_length y x hk₁_le_pow) :=
          dyadicChain_le_of_rat_le (n₁ := N) (n₂ := N) h (Nat.zero_le _) hk₁_le_pow (by
            have hpos : (0 : ℚ) < (k₁ : ℚ) / (2 : ℚ) ^ N := hp0 ▸ hk₁_gt
            simpa using hpos.le)
    · exact absurd hp1 (hpq'.trans_le q.2.2).ne
    · refine sSup_le ?_
      rintro _ ⟨n, k, hkn, hkp, rfl⟩
      exact dyadicChain_le_of_rat_le h hkn hk₁_le_pow (hkp.trans hk₁_gt).le
  have hq_ge : (dyadicChain y x N)[k₂]'(dyadicChain_lt_length y x hk₂_le) ≤ val q := by
    dsimp only [val]
    have hq0 : q.1 ≠ 0 := (p.2.1.trans_lt hpq').ne'
    split_ifs with hq0' hq1
    · exact absurd hq0' hq0
    · calc (dyadicChain y x N)[k₂]'(dyadicChain_lt_length y x hk₂_le)
          ≤ (dyadicChain y x N)[2 ^ N]'(dyadicChain_lt_length y x le_rfl) :=
            dyadicChain_le_of_rat_le (n₁ := N) (n₂ := N) h hk₂_le le_rfl
              (div_le_div_of_nonneg_right (by exact_mod_cast hk₂_le) (by positivity))
        _ = x := dyadicChain_top y x N
    · exact le_sSup ⟨N, k₂, hk₂_le, hk₂_lt, rfl⟩
  exact (dyadicChain_ratherBelow_of_lt h N hk₁_lt_k₂ hk₂_le).mono hp_le hq_ge

/-- Equivalence between `StrongRatherBelow L y x` and `ReallyInside Set.univ y x`. -/
theorem strongRatherBelow_iff_reallyInside {y x : L} :
    StrongRatherBelow L y x ↔ ReallyInside Set.univ y x :=
  ⟨StrongRatherBelow.reallyInside, reallyInside_le_strongRatherBelow⟩

/-- Equivalence between constructive strong regularity `IsStronglyRegular B` and constructive
complete regularity `IsCompletelyRegularOnBasis B` over any frame `L` and subset `B` (and in
particular any suplattice base `B`). -/
theorem isStronglyRegular_iff_isCompletelyRegularOnBasis {B : Set L} :
    IsStronglyRegular B ↔ IsCompletelyRegularOnBasis B := by
  refine ⟨fun ⟨si, hcov, hsr⟩ ↦ ⟨si, hcov, fun a b hb ↦ (hsr a b hb).reallyInside⟩,
    IsCompletelyRegularOnBasis.isStronglyRegular⟩

/-- Every suplattice base `B` of a compact regular frame `L` satisfies
`IsCompletelyRegularOnBasis B` (`main.tex` line 346). -/
theorem isCompletelyRegularOnBasis_of_isCompact_of_isRegular [IsRegularFrame L]
    (htop : IsCompactElement (⊤ : L)) {B : Set L} (hB : FormalTopology.IsSuplatticeBase B) :
    IsCompletelyRegularOnBasis B := by
  have hsrUniv : IsStronglyRegular (Set.univ : Set L) :=
    (IsStronglyRegularBasis.of_isCompact_of_isRegular_sublattice htop
      (P := (⊤ : Sublattice L)) FormalTopology.isSuplatticeBase_univ).isStronglyRegular
  have hall : ∀ a : L, a = sSup {x : L | StrongRatherBelow L x a} :=
    (isStronglyRegular_iff_forall_eq_sSup_strongRatherBelow
      FormalTopology.isSuplatticeBase_univ).mp hsrUniv
  have hsrB : IsStronglyRegular B :=
    (isStronglyRegular_iff_forall_eq_sSup_strongRatherBelow hB).mpr hall
  exact isStronglyRegular_iff_isCompletelyRegularOnBasis.mp hsrB

end ClassicalBridge

end Order

/-! ### Part 2: Topological-to-Frame Compactification Bridge -/

namespace TopologicalSpace

open scoped Papers.arxiv_2105_07457.Order

namespace HausdorffCompactification

universe u

/-- Canonical frame compactification `Order.FrameCompactification (_root_.TopologicalSpace.Opens X)`
induced by a `_root_.TopologicalSpace.HausdorffCompactification X` via preimage
`_root_.TopologicalSpace.Opens.comap ⟨C.emb, C.continuous_emb⟩`. -/
def toFrameCompactification {X : Type u} [TopologicalSpace X]
    (C : _root_.TopologicalSpace.HausdorffCompactification X) :
    Order.FrameCompactification (_root_.TopologicalSpace.Opens X) where
  codomain := _root_.TopologicalSpace.Opens C
  hom := _root_.TopologicalSpace.Opens.comap ⟨C.emb, C.continuous_emb⟩
  isDenseEmbedding := by
    rw [FrameHom.isDenseEmbedding_iff]
    refine ⟨?_, ?_⟩
    · rw [FrameHom.isDense_iff]
      intro U hU
      ext x
      constructor
      · intro hxU
        obtain ⟨_, hyU, x₀, rfl⟩ := C.denseRange_emb.inter_open_nonempty U U.isOpen ⟨x, hxU⟩
        have hx₀ : x₀ ∈ _root_.TopologicalSpace.Opens.comap ⟨C.emb, C.continuous_emb⟩ U := hyU
        rw [hU] at hx₀
        exact hx₀
      · intro hx
        exact False.elim hx
    · intro V
      obtain ⟨s, hs_open, hs_pre⟩ :=
        C.isDenseEmbedding_emb.isEmbedding.isInducing.isOpen_iff.mp V.isOpen
      exact ⟨⟨s, hs_open⟩, _root_.TopologicalSpace.Opens.ext hs_pre⟩
  isCompact := (_root_.TopologicalSpace.Opens.isCompactElement_iff
    (⊤ : _root_.TopologicalSpace.Opens C)).mpr CompactSpace.isCompact_univ
  isRegular := _root_.TopologicalSpace.Opens.isRegularFrame_iff_regularSpace.mpr inferInstance

/-- The codomain of `toFrameCompactification C` is `_root_.TopologicalSpace.Opens C`. -/
@[simp]
theorem toFrameCompactification_codomain {X : Type u} [TopologicalSpace X]
    (C : _root_.TopologicalSpace.HausdorffCompactification X) :
    (toFrameCompactification C).codomain = _root_.TopologicalSpace.Opens C :=
  rfl

/-- The embedding frame homomorphism of `toFrameCompactification C` is
`_root_.TopologicalSpace.Opens.comap ⟨C.emb, C.continuous_emb⟩`. -/
@[simp]
theorem toFrameCompactification_hom {X : Type u} [TopologicalSpace X]
    (C : _root_.TopologicalSpace.HausdorffCompactification X) :
    (toFrameCompactification C).hom =
      _root_.TopologicalSpace.Opens.comap ⟨C.emb, C.continuous_emb⟩ :=
  rfl

/-- Monotonicity of the topological-to-frame compactification functor: if `C₁ ≤ C₂`, then
`toFrameCompactification C₁ ≤ toFrameCompactification C₂`. -/
theorem toFrameCompactification_mono {X : Type u} [TopologicalSpace X]
    {C₁ C₂ : _root_.TopologicalSpace.HausdorffCompactification X} (h : C₁ ≤ C₂) :
    toFrameCompactification C₁ ≤ toFrameCompactification C₂ := by
  obtain ⟨q⟩ := _root_.TopologicalSpace.HausdorffCompactification.le_iff_nonempty_hom.mp h
  let g : FrameHom (toFrameCompactification C₁).codomain (toFrameCompactification C₂).codomain :=
    _root_.TopologicalSpace.Opens.comap q.toContinuousMap
  refine Order.FrameCompactification.le_iff.mpr
    ⟨⟨g, FrameHom.ext fun U ↦ _root_.TopologicalSpace.Opens.ext <| Set.ext fun x ↦ ?_⟩⟩
  let U' : _root_.TopologicalSpace.Opens C₁ := U
  change C₂.emb x ∈ q ⁻¹' (U' : Set C₁) ↔ C₁.emb x ∈ (U' : Set C₁)
  rw [Set.mem_preimage, q.map_emb]

end HausdorffCompactification

end TopologicalSpace

/-! ### Part 3: Concrete Non-Compact, Non-Boolean Witnesses on `TopologicalSpace.Opens ℝ` -/

namespace Order

section OpensRealWitnesses

/-- Non-tautology witness on `TopologicalSpace.Opens ℝ`: `⊤` is not a compact element (witnessed
by the cover `Set.Ioo (-n : ℝ) n`), and `TopologicalSpace.Opens ℝ` is non-Boolean
(`U ⊔ Uᶜ ≠ ⊤` for `U = Set.Ioi (0 : ℝ)`). -/
theorem opens_real_noncompact_and_nonboolean :
    ¬ IsCompactElement (⊤ : _root_.TopologicalSpace.Opens ℝ) ∧
      ∃ U : _root_.TopologicalSpace.Opens ℝ, U ⊔ Uᶜ ≠ ⊤ := by
  refine ⟨?_, ?_⟩
  · intro htop
    let cover : ℕ → _root_.TopologicalSpace.Opens ℝ :=
      fun n ↦ ⟨Set.Ioo (-(n : ℝ)) n, isOpen_Ioo⟩
    have hsup : (⊤ : _root_.TopologicalSpace.Opens ℝ) ≤ sSup (Set.range cover) := by
      intro x _
      obtain ⟨n, hn⟩ := exists_nat_gt |x|
      refine _root_.TopologicalSpace.Opens.mem_sSup.mpr ⟨cover n, ⟨n, rfl⟩, ?_⟩
      exact abs_lt.mp hn
    obtain ⟨F, hFsub, hFtop⟩ :=
      (_root_.isCompactElement_iff_exists_le_sSup_of_le_sSup
        (⊤ : _root_.TopologicalSpace.Opens ℝ)).mp htop _ hsup
    classical
    have hex : ∀ V ∈ F, ∃ n : ℕ, cover n = V := fun V hV ↦ hFsub hV
    choose idx hidx using hex
    let M : ℕ := F.attach.sup (fun V ↦ idx V.1 V.2)
    have hF_le : F.sup id ≤ cover M := Finset.sup_le fun V hVF ↦ by
      have hle : idx V hVF ≤ M :=
        Finset.le_sup (f := fun W : {x // x ∈ F} ↦ idx W.1 W.2) (Finset.mem_attach F ⟨V, hVF⟩)
      have hleR : (idx V hVF : ℝ) ≤ M := Nat.cast_le.mpr hle
      rw [← hidx V hVF]
      intro y hy
      exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have hM_mem : (M : ℝ) ∈ cover M :=
      hF_le (hFtop (trivial : (M : ℝ) ∈ (⊤ : _root_.TopologicalSpace.Opens ℝ)))
    exact lt_irrefl (M : ℝ) hM_mem.2
  · let U : _root_.TopologicalSpace.Opens ℝ := ⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩
    refine ⟨U, fun htop ↦ ?_⟩
    have h0 : (0 : ℝ) ∈ U ⊔ Uᶜ := htop ▸ trivial
    rcases h0 with h0U | h0Uc
    · exact lt_irrefl (0 : ℝ) h0U
    · obtain ⟨l, u, hlu, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp
        ((Uᶜ : _root_.TopologicalSpace.Opens ℝ).isOpen.mem_nhds h0Uc)
      let y : ℝ := u / 2
      have hy_pos : 0 < y := half_pos hlu.2
      have hy_mem : y ∈ Set.Ioo l u := ⟨hlu.1.trans hy_pos, half_lt_self hlu.2⟩
      have hy_bot : y ∈ U ⊓ Uᶜ := ⟨hy_pos, hsub hy_mem⟩
      rw [inf_compl_eq_bot] at hy_bot
      exact hy_bot

/-- Positive witness on `TopologicalSpace.Opens ℝ`: the open intervals `{Ioo a b}` form a proper
strongly regular basis (`B ≠ Set.univ ∧ IsStronglyRegularBasis B`). -/
theorem opens_real_isStronglyRegularBasis :
    ∃ B : Set (_root_.TopologicalSpace.Opens ℝ), B ≠ Set.univ ∧ IsStronglyRegularBasis B := by
  obtain ⟨B, hB_ne, hB_base, hB_cr⟩ := isSuplatticeBase_Ioo_opens_real
  let Y : B → B → Prop := fun b a ↦ ReallyInside B (b : _root_.TopologicalSpace.Opens ℝ) a
  have hYR : Y ≤ fun b a : B ↦ RatherBelow (b : _root_.TopologicalSpace.Opens ℝ) a :=
    fun _ _ h ↦ h.ratherBelow
  have hYI : IsInterpolative Y := by
    rw [isInterpolative_iff]
    intro b a hba
    obtain ⟨z, hzB, hbz, hza⟩ := hba.interpolates
    exact ⟨⟨z, hzB⟩, hbz, hza⟩
  have hY_le : Y ≤ StrongRatherBelowOn B := le_strongRatherBelowOn hYR hYI
  refine ⟨B, hB_ne, hB_base, fun a ↦ le_antisymm ?_ (sSup_le ?_)⟩
  · conv_lhs => rw [hB_cr (a : _root_.TopologicalSpace.Opens ℝ) a.2]
    refine sSup_le fun x ⟨hxB, hxa⟩ ↦ ?_
    exact le_sSup ⟨⟨x, hxB⟩, rfl, hY_le ⟨x, hxB⟩ a hxa⟩
  · rintro _ ⟨b, rfl, hba⟩
    exact hba.le

/-- The Alexandroff one-point compactification of `ℝ` viewed as a `FrameCompactification` of
`TopologicalSpace.Opens ℝ`. -/
noncomputable def onePointRealFrameCompactification :
    FrameCompactification (_root_.TopologicalSpace.Opens ℝ) :=
  TopologicalSpace.HausdorffCompactification.toFrameCompactification
    (_root_.TopologicalSpace.HausdorffCompactification.onePoint ℝ)

/-- Definitional equation for
`Papers.arxiv_2105_07457.Order.onePointRealFrameCompactification`. -/
theorem onePointRealFrameCompactification_def :
    onePointRealFrameCompactification =
      TopologicalSpace.HausdorffCompactification.toFrameCompactification
        (_root_.TopologicalSpace.HausdorffCompactification.onePoint ℝ) :=
  rfl

/-- The Freudenthal end compactification of `ℝ` viewed as a `FrameCompactification` of
`TopologicalSpace.Opens ℝ`. -/
noncomputable def freudenthalRealFrameCompactification :
    FrameCompactification (_root_.TopologicalSpace.Opens ℝ) :=
  TopologicalSpace.HausdorffCompactification.toFrameCompactification
    (_root_.TopologicalSpace.HausdorffCompactification.freudenthal ℝ)

/-- Definitional equation for
`Papers.arxiv_2105_07457.Order.freudenthalRealFrameCompactification`. -/
theorem freudenthalRealFrameCompactification_def :
    freudenthalRealFrameCompactification =
      TopologicalSpace.HausdorffCompactification.toFrameCompactification
        (_root_.TopologicalSpace.HausdorffCompactification.freudenthal ℝ) :=
  rfl

private lemma exists_bdd_of_infty_mem_onePoint {V : _root_.TopologicalSpace.Opens (OnePoint ℝ)}
    (hV : (OnePoint.infty : OnePoint ℝ) ∈ V) :
    ∃ M : ℝ, ∀ x : ℝ, M < |x| → (x : OnePoint ℝ) ∈ V := by
  have hcomp : IsCompact (((↑) : ℝ → OnePoint ℝ) ⁻¹' (V : Set (OnePoint ℝ)))ᶜ :=
    ((OnePoint.isOpen_iff_of_mem hV).mp V.isOpen).2
  obtain ⟨M, hM⟩ := hcomp.isBounded.subset_closedBall 0
  refine ⟨M, fun x hx ↦ ?_⟩
  by_contra hnot
  have hmem : x ∈ (((↑) : ℝ → OnePoint ℝ) ⁻¹' (V : Set (OnePoint ℝ)))ᶜ := hnot
  have hdist : |x| ≤ M := by simpa [Real.dist_eq, sub_zero] using hM hmem
  exact hx.not_ge hdist

private lemma not_exists_frameHom_freudenthal_onePoint :
    ¬ ∃ h : FrameHom (_root_.TopologicalSpace.Opens (FreudenthalEndSpace ℝ))
        (_root_.TopologicalSpace.Opens (OnePoint ℝ)),
      (_root_.TopologicalSpace.Opens.comap
        ⟨((↑) : ℝ → OnePoint ℝ), OnePoint.continuous_coe⟩).comp h =
        _root_.TopologicalSpace.Opens.comap ⟨FreudenthalEndSpace.inl,
          FreudenthalEndSpace.continuous_inl⟩ := by
  rintro ⟨h, hcomp⟩
  let e : C(FreudenthalEndSpace ℝ, EReal) :=
    ⟨freudenthalRealHomeomorphEReal, freudenthalRealHomeomorphEReal.continuous⟩
  let U_pos : _root_.TopologicalSpace.Opens (FreudenthalEndSpace ℝ) :=
    _root_.TopologicalSpace.Opens.comap e ⟨Set.Ioi (0 : EReal), isOpen_Ioi⟩
  let U_neg : _root_.TopologicalSpace.Opens (FreudenthalEndSpace ℝ) :=
    _root_.TopologicalSpace.Opens.comap e ⟨Set.Iio (0 : EReal), isOpen_Iio⟩
  let W_zero : _root_.TopologicalSpace.Opens (FreudenthalEndSpace ℝ) :=
    _root_.TopologicalSpace.Opens.comap e ⟨Set.Ioo (-1 : EReal) 1, isOpen_Ioo⟩
  have hcov : U_pos ⊔ U_neg ⊔ W_zero = ⊤ := by
    refine _root_.TopologicalSpace.Opens.ext (Set.eq_univ_iff_forall.mpr fun z ↦ ?_)
    rcases lt_trichotomy (e z) (0 : EReal) with hlt | heq | hgt
    · exact _root_.TopologicalSpace.Opens.mem_sup.mpr
        (Or.inl (_root_.TopologicalSpace.Opens.mem_sup.mpr (Or.inr hlt)))
    · refine _root_.TopologicalSpace.Opens.mem_sup.mpr (Or.inr ?_)
      have hmem : e z ∈ Set.Ioo (-1 : EReal) 1 := by
        rw [heq]
        exact ⟨by simp, by simp⟩
      exact hmem
    · exact _root_.TopologicalSpace.Opens.mem_sup.mpr
        (Or.inl (_root_.TopologicalSpace.Opens.mem_sup.mpr (Or.inl hgt)))
  have htop : h U_pos ⊔ h U_neg ⊔ h W_zero = ⊤ := by
    rw [← map_sup, ← map_sup, hcov, map_top]
  have hinf : (OnePoint.infty : OnePoint ℝ) ∈ h U_pos ⊔ h U_neg ⊔ h W_zero := htop ▸ trivial
  have htrace : ∀ U : _root_.TopologicalSpace.Opens (FreudenthalEndSpace ℝ),
      ∀ x : ℝ, ((x : OnePoint ℝ) ∈ h U ↔ FreudenthalEndSpace.inl x ∈ U) := by
    intro U x
    have heq := DFunLike.congr_fun hcomp U
    have hmem : x ∈ _root_.TopologicalSpace.Opens.comap
        ⟨((↑) : ℝ → OnePoint ℝ), OnePoint.continuous_coe⟩ (h U) ↔
        x ∈ _root_.TopologicalSpace.Opens.comap ⟨FreudenthalEndSpace.inl,
          FreudenthalEndSpace.continuous_inl⟩ U := by
      rw [← FrameHom.comp_apply, heq]
    exact hmem
  rcases _root_.TopologicalSpace.Opens.mem_sup.mp hinf with h12 | hzero
  · rcases _root_.TopologicalSpace.Opens.mem_sup.mp h12 with hpos | hneg
    · obtain ⟨M, hM⟩ := exists_bdd_of_infty_mem_onePoint hpos
      let x : ℝ := -(max M 0 + 1)
      have hx_abs : M < |x| := by
        have hx_neg : x < 0 := by dsimp [x]; linarith [le_max_right M 0]
        rw [abs_of_neg hx_neg]
        dsimp [x]
        linarith [le_max_left M 0]
      have hx_in : FreudenthalEndSpace.inl x ∈ U_pos :=
        (htrace U_pos x).mp (hM x hx_abs)
      change (0 : EReal) < freudenthalRealHomeomorphEReal (FreudenthalEndSpace.inl x) at hx_in
      rw [freudenthalRealHomeomorphEReal_inl, EReal.coe_pos] at hx_in
      dsimp [x] at hx_in
      linarith [le_max_right M 0]
    · obtain ⟨M, hM⟩ := exists_bdd_of_infty_mem_onePoint hneg
      let x : ℝ := max M 0 + 1
      have hx_abs : M < |x| := by
        have hx_pos : 0 < x := by dsimp [x]; linarith [le_max_right M 0]
        rw [abs_of_pos hx_pos]
        dsimp [x]
        linarith [le_max_left M 0]
      have hx_in : FreudenthalEndSpace.inl x ∈ U_neg :=
        (htrace U_neg x).mp (hM x hx_abs)
      change freudenthalRealHomeomorphEReal (FreudenthalEndSpace.inl x) < (0 : EReal) at hx_in
      rw [freudenthalRealHomeomorphEReal_inl, EReal.coe_neg'] at hx_in
      dsimp [x] at hx_in
      linarith [le_max_right M 0]
  · obtain ⟨M, hM⟩ := exists_bdd_of_infty_mem_onePoint hzero
    let x : ℝ := max M 1 + 1
    have hx_abs : M < |x| := by
      have hx_pos : 0 < x := by dsimp [x]; linarith [le_max_right M 1]
      rw [abs_of_pos hx_pos]
      dsimp [x]
      linarith [le_max_left M 1]
    have hx_in : FreudenthalEndSpace.inl x ∈ W_zero :=
      (htrace W_zero x).mp (hM x hx_abs)
    change freudenthalRealHomeomorphEReal (FreudenthalEndSpace.inl x) ∈
      Set.Ioo (-1 : EReal) 1 at hx_in
    rw [freudenthalRealHomeomorphEReal_inl] at hx_in
    have hx_lt : (x : EReal) < (1 : ℝ) := by simpa using hx_in.2
    rw [EReal.coe_lt_coe_iff] at hx_lt
    dsimp [x] at hx_lt
    linarith [le_max_right M 1]

/-- Strict separation of frame compactifications of `TopologicalSpace.Opens ℝ`:
`onePointRealFrameCompactification < freudenthalRealFrameCompactification`. -/
theorem onePointReal_lt_freudenthalReal_frameCompactification :
    onePointRealFrameCompactification < freudenthalRealFrameCompactification := by
  refine lt_of_le_not_ge ?_ ?_
  · rw [onePointRealFrameCompactification_def, freudenthalRealFrameCompactification_def]
    exact TopologicalSpace.HausdorffCompactification.toFrameCompactification_mono
      (_root_.TopologicalSpace.HausdorffCompactification.freudenthal ℝ).onePoint_le
  · rintro ⟨h⟩
    let h' : FrameHom (_root_.TopologicalSpace.Opens (FreudenthalEndSpace ℝ))
        (_root_.TopologicalSpace.Opens (OnePoint ℝ)) := h.toFun
    refine not_exists_frameHom_freudenthal_onePoint ⟨h', ?_⟩
    ext U x
    let U' : freudenthalRealFrameCompactification.codomain := U
    have h1 :=
      congrArg (fun φ : FrameHom _ (_root_.TopologicalSpace.Opens ℝ) ↦ x ∈ φ U') h.comp_hom
    change (x : OnePoint ℝ) ∈ h' U ↔ FreudenthalEndSpace.inl x ∈ U
    exact eq_iff_iff.mp h1

/-- Strict inclusion of extendable classes `\mathcal{C}_{k₁} ⊂ \mathcal{C}_{k₂}` for the
one-point and Freudenthal compactifications of `TopologicalSpace.Opens ℝ`. -/
theorem extendable_onePointReal_ssubset_freudenthalReal :
    (∀ {M : Type} [Order.Frame M] (f : FrameHom M (_root_.TopologicalSpace.Opens ℝ)),
      onePointRealFrameCompactification.Extendable f →
      freudenthalRealFrameCompactification.Extendable f) ∧
    freudenthalRealFrameCompactification.Extendable
      freudenthalRealFrameCompactification.hom ∧
    ¬ onePointRealFrameCompactification.Extendable
      freudenthalRealFrameCompactification.hom := by
  have hlt := onePointReal_lt_freudenthalReal_frameCompactification
  refine ⟨(FrameCompactification.le_iff_extendable_subset _ _).mp hlt.le,
    freudenthalRealFrameCompactification.self_mem_extendable, fun hext ↦ ?_⟩
  obtain ⟨g, hg, _⟩ := onePointRealFrameCompactification.existsUnique_factor_of_extendable
    freudenthalRealFrameCompactification.hom hext
  exact hlt.not_ge (FrameCompactification.le_iff.mpr ⟨⟨g, hg⟩⟩)

/-- Instantiation of `RoundIdeal.gammaExt` on `TopologicalSpace.Opens ℝ` and the singleton family
`{freudenthalRealFrameCompactification.hom}`, producing a compatible round-ideal compactification
`γL` dominating `freudenthalRealFrameCompactification`. -/
theorem gammaExt_opens_real_witness :
    ∃ (B : Set (_root_.TopologicalSpace.Opens ℝ)) (hB : IsStronglyRegularBasis B),
      let k₂ := freudenthalRealFrameCompactification
      let B_M : Unit → Set k₂.codomain := fun _ ↦ Set.univ
      let f : Unit → FrameHom k₂.codomain (_root_.TopologicalSpace.Opens ℝ) := fun _ ↦ k₂.hom
      (SubpcdLattice.closure (SubpcdLattice.familyGenSet B
          (fun i ↦ (SubpcdLattice.closure (B_M i) : Set k₂.codomain)) f)).IsCompatible
        PcdLattice.strongInclusionLargestInterp ∧
        let γL : FrameCompactification (_root_.TopologicalSpace.Opens ℝ) :=
          RoundIdeal.toFrameCompactification (RoundIdeal.isCompatible_gammaExt hB B_M f)
        k₂ ≤ γL ∧
          (∃! g : FrameHom k₂.codomain γL.codomain, γL.hom.comp g = k₂.hom) := by
  obtain ⟨B, -, hB⟩ := opens_real_isStronglyRegularBasis
  let k₂ := freudenthalRealFrameCompactification
  let B_M : Unit → Set k₂.codomain := fun _ ↦ Set.univ
  let f : Unit → FrameHom k₂.codomain (_root_.TopologicalSpace.Opens ℝ) := fun _ ↦ k₂.hom
  obtain ⟨hcompat, hext⟩ := RoundIdeal.gammaExt hB (fun _ ↦ k₂.isCompact) B_M
    (fun _ ↦ FormalTopology.isSuplatticeBase_univ) f
  obtain ⟨g, hg, huniq⟩ := hext ()
  refine ⟨B, hB, hcompat, ?_, ⟨g, hg, huniq⟩⟩
  exact FrameCompactification.le_iff.mpr ⟨⟨g, hg⟩⟩

end OpensRealWitnesses

end Order

/-! ### Part 4: Concrete `ZFSet` Witness for `\label{largestinterpolativesubrelation}` -/

namespace SetTheory

universe u

private lemma zfset_isKuratowskiPair_iff {p a b : ZFSet.{u}} :
    IsKuratowskiPair p a b ↔ p = ZFSet.pair a b := by
  rw [isKuratowskiPair_def]
  constructor
  · rintro ⟨s, t, hs, ht, hp⟩
    have hs_eq : s = ({a} : ZFSet.{u}) := ZFSet.ext fun z ↦ by simp [hs]
    have ht_eq : t = ({a, b} : ZFSet.{u}) := ZFSet.ext fun z ↦ by simp [ht]
    exact ZFSet.ext fun z ↦ by simp [hp, hs_eq, ht_eq, ZFSet.pair]
  · rintro rfl
    exact ⟨{a}, {a, b}, fun _ ↦ ZFSet.mem_singleton, fun _ ↦ ZFSet.mem_pair,
      fun _ ↦ by rw [ZFSet.pair, ZFSet.mem_pair]⟩

/-- Concrete `ZFSet.{u}` witness for the coinductive largest interpolative subrelation theorem:
taking `A = {∅, {∅}, {∅, {∅}}}` and
`R = {⟨∅, ∅⟩, ⟨∅, {∅}⟩, ⟨{∅}, {∅, {∅}}⟩}`, the largest interpolative subrelation `R₀ ⊆ R`
is a set in `ZFSet.{u}` containing `⟨∅, ∅⟩` (and `⟨∅, {∅}⟩`), while excluding `⟨{∅}, {∅, {∅}}⟩`. -/
theorem zfset_largestInterpolative_witness :
    let a₀ : ZFSet.{u} := ∅
    let a₁ : ZFSet.{u} := {∅}
    let a₂ : ZFSet.{u} := {∅, {∅}}
    let A : ZFSet.{u} := insert a₀ (insert a₁ {a₂})
    let R : ZFSet.{u} := insert (ZFSet.pair a₀ a₀) (insert (ZFSet.pair a₀ a₁) {ZFSet.pair a₁ a₂})
    ∃ R₀ : ZFSet.{u},
      (∀ p : ZFSet.{u}, p ∈ R₀ ↔ p ∈ largestInterpolative ZFSet.{u} A R) ∧
      (∀ p : ZFSet.{u}, p ∈ R₀ → p ∈ R) ∧
      IsInterpolativeSetRel A R₀ ∧
      ZFSet.pair a₀ a₀ ∈ R₀ ∧
      ZFSet.pair a₀ a₁ ∈ R₀ ∧
      ZFSet.pair a₁ a₂ ∉ R₀ := by
  intro a₀ a₁ a₂ A R
  have ha₀₁ : a₀ ≠ a₁ := fun h ↦ by
    have hmem : a₀ ∈ a₁ := ZFSet.mem_singleton.mpr rfl
    rw [← h] at hmem
    exact ZFSet.notMem_empty a₀ hmem
  have ha₀₂ : a₀ ≠ a₂ := fun h ↦ by
    have hmem : a₀ ∈ a₂ := ZFSet.mem_pair.mpr (Or.inl rfl)
    rw [← h] at hmem
    exact ZFSet.notMem_empty a₀ hmem
  have ha₁₂ : a₁ ≠ a₂ := fun h ↦ by
    have hmem : a₁ ∈ a₂ := ZFSet.mem_pair.mpr (Or.inr rfl)
    rw [← h, ZFSet.mem_singleton] at hmem
    exact ha₀₁ hmem.symm
  have ha₀A : a₀ ∈ A := ZFSet.mem_insert_iff.mpr (Or.inl rfl)
  have ha₁A : a₁ ∈ A := ZFSet.mem_insert_iff.mpr (Or.inr (ZFSet.mem_insert_iff.mpr (Or.inl rfl)))
  have ha₂A : a₂ ∈ A := ZFSet.mem_insert_iff.mpr (Or.inr (ZFSet.mem_insert_iff.mpr
    (Or.inr (ZFSet.mem_singleton.mpr rfl))))
  have hR : ∀ p : ZFSet.{u}, p ∈ R →
      ∃ x : ZFSet.{u}, x ∈ A ∧ ∃ y : ZFSet.{u}, y ∈ A ∧ IsKuratowskiPair p x y := by
    intro p hp
    rcases ZFSet.mem_insert_iff.mp hp with rfl | hp'
    · exact ⟨a₀, ha₀A, a₀, ha₀A, zfset_isKuratowskiPair_iff.mpr rfl⟩
    · rcases ZFSet.mem_insert_iff.mp hp' with rfl | hp''
      · exact ⟨a₀, ha₀A, a₁, ha₁A, zfset_isKuratowskiPair_iff.mpr rfl⟩
      · rw [ZFSet.mem_singleton.mp hp'']
        exact ⟨a₁, ha₁A, a₂, ha₂A, zfset_isKuratowskiPair_iff.mpr rfl⟩
  obtain ⟨R₀, hR₀_mem, hR₀_sub, hR₀_interp⟩ :=
    ZFSet.modelsCZF_univ.largestInterpolative_isSet_of_rrsUnionREA
      ZFSet.modelsRRSUnionREA_univ hR
  let Y : ZFSet.{u} := insert (ZFSet.pair a₀ a₀) {ZFSet.pair a₀ a₁}
  have hYR : ∀ q : ZFSet.{u}, q ∈ Y → q ∈ R := fun q hq ↦ by
    rcases ZFSet.mem_insert_iff.mp hq with rfl | hq'
    · exact ZFSet.mem_insert_iff.mpr (Or.inl rfl)
    · rw [ZFSet.mem_singleton.mp hq']
      exact ZFSet.mem_insert_iff.mpr (Or.inr (ZFSet.mem_insert_iff.mpr (Or.inl rfl)))
  have hY_interp : IsInterpolativeSetRel A Y := by
    intro p x y hpY hkp
    rw [zfset_isKuratowskiPair_iff] at hkp
    rcases ZFSet.mem_insert_iff.mp hpY with h00 | h01
    · obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp (hkp.symm.trans h00)
      exact ⟨a₀, ha₀A,
        ⟨ZFSet.pair a₀ a₀, ZFSet.mem_insert_iff.mpr (Or.inl rfl),
          zfset_isKuratowskiPair_iff.mpr rfl⟩,
        ⟨ZFSet.pair a₀ a₀, ZFSet.mem_insert_iff.mpr (Or.inl rfl),
          zfset_isKuratowskiPair_iff.mpr rfl⟩⟩
    · have hp_eq := ZFSet.mem_singleton.mp h01
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp (hkp.symm.trans hp_eq)
      exact ⟨a₀, ha₀A,
        ⟨ZFSet.pair a₀ a₀, ZFSet.mem_insert_iff.mpr (Or.inl rfl),
          zfset_isKuratowskiPair_iff.mpr rfl⟩,
        ⟨ZFSet.pair a₀ a₁, ZFSet.mem_insert_iff.mpr (Or.inr (ZFSet.mem_singleton.mpr rfl)),
          zfset_isKuratowskiPair_iff.mpr rfl⟩⟩
  have h00_R₀ : ZFSet.pair a₀ a₀ ∈ R₀ :=
    (hR₀_mem _).mpr ⟨Y, hYR, hY_interp, ZFSet.mem_insert_iff.mpr (Or.inl rfl)⟩
  have h01_R₀ : ZFSet.pair a₀ a₁ ∈ R₀ :=
    (hR₀_mem _).mpr ⟨Y, hYR, hY_interp,
      ZFSet.mem_insert_iff.mpr (Or.inr (ZFSet.mem_singleton.mpr rfl))⟩
  have h12_not_R₀ : ZFSet.pair a₁ a₂ ∉ R₀ := by
    intro h12
    obtain ⟨z, _, ⟨p₁, hp₁R₀, hkp₁⟩, ⟨p₂, hp₂R₀, hkp₂⟩⟩ :=
      hR₀_interp (ZFSet.pair a₁ a₂) a₁ a₂ h12 (zfset_isKuratowskiPair_iff.mpr rfl)
    rw [zfset_isKuratowskiPair_iff] at hkp₁ hkp₂
    have hp₁R : p₁ ∈ R := hR₀_sub p₁ hp₁R₀
    have hp₂R : p₂ ∈ R := hR₀_sub p₂ hp₂R₀
    have hz_eq : z = a₂ := by
      rcases ZFSet.mem_insert_iff.mp hp₁R with h00 | hp₁'
      · exact absurd (ZFSet.pair_inj.mp (hkp₁.symm.trans h00)).1 ha₀₁.symm
      · rcases ZFSet.mem_insert_iff.mp hp₁' with h01 | hp₁''
        · exact absurd (ZFSet.pair_inj.mp (hkp₁.symm.trans h01)).1 ha₀₁.symm
        · exact (ZFSet.pair_inj.mp (hkp₁.symm.trans (ZFSet.mem_singleton.mp hp₁''))).2
    subst hz_eq
    rcases ZFSet.mem_insert_iff.mp hp₂R with h00 | hp₂'
    · exact ha₀₂.symm (ZFSet.pair_inj.mp (hkp₂.symm.trans h00)).1
    · rcases ZFSet.mem_insert_iff.mp hp₂' with h01 | hp₂''
      · exact ha₀₂.symm (ZFSet.pair_inj.mp (hkp₂.symm.trans h01)).1
      · exact ha₁₂.symm (ZFSet.pair_inj.mp (hkp₂.symm.trans (ZFSet.mem_singleton.mp hp₂''))).1
  exact ⟨R₀, hR₀_mem, hR₀_sub, hR₀_interp, h00_R₀, h01_R₀, h12_not_R₀⟩

end SetTheory

end Papers.arxiv_2105_07457

end
