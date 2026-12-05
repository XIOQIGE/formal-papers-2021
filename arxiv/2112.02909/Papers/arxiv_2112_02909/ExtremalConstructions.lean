module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Andrea Freschi, Andrew Treglown, "Dirac-type results for tilings and coverings in ordered graphs",
arXiv:2112.02909, https://arxiv.org/abs/2112.02909 (Forum of Mathematics, Sigma, 2022,
https://doi.org/10.1017/fms.2022.92). Original paper copyright (c) 2022 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2112_02909.Defs
public import Papers.arxiv_2112_02909.LocalBarrier

import Papers.arxiv_2112_02909.Bottlegraphs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Combinatorics.SimpleGraph.Extremal.ErdosStoneSimonovits
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Extremal Constructions for Ordered Tilings and Vertex Covers

Formalization of Section 1.2 Proposition 1.8 and Section 2 of Freschi and Treglown:

1. **Local barriers force `2 ≤ χ_<(H)`** (`two_le_intervalChromaticNumber_of_hasLocalBarrier`).
2. **Extremal example `F_1(n, r, i, j)`** (`F1Graph`, Example `\label{ex1}`, Lemma 2.2
   `\label{ex1lemma}`, Corollary `\label{ex1col}`): singleton class `U_i` missing edges to
   `U_j` yields `minDegree = n - 1 - ⌊(n - 1) / r⌋ > (1 - 1 / r) * n - 1`, ruling out ordered
   `H`-covers and giving `(1 - 1 / χ_<(H)) * n < δ_{cov}(H, n) ≤ δ_<(H, n)` under
   `HasLocalBarrier H`.
3. **Extremal example `F_2(H, n)`** (`F2Graph`, Example `\label{ex2}`, Lemma 2.4
   `\label{ex2lemma}`, Corollary `\label{ex2col}`): complete `⌈n / ℓ⌉`-partite graph with
   `ℓ = ⌊n / χ_cr^*(H) + 1⌋` has `χ_cr(F_2) < χ_cr^*(H)`, hence admits an interval labelling with
   no perfect ordered `H`-tiling, giving `(1 - 1 / χ_cr^*(H)) * n ≤ δ_<(H, n)`.
4. **Extremal example `F_3(H, n)`** (`F3Graph`, Example `\label{ex3}`, Lemma `\label{ex3lemma}`):
   balanced complete `(χ_<(H) - 1)`-partite ordered graph yields
   `(1 - 1 / (χ_<(H) - 1)) * n < δ_{cov}(H, n)`.
5. **Strong lower bound on `χ_cr^*(H)`** (Proposition 2.6 `\label{stronglowerb}`).
6. **Unordered vertex-cover threshold** (Proposition 1.8 `\label{prop1}`):
   `(1 - 1 / (χ(H) - 1)) * n - 1 ≤ δ_{cov}(H, n) ≤ (1 - 1 / (χ(H) - 1) + η) * n` for large
   `n` when `2 ≤ χ(H)`, and `δ_{cov}(H, n) = 0` when `χ(H) ≤ 1`.

## Main declarations

- `two_le_intervalChromaticNumber_of_hasLocalBarrier`.
- `F1Graph`, `minDegree_F1Graph`, `minDegree_F1Graph_gt`, `not_hasOrderedCover_F1Graph`,
  `orderedCoverThreshold_gt_of_hasLocalBarrier`, `orderedTilingThreshold_gt_of_hasLocalBarrier`.
- `F2Graph`, `minDegree_F2Graph`, `minDegree_F2Graph_ge`,
  `exists_intervalLabelling_F2Graph_not_hasPerfectOrderedTiling`,
  `exists_F2OrderedGraph_not_hasPerfectOrderedTiling`,
  `orderedTilingThreshold_ge_orderedCriticalChromaticNumber`.
- `F3Graph`, `minDegree_F3Graph`, `orderedCoverThreshold_gt_of_two_le`.
- `orderedCriticalChromaticNumber_strong_lower_bound`,
  `orderedCriticalChromaticNumber_strong_lower_bound_self`.
- `unorderedCoverThreshold_eq_zero_of_le_one`, `unorderedCoverThreshold_bounds`.

## Source correspondence

Source file: `main.tex` (`arXiv:2112.02909`):
- Proposition 1.8 (`\label{prop1}`, lines 284–288): `unorderedCoverThreshold_eq_zero_of_le_one`,
  `unorderedCoverThreshold_bounds`.
- Example `\label{ex1}`, `\label{ex1col}` (lines 541–568).
- Example `\label{ex2}`, `\label{ex2col}` (lines 576–598).
- Example `\label{ex3}` & Lemma `\label{ex3lemma}` (lines 606–618).
- Proposition 2.6 (`\label{stronglowerb}`, lines 631–639).

## Formalization Notes

None.
-/

@[expose] public section

open Finset SimpleGraph

namespace Papers.arxiv_2112_02909

/-! ### 1. Local barriers force `2 ≤ χ_<(H)` -/
section LocalBarrierChromatic

private lemma filter_eq_singleton_iff_loc {n : ℕ} {p : Fin n → Prop} [DecidablePred p]
    {v : Fin n} : (Finset.univ.filter p) = {v} ↔ ∀ u : Fin n, p u ↔ u = v := by
  simp only [Finset.ext_iff, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]

/-- Every ordered graph `H` with a local barrier satisfies `2 ≤ H.intervalChromaticNumber`. -/
theorem two_le_intervalChromaticNumber_of_hasLocalBarrier {h : ℕ} {H : SimpleGraph (Fin h)}
    (hbar : HasLocalBarrier H) : 2 ≤ H.intervalChromaticNumber := by
  classical
  rcases hasLocalBarrier_iff.mp hbar with ⟨i, j, hij, hcond⟩
  by_contra hlt
  have hle1 : H.intervalChromaticNumber ≤ 1 := by omega
  rcases Nat.eq_zero_or_pos H.intervalChromaticNumber with hr0 | hrpos
  · exact hij (Fin.ext (by have hi := i.isLt; have hj := j.isLt; omega))
  · have hr1 : H.intervalChromaticNumber = 1 := by omega
    have hh_pos : 1 ≤ h := by
      by_contra hh0
      have hh0' : h = 0 := by omega
      subst hh0'
      have h0 := (intervalChromaticNumber_le_card H).trans_eq (Fintype.card_fin 0)
      omega
    have hno : ∀ u v : Fin h, ¬ H.Adj u v := fun u v hadj ↦ by
      have := two_le_intervalChromaticNumber_iff.mpr ⟨u, v, hadj⟩
      omega
    by_cases hi0 : (i : ℕ) = 0
    · let c : Fin h → Fin (H.intervalChromaticNumber + 1) :=
        fun u ↦ if u.1 = 0 then ⟨0, by omega⟩ else ⟨1, by omega⟩
      have hc : H.IsMonotoneIntervalColoring c := by
        refine isMonotoneIntervalColoring_iff.mpr
          ⟨fun u v huv ↦ ?_, fun u v hadj ↦ (hno u v hadj).elim⟩
        dsimp only [c]
        split_ifs with hu hv
        · exact le_rfl
        · exact Fin.le_iff_val_le_val.mpr (by change 0 ≤ 1; omega)
        · have : u.1 ≤ v.1 := huv; omega
        · exact le_rfl
      let v₀ : Fin h := ⟨0, hh_pos⟩
      have hfib : (Finset.univ.filter fun u ↦ c u = i) = {v₀} := by
        rw [filter_eq_singleton_iff_loc]
        intro u; dsimp only [c]
        split_ifs with hu
        · exact ⟨fun _ ↦ Fin.ext hu, fun _ ↦ Fin.ext (by simp [hi0])⟩
        · exact ⟨fun hEq ↦ by have := congrArg Fin.val hEq; simp [hi0] at this,
            fun hEq ↦ absurd (congrArg Fin.val hEq) hu⟩
      obtain ⟨w, -, hadj⟩ := hcond c v₀ hc hfib
      exact hno v₀ w hadj
    · have hi1 : (i : ℕ) = 1 := by have hi := i.isLt; omega
      let c : Fin h → Fin (H.intervalChromaticNumber + 1) :=
        fun u ↦ if u.1 + 1 = h then ⟨1, by omega⟩ else ⟨0, by omega⟩
      have hc : H.IsMonotoneIntervalColoring c := by
        refine isMonotoneIntervalColoring_iff.mpr
          ⟨fun u v huv ↦ ?_, fun u v hadj ↦ (hno u v hadj).elim⟩
        dsimp only [c]
        split_ifs with hu hv
        · exact le_rfl
        · have : u.1 ≤ v.1 := huv; have hvlt := v.isLt; omega
        · exact Fin.le_iff_val_le_val.mpr (by change 0 ≤ 1; omega)
        · exact le_rfl
      let v₁ : Fin h := ⟨h - 1, by omega⟩
      have hfib : (Finset.univ.filter fun u ↦ c u = i) = {v₁} := by
        rw [filter_eq_singleton_iff_loc]
        intro u; dsimp only [c]
        split_ifs with hu
        · exact ⟨fun _ ↦ Fin.ext (by dsimp [v₁]; omega), fun _ ↦ Fin.ext (by simp [hi1])⟩
        · exact ⟨fun hEq ↦ by have := congrArg Fin.val hEq; simp [hi1] at this,
            fun hEq ↦ by have := congrArg Fin.val hEq; dsimp [v₁] at this; omega⟩
      obtain ⟨w, -, hadj⟩ := hcond c v₁ hc hfib
      exact hno v₁ w hadj

end LocalBarrierChromatic

/-! ### 2. Extremal construction `F1Graph` (`\label{ex1}`, Lemma 2.2, Corollary `\label{ex1col}`) -/

section F1Construction
/-- Vertex-class sizes `|U_0|, ..., |U_r|` for `F_1(n, r, i, j)`: class `i` has size `1`,
class `j` has size `⌊(n - 1) / r⌋`, and the remaining `r - 1` classes partition
`n - 1 - ⌊(n - 1) / r⌋` as equally as possible. -/
def f1Sizes (n r : ℕ) (i j k : Fin (r + 1)) : ℕ :=
  if k = i then 1
  else if k = j then (n - 1) / r
  else (n - 1) / r +
    if #(Finset.univ.filter fun m : Fin (r + 1) ↦ m < k ∧ m ≠ i ∧ m ≠ j) < (n - 1) % r
    then 1 else 0

/-- Definitional expansion of `f1Sizes`. -/
theorem f1Sizes_def (n r : ℕ) (i j k : Fin (r + 1)) :
    f1Sizes n r i j k =
      if k = i then 1
      else if k = j then (n - 1) / r
      else (n - 1) / r +
        if #(Finset.univ.filter fun m : Fin (r + 1) ↦ m < k ∧ m ≠ i ∧ m ≠ j) < (n - 1) % r
        then 1 else 0 := rfl

@[simp]
theorem f1Sizes_at_fst (n r : ℕ) (i j : Fin (r + 1)) : f1Sizes n r i j i = 1 := by
  simp [f1Sizes]

@[simp]
theorem f1Sizes_at_snd (n r : ℕ) {i j : Fin (r + 1)} (hij : i ≠ j) :
    f1Sizes n r i j j = (n - 1) / r := by
  simp [f1Sizes, hij.symm]

/-- Every non-singleton part `k ≠ i` of `F_1(n, r, i, j)` has size at most `⌊(n - 1) / r⌋ + 1`. -/
theorem f1Sizes_le_div_add_one {n r : ℕ} {i j : Fin (r + 1)} (hij : i ≠ j) (k : Fin (r + 1))
    (hki : k ≠ i) : f1Sizes n r i j k ≤ (n - 1) / r + 1 := by
  by_cases hkj : k = j
  · subst hkj; rw [f1Sizes_at_snd n r hij]; omega
  · simp only [f1Sizes, hki, ↓reduceIte, hkj]; split_ifs <;> omega

/-- Total number of vertices across all `r + 1` classes of `F_1(n, r, i, j)` equals `n`. -/
theorem sum_f1Sizes {n r : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r) {i j : Fin (r + 1)} (hij : i ≠ j) :
    ∑ k : Fin (r + 1), f1Sizes n r i j k = n := by
  let R : Finset (Fin (r + 1)) := Finset.univ.filter fun k : Fin (r + 1) ↦ k ≠ i ∧ k ≠ j
  have hR_eq : R = (Finset.univ.erase i).erase j := by ext k; simp [R, and_comm]
  have hR_card : #R = r - 1 := by
    have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
    rw [hR_eq, Finset.card_erase_of_mem hj_mem, Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ, Fintype.card_fin]; omega
  have hi_R : i ∉ R := fun h ↦ (Finset.mem_filter.mp h).2.1 rfl
  have hj_R : j ∉ R := fun h ↦ (Finset.mem_filter.mp h).2.2 rfl
  have huniv_eq : insert i (insert j R) = (Finset.univ : Finset (Fin (r + 1))) := by
    ext k; simp only [Finset.mem_insert, R, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    tauto
  have hR_sum : ∑ k ∈ R, f1Sizes n r i j k = (r - 1) * ((n - 1) / r) + (n - 1) % r := by
    have hcongr : ∑ k ∈ R, f1Sizes n r i j k =
        ∑ k ∈ R, ((n - 1) / r +
          if #(Finset.univ.filter fun m : Fin (r + 1) ↦ m < k ∧ m ≠ i ∧ m ≠ j) < (n - 1) % r
          then 1 else 0) :=
      Finset.sum_congr rfl fun k hk ↦ by
        have hk' := (Finset.mem_filter.mp hk).2; simp [f1Sizes, hk'.1, hk'.2]
    rw [hcongr, Finset.sum_add_distrib, Finset.sum_const, hR_card, smul_eq_mul]
    congr 1
    let eR : Fin #R ≃o R := R.orderIsoOfFin rfl
    have he_rank : ∀ a : Fin #R,
        #(Finset.univ.filter fun m : Fin (r + 1) ↦ m < (eR a).1 ∧ m ≠ i ∧ m ≠ j) = a.1 := by
      intro a
      have hset : (Finset.univ.filter fun m : Fin (r + 1) ↦ m < (eR a).1 ∧ m ≠ i ∧ m ≠ j) =
          Finset.univ.map ⟨fun b : Fin a.1 ↦ (eR ⟨b.1, b.isLt.trans a.isLt⟩).1,
            fun _ _ hEq ↦ Fin.ext (Fin.mk.inj (eR.injective (Subtype.ext hEq)))⟩ := by
        ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
        constructor
        · rintro ⟨hm_lt, hmi, hmj⟩
          have hmR : m ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ m, hmi, hmj⟩
          let b := eR.symm ⟨m, hmR⟩
          have hba : b < a := by
            rw [← eR.lt_iff_lt]; change eR (eR.symm ⟨m, hmR⟩) < eR a
            rw [eR.apply_symm_apply]; exact hm_lt
          exact ⟨⟨b.1, hba⟩, by change (eR (eR.symm ⟨m, hmR⟩)).1 = m; simp⟩
        · rintro ⟨b, rfl⟩
          have hmem := (Finset.mem_filter.mp (eR ⟨b.1, b.isLt.trans a.isLt⟩).2).2
          exact ⟨eR.strictMono (Fin.lt_def.mpr b.isLt), hmem.1, hmem.2⟩
      rw [hset, Finset.card_map, Finset.card_univ, Fintype.card_fin]
    have hsum_ite : ∑ k ∈ R,
        (if #(Finset.univ.filter fun m : Fin (r + 1) ↦ m < k ∧ m ≠ i ∧ m ≠ j) < (n - 1) % r
         then 1 else 0) =
        ∑ a : Fin #R, (if a.1 < (n - 1) % r then 1 else 0) := by
      rw [← Finset.sum_coe_sort R]
      exact (Fintype.sum_equiv eR.toEquiv
        (fun a : Fin #R ↦ if a.1 < (n - 1) % r then 1 else 0)
        (fun k : ↥R ↦
          if #(Finset.univ.filter fun m : Fin (r + 1) ↦ m < k.1 ∧ m ≠ i ∧ m ≠ j) < (n - 1) % r
          then 1 else 0)
        fun a ↦ by dsimp only [RelIso.coe_fn_toEquiv]; simp only [he_rank a]).symm
    rw [hsum_ite, Finset.sum_ite, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul,
      mul_one, mul_zero, add_zero]
    have hmod_le : (n - 1) % r ≤ #R := by
      have hmod_lt := Nat.mod_lt (n - 1) hr; rw [hR_card]; omega
    have hfilt : (Finset.univ.filter fun a : Fin #R ↦ a.1 < (n - 1) % r) =
        Finset.univ.map ⟨fun x : Fin ((n - 1) % r) ↦ ⟨x.1, x.isLt.trans_le hmod_le⟩,
          fun _ _ h ↦ Fin.ext (Fin.mk.inj h)⟩ := by
      ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
      exact ⟨fun ha ↦ ⟨⟨a.1, ha⟩, Fin.ext rfl⟩, fun ⟨x, hx⟩ ↦ hx ▸ x.isLt⟩
    rw [hfilt, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hsplit : ∑ k : Fin (r + 1), f1Sizes n r i j k =
      f1Sizes n r i j i + f1Sizes n r i j j + ∑ k ∈ R, f1Sizes n r i j k := by
    rw [← huniv_eq, Finset.sum_insert (fun h ↦ (Finset.mem_insert.mp h).elim hij hi_R),
      Finset.sum_insert hj_R, add_assoc]
  rw [hsplit, f1Sizes_at_fst, f1Sizes_at_snd n r hij, hR_sum]
  have hmul : (n - 1) / r + (r - 1) * ((n - 1) / r) = r * ((n - 1) / r) := by
    calc (n - 1) / r + (r - 1) * ((n - 1) / r) = (1 + (r - 1)) * ((n - 1) / r) := by ring
      _ = r * ((n - 1) / r) := by rw [Nat.add_sub_of_le hr]
  have hdiv : r * ((n - 1) / r) + (n - 1) % r = n - 1 := Nat.div_add_mod (n - 1) r
  omega

/-- Extremal ordered graph `F_1(n, r, i, j)`: consecutive interval blocks `U_0 < ⋯ < U_r` of
sizes `f1Sizes n r i j`, complete `r`-partite outside `U_i`, and `U_i` joined to every class except
`U_j`. -/
def F1Graph {n r : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r) (i j : Fin (r + 1)) (hij : i ≠ j) :
    SimpleGraph (Fin n) where
  Adj u v :=
    let p := fun w : Fin n ↦
      intervalPart (f1Sizes n r i j) (Fin.cast (sum_f1Sizes hn hr hij).symm w)
    p u ≠ p v ∧ ¬ ((p u = i ∧ p v = j) ∨ (p u = j ∧ p v = i))
  symm := ⟨fun _ _ ⟨hne, hno⟩ ↦ ⟨hne.symm, fun h ↦ hno (h.elim (fun ⟨a, b⟩ ↦ Or.inr ⟨b, a⟩)
    (fun ⟨a, b⟩ ↦ Or.inl ⟨b, a⟩))⟩⟩
  loopless := ⟨fun _ ⟨h, _⟩ ↦ h rfl⟩

/-- Adjacency in `F1Graph` is decidable. -/
instance instDecidableRelF1GraphAdj {n r : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r) (i j : Fin (r + 1))
    (hij : i ≠ j) : DecidableRel (F1Graph hn hr i j hij).Adj :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ ∧ _))

/-- Definitional expansion of `F1Graph`. -/
theorem F1Graph_def {n r : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r) (i j : Fin (r + 1)) (hij : i ≠ j) :
    F1Graph hn hr i j hij =
      { Adj := fun u v ↦
          let p := fun w : Fin n ↦
            intervalPart (f1Sizes n r i j) (Fin.cast (sum_f1Sizes hn hr hij).symm w)
          p u ≠ p v ∧ ¬ ((p u = i ∧ p v = j) ∨ (p u = j ∧ p v = i))
        symm := ⟨fun _ _ ⟨hne, hno⟩ ↦ ⟨hne.symm, fun h ↦ hno (h.elim (fun ⟨a, b⟩ ↦ Or.inr ⟨b, a⟩)
          (fun ⟨a, b⟩ ↦ Or.inl ⟨b, a⟩))⟩⟩
        loopless := ⟨fun _ ⟨h, _⟩ ↦ h rfl⟩ } := rfl

/-- Adjacency characterization for `F1Graph`. -/
@[simp, grind =]
theorem F1Graph_adj {n r : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r) (i j : Fin (r + 1)) (hij : i ≠ j)
    (u v : Fin n) :
    (F1Graph hn hr i j hij).Adj u v ↔
      let p := fun w : Fin n ↦
        intervalPart (f1Sizes n r i j) (Fin.cast (sum_f1Sizes hn hr hij).symm w)
      p u ≠ p v ∧ ¬ ((p u = i ∧ p v = j) ∨ (p u = j ∧ p v = i)) := Iff.rfl

/-- The unique vertex `u` in the singleton color class `U_i` of `F1Graph hn hr i j hij`. -/
def f1Singleton {n r : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r) {i j : Fin (r + 1)} (hij : i ≠ j) : Fin n :=
  Fin.cast (sum_f1Sizes hn hr hij)
    (intervalSigmaEquiv (f1Sizes n r i j) ⟨i, ⟨0, by simp [f1Sizes_at_fst]⟩⟩)

/-- Definitional expansion of `f1Singleton`. -/
theorem f1Singleton_def {n r : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r) {i j : Fin (r + 1)} (hij : i ≠ j) :
    f1Singleton hn hr hij = Fin.cast (sum_f1Sizes hn hr hij)
      (intervalSigmaEquiv (f1Sizes n r i j) ⟨i, ⟨0, by simp [f1Sizes_at_fst]⟩⟩) := rfl

private lemma part_f1Singleton {n r : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r) {i j : Fin (r + 1)}
    (hij : i ≠ j) :
    intervalPart (f1Sizes n r i j)
      (Fin.cast (sum_f1Sizes hn hr hij).symm (f1Singleton hn hr hij)) = i := by
  simp [f1Singleton]

private lemma eq_f1Singleton_iff_part_eq {n r : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r) {i j : Fin (r + 1)}
    (hij : i ≠ j) (w : Fin n) :
    intervalPart (f1Sizes n r i j) (Fin.cast (sum_f1Sizes hn hr hij).symm w) = i ↔
      w = f1Singleton hn hr hij := by
  constructor
  · intro hw
    have hlo_hi := (intervalPart_eq_iff (f1Sizes n r i j) _ i).mp hw
    rw [f1Sizes_at_fst] at hlo_hi
    have hval : (w : ℕ) = intervalPrefixSum (f1Sizes n r i j) i := by
      change (Fin.cast (sum_f1Sizes hn hr hij).symm w : ℕ) = _; omega
    exact Fin.ext (by simpa [f1Singleton, intervalSigmaEquiv_apply_val] using hval)
  · rintro rfl; exact part_f1Singleton hn hr hij

/-- Exact minimum degree of `F1Graph hn hr i j hij`, equal to `n - 1 - ⌊(n - 1) / r⌋`. -/
theorem minDegree_F1Graph {n r : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r) (i j : Fin (r + 1)) (hij : i ≠ j) :
    (F1Graph hn hr i j hij).minDegree = n - 1 - (n - 1) / r := by
  let G := F1Graph hn hr i j hij
  let s := f1Sizes n r i j
  let e : Fin n ≃ Fin (∑ k : Fin (r + 1), s k) := Fin.castOrderIso (sum_f1Sizes hn hr hij).symm
  let p : Fin n → Fin (r + 1) := fun w ↦ intervalPart s (e w)
  have hblock_card : ∀ k : Fin (r + 1), #(Finset.univ.filter fun w : Fin n ↦ p w = k) = s k :=
    fun k ↦ by
      have hEq : Finset.univ.filter (fun w : Fin n ↦ p w = k) =
          (intervalBlock s k).map e.symm.toEmbedding := by
        ext w
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, mem_intervalBlock,
          Equiv.coe_toEmbedding]
        exact ⟨fun hw ↦ ⟨e w, hw, by simp⟩, fun ⟨x, hx, hxw⟩ ↦ by simpa [p, ← hxw] using hx⟩
      rw [hEq, Finset.card_map, card_intervalBlock]
  have hcard_ij : #(Finset.univ.filter fun w : Fin n ↦ p w = i ∨ p w = j) =
      1 + (n - 1) / r := by
    have hdisj : Disjoint (Finset.univ.filter fun w : Fin n ↦ p w = i)
        (Finset.univ.filter fun w : Fin n ↦ p w = j) :=
      Finset.disjoint_filter.mpr fun _ _ h₁ h₂ ↦ hij (h₁.symm.trans h₂)
    have hunion : (Finset.univ.filter fun w : Fin n ↦ p w = i ∨ p w = j) =
        (Finset.univ.filter fun w : Fin n ↦ p w = i) ∪
          (Finset.univ.filter fun w : Fin n ↦ p w = j) := by ext w; simp [Finset.mem_union]
    rw [hunion, Finset.card_union_of_disjoint hdisj, hblock_card i, hblock_card j]
    change f1Sizes n r i j i + f1Sizes n r i j j = _
    rw [f1Sizes_at_fst, f1Sizes_at_snd n r hij]
  have hdeg_ij : ∀ v : Fin n, (p v = i ∨ p v = j) → G.degree v = n - 1 - (n - 1) / r := by
    intro v hvij
    rw [← G.card_neighborFinset_eq_degree]
    have hcompl : G.neighborFinset v =
        (Finset.univ.filter fun w : Fin n ↦ p w = i ∨ p w = j)ᶜ := by
      ext w; simp only [mem_neighborFinset, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ,
        true_and]
      change p v ≠ p w ∧ ¬ ((p v = i ∧ p w = j) ∨ (p v = j ∧ p w = i)) ↔ ¬ (p w = i ∨ p w = j)
      rcases hvij with hvi | hvj
      · rw [hvi]
        exact ⟨fun ⟨hne, hno⟩ hw ↦ hw.elim (fun a ↦ hne a.symm) (fun a ↦ hno (Or.inl ⟨rfl, a⟩)),
          fun hno ↦ ⟨fun h ↦ hno (Or.inl h.symm), fun h ↦ h.elim (fun ⟨_, a⟩ ↦ hno (Or.inr a))
            (fun ⟨a, _⟩ ↦ hij a)⟩⟩
      · rw [hvj]
        exact ⟨fun ⟨hne, hno⟩ hw ↦ hw.elim (fun a ↦ hno (Or.inr ⟨rfl, a⟩)) (fun a ↦ hne a.symm),
          fun hno ↦ ⟨fun h ↦ hno (Or.inr h.symm), fun h ↦ h.elim (fun ⟨a, _⟩ ↦ hij a.symm)
            (fun ⟨_, a⟩ ↦ hno (Or.inl a))⟩⟩
    rw [hcompl, Finset.card_compl, Fintype.card_fin, hcard_ij]; omega
  have hdeg_ge : ∀ v : Fin n, n - 1 - (n - 1) / r ≤ G.degree v := fun v ↦ by
    by_cases hvij : p v = i ∨ p v = j
    · exact (hdeg_ij v hvij).ge
    · push Not at hvij
      rw [← G.card_neighborFinset_eq_degree]
      have hsub : G.neighborFinset v = (Finset.univ.filter fun w : Fin n ↦ p w = p v)ᶜ := by
        ext w; simp only [mem_neighborFinset, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ,
          true_and]
        change p v ≠ p w ∧ ¬ ((p v = i ∧ p w = j) ∨ (p v = j ∧ p w = i)) ↔ p w ≠ p v
        exact ⟨fun ⟨h, _⟩ ↦ h.symm, fun h ↦
          ⟨h.symm, fun hbad ↦ hbad.elim (fun ⟨a, _⟩ ↦ hvij.1 a) (fun ⟨a, _⟩ ↦ hvij.2 a)⟩⟩
      rw [hsub, Finset.card_compl, Fintype.card_fin, hblock_card (p v)]
      have hle : s (p v) ≤ (n - 1) / r + 1 := f1Sizes_le_div_add_one (n := n) hij (p v) hvij.1
      omega
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  refine le_antisymm ?_ ?_
  · calc G.minDegree ≤ G.degree (f1Singleton hn hr hij) := G.minDegree_le_degree _
      _ = n - 1 - (n - 1) / r := hdeg_ij _ (Or.inl (part_f1Singleton hn hr hij))
  · obtain ⟨v, hv⟩ := G.exists_minimal_degree_vertex; rw [hv]; exact hdeg_ge v

/-- Quantitative minimum-degree lower bound
`(1 - 1 / r) * n - 1 < (F1Graph hn hr i j hij).minDegree`. -/
theorem minDegree_F1Graph_gt {n r : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r) (i j : Fin (r + 1))
    (hij : i ≠ j) :
    (1 - 1 / (r : ℝ)) * (n : ℝ) - 1 < ((F1Graph hn hr i j hij).minDegree : ℝ) := by
  rw [minDegree_F1Graph hn hr i j hij]
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hdiv_nat : (n - 1) / r ≤ n - 1 := Nat.div_le_self (n - 1) r
  have hmul_nat : r * ((n - 1) / r) ≤ n - 1 := Nat.mul_div_le (n - 1) r
  have hdiv_real : (((n - 1) / r : ℕ) : ℝ) ≤ ((n : ℝ) - 1) / (r : ℝ) := by
    rw [le_div_iff₀ hr_pos, mul_comm]
    have hcast : ((r * ((n - 1) / r) : ℕ) : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast hmul_nat
    rwa [Nat.cast_mul, Nat.cast_sub hn, Nat.cast_one] at hcast
  have hsub_cast : ((n - 1 - (n - 1) / r : ℕ) : ℝ) =
      (n : ℝ) - 1 - (((n - 1) / r : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub hn, Nat.cast_one]
  rw [hsub_cast]
  have hinv_pos : (0 : ℝ) < 1 / (r : ℝ) := one_div_pos.mpr hr_pos
  have hid : (n : ℝ) - 1 - ((n : ℝ) - 1) / (r : ℝ) =
      (1 - 1 / (r : ℝ)) * (n : ℝ) - 1 + 1 / (r : ℝ) := by
    field_simp [hr_pos.ne']; ring
  linarith

/-- If `i ≠ j` witness `HasLocalBarrier H` with `r = H.intervalChromaticNumber`, then no
ordered copy of `H` in `F1Graph hn hr i j hij` covers the singleton vertex `f1Singleton hn hr hij`;
hence `F1Graph` has neither an ordered `H`-cover nor a perfect ordered `H`-tiling. -/
theorem not_hasOrderedCover_F1Graph {h n : ℕ} {H : SimpleGraph (Fin h)} (hn : 1 ≤ n)
    (hr : 1 ≤ H.intervalChromaticNumber)
    {i j : Fin (H.intervalChromaticNumber + 1)} (hij : i ≠ j)
    (hwit : ∀ (c : Fin h → Fin (H.intervalChromaticNumber + 1)) (v : Fin h),
      H.IsMonotoneIntervalColoring c → (Finset.univ.filter fun u ↦ c u = i) = {v} →
      ∃ w : Fin h, c w = j ∧ H.Adj v w) :
    (∀ f : H.OrderedCopy (F1Graph hn hr i j hij), f1Singleton hn hr hij ∉ Set.range f) ∧
    ¬ H.HasOrderedCover (F1Graph hn hr i j hij) ∧
    ¬ H.HasPerfectOrderedTiling (F1Graph hn hr i j hij) := by
  let G := F1Graph hn hr i j hij
  let s := f1Sizes n H.intervalChromaticNumber i j
  let p : Fin n → Fin (H.intervalChromaticNumber + 1) :=
    fun w ↦ intervalPart s (Fin.cast (sum_f1Sizes hn hr hij).symm w)
  have hp_col : G.IsMonotoneIntervalColoring p :=
    isMonotoneIntervalColoring_iff.mpr
      ⟨fun _ _ huv ↦ monotone_intervalPart s (Fin.le_iff_val_le_val.mpr huv),
        fun u v hadj ↦ (F1Graph_adj hn hr i j hij u v).mp hadj |>.1⟩
  have hno_copy : ∀ f : H.OrderedCopy G, f1Singleton hn hr hij ∉ Set.range f := by
    rintro f ⟨v, hfv⟩
    have hfib : (Finset.univ.filter fun u : Fin h ↦ (p ∘ f) u = i) = {v} := by
      rw [filter_eq_singleton_iff_loc]
      intro u; dsimp only [Function.comp_apply]
      rw [eq_f1Singleton_iff_part_eq hn hr hij (f u), ← hfv]
      exact f.injective.eq_iff
    obtain ⟨w, hw_col, hadj⟩ := hwit (p ∘ f) v (hp_col.comp_orderedCopy f) hfib
    have hGadj := (F1Graph_adj hn hr i j hij (f v) (f w)).mp (f.map_adj hadj)
    exact hGadj.2 (Or.inl ⟨by rw [hfv]; exact part_f1Singleton hn hr hij, hw_col⟩)
  have hno_cov : ¬ H.HasOrderedCover G := fun hcov ↦ by
    obtain ⟨f, hf⟩ := hasOrderedCover_iff.mp hcov (f1Singleton hn hr hij)
    exact hno_copy f hf
  exact ⟨hno_copy, hno_cov, fun htil ↦ hno_cov htil.hasOrderedCover⟩

/-- Lower bound on the ordered cover threshold under a local barrier: if `HasLocalBarrier H`
and `1 ≤ n`, then `δ_{cov}(H, n) > (1 - 1 / χ_<(H)) * n`. -/
theorem orderedCoverThreshold_gt_of_hasLocalBarrier {h n : ℕ} {H : SimpleGraph (Fin h)}
    (hn : 1 ≤ n) (hbar : HasLocalBarrier H) :
    (1 - 1 / (H.intervalChromaticNumber : ℝ)) * (n : ℝ) < (orderedCoverThreshold H n : ℝ) := by
  have hχ2 : 2 ≤ H.intervalChromaticNumber := two_le_intervalChromaticNumber_of_hasLocalBarrier hbar
  have hr : 1 ≤ H.intervalChromaticNumber := by omega
  rcases hasLocalBarrier_iff.mp hbar with ⟨i, j, hij, hwit⟩
  have hlt : (F1Graph hn hr i j hij).minDegree < orderedCoverThreshold H n :=
    lt_orderedCoverThreshold_of_not_hasOrderedCover le_rfl
      (not_hasOrderedCover_F1Graph hn hr hij hwit).2.1
  have hreal : ((F1Graph hn hr i j hij).minDegree : ℝ) + 1 ≤ (orderedCoverThreshold H n : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt hlt
  linarith [minDegree_F1Graph_gt hn hr i j hij]

/-- Lower bound on the ordered tiling threshold under a local barrier: if `HasLocalBarrier H`
and `1 ≤ n`, then `δ_<(H, n) > (1 - 1 / χ_<(H)) * n`. -/
theorem orderedTilingThreshold_gt_of_hasLocalBarrier {h n : ℕ} {H : SimpleGraph (Fin h)}
    (hn : 1 ≤ n) (hbar : HasLocalBarrier H) :
    (1 - 1 / (H.intervalChromaticNumber : ℝ)) * (n : ℝ) < (orderedTilingThreshold H n : ℝ) := by
  have hle : (orderedCoverThreshold H n : ℝ) ≤ (orderedTilingThreshold H n : ℝ) := by
    exact_mod_cast orderedCoverThreshold_le_orderedTilingThreshold H n
  exact (orderedCoverThreshold_gt_of_hasLocalBarrier hn hbar).trans_le hle

end F1Construction

/-! ### 3. Extremal construction `F2Graph` (`\label{ex2}`, Lemma 2.4, Corollary `\label{ex2col}`) -/

section F2Construction
/-- Part size `ℓ := ⌊n / χ_cr^*(H) + 1⌋` of the large parts in `F_2(H, n)`. -/
noncomputable def f2PartSize {h : ℕ} (H : SimpleGraph (Fin h)) (n : ℕ) : ℕ :=
  Nat.floor ((n : ℝ) / H.orderedCriticalChromaticNumber + 1)

/-- Definitional expansion of `f2PartSize`. -/
theorem f2PartSize_def {h : ℕ} (H : SimpleGraph (Fin h)) (n : ℕ) :
    f2PartSize H n = Nat.floor ((n : ℝ) / H.orderedCriticalChromaticNumber + 1) := rfl

/-- Number of parts `k := ⌈n / ℓ⌉ = (n + ℓ - 1) / ℓ` in `F_2(H, n)`. -/
noncomputable def f2NumParts {h : ℕ} (H : SimpleGraph (Fin h)) (n : ℕ) : ℕ :=
  (n + f2PartSize H n - 1) / f2PartSize H n

/-- Definitional expansion of `f2NumParts`. -/
theorem f2NumParts_def {h : ℕ} (H : SimpleGraph (Fin h)) (n : ℕ) :
    f2NumParts H n = (n + f2PartSize H n - 1) / f2PartSize H n := rfl

/-- Part sizes of `F_2(H, n)`: part `0` has size `n - (k - 1) * ℓ ≤ ℓ`, and parts `i > 0` have
size `ℓ`. -/
noncomputable def f2Sizes {h : ℕ} (H : SimpleGraph (Fin h)) (n : ℕ)
    (i : Fin (f2NumParts H n)) : ℕ :=
  if i.1 = 0 then n - (f2NumParts H n - 1) * f2PartSize H n else f2PartSize H n

/-- Definitional expansion of `f2Sizes`. -/
theorem f2Sizes_def {h : ℕ} (H : SimpleGraph (Fin h)) (n : ℕ) (i : Fin (f2NumParts H n)) :
    f2Sizes H n i =
      if i.1 = 0 then n - (f2NumParts H n - 1) * f2PartSize H n else f2PartSize H n := rfl

private lemma f2PartSize_bounds {h n : ℕ} {H : SimpleGraph (Fin h)}
    (hχ : 2 ≤ H.intervalChromaticNumber) (hn : 1 ≤ n) :
    1 ≤ f2PartSize H n ∧ f2PartSize H n ≤ n ∧
      (n : ℝ) / H.orderedCriticalChromaticNumber < (f2PartSize H n : ℝ) := by
  have hcr1 : 1 < H.orderedCriticalChromaticNumber := by
    have hr : (2 : ℝ) ≤ (H.intervalChromaticNumber : ℝ) := by exact_mod_cast hχ
    linarith [intervalChromaticNumber_sub_one_lt_orderedCriticalChromaticNumber hχ]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hdiv_pos : 0 < (n : ℝ) / H.orderedCriticalChromaticNumber := by positivity
  have hdiv_lt : (n : ℝ) / H.orderedCriticalChromaticNumber < (n : ℝ) :=
    div_lt_self hn_pos hcr1
  have h1 : 1 ≤ f2PartSize H n := by rw [f2PartSize_def, Nat.one_le_floor_iff]; linarith
  have h2 : f2PartSize H n ≤ n := by
    by_contra hgt; push Not at hgt
    have hle : ((n + 1 : ℕ) : ℝ) ≤ (f2PartSize H n : ℝ) := by exact_mod_cast hgt
    have hfl : (f2PartSize H n : ℝ) ≤ (n : ℝ) / H.orderedCriticalChromaticNumber + 1 :=
      Nat.floor_le (by positivity)
    push_cast at hle; linarith [hfl, hdiv_lt]
  have h3 : (n : ℝ) / H.orderedCriticalChromaticNumber < (f2PartSize H n : ℝ) := by
    have hlt := Nat.lt_floor_add_one ((n : ℝ) / H.orderedCriticalChromaticNumber + 1)
    change (n : ℝ) / H.orderedCriticalChromaticNumber + 1 < (f2PartSize H n : ℝ) + 1 at hlt
    linarith
  exact ⟨h1, h2, h3⟩

private lemma f2NumParts_bounds {h n : ℕ} {H : SimpleGraph (Fin h)}
    (hχ : 2 ≤ H.intervalChromaticNumber) (hn : 1 ≤ n) :
    1 ≤ f2NumParts H n ∧
      (f2NumParts H n - 1) * f2PartSize H n < n ∧
      n ≤ f2NumParts H n * f2PartSize H n := by
  obtain ⟨hℓ1, _, _⟩ := f2PartSize_bounds hχ hn
  set ℓ := f2PartSize H n; set k := f2NumParts H n
  have hk1 : 1 ≤ k := by change 1 ≤ (n + ℓ - 1) / ℓ; rw [Nat.le_div_iff_mul_le hℓ1]; omega
  have hrem := Nat.mod_lt (n + ℓ - 1) hℓ1
  have hdiv : ℓ * k + (n + ℓ - 1) % ℓ = n + ℓ - 1 := Nat.div_add_mod (n + ℓ - 1) ℓ
  have hmul_sub : (k - 1) * ℓ + ℓ = ℓ * k := by
    calc (k - 1) * ℓ + ℓ = k * ℓ := by rw [← Nat.add_one_mul, Nat.sub_add_cancel hk1]
      _ = ℓ * k := mul_comm k ℓ
  have hk_lt : (k - 1) * ℓ < n := by omega
  have hk_le : n ≤ k * ℓ := by rw [mul_comm]; omega
  exact ⟨hk1, hk_lt, hk_le⟩

/-- Total number of vertices in `F_2(H, n)` equals `n`. -/
theorem sum_f2Sizes {h n : ℕ} {H : SimpleGraph (Fin h)}
    (hχ : 2 ≤ H.intervalChromaticNumber) (hn : 1 ≤ n) :
    ∑ i : Fin (f2NumParts H n), f2Sizes H n i = n := by
  obtain ⟨hk1, hk_lt, _⟩ := f2NumParts_bounds hχ hn
  let i₀ : Fin (f2NumParts H n) := ⟨0, hk1⟩
  have hsplit := (Finset.add_sum_erase Finset.univ (f2Sizes H n) (Finset.mem_univ i₀)).symm
  have h0 : f2Sizes H n i₀ = n - (f2NumParts H n - 1) * f2PartSize H n := by simp [f2Sizes, i₀]
  have hcongr : ∑ i ∈ Finset.univ.erase i₀, f2Sizes H n i =
      ∑ _i ∈ Finset.univ.erase i₀, f2PartSize H n :=
    Finset.sum_congr rfl fun i hi ↦ by
      have hne : i.1 ≠ 0 := fun h0' ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h0')
      simp [f2Sizes, hne]
  rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i₀),
    Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsplit
  rw [hsplit, h0]; omega

/-- Extremal complete `⌈n / ℓ⌉`-partite unordered graph `F_2(H, n)` with part sizes
`f2Sizes H n`. -/
noncomputable def F2Graph {h : ℕ} (H : SimpleGraph (Fin h)) (n : ℕ) :
    SimpleGraph (Σ i : Fin (f2NumParts H n), Fin (f2Sizes H n i)) :=
  completeMultipartiteGraph (fun i : Fin (f2NumParts H n) ↦ Fin (f2Sizes H n i))

/-- Decidable adjacency for `F2Graph H n`. -/
noncomputable instance instDecidableRelF2GraphAdj {h : ℕ} (H : SimpleGraph (Fin h)) (n : ℕ) :
    DecidableRel (F2Graph H n).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u.1 ≠ v.1))

/-- Definitional expansion of `F2Graph`. -/
theorem F2Graph_def {h : ℕ} (H : SimpleGraph (Fin h)) (n : ℕ) :
    F2Graph H n =
      completeMultipartiteGraph (fun i : Fin (f2NumParts H n) ↦ Fin (f2Sizes H n i)) := rfl

@[simp, grind =]
theorem F2Graph_adj {h : ℕ} (H : SimpleGraph (Fin h)) (n : ℕ)
    (u v : Σ i : Fin (f2NumParts H n), Fin (f2Sizes H n i)) :
    (F2Graph H n).Adj u v ↔ u.1 ≠ v.1 := Iff.rfl

private lemma f2Sizes_pos {h n : ℕ} {H : SimpleGraph (Fin h)}
    (hχ : 2 ≤ H.intervalChromaticNumber) (hn : 1 ≤ n) (i : Fin (f2NumParts H n)) :
    0 < f2Sizes H n i := by
  obtain ⟨hℓ1, _, _⟩ := f2PartSize_bounds hχ hn
  obtain ⟨_, hk_lt, _⟩ := f2NumParts_bounds hχ hn
  dsimp only [f2Sizes]; split_ifs <;> omega

private lemma f2Sizes_zero_le {h n : ℕ} {H : SimpleGraph (Fin h)}
    (hχ : 2 ≤ H.intervalChromaticNumber) (hn : 1 ≤ n) :
    f2Sizes H n ⟨0, (f2NumParts_bounds hχ hn).1⟩ ≤ f2PartSize H n := by
  obtain ⟨hk1, _, hk_le⟩ := f2NumParts_bounds hχ hn
  have hmul : (f2NumParts H n - 1) * f2PartSize H n + f2PartSize H n =
      f2NumParts H n * f2PartSize H n := by
    rw [← Nat.add_one_mul, Nat.sub_add_cancel hk1]
  simp only [f2Sizes, ↓reduceIte]; omega

/-- Exact minimum degree `(F2Graph H n).minDegree = n - ℓ` where `ℓ = f2PartSize H n`. -/
theorem minDegree_F2Graph {h n : ℕ} {H : SimpleGraph (Fin h)}
    (hχ : 2 ≤ H.intervalChromaticNumber) (hn : 1 ≤ n) :
    (F2Graph H n).minDegree = n - f2PartSize H n := by
  obtain ⟨hk1, _, hk_le⟩ := f2NumParts_bounds hχ hn
  have hsum := sum_f2Sizes hχ hn
  have hpos := f2Sizes_pos hχ hn
  let G_ord := orderedCompleteMultipartite (f2Sizes H n)
  have he_iso : F2Graph H n ≃g G_ord := (orderedCompleteMultipartiteIso (f2Sizes H n)).symm
  have hmin_eq : (F2Graph H n).minDegree = G_ord.minDegree := SimpleGraph.Iso.minDegree_eq he_iso
  rw [hmin_eq, minDegree_orderedCompleteMultipartite hk1 hpos, hsum]
  congr 1
  by_cases hk2 : f2NumParts H n = 1
  · have hsup : Finset.univ.sup (f2Sizes H n) = f2Sizes H n ⟨0, hk1⟩ := by
      refine le_antisymm (Finset.sup_le fun i _ ↦ ?_) (Finset.le_sup (Finset.mem_univ _))
      rw [show i = ⟨0, hk1⟩ from Fin.ext (by omega)]
    have hn_eq_ℓ : f2Sizes H n ⟨0, hk1⟩ = n := by simp [f2Sizes, hk2]
    have hℓ_eq_n : f2PartSize H n = n := by
      have h1 := (f2PartSize_bounds hχ hn).2.1
      have h2 : n ≤ f2PartSize H n := by simpa [hk2, one_mul] using hk_le
      omega
    rw [hsup, hn_eq_ℓ, hℓ_eq_n]
  · have hk2' : 2 ≤ f2NumParts H n := by omega
    let i₁ : Fin (f2NumParts H n) := ⟨1, hk2'⟩
    refine le_antisymm (Finset.sup_le fun i _ ↦ ?_) ?_
    · by_cases hi0 : i.1 = 0
      · rw [show i = ⟨0, hk1⟩ from Fin.ext hi0]; exact f2Sizes_zero_le hχ hn
      · simp [f2Sizes, hi0]
    · have hi₁ : f2Sizes H n i₁ = f2PartSize H n := by simp [f2Sizes, i₁]
      rw [← hi₁]; exact Finset.le_sup (Finset.mem_univ i₁)

/-- Quantitative minimum-degree lower bound
`(1 - 1 / χ_cr^*(H)) * n - 1 ≤ (F2Graph H n).minDegree`. -/
theorem minDegree_F2Graph_ge {h n : ℕ} {H : SimpleGraph (Fin h)}
    (hχ : 2 ≤ H.intervalChromaticNumber) (hn : 1 ≤ n) :
    (1 - 1 / H.orderedCriticalChromaticNumber) * (n : ℝ) - 1 ≤
      ((F2Graph H n).minDegree : ℝ) := by
  rw [minDegree_F2Graph hχ hn]
  obtain ⟨_, hℓn, _⟩ := f2PartSize_bounds hχ hn
  have hcr_pos : 0 < H.orderedCriticalChromaticNumber := by
    have hr : (2 : ℝ) ≤ (H.intervalChromaticNumber : ℝ) := by exact_mod_cast hχ
    linarith [intervalChromaticNumber_sub_one_lt_orderedCriticalChromaticNumber hχ]
  have hfl : (f2PartSize H n : ℝ) ≤ (n : ℝ) / H.orderedCriticalChromaticNumber + 1 :=
    Nat.floor_le (by positivity)
  rw [Nat.cast_sub hℓn]
  have hid : (n : ℝ) - ((n : ℝ) / H.orderedCriticalChromaticNumber + 1) =
      (1 - 1 / H.orderedCriticalChromaticNumber) * (n : ℝ) - 1 := by
    field_simp [hcr_pos.ne']; ring
  linarith

/-- When `2 ≤ H.intervalChromaticNumber` and `1 ≤ n`, `F2Graph H n` is not a bottlegraph of `H`,
so there exist a part permutation `σ` and an interval labelling `φ` of `F2Graph H n` such that
`(F2Graph H n).map φ` has no perfect ordered `H`-tiling. -/
theorem exists_intervalLabelling_F2Graph_not_hasPerfectOrderedTiling {h n : ℕ}
    {H : SimpleGraph (Fin h)} (hχ : 2 ≤ H.intervalChromaticNumber) (hn : 1 ≤ n) :
    ∃ (σ : Equiv.Perm (Fin (f2NumParts H n)))
      (φ : (Σ i : Fin (f2NumParts H n), Fin (f2Sizes H n i)) ≃
        Fin (∑ i : Fin (f2NumParts H n), f2Sizes H n i)),
      IsIntervalLabelling (f2Sizes H n) σ φ ∧
      ¬ H.HasPerfectOrderedTiling ((F2Graph H n).map φ) := by
  have hnot_bot : ¬ H.IsBottlegraph (f2Sizes H n) := by
    intro hb
    obtain ⟨hk1, _, _⟩ := f2NumParts_bounds hχ hn
    obtain ⟨hℓ1, _, hdiv_lt⟩ := f2PartSize_bounds hχ hn
    by_cases hk2 : f2NumParts H n = 1
    · have hle := hb.intervalChromaticNumber_le; omega
    · have hk2' : 2 ≤ f2NumParts H n := by omega
      have hcr_eq := criticalChromaticNumber_completeMultipartite_bottlegraph hk2' ⟨0, hk1⟩
        (f2Sizes H n) hℓ1 (f2Sizes_pos hχ hn ⟨0, hk1⟩) (f2Sizes_zero_le hχ hn)
        fun i hi ↦ by simp [f2Sizes, show i.1 ≠ 0 from fun h0 ↦ hi (Fin.ext h0)]
      have hsum_cast : (∑ i : Fin (f2NumParts H n), (f2Sizes H n i : ℝ)) = (n : ℝ) := by
        exact_mod_cast sum_f2Sizes hχ hn
      rw [hsum_cast] at hcr_eq
      have hℓ_pos : (0 : ℝ) < (f2PartSize H n : ℝ) := by exact_mod_cast hℓ1
      have hcr_pos : 0 < H.orderedCriticalChromaticNumber := by
        have hr : (2 : ℝ) ≤ (H.intervalChromaticNumber : ℝ) := by exact_mod_cast hχ
        linarith [intervalChromaticNumber_sub_one_lt_orderedCriticalChromaticNumber hχ]
      have hlt_cr :
          (completeMultipartiteGraph fun i : Fin (f2NumParts H n) ↦
            Fin (f2Sizes H n i)).criticalChromaticNumber <
          H.orderedCriticalChromaticNumber := by
        rw [hcr_eq, div_lt_iff₀ hℓ_pos]
        linarith [(div_lt_iff₀ hcr_pos).mp hdiv_lt]
      exact not_le_of_gt hlt_cr (orderedCriticalChromaticNumber_le_of_isBottlegraph hχ hb)
  have hnot_simple : ¬ H.IsSimpleBottlegraph (f2Sizes H n) :=
    fun hs ↦ hnot_bot hs.isBottlegraph
  rw [isSimpleBottlegraph_iff_forall_intervalLabelling] at hnot_simple
  push Not at hnot_simple
  exact hnot_simple (f2NumParts_bounds hχ hn).1 (f2Sizes_pos hχ hn)

/-- Ordered-graph form on `Fin n` of `F_2(H, n)`: there exists an ordered graph `G` on `Fin n`
isomorphic to `F2Graph H n` with minimum degree `n - f2PartSize H n` admitting no perfect ordered
`H`-tiling. -/
theorem exists_F2OrderedGraph_not_hasPerfectOrderedTiling {h n : ℕ}
    {H : SimpleGraph (Fin h)} (hχ : 2 ≤ H.intervalChromaticNumber) (hn : 1 ≤ n) :
    ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      G.minDegree = n - f2PartSize H n ∧
      (1 - 1 / H.orderedCriticalChromaticNumber) * (n : ℝ) - 1 ≤ (G.minDegree : ℝ) ∧
      ¬ H.HasPerfectOrderedTiling G := by
  classical
  obtain ⟨_, φ, _, hnot⟩ := exists_intervalLabelling_F2Graph_not_hasPerfectOrderedTiling hχ hn
  let e : Fin (∑ i : Fin (f2NumParts H n), f2Sizes H n i) ≃o Fin n :=
    Fin.castOrderIso (sum_f2Sizes hχ hn)
  let G : SimpleGraph (Fin n) := ((F2Graph H n).map φ).map e.toEquiv
  have hiso : F2Graph H n ≃g G := (SimpleGraph.Iso.map e.toEquiv _).comp (SimpleGraph.Iso.map φ _)
  have hmin : G.minDegree = n - f2PartSize H n := by
    rw [← SimpleGraph.Iso.minDegree_eq hiso, minDegree_F2Graph hχ hn]
  have hmin_r : (1 - 1 / H.orderedCriticalChromaticNumber) * (n : ℝ) - 1 ≤ (G.minDegree : ℝ) := by
    rw [← SimpleGraph.Iso.minDegree_eq hiso]; exact minDegree_F2Graph_ge hχ hn
  have hno_til : ¬ H.HasPerfectOrderedTiling G := fun htil ↦
    hnot ((hasPerfectOrderedTiling_mapOrderIso_iff (H := H) e).mp htil)
  exact ⟨G, inferInstance, hmin, hmin_r, hno_til⟩

/-- Lower bound on `δ_<(H, n)` from `F_2(H, n)`: when `2 ≤ H.intervalChromaticNumber` and
`1 ≤ n`, `δ_<(H, n) ≥ δ(F_2(H, n)) + 1 ≥ (1 - 1 / χ_cr^*(H)) * n`. -/
theorem orderedTilingThreshold_ge_orderedCriticalChromaticNumber {h n : ℕ}
    {H : SimpleGraph (Fin h)} (hχ : 2 ≤ H.intervalChromaticNumber) (hn : 1 ≤ n) :
    (F2Graph H n).minDegree + 1 ≤ orderedTilingThreshold H n ∧
      (1 - 1 / H.orderedCriticalChromaticNumber) * (n : ℝ) ≤
        (orderedTilingThreshold H n : ℝ) := by
  obtain ⟨G, _, hmin, hmin_r, hno⟩ := exists_F2OrderedGraph_not_hasPerfectOrderedTiling hχ hn
  have hlt : G.minDegree < orderedTilingThreshold H n :=
    lt_orderedTilingThreshold_of_not_hasPerfectOrderedTiling le_rfl hno
  have hsucc : (F2Graph H n).minDegree + 1 ≤ orderedTilingThreshold H n := by
    rw [minDegree_F2Graph hχ hn, ← hmin]; exact Nat.succ_le_of_lt hlt
  have hreal : (G.minDegree : ℝ) + 1 ≤ (orderedTilingThreshold H n : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt hlt
  exact ⟨hsucc, by linarith⟩

end F2Construction

/-! ### 4. Extremal construction `F3Graph` (`\label{ex3}`, Lemma `\label{ex3lemma}`) -/

section F3Construction
/-- Balanced part sizes partitioning `n` into `m` parts as equally as possible:
`⌊n / m⌋ + 1` for the first `n % m` parts and `⌊n / m⌋` for the rest. -/
def f3Sizes (m n : ℕ) (i : Fin m) : ℕ :=
  n / m + if i.1 < n % m then 1 else 0

/-- Definitional expansion of `f3Sizes`. -/
theorem f3Sizes_def (m n : ℕ) (i : Fin m) :
    f3Sizes m n i = n / m + if i.1 < n % m then 1 else 0 := rfl

/-- The balanced `m`-partition sizes `f3Sizes m n` sum to `n` when `1 ≤ m`. -/
theorem sum_f3Sizes {m : ℕ} (hm : 1 ≤ m) (n : ℕ) : ∑ i : Fin m, f3Sizes m n i = n := by
  simp only [f3Sizes, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, Finset.sum_ite, mul_one, mul_zero, add_zero]
  have hmod_le : n % m ≤ m := (Nat.mod_lt n hm).le
  have hfilt : (Finset.univ.filter fun i : Fin m ↦ i.1 < n % m) =
      Finset.univ.map ⟨fun x : Fin (n % m) ↦ ⟨x.1, x.isLt.trans_le hmod_le⟩,
        fun _ _ h ↦ Fin.ext (Fin.mk.inj h)⟩ := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    exact ⟨fun hi ↦ ⟨⟨i.1, hi⟩, Fin.ext rfl⟩, fun ⟨x, hx⟩ ↦ hx ▸ x.isLt⟩
  rw [hfilt, Finset.card_map, Finset.card_univ, Fintype.card_fin, Nat.div_add_mod]

private lemma f3Sizes_zero_eq_ceil {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    f3Sizes m n ⟨0, hm⟩ = (n + m - 1) / m := by
  dsimp only [f3Sizes]
  by_cases hmod : n % m = 0
  · obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero hmod
    have hq_pos : 1 ≤ q := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hq; omega
    have h1 : n / m = q := by rw [hq, Nat.mul_div_cancel_left q hm]
    have h2 : (n + m - 1) / m = q := by
      have hrew : n + m - 1 = m * q + (m - 1) := by omega
      rw [hrew, Nat.mul_add_div hm, Nat.div_eq_of_lt (by omega : m - 1 < m), add_zero]
    simp [hmod, h1, h2]
  · have hmod_pos : 0 < n % m := Nat.pos_of_ne_zero hmod
    have hmod_lt : n % m < m := Nat.mod_lt n hm
    have hdiv_add : n = m * (n / m) + n % m := (Nat.div_add_mod n m).symm
    have h2 : (n + m - 1) / m = n / m + 1 := by
      have hrew : n + m - 1 = m * (n / m + 1) + (n % m - 1) := by rw [Nat.mul_add_one]; omega
      rw [hrew, Nat.mul_add_div hm, Nat.div_eq_of_lt (by omega : n % m - 1 < m), add_zero]
    simp [hmod_pos, h2]

private lemma f3Sizes_le_ceil {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (i : Fin m) :
    f3Sizes m n i ≤ (n + m - 1) / m := by
  rw [← f3Sizes_zero_eq_ceil hm hn]; dsimp only [f3Sizes]; split_ifs with h1 h2 <;> omega

private lemma minDegree_balanced_orderedCompleteMultipartite {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (orderedCompleteMultipartite (f3Sizes m n)).minDegree =
      (∑ i : Fin m, f3Sizes m n i) - (n + m - 1) / m := by
  set G := orderedCompleteMultipartite (f3Sizes m n)
  have h0_pos : 0 < f3Sizes m n ⟨0, hm⟩ := by
    rw [f3Sizes_zero_eq_ceil hm hn]; exact Nat.div_pos (by omega) hm
  let v₀ : Fin (∑ i : Fin m, f3Sizes m n i) :=
    intervalSigmaEquiv (f3Sizes m n) ⟨⟨0, hm⟩, ⟨0, h0_pos⟩⟩
  have hv₀_deg : G.degree v₀ = (∑ i : Fin m, f3Sizes m n i) - (n + m - 1) / m := by
    rw [degree_orderedCompleteMultipartite, intervalPart_intervalSigmaEquiv,
      f3Sizes_zero_eq_ceil hm hn]
  have : Nonempty (Fin (∑ i : Fin m, f3Sizes m n i)) := ⟨v₀⟩
  refine le_antisymm ((G.minDegree_le_degree v₀).trans_eq hv₀_deg) ?_
  obtain ⟨v, hv⟩ := G.exists_minimal_degree_vertex
  rw [hv, degree_orderedCompleteMultipartite]
  exact Nat.sub_le_sub_left (f3Sizes_le_ceil hm hn _) _

private lemma minDegree_balanced_orderedCompleteMultipartite_gt {m n : ℕ} (hm : 1 ≤ m)
    (hn : 1 ≤ n) :
    (1 - 1 / (m : ℝ)) * (n : ℝ) - 1 <
      ((orderedCompleteMultipartite (f3Sizes m n)).minDegree : ℝ) := by
  rw [minDegree_balanced_orderedCompleteMultipartite hm hn, sum_f3Sizes hm n]
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hnm : n ≤ m * n := Nat.le_mul_of_pos_left n hm
  have hlt_mul : n + m - 1 < m * (n + 1) := by rw [mul_add_one]; omega
  have hq_le : (n + m - 1) / m ≤ n := Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul hlt_mul)
  have hq_real : (((n + m - 1) / m : ℕ) : ℝ) < (n : ℝ) / (m : ℝ) + 1 := by
    have h2 : (m : ℝ) * (((n + m - 1) / m : ℕ) : ℝ) ≤ (n : ℝ) + (m : ℝ) - 1 := by
      have hcast : ((m * ((n + m - 1) / m) : ℕ) : ℝ) ≤ ((n + m - 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.mul_div_le (n + m - 1) m
      rwa [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one] at hcast
    have h3 : (((n + m - 1) / m : ℕ) : ℝ) ≤ ((n : ℝ) + (m : ℝ) - 1) / (m : ℝ) := by
      rw [le_div_iff₀ hm_pos, mul_comm]; exact h2
    have h4 : ((n : ℝ) + (m : ℝ) - 1) / (m : ℝ) = (n : ℝ) / (m : ℝ) + 1 - 1 / (m : ℝ) := by
      field_simp [hm_pos.ne']
    have h5 : (0 : ℝ) < 1 / (m : ℝ) := one_div_pos.mpr hm_pos
    linarith
  rw [Nat.cast_sub hq_le]
  have hid : (n : ℝ) - ((n : ℝ) / (m : ℝ) + 1) = (1 - 1 / (m : ℝ)) * (n : ℝ) - 1 := by
    field_simp [hm_pos.ne']; ring
  linarith

/-- Extremal ordered graph `F_3(H, n)`: the complete `(χ_<(H) - 1)`-partite ordered graph on
`Fin n` with nearly balanced parts (`⊥` when `χ_<(H) < 2`). -/
noncomputable def F3Graph {h : ℕ} (H : SimpleGraph (Fin h)) (n : ℕ) : SimpleGraph (Fin n) :=
  @dite _ (2 ≤ H.intervalChromaticNumber) (Classical.propDecidable _)
    (fun _ ↦
      (orderedCompleteMultipartite (f3Sizes (H.intervalChromaticNumber - 1) n)).comap
        (Fin.cast (sum_f3Sizes (by omega : 1 ≤ H.intervalChromaticNumber - 1) n).symm))
    (fun _ ↦ ⊥)

/-- Decidable adjacency for `F3Graph H n`. -/
noncomputable instance instDecidableRelF3GraphAdj {h : ℕ} (H : SimpleGraph (Fin h)) (n : ℕ) :
    DecidableRel (F3Graph H n).Adj := Classical.decRel _

/-- Definitional expansion of `F3Graph`. -/
theorem F3Graph_def {h : ℕ} (H : SimpleGraph (Fin h)) (n : ℕ) :
    F3Graph H n = @dite _ (2 ≤ H.intervalChromaticNumber) (Classical.propDecidable _)
      (fun _ ↦
        (orderedCompleteMultipartite (f3Sizes (H.intervalChromaticNumber - 1) n)).comap
          (Fin.cast (sum_f3Sizes (by omega : 1 ≤ H.intervalChromaticNumber - 1) n).symm))
      (fun _ ↦ ⊥) := rfl

/-- Adjacency characterization of `F3Graph H n` when `2 ≤ H.intervalChromaticNumber`. -/
theorem F3Graph_adj {h n : ℕ} {H : SimpleGraph (Fin h)} (hχ : 2 ≤ H.intervalChromaticNumber)
    (u v : Fin n) :
    (F3Graph H n).Adj u v ↔
      (orderedCompleteMultipartite (f3Sizes (H.intervalChromaticNumber - 1) n)).Adj
        (Fin.cast (sum_f3Sizes (by omega : 1 ≤ H.intervalChromaticNumber - 1) n).symm u)
        (Fin.cast (sum_f3Sizes (by omega : 1 ≤ H.intervalChromaticNumber - 1) n).symm v) := by
  rw [F3Graph_def]
  exact iff_of_eq (congrFun (congrFun (congrArg SimpleGraph.Adj (dite_eq_left hχ)) u) v)

private lemma minDegree_comap_cast {n n' : ℕ} (e : Fin n ≃o Fin n') (G : SimpleGraph (Fin n'))
    [DecidableRel G.Adj] [DecidableRel (G.comap e).Adj] :
    (G.comap e).minDegree = G.minDegree :=
  SimpleGraph.Iso.minDegree_eq (f := { toEquiv := e.toEquiv, map_rel_iff' := Iff.rfl })

/-- Minimum degree of `F3Graph H n`, equal to `n - ⌈n / (χ_<(H) - 1)⌉` and strictly exceeding
`(1 - 1 / (χ_<(H) - 1)) * n - 1`. -/
theorem minDegree_F3Graph {h n : ℕ} {H : SimpleGraph (Fin h)} [DecidableRel (F3Graph H n).Adj]
    (hχ : 2 ≤ H.intervalChromaticNumber) (hn : 1 ≤ n) :
    (F3Graph H n).minDegree =
        n - (n + H.intervalChromaticNumber - 2) / (H.intervalChromaticNumber - 1) ∧
      (1 - 1 / ((H.intervalChromaticNumber : ℝ) - 1)) * (n : ℝ) - 1 <
        ((F3Graph H n).minDegree : ℝ) := by
  classical
  set r := H.intervalChromaticNumber; set m := r - 1
  have hm : 1 ≤ m := by omega
  have hsum := sum_f3Sizes hm n
  let e : Fin n ≃o Fin (∑ i : Fin m, f3Sizes m n i) := Fin.castOrderIso hsum.symm
  have hF3_eq : F3Graph H n = (orderedCompleteMultipartite (f3Sizes m n)).comap e := by
    ext u v; exact F3Graph_adj hχ u v
  have hdeg_eq :
      (F3Graph H n).minDegree = (orderedCompleteMultipartite (f3Sizes m n)).minDegree := by
    have heq : (F3Graph H n).minDegree =
        ((orderedCompleteMultipartite (f3Sizes m n)).comap e).minDegree := by congr 1
    rw [heq]; exact minDegree_comap_cast e (orderedCompleteMultipartite (f3Sizes m n))
  have hceil_eq : n + r - 2 = n + m - 1 := by omega
  have hmin : (F3Graph H n).minDegree = n - (n + r - 2) / m := by
    rw [hdeg_eq, minDegree_balanced_orderedCompleteMultipartite hm hn, hsum, hceil_eq]
  refine ⟨hmin, ?_⟩
  have hr_cast : (m : ℝ) = (r : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
  rw [hdeg_eq, ← hr_cast]
  exact minDegree_balanced_orderedCompleteMultipartite_gt hm hn

/-- Lower bound on `δ_{cov}(H, n)` from `F_3(H, n)`: for every `H` with
`2 ≤ H.intervalChromaticNumber` and every `1 ≤ n`,
`δ_{cov}(H, n) ≥ δ(F_3(H, n)) + 1 > (1 - 1 / (χ_<(H) - 1)) * n`. -/
theorem orderedCoverThreshold_gt_of_two_le {h n : ℕ} {H : SimpleGraph (Fin h)}
    (hχ : 2 ≤ H.intervalChromaticNumber) (hn : 1 ≤ n) :
    (1 - 1 / ((H.intervalChromaticNumber : ℝ) - 1)) * (n : ℝ) <
      (orderedCoverThreshold H n : ℝ) := by
  classical
  set r := H.intervalChromaticNumber; set m := r - 1
  have hm : 1 ≤ m := by omega
  let e : Fin n ≃o Fin (∑ i : Fin m, f3Sizes m n i) := Fin.castOrderIso (sum_f3Sizes hm n).symm
  have hF3_col : (F3Graph H n).IntervalColorable m :=
    intervalColorable_iff_exists_isMonotoneIntervalColoring.mpr
      ⟨intervalPart (f3Sizes m n) ∘ e, fun _ _ huv ↦ monotone_intervalPart (f3Sizes m n)
        (e.monotone huv), fun u v hadj ↦
          (orderedCompleteMultipartite_adj (f3Sizes m n)).mp ((F3Graph_adj hχ u v).mp hadj)⟩
  have hF3_χ : (F3Graph H n).intervalChromaticNumber ≤ m :=
    intervalChromaticNumber_le_iff.mpr hF3_col
  have hno_cov : ¬ H.HasOrderedCover (F3Graph H n) := fun hcov ↦ by
    obtain ⟨f, -⟩ := hasOrderedCover_iff.mp hcov ⟨0, hn⟩
    have hle := intervalChromaticNumber_mono_of_isOrderedContained ⟨f⟩
    omega
  have hlt : (F3Graph H n).minDegree < orderedCoverThreshold H n :=
    lt_orderedCoverThreshold_of_not_hasOrderedCover le_rfl hno_cov
  have hreal : ((F3Graph H n).minDegree : ℝ) + 1 ≤ (orderedCoverThreshold H n : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt hlt
  linarith [(minDegree_F3Graph hχ hn).2]

end F3Construction

/-! ### 5. Proposition 2.6 -/

section StrongLowerBound
/-- Strong lower bound on `χ_cr^*(H)`: for every ordered graph `H` on `Fin h` with
`r := H.intervalChromaticNumber ≥ 2`, `χ_cr^*(H) ≥ (r - 1) + (r - 1) / (h - 1)`. -/
theorem orderedCriticalChromaticNumber_strong_lower_bound {h : ℕ} {H : SimpleGraph (Fin h)}
    (hχ : 2 ≤ H.intervalChromaticNumber) :
    ((H.intervalChromaticNumber : ℝ) - 1) +
        ((H.intervalChromaticNumber : ℝ) - 1) / ((h : ℝ) - 1) ≤
      H.orderedCriticalChromaticNumber :=
  orderedCriticalChromaticNumber_ge_add_div hχ

/-- Variant of the strong lower bound with `r := χ_cr^*(H)` in place of `χ_<(H)`, holding
since `χ_cr^*(H) ≤ h`. -/
theorem orderedCriticalChromaticNumber_strong_lower_bound_self {h : ℕ} {H : SimpleGraph (Fin h)}
    (hχ : 2 ≤ H.intervalChromaticNumber) :
    (H.orderedCriticalChromaticNumber - 1) +
        (H.orderedCriticalChromaticNumber - 1) / ((h : ℝ) - 1) ≤
      H.orderedCriticalChromaticNumber := by
  have hrh : H.intervalChromaticNumber ≤ h :=
    (intervalChromaticNumber_le_card H).trans_eq (Fintype.card_fin h)
  have hh2 : 2 ≤ h := hχ.trans hrh
  have hh1_pos : (0 : ℝ) < (h : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh2
    linarith
  have hle : H.orderedCriticalChromaticNumber ≤ (h : ℝ) :=
    orderedCriticalChromaticNumber_le_card hχ
  have hnum : (H.orderedCriticalChromaticNumber - 1) +
      (H.orderedCriticalChromaticNumber - 1) / ((h : ℝ) - 1) =
      (H.orderedCriticalChromaticNumber - 1) * (h : ℝ) / ((h : ℝ) - 1) := by
    field_simp [hh1_pos.ne']; ring
  rw [hnum, div_le_iff₀ hh1_pos]
  nlinarith

end StrongLowerBound

/-! ### 6. Proposition 1.8: unordered vertex-cover threshold -/

section UnorderedCoverProp
private lemma eq_bot_of_chromaticNumber_toNat_le_one {h : ℕ} {H : SimpleGraph (Fin h)}
    (hh : 1 ≤ h) (hχ : H.chromaticNumber.toNat ≤ 1) : H = ⊥ := by
  have : Nonempty (Fin h) := ⟨⟨0, hh⟩⟩
  have hne_top : H.chromaticNumber ≠ ⊤ :=
    H.chromaticNumber_ne_top_iff_exists.mpr ⟨h, by simpa using H.colorable_of_fintype⟩
  have hle1 : H.chromaticNumber ≤ 1 := by
    rw [← ENat.natCast_toNat hne_top]; exact_mod_cast hχ
  obtain ⟨c⟩ := SimpleGraph.chromaticNumber_le_iff_colorable.mp hle1
  exact SimpleGraph.eq_bot_iff_forall_not_adj.mpr fun u v hadj ↦
    c.valid hadj (Subsingleton.elim (c u) (c v))

/-- Unordered cover threshold when `χ(H) ≤ 1` (`H = ⊥` on `h ≥ 1` vertices): for `n ≥ h`, every
`n`-vertex graph has an `H`-cover, so `δ_{cov}(H, n) = 0`. -/
theorem unorderedCoverThreshold_eq_zero_of_le_one {h n : ℕ} {H : SimpleGraph (Fin h)}
    (hχ : H.chromaticNumber.toNat ≤ 1) (hh : 1 ≤ h) (hn : h ≤ n) :
    unorderedCoverThreshold H n = 0 := by
  have hbot : H = ⊥ := eq_bot_of_chromaticNumber_toNat_le_one hh hχ
  apply Nat.eq_zero_of_le_zero
  refine unorderedCoverThreshold_le_of_forall fun G _ _ v ↦ ?_
  let z : Fin n := ⟨0, lt_of_lt_of_le hh hn⟩
  let e : Fin h → Fin n := fun w ↦ Equiv.swap z v (Fin.castLE hn w)
  have he_inj : Function.Injective e :=
    (Equiv.swap z v).injective.comp (Fin.castLE_injective hn)
  refine ⟨⟨⟨e, fun hadj ↦ (by rw [hbot] at hadj; exact False.elim hadj)⟩, he_inj⟩, ⟨0, hh⟩, ?_⟩
  simp [e, z]

private lemma two_le_card_of_two_le_chromaticNumber_toNat {h : ℕ} {H : SimpleGraph (Fin h)}
    (hr2 : 2 ≤ H.chromaticNumber.toNat) : 2 ≤ h := by
  by_contra hlt
  rcases Nat.eq_zero_or_pos h with rfl | hh_pos
  · have h0 : H.chromaticNumber = 0 := chromaticNumber_eq_zero_of_isEmpty
    rw [h0, ENat.toNat_zero] at hr2; omega
  · have hcol : H.Colorable 1 := ⟨Coloring.mk (fun _ ↦ 0) fun {u v} hadj ↦
      (hadj.ne (Fin.ext (by have := u.isLt; have := v.isLt; omega))).elim⟩
    have hle : H.chromaticNumber ≤ 1 := hcol.chromaticNumber_le
    have hne_top : H.chromaticNumber ≠ ⊤ :=
      H.chromaticNumber_ne_top_iff_exists.mpr ⟨1, hcol⟩
    have hto : H.chromaticNumber.toNat ≤ 1 := by
      have : (H.chromaticNumber.toNat : ℕ∞) ≤ 1 := by rwa [ENat.natCast_toNat hne_top]
      exact_mod_cast this
    omega

private lemma exists_copy_mem_range_of_completeEquipartite {h n r : ℕ} {H : SimpleGraph (Fin h)}
    {G : SimpleGraph (Fin n)} (hr2 : 2 ≤ H.chromaticNumber.toNat)
    (hr : r = H.chromaticNumber.toNat) (c : H.Coloring (Fin r))
    (P : Fin r → Finset (Fin n)) (v : Fin n) (hv : v ∈ P ⟨0, by omega⟩)
    (hP_card : ∀ k : Fin r, #(P k) = h)
    (hP_adj : ∀ k₁ k₂ : Fin r, k₁ ≠ k₂ → ∀ x ∈ P k₁, ∀ y ∈ P k₂, G.Adj x y) :
    ∃ f : H.Copy G, v ∈ Set.range f := by
  classical
  have hh2 : 2 ≤ h := two_le_card_of_two_le_chromaticNumber_toNat hr2
  let k₀ : Fin r := ⟨0, by omega⟩
  let w₀ : Fin h := ⟨0, by omega⟩
  let σ : Equiv.Perm (Fin r) := Equiv.swap k₀ (c w₀)
  let c' : Fin h → Fin r := fun w ↦ σ (c w)
  have hc'_w0 : c' w₀ = k₀ := by simp [c', σ]
  have hc'_valid : ∀ {u w : Fin h}, H.Adj u w → c' u ≠ c' w :=
    fun hadj hEq ↦ c.valid hadj (σ.injective hEq)
  let e : ∀ k : Fin r, Fin h ≃ P k := fun k ↦
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hP_card k])).symm
  let e₀ : Fin h ≃ P k₀ := (e k₀).trans (Equiv.swap (e k₀ w₀) ⟨v, hv⟩)
  let pick : ∀ k : Fin r, Fin h ≃ P k := fun k ↦ if hk : k = k₀ then hk ▸ e₀ else e k
  have hpick_k0 : pick k₀ = e₀ := by simp [pick]
  let gFun : Fin h → Fin n := fun w ↦ (pick (c' w) w).1
  have hg_inj : Function.Injective gFun := fun u w hEq ↦ by
    by_cases hcol : c' u = c' w
    · have hu_eq : pick (c' u) u = pick (c' u) w := by
        refine Subtype.ext ?_
        have h' : (pick (c' u) u).1 = (pick (c' w) w).1 := hEq; rwa [← hcol] at h'
      exact (pick (c' u)).injective hu_eq
    · exact absurd hEq
        (hP_adj (c' u) (c' w) hcol _ (pick (c' u) u).2 _ (pick (c' w) w).2).ne
  refine ⟨⟨⟨gFun, fun hadj ↦ hP_adj _ _ (hc'_valid hadj) _ (pick _ _).2 _ (pick _ _).2⟩,
    hg_inj⟩, w₀, ?_⟩
  change (pick (c' w₀) w₀).1 = v; rw [hc'_w0, hpick_k0]; simp [e₀]

private lemma exists_neighbor_equipartite_parts (r T : ℕ) (hr : 2 ≤ r) {η₁ : ℝ} (hη₁ : 0 < η₁)
    (hη₁_le : η₁ ≤ 1 / (2 * (r : ℝ))) :
    ∃ n₁ : ℕ, 1 ≤ n₁ ∧ ∀ (n : ℕ) (_ : n₁ ≤ n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
      (v : Fin n), (1 - 1 / ((r : ℝ) - 1) + η₁) * (n : ℝ) ≤ (G.minDegree : ℝ) →
      ∃ P : Fin (r - 1) → Finset (Fin n),
        (∀ i, P i ⊆ G.neighborFinset v) ∧ (∀ i, #(P i) = T) ∧
        (∀ i j, i ≠ j → ∀ x ∈ P i, ∀ y ∈ P j, G.Adj x y) := by
  classical
  by_cases hr2 : r = 2
  · subst hr2
    refine ⟨max ⌈(T : ℝ) / η₁⌉₊ 1, le_max_right _ _, fun n hn G _ v hmin ↦ ?_⟩
    have hT_le_deg : T ≤ #(G.neighborFinset v) := by
      have hn_ge : (T : ℝ) / η₁ ≤ (n : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast le_trans (le_max_left _ _) hn)
      have h1 : (T : ℝ) ≤ η₁ * (n : ℝ) := by linarith [(div_le_iff₀ hη₁).mp hn_ge]
      have h2 : η₁ * (n : ℝ) ≤ (G.minDegree : ℝ) := by norm_num at hmin; exact hmin
      have h3 : (T : ℝ) ≤ (G.degree v : ℝ) :=
        h1.trans (h2.trans (by exact_mod_cast G.minDegree_le_degree v))
      rw [G.card_neighborFinset_eq_degree]; exact_mod_cast h3
    obtain ⟨S, hSA, hScard⟩ := exists_subset_card_eq hT_le_deg
    refine ⟨fun _ ↦ S, fun _ ↦ hSA, fun _ ↦ hScard, fun i j hij ↦
      absurd (Fin.ext (by have := i.isLt; have := j.isLt; omega)) hij⟩
  · have hr3 : 3 ≤ r := by omega
    set r' := r - 2
    have hr'_pos : 1 ≤ r' := by omega
    obtain ⟨N_ES, hN_ES⟩ := Filter.eventually_atTop.mp
      (SimpleGraph.eventually_completeEquipartiteGraph_isContained_of_minDegree
        (half_pos hη₁) r' T)
    refine ⟨max (2 * N_ES) 1, le_max_right _ _, fun n hn G _ v hmin ↦ ?_⟩
    set A := G.neighborFinset v
    have hn_pos : 1 ≤ n := le_trans (le_max_right _ _) hn
    have hA_lb : (1 - 1 / ((r : ℝ) - 1) + η₁) * (n : ℝ) ≤ (#A : ℝ) :=
      hmin.trans (by rw [G.card_neighborFinset_eq_degree]; exact_mod_cast G.minDegree_le_degree v)
    have hA_ge_half : (n : ℝ) / 2 ≤ (#A : ℝ) := by
      have hcoef : (1 / 2 : ℝ) ≤ 1 - 1 / ((r : ℝ) - 1) + η₁ := by
        have hr_r : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr3
        have hdiv : 1 / ((r : ℝ) - 1) ≤ 1 / 2 :=
          one_div_le_one_div_of_le (by norm_num) (by linarith)
        linarith
      linarith [mul_le_mul_of_nonneg_right hcoef (Nat.cast_nonneg (α := ℝ) n)]
    have hA_ge_NES : N_ES ≤ #A := by
      have h2N : 2 * N_ES ≤ n := le_trans (le_max_left _ _) hn
      have h1 : (N_ES : ℝ) ≤ (n : ℝ) / 2 := by
        have hcast : (2 * (N_ES : ℝ)) ≤ (n : ℝ) := by exact_mod_cast h2N
        linarith
      exact_mod_cast h1.trans hA_ge_half
    have hA_pos : 1 ≤ #A := Nat.pos_of_ne_zero fun h0 ↦ by
      have hnr : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
      have hAr : (#A : ℝ) = 0 := by simp [h0]
      linarith
    let eA : Fin #A ≃ (A : Set (Fin n)) := (Fintype.equivFinOfCardEq (Fintype.card_coe A)).symm
    let G_A : SimpleGraph (Fin #A) := (G.induce (A : Set (Fin n))).comap eA
    have hGA_deg : ∀ x : Fin #A,
        (#A : ℝ) - ((n : ℝ) - (G.minDegree : ℝ)) ≤ (G_A.degree x : ℝ) := fun x ↦ by
      set u := (eA x).1
      have hcard_inter : #(A ∩ G.neighborFinset u) = G_A.degree x := by
        rw [← G_A.card_neighborFinset_eq_degree x]
        refine Finset.card_bij (fun y hy ↦ eA.symm ⟨y, (Finset.mem_inter.mp hy).1⟩)
          (fun y hy ↦ by
            rw [SimpleGraph.mem_neighborFinset]
            change G.Adj u (eA (eA.symm ⟨y, (Finset.mem_inter.mp hy).1⟩)).1
            rw [Equiv.apply_symm_apply]
            exact (G.mem_neighborFinset u y).mp (Finset.mem_inter.mp hy).2)
          (fun y₁ _ y₂ _ hEq ↦ by simpa using congrArg (fun z ↦ (eA z).1) hEq)
          (fun z hz ↦ by
            rw [SimpleGraph.mem_neighborFinset] at hz
            exact ⟨(eA z).1, Finset.mem_inter.mpr ⟨(eA z).2, (G.mem_neighborFinset u _).mpr hz⟩,
              by simp⟩)
      have hsdiff_sub : A \ G.neighborFinset u ⊆ Finset.univ \ G.neighborFinset u :=
        Finset.sdiff_subset_sdiff (Finset.subset_univ _) Subset.rfl
      have hsdiff_le : #(A \ G.neighborFinset u) ≤ n - G.degree u := by
        have h1 := Finset.card_le_card hsdiff_sub
        rwa [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
          G.card_neighborFinset_eq_degree] at h1
      have hpart := Finset.card_inter_add_card_sdiff A (G.neighborFinset u)
      have hmin_u := G.minDegree_le_degree u
      have hnat : #A ≤ G_A.degree x + (n - G.minDegree) := by omega
      have hmin_le_n : G.minDegree ≤ n := (G.minDegree_le_degree v).trans
        ((G.degree_lt_card_verts v).le.trans_eq (Fintype.card_fin n))
      have hcast := Nat.cast_le (α := ℝ).mpr hnat
      rw [Nat.cast_add, Nat.cast_sub hmin_le_n] at hcast
      linarith
    have hGA_min : (1 - 1 / (r' : ℝ) + η₁ / 2) * (#A : ℝ) ≤ (G_A.minDegree : ℝ) := by
      have : Nonempty (Fin #A) := ⟨⟨0, hA_pos⟩⟩
      obtain ⟨x₀, hx₀⟩ := G_A.exists_minimal_degree_vertex
      rw [hx₀]
      have hloss : (n : ℝ) - (G.minDegree : ℝ) ≤ (1 / ((r : ℝ) - 1) - η₁) * (n : ℝ) := by linarith
      have hr_r : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr3
      have hr'_cast : (r' : ℝ) = (r : ℝ) - 2 := by
        rw [Nat.cast_sub (by omega : 2 ≤ r), Nat.cast_two]
      have hr'_pos_r : (0 : ℝ) < (r' : ℝ) := by exact_mod_cast hr'_pos
      have hr1_pos_r : (0 : ℝ) < (r : ℝ) - 1 := by linarith
      have hcoeff_pos : 0 < 1 / (r' : ℝ) - η₁ / 2 := by
        have h1 : 1 / (2 * (r : ℝ)) / 2 = 1 / (4 * (r : ℝ)) := by ring
        have h2 : 1 / (4 * (r : ℝ)) < 1 / (r' : ℝ) := by
          rw [one_div_lt_one_div (by positivity) hr'_pos_r, hr'_cast]; linarith
        linarith [hη₁_le]
      have h1 : (1 / (r' : ℝ) - η₁ / 2) * (1 - 1 / ((r : ℝ) - 1) + η₁) * (n : ℝ) ≤
          (1 / (r' : ℝ) - η₁ / 2) * (#A : ℝ) := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hA_lb hcoeff_pos.le
      have halg :
          1 / ((r : ℝ) - 1) - η₁ ≤ (1 / (r' : ℝ) - η₁ / 2) * (1 - 1 / ((r : ℝ) - 1) + η₁) := by
        have hstep1 : (1 / (r' : ℝ)) * (1 - 1 / ((r : ℝ) - 1)) = 1 / ((r : ℝ) - 1) := by
          rw [hr'_cast]; field_simp [hr1_pos_r.ne', show (r : ℝ) - 2 ≠ 0 by linarith]; ring
        have hη_quarter : η₁ ≤ 1 / 4 := hη₁_le.trans
          (one_div_le_one_div_of_le (by norm_num) (by linarith))
        have hsub1 : (1 - 1 / ((r : ℝ) - 1) + η₁) ≤ 1 + 1 / 4 := by
          have : 0 ≤ 1 / ((r : ℝ) - 1) := by positivity
          linarith
        have hbound_η := mul_le_mul_of_nonneg_left hsub1 (by positivity : 0 ≤ η₁ / 2)
        have h1r' : 0 ≤ (1 / (r' : ℝ)) * η₁ := by positivity
        nlinarith [hstep1, hbound_η, h1r']
      have hmul_alg : (1 / ((r : ℝ) - 1) - η₁) * (n : ℝ) ≤ (1 / (r' : ℝ) - η₁ / 2) * (#A : ℝ) :=
        (mul_le_mul_of_nonneg_right halg (Nat.cast_nonneg _)).trans h1
      have hrew : (1 - 1 / (r' : ℝ) + η₁ / 2) * (#A : ℝ) =
          (#A : ℝ) - (1 / (r' : ℝ) - η₁ / 2) * (#A : ℝ) := by ring
      linarith [hGA_deg x₀]
    obtain ⟨f⟩ := hN_ES (#A) hA_ge_NES hGA_min
    let eR : Fin (r - 1) ≃ Fin (r' + 1) := finCongr (by omega)
    let P : Fin (r - 1) → Finset (Fin n) := fun i ↦
      Finset.univ.image fun t : Fin T ↦ (eA (f (eR i, t))).1
    refine ⟨P, fun i x hx ↦ ?_, fun i ↦ ?_, fun i j hij x hx y hy ↦ ?_⟩
    · obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp hx; exact (eA (f (eR i, t))).2
    · have hinj : Function.Injective (fun t : Fin T ↦ (eA (f (eR i, t))).1) := fun _ _ hEq ↦
        (Prod.mk.inj (f.injective (eA.injective (Subtype.ext hEq)))).2
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    · obtain ⟨t₁, -, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨t₂, -, rfl⟩ := Finset.mem_image.mp hy
      exact f.toHom.map_adj (show (completeEquipartiteGraph (r' + 1) T).Adj (eR i, t₁) (eR j, t₂)
        from fun hEq ↦ hij (eR.injective hEq))

private lemma card_common_neighbors_ge {n r : ℕ} (hr2 : 2 ≤ r) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (v : Fin n) {η₁ : ℝ} (hη₁ : 0 < η₁) (hn_η1 : 2 / η₁ ≤ (n : ℝ))
    (hmin_r : (1 - 1 / ((r : ℝ) - 1) + η₁) * (n : ℝ) ≤ (G.minDegree : ℝ))
    (x : Fin (r - 1) → Fin n) :
    (η₁ / 2) * (n : ℝ) ≤
      (#((Finset.univ.erase v).filter fun w ↦ ∀ i : Fin (r - 1), G.Adj w (x i)) : ℝ) := by
  let E := Finset.univ.erase v
  let GoodW := E.filter fun w ↦ ∀ i : Fin (r - 1), G.Adj w (x i)
  have hcov : Finset.univ \ GoodW ⊆ insert v
      (Finset.univ.biUnion fun i : Fin (r - 1) ↦ Finset.univ \ G.neighborFinset (x i)) :=
    fun w hw ↦ by
      rw [Finset.mem_sdiff] at hw
      by_cases hwv : w = v
      · subst hwv; exact Finset.mem_insert_self w _
      · refine Finset.mem_insert_of_mem ?_
        have hnot : ¬ ∀ i : Fin (r - 1), G.Adj w (x i) := fun hall ↦
          hw.2 (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hwv, Finset.mem_univ w⟩, hall⟩)
        push Not at hnot; obtain ⟨i, hi⟩ := hnot
        exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, fun hmem ↦
            hi ((G.mem_neighborFinset (x i) w).mp hmem).symm⟩⟩
  have hmin_le_n : G.minDegree ≤ n := (G.minDegree_le_degree v).trans
    ((G.degree_lt_card_verts v).le.trans_eq (Fintype.card_fin n))
  have hbad_nat : n - #GoodW ≤ 1 + (r - 1) * (n - G.minDegree) := by
    have h1 := Finset.card_le_card hcov
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Fintype.card_fin] at h1
    have h2 : #(insert v (Finset.univ.biUnion fun i : Fin (r - 1) ↦
        Finset.univ \ G.neighborFinset (x i))) ≤
        1 + ∑ i : Fin (r - 1), #(Finset.univ \ G.neighborFinset (x i)) :=
      (Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_biUnion_le 1) |>.trans
        (by omega)
    have h3 : ∑ i : Fin (r - 1), #(Finset.univ \ G.neighborFinset (x i)) ≤
        (r - 1) * (n - G.minDegree) := by
      calc ∑ i : Fin (r - 1), #(Finset.univ \ G.neighborFinset (x i))
          = ∑ i : Fin (r - 1), (n - G.degree (x i)) := Finset.sum_congr rfl fun i _ ↦ by
              rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
                Fintype.card_fin, G.card_neighborFinset_eq_degree]
        _ ≤ ∑ _i : Fin (r - 1), (n - G.minDegree) :=
            Finset.sum_le_sum fun i _ ↦ Nat.sub_le_sub_left (G.minDegree_le_degree _) n
        _ = (r - 1) * (n - G.minDegree) := by simp
    omega
  have hbad_r : (n : ℝ) - (#GoodW : ℝ) ≤
      1 + ((r : ℝ) - 1) * ((n : ℝ) - (G.minDegree : ℝ)) := by
    have hcast := Nat.cast_le (α := ℝ).mpr hbad_nat
    have hG_le : #GoodW ≤ n := (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
    rw [Nat.cast_sub hG_le, Nat.cast_add, Nat.cast_one, Nat.cast_mul,
      Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one, Nat.cast_sub hmin_le_n] at hcast
    exact hcast
  have hr2_r : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr2
  have hr1_pos : (0 : ℝ) < (r : ℝ) - 1 := by linarith
  have hr1_ge1 : (1 : ℝ) ≤ (r : ℝ) - 1 := by linarith
  have hloss : (n : ℝ) - (G.minDegree : ℝ) ≤ (1 / ((r : ℝ) - 1) - η₁) * (n : ℝ) := by linarith
  have hmul_loss : ((r : ℝ) - 1) * ((n : ℝ) - (G.minDegree : ℝ)) ≤
      ((r : ℝ) - 1) * ((1 / ((r : ℝ) - 1) - η₁) * (n : ℝ)) :=
    mul_le_mul_of_nonneg_left hloss hr1_pos.le
  have hid : ((r : ℝ) - 1) * ((1 / ((r : ℝ) - 1) - η₁) * (n : ℝ)) =
      (n : ℝ) - ((r : ℝ) - 1) * η₁ * (n : ℝ) := by field_simp [hr1_pos.ne']
  have hηn_pos : 0 ≤ η₁ * (n : ℝ) := mul_nonneg hη₁.le (Nat.cast_nonneg _)
  have hηn_ge : η₁ * (n : ℝ) ≤ ((r : ℝ) - 1) * η₁ * (n : ℝ) := by nlinarith
  have h1_le : 1 ≤ (η₁ / 2) * (n : ℝ) := by linarith [(div_le_iff₀ hη₁).mp hn_η1]
  linarith

private lemma exists_good_equipartite_cover {h n r T : ℕ} {H : SimpleGraph (Fin h)}
    (hr2 : 2 ≤ H.chromaticNumber.toNat) (hr : r = H.chromaticNumber.toNat)
    (c : H.Coloring (Fin r)) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (v : Fin n)
    {η₁ : ℝ} (hη₁ : 0 < η₁) (hT_pos : 0 < T) (hT_bound : (h : ℝ) ≤ (η₁ / 4) * (T : ℝ))
    (hn_η1 : 2 / η₁ ≤ (n : ℝ))
    (hn_comb : 4 * ((h : ℝ) * (((T.choose h) ^ (r - 1) : ℕ) : ℝ) + 1) / η₁ ≤ (n : ℝ))
    (hmin_r : (1 - 1 / ((r : ℝ) - 1) + η₁) * (n : ℝ) ≤ (G.minDegree : ℝ))
    (K_sub : Fin (r - 1) → Finset (Fin n)) (hK_sub : ∀ i, K_sub i ⊆ G.neighborFinset v)
    (hK_card : ∀ i, #(K_sub i) = T)
    (hK_adj : ∀ i j, i ≠ j → ∀ x ∈ K_sub i, ∀ y ∈ K_sub j, G.Adj x y) :
    ∃ f : H.Copy G, v ∈ Set.range f := by
  classical
  have hr_ge2 : 2 ≤ r := hr.symm ▸ hr2
  have hh2 : 2 ≤ h := two_le_card_of_two_le_chromaticNumber_toNat hr2
  let E : Finset (Fin n) := Finset.univ.erase v
  let X : Finset (Fin (r - 1) → Fin n) := Fintype.piFinset K_sub
  have hX_card : #X = T ^ (r - 1) := by
    rw [Fintype.card_piFinset, Finset.prod_congr rfl fun i _ ↦ hK_card i,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hdouble : ∑ w ∈ E, #(X.filter fun x ↦ ∀ i : Fin (r - 1), G.Adj w (x i)) =
      ∑ x ∈ X, #(E.filter fun w ↦ ∀ i : Fin (r - 1), G.Adj w (x i)) := by
    calc ∑ w ∈ E, #(X.filter fun x ↦ ∀ i : Fin (r - 1), G.Adj w (x i))
        = #((E ×ˢ X).filter fun p ↦ ∀ i : Fin (r - 1), G.Adj p.1 (p.2 i)) := by
            rw [Finset.card_filter, Finset.sum_product]
            exact Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.card_filter]
      _ = ∑ x ∈ X, #(E.filter fun w ↦ ∀ i : Fin (r - 1), G.Adj w (x i)) := by
            rw [Finset.card_filter, Finset.sum_product_right]
            exact Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.card_filter]
  let Good := E.filter fun w ↦ ∀ i : Fin (r - 1), h ≤ #((K_sub i).filter (G.Adj w))
  have hfib_prod : ∀ w ∈ E,
      #(X.filter fun x ↦ ∀ i : Fin (r - 1), G.Adj w (x i)) =
        ∏ i : Fin (r - 1), #((K_sub i).filter (G.Adj w)) := fun w _ ↦ by
    have hEq : (X.filter fun x ↦ ∀ i : Fin (r - 1), G.Adj w (x i)) =
        Fintype.piFinset fun i : Fin (r - 1) ↦ (K_sub i).filter (G.Adj w) := by
      ext x; simp only [Finset.mem_filter, X, Fintype.mem_piFinset]
      exact ⟨fun ⟨hxK, hadj⟩ i ↦ ⟨hxK i, hadj i⟩, fun hm ↦ ⟨fun i ↦ (hm i).1, fun i ↦ (hm i).2⟩⟩
    rw [hEq, Fintype.card_piFinset]
  have hbad_prod : ∀ w ∈ E \ Good,
      (#(X.filter fun x ↦ ∀ i : Fin (r - 1), G.Adj w (x i)) : ℝ) ≤
        (η₁ / 4) * (T : ℝ) ^ (r - 1) := fun w hw ↦ by
    rw [Finset.mem_sdiff] at hw
    have hnot : ¬ ∀ i : Fin (r - 1), h ≤ #((K_sub i).filter (G.Adj w)) :=
      fun hall ↦ hw.2 (Finset.mem_filter.mpr ⟨hw.1, hall⟩)
    push Not at hnot; obtain ⟨i₀, hi₀⟩ := hnot
    rw [hfib_prod w hw.1, Nat.cast_prod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
    have hi₀_r : (#((K_sub i₀).filter (G.Adj w)) : ℝ) ≤ (η₁ / 4) * (T : ℝ) :=
      (Nat.cast_le.mpr hi₀.le).trans hT_bound
    have hrest_r :
        ∏ i ∈ Finset.univ.erase i₀, (#((K_sub i).filter (G.Adj w)) : ℝ) ≤ (T : ℝ) ^ (r - 2) := by
      have h1 : ∏ i ∈ Finset.univ.erase i₀, #((K_sub i).filter (G.Adj w)) ≤
          ∏ _i ∈ Finset.univ.erase i₀, T :=
        Finset.prod_le_prod fun i _ ↦ (Finset.card_filter_le _ _).trans_eq (hK_card i)
      exact_mod_cast h1.trans_eq (by
        rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ,
          Fintype.card_fin, show r - 1 - 1 = r - 2 by omega])
    have hpow_eq : (T : ℝ) * (T : ℝ) ^ (r - 2) = (T : ℝ) ^ (r - 1) := by
      conv_rhs => rw [show r - 1 = (r - 2) + 1 by omega, pow_succ, mul_comm]
    calc (#((K_sub i₀).filter (G.Adj w)) : ℝ) *
          ∏ i ∈ Finset.univ.erase i₀, (#((K_sub i).filter (G.Adj w)) : ℝ)
        ≤ ((η₁ / 4) * (T : ℝ)) * (T : ℝ) ^ (r - 2) :=
          mul_le_mul hi₀_r hrest_r (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _) (by positivity)
      _ = (η₁ / 4) * (T : ℝ) ^ (r - 1) := by rw [mul_assoc, hpow_eq]
  have hgood_prod : ∀ w ∈ Good,
      (#(X.filter fun x ↦ ∀ i : Fin (r - 1), G.Adj w (x i)) : ℝ) ≤ (T : ℝ) ^ (r - 1) :=
    fun w hw ↦ by
      rw [hfib_prod w (Finset.mem_filter.mp hw).1]
      have hnat : ∏ i : Fin (r - 1), #((K_sub i).filter (G.Adj w)) ≤ T ^ (r - 1) :=
        (Finset.prod_le_prod fun i _ ↦
          (Finset.card_filter_le _ _).trans_eq (hK_card i)).trans_eq
          (by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin])
      exact_mod_cast hnat
  have hsum_ub : (∑ w ∈ E, (#(X.filter fun x ↦ ∀ i : Fin (r - 1), G.Adj w (x i)) : ℝ)) ≤
      (#Good : ℝ) * (T : ℝ) ^ (r - 1) + (n : ℝ) * ((η₁ / 4) * (T : ℝ) ^ (r - 1)) := by
    rw [← Finset.sum_sdiff (s₁ := Good) (s₂ := E) (Finset.filter_subset _ _)]
    have hbad_sum := (Finset.sum_le_sum hbad_prod).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
    have hE_le : (#(E \ Good) : ℝ) ≤ (n : ℝ) :=
      Nat.cast_le.mpr ((Finset.card_le_univ _).trans_eq (Fintype.card_fin n))
    have hgood_sum := (Finset.sum_le_sum hgood_prod).trans_eq
      (by rw [Finset.sum_const, nsmul_eq_mul])
    linarith [hbad_sum.trans (mul_le_mul_of_nonneg_right hE_le (by positivity))]
  have hsum_lb : (T : ℝ) ^ (r - 1) * ((η₁ / 2) * (n : ℝ)) ≤
      ∑ x ∈ X, (#(E.filter fun w ↦ ∀ i : Fin (r - 1), G.Adj w (x i)) : ℝ) := by
    have h1 : (#X : ℝ) * ((η₁ / 2) * (n : ℝ)) ≤
        ∑ x ∈ X, (#(E.filter fun w ↦ ∀ i : Fin (r - 1), G.Adj w (x i)) : ℝ) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum fun x _ ↦ card_common_neighbors_ge hr_ge2 G v hη₁ hn_η1 hmin_r x
    rwa [hX_card, Nat.cast_pow] at h1
  have hGood_lb : (η₁ / 4) * (n : ℝ) ≤ (#Good : ℝ) := by
    have hsum_eq :
        (∑ w ∈ E, (#(X.filter fun x ↦ ∀ i : Fin (r - 1), G.Adj w (x i)) : ℝ)) =
          ∑ x ∈ X, (#(E.filter fun w ↦ ∀ i : Fin (r - 1), G.Adj w (x i)) : ℝ) := by
      exact_mod_cast hdouble
    exact le_of_mul_le_mul_left (by linarith : (T : ℝ) ^ (r - 1) * ((η₁ / 4) * (n : ℝ)) ≤
      (T : ℝ) ^ (r - 1) * (#Good : ℝ)) (pow_pos (Nat.cast_pos.mpr hT_pos) _)
  have hex_sub : ∀ (w : Fin n) (hw : w ∈ Good) (i : Fin (r - 1)),
      ∃ S ∈ (K_sub i).powersetCard h, ∀ u ∈ S, G.Adj w u := fun w hw i ↦ by
    obtain ⟨S, hS_sub, hS_card⟩ := exists_subset_card_eq ((Finset.mem_filter.mp hw).2 i)
    exact ⟨S, Finset.mem_powersetCard.mpr ⟨hS_sub.trans (Finset.filter_subset _ _), hS_card⟩,
      fun u hu ↦ (Finset.mem_filter.mp (hS_sub hu)).2⟩
  choose sel hsel_mem hsel_adj using fun p : {w // w ∈ Good} × Fin (r - 1) ↦
    hex_sub p.1.1 p.1.2 p.2
  let Target : Finset (Fin (r - 1) → Finset (Fin n)) :=
    Fintype.piFinset fun i : Fin (r - 1) ↦ (K_sub i).powersetCard h
  have hTarget_card : #Target = (T.choose h) ^ (r - 1) := by
    rw [Fintype.card_piFinset, Finset.prod_congr rfl fun i _ ↦ by
      rw [Finset.card_powersetCard, hK_card i], Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
  let g : Fin n → (Fin (r - 1) → Finset (Fin n)) := fun w ↦
    if hw : w ∈ Good then fun i ↦ sel (⟨w, hw⟩, i) else fun _ ↦ ∅
  have hg_maps : ∀ w ∈ Good, g w ∈ Target := fun w hw ↦ by
    rw [Fintype.mem_piFinset]; intro i; dsimp only [g]; rw [dite_eq_left hw]
    exact hsel_mem (⟨w, hw⟩, i)
  have hcard_lt : #Target * (h - 2) < #Good := by
    have h1 : 4 * ((h : ℝ) * (((T.choose h) ^ (r - 1) : ℕ) : ℝ) + 1) ≤ η₁ * (n : ℝ) := by
      linarith [(div_le_iff₀ hη₁).mp hn_comb]
    have h3 : ((h - 2 : ℕ) : ℝ) ≤ (h : ℝ) := by exact_mod_cast Nat.sub_le h 2
    have h4 : ((#Target * (h - 2) : ℕ) : ℝ) < (#Good : ℝ) := by
      rw [hTarget_card, Nat.cast_mul]
      nlinarith [Nat.cast_nonneg (α := ℝ) ((T.choose h) ^ (r - 1))]
    exact_mod_cast h4
  obtain ⟨S, hS_mem, hS_fib⟩ :=
    Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to hg_maps hcard_lt
  have hTgt_pos : 0 < #Target := Finset.card_pos.mpr ⟨S, hS_mem⟩
  have hmul_le : h - 2 ≤ #Target * (h - 2) := Nat.le_mul_of_pos_left _ hTgt_pos
  obtain ⟨W₀, hW₀_sub, hW₀_card⟩ := exists_subset_card_eq (show h - 1 ≤ #(Good.filter fun w ↦
    g w = S) by omega)
  have hv_notMem : v ∉ W₀ := fun hvW₀ ↦
    (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_filter.mp
      (hW₀_sub hvW₀)).1).1).1 rfl
  let W₀' := insert v W₀
  have hW₀'_card : #W₀' = h := by rw [Finset.card_insert_of_notMem hv_notMem, hW₀_card]; omega
  let P : Fin r → Finset (Fin n) := fun k ↦
    if hk : k.1 = 0 then W₀' else S ⟨k.1 - 1, by omega⟩
  have hP_zero : P ⟨0, by omega⟩ = W₀' := by simp [P]
  have hP_card : ∀ k : Fin r, #(P k) = h := fun k ↦ by
    dsimp only [P]; split_ifs
    · exact hW₀'_card
    · exact (Finset.mem_powersetCard.mp ((Fintype.mem_piFinset.mp hS_mem) _)).2
  have hP_zero_adj : ∀ x ∈ W₀', ∀ (i : Fin (r - 1)) (y : Fin n), y ∈ S i → G.Adj x y :=
    fun x hx i y hy ↦ by
      rcases Finset.mem_insert.mp hx with hx_eq | hxW₀
      · rw [hx_eq]
        exact (G.mem_neighborFinset v y).mp (hK_sub i
          ((Finset.mem_powersetCard.mp ((Fintype.mem_piFinset.mp hS_mem) i)).1 hy))
      · obtain ⟨hxG, hxg⟩ := Finset.mem_filter.mp (hW₀_sub hxW₀)
        have hx_sel : S i = sel (⟨x, hxG⟩, i) := by
          rw [← hxg]; dsimp only [g]; rw [dite_eq_left hxG]
        rw [hx_sel] at hy
        exact hsel_adj (⟨x, hxG⟩, i) y hy
  have hP_adj : ∀ k₁ k₂ : Fin r, k₁ ≠ k₂ → ∀ x ∈ P k₁, ∀ y ∈ P k₂, G.Adj x y := by
    intro k₁ k₂ hne x hx y hy
    dsimp only [P] at hx hy
    split_ifs at hx hy with h1 h2 h3
    · exact absurd (Fin.ext (by omega)) hne
    · exact hP_zero_adj x hx _ y hy
    · exact (hP_zero_adj y hy _ x hx).symm
    · have hi : (⟨k₁.1 - 1, by omega⟩ : Fin (r - 1)) ≠ ⟨k₂.1 - 1, by omega⟩ := fun hEq ↦
        hne (Fin.ext (by have := Fin.mk.inj hEq; omega))
      have hxK := (Finset.mem_powersetCard.mp ((Fintype.mem_piFinset.mp hS_mem) _)).1 hx
      have hyK := (Finset.mem_powersetCard.mp ((Fintype.mem_piFinset.mp hS_mem) _)).1 hy
      exact hK_adj _ _ hi x hxK y hyK
  exact exists_copy_mem_range_of_completeEquipartite hr2 hr c P v
    (hP_zero ▸ Finset.mem_insert_self v W₀) hP_card hP_adj

/-- Asymptotic unordered vertex-cover threshold: for every `H : SimpleGraph (Fin h)` with
`2 ≤ H.chromaticNumber.toNat` and every `η > 0`, there exists `n₀` such that for all `n ≥ n₀`,
`(1 - 1 / (χ(H) - 1)) * n - 1 ≤ δ_{cov}(H, n) ≤ (1 - 1 / (χ(H) - 1) + η) * n`. -/
theorem unorderedCoverThreshold_bounds {h : ℕ} {H : SimpleGraph (Fin h)}
    (hr2 : 2 ≤ H.chromaticNumber.toNat) :
    ∀ η : ℝ, 0 < η → ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      (1 - 1 / ((H.chromaticNumber.toNat : ℝ) - 1)) * (n : ℝ) - 1 ≤
          (unorderedCoverThreshold H n : ℝ) ∧
        (unorderedCoverThreshold H n : ℝ) ≤
          (1 - 1 / ((H.chromaticNumber.toNat : ℝ) - 1) + η) * (n : ℝ) := by
  classical
  intro η hη
  set r := H.chromaticNumber.toNat
  have hh2 : 2 ≤ h := two_le_card_of_two_le_chromaticNumber_toNat hr2
  obtain ⟨c⟩ := H.colorable_chromaticNumber_of_fintype
  let η₁ : ℝ := min (η / 2) (1 / (2 * (r : ℝ)))
  have hη₁ : 0 < η₁ := lt_min (half_pos hη) (by positivity)
  have hη₁_le_half : η₁ ≤ η / 2 := min_le_left _ _
  have hη₁_le_r : η₁ ≤ 1 / (2 * (r : ℝ)) := min_le_right _ _
  let T : ℕ := max h ⌈4 * (h : ℝ) / η₁⌉₊
  have hT_pos : 0 < T := by have : h ≤ T := le_max_left _ _; omega
  have hT_bound : (h : ℝ) ≤ (η₁ / 4) * (T : ℝ) := by
    have h1 : 4 * (h : ℝ) / η₁ ≤ (T : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right h _))
    linarith [(div_le_iff₀ hη₁).mp h1]
  obtain ⟨n₁, hn₁, hparts⟩ := exists_neighbor_equipartite_parts r T hr2 hη₁ hη₁_le_r
  let M_comb : ℕ := (T.choose h) ^ (r - 1)
  let n₀ : ℕ := max n₁ (max ⌈2 / η₁⌉₊ (max ⌈2 / η⌉₊
    ⌈4 * ((h : ℝ) * (M_comb : ℝ) + 1) / η₁⌉₊))
  refine ⟨n₀, fun n hn ↦ ⟨?_, ?_⟩⟩
  · have hn_pos : 1 ≤ n := hn₁.trans ((le_max_left _ _).trans hn)
    set m := r - 1
    have hm : 1 ≤ m := by omega
    let e : Fin n ≃o Fin (∑ i : Fin m, f3Sizes m n i) := Fin.castOrderIso (sum_f3Sizes hm n).symm
    let G₀ : SimpleGraph (Fin n) := (orderedCompleteMultipartite (f3Sizes m n)).comap e
    have hG₀_col : G₀.Colorable m :=
      ⟨Coloring.mk (intervalPart (f3Sizes m n) ∘ e) fun hadj ↦
        (orderedCompleteMultipartite_adj (f3Sizes m n)).mp hadj⟩
    have hno_cov : ¬ HasGraphCover H G₀ := fun hcov ↦ by
      obtain ⟨f, -⟩ := hcov ⟨0, hn_pos⟩
      have hH_col : H.Colorable m := hG₀_col.of_hom f.toHom
      have hH_le : H.chromaticNumber ≤ m := hH_col.chromaticNumber_le
      have hne_top : H.chromaticNumber ≠ ⊤ :=
        H.chromaticNumber_ne_top_iff_exists.mpr ⟨m, hH_col⟩
      have hto : H.chromaticNumber.toNat ≤ m := by
        have : (H.chromaticNumber.toNat : ℕ∞) ≤ m := by rwa [ENat.natCast_toNat hne_top]
        exact_mod_cast this
      omega
    have hmin_eq := minDegree_comap_cast e (orderedCompleteMultipartite (f3Sizes m n))
    have hlt := lt_unorderedCoverThreshold_of_not_hasGraphCover le_rfl hno_cov
    have hreal : (G₀.minDegree : ℝ) + 1 ≤ (unorderedCoverThreshold H n : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt hlt
    have hm_cast : (m : ℝ) = (r : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
    have hG₀_real : (1 - 1 / ((r : ℝ) - 1)) * (n : ℝ) - 1 < (G₀.minDegree : ℝ) := by
      rw [hmin_eq, ← hm_cast]; exact minDegree_balanced_orderedCompleteMultipartite_gt hm hn_pos
    linarith
  · have hn_n1 : n₁ ≤ n := (le_max_left _ _).trans hn
    have hn_η1 : (2 / η₁) ≤ (n : ℝ) := (Nat.le_ceil _).trans
      (Nat.cast_le.mpr ((le_max_left _ _).trans ((le_max_right _ _).trans hn)))
    have hn_η : (2 / η) ≤ (n : ℝ) := (Nat.le_ceil _).trans
      (Nat.cast_le.mpr ((le_max_left _ _).trans
        ((le_max_right _ _).trans ((le_max_right _ _).trans hn))))
    have hn_comb : 4 * ((h : ℝ) * (M_comb : ℝ) + 1) / η₁ ≤ (n : ℝ) := (Nat.le_ceil _).trans
      (Nat.cast_le.mpr ((le_max_right _ _).trans
        ((le_max_right _ _).trans ((le_max_right _ _).trans hn))))
    let thr : ℕ := Nat.ceil ((1 - 1 / ((r : ℝ) - 1) + η₁) * (n : ℝ))
    have hthr_le : unorderedCoverThreshold H n ≤ thr := by
      refine unorderedCoverThreshold_le_of_forall fun G _ hdeg v ↦ ?_
      have hmin_r : (1 - 1 / ((r : ℝ) - 1) + η₁) * (n : ℝ) ≤ (G.minDegree : ℝ) :=
        (Nat.le_ceil _).trans (Nat.cast_le.mpr hdeg)
      obtain ⟨K_sub, hK_sub, hK_card, hK_adj⟩ := hparts n hn_n1 G v hmin_r
      exact exists_good_equipartite_cover hr2 rfl c G v hη₁ hT_pos hT_bound hn_η1 hn_comb
        hmin_r K_sub hK_sub hK_card hK_adj
    have hthr_real : (thr : ℝ) < (1 - 1 / ((r : ℝ) - 1) + η₁) * (n : ℝ) + 1 := by
      have hr2_r : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr2
      have h1 : 1 / ((r : ℝ) - 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      exact Nat.ceil_lt_add_one (mul_nonneg (by linarith) (Nat.cast_nonneg _))
    have h1_le_half : 1 ≤ (η / 2) * (n : ℝ) := by linarith [(div_le_iff₀ hη).mp hn_η]
    have hη_n := mul_le_mul_of_nonneg_right hη₁_le_half (Nat.cast_nonneg (α := ℝ) n)
    have hle_cast : (unorderedCoverThreshold H n : ℝ) ≤ (thr : ℝ) := Nat.cast_le.mpr hthr_le
    linarith

end UnorderedCoverProp

end Papers.arxiv_2112_02909
