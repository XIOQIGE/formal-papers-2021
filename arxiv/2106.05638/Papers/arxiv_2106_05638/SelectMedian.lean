module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean Cardinal, Justin Dallant, John Iacono,
   "An Instance-optimal Algorithm for Bichromatic Rectangular Visibility", arXiv:2106.05638,
   https://arxiv.org/abs/2106.05638. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_05638.CompPrimitives
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith

/-!
# Linear-Time Selection and Median Partitioning (BFPRT)

Formalizes deterministic linear-time order-statistic selection (`selectAxisM`) via the
Blum–Floyd–Pratt–Rivest–Tarjan median-of-medians algorithm and linear-time median partitioning
(`partitionMedianM`) in `FreeM (CompOp n)`, used for kd-tree construction in Section 4 and for
the linear-time algorithms `A_r` in Section 5.

## Main definitions

- `partitionByPivotM`: three-way `< / = / >` partition around a pivot in `2 * m` queries.
- `selectAxisM`: deterministic linear-time `k`-th order statistic (`≤ 120 * m` queries).
- `partitionMedianM`: linear-time median split (`≤ 122 * m` queries).

## Main results

- `partitionByPivotM_spec`, `partitionByPivotM_perm`, `partitionByPivotM_countQueries`
- `selectAxisM_spec`, `selectAxisM_countQueries_le`
- `partitionMedianM_spec`, `partitionMedianM_countQueries_le`
-/

public section

namespace Papers.arxiv_2106_05638

open Cslib Cslib.Query
open scoped List

/-- Three-way partition of `xs` around `pivot` along `ax`: returns `(lt, eq, gt)`. -/
@[expose] def partitionByPivotM {n : ℕ} (ax : Axis) (pivot : Fin n) :
    List (Fin n) → FreeM (CompOp n) (List (Fin n) × List (Fin n) × List (Fin n))
  | [] => pure ([], [], [])
  | x :: rest => do
      let leP ← cmpAxisM ax x pivot
      let geP ← cmpAxisM ax pivot x
      let (lt, eq, gt) ← partitionByPivotM ax pivot rest
      if leP then
        if geP then pure (lt, x :: eq, gt) else pure (x :: lt, eq, gt)
      else
        pure (lt, eq, x :: gt)

/-- `partitionByPivotM` splits `xs` into the exact `<`, `=`, and `>` sublists. -/
theorem partitionByPivotM_spec {n : ℕ} (ax : Axis) (σ : Fin n → ColoredPoint)
    (pivot : Fin n) (xs : List (Fin n)) :
    let res := (partitionByPivotM ax pivot xs).eval (compOracle σ)
    res.1 = xs.filter
      (fun i ↦ by classical exact decide ((σ i).coord ax < (σ pivot).coord ax)) ∧
    res.2.1 = xs.filter
      (fun i ↦ by classical exact decide ((σ i).coord ax = (σ pivot).coord ax)) ∧
    res.2.2 = xs.filter
      (fun i ↦ by classical exact decide ((σ pivot).coord ax < (σ i).coord ax)) := by
  classical
  induction xs with
  | nil => simp [partitionByPivotM]
  | cons x rest ih =>
    simp only [partitionByPivotM, FreeM.eval_bind, eval_cmpAxisM]
    rcases ih with ⟨h1, h2, h3⟩
    by_cases hle : (σ x).coord ax ≤ (σ pivot).coord ax
    · by_cases hge : (σ pivot).coord ax ≤ (σ x).coord ax
      · have heq : (σ x).coord ax = (σ pivot).coord ax := le_antisymm hle hge
        have hlt1 : ¬ (σ x).coord ax < (σ pivot).coord ax := by linarith
        have hlt2 : ¬ (σ pivot).coord ax < (σ x).coord ax := by linarith
        simp only [decide_eq_true hle, decide_eq_true hge, ↓reduceIte, FreeM.eval_pure,
          List.filter_cons, decide_eq_true heq, decide_eq_false hlt1, decide_eq_false hlt2,
          Bool.false_eq_true, h1, h2, h3, and_self]
      · have hlt1 : (σ x).coord ax < (σ pivot).coord ax := lt_of_not_ge hge
        have hne : (σ x).coord ax ≠ (σ pivot).coord ax := ne_of_lt hlt1
        have hlt2 : ¬ (σ pivot).coord ax < (σ x).coord ax := by linarith
        simp only [decide_eq_true hle, decide_eq_false hge, Bool.false_eq_true, ↓reduceIte,
          FreeM.eval_pure, List.filter_cons, decide_eq_true hlt1, decide_eq_false hne,
          decide_eq_false hlt2, h1, h2, h3, and_self]
    · have hlt2 : (σ pivot).coord ax < (σ x).coord ax := lt_of_not_ge hle
      have hlt1 : ¬ (σ x).coord ax < (σ pivot).coord ax := by linarith
      have hne : (σ x).coord ax ≠ (σ pivot).coord ax := ne_of_gt hlt2
      simp only [decide_eq_false hle, Bool.false_eq_true, ↓reduceIte, FreeM.eval_pure,
        List.filter_cons, decide_eq_false hlt1, decide_eq_false hne, decide_eq_true hlt2,
        h1, h2, h3, and_self]

/-- The concatenation `lt ++ eq ++ gt` from `partitionByPivotM` is a permutation of `xs`. -/
theorem partitionByPivotM_perm {n : ℕ} (ax : Axis) (σ : Fin n → ColoredPoint)
    (pivot : Fin n) (xs : List (Fin n)) :
    let res := (partitionByPivotM ax pivot xs).eval (compOracle σ)
    res.1 ++ res.2.1 ++ res.2.2 ~ xs := by
  induction xs with
  | nil => simp [partitionByPivotM]
  | cons x rest ih =>
    simp only [partitionByPivotM, FreeM.eval_bind, eval_cmpAxisM]
    split_ifs
    · simp only [FreeM.eval_pure]
      calc _ ~ x :: (((partitionByPivotM ax pivot rest).eval (compOracle σ)).1 ++
              ((partitionByPivotM ax pivot rest).eval (compOracle σ)).2.1 ++
              ((partitionByPivotM ax pivot rest).eval (compOracle σ)).2.2) := by
            rw [List.append_assoc, List.append_assoc]
            exact List.perm_middle.trans (List.Perm.cons x (List.Perm.refl _))
        _ ~ x :: rest := List.Perm.cons x ih
    · simp only [FreeM.eval_pure, List.cons_append]
      exact List.Perm.cons x ih
    · simp only [FreeM.eval_pure]
      calc _ ~ x :: (((partitionByPivotM ax pivot rest).eval (compOracle σ)).1 ++
              ((partitionByPivotM ax pivot rest).eval (compOracle σ)).2.1 ++
              ((partitionByPivotM ax pivot rest).eval (compOracle σ)).2.2) := List.perm_middle
        _ ~ x :: rest := List.Perm.cons x ih

/-- `partitionByPivotM` makes exactly `2 * xs.length` queries. -/
theorem partitionByPivotM_countQueries {n : ℕ} (ax : Axis) (σ : Fin n → ColoredPoint)
    (pivot : Fin n) (xs : List (Fin n)) :
    (partitionByPivotM ax pivot xs).countQueries (compOracle σ) = 2 * xs.length := by
  induction xs with
  | nil => simp [partitionByPivotM]
  | cons x rest ih =>
    simp only [partitionByPivotM, FreeM.countQueries_bind, countQueries_cmpAxisM, ih,
      List.length_cons]
    split_ifs <;> simp only [FreeM.countQueries_pure] <;> omega

/-- Partition a list into consecutive groups of size `5` (with a possible last group of size
`1..4`). -/
@[expose] def chunks5 {α : Type*} : List α → List (List α)
  | [] => []
  | a :: b :: c :: d :: e :: rest => [a, b, c, d, e] :: chunks5 rest
  | xs => [xs]

private theorem chunks5_flatten {α : Type*} (xs : List α) : (chunks5 xs).flatten = xs := by
  fun_induction chunks5 xs with
  | case1 => rfl
  | case2 a b c d e rest ih => simp [ih]
  | case3 xs _ _ => simp

private theorem chunks5_length {α : Type*} (xs : List α) :
    (chunks5 xs).length = (xs.length + 4) / 5 := by
  fun_induction chunks5 xs with
  | case1 => simp
  | case2 a b c d e rest ih =>
    simp only [List.length_cons, ih]
    omega
  | case3 xs h1 h2 =>
    match xs with
    | [] => exact absurd rfl h1
    | [_] => simp
    | [_, _] => simp
    | [_, _, _] => simp
    | [_, _, _, _] => simp
    | a :: b :: c :: d :: e :: rest => exact absurd rfl (h2 a b c d e rest)

private theorem chunks5_mem_length_le {α : Type*} {xs : List α} {g : List α}
    (hg : g ∈ chunks5 xs) : 1 ≤ g.length ∧ g.length ≤ 5 := by
  fun_induction chunks5 xs with
  | case1 => cases hg
  | case2 a b c d e rest ih =>
    rcases List.mem_cons.mp hg with rfl | hg'
    · simp
    · exact ih hg'
  | case3 xs' h1 h2 =>
    rcases List.mem_singleton.mp hg with rfl
    match g, h1, h2 with
    | [], h1, _ => exact absurd rfl h1
    | [_], _, _ => simp
    | [_, _], _, _ => simp
    | [_, _, _], _, _ => simp
    | [_, _, _, _], _, _ => simp
    | a :: b :: c :: d :: e :: rest, _, h2 => exact absurd rfl (h2 a b c d e rest)

private theorem chunks5_count_lt_five {α : Type*} (xs : List α) :
    ((chunks5 xs).filter (fun g ↦ decide (g.length < 5))).length ≤ 1 := by
  fun_induction chunks5 xs with
  | case1 => simp
  | case2 a b c d e rest ih =>
    simpa using ih
  | case3 xs' _ _ =>
    simp only [List.filter_cons, List.filter_nil]
    split_ifs <;> simp

/-- Compute the median of each chunk by sorting it with `sortAxisM`. -/
@[expose] def chunkMediansM {n : ℕ} (ax : Axis) (d : Fin n) :
    List (List (Fin n)) → FreeM (CompOp n) (List (Fin n))
  | [] => pure []
  | g :: gs => do
      let sg ← sortAxisM ax g
      let m := sg.getD (sg.length / 2) d
      let rest ← chunkMediansM ax d gs
      pure (m :: rest)

private theorem chunkMediansM_length {n : ℕ} (ax : Axis) (σ : Fin n → ColoredPoint) (d : Fin n)
    (cs : List (List (Fin n))) :
    ((chunkMediansM ax d cs).eval (compOracle σ)).length = cs.length := by
  induction cs with
  | nil => simp [chunkMediansM]
  | cons g gs ih => simp [chunkMediansM, ih]

private theorem getD_eq_getElem_of_lt {α : Type*} (L : List α) (i : ℕ) (d : α) (hi : i < L.length) :
    L.getD i d = L[i] := by
  simp [List.getD_eq_getElem?_getD, hi]

private theorem chunkMediansM_subset {n : ℕ} (ax : Axis) (σ : Fin n → ColoredPoint) (d : Fin n)
    (cs : List (List (Fin n))) (hne : ∀ g ∈ cs, 1 ≤ g.length) :
    ∀ m ∈ (chunkMediansM ax d cs).eval (compOracle σ), m ∈ cs.flatten := by
  induction cs with
  | nil => intro m hm; cases hm
  | cons g gs ih =>
    intro m hm
    simp only [chunkMediansM, FreeM.eval_bind, FreeM.eval_pure, List.mem_cons] at hm
    rcases hm with rfl | hm'
    · set sg := (sortAxisM ax g).eval (compOracle σ)
      have hlen : 1 ≤ sg.length := by
        rw [sortAxisM_length]; exact hne g List.mem_cons_self
      have hidx : sg.length / 2 < sg.length := by omega
      rw [getD_eq_getElem_of_lt sg (sg.length / 2) d hidx]
      have hmem_sg : sg[sg.length / 2] ∈ sg := List.getElem_mem hidx
      have hmem_g : sg[sg.length / 2] ∈ g := (sortAxisM_perm ax σ g).mem_iff.mp hmem_sg
      exact List.mem_flatten.mpr ⟨g, List.mem_cons_self, hmem_g⟩
    · have hmem_gs := ih (fun g' hg' ↦ hne g' (List.mem_cons_of_mem g hg')) m hm'
      rw [List.flatten_cons]
      exact List.mem_append_right g hmem_gs

private theorem chunkMediansM_countQueries_le {n : ℕ} (ax : Axis) (σ : Fin n → ColoredPoint)
    (d : Fin n) (cs : List (List (Fin n))) (hle5 : ∀ g ∈ cs, g.length ≤ 5) :
    (chunkMediansM ax d cs).countQueries (compOracle σ) ≤ 15 * cs.length := by
  induction cs with
  | nil => simp [chunkMediansM]
  | cons g gs ih =>
    simp only [chunkMediansM, FreeM.countQueries_bind, FreeM.countQueries_pure, add_zero,
      List.length_cons]
    have hg5 : g.length ≤ 5 := hle5 g List.mem_cons_self
    have hsort := sortAxisM_countQueries_le ax σ g
    have hclog : Nat.clog 2 g.length ≤ 3 := by
      calc Nat.clog 2 g.length ≤ Nat.clog 2 5 := Nat.clog_mono_right 2 hg5
        _ = 3 := by decide
    have hsort15 : (sortAxisM ax g).countQueries (compOracle σ) ≤ 15 := by
      calc (sortAxisM ax g).countQueries (compOracle σ) ≤ g.length * Nat.clog 2 g.length := hsort
        _ ≤ 5 * 3 := Nat.mul_le_mul hg5 hclog
        _ = 15 := rfl
    have hrest := ih (fun g' hg' ↦ hle5 g' (List.mem_cons_of_mem g hg'))
    omega

/-- In a sorted list `L`, every element at index `≤ k` is `≤ L[k]`, and every element at index
`≥ k` is `≥ L[k]`. -/
private theorem sorted_count_le_ge {α : Type*} {r : α → α → Prop} [DecidableRel r]
    [Std.Refl r] {L : List α} (hsorted : L.Pairwise r) {k : ℕ} (hk : k < L.length) :
    k + 1 ≤ (L.filter (fun x ↦ decide (r x L[k]))).length ∧
      L.length - k ≤ (L.filter (fun x ↦ decide (r L[k] x))).length := by
  have h1 : ∀ i (hi : i < L.length), i ≤ k → r L[i] L[k] := by
    intro i hi hik
    rcases eq_or_lt_of_le hik with rfl | hlt
    · exact Std.Refl.refl _
    · exact List.pairwise_iff_getElem.mp hsorted i k hi hk hlt
  have h2 : ∀ i (hi : i < L.length), k ≤ i → r L[k] L[i] := by
    intro i hi hki
    rcases eq_or_lt_of_le hki with rfl | hlt
    · exact Std.Refl.refl _
    · exact List.pairwise_iff_getElem.mp hsorted k i hk hi hlt
  have hcard : ∀ (p : α → Bool) (S : Finset (Fin L.length)),
      (∀ i ∈ S, p L[i.val] = true) → S.card ≤ (L.filter p).length := by
    intro p S hS
    have hlen : (L.filter p).length =
        ((Finset.univ : Finset (Fin L.length)).filter (fun i ↦ p L[i.val])).card := by
      rw [← List.countP_eq_length_filter]
      have heq : L.countP p = ((List.finRange L.length).map (fun i ↦ L[i.val])).countP p := by
        rw [List.map_getElem_finRange]
      rw [heq, List.countP_map, List.countP_eq_length_filter,
        ← List.toFinset_card_of_nodup ((List.nodup_finRange L.length).filter _)]
      congr 1
      ext i
      simp
    rw [hlen]
    exact Finset.card_le_card fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS i hi⟩
  constructor
  · let S1 : Finset (Fin L.length) := Finset.univ.filter (fun i ↦ i.val ≤ k)
    have hS1_card : S1.card = k + 1 := by
      have heq : S1 = (Finset.range (k + 1)).attach.image
          (fun x ↦ ⟨x.1, lt_of_lt_of_le (Finset.mem_range.mp x.2) hk⟩) := by
        ext ⟨i, hi⟩
        simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_attach, Fin.mk.injEq, Subtype.exists, Finset.mem_range]
        constructor
        · intro hik; exact ⟨i, by omega, rfl⟩
        · rintro ⟨j, hj, rfl⟩; omega
      rw [heq, Finset.card_image_of_injective]
      · simp
      · intro a b hab; exact Subtype.ext (congrArg Fin.val hab)
    rw [← hS1_card]
    refine hcard _ S1 fun i hi ↦ ?_
    simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact decide_eq_true (h1 i.val i.isLt hi)
  · let S2 : Finset (Fin L.length) := Finset.univ.filter (fun i ↦ k ≤ i.val)
    have hS2_card : S2.card = L.length - k := by
      have hdisj : Disjoint S2 (Finset.univ.filter (fun i : Fin L.length ↦ i.val < k)) := by
        rw [Finset.disjoint_filter]; intro i _ h1' h2'; omega
      have hunion : S2 ∪ Finset.univ.filter (fun i : Fin L.length ↦ i.val < k) = Finset.univ := by
        ext i
        simp only [S2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact le_or_gt k i.val
      have hlt_card : (Finset.univ.filter (fun i : Fin L.length ↦ i.val < k)).card = k := by
        have heq : (Finset.univ.filter (fun i : Fin L.length ↦ i.val < k)) =
            (Finset.range k).attach.image
              (fun x ↦ ⟨x.1, lt_trans (Finset.mem_range.mp x.2) hk⟩) := by
          ext ⟨i, hi⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
            Finset.mem_attach, Fin.mk.injEq, Subtype.exists, Finset.mem_range]
          constructor
          · intro hik; exact ⟨i, hik, rfl⟩
          · rintro ⟨j, hj, rfl⟩; exact hj
        rw [heq, Finset.card_image_of_injective]
        · simp
        · intro a b hab; exact Subtype.ext (congrArg Fin.val hab)
      have htot := Finset.card_union_of_disjoint hdisj
      rw [hunion, Finset.card_univ, Fintype.card_fin, hlt_card] at htot
      omega
    rw [← hS2_card]
    refine hcard _ S2 fun i hi ↦ ?_
    simp only [S2, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact decide_eq_true (h2 i.val i.isLt hi)

/-- In a chunk of length `5`, if its median satisfies `coord m ≤ c`, then at least `3` elements
of the chunk satisfy `coord x ≤ c`; symmetrically for `c ≤ coord m`. -/
private theorem bfprt_count_lower {n : ℕ} (ax : Axis) (σ : Fin n → ColoredPoint) (d : Fin n)
    (cs : List (List (Fin n))) (c : ℝ) :
    3 * (((chunkMediansM ax d cs).eval (compOracle σ)).filter
        (fun m ↦ by classical exact decide ((σ m).coord ax ≤ c))).length -
      3 * (cs.filter (fun g ↦ decide (g.length < 5))).length ≤
      (cs.flatten.filter (fun i ↦ by classical exact decide ((σ i).coord ax ≤ c))).length ∧
    3 * (((chunkMediansM ax d cs).eval (compOracle σ)).filter
        (fun m ↦ by classical exact decide (c ≤ (σ m).coord ax))).length -
      3 * (cs.filter (fun g ↦ decide (g.length < 5))).length ≤
      (cs.flatten.filter (fun i ↦ by classical exact decide (c ≤ (σ i).coord ax))).length := by
  classical
  induction cs with
  | nil => simp [chunkMediansM]
  | cons g gs ih =>
    simp only [chunkMediansM, FreeM.eval_bind, FreeM.eval_pure, List.flatten_cons,
      List.filter_append, List.length_append, List.filter_cons]
    set sg := (sortAxisM ax g).eval (compOracle σ)
    have hperm_g : sg ~ g := sortAxisM_perm ax σ g
    have hlen_sg : sg.length = g.length := hperm_g.length_eq
    have hsorted_sg : sg.Pairwise (fun i j ↦ (σ i).coord ax ≤ (σ j).coord ax) :=
      sortAxisM_sorted ax σ g
    have h1_step : ∀ (_ : ¬ g.length < 5),
        ((σ (sg.getD (sg.length / 2) d)).coord ax ≤ c →
          3 ≤ (g.filter (fun i ↦ decide ((σ i).coord ax ≤ c))).length) ∧
        (c ≤ (σ (sg.getD (sg.length / 2) d)).coord ax →
          3 ≤ (g.filter (fun i ↦ decide (c ≤ (σ i).coord ax))).length) := by
      intro hge5
      have h5 : 5 ≤ sg.length := by omega
      have hmid : sg.length / 2 < sg.length := by omega
      rw [getD_eq_getElem_of_lt sg (sg.length / 2) d hmid]
      let r : Fin n → Fin n → Prop := fun i j ↦ (σ i).coord ax ≤ (σ j).coord ax
      have : Std.Refl r := ⟨fun _ ↦ le_rfl⟩
      obtain ⟨hlow, hhigh⟩ := sorted_count_le_ge (r := r) hsorted_sg hmid
      constructor
      · intro hmc
        have hsub : (sg.filter (fun i ↦ decide (r i sg[sg.length / 2]))).length ≤
            (sg.filter (fun i ↦ decide ((σ i).coord ax ≤ c))).length := by
          rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter]
          exact List.countP_mono_left fun x _ hx ↦
            decide_eq_true (le_trans (of_decide_eq_true hx) hmc)
        have hpeq := (hperm_g.filter (fun i ↦ decide ((σ i).coord ax ≤ c))).length_eq
        omega
      · intro hcm
        have hsub : (sg.filter (fun i ↦ decide (r sg[sg.length / 2] i))).length ≤
            (sg.filter (fun i ↦ decide (c ≤ (σ i).coord ax))).length := by
          rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter]
          exact List.countP_mono_left fun x _ hx ↦
            decide_eq_true (le_trans hcm (of_decide_eq_true hx))
        have hpeq := (hperm_g.filter (fun i ↦ decide (c ≤ (σ i).coord ax))).length_eq
        omega
    rcases ih with ⟨ih1, ih2⟩
    constructor
    · by_cases hlt5 : g.length < 5
      · simp only [hlt5, decide_true, ↓reduceIte, List.length_cons]
        by_cases hmc : (σ (sg.getD (sg.length / 2) d)).coord ax ≤ c
        · simp only [hmc, decide_true, ↓reduceIte, List.length_cons]; omega
        · simp only [hmc, decide_false, Bool.false_eq_true, ↓reduceIte]; omega
      · simp only [hlt5, decide_false, Bool.false_eq_true, ↓reduceIte]
        by_cases hmc : (σ (sg.getD (sg.length / 2) d)).coord ax ≤ c
        · have h3 := (h1_step hlt5).1 hmc
          simp only [hmc, decide_true, ↓reduceIte, List.length_cons]
          omega
        · simp only [hmc, decide_false, Bool.false_eq_true, ↓reduceIte]
          omega
    · by_cases hlt5 : g.length < 5
      · simp only [hlt5, decide_true, ↓reduceIte, List.length_cons]
        by_cases hcm : c ≤ (σ (sg.getD (sg.length / 2) d)).coord ax
        · simp only [hcm, decide_true, ↓reduceIte, List.length_cons]; omega
        · simp only [hcm, decide_false, Bool.false_eq_true, ↓reduceIte]; omega
      · simp only [hlt5, decide_false, Bool.false_eq_true, ↓reduceIte]
        by_cases hcm : c ≤ (σ (sg.getD (sg.length / 2) d)).coord ax
        · have h3 := (h1_step hlt5).2 hcm
          simp only [hcm, decide_true, ↓reduceIte, List.length_cons]
          omega
        · simp only [hcm, decide_false, Bool.false_eq_true, ↓reduceIte]
          omega

private theorem length_filter_add_length_filter_not {α : Type*} (l : List α) (p : α → Bool) :
    (l.filter p).length + (l.filter (fun x ↦ !p x)).length = l.length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.filter_cons, List.length_cons]
    cases p x <;> simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
      List.length_cons] <;> omega

/-- Linear-time `k`-th order statistic selection along axis `ax` using BFPRT median-of-medians. -/
@[expose] def selectAxisM {n : ℕ} (ax : Axis) (k : ℕ) (xs : List (Fin n)) (d : Fin n) :
    FreeM (CompOp n) (Fin n) :=
  if xs.length ≤ 100 then do
    let s ← sortAxisM ax xs
    pure (s.getD k d)
  else do
    let cs := chunks5 xs
    let meds ← chunkMediansM ax d cs
    if meds.length < xs.length then do
      let pivot ← selectAxisM ax (meds.length / 2) meds d
      let (lt, eq, gt) ← partitionByPivotM ax pivot xs
      if k < lt.length then
        if lt.length < xs.length then selectAxisM ax k lt d else pure pivot
      else if k < lt.length + eq.length then
        pure pivot
      else
        if gt.length < xs.length then
          selectAxisM ax (k - lt.length - eq.length) gt d
        else
          pure pivot
    else
      pure d
termination_by xs.length
decreasing_by all_goals omega

/-- Rank-`k` order-statistic specification of `selectAxisM`: for any `k < xs.length`, the
returned index `p` belongs to `xs`, has at most `k` strictly smaller elements, and at least
`k + 1` elements `≤ p`. -/
theorem selectAxisM_spec {n : ℕ} (ax : Axis) (σ : Fin n → ColoredPoint) (d : Fin n) :
    ∀ (m : ℕ) (xs : List (Fin n)) (k : ℕ), xs.length = m → k < xs.length →
      let p := (selectAxisM ax k xs d).eval (compOracle σ)
      p ∈ xs ∧
      (xs.filter (fun i ↦ by classical exact decide ((σ i).coord ax < (σ p).coord ax))).length ≤
        k ∧
      k < (xs.filter (fun i ↦
        by classical exact decide ((σ i).coord ax ≤ (σ p).coord ax))).length := by
  classical
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro xs k hlen hk
    subst hlen
    rw [selectAxisM]
    by_cases hsmall : xs.length ≤ 100
    · simp only [hsmall, ↓reduceIte, FreeM.eval_bind, FreeM.eval_pure]
      set s := (sortAxisM ax xs).eval (compOracle σ)
      have hperm : s ~ xs := sortAxisM_perm ax σ xs
      have hlen_s : s.length = xs.length := hperm.length_eq
      have hks : k < s.length := by omega
      rw [getD_eq_getElem_of_lt s k d hks]
      have hsorted := sortAxisM_sorted ax σ xs
      let r : Fin n → Fin n → Prop := fun i j ↦ (σ i).coord ax ≤ (σ j).coord ax
      have : Std.Refl r := ⟨fun _ ↦ le_rfl⟩
      obtain ⟨hle_c, hge_c⟩ := sorted_count_le_ge (r := r) hsorted hks
      refine ⟨hperm.mem_iff.mp (List.getElem_mem hks), ?_, ?_⟩
      · have hdisj :
            (s.filter (fun i ↦ decide ((σ i).coord ax < (σ s[k]).coord ax))).length +
            (s.filter (fun i ↦ decide ((σ s[k]).coord ax ≤ (σ i).coord ax))).length = s.length := by
          have hsum := length_filter_add_length_filter_not s
            (fun i ↦ decide ((σ i).coord ax < (σ s[k]).coord ax))
          have hcomp :
              (s.filter (fun i ↦ !decide ((σ i).coord ax < (σ s[k]).coord ax))).length =
              (s.filter (fun i ↦ decide ((σ s[k]).coord ax ≤ (σ i).coord ax))).length := by
            congr 1; congr 1; funext i
            by_cases h : (σ i).coord ax < (σ s[k]).coord ax
            · have h2 : ¬ (σ s[k]).coord ax ≤ (σ i).coord ax := not_le.mpr h
              simp [h, h2]
            · have h2 : (σ s[k]).coord ax ≤ (σ i).coord ax := le_of_not_gt h
              simp [h, h2]
          omega
        have hge_c' : s.length - k ≤
            (s.filter (fun i ↦ decide ((σ s[k]).coord ax ≤ (σ i).coord ax))).length := hge_c
        rw [← (hperm.filter _).length_eq]
        omega
      · rw [← (hperm.filter _).length_eq]
        exact hle_c
    · simp only [hsmall, ↓reduceIte, FreeM.eval_bind]
      set cs := chunks5 xs
      set meds := (chunkMediansM ax d cs).eval (compOracle σ)
      have hmed_len : meds.length = (xs.length + 4) / 5 := by
        rw [chunkMediansM_length, chunks5_length]
      have hmed_lt : meds.length < xs.length := by omega
      simp only [hmed_lt, ↓reduceIte, FreeM.eval_bind]
      have hmid_lt : meds.length / 2 < meds.length := by omega
      obtain ⟨hpiv_mem_meds, _, _⟩ := ih meds.length hmed_lt meds (meds.length / 2) rfl hmid_lt
      set pivot := (selectAxisM ax (meds.length / 2) meds d).eval (compOracle σ)
      have hpiv_mem_xs : pivot ∈ xs := by
        rw [← chunks5_flatten xs]
        exact chunkMediansM_subset ax σ d cs (fun g hg ↦ (chunks5_mem_length_le hg).1)
          pivot hpiv_mem_meds
      set res := (partitionByPivotM ax pivot xs).eval (compOracle σ)
      set lt := res.1
      set eq := res.2.1
      set gt := res.2.2
      have hpart_spec := partitionByPivotM_spec ax σ pivot xs
      have hlt_eq : lt = xs.filter (fun i ↦ decide ((σ i).coord ax < (σ pivot).coord ax)) :=
        hpart_spec.1
      have heq_eq : eq = xs.filter (fun i ↦ decide ((σ i).coord ax = (σ pivot).coord ax)) :=
        hpart_spec.2.1
      have hgt_eq : gt = xs.filter (fun i ↦ decide ((σ pivot).coord ax < (σ i).coord ax)) :=
        hpart_spec.2.2
      have hperm_part : lt ++ eq ++ gt ~ xs := partitionByPivotM_perm ax σ pivot xs
      have hsum_len : lt.length + eq.length + gt.length = xs.length := by
        have := hperm_part.length_eq
        simp only [List.length_append] at this
        exact this
      have heq_pos : 1 ≤ eq.length := by
        have hpiv_in_eq : pivot ∈ eq := by
          rw [heq_eq]
          exact List.mem_filter.mpr ⟨hpiv_mem_xs, decide_eq_true rfl⟩
        exact List.length_pos_of_mem hpiv_in_eq
      have hlt_lt : lt.length < xs.length := by omega
      have hgt_lt : gt.length < xs.length := by omega
      have hfilter_perm : ∀ (q : Fin n → Bool),
          (xs.filter q).length =
            (lt.filter q).length + (eq.filter q).length + (gt.filter q).length := by
        intro q
        rw [← (hperm_part.filter q).length_eq, List.filter_append, List.filter_append,
          List.length_append, List.length_append]
      by_cases hk1 : k < lt.length
      · simp only [hk1, ↓reduceIte, hlt_lt]
        obtain ⟨hp_lt, h1, h2⟩ := ih lt.length hlt_lt lt k rfl hk1
        set p := (selectAxisM ax k lt d).eval (compOracle σ)
        have hp_lt_piv : (σ p).coord ax < (σ pivot).coord ax := by
          rw [hlt_eq] at hp_lt
          exact of_decide_eq_true (List.mem_filter.mp hp_lt).2
        have hzero_eq_lt :
            (eq.filter (fun i ↦ decide ((σ i).coord ax < (σ p).coord ax))).length = 0 := by
          rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
          intro i hi
          rw [heq_eq] at hi
          have hieq : (σ i).coord ax = (σ pivot).coord ax :=
            of_decide_eq_true (List.mem_filter.mp hi).2
          simp [show ¬ (σ i).coord ax < (σ p).coord ax by linarith]
        have hzero_gt_lt :
            (gt.filter (fun i ↦ decide ((σ i).coord ax < (σ p).coord ax))).length = 0 := by
          rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
          intro i hi
          rw [hgt_eq] at hi
          have higt : (σ pivot).coord ax < (σ i).coord ax :=
            of_decide_eq_true (List.mem_filter.mp hi).2
          simp [show ¬ (σ i).coord ax < (σ p).coord ax by linarith]
        refine ⟨?_, ?_, ?_⟩
        · rw [hlt_eq] at hp_lt; exact (List.mem_filter.mp hp_lt).1
        · rw [hfilter_perm]; omega
        · rw [hfilter_perm]; omega
      · by_cases hk2 : k < lt.length + eq.length
        · simp only [hk1, hk2, ↓reduceIte, FreeM.eval_pure]
          refine ⟨hpiv_mem_xs, ?_, ?_⟩
          · rw [← hlt_eq]; omega
          · have heq_le :
                (xs.filter (fun i ↦ decide ((σ i).coord ax ≤ (σ pivot).coord ax))).length =
                lt.length + eq.length := by
              rw [hfilter_perm]
              have hlt_all :
                  lt.filter (fun i ↦ decide ((σ i).coord ax ≤ (σ pivot).coord ax)) = lt := by
                rw [List.filter_eq_self]
                intro i hi; rw [hlt_eq] at hi
                exact decide_eq_true (le_of_lt (of_decide_eq_true (List.mem_filter.mp hi).2))
              have heq_all :
                  eq.filter (fun i ↦ decide ((σ i).coord ax ≤ (σ pivot).coord ax)) = eq := by
                rw [List.filter_eq_self]
                intro i hi; rw [heq_eq] at hi
                exact decide_eq_true (le_of_eq (of_decide_eq_true (List.mem_filter.mp hi).2))
              have hgt_nil :
                  gt.filter (fun i ↦ decide ((σ i).coord ax ≤ (σ pivot).coord ax)) = [] := by
                rw [List.filter_eq_nil_iff]
                intro i hi; rw [hgt_eq] at hi
                simp [not_le.mpr (of_decide_eq_true (List.mem_filter.mp hi).2)]
              rw [hlt_all, heq_all, hgt_nil, List.length_nil, add_zero]
            omega
        · simp only [hk1, hk2, ↓reduceIte, hgt_lt]
          have hk' : k - lt.length - eq.length < gt.length := by omega
          obtain ⟨hp_gt, h1, h2⟩ := ih gt.length hgt_lt gt (k - lt.length - eq.length) rfl hk'
          set p := (selectAxisM ax (k - lt.length - eq.length) gt d).eval (compOracle σ)
          have hp_gt_piv : (σ pivot).coord ax < (σ p).coord ax := by
            rw [hgt_eq] at hp_gt
            exact of_decide_eq_true (List.mem_filter.mp hp_gt).2
          have hlt_all_lt :
              lt.filter (fun i ↦ decide ((σ i).coord ax < (σ p).coord ax)) = lt := by
            rw [List.filter_eq_self]
            intro i hi; rw [hlt_eq] at hi
            exact decide_eq_true (lt_trans (of_decide_eq_true (List.mem_filter.mp hi).2) hp_gt_piv)
          have heq_all_lt :
              eq.filter (fun i ↦ decide ((σ i).coord ax < (σ p).coord ax)) = eq := by
            rw [List.filter_eq_self]
            intro i hi; rw [heq_eq] at hi
            have hieq : (σ i).coord ax = (σ pivot).coord ax :=
              of_decide_eq_true (List.mem_filter.mp hi).2
            exact decide_eq_true (by linarith)
          have hlt_all_le :
              lt.filter (fun i ↦ decide ((σ i).coord ax ≤ (σ p).coord ax)) = lt := by
            rw [List.filter_eq_self]
            intro i hi; rw [hlt_eq] at hi
            exact decide_eq_true (le_of_lt (lt_trans
              (of_decide_eq_true (List.mem_filter.mp hi).2) hp_gt_piv))
          have heq_all_le :
              eq.filter (fun i ↦ decide ((σ i).coord ax ≤ (σ p).coord ax)) = eq := by
            rw [List.filter_eq_self]
            intro i hi; rw [heq_eq] at hi
            have hieq : (σ i).coord ax = (σ pivot).coord ax :=
              of_decide_eq_true (List.mem_filter.mp hi).2
            exact decide_eq_true (by linarith)
          refine ⟨?_, ?_, ?_⟩
          · rw [hgt_eq] at hp_gt; exact (List.mem_filter.mp hp_gt).1
          · rw [hfilter_perm, hlt_all_lt, heq_all_lt]; omega
          · rw [hfilter_perm, hlt_all_le, heq_all_le]; omega

/-- `selectAxisM` runs in linear time: at most `120 * xs.length` queries. -/
theorem selectAxisM_countQueries_le {n : ℕ} (ax : Axis) (σ : Fin n → ColoredPoint) (d : Fin n) :
    ∀ (m : ℕ) (xs : List (Fin n)) (k : ℕ), xs.length = m →
      (selectAxisM ax k xs d).countQueries (compOracle σ) ≤ 120 * xs.length := by
  classical
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro xs k hlen
    subst hlen
    rw [selectAxisM]
    by_cases hsmall : xs.length ≤ 100
    · simp only [hsmall, ↓reduceIte, FreeM.countQueries_bind, FreeM.countQueries_pure, add_zero]
      have hsort := sortAxisM_countQueries_le ax σ xs
      have hclog : Nat.clog 2 xs.length ≤ 7 := by
        calc Nat.clog 2 xs.length ≤ Nat.clog 2 100 := Nat.clog_mono_right 2 hsmall
          _ = 7 := by decide
      calc (sortAxisM ax xs).countQueries (compOracle σ)
          ≤ xs.length * Nat.clog 2 xs.length := hsort
        _ ≤ xs.length * 7 := Nat.mul_le_mul_left _ hclog
        _ ≤ 120 * xs.length := by omega
    · simp only [hsmall, ↓reduceIte, FreeM.countQueries_bind]
      set cs := chunks5 xs
      set meds := (chunkMediansM ax d cs).eval (compOracle σ)
      have hmed_len : meds.length = (xs.length + 4) / 5 := by
        rw [chunkMediansM_length, chunks5_length]
      have hmed_lt : meds.length < xs.length := by omega
      simp only [hmed_lt, ↓reduceIte, FreeM.countQueries_bind]
      have hchunks_q : (chunkMediansM ax d cs).countQueries (compOracle σ) ≤ 15 * cs.length :=
        chunkMediansM_countQueries_le ax σ d cs (fun g hg ↦ (chunks5_mem_length_le hg).2)
      have hcs_len : cs.length = (xs.length + 4) / 5 := chunks5_length xs
      have hrec_med : (selectAxisM ax (meds.length / 2) meds d).countQueries (compOracle σ) ≤
          120 * meds.length :=
        ih meds.length hmed_lt meds (meds.length / 2) rfl
      set pivot := (selectAxisM ax (meds.length / 2) meds d).eval (compOracle σ)
      have hpart_q : (partitionByPivotM ax pivot xs).countQueries (compOracle σ) = 2 * xs.length :=
        partitionByPivotM_countQueries ax σ pivot xs
      set res := (partitionByPivotM ax pivot xs).eval (compOracle σ)
      set lt := res.1
      set eq := res.2.1
      set gt := res.2.2
      have hpart_spec := partitionByPivotM_spec ax σ pivot xs
      have hlt_eq : lt = xs.filter (fun i ↦ decide ((σ i).coord ax < (σ pivot).coord ax)) :=
        hpart_spec.1
      have hgt_eq : gt = xs.filter (fun i ↦ decide ((σ pivot).coord ax < (σ i).coord ax)) :=
        hpart_spec.2.2
      have hmid_lt : meds.length / 2 < meds.length := by omega
      have hmed_spec := selectAxisM_spec ax σ d meds.length meds (meds.length / 2) rfl hmid_lt
      have hmed_lt_cnt :
          (meds.filter (fun i ↦ decide ((σ i).coord ax < (σ pivot).coord ax))).length ≤
            meds.length / 2 := hmed_spec.2.1
      have hmed_le_cnt :
          meds.length / 2 <
            (meds.filter (fun i ↦ decide ((σ i).coord ax ≤ (σ pivot).coord ax))).length :=
        hmed_spec.2.2
      have hmed_ge_cnt :
          meds.length - meds.length / 2 ≤
            (meds.filter (fun i ↦ decide ((σ pivot).coord ax ≤ (σ i).coord ax))).length := by
        have hsum := length_filter_add_length_filter_not meds
          (fun i ↦ decide ((σ i).coord ax < (σ pivot).coord ax))
        have hcomp :
            (meds.filter (fun i ↦ !decide ((σ i).coord ax < (σ pivot).coord ax))).length =
            (meds.filter (fun i ↦ decide ((σ pivot).coord ax ≤ (σ i).coord ax))).length := by
          congr 1; congr 1; funext i
          by_cases h : (σ i).coord ax < (σ pivot).coord ax
          · have h2 : ¬ (σ pivot).coord ax ≤ (σ i).coord ax := not_le.mpr h
            simp [h, h2]
          · have h2 : (σ pivot).coord ax ≤ (σ i).coord ax := le_of_not_gt h
            simp [h, h2]
        omega
      have hbf := bfprt_count_lower ax σ d cs ((σ pivot).coord ax)
      have hbf_le :
          3 * (meds.filter (fun m ↦ decide ((σ m).coord ax ≤ (σ pivot).coord ax))).length -
            3 * (cs.filter (fun g ↦ decide (g.length < 5))).length ≤
            (xs.filter (fun i ↦ decide ((σ i).coord ax ≤ (σ pivot).coord ax))).length := by
        simpa [meds, cs, chunks5_flatten] using hbf.1
      have hbf_ge :
          3 * (meds.filter (fun m ↦ decide ((σ pivot).coord ax ≤ (σ m).coord ax))).length -
            3 * (cs.filter (fun g ↦ decide (g.length < 5))).length ≤
            (xs.filter (fun i ↦ decide ((σ pivot).coord ax ≤ (σ i).coord ax))).length := by
        simpa [meds, cs, chunks5_flatten] using hbf.2
      have hlt5_le1 : (cs.filter (fun g ↦ decide (g.length < 5))).length ≤ 1 :=
        chunks5_count_lt_five xs
      have hlt_bound : lt.length ≤ (7 * xs.length) / 10 + 4 := by
        have hcomp : lt.length +
            (xs.filter (fun i ↦ decide ((σ pivot).coord ax ≤ (σ i).coord ax))).length =
            xs.length := by
          rw [hlt_eq]
          have hsum := length_filter_add_length_filter_not xs
            (fun i ↦ decide ((σ i).coord ax < (σ pivot).coord ax))
          have heq_f :
              (xs.filter (fun i ↦ !decide ((σ i).coord ax < (σ pivot).coord ax))).length =
              (xs.filter (fun i ↦ decide ((σ pivot).coord ax ≤ (σ i).coord ax))).length := by
            congr 1; congr 1; funext i
            by_cases h : (σ i).coord ax < (σ pivot).coord ax
            · have h2 : ¬ (σ pivot).coord ax ≤ (σ i).coord ax := not_le.mpr h
              simp [h, h2]
            · have h2 : (σ pivot).coord ax ≤ (σ i).coord ax := le_of_not_gt h
              simp [h, h2]
          omega
        omega
      have hgt_bound : gt.length ≤ (7 * xs.length) / 10 + 4 := by
        have hcomp : gt.length +
            (xs.filter (fun i ↦ decide ((σ i).coord ax ≤ (σ pivot).coord ax))).length =
            xs.length := by
          rw [hgt_eq]
          have hsum := length_filter_add_length_filter_not xs
            (fun i ↦ decide ((σ pivot).coord ax < (σ i).coord ax))
          have heq_f :
              (xs.filter (fun i ↦ !decide ((σ pivot).coord ax < (σ i).coord ax))).length =
              (xs.filter (fun i ↦ decide ((σ i).coord ax ≤ (σ pivot).coord ax))).length := by
            congr 1; congr 1; funext i
            by_cases h : (σ pivot).coord ax < (σ i).coord ax
            · have h2 : ¬ (σ i).coord ax ≤ (σ pivot).coord ax := not_le.mpr h
              simp [h, h2]
            · have h2 : (σ i).coord ax ≤ (σ pivot).coord ax := le_of_not_gt h
              simp [h, h2]
          omega
        omega
      have harith : 15 * ((xs.length + 4) / 5) + 120 * ((xs.length + 4) / 5) + 2 * xs.length +
          120 * ((7 * xs.length) / 10 + 4) ≤ 120 * xs.length := by
        omega
      split_ifs with hk1 hlt_lt hk2 hgt_lt
      · have hrec_lt := ih lt.length hlt_lt lt k rfl
        omega
      · simp only [FreeM.countQueries_pure]; omega
      · simp only [FreeM.countQueries_pure]; omega
      · have hrec_gt := ih gt.length hgt_lt gt (k - lt.length - eq.length) rfl
        omega
      · simp only [FreeM.countQueries_pure]; omega

/-- Partition a list `xs` around its median along axis `ax` into `(pivot, left, right)` in
linear time. Under general position and `xs.Nodup`, `left.length = xs.length / 2` and
`right.length = xs.length - xs.length / 2`, with `pivot ∈ right`. -/
@[expose] def partitionMedianM {n : ℕ} (ax : Axis) (xs : List (Fin n)) (d : Fin n) :
    FreeM (CompOp n) (Fin n × List (Fin n) × List (Fin n)) := do
  let pivot ← selectAxisM ax (xs.length / 2) xs d
  let (lt, eq, gt) ← partitionByPivotM ax pivot xs
  pure (pivot, lt, eq ++ gt)

/-- Correctness specification of `partitionMedianM` on a nonempty duplicate-free list under
general position. -/
theorem partitionMedianM_spec {n : ℕ} (ax : Axis) {σ : Fin n → ColoredPoint}
    {S : Finset ColoredPoint} (hgp : IsGeneralPosition S) (hperm : IsPermutationOf σ S)
    {xs : List (Fin n)} (hne : xs ≠ []) (hnodup : xs.Nodup) (d : Fin n) :
    let res := (partitionMedianM ax xs d).eval (compOracle σ)
    let pivot := res.1
    let left := res.2.1
    let right := res.2.2
    pivot ∈ xs ∧
    left ++ right ~ xs ∧
    left.length = xs.length / 2 ∧
    right.length = xs.length - xs.length / 2 ∧
    (∀ i ∈ left, (σ i).coord ax < (σ pivot).coord ax) ∧
    (∀ i ∈ right, (σ pivot).coord ax ≤ (σ i).coord ax) ∧
    pivot ∈ right := by
  classical
  have hpos : 0 < xs.length := List.length_pos_of_ne_nil hne
  have hk : xs.length / 2 < xs.length := by omega
  set pivot := (selectAxisM ax (xs.length / 2) xs d).eval (compOracle σ)
  have hsel := selectAxisM_spec ax σ d xs.length xs (xs.length / 2) rfl hk
  have hpiv_mem : pivot ∈ xs := hsel.1
  have hlt_le :
      (xs.filter (fun i ↦ decide ((σ i).coord ax < (σ pivot).coord ax))).length ≤
        xs.length / 2 := hsel.2.1
  have hle_gt :
      xs.length / 2 <
        (xs.filter (fun i ↦ decide ((σ i).coord ax ≤ (σ pivot).coord ax))).length := hsel.2.2
  set part := (partitionByPivotM ax pivot xs).eval (compOracle σ)
  have hpart_spec := partitionByPivotM_spec ax σ pivot xs
  have hlt_eq : part.1 = xs.filter (fun i ↦ decide ((σ i).coord ax < (σ pivot).coord ax)) :=
    hpart_spec.1
  have heq_eq : part.2.1 = xs.filter (fun i ↦ decide ((σ i).coord ax = (σ pivot).coord ax)) :=
    hpart_spec.2.1
  have hgt_eq : part.2.2 = xs.filter (fun i ↦ decide ((σ pivot).coord ax < (σ i).coord ax)) :=
    hpart_spec.2.2
  have hpart_perm : part.1 ++ part.2.1 ++ part.2.2 ~ xs := partitionByPivotM_perm ax σ pivot xs
  have hsum : part.1.length + part.2.1.length + part.2.2.length = xs.length := by
    have := hpart_perm.length_eq
    simp only [List.length_append] at this
    exact this
  have heq_len1 : part.2.1.length = 1 := by
    have hnd_eq : part.2.1.Nodup := by
      rw [heq_eq]; exact hnodup.filter _
    have hpiv_in : pivot ∈ part.2.1 := by
      rw [heq_eq]; exact List.mem_filter.mpr ⟨hpiv_mem, decide_eq_true rfl⟩
    have hsub : ∀ i ∈ part.2.1, i = pivot := by
      intro i hi
      rw [heq_eq] at hi
      have hcoord : (σ i).coord ax = (σ pivot).coord ax :=
        of_decide_eq_true (List.mem_filter.mp hi).2
      by_contra hne_i
      have hσne : σ i ≠ σ pivot := fun h ↦ hne_i (hperm.1 h)
      have hxy := hgp (σ i) (hperm.mem i) (σ pivot) (hperm.mem pivot) hσne
      cases ax
      · exact hxy.1 hcoord
      · exact hxy.2 hcoord
    match hmatch : part.2.1 with
    | [] => rw [hmatch] at hpiv_in; cases hpiv_in
    | [_] => rfl
    | a :: b :: rest =>
      rw [hmatch] at hnd_eq
      have ha : a = pivot := hsub a (by rw [hmatch]; exact List.mem_cons_self)
      have hb : b = pivot := hsub b (by
        rw [hmatch]; exact List.mem_cons_of_mem a List.mem_cons_self)
      subst ha hb
      exact absurd List.mem_cons_self (List.nodup_cons.mp hnd_eq).1
  have hle_eq : (xs.filter (fun i ↦ decide ((σ i).coord ax ≤ (σ pivot).coord ax))).length =
      part.1.length + part.2.1.length := by
    have hfp : (xs.filter (fun i ↦ decide ((σ i).coord ax ≤ (σ pivot).coord ax))).length =
        (part.1.filter (fun i ↦ decide ((σ i).coord ax ≤ (σ pivot).coord ax))).length +
        (part.2.1.filter (fun i ↦ decide ((σ i).coord ax ≤ (σ pivot).coord ax))).length +
        (part.2.2.filter (fun i ↦ decide ((σ i).coord ax ≤ (σ pivot).coord ax))).length := by
      rw [← (hpart_perm.filter _).length_eq, List.filter_append, List.filter_append,
        List.length_append, List.length_append]
    rw [hfp]
    have h1 : part.1.filter (fun i ↦ decide ((σ i).coord ax ≤ (σ pivot).coord ax)) = part.1 := by
      rw [List.filter_eq_self]; intro i hi; rw [hlt_eq] at hi
      exact decide_eq_true (le_of_lt (of_decide_eq_true (List.mem_filter.mp hi).2))
    have h2 :
        part.2.1.filter (fun i ↦ decide ((σ i).coord ax ≤ (σ pivot).coord ax)) = part.2.1 := by
      rw [List.filter_eq_self]; intro i hi; rw [heq_eq] at hi
      exact decide_eq_true (le_of_eq (of_decide_eq_true (List.mem_filter.mp hi).2))
    have h3 : part.2.2.filter (fun i ↦ decide ((σ i).coord ax ≤ (σ pivot).coord ax)) = [] := by
      rw [List.filter_eq_nil_iff]; intro i hi; rw [hgt_eq] at hi
      simp [not_le.mpr (of_decide_eq_true (List.mem_filter.mp hi).2)]
    rw [h1, h2, h3, List.length_nil, add_zero]
  have hlt_len : part.1.length = xs.length / 2 := by
    rw [← hlt_eq] at hlt_le
    omega
  simp only [partitionMedianM, FreeM.eval_bind, FreeM.eval_pure]
  change pivot ∈ xs ∧
    part.1 ++ (part.2.1 ++ part.2.2) ~ xs ∧
    part.1.length = xs.length / 2 ∧
    (part.2.1 ++ part.2.2).length = xs.length - xs.length / 2 ∧
    (∀ i ∈ part.1, (σ i).coord ax < (σ pivot).coord ax) ∧
    (∀ i ∈ part.2.1 ++ part.2.2, (σ pivot).coord ax ≤ (σ i).coord ax) ∧
    pivot ∈ part.2.1 ++ part.2.2
  refine ⟨hpiv_mem, ?_, hlt_len, ?_, ?_, ?_, ?_⟩
  · simpa [List.append_assoc] using hpart_perm
  · rw [List.length_append]; omega
  · intro i hi; rw [hlt_eq] at hi; exact of_decide_eq_true (List.mem_filter.mp hi).2
  · intro i hi
    rcases List.mem_append.mp hi with hi1 | hi2
    · rw [heq_eq] at hi1; exact le_of_eq (of_decide_eq_true (List.mem_filter.mp hi1).2).symm
    · rw [hgt_eq] at hi2; exact le_of_lt (of_decide_eq_true (List.mem_filter.mp hi2).2)
  · exact List.mem_append_left _
      (by rw [heq_eq]; exact List.mem_filter.mpr ⟨hpiv_mem, decide_eq_true rfl⟩)

/-- `partitionMedianM` runs in at most `122 * xs.length` queries. -/
theorem partitionMedianM_countQueries_le {n : ℕ} (ax : Axis) (σ : Fin n → ColoredPoint)
    (xs : List (Fin n)) (d : Fin n) :
    (partitionMedianM ax xs d).countQueries (compOracle σ) ≤ 122 * xs.length := by
  simp only [partitionMedianM, FreeM.countQueries_bind, FreeM.countQueries_pure, add_zero]
  have h1 := selectAxisM_countQueries_le ax σ d xs.length xs (xs.length / 2) rfl
  have h2 := partitionByPivotM_countQueries ax σ
    ((selectAxisM ax (xs.length / 2) xs d).eval (compOracle σ)) xs
  omega

end Papers.arxiv_2106_05638
