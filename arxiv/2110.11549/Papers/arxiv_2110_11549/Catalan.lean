module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Neil J. Y. Fan, Yao Li, "On the Ehrhart
   Polynomial of Schubert Matroids", arXiv:2110.11549, https://arxiv.org/abs/2110.11549, DOI:
   https://doi.org/10.1007/s00454-023-00495-z. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2110_11549.CatalanPaths
public import Papers.arxiv_2110_11549.MainTheorem

import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Rotate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# $(a,b)$-Catalan Matroids, Strict-Return Counts, and Cycle Contraction

Formalization of strict-return Catalan Ehrhart counts and polynomials, cycle-contraction edge
subsets `contractedComp`, and the inclusion--exclusion signed appearance identities
(`Proposition \ref{lemma55}` and `Proposition \ref{prop53}`) for Neil J. Y. Fan and Yao Li,
*On the Ehrhart Polynomial of Schubert Matroids* (`arXiv:2110.11549`).

## Main declarations

- **Catalan counts & polynomials**: `catalanBarEhrhartCount`, `ehrhartCount_catalanSchubert`,
  `catalanBarEhrhartCount_one`, `ehrhartCount_catalanSchubert_one`,
  `ehrhartCount_catalanSchubert_eq_add`, `catalanEhrhartPoly`, `catalanBarEhrhartPoly`,
  `catalanBarCompEhrhartPoly`, `catalanBarCompEhrhartPoly_eval`,
  `catalanBarCompEhrhartPoly_eq_of_compCyclicEquiv`.
- **Cycle contraction & Proposition 5.3/5.5**: `contractedComp`,
  `cyclicShiftR_mem_catalanBarCompPathSet_rotate`, `pathComp_cyclicShiftR_take`,
  `exists_take_sum_eq_of_cyclicShiftR_mem`, `compAppearanceCount`, `prop_lemma55`,
  `signedAppearanceCount`, `prop_53`.

## Source correspondence

In `main.tex`:
- Section 1 (`main.tex:264-269`): `catalanBarEhrhartPoly`, `catalanBarCompEhrhartPoly`.
- Section 5 (`main.tex:976-1110, 1199-1416`): `ehrhartCount_catalanSchubert`,
  `ehrhartCount_catalanSchubert_eq_add`, `Proposition \ref{lemma55}`, and
  `Proposition \ref{prop53}`.

## Formalization Notes

None (see `CatalanPaths.lean` and `CatalanTheorem.lean` for Section 5/1 errata).
-/

public section

open Finset Polynomial

namespace Papers.arxiv_2110_11549

/-! ### 1. Catalan Ehrhart Counts and Strict-Return Polynomials -/

section CatalanCountsAndPolys

/-- Strict-return Catalan Ehrhart count $i(\overline{\mathbf{C}}_n^{a,b}, t)$
(`main.tex:1062`). -/
def catalanBarEhrhartCount (n a b t : ℕ) : ℕ :=
  ∑ c ∈ catalanBarPathSet n a b t, catalanPathWeight a b t c
theorem catalanBarEhrhartCount_def (n a b t : ℕ) : catalanBarEhrhartCount n a b t =
    ∑ c ∈ catalanBarPathSet n a b t, catalanPathWeight a b t c := by rfl

/-- Weighted lattice-path formula for `(catalanSchubert n a b).ehrhartCount t` (`main.tex:1003`). -/
theorem ehrhartCount_catalanSchubert (n a b t : ℕ) : (catalanSchubert n a b).ehrhartCount t =
    ∑ c ∈ catalanPathSet n a b t, catalanPathWeight a b t c := by
  rw [catalanSchubert_def, ehrhartCount_blocksSchubert]
  let e : Fin (catalanBlocks n a b).length ≃o Fin n := Fin.castOrderIso (catalanBlocks_length n a b)
  have hsum_le (f : Fin n → ℤ) (j : Fin (catalanBlocks n a b).length) :
      ∑ k ∈ univ.filter (· ≤ j), f (e k) = ∑ i ∈ univ.filter (· ≤ e j), f i :=
    Finset.sum_bij (fun k _ ↦ e k) (fun _ hk ↦ mem_filter.mpr ⟨mem_univ _,
        e.le_iff_le.mpr (mem_filter.mp hk).2⟩) (fun _ _ _ _ h ↦ e.injective h)
      (fun i hi ↦ ⟨e.symm i, mem_filter.mpr ⟨mem_univ _, e.le_iff_le.mp
        (by rw [e.apply_symm_apply]; exact (mem_filter.mp hi).2)⟩, e.apply_symm_apply i⟩)
      (fun _ _ ↦ rfl)
  refine Finset.sum_bij (fun c _ ↦ c ∘ e.symm) (fun c hc ↦ ?_) (fun _ _ _ _ h ↦ funext fun i ↦ ?_)
    (fun c' hc' ↦ ?_) (fun c _ ↦ ?_)
  · rw [mem_latticePathSet_iff] at hc; rw [mem_catalanPathSet_iff_uSeq_vSeq]
    refine ⟨(e.symm.toEquiv.sum_comp c).trans hc.1, isNonnegPath_iff.mpr fun j ↦ ?_,
      fun j ↦ ⟨(hc.2 (e.symm j)).1, (hc.2 (e.symm j)).2.1⟩⟩
    have hs := hsum_le (c ∘ e.symm) (e.symm j)
    simp only [Function.comp_apply, e.apply_symm_apply] at hs; exact hs ▸ (hc.2 (e.symm j)).2.2
  · simpa [e] using congrFun h (e i)
  · rw [mem_catalanPathSet_iff_uSeq_vSeq] at hc'
    exact ⟨c' ∘ e, mem_latticePathSet_iff.mpr ⟨(e.toEquiv.sum_comp c').trans hc'.1,
      fun j ↦ ⟨(hc'.2.2 (e j)).1, (hc'.2.2 (e j)).2,
        (hsum_le c' j).symm ▸ (isNonnegPath_iff.mp hc'.2.1) (e j)⟩⟩,
      funext fun i ↦ by simp [e]⟩
  · rw [pathWeightCount_def, catalanPathWeight_def, ← e.symm.toEquiv.prod_comp]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hget : (catalanBlocks n a b)[(e.symm.toEquiv j).1] = (a, b) := (List.mem_replicate.mp
      (by rw [← catalanBlocks_def]; exact List.getElem_mem (e.symm.toEquiv j).isLt)).2
    rw [hget]; rfl

/-- At `n = 1`, `catalanBarEhrhartCount 1 a b t = 0`. -/
@[simp] theorem catalanBarEhrhartCount_one (a b t : ℕ) : catalanBarEhrhartCount 1 a b t = 0 := by
  have hemp : catalanBarPathSet 1 a b t = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun c hc ↦
    let ⟨hcat, hne⟩ := (mem_catalanBarPathSet_iff_of_pos le_rfl).mp hc
    hne (Fin.sum_univ_one (f := c) ▸ (mem_catalanPathSet_iff.mp hcat).1)
  rw [catalanBarEhrhartCount_def, hemp, Finset.sum_empty]

/-- At `n = 1`, `(catalanSchubert 1 a b).ehrhartCount t = fCount a b 0 t` (`main.tex:269`). -/
@[simp] theorem ehrhartCount_catalanSchubert_one (a b t : ℕ) :
    (catalanSchubert 1 a b).ehrhartCount t = fCount a b 0 t := by
  rw [ehrhartCount_catalanSchubert]
  have hset : catalanPathSet 1 a b t = {0} := by
    ext c; simp only [mem_catalanPathSet_iff, Finset.mem_singleton]
    exact ⟨fun ⟨hs, _⟩ ↦ funext fun i ↦ by fin_cases i; simpa [Fin.sum_univ_one] using hs,
      fun h ↦ h ▸ ⟨by simp, isNonnegPath_iff.mpr fun _ ↦ by simp, fun j ↦ by fin_cases j; simp⟩⟩
  rw [hset, Finset.sum_singleton, catalanPathWeight_def, Fin.prod_univ_one]; rfl

/-- Decomposition `\eqref{cbar}` at lattice-point level (`1 ≤ n`). -/
theorem ehrhartCount_catalanSchubert_eq_add {n : ℕ} (hn : 1 ≤ n) (a b t : ℕ) :
    (catalanSchubert n a b).ehrhartCount t = catalanBarEhrhartCount n a b t +
      fCount a b 0 t * (catalanSchubert (n - 1) a b).ehrhartCount t := by
  let p : (Fin n → ℤ) → Prop := fun c ↦ c ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ ≠ 0
  have hfilt : (catalanPathSet n a b t).filter p = catalanBarPathSet n a b t := by
    ext c; simp [p, mem_catalanBarPathSet_iff_of_pos hn]
  rw [ehrhartCount_catalanSchubert, ehrhartCount_catalanSchubert,
    ← Finset.sum_filter_add_sum_filter_not (catalanPathSet n a b t) p, hfilt,
    ← catalanBarEhrhartCount_def]
  congr 1
  have hsum_cast (d : Fin n → ℤ) : ∑ i : Fin n, d i =
      (∑ i : Fin (n - 1), d ⟨i.1, by omega⟩) + d ⟨n - 1, by omega⟩ := by
    rw [← (finCongr (by omega : n - 1 + 1 = n)).sum_comp, Fin.sum_univ_castSucc]
    exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ _ ↦ rfl) (congrArg d (Fin.ext rfl))
  have hpeq (c : Fin n → ℤ) (c' : Fin (n - 1) → ℤ)
      (heq : ∀ i : Fin (n - 1), c ⟨i.1, by omega⟩ = c' i) :
      ∀ r ≤ n - 1, pathPrefix c' r = pathPrefix c r := fun r hr ↦ by
    induction r with | zero => simp | succ r ih =>
    rw [pathPrefix_succ_of_lt _ hr, pathPrefix_succ_of_lt c (by omega), ih (by omega), heq ⟨r, hr⟩]
  rw [Finset.mul_sum]; refine Finset.sum_bij (fun c _ i ↦ c ⟨i.1, by omega⟩)
    (fun c hc ↦ ?_) (fun c₁ hc₁ c₂ hc₂ h ↦ ?_) (fun c' hc' ↦ ?_) (fun c hc ↦ ?_)
  · obtain ⟨hcat, hlast⟩ := Finset.mem_filter.mp hc
    have hlast0 : c ⟨n - 1, by omega⟩ = 0 := not_ne_iff.mp hlast
    have hfree := catalanPathSet_subset_freePathSet n a b t hcat
    rw [← freePathSet_filter_isNonnegPath, Finset.mem_filter, mem_freePathSet_iff]
    refine ⟨⟨by linarith [hsum_cast c, (mem_freePathSet_iff.mp hfree).1],
      fun j ↦ (mem_freePathSet_iff.mp hfree).2 ⟨j.1, by omega⟩⟩,
      isNonnegPath_iff_pathPrefix.mpr fun m hm ↦ by
        rw [hpeq c _ (fun _ ↦ rfl) m hm]
        exact isNonnegPath_iff_pathPrefix.mp (mem_catalanPathSet_iff.mp hcat).2.1 m (by omega)⟩
  · have h1 := not_ne_iff.mp (Finset.mem_filter.mp hc₁).2
    have h2 := not_ne_iff.mp (Finset.mem_filter.mp hc₂).2
    funext i; by_cases hi : i.1 < n - 1; · exact congrFun h ⟨i.1, hi⟩
    · rw [show i = ⟨n - 1, by omega⟩ from Fin.ext (by dsimp; omega), h1, h2]
  · let c : Fin n → ℤ := fun i ↦ if hi : i.1 < n - 1 then c' ⟨i.1, hi⟩ else 0
    have hc'_free := catalanPathSet_subset_freePathSet (n - 1) a b t hc'
    have hsum_c : (∑ i : Fin (n - 1), c ⟨i.1, by omega⟩) = ∑ i : Fin (n - 1), c' i :=
      Finset.sum_congr rfl fun i _ ↦ by simp [c, i.isLt]
    have hc_free : c ∈ freePathSet n a b t := mem_freePathSet_iff.mpr ⟨by
      rw [hsum_cast c, hsum_c, show c ⟨n - 1, by omega⟩ = 0 by simp [c],
        (mem_freePathSet_iff.mp hc'_free).1, add_zero], fun j ↦ by
      by_cases hj : j.1 < n - 1
      · simpa [c, hj] using (mem_freePathSet_iff.mp hc'_free).2 ⟨j.1, hj⟩
      · simp only [c, hj, ↓reduceDIte]
        exact ⟨by linarith [(by positivity : (0 : ℤ) ≤ (b : ℤ) * t)], by positivity⟩⟩
    have hc_nn : IsNonnegPath c := isNonnegPath_iff_pathPrefix.mpr fun m hm ↦ by
      by_cases hm1 : m ≤ n - 1
      · rw [← hpeq c c' (fun i ↦ by simp [c, i.isLt]) m hm1]
        exact isNonnegPath_iff_pathPrefix.mp (mem_catalanPathSet_iff.mp hc').2.1 m hm1
      · rw [show m = n by omega, pathPrefix_length, (mem_freePathSet_iff.mp hc_free).1]
    exact ⟨c, Finset.mem_filter.mpr ⟨(freePathSet_filter_isNonnegPath n a b t).symm ▸
      Finset.mem_filter.mpr ⟨hc_free, hc_nn⟩, by simp [p, c]⟩, funext fun i ↦ by simp [c, i.isLt]⟩
  · have hlast0 : c ⟨n - 1, by omega⟩ = 0 := not_ne_iff.mp (Finset.mem_filter.mp hc).2
    let eCast : Fin ((n - 1) + 1) ≃ Fin n := finCongr (by omega)
    rw [catalanPathWeight_def, catalanPathWeight_def, ← eCast.prod_comp, Fin.prod_univ_castSucc,
      show c (eCast (Fin.last (n - 1))) = 0 from (congrArg c (Fin.ext rfl)).trans hlast0, mul_comm]
    exact congrArg (fCount a b 0 t * ·) (Finset.prod_congr rfl fun i _ ↦ rfl)

/-- Ehrhart polynomial of the `(a, b)`-Catalan Schubert matroid $\mathbf{C}_n^{a,b}$. -/
noncomputable def catalanEhrhartPoly (n a b : ℕ) : ℝ[X] := schubertEhrhartPoly (catalanBlocks n a b)
theorem catalanEhrhartPoly_def (n a b : ℕ) :
    catalanEhrhartPoly n a b = schubertEhrhartPoly (catalanBlocks n a b) := by rfl
theorem isEhrhartPoly_catalanSchubert (n a b : ℕ) :
    (catalanSchubert n a b).IsEhrhartPoly (catalanEhrhartPoly n a b) :=
  catalanSchubert_def n a b ▸ catalanEhrhartPoly_def n a b ▸
    isEhrhartPoly_schubertEhrhartPoly (catalanBlocks n a b)
@[simp] theorem catalanEhrhartPoly_eval (n a b t : ℕ) :
    (catalanEhrhartPoly n a b).eval (t : ℝ) = ((catalanSchubert n a b).ehrhartCount t : ℝ) :=
  isEhrhartPoly_catalanSchubert n a b t
@[simp] theorem catalanEhrhartPoly_zero (a b : ℕ) : catalanEhrhartPoly 0 a b = 1 := by
  refine Polynomial.eq_of_infinite_eval_eq _ _
    ((Set.infinite_range_of_injective Nat.cast_injective).mono ?_)
  rintro _ ⟨t, rfl⟩; have hemp : catalanPathSet 0 a b t = {0} := by
    ext c; simp [Finset.mem_singleton, Subsingleton.elim c 0, isNonnegPath_iff]
  simp [ehrhartCount_catalanSchubert, hemp, catalanPathWeight_def]
@[simp] theorem catalanEhrhartPoly_one (a b : ℕ) : catalanEhrhartPoly 1 a b = fPoly a b 0 := by
  refine Polynomial.eq_of_infinite_eval_eq _ _
    ((Set.infinite_range_of_injective Nat.cast_injective).mono ?_)
  rintro _ ⟨t, rfl⟩
  simp only [Set.mem_ofPred_eq, catalanEhrhartPoly_eval, ehrhartCount_catalanSchubert_one]
  exact (fPoly_eval_eq_fCount a b (c := 0) (by omega) (by omega)).symm

/-- Strict-return Catalan Ehrhart polynomial $i(\overline{\mathbf{C}}_n^{a,b}, t)$
(`main.tex:266`). -/
noncomputable def catalanBarEhrhartPoly (n a b : ℕ) : ℝ[X] :=
  if n = 0 then 1 else catalanEhrhartPoly n a b - fPoly a b 0 * catalanEhrhartPoly (n - 1) a b
theorem catalanBarEhrhartPoly_def (n a b : ℕ) : catalanBarEhrhartPoly n a b =
    if n = 0 then 1
    else catalanEhrhartPoly n a b - fPoly a b 0 * catalanEhrhartPoly (n - 1) a b := by rfl
/-- Evaluation bridge `(catalanBarEhrhartPoly n a b).eval t = catalanBarEhrhartCount n a b t`. -/
@[simp] theorem catalanBarEhrhartPoly_eval (n a b t : ℕ) :
    (catalanBarEhrhartPoly n a b).eval (t : ℝ) = (catalanBarEhrhartCount n a b t : ℝ) := by
  rcases eq_or_ne n 0 with rfl | hn0
  · have h0 : catalanBarPathSet 0 a b t = {0} := by
      ext c; simp [mem_catalanBarPathSet_iff, mem_catalanPathSet_iff,
        Subsingleton.elim c 0, isNonnegPath_iff]
    simp [catalanBarEhrhartPoly_def, catalanBarEhrhartCount_def, h0, catalanPathWeight_def]
  · rw [catalanBarEhrhartPoly_def, ite_eq_right (fun h ↦ absurd h hn0), Polynomial.eval_sub,
      Polynomial.eval_mul, catalanEhrhartPoly_eval, catalanEhrhartPoly_eval,
      fPoly_eval_eq_fCount a b (c := 0) (by omega) (by omega)]
    have hadd := congrArg (Nat.cast (R := ℝ))
      (ehrhartCount_catalanSchubert_eq_add (Nat.pos_of_ne_zero hn0) a b t)
    push_cast at hadd; linarith
/-- At `n = 1`, `catalanBarEhrhartPoly 1 a b = 0`. -/
@[simp] theorem catalanBarEhrhartPoly_one (a b : ℕ) : catalanBarEhrhartPoly 1 a b = 0 := by
  refine Polynomial.eq_of_infinite_eval_eq _ _
    ((Set.infinite_range_of_injective Nat.cast_injective).mono ?_)
  rintro _ ⟨t, rfl⟩; simp

/-- Composition strict-return Ehrhart polynomial $i(\overline{\mathbf{C}}_\sigma^{a,b}, t)$
(`main.tex:264`). -/
noncomputable def catalanBarCompEhrhartPoly (σ : List ℕ) (a b : ℕ) : ℝ[X] :=
  (σ.map fun m ↦ catalanBarEhrhartPoly m a b).prod
theorem catalanBarCompEhrhartPoly_def (σ : List ℕ) (a b : ℕ) :
    catalanBarCompEhrhartPoly σ a b = (σ.map fun m ↦ catalanBarEhrhartPoly m a b).prod := by rfl
theorem catalanBarCompEhrhartPoly_eval_eq_prod (σ : List ℕ) (a b t : ℕ) :
    (catalanBarCompEhrhartPoly σ a b).eval (t : ℝ) =
      (σ.map fun m ↦ (catalanBarEhrhartCount m a b t : ℝ)).prod := by
  rw [catalanBarCompEhrhartPoly_def]; induction σ with | nil => simp | cons m σ ih => simp [ih]
/-- Evaluation of `catalanBarCompEhrhartPoly σ a b` equals the sum of weights over
`catalanBarCompPathSet a b t σ`. -/
theorem catalanBarCompEhrhartPoly_eval (σ : List ℕ) (a b t : ℕ) :
    (catalanBarCompEhrhartPoly σ a b).eval (t : ℝ) =
      ∑ c ∈ catalanBarCompPathSet a b t σ, (catalanPathWeight a b t c : ℝ) := by
  have hcast : (σ.map fun m ↦ (catalanBarEhrhartCount m a b t : ℝ)).prod =
      ((σ.map fun m ↦ ∑ c ∈ catalanBarPathSet m a b t, catalanPathWeight a b t c).prod : ℝ) := by
    induction σ with | nil => simp | cons m σ ih =>
    rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, Nat.cast_mul, ih,
      catalanBarEhrhartCount_def]
  rw [catalanBarCompEhrhartPoly_eval_eq_prod, hcast, ← sum_catalanBarCompPathSet_weight,
    Nat.cast_sum]
/-- Cyclically equivalent compositions have identical `catalanBarCompEhrhartPoly`. -/
theorem catalanBarCompEhrhartPoly_eq_of_compCyclicEquiv {σ τ : List ℕ}
    (h : CompCyclicEquiv σ τ) (a b : ℕ) :
    catalanBarCompEhrhartPoly σ a b = catalanBarCompEhrhartPoly τ a b := by
  obtain ⟨k, rfl⟩ := (compCyclicEquiv_def σ τ).mp h
  rw [catalanBarCompEhrhartPoly_def, catalanBarCompEhrhartPoly_def]
  exact ((List.rotate_perm σ k).map fun m ↦ catalanBarEhrhartPoly m a b).prod_eq.symm

end CatalanCountsAndPolys

/-! ### 2. Circle Contraction, `Proposition \ref{lemma55}`, and `Proposition \ref{prop53}` -/

section CircleContraction

private lemma take_sum_le_sum (ls : List ℕ) (k : ℕ) : (ls.take k).sum ≤ ls.sum := by
  have h := congrArg List.sum (List.take_append_drop k ls); rw [List.sum_append] at h; omega
private lemma take_sum_lt_sum_of_lt {ls : List ℕ} (hls : ∀ x ∈ ls, 1 ≤ x) {k : ℕ}
    (hk : k < ls.length) : (ls.take k).sum < ls.sum := by
  obtain ⟨x, _, hx⟩ := List.exists_cons_of_ne_nil (l := ls.drop k)
    (fun h ↦ by rw [List.drop_eq_nil_iff] at h; omega)
  have := hls x (List.mem_of_mem_drop (hx ▸ List.mem_cons_self))
  have hds := congrArg List.sum (List.take_append_drop k ls)
  rw [hx, List.sum_append, List.sum_cons] at hds; omega
private lemma take_sum_strictMono_of_pos {ls : List ℕ} (hls : ∀ l ∈ ls, 1 ≤ l)
    {i j : ℕ} (hij : i < j) (hj : j ≤ ls.length) : (ls.take i).sum < (ls.take j).sum := by
  have ha := congrArg List.sum (List.take_add (i := i + 1) (j := j - (i + 1)) (l := ls))
  rw [show i + 1 + (j - (i + 1)) = j by omega, List.sum_append] at ha
  have h1 : (ls.take (i + 1)).sum ≤ (ls.take j).sum := by omega
  rw [List.take_succ_eq_append_getElem (lt_of_lt_of_le hij hj), List.sum_append,
    List.sum_singleton] at h1
  have := hls ls[i] (List.getElem_mem (lt_of_lt_of_le hij hj)); omega
private lemma catalanBarPathSet_cast {a b t m n : ℕ} (hm : m = n) {d : Fin m → ℤ}
    (hd : d ∈ catalanBarPathSet m a b t) :
    (d ∘ Fin.cast hm.symm) ∈ catalanBarPathSet n a b t := by subst hm; exact hd
private lemma mem_catalanBarCompPathSet_nil (a b t : ℕ) (f : Fin ([] : List ℕ).sum → ℤ) :
    f ∈ catalanBarCompPathSet a b t [] := by
  have hsum := sum_catalanBarCompPathSet_weight a b t []; rw [List.map_nil, List.prod_nil] at hsum
  obtain ⟨g, _⟩ := show (catalanBarCompPathSet a b t []).Nonempty by
    by_contra h; rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.sum_empty] at hsum; omega
  rwa [show f = g from funext fun x ↦ Fin.elim0 (Fin.cast List.sum_nil x)]
private def blockSums (τ : List ℕ) : List ℕ → List ℕ
  | [] => [] | l :: ls => (τ.take l).sum :: blockSums (τ.drop l) ls
private lemma blockSums_length (τ ls : List ℕ) : (blockSums τ ls).length = ls.length := by
  induction ls generalizing τ with | nil => rfl | cons l ls ih => simp [blockSums, ih]
private lemma blockSums_sum (τ ls : List ℕ) (h : ls.sum = τ.length) :
    (blockSums τ ls).sum = τ.sum := by
  induction ls generalizing τ with
  | nil => rw [List.sum_nil] at h; rw [List.length_eq_zero_iff.mp h.symm]; rfl
  | cons l ls ih => rw [List.sum_cons] at h; rw [blockSums, List.sum_cons,
      ih (τ.drop l) (by rw [List.length_drop]; omega), ← List.sum_append, List.take_append_drop]
private lemma blockSums_take_sum (τ ls : List ℕ) :
    blockSums τ ls = blockSums (τ.take ls.sum) ls := by
  induction ls generalizing τ with | nil => simp [blockSums] | cons l ls ih =>
  simp only [List.sum_cons, blockSums, List.take_take, Nat.min_eq_left (Nat.le_add_right l _),
    List.drop_take, show l + ls.sum - l = ls.sum by omega]; rw [ih (τ.drop l)]
private lemma two_le_of_mem_blockSums {τ ls : List ℕ} (hτ : ∀ x ∈ τ, 2 ≤ x)
    (hls1 : ∀ l ∈ ls, 1 ≤ l) (hsum : ls.sum = τ.length) : ∀ x ∈ blockSums τ ls, 2 ≤ x := by
  induction ls generalizing τ with | nil => simp [blockSums] | cons l ls ih =>
  intro x hx; rw [blockSums, List.mem_cons] at hx
  have hl1 := hls1 l List.mem_cons_self; simp only [List.sum_cons] at hsum
  rcases hx with rfl | hx
  · have hne : τ.take l ≠ [] := fun h0 ↦ by
      have hlen := congrArg List.length h0
      rw [List.length_take_of_le (by omega), List.length_nil] at hlen; omega
    obtain ⟨a, _, ha⟩ := List.exists_cons_of_ne_nil hne
    have := hτ a (List.mem_of_mem_take (ha ▸ List.mem_cons_self)); rw [ha, List.sum_cons]; omega
  · exact ih (fun y hy ↦ hτ y (List.mem_of_mem_drop hy))
      (fun y hy ↦ hls1 y (List.mem_cons_of_mem l hy)) (by rw [List.length_drop]; omega) x hx
private lemma isBlockMerge_blockSums {τ ls : List ℕ} (hls1 : ∀ l ∈ ls, 1 ≤ l)
    (hsum : ls.sum = τ.length) : IsBlockMerge τ (blockSums τ ls) := by
  induction ls generalizing τ with
  | nil => rw [List.sum_nil] at hsum; rw [List.length_eq_zero_iff.mp hsum.symm, blockSums]
           exact isBlockMerge_nil_nil
  | cons l ls ih => rw [List.sum_cons] at hsum; rw [blockSums, isBlockMerge_cons_iff]; exact
      ⟨l, hls1 l List.mem_cons_self, by omega, rfl,
        ih (fun y hy ↦ hls1 y (List.mem_cons_of_mem l hy)) (by rw [List.length_drop]; omega)⟩
private lemma blockSums_append (τ₁ τ₂ ls₁ ls₂ : List ℕ) (h₁ : ls₁.sum = τ₁.length) :
    blockSums (τ₁ ++ τ₂) (ls₁ ++ ls₂) = blockSums τ₁ ls₁ ++ blockSums τ₂ ls₂ := by
  induction ls₁ generalizing τ₁ with
  | nil => rw [List.sum_nil] at h₁; rw [List.length_eq_zero_iff.mp h₁.symm]; rfl
  | cons l ls₁ ih => rw [List.sum_cons] at h₁; rw [List.cons_append, blockSums, blockSums,
      List.cons_append, List.take_append_of_le_length (by omega),
      List.drop_append_of_le_length (by omega), ih (τ₁.drop l) (by rw [List.length_drop]; omega)]
private lemma blockSums_rotate {τ ls : List ℕ} (hsum : ls.sum = τ.length) {j : ℕ}
    (hj : j ≤ ls.length) :
    blockSums (τ.rotate (ls.take j).sum) (ls.rotate j) = (blockSums τ ls).rotate j := by
  set s := (ls.take j).sum; have hs_le : s ≤ τ.length := hsum ▸ take_sum_le_sum ls j
  have h1 : (ls.take j).sum = (τ.take s).length := by simp [s, hs_le]
  have h2 : (ls.drop j).sum = (τ.drop s).length := by
    have hs := congrArg List.sum (List.take_append_drop j ls)
    rw [List.sum_append, hsum] at hs; rw [List.length_drop]; omega
  have hrot_app : (blockSums (τ.take s) (ls.take j) ++ blockSums (τ.drop s) (ls.drop j)).rotate j
      = blockSums (τ.drop s) (ls.drop j) ++ blockSums (τ.take s) (ls.take j) := by
    have hb : (blockSums (τ.take s) (ls.take j)).length = j := by
      rw [blockSums_length, List.length_take_of_le hj]
    conv_lhs => arg 2; rw [← hb]
    rw [List.rotate_eq_drop_append_take (by simp), List.drop_left, List.take_left]
  rw [List.rotate_eq_drop_append_take hs_le, List.rotate_eq_drop_append_take hj,
    blockSums_append _ _ _ _ h2]
  conv_rhs => rw [← List.take_append_drop s τ, ← List.take_append_drop j ls,
    blockSums_append _ _ _ _ h1, hrot_app]
private def takeLenForSum : List ℕ → ℕ → ℕ
  | [], _ => 0 | x :: xs, target => if target ≤ x then 1 else 1 + takeLenForSum xs (target - x)
private lemma takeLenForSum_spec {τ : List ℕ} (hτ : ∀ y ∈ τ, 1 ≤ y) {k x : ℕ}
    (hk1 : 1 ≤ k) (hkle : k ≤ τ.length) (hsum : (τ.take k).sum = x) : takeLenForSum τ x = k := by
  induction k generalizing τ x with | zero => omega | succ k ih =>
  rcases τ with _ | ⟨a, xs⟩; · simp at hkle
  simp only [List.take_succ_cons, List.sum_cons] at hsum; cases k with
  | zero => have := hτ a List.mem_cons_self; simp at hsum; simp [takeLenForSum, show x ≤ a by omega]
  | succ k =>
      have hxs1 : ∀ y ∈ xs, 1 ≤ y := fun y hy ↦ hτ y (List.mem_cons_of_mem a hy)
      have hpos : 1 ≤ (xs.take (k + 1)).sum := by
        rcases xs with _ | ⟨b, _⟩; · simp at hkle
        have := hxs1 b List.mem_cons_self; simp only [List.take_succ_cons, List.sum_cons]; omega
      have ih' := ih hxs1 (by omega) (by simp only [List.length_cons] at hkle; omega)
        (by omega : (xs.take (k + 1)).sum = x - a)
      simp only [takeLenForSum, show ¬ x ≤ a by omega, ↓reduceIte, ih']; omega
private def mergeLens (τ : List ℕ) : List ℕ → List ℕ
  | [] => [] | x :: σ => let k := takeLenForSum τ x; k :: mergeLens (τ.drop k) σ
private lemma mergeLens_spec {τ σ : List ℕ} (hτ : ∀ y ∈ τ, 1 ≤ y) (hbm : IsBlockMerge τ σ) :
    (∀ l ∈ mergeLens τ σ, 1 ≤ l) ∧ (mergeLens τ σ).sum = τ.length ∧
      blockSums τ (mergeLens τ σ) = σ := by
  induction σ generalizing τ with
  | nil => rw [isBlockMerge_nil_iff] at hbm; subst hbm; simp [mergeLens, blockSums]
  | cons x σ ih =>
      obtain ⟨k, hk1, hkle, hksum, hdrop⟩ := (isBlockMerge_cons_iff τ x σ).mp hbm
      obtain ⟨ih1, ihs, ihb⟩ := ih (fun y hy ↦ hτ y (List.mem_of_mem_drop hy)) hdrop
      rw [mergeLens, takeLenForSum_spec hτ hk1 hkle hksum]
      exact ⟨fun l hl ↦ (List.mem_cons.mp hl).elim (· ▸ hk1) (ih1 l),
        by rw [List.sum_cons, ihs, List.length_drop]; omega, by rw [blockSums, ihb, hksum]⟩
private lemma mergeLens_blockSums {τ ls : List ℕ} (hτ : ∀ y ∈ τ, 1 ≤ y)
    (hls1 : ∀ l ∈ ls, 1 ≤ l) (hsum : ls.sum = τ.length) : mergeLens τ (blockSums τ ls) = ls := by
  induction ls generalizing τ with | nil => simp [blockSums, mergeLens] | cons l ls ih =>
  rw [List.sum_cons] at hsum
  rw [blockSums, mergeLens, takeLenForSum_spec hτ (hls1 l List.mem_cons_self) (by omega) rfl,
    ih (fun y hy ↦ hτ y (List.mem_of_mem_drop hy))
      (fun y hy ↦ hls1 y (List.mem_cons_of_mem l hy)) (by rw [List.length_drop]; omega)]
private def contractedLens (n : ℕ) (K : Finset (Fin n)) : List ℕ :=
  if hK : K.Nonempty then
    let e := K.orderEmbOfFin rfl; let k₀ := (e ⟨0, Finset.card_pos.mpr hK⟩).1
    List.ofFn fun m : Fin K.card ↦
      if hm : m.1 + 1 < K.card then (e ⟨m.1 + 1, hm⟩).1 - (e m).1 else n - (e m).1 + k₀
  else []
private lemma contractedLens_length (n : ℕ) (K : Finset (Fin n)) :
    (contractedLens n K).length = K.card := by
  by_cases hK : K.Nonempty; · simp [contractedLens, hK]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hK]; simp [contractedLens]
private lemma contractedLens_pos {n : ℕ} {K : Finset (Fin n)} (hK : K.Nonempty) :
    ∀ l ∈ contractedLens n K, 1 ≤ l := by
  intro l hl; simp only [contractedLens, hK, ↓reduceDIte, List.mem_ofFn] at hl
  obtain ⟨m, rfl⟩ := hl; by_cases hm : m.1 + 1 < K.card
  · have hlt : (K.orderEmbOfFin rfl m).1 < (K.orderEmbOfFin rfl ⟨m.1 + 1, hm⟩).1 :=
      (K.orderEmbOfFin rfl).strictMono (Fin.mk_lt_mk.mpr (by omega) : m < ⟨m.1 + 1, hm⟩)
    simp only [hm, ↓reduceDIte]; omega
  · simp only [hm, ↓reduceDIte]; have hlt := (K.orderEmbOfFin rfl m).isLt; omega
private lemma sum_take_contractedLens {n : ℕ} {K : Finset (Fin n)} (hK : K.Nonempty) (j : ℕ)
    (hj : j ≤ K.card) : ((contractedLens n K).take j).sum = if h : j < K.card then
      (K.orderEmbOfFin rfl ⟨j, h⟩).1 - (K.orderEmbOfFin rfl ⟨0, Finset.card_pos.mpr hK⟩).1
    else n := by
  let e := K.orderEmbOfFin rfl; let k₀ := (e ⟨0, Finset.card_pos.mpr hK⟩).1
  induction j with | zero => simp [Finset.card_pos.mpr hK] | succ j ih =>
  have hjlt : j < K.card := Nat.lt_of_succ_le hj
  have hlen : j < (contractedLens n K).length := (contractedLens_length n K).symm ▸ hjlt
  rw [List.take_succ_eq_append_getElem hlen, List.sum_append, List.sum_singleton, ih hjlt.le]
  simp only [hjlt, ↓reduceDIte, show (contractedLens n K)[j]'hlen = if hm : j + 1 < K.card then
      (e ⟨j + 1, hm⟩).1 - (e ⟨j, hjlt⟩).1 else n - (e ⟨j, hjlt⟩).1 + k₀ by
    simp [contractedLens, hK, e, k₀]]
  have h0le : k₀ ≤ (e ⟨j, hjlt⟩).1 := e.monotone (Fin.mk_le_mk.mpr (Nat.zero_le j))
  by_cases h1 : j + 1 < K.card
  · have hlt : (e ⟨j, hjlt⟩).1 < (e ⟨j + 1, h1⟩).1 :=
      e.strictMono (Fin.mk_lt_mk.mpr (by omega) : (⟨j, hjlt⟩ : Fin K.card) < ⟨j + 1, h1⟩)
    simp only [h1, ↓reduceDIte]; dsimp only [e, k₀] at *; omega
  · have hlt : (e ⟨j, hjlt⟩).1 < n := (e ⟨j, hjlt⟩).isLt
    simp only [h1, ↓reduceDIte]; dsimp only [e, k₀] at *; omega
private lemma contractedLens_sum {n : ℕ} {K : Finset (Fin n)} (hK : K.Nonempty) :
    (contractedLens n K).sum = n := by
  have h := sum_take_contractedLens hK K.card le_rfl
  simp only [lt_irrefl, ↓reduceDIte] at h; rwa [← contractedLens_length n K, List.take_length] at h

/-- Edge-contraction composition obtained from `π` by keeping edges in `K`
(`main.tex:1273-1277`). -/
def contractedComp (π : List ℕ) (K : Finset (Fin π.length)) : List ℕ :=
  if hK : K.Nonempty then
    blockSums (π.rotate (((K.orderEmbOfFin rfl) ⟨0, Finset.card_pos.mpr hK⟩).1 + 1))
      (contractedLens π.length K)
  else []
theorem contractedComp_length (π : List ℕ) (K : Finset (Fin π.length)) :
    (contractedComp π K).length = K.card := by
  by_cases hK : K.Nonempty; · simp [contractedComp, hK, blockSums_length, contractedLens_length]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hK]; simp [contractedComp]
theorem contractedComp_sum {π : List ℕ} {K : Finset (Fin π.length)} (hK : K.Nonempty) :
    (contractedComp π K).sum = π.sum := by
  simp only [contractedComp, hK, ↓reduceDIte]
  rw [blockSums_sum _ _ (by rw [List.length_rotate, contractedLens_sum hK]),
    (List.rotate_perm π _).sum_eq]
theorem two_le_of_mem_contractedComp {π : List ℕ} (hπ : ∀ x ∈ π, 2 ≤ x)
    (K : Finset (Fin π.length)) : ∀ x ∈ contractedComp π K, 2 ≤ x := by
  by_cases hK : K.Nonempty
  · simp only [contractedComp, hK, ↓reduceDIte]
    exact two_le_of_mem_blockSums (fun x hx ↦ hπ x ((List.rotate_perm π _).mem_iff.mp hx))
      (contractedLens_pos hK) (by rw [List.length_rotate, contractedLens_sum hK])
  · simp [contractedComp, hK]

private lemma isBlockMerge_length_le {τ σ : List ℕ} (h : IsBlockMerge τ σ) : σ.length ≤ τ.length :=
  by induction σ generalizing τ with | nil => simp | cons x σ ih =>
  obtain ⟨k, _, _, _, hd⟩ := (isBlockMerge_cons_iff τ x σ).mp h
  have := ih hd; rw [List.length_drop] at this; simp only [List.length_cons]; omega
private lemma isBlockMerge_eq_of_length_le {τ σ : List ℕ} (h : IsBlockMerge τ σ)
    (hle : τ.length ≤ σ.length) : τ = σ := by
  induction σ generalizing τ with | nil => rwa [isBlockMerge_nil_iff] at h | cons x σ ih =>
  obtain ⟨k, hk1, hkle, hs, hd⟩ := (isBlockMerge_cons_iff τ x σ).mp h
  have hlen := isBlockMerge_length_le hd; rw [List.length_drop] at hlen
  simp only [List.length_cons] at hle; have hk : k = 1 := by omega
  subst hk; rcases τ with _ | ⟨a, τ'⟩; · simp at hkle
  simp only [List.take_succ_cons, List.take_zero, List.sum_cons, List.sum_nil, add_zero,
    List.drop_succ_cons, List.drop_zero] at hs hd; subst hs
  rw [ih hd (by simp only [List.length_cons] at hle; omega)]
private lemma isBlockMerge_sum_eq {τ σ : List ℕ} (h : IsBlockMerge τ σ) : τ.sum = σ.sum := by
  induction σ generalizing τ with
  | nil => rw [isBlockMerge_nil_iff] at h; subst h; rfl
  | cons x σ ih => obtain ⟨k, _, _, hs, hd⟩ := (isBlockMerge_cons_iff τ x σ).mp h
                   rw [← List.take_append_drop k τ, List.sum_append, hs, ih hd, List.sum_cons]
private lemma isBlockMerge_append_iff_left {τ σ₁ σ₂ : List ℕ} (h : IsBlockMerge τ (σ₁ ++ σ₂)) :
    ∃ r ≤ τ.length, IsBlockMerge (τ.take r) σ₁ ∧ IsBlockMerge (τ.drop r) σ₂ := by
  induction σ₁ generalizing τ with
  | nil => exact ⟨0, Nat.zero_le _, by simp [isBlockMerge_nil_nil], by simpa using h⟩
  | cons x σ₁ ih =>
      rw [List.cons_append] at h
      obtain ⟨k, hk1, hkle, hs, hd⟩ := (isBlockMerge_cons_iff τ x (σ₁ ++ σ₂)).mp h
      obtain ⟨r', hr', hbm1, hbm2⟩ := ih hd; rw [List.length_drop] at hr'
      exact ⟨k + r', by omega, (isBlockMerge_cons_iff _ _ _).mpr ⟨k, hk1,
        by rw [List.length_take_of_le (by omega)]; omega,
        by rw [List.take_take, Nat.min_eq_left (by omega), hs],
        by rwa [show (τ.take (k + r')).drop k = (τ.drop k).take r' by
          rw [List.drop_take, show k + r' - k = r' by omega]]⟩,
        by simpa [List.drop_drop, Nat.add_comm] using hbm2⟩
private lemma mem_catalanBarCompPathSet_congr {a b t : ℕ} {τ₁ τ₂ : List ℕ} (h : τ₁ = τ₂)
    {n : ℕ} (h₁ : τ₁.sum = n) (h₂ : τ₂.sum = n) {c : Fin n → ℤ} :
    (c ∘ Fin.cast h₁) ∈ catalanBarCompPathSet a b t τ₁ ↔
      (c ∘ Fin.cast h₂) ∈ catalanBarCompPathSet a b t τ₂ := by subst h; rfl
private lemma mem_catalanBarCompPathSet_append_iff (a b t : ℕ) (τ₁ τ₂ : List ℕ)
    (c : Fin (τ₁.sum + τ₂.sum) → ℤ) :
    (c ∘ Fin.cast List.sum_append) ∈ catalanBarCompPathSet a b t (τ₁ ++ τ₂) ↔
      (fun i : Fin τ₁.sum ↦ c ⟨i.1, by omega⟩) ∈ catalanBarCompPathSet a b t τ₁ ∧
        (fun j : Fin τ₂.sum ↦ c ⟨τ₁.sum + j.1, by omega⟩) ∈ catalanBarCompPathSet a b t τ₂ := by
  induction τ₁ with
  | nil =>
      rw [mem_catalanBarCompPathSet_congr (List.nil_append τ₂) List.sum_append
        (by simp : τ₂.sum = ([] : List ℕ).sum + τ₂.sum),
        show (c ∘ Fin.cast (by simp : τ₂.sum = ([] : List ℕ).sum + τ₂.sum)) =
        fun j : Fin τ₂.sum ↦ c ⟨([] : List ℕ).sum + j.1, by omega⟩ from
        funext fun j ↦ congrArg c (Fin.ext (Nat.zero_add j.1).symm)]
      exact ⟨fun h ↦ ⟨mem_catalanBarCompPathSet_nil a b t _, h⟩, fun h ↦ h.2⟩
  | cons m τ₁ ih =>
      have hsum1 : (m :: (τ₁ ++ τ₂)).sum = (m :: τ₁).sum + τ₂.sum := by
        rw [List.sum_cons, List.sum_cons, List.sum_append, Nat.add_assoc]
      rw [mem_catalanBarCompPathSet_congr List.cons_append List.sum_append hsum1,
        mem_catalanBarCompPathSet_cons_iff, mem_catalanBarCompPathSet_cons_iff]
      let c' : Fin (τ₁.sum + τ₂.sum) → ℤ := fun j ↦ c ⟨m + j.1, by rw [List.sum_cons]; omega⟩
      have hc' : (fun j : Fin (τ₁ ++ τ₂).sum ↦ (c ∘ Fin.cast hsum1) ⟨m + j.1, by
          have := j.isLt; rw [List.sum_cons]; omega⟩) = (c' ∘ Fin.cast List.sum_append) := rfl
      have h3 : (fun j : Fin τ₂.sum ↦ c' ⟨τ₁.sum + j.1, by omega⟩) =
          fun j : Fin τ₂.sum ↦ c ⟨(m :: τ₁).sum + j.1, by omega⟩ :=
        funext fun j ↦ congrArg c (Fin.ext (by simp [List.sum_cons]; omega))
      rw [hc', ih c', h3]; tauto

theorem cyclicShiftR_mem_catalanBarCompPathSet_rotate {n a b t : ℕ} (τ : List ℕ)
    (hτ : τ.sum = n) {j : ℕ} (hj : j ≤ τ.length) (c : Fin n → ℤ) :
    (c ∘ Fin.cast hτ) ∈ catalanBarCompPathSet a b t τ ↔
      ((cyclicShiftR (τ.take j).sum c) ∘ Fin.cast ((List.rotate_perm τ j).sum_eq.trans hτ)) ∈
        catalanBarCompPathSet a b t (τ.rotate j) := by
  have hn_sum : (τ.take j).sum + (τ.drop j).sum = n := by
    rw [← List.sum_append, List.take_append_drop, hτ]
  have hs : (τ.take j ++ τ.drop j).sum = n := by rw [List.take_append_drop, hτ]
  have hs' : (τ.drop j ++ τ.take j).sum = n := by
    rw [← List.rotate_eq_drop_append_take hj, (List.rotate_perm τ j).sum_eq, hτ]
  let ca : Fin ((τ.take j).sum + (τ.drop j).sum) → ℤ := c ∘ Fin.cast hn_sum
  let cb : Fin ((τ.drop j).sum + (τ.take j).sum) → ℤ :=
    (cyclicShiftR (τ.take j).sum c) ∘ Fin.cast (by omega)
  rw [mem_catalanBarCompPathSet_congr (List.take_append_drop j τ).symm hτ hs,
    mem_catalanBarCompPathSet_congr (List.rotate_eq_drop_append_take hj)
      ((List.rotate_perm τ j).sum_eq.trans hτ) hs',
    show (c ∘ Fin.cast hs) = ca ∘ Fin.cast List.sum_append from rfl,
    show (cyclicShiftR (τ.take j).sum c ∘ Fin.cast hs') = cb ∘ Fin.cast List.sum_append from rfl,
    mem_catalanBarCompPathSet_append_iff, mem_catalanBarCompPathSet_append_iff]
  rcases eq_or_ne n 0 with rfl | hn0
  · rw [show (fun i : Fin (τ.take j).sum ↦ ca ⟨i.1, by omega⟩) =
        fun i ↦ cb ⟨(τ.drop j).sum + i.1, by omega⟩ from funext fun i ↦ absurd i.isLt (by omega),
      show (fun k : Fin (τ.drop j).sum ↦ ca ⟨(τ.take j).sum + k.1, by omega⟩) =
        fun k ↦ cb ⟨k.1, by omega⟩ from funext fun k ↦ absurd k.isLt (by omega), and_comm]
  · have hn := Nat.pos_of_ne_zero hn0
    have hA : (fun i : Fin (τ.take j).sum ↦ ca ⟨i.1, by omega⟩) =
        fun i ↦ cb ⟨(τ.drop j).sum + i.1, by omega⟩ := funext fun i ↦ by
      dsimp only [ca, cb, Function.comp_def]; rw [cyclicShiftR_apply_of_pos hn]
      exact congrArg c (Fin.ext (by dsimp; rw [show (τ.drop j).sum + i.1 + (τ.take j).sum =
        n + i.1 by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]))
    have hB : (fun k : Fin (τ.drop j).sum ↦ ca ⟨(τ.take j).sum + k.1, by omega⟩) =
        fun k ↦ cb ⟨k.1, by omega⟩ := funext fun k ↦ by
      dsimp only [ca, cb, Function.comp_def]; rw [cyclicShiftR_apply_of_pos hn]
      exact congrArg c (Fin.ext (by dsimp; rw [Nat.add_comm k.1, Nat.mod_eq_of_lt (by omega)]))
    rw [hA, hB, and_comm]

theorem pathComp_cyclicShiftR_take {n a b t : ℕ} {c : Fin n → ℤ}
    (hc : c ∈ catalanBarPathSet n a b t) {j : ℕ} (hj : j ≤ (pathComp c).length) :
    cyclicShiftR ((pathComp c).take j).sum c ∈ catalanBarPathSet n a b t ∧
      pathComp (cyclicShiftR ((pathComp c).take j).sum c) = (pathComp c).rotate j := by
  set π := pathComp c; have hπ_sum : π.sum = n := sum_pathComp hc
  have hπ_2 : ∀ x ∈ π, 2 ≤ x := fun x hx ↦ two_le_of_mem_pathComp hc hx
  have hπ_1 : ∀ x ∈ π, 1 ≤ x := fun x hx ↦ le_trans (by omega) (hπ_2 x hx)
  rcases eq_or_ne n 0 with rfl | hn0
  · have hnil : π = [] := List.eq_nil_of_length_eq_zero (by
      by_contra h0; obtain ⟨x, _, hx⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos
        (Nat.pos_of_ne_zero h0))
      have := hπ_2 x (hx ▸ List.mem_cons_self); have := congrArg List.sum hx
      simp [hπ_sum] at this; omega)
    have hj0 : j = 0 := by rw [hnil, List.length_nil] at hj; omega
    subst hj0; simp only [List.take_zero, List.sum_nil, cyclicShiftR_zero, List.rotate_zero]
    exact ⟨hc, rfl⟩
  · have hrot_sum : (π.rotate j).sum = n := (List.rotate_perm π j).sum_eq.trans hπ_sum
    have hrot_1 : ∀ x ∈ π.rotate j, 1 ≤ x :=
      fun x hx ↦ hπ_1 x ((List.rotate_perm π j).mem_iff.mp hx)
    let c' := cyclicShiftR (π.take j).sum c
    have hc'_comp : (c' ∘ Fin.cast hrot_sum) ∈ catalanBarCompPathSet a b t (π.rotate j) :=
      (cyclicShiftR_mem_catalanBarCompPathSet_rotate π hπ_sum hj c).mp
        (self_mem_catalanBarCompPathSet_pathComp hc)
    have hc' : c' ∈ catalanBarPathSet n a b t := catalanBarPathSet_cast hrot_sum
      (catalanBarCompPathSet_subset_catalanBarPathSet a b t (by omega) hrot_1 hc'_comp)
    refine ⟨hc', ?_⟩
    have hbm1 : IsBlockMerge (pathComp c') (π.rotate j) :=
      (mem_catalanBarCompPathSet_iff_isBlockMerge hc' (isComp_iff.mpr ⟨hrot_1, hrot_sum⟩)).mp
        hc'_comp
    obtain ⟨r, hr_le, hbm_drop, _⟩ :=
      isBlockMerge_append_iff_left ((List.rotate_eq_drop_append_take hj) ▸ hbm1)
    have hr_sum : ((pathComp c').take r).sum = n - (π.take j).sum := by
      have hs1 := isBlockMerge_sum_eq hbm_drop
      have hs2 := congrArg List.sum (List.take_append_drop j π)
      rw [List.sum_append, hπ_sum] at hs2; omega
    have hc_shift : cyclicShiftR ((pathComp c').take r).sum c' = c := by
      rw [hr_sum]; dsimp [c']
      rw [← cyclicShiftR_add, Nat.sub_add_cancel (hπ_sum ▸ take_sum_le_sum π j), cyclicShiftR_n]
    have hpc'_sum : (pathComp c').sum = n := sum_pathComp hc'
    have hc_comp := (cyclicShiftR_mem_catalanBarCompPathSet_rotate
      (pathComp c') hpc'_sum hr_le c').mp (self_mem_catalanBarCompPathSet_pathComp hc')
    rw [hc_shift] at hc_comp
    have hbm2 : IsBlockMerge π ((pathComp c').rotate r) :=
      (mem_catalanBarCompPathSet_iff_isBlockMerge hc (isComp_iff.mpr ⟨fun x hx ↦
        le_trans (by omega) (two_le_of_mem_pathComp hc'
          ((List.rotate_perm (pathComp c') r).mem_iff.mp hx)),
        (List.rotate_perm (pathComp c') r).sum_eq.trans hpc'_sum⟩)).mp hc_comp
    have hlen_le : (pathComp c').length ≤ (π.rotate j).length := by
      have hlen := isBlockMerge_length_le hbm2
      rwa [List.length_rotate, ← List.length_rotate π j] at hlen
    exact isBlockMerge_eq_of_length_le hbm1 hlen_le

private lemma pathPrefix_drop_eq {n : ℕ} (c : Fin n → ℤ) {k r : ℕ} (hkr : k + r ≤ n) :
    pathPrefix (fun j : Fin (n - k) ↦ c ⟨k + j.1, by omega⟩) r =
      pathPrefix c (k + r) - pathPrefix c k := by
  induction r with | zero => simp | succ r ih =>
  rw [pathPrefix_succ_of_lt _ (by omega : r < n - k), ih (by omega),
    show k + (r + 1) = (k + r) + 1 by omega, pathPrefix_succ_of_lt c (by omega)]; ring

theorem exists_take_sum_eq_of_cyclicShiftR_mem {n a b t : ℕ} (hn : 1 ≤ n) {c : Fin n → ℤ}
    (hc : c ∈ catalanBarPathSet n a b t) {k : ℕ} (hk : k ≤ n)
    (hc' : cyclicShiftR k c ∈ catalanBarPathSet n a b t) :
    ∃ j ≤ (pathComp c).length, ((pathComp c).take j).sum = k := by
  rcases eq_or_ne k 0 with rfl | hk0; · exact ⟨0, Nat.zero_le _, rfl⟩
  rcases eq_or_ne k n with rfl | hkn
  · exact ⟨(pathComp c).length, le_rfl, by rw [List.take_length, sum_pathComp hc]⟩
  have hk_lt : k < n := lt_of_le_of_ne hk hkn; have hc_cat := (mem_catalanBarPathSet_iff.mp hc).1
  have hc_sum := (mem_catalanPathSet_iff.mp hc_cat).1
  have hc_nn := (mem_catalanPathSet_iff.mp hc_cat).2.1
  have hc_free := catalanPathSet_subset_freePathSet n a b t hc_cat
  obtain ⟨hc'_cat, hc'_last⟩ := (mem_catalanBarPathSet_iff_of_pos hn).mp hc'
  have hk0_sum : pathPrefix c k = 0 := by
    have hge := isNonnegPath_iff_pathPrefix.mp hc_nn k hk
    have hle := (isNonnegPath_cyclicShiftR_iff hn hc_sum hk_lt).mp
      (mem_catalanPathSet_iff.mp hc'_cat).2.1 0 hn; rw [pathPrefix_zero] at hle; omega
  have hc_k1_ne : c ⟨k - 1, by omega⟩ ≠ 0 := by
    rw [cyclicShiftR_apply_of_pos hn] at hc'_last
    convert hc'_last using 2; ext; dsimp
    rw [show n - 1 + k = n + (k - 1) by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  have hc1_mem : (fun i : Fin k ↦ c ⟨i.1, by omega⟩) ∈ catalanBarPathSet k a b t := by
    rw [mem_catalanBarPathSet_iff_of_pos (Nat.pos_of_ne_zero hk0),
      ← freePathSet_filter_isNonnegPath, Finset.mem_filter, mem_freePathSet_iff]
    have hp1 (r) (hr : r ≤ k) : pathPrefix (fun i : Fin k ↦ c ⟨i.1, by omega⟩) r = pathPrefix c r :=
      by induction r with | zero => simp | succ r ih =>
        rw [pathPrefix_succ_of_lt _ hr, ih (by omega), pathPrefix_succ_of_lt c (by omega)]
    refine ⟨⟨⟨by rw [← pathPrefix_length, hp1 k le_rfl, hk0_sum],
        fun i ↦ (mem_freePathSet_iff.mp hc_free).2 ⟨i.1, by omega⟩⟩,
      isNonnegPath_iff_pathPrefix.mpr fun r hr ↦ by
        rw [hp1 r hr]; exact isNonnegPath_iff_pathPrefix.mp hc_nn r (by omega)⟩, ?_⟩
    simpa [show (⟨(⟨k - 1, by omega⟩ : Fin k).1, by dsimp; omega⟩ : Fin n) = ⟨k - 1, by omega⟩ from
      Fin.ext rfl] using hc_k1_ne
  have hc2_mem : (fun j : Fin (n - k) ↦ c ⟨k + j.1, by omega⟩) ∈
      catalanBarPathSet (n - k) a b t := by
    rw [mem_catalanBarPathSet_iff_of_pos (by omega), ← freePathSet_filter_isNonnegPath,
      Finset.mem_filter, mem_freePathSet_iff]
    refine ⟨⟨⟨by rw [← pathPrefix_length, pathPrefix_drop_eq c (by omega),
        show k + (n - k) = n by omega, pathPrefix_length, hc_sum, hk0_sum, sub_zero],
        fun j ↦ (mem_freePathSet_iff.mp hc_free).2 ⟨k + j.1, by omega⟩⟩,
      isNonnegPath_iff_pathPrefix.mpr fun r hr ↦ by
        rw [pathPrefix_drop_eq c (by omega), hk0_sum, sub_zero]
        exact isNonnegPath_iff_pathPrefix.mp hc_nn (k + r) (by omega)⟩, ?_⟩
    simpa [show (⟨k + (⟨n - k - 1, by omega⟩ : Fin (n - k)).1, by dsimp; omega⟩ : Fin n) =
      ⟨n - 1, by omega⟩ from Fin.ext (by dsimp; omega)] using
      (mem_catalanBarPathSet_iff_of_pos hn).mp hc |>.2
  have hcomp_sum : ([k, n - k] : List ℕ).sum = n := by simp; omega
  have hc_pair : (c ∘ Fin.cast hcomp_sum) ∈ catalanBarCompPathSet a b t [k, n - k] := by
    rw [mem_catalanBarCompPathSet_cons_iff]
    refine ⟨hc1_mem, mem_catalanBarCompPathSet_cons_iff.mpr
      ⟨?_, mem_catalanBarCompPathSet_nil a b t _⟩⟩
    have h2eq : (fun j : Fin [n - k].sum ↦
        (fun i : Fin ([k, n - k] : List ℕ).sum ↦ c (Fin.cast hcomp_sum i)) ⟨k + j.1, by
          have hj := j.isLt; simp only [List.sum_cons, List.sum_nil, add_zero] at hj; omega⟩) =
        (fun j : Fin (n - k) ↦ c ⟨k + j.1, by omega⟩) ∘ Fin.cast List.sum_singleton := rfl
    change (fun j : Fin [n - k].sum ↦
      (fun i : Fin ([k, n - k] : List ℕ).sum ↦ c (Fin.cast hcomp_sum i)) ⟨k + j.1, _⟩) ∈ _
    rw [h2eq]; exact catalanBarPathSet_cast List.sum_singleton.symm hc2_mem
  have hbm := (mem_catalanBarCompPathSet_iff_isBlockMerge hc (isComp_iff.mpr ⟨fun x hx ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl <;> omega,
    hcomp_sum⟩)).mp hc_pair
  obtain ⟨j, _, hjle, hjsum, _⟩ := (isBlockMerge_cons_iff (pathComp c) k [n - k]).mp hbm
  exact ⟨j, hjle, hjsum⟩

instance instDecidableRelCompCyclicEquiv : DecidableRel CompCyclicEquiv := fun σ τ ↦
  if h : σ = [] then decidable_of_iff (τ = []) (by subst h; simp [compCyclicEquiv_def, eq_comm])
  else decidable_of_iff (∃ k ∈ Finset.range σ.length, σ.rotate k = τ) (by
    simp only [Finset.mem_range, compCyclicEquiv_def]
    exact ⟨fun ⟨k, _, hk⟩ ↦ ⟨k, hk⟩, fun ⟨k, hk⟩ ↦
      ⟨k % σ.length, Nat.mod_lt _ (List.length_pos_iff.mpr h), by rwa [List.rotate_mod]⟩⟩)

private def cutPos (ℓ j : ℕ) (_hℓ : 1 ≤ ℓ) (ls : List ℕ) (m : Fin ls.length) : Fin ℓ :=
  ⟨(j + ℓ - 1 + (ls.take m.1).sum) % ℓ, Nat.mod_lt _ _hℓ⟩
private def cutsFinset (ℓ j : ℕ) (hℓ : 1 ≤ ℓ) (ls : List ℕ) : Finset (Fin ℓ) :=
  Finset.univ.image (cutPos ℓ j hℓ ls)
private lemma cutPos_inj {ℓ j : ℕ} (hℓ : 1 ≤ ℓ) {ls : List ℕ} (hls1 : ∀ l ∈ ls, 1 ≤ l)
    (hlssum : ls.sum = ℓ) : Function.Injective (cutPos ℓ j hℓ ls) := by
  have haux (a b : Fin ls.length) (hab : a.1 < b.1)
      (heq : cutPos ℓ j hℓ ls a = cutPos ℓ j hℓ ls b) : False := by
    have hmod := congrArg Fin.val heq; dsimp only [cutPos] at hmod
    have := hlssum ▸ take_sum_lt_sum_of_lt hls1 b.isLt
    have := take_sum_strictMono_of_pos hls1 hab b.isLt.le
    have hdvd : ℓ ∣ (j + ℓ - 1 + (ls.take b.1).sum) - (j + ℓ - 1 + (ls.take a.1).sum) :=
      (Nat.modEq_iff_dvd' (by omega)).mp hmod
    rw [show (j + ℓ - 1 + (ls.take b.1).sum) - (j + ℓ - 1 + (ls.take a.1).sum) =
      (ls.take b.1).sum - (ls.take a.1).sum by omega] at hdvd
    have := Nat.eq_zero_of_dvd_of_lt hdvd (by omega); omega
  intro a b heq; rcases lt_trichotomy a.1 b.1 with h | h | h
  exacts [absurd heq (haux a b h), Fin.ext h, absurd heq.symm (haux b a h)]

private lemma sum_take_rotate_contractedLens {ℓ : ℕ} {K : Finset (Fin ℓ)} (hK : K.Nonempty)
    {u m : ℕ} (hu : u < K.card) (hm : m < K.card) : let e := K.orderEmbOfFin rfl
    (((contractedLens ℓ K).rotate u).take m).sum = if hlt : u + m < K.card then
      (e ⟨u + m, hlt⟩).1 - (e ⟨u, hu⟩).1
    else ℓ - (e ⟨u, hu⟩).1 + (e ⟨u + m - K.card, by omega⟩).1 := by
  intro e; set cl := contractedLens ℓ K; have hcl_len := contractedLens_length ℓ K
  have hcl_sum := contractedLens_sum hK; let k₀ := (e ⟨0, Finset.card_pos.mpr hK⟩).1
  rw [List.rotate_eq_drop_append_take (hcl_len ▸ hu.le)]
  by_cases hlt : u + m < K.card
  · simp only [hlt, ↓reduceDIte]
    rw [List.take_append_of_le_length (by rw [List.length_drop, hcl_len]; omega)]
    have h1 := sum_take_contractedLens hK (u + m) (by omega)
    have h2 := sum_take_contractedLens hK u hu.le; simp only [hlt, hu, ↓reduceDIte] at h1 h2
    have hadd := congrArg List.sum (List.take_add (i := u) (j := m) (l := cl))
    rw [List.sum_append] at hadd
    have : (e ⟨0, Finset.card_pos.mpr hK⟩).1 ≤ (e ⟨u, hu⟩).1 :=
      e.monotone (Fin.mk_le_mk.mpr (Nat.zero_le u))
    have : (e ⟨u, hu⟩).1 ≤ (e ⟨u + m, hlt⟩).1 :=
      e.monotone (Fin.mk_le_mk.mpr (Nat.le_add_right u m))
    dsimp only [e, k₀, cl] at *; change (((contractedLens ℓ K).drop u).take m).sum = _; omega
  · simp only [hlt, ↓reduceDIte]
    have hdl : (cl.drop u).length = K.card - u := by rw [List.length_drop, hcl_len]
    rw [List.take_append, List.take_of_length_le (l := cl.drop u) (by omega), hdl, List.take_take,
      show min (m - (K.card - u)) u = u + m - K.card by omega, List.sum_append]
    have h1 := sum_take_contractedLens hK u hu.le
    have h2 := sum_take_contractedLens hK (u + m - K.card) (by omega)
    simp only [hu, show u + m - K.card < K.card by omega, ↓reduceDIte] at h1 h2
    have hds := congrArg List.sum (List.take_append_drop u cl)
    rw [List.sum_append, hcl_sum] at hds
    have : (e ⟨0, Finset.card_pos.mpr hK⟩).1 ≤ (e ⟨u, hu⟩).1 :=
      e.monotone (Fin.mk_le_mk.mpr (Nat.zero_le u))
    have : (e ⟨0, Finset.card_pos.mpr hK⟩).1 ≤ (e ⟨u + m - K.card, by omega⟩).1 :=
      e.monotone (Fin.mk_le_mk.mpr (Nat.zero_le (u + m - K.card)))
    have := (e ⟨u, hu⟩).isLt; dsimp only [e, k₀, cl] at *
    change ((contractedLens ℓ K).drop u).sum + ((contractedLens ℓ K).take (u + m - K.card)).sum = _
    omega

private lemma blockSums_rotate_contractedLens (π : List ℕ) {K : Finset (Fin π.length)}
    (hK : K.Nonempty) {u : ℕ} (hu : u < K.card) : let e := K.orderEmbOfFin rfl
    blockSums (π.rotate (((e ⟨u, hu⟩).1 + 1) % π.length))
      ((contractedLens π.length K).rotate u) = (contractedComp π K).rotate u := by
  intro e; simp only [contractedComp, hK, ↓reduceDIte]
  rw [← blockSums_rotate (τ := π.rotate ((e ⟨0, Finset.card_pos.mpr hK⟩).1 + 1))
    (by rw [List.length_rotate, contractedLens_sum hK])
    (by rw [contractedLens_length]; exact hu.le), List.rotate_rotate, List.rotate_mod]
  congr 1; have hsum_t := sum_take_contractedLens hK u hu.le; simp only [hu, ↓reduceDIte] at hsum_t
  have : (e ⟨0, Finset.card_pos.mpr hK⟩).1 ≤ (e ⟨u, hu⟩).1 :=
    e.monotone (Fin.mk_le_mk.mpr (Nat.zero_le u))
  dsimp only [e] at *; rw [hsum_t]; congr 1; omega

private lemma cutsFinset_of_contractedLens {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {K : Finset (Fin ℓ)}
    (hK : K.Nonempty) {u : ℕ} (hu : u < K.card) : let e := K.orderEmbOfFin rfl
    cutsFinset ℓ (((e ⟨u, hu⟩).1 + 1) % ℓ) hℓ ((contractedLens ℓ K).rotate u) = K := by
  intro e; set cl := contractedLens ℓ K; set j := ((e ⟨u, hu⟩).1 + 1) % ℓ
  have hcl_len := contractedLens_length ℓ K
  have hj_modEq : j + ℓ - 1 ≡ (e ⟨u, hu⟩).1 [MOD ℓ] := by
    rw [Nat.ModEq, Nat.mod_eq_of_lt (e ⟨u, hu⟩).isLt]; dsimp only [j]
    by_cases hlt : (e ⟨u, hu⟩).1 + 1 < ℓ
    · rw [Nat.mod_eq_of_lt hlt, show (e ⟨u, hu⟩).1 + 1 + ℓ - 1 = (e ⟨u, hu⟩).1 + ℓ by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (e ⟨u, hu⟩).isLt]
    · have heq : (e ⟨u, hu⟩).1 + 1 = ℓ := by have := (e ⟨u, hu⟩).isLt; omega
      rw [heq, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]; omega
  have hcut : ∀ m : Fin (cl.rotate u).length, cutPos ℓ j hℓ (cl.rotate u) m =
      e ⟨(u + m.1) % K.card, Nat.mod_lt _ (Finset.card_pos.mpr hK)⟩ := fun m ↦ by
    have hm_lt : m.1 < K.card := m.isLt.trans_eq (by rw [List.length_rotate, hcl_len])
    ext; change (j + ℓ - 1 + ((cl.rotate u).take m.1).sum) % ℓ = _
    rw [hj_modEq.add_right ((cl.rotate u).take m.1).sum, sum_take_rotate_contractedLens hK hu hm_lt]
    by_cases hlt : u + m.1 < K.card
    · simp only [hlt, ↓reduceDIte]
      have : (e ⟨u, hu⟩).1 ≤ (e ⟨u + m.1, hlt⟩).1 :=
        e.monotone (Fin.mk_le_mk.mpr (Nat.le_add_right u m.1))
      rw [show (e ⟨u, hu⟩).1 + ((e ⟨u + m.1, hlt⟩).1 - (e ⟨u, hu⟩).1) =
          (e ⟨u + m.1, hlt⟩).1 by omega, Nat.mod_eq_of_lt (e ⟨u + m.1, hlt⟩).isLt]
      exact congrArg (fun z : Fin K.card ↦ (e z).1) (Fin.ext (Nat.mod_eq_of_lt hlt).symm)
    · simp only [hlt, ↓reduceDIte]
      have := (e ⟨u, hu⟩).isLt; have hx_lt := (e ⟨u + m.1 - K.card, by omega⟩).isLt
      rw [show (e ⟨u, hu⟩).1 + (ℓ - (e ⟨u, hu⟩).1 + (e ⟨u + m.1 - K.card, by omega⟩).1) =
          ℓ + (e ⟨u + m.1 - K.card, by omega⟩).1 by omega, Nat.add_mod_left, Nat.mod_eq_of_lt hx_lt]
      exact congrArg (fun z : Fin K.card ↦ (e z).1)
        (Fin.ext (by dsimp; rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]))
  ext x; simp only [cutsFinset, Finset.mem_image, Finset.mem_univ, true_and]
  refine ⟨fun ⟨m, hm⟩ ↦ hm ▸ hcut m ▸ K.orderEmbOfFin_mem rfl _, fun hx ↦ ?_⟩
  obtain ⟨v, hv⟩ := (K.orderIsoOfFin rfl).surjective ⟨x, hx⟩
  let m : ℕ := if u ≤ v.1 then v.1 - u else K.card - u + v.1
  have hm_lt : m < (cl.rotate u).length := by
    rw [List.length_rotate, hcl_len]; dsimp [m]; split_ifs <;> omega
  refine ⟨⟨m, hm_lt⟩, (hcut ⟨m, hm_lt⟩).trans
    ((congrArg e (Fin.ext ?_)).trans (congrArg Subtype.val hv))⟩
  dsimp [m]; split_ifs
  · rw [show u + (v.1 - u) = v.1 by omega, Nat.mod_eq_of_lt v.isLt]
  · rw [show u + (K.card - u + v.1) = K.card + v.1 by omega, Nat.add_mod_left,
      Nat.mod_eq_of_lt v.isLt]

private lemma contractedComp_cutsFinset {π : List ℕ} (hℓ : 1 ≤ π.length)
    (j : ℕ) {ls : List ℕ} (hls_ne : ls ≠ []) (hls1 : ∀ l ∈ ls, 1 ≤ l)
    (hlssum : ls.sum = π.length) : let K := cutsFinset π.length j hℓ ls
    ∃ u, ∃ (hu : u < K.card), K.Nonempty ∧ K.card = ls.length ∧
      (contractedComp π K).rotate u = blockSums (π.rotate j) ls ∧
      (K.orderEmbOfFin rfl ⟨u, hu⟩).1 = (j + π.length - 1) % π.length := by
  set K := cutsFinset π.length j hℓ ls
  have hKcard : K.card = ls.length := by
    change (Finset.univ.image (cutPos π.length j hℓ ls)).card = ls.length
    rw [Finset.card_image_of_injective _ (cutPos_inj hℓ hls1 hlssum), Finset.card_univ,
      Fintype.card_fin]
  have hK : K.Nonempty := Finset.card_pos.mp (hKcard ▸ List.length_pos_iff.mpr hls_ne)
  let e := K.orderEmbOfFin rfl; let e₀ := (e ⟨0, Finset.card_pos.mpr hK⟩).1
  obtain ⟨m₀_fin, _, hm₀⟩ :=
    Finset.mem_image.mp (K.orderEmbOfFin_mem rfl ⟨0, Finset.card_pos.mpr hK⟩)
  set m₀ : ℕ := m₀_fin.1; have hm₀_lt : m₀ < ls.length := m₀_fin.isLt; set ls' := ls.rotate m₀
  have hls'1 : ∀ l ∈ ls', 1 ≤ l := fun l hl ↦ hls1 l ((List.rotate_perm ls m₀).mem_iff.mp hl)
  have hls'len : ls'.length = ls.length := List.length_rotate ls m₀
  have hls'sum : ls'.sum = π.length := (List.rotate_perm ls m₀).sum_eq.trans hlssum
  have hrot_take_mod : ∀ i < ls.length,
      (j + π.length - 1 + (ls.take ((m₀ + i) % ls.length)).sum) % π.length =
        (e₀ + (ls'.take i).sum) % π.length := fun i hi ↦ by
    have hsum_mod : (ls.take ((m₀ + i) % ls.length)).sum +
        (if m₀ + i < ls.length then 0 else π.length) = (ls.take m₀).sum + (ls'.take i).sum := by
      have hdl : (ls.drop m₀).length = ls.length - m₀ := List.length_drop
      have hds := congrArg List.sum (List.take_append_drop m₀ ls)
      rw [List.sum_append, hlssum] at hds
      dsimp only [ls']; rw [List.rotate_eq_drop_append_take hm₀_lt.le]
      by_cases hlt : m₀ + i < ls.length
      · simp only [hlt, ↓reduceIte, add_zero]; rw [Nat.mod_eq_of_lt hlt,
          List.take_append_of_le_length (by omega), List.take_add (i := m₀) (j := i) (l := ls),
          List.sum_append]
      · simp only [hlt, ↓reduceIte]; rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
          List.take_append, List.take_of_length_le (l := ls.drop m₀) (by rw [hdl]; omega), hdl,
          List.take_take, show min (i - (ls.length - m₀)) m₀ = m₀ + i - ls.length by omega,
          List.sum_append]; omega
    have hme1 : j + π.length - 1 + (ls.take ((m₀ + i) % ls.length)).sum ≡
        j + π.length - 1 + (ls.take m₀).sum + (ls'.take i).sum [MOD π.length] := by
      by_cases hlt : m₀ + i < ls.length <;> simp only [hlt, ↓reduceIte, add_zero] at hsum_mod
      · rw [Nat.ModEq, Nat.add_assoc, ← hsum_mod]
      · rw [Nat.ModEq, show j + π.length - 1 + (ls.take m₀).sum + (ls'.take i).sum =
          j + π.length - 1 + (ls.take ((m₀ + i) % ls.length)).sum + π.length by omega,
          Nat.add_mod_right]
    have hme2 : j + π.length - 1 + (ls.take m₀).sum ≡ e₀ [MOD π.length] := by
      dsimp only [e₀, e]; rw [Nat.ModEq, ← hm₀]; simp [cutPos, m₀]
    exact hme1.trans (hme2.add_right _)
  have hk₀_sum_lt : ∀ i < ls.length, e₀ + (ls'.take i).sum < π.length := fun i hi ↦ by
    have hlt_l : (ls'.take i).sum < π.length := hls'sum ▸ take_sum_lt_sum_of_lt hls'1 (hls'len ▸ hi)
    have hle_min : e₀ ≤ (j + π.length - 1 + (ls.take ((m₀ + i) % ls.length)).sum) % π.length := by
      dsimp only [e₀, e]
      rw [Finset.orderEmbOfFin_zero (rfl : K.card = K.card) (Finset.card_pos.mpr hK)]
      exact Finset.min'_le K _ (Finset.mem_image.mpr ⟨⟨(m₀ + i) % ls.length,
        Nat.mod_lt _ (List.length_pos_iff.mpr hls_ne)⟩, Finset.mem_univ _, rfl⟩)
    have hmod_eq := hrot_take_mod i hi; by_contra hge
    have h0_lt := (e ⟨0, Finset.card_pos.mpr hK⟩).isLt
    dsimp only [e₀, e] at *
    have hmod_rhs : ((K.orderEmbOfFin rfl ⟨0, Finset.card_pos.mpr hK⟩).1 + (ls'.take i).sum) %
        π.length = (K.orderEmbOfFin rfl ⟨0, Finset.card_pos.mpr hK⟩).1 + (ls'.take i).sum -
          π.length := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hmod_rhs] at hmod_eq; omega
  let f : Fin ls.length → Fin π.length := fun i ↦ ⟨e₀ + (ls'.take i.1).sum, hk₀_sum_lt i.1 i.isLt⟩
  have hf_eq := Finset.orderEmbOfFin_unique hKcard (f := f) (fun i ↦ by
    have heq : f i = cutPos π.length j hℓ ls ⟨(m₀ + i.1) % ls.length,
        Nat.mod_lt _ (List.length_pos_iff.mpr hls_ne)⟩ := by
      ext; change e₀ + (ls'.take i.1).sum =
        (j + π.length - 1 + (ls.take ((m₀ + i.1) % ls.length)).sum) % π.length
      rw [hrot_take_mod i.1 i.isLt, Nat.mod_eq_of_lt (hk₀_sum_lt i.1 i.isLt)]
    rw [heq]; exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩) (fun a b hab ↦ by
    have hsm := take_sum_strictMono_of_pos hls'1 hab (by have := b.isLt; omega : b.1 ≤ ls'.length)
    change e₀ + (ls'.take a.1).sum < e₀ + (ls'.take b.1).sum; omega)
  have he_val : ∀ i (hi : i < K.card), (e ⟨i, hi⟩).1 = e₀ + (ls'.take i).sum := fun i hi ↦
    (congrArg (fun k : Fin K.card ↦ (e k).1) (Fin.ext rfl)).trans
      (congrArg Fin.val (congrFun hf_eq ⟨i, hKcard ▸ hi⟩)).symm
  have hlens : contractedLens π.length K = ls' := by
    refine List.ext_getElem (by rw [contractedLens_length, hKcard, hls'len]) fun i hi1 _ ↦ ?_
    rw [contractedLens_length] at hi1
    simp only [contractedLens, hK, ↓reduceDIte, List.getElem_ofFn]
    have hi_ls : i < ls'.length := hls'len ▸ hKcard ▸ hi1
    by_cases hm : i + 1 < K.card
    · have htake : (ls'.take (i + 1)).sum = (ls'.take i).sum + ls'[i]'hi_ls := by
        rw [List.take_succ_eq_append_getElem hi_ls, List.sum_append, List.sum_singleton]
      simp only [hm, ↓reduceDIte]; rw [he_val (i + 1) hm, he_val i hi1, htake]
      dsimp only [e, e₀]; omega
    · have htake_all : (ls'.take i).sum + ls'[i]'hi_ls = π.length := by
        rw [← List.sum_singleton (x := ls'[i]'hi_ls), ← List.sum_append,
          ← List.take_succ_eq_append_getElem hi_ls,
          show i + 1 = ls'.length by rw [hls'len, ← hKcard]; omega, List.take_length, hls'sum]
      have := hk₀_sum_lt i (by omega)
      simp only [hm, ↓reduceDIte]; rw [he_val i hi1]; dsimp only [e, e₀, ls'] at *; omega
  have h_cc : contractedComp π K = (blockSums (π.rotate j) ls).rotate m₀ := by
    simp only [contractedComp, hK, ↓reduceDIte]
    have hk₀_rot : π.rotate ((e ⟨0, Finset.card_pos.mpr hK⟩).1 + 1) =
        (π.rotate j).rotate (ls.take m₀).sum := by
      rw [← hm₀]; dsimp only [cutPos, m₀]; rw [List.rotate_rotate, ← List.rotate_mod π,
        ← List.rotate_mod π (j + (ls.take m₀).sum)]
      congr 1; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
        show j + π.length - 1 + (ls.take m₀).sum + 1 = (j + (ls.take m₀).sum) + π.length by omega,
        Nat.add_mod_right]
    rw [hlens, hk₀_rot]; exact blockSums_rotate ((List.length_rotate π j).symm ▸ hlssum) hm₀_lt.le
  set u := (ls.length - m₀) % ls.length
  have hu_lt : u < K.card := hKcard.symm ▸ Nat.mod_lt _ (List.length_pos_iff.mpr hls_ne)
  refine ⟨u, hu_lt, hK, hKcard, ?_, ?_⟩
  · rw [h_cc, List.rotate_rotate]; by_cases hm0 : m₀ = 0; · simp [u, hm0]
    · rw [show u = ls.length - m₀ from Nat.mod_eq_of_lt (by omega), Nat.add_sub_cancel' hm₀_lt.le,
        show ls.length = (blockSums (π.rotate j) ls).length from (blockSums_length _ _).symm,
        List.rotate_length]
  · have hu_s : u < ls.length := hKcard ▸ hu_lt
    rw [he_val u hu_lt, ← Nat.mod_eq_of_lt (hk₀_sum_lt u hu_s), ← hrot_take_mod u hu_s]
    have hmu : (m₀ + u) % ls.length = 0 := by
      dsimp only [u]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
        Nat.add_sub_cancel' hm₀_lt.le, Nat.mod_self]
    rw [hmu, List.take_zero, List.sum_nil, add_zero]

private lemma take_blockSums (τ ls : List ℕ) (u : ℕ) :
    (blockSums τ ls).take u = blockSums τ (ls.take u) := by
  induction u generalizing τ ls with | zero => simp [blockSums] | succ u ih =>
  rcases ls with _ | ⟨l, ls⟩ <;> simp [blockSums, ih]

private lemma sum_take_period_mul {σ : List ℕ} (hσ : σ ≠ []) {r : ℕ}
    (hr : r ≤ σ.length / compLeastPeriod σ) :
    (σ.take (r * compLeastPeriod σ)).sum = r * compPeriodSum σ := by
  obtain ⟨q, hlen⟩ := compLeastPeriod_dvd_length σ; have hp_pos := compLeastPeriod_pos hσ
  have hlen_qp : q * compLeastPeriod σ = σ.length := by rw [hlen, Nat.mul_comm]
  have hrq : r ≤ q := by rw [hlen, Nat.mul_div_cancel_left _ hp_pos] at hr; exact hr
  induction r with | zero => simp | succ r ih =>
  have hpr : r * compLeastPeriod σ ≤ σ.length := hlen_qp ▸ Nat.mul_le_mul_right _ (by omega)
  have hdt : (σ.drop (r * compLeastPeriod σ)).take (compLeastPeriod σ) =
      σ.take (compLeastPeriod σ) := by
    have h := congrArg (List.take (compLeastPeriod σ))
      ((List.rotate_eq_drop_append_take hpr).symm.trans
        ((rotate_eq_self_iff_dvd hσ _).mpr ⟨r, Nat.mul_comm _ _⟩))
    have h1 : (r + 1) * compLeastPeriod σ ≤ q * compLeastPeriod σ := Nat.mul_le_mul_right _ hrq
    rw [Nat.add_one_mul] at h1
    rwa [List.take_append_of_le_length (by rw [List.length_drop, ← hlen_qp]; omega)] at h
  rw [Nat.succ_mul, List.take_add, List.sum_append, ih (by omega) (by omega), hdt,
    ← compPeriodSum_def, Nat.succ_mul]

private lemma sum_take_contractedComp_eq {π : List ℕ} {K : Finset (Fin π.length)} (hK : K.Nonempty)
    {u : ℕ} (hu : u < K.card) :
    ((contractedComp π K).take u).sum +
        (π.take ((K.orderEmbOfFin rfl ⟨0, Finset.card_pos.mpr hK⟩).1 + 1)).sum =
      (π.take ((K.orderEmbOfFin rfl ⟨u, hu⟩).1 + 1)).sum := by
  simp only [contractedComp, hK, ↓reduceDIte]
  have hsum_t := sum_take_contractedLens hK u hu.le; simp only [hu, ↓reduceDIte] at hsum_t
  have : (K.orderEmbOfFin rfl ⟨0, Finset.card_pos.mpr hK⟩).1 ≤
      (K.orderEmbOfFin rfl ⟨u, hu⟩).1 :=
    (K.orderEmbOfFin rfl).monotone (Fin.mk_le_mk.mpr (Nat.zero_le u))
  have hk₀_lt := (K.orderEmbOfFin rfl ⟨0, Finset.card_pos.mpr hK⟩).isLt
  have := (K.orderEmbOfFin rfl ⟨u, hu⟩).isLt
  set k₀ := (K.orderEmbOfFin rfl ⟨0, Finset.card_pos.mpr hK⟩).1
  set ku := (K.orderEmbOfFin rfl ⟨u, hu⟩).1
  rw [take_blockSums, blockSums_take_sum, blockSums_sum _ _ (by rw [List.length_take_of_le
      (by rw [List.length_rotate, hsum_t]; omega), hsum_t]), hsum_t,
    List.rotate_eq_drop_append_take hk₀_lt,
    List.take_append_of_le_length (by rw [List.length_drop]; omega), add_comm, ← List.sum_append]
  have hta := List.take_add (i := k₀ + 1) (j := ku - k₀) (l := π)
  rw [show k₀ + 1 + (ku - k₀) = ku + 1 by omega] at hta; exact congrArg List.sum hta.symm

/-- Appearance count of `c` in `T(σ) • \overline{\mathcal{C}}_\sigma^{a,b}`. -/
def compAppearanceCount {n : ℕ} (a b t : ℕ) (c : Fin n → ℤ) (σ : List ℕ) : ℕ :=
  if hsum : σ.sum = n then
    ∑ c' ∈ catalanBarCompPathSet a b t σ,
      ((Finset.range (compPeriodSum σ)).filter fun r ↦
        cyclicShiftR r (c' ∘ Fin.cast hsum.symm) = c).card
  else 0
theorem compAppearanceCount_eq {n : ℕ} (a b t : ℕ) (c : Fin n → ℤ) {σ : List ℕ}
    (hsum : σ.sum = n) :
    compAppearanceCount a b t c σ = ∑ c' ∈ catalanBarCompPathSet a b t σ,
      ((Finset.range (compPeriodSum σ)).filter fun r ↦
        cyclicShiftR r (c' ∘ Fin.cast hsum.symm) = c).card := by simp [compAppearanceCount, hsum]

private lemma card_filter_prod_eq_sum_card {α β : Type*}
    (S : Finset α) (T : Finset β) (P : α → β → Prop) [DecidableRel P] :
    ((S ×ˢ T).filter fun p ↦ P p.1 p.2).card = ∑ x ∈ S, (T.filter fun y ↦ P x y).card := by
  rw [Finset.card_filter, Finset.sum_product]
  exact Finset.sum_congr rfl fun x _ ↦ (Finset.card_filter _ _).symm

/-- **Proposition 5.5** (`Proposition \ref{lemma55}`, `main.tex:1351-1404`): the number of
appearances of `c ∈ catalanBarPathSet n a b t` in `T(σ) • \overline{\mathcal{C}}_\sigma^{a,b}`
equals the number of non-empty kept-edge subsets `K` of `G(π(c))` whose contraction `G(π(c) / K)`
is cyclically equivalent to `σ`. -/
theorem prop_lemma55 {n a b t : ℕ} (hn : 1 ≤ n) {c : Fin n → ℤ}
    (hc : c ∈ catalanBarPathSet n a b t) {σ : List ℕ} (hσ : IsComp n σ) :
    compAppearanceCount a b t c σ =
      ((Finset.univ : Finset (Fin (pathComp c).length)).powerset.filter fun K ↦
        K.Nonempty ∧ CompCyclicEquiv (contractedComp (pathComp c) K) σ).card := by
  obtain ⟨hσ1, hsum⟩ := isComp_iff.mp hσ
  rw [compAppearanceCount_eq a b t c hsum, ← card_filter_prod_eq_sum_card]
  set π := pathComp c; have hπ_sum : π.sum = n := sum_pathComp hc
  have hπ_1 : ∀ x ∈ π, 1 ≤ x := fun x hx ↦ le_trans (by omega) (two_le_of_mem_pathComp hc hx)
  have hπ_ne : π ≠ [] := fun h0 ↦ by rw [h0, List.sum_nil] at hπ_sum; omega
  have hℓ : 1 ≤ π.length := List.length_pos_iff.mpr hπ_ne
  have hσ_ne : σ ≠ [] := fun h0 ↦ by rw [h0, List.sum_nil] at hsum; omega
  have hT_pos : 1 ≤ compPeriodSum σ := by
    have hpl : 0 < (σ.take (compLeastPeriod σ)).length := by
      rw [List.length_take_of_le (compLeastPeriod_le_length σ)]; exact compLeastPeriod_pos hσ_ne
    obtain ⟨x, _, hx⟩ := List.exists_cons_of_ne_nil (List.length_pos_iff.mp hpl)
    have := hσ1 x (List.mem_of_mem_take (hx ▸ List.mem_cons_self))
    have hxs := congrArg List.sum hx; rw [List.sum_cons] at hxs; rw [compPeriodSum_def]; omega
  have hT_le_n : compPeriodSum σ ≤ n := by rw [← hsum, compPeriodSum_def]; exact take_sum_le_sum σ _
  let jOf : ℕ → ℕ := fun k ↦ if h : ∃ j ≤ π.length, (π.take j).sum = k then Nat.find h else 0
  let toK : (Fin σ.sum → ℤ) × ℕ → Finset (Fin π.length) := fun p ↦
    let j := jOf ((n - p.2 % n) % n); cutsFinset π.length j hℓ (mergeLens (π.rotate j) σ)
  let A := (catalanBarCompPathSet a b t σ ×ˢ Finset.range (compPeriodSum σ)).filter
    fun p ↦ cyclicShiftR p.2 (p.1 ∘ Fin.cast hsum.symm) = c
  have hA_toK : ∀ p ∈ A, let k := (n - p.2 % n) % n; p.2 < compPeriodSum σ ∧
      (p.1 ∘ Fin.cast hsum.symm) = cyclicShiftR k c ∧ (toK p).Nonempty ∧
      ∃ u, ∃ (hu : u < (toK p).card), (contractedComp π (toK p)).rotate u = σ ∧
        n - (π.take (((toK p).orderEmbOfFin rfl ⟨u, hu⟩).1 + 1)).sum = p.2 := fun p hp ↦ by
    obtain ⟨hc', hr⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
    have hp_eq := (Finset.mem_filter.mp hp).2; have hr_lt := Finset.mem_range.mp hr
    set k := (n - p.2 % n) % n; have hk_lt := Nat.mod_lt (n - p.2 % n) hn
    have hc''_eq : (p.1 ∘ Fin.cast hsum.symm) = cyclicShiftR k c := by
      rw [cyclicShiftR_eq_iff_cyclicShiftL_eq] at hp_eq
      dsimp only [k]; rw [← hp_eq, cyclicShiftL_def, cyclicShiftR_mod]
    have hc''_bar : cyclicShiftR k c ∈ catalanBarPathSet n a b t := hc''_eq ▸ catalanBarPathSet_cast
      hsum (catalanBarCompPathSet_subset_catalanBarPathSet a b t (by omega) hσ1 hc')
    have hex : ∃ j ≤ π.length, (π.take j).sum = k :=
      exists_take_sum_eq_of_cyclicShiftR_mem hn hc hk_lt.le hc''_bar
    have hj_eq : jOf k = Nat.find hex := by simp only [jOf, hex, ↓reduceDIte]
    have hj_le := hj_eq ▸ (Nat.find_spec hex).1; have hj_sum := hj_eq ▸ (Nat.find_spec hex).2
    have hj_lt : jOf k < π.length := by
      by_contra hge; rw [show jOf k = π.length by omega, List.take_length, hπ_sum] at hj_sum; omega
    have hbm : IsBlockMerge (π.rotate (jOf k)) σ := by
      have hpc2 := (pathComp_cyclicShiftR_take hc hj_le).2
      change pathComp (cyclicShiftR (π.take (jOf k)).sum c) = π.rotate (jOf k) at hpc2
      rw [hj_sum, ← hc''_eq] at hpc2; rw [← hpc2]
      have hpeq : (p.1 ∘ Fin.cast hsum.symm) ∘ Fin.cast hsum = p.1 := funext fun _ ↦ rfl
      exact (mem_catalanBarCompPathSet_iff_isBlockMerge (hc''_eq ▸ hc''_bar) hσ).mp (by rwa [hpeq])
    set j := jOf k; set ls := mergeLens (π.rotate j) σ
    have hπj1 : ∀ x ∈ π.rotate j, 1 ≤ x := fun x hx ↦ hπ_1 x ((List.rotate_perm π j).mem_iff.mp hx)
    obtain ⟨hls1, hlssum, hbs⟩ := mergeLens_spec hπj1 hbm; rw [List.length_rotate] at hlssum
    have hls_ne : ls ≠ [] := fun h0 ↦ by
      dsimp only [ls] at h0; rw [h0, List.sum_nil] at hlssum; omega
    obtain ⟨u, hu_lt, hK_ne, _, hrot_u, hev⟩ := contractedComp_cutsFinset hℓ j hls_ne hls1 hlssum
    let eK := (cutsFinset π.length j hℓ ls).orderEmbOfFin rfl
    have hj_mod : ((eK ⟨u, hu_lt⟩).1 + 1) % π.length = j := by
      rw [hev, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show j + π.length - 1 + 1 =
        j + π.length by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hj_lt]
    refine ⟨hr_lt, hc''_eq, hK_ne, u, hu_lt, hrot_u.trans hbs, ?_⟩
    have hp2_n : p.2 < n := lt_of_lt_of_le hr_lt hT_le_n
    rcases eq_or_ne j 0 with hj0 | hj_ne
    · have heu_last : (eK ⟨u, hu_lt⟩).1 + 1 = π.length := by
        dsimp only [eK]; rw [hev, hj0, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]; omega
      rw [heu_last, List.take_length, hπ_sum, Nat.sub_self]
      rw [hj0, List.take_zero, List.sum_nil] at hj_sum; by_contra hp2_ne
      have hpos : 0 < k := by
        dsimp [k]; rw [Nat.mod_eq_of_lt hp2_n, Nat.mod_eq_of_lt (by omega)]; omega
      omega
    · have htake_pos : 1 ≤ (π.take j).sum := by
        obtain ⟨j', hj'⟩ := Nat.exists_eq_succ_of_ne_zero hj_ne
        rcases hπ : π with _ | ⟨a₀, _⟩; · exact absurd hπ hπ_ne
        have := hπ_1 a₀ (hπ ▸ List.mem_cons_self)
        rw [hj', List.take_succ_cons, List.sum_cons]; omega
      have hp2_pos : 0 < p.2 := by
        by_contra hp0
        have hk0 : k = 0 := by simp [k, show p.2 = 0 by omega]
        rw [hk0] at hj_sum; omega
      have heu_lt : (eK ⟨u, hu_lt⟩).1 + 1 < π.length := by
        by_contra hge; have := (eK ⟨u, hu_lt⟩).isLt
        rw [show (eK ⟨u, hu_lt⟩).1 + 1 = π.length by omega, Nat.mod_self] at hj_mod
        exact hj_ne hj_mod.symm
      have hk_val : k = n - p.2 := by
        dsimp [k]; rw [Nat.mod_eq_of_lt hp2_n, Nat.mod_eq_of_lt (by omega)]
      rw [Nat.mod_eq_of_lt heu_lt] at hj_mod; rw [hj_mod, hj_sum, hk_val]; omega
  have hS_diff : ∀ {K : Finset (Fin π.length)} (hK : K.Nonempty) {u₁ u₂ : ℕ}
      (hu₁ : u₁ < K.card) (hu₂ : u₂ < K.card) (_ : u₁ ≤ u₂)
      (_ : (contractedComp π K).rotate u₁ = σ) (_ : (contractedComp π K).rotate u₂ = σ),
      ∃ w, u₂ - u₁ = w * compLeastPeriod σ ∧
        (π.take (((K.orderEmbOfFin rfl) ⟨u₂, hu₂⟩).1 + 1)).sum -
          (π.take (((K.orderEmbOfFin rfl) ⟨u₁, hu₁⟩).1 + 1)).sum = w * compPeriodSum σ := by
    intro K hK u₁ u₂ hu₁ hu₂ hle hr₁ hr₂
    have hrot : σ.rotate (u₂ - u₁) = σ := by
      conv_lhs => rw [← hr₁, List.rotate_rotate, show u₁ + (u₂ - u₁) = u₂ by omega, hr₂]
    obtain ⟨w, hw⟩ := (rotate_eq_self_iff_dvd hσ_ne (u₂ - u₁)).mp hrot
    have hlen_cc : (contractedComp π K).length = σ.length := by rw [← hr₁, List.length_rotate]
    have hcard_eq : K.card = σ.length := by rwa [contractedComp_length] at hlen_cc
    have hw_le : w ≤ σ.length / compLeastPeriod σ := by
      obtain ⟨q, hq⟩ := compLeastPeriod_dvd_length σ; have hp_pos := compLeastPeriod_pos hσ_ne
      rw [hq, Nat.mul_div_cancel_left _ hp_pos]
      exact Nat.le_of_mul_le_mul_right
        (by rw [Nat.mul_comm w, ← hw, Nat.mul_comm q, ← hq]; omega) hp_pos
    have hsum_w := sum_take_period_mul hσ_ne hw_le; rw [Nat.mul_comm, ← hw] at hsum_w
    have hslice : ((contractedComp π K).drop u₁).take (u₂ - u₁) = σ.take (u₂ - u₁) := by
      have h := congrArg (List.take (u₂ - u₁)) ((List.rotate_eq_drop_append_take
        (by rw [hlen_cc, ← hcard_eq]; exact hu₁.le)).symm.trans hr₁)
      rwa [List.take_append_of_le_length
        (by rw [List.length_drop, hlen_cc, ← hcard_eq]; omega)] at h
    have htake_u : ((contractedComp π K).take u₁).sum + (σ.take (u₂ - u₁)).sum =
        ((contractedComp π K).take u₂).sum := by
      rw [← hslice, ← List.sum_append, ← List.take_add, show u₁ + (u₂ - u₁) = u₂ by omega]
    have hs1 := sum_take_contractedComp_eq hK hu₁; have hs2 := sum_take_contractedComp_eq hK hu₂
    exact ⟨w, by rw [hw, Nat.mul_comm], by omega⟩
  refine Finset.card_bij (fun p _ ↦ toK p) ?_ ?_ ?_
  · intro p hp; obtain ⟨_, _, hK_ne, u, _, hrot_u, _⟩ := hA_toK p hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), hK_ne,
      (compCyclicEquiv_def _ _).mpr ⟨u, hrot_u⟩⟩
  · intro p₁ hp₁ p₂ hp₂ hK_eq
    obtain ⟨hr₁, hc₁_eq, hK_ne, u₁, hu₁, hr_u₁, hS₁⟩ := hA_toK p₁ hp₁
    obtain ⟨hr₂, hc₂_eq, _, u₂', hu₂', hr_u₂', hS₂'⟩ := hA_toK p₂ hp₂
    set K := toK p₁
    obtain ⟨u₂, hu₂, hr_u₂, hS₂⟩ : ∃ u, ∃ (hu : u < K.card), (contractedComp π K).rotate u = σ ∧
        n - (π.take ((K.orderEmbOfFin rfl ⟨u, hu⟩).1 + 1)).sum = p₂.2 :=
      hK_eq.symm ▸ ⟨u₂', hu₂', hr_u₂', hS₂'⟩
    have hw_zero : ∀ v₁ v₂ (hv₁ : v₁ < K.card) (hv₂ : v₂ < K.card) (_ : v₁ ≤ v₂)
        (_ : (contractedComp π K).rotate v₁ = σ) (_ : (contractedComp π K).rotate v₂ = σ)
        (_ : n - (π.take (((K.orderEmbOfFin rfl) ⟨v₁, hv₁⟩).1 + 1)).sum < compPeriodSum σ)
        (_ : n - (π.take (((K.orderEmbOfFin rfl) ⟨v₂, hv₂⟩).1 + 1)).sum < compPeriodSum σ),
        v₁ = v₂ := fun v₁ v₂ hv₁ hv₂ hle hrv₁ hrv₂ _ _ ↦ by
      obtain ⟨w, hw_u, hw_s⟩ := hS_diff hK_ne hv₁ hv₂ hle hrv₁ hrv₂
      have hw0 : w = 0 := by
        by_contra hw_ne
        have := Nat.le_mul_of_pos_left (compPeriodSum σ) (Nat.pos_of_ne_zero hw_ne)
        have := (take_sum_le_sum π (((K.orderEmbOfFin rfl) ⟨v₁, hv₁⟩).1 + 1)).trans_eq hπ_sum
        have := (take_sum_le_sum π (((K.orderEmbOfFin rfl) ⟨v₂, hv₂⟩).1 + 1)).trans_eq hπ_sum
        omega
      rw [hw0, zero_mul] at hw_u; omega
    have h_u_eq : u₁ = u₂ := (le_total u₁ u₂).elim
      (fun h ↦ hw_zero u₁ u₂ hu₁ hu₂ h hr_u₁ hr_u₂ (hS₁ ▸ hr₁) (hS₂ ▸ hr₂))
      (fun h ↦ (hw_zero u₂ u₁ hu₂ hu₁ h hr_u₂ hr_u₁ (hS₂ ▸ hr₂) (hS₁ ▸ hr₁)).symm)
    subst h_u_eq; have hp2_eq : p₁.2 = p₂.2 := by rw [← hS₁, ← hS₂]
    have hc''_eq : (p₁.1 ∘ Fin.cast hsum.symm) = (p₂.1 ∘ Fin.cast hsum.symm) := by
      rw [hc₁_eq, hc₂_eq, hp2_eq]
    exact Prod.ext (funext fun i ↦ by simpa using congrFun hc''_eq (Fin.cast hsum i)) hp2_eq
  · intro K hK_mem; obtain ⟨_, hK_ne, hcc_eq⟩ := Finset.mem_filter.mp hK_mem
    obtain ⟨u₀, hu₀⟩ := (compCyclicEquiv_def _ _).mp hcc_eq
    set p := compLeastPeriod σ; have hp_pos := compLeastPeriod_pos hσ_ne
    have hp_dvd := compLeastPeriod_dvd_length σ; set q := σ.length / p
    have hlen_qp : q * p = σ.length := Nat.div_mul_cancel hp_dvd
    have hq_pos : 1 ≤ q := Nat.div_pos (compLeastPeriod_le_length σ) hp_pos
    have hcard_len : K.card = σ.length := by rw [← contractedComp_length π K, hcc_eq.length_eq]
    set u' := u₀ % p; have hu'_lt_p : u' < p := Nat.mod_lt _ hp_pos
    have hu'_lt : u' < K.card := lt_of_lt_of_le hu'_lt_p
      (by rw [hcard_len, ← hlen_qp]; exact Nat.le_mul_of_pos_left p hq_pos)
    set u := u' + (q - 1) * p
    have hu_lt : u < K.card := by
      rw [hcard_len, ← hlen_qp]
      have : u' + (q - 1) * p < p + (q - 1) * p := Nat.add_lt_add_right hu'_lt_p _
      rwa [show p + (q - 1) * p = q * p by nlinarith [Nat.sub_add_cancel hq_pos]] at this
    have hrot_mod : ∀ v, v % p = u₀ % p → (contractedComp π K).rotate v = σ := fun v hv_mod ↦ by
      set v' := v + u₀ * σ.length
      have hu0_le : u₀ ≤ v' := le_trans (by nlinarith [List.length_pos_iff.mpr hσ_ne])
        (Nat.le_add_left _ _)
      have hv'_dvd : p ∣ v' - u₀ := (Nat.modEq_iff_dvd' hu0_le).mp (by
        obtain ⟨d, hd⟩ := hp_dvd; rw [Nat.ModEq, ← hv_mod]; dsimp only [v']
        rw [hd, Nat.mul_left_comm, Nat.add_mul_mod_self_left])
      have hτv : (contractedComp π K).rotate v = (contractedComp π K).rotate v' := by
        rw [← List.rotate_mod (contractedComp π K) v, ← List.rotate_mod (contractedComp π K) v',
          hcc_eq.length_eq]; dsimp only [v']; rw [Nat.add_mul_mod_self_right]
      rw [hτv, show v' = u₀ + (v' - u₀) by omega, ← List.rotate_rotate, hu₀]
      exact (rotate_eq_self_iff_dvd hσ_ne _).mpr hv'_dvd
    have hrot_u' := hrot_mod u' (Nat.mod_mod _ _)
    have hrot_u := hrot_mod u (by rw [Nat.add_mul_mod_self_right]; exact Nat.mod_mod _ _)
    let e := K.orderEmbOfFin rfl; set s := (π.take ((e ⟨u, hu_lt⟩).1 + 1)).sum
    have hs_le : s ≤ n := (take_sum_le_sum π _).trans_eq hπ_sum; set r := n - s
    have hn_qT : n = q * compPeriodSum σ := by
      have hmul := compPeriodSum_mul_length σ
      rw [hsum, ← compLeastPeriod_eq_compOrbitCard, ← hlen_qp] at hmul
      exact Nat.eq_of_mul_eq_mul_right hp_pos (by nlinarith)
    have hr_lt : r < compPeriodSum σ := by
      obtain ⟨w, hw_u, hw_s⟩ := hS_diff hK_ne hu'_lt hu_lt (Nat.le_add_right _ _) hrot_u' hrot_u
      have hw_eq : w = q - 1 := Nat.eq_of_mul_eq_mul_right hp_pos
        (by rw [← show u - u' = (q - 1) * p by dsimp [u]; omega, hw_u])
      rw [hw_eq] at hw_s
      have hsu'_pos : 1 ≤ (π.take ((e ⟨u', hu'_lt⟩).1 + 1)).sum := by
        rcases π with _ | ⟨a₀, _⟩; · exact absurd rfl hπ_ne
        have := hπ_1 a₀ List.mem_cons_self; dsimp only [e]
        rw [List.take_succ_cons, List.sum_cons]; omega
      have hle_s : (π.take ((e ⟨u', hu'_lt⟩).1 + 1)).sum ≤ s :=
        (List.take_prefix_take_left (Nat.add_le_add_right (e.monotone (Fin.mk_le_mk.mpr
          (Nat.le_add_right u' _))) 1)).sublist.sum_le_sum fun _ _ ↦ Nat.zero_le _
      have hmul_q : (q - 1) * compPeriodSum σ + compPeriodSum σ = n := by
        rw [hn_qT, ← Nat.add_one_mul, Nat.sub_add_cancel hq_pos]
      dsimp only [e, r, s] at *; omega
    set j := ((e ⟨u, hu_lt⟩).1 + 1) % π.length; have hj_lt : j < π.length := Nat.mod_lt _ hℓ
    set k := (n - r % n) % n
    have hk_eq : (π.take j).sum = k := by
      have hr_n : r < n := lt_of_lt_of_le hr_lt hT_le_n; dsimp only [k]; rw [Nat.mod_eq_of_lt hr_n]
      rcases eq_or_ne r 0 with hr0 | hr_ne
      · have hs_n : s = n := by omega
        have heu_last : (e ⟨u, hu_lt⟩).1 + 1 = π.length := by
          by_contra hlt_e
          have hlt_s := take_sum_strictMono_of_pos hπ_1
            (by have := (e ⟨u, hu_lt⟩).isLt; omega : (e ⟨u, hu_lt⟩).1 + 1 < π.length) le_rfl
          rw [List.take_length, hπ_sum] at hlt_s; exact absurd hs_n (by dsimp only [s]; omega)
        rw [hr0, Nat.sub_zero, Nat.mod_self]; dsimp only [j]; rw [heu_last, Nat.mod_self]; rfl
      · have hs_lt : s < n := by omega
        have heu_lt : (e ⟨u, hu_lt⟩).1 + 1 < π.length := by
          by_contra hge; have := (e ⟨u, hu_lt⟩).isLt
          have heq : (e ⟨u, hu_lt⟩).1 + 1 = π.length := by omega
          dsimp only [s] at hs_lt; rw [heq, List.take_length, hπ_sum] at hs_lt; omega
        dsimp only [j]; rw [Nat.mod_eq_of_lt heu_lt, Nat.mod_eq_of_lt (by omega)]
        change s = n - (n - s); omega
    set c'' := cyclicShiftR k c; set c' : Fin σ.sum → ℤ := c'' ∘ Fin.cast hsum
    have hpc'' := pathComp_cyclicShiftR_take hc hj_lt.le; rw [hk_eq] at hpc''
    have hbm_eq : blockSums (π.rotate j) ((contractedLens π.length K).rotate u) = σ :=
      (blockSums_rotate_contractedLens π hK_ne hu_lt).trans hrot_u
    have hls1 : ∀ l ∈ (contractedLens π.length K).rotate u, 1 ≤ l :=
      fun l hl ↦ contractedLens_pos hK_ne l ((List.rotate_perm _ u).mem_iff.mp hl)
    have hsum_cl : ((contractedLens π.length K).rotate u).sum = π.length :=
      (List.rotate_perm _ u).sum_eq.trans (contractedLens_sum hK_ne)
    have hc'_mem : c' ∈ catalanBarCompPathSet a b t σ := by
      refine (mem_catalanBarCompPathSet_iff_isBlockMerge hpc''.1 hσ).mpr ?_
      rw [hpc''.2]; change IsBlockMerge (π.rotate j) σ
      rw [← hbm_eq]; exact isBlockMerge_blockSums hls1 (by rw [List.length_rotate]; exact hsum_cl)
    have hshift_eq : cyclicShiftR r (c' ∘ Fin.cast hsum.symm) = c := by
      have hk_s : cyclicShiftR k c = cyclicShiftR s c := by
        have hr_n : r < n := lt_of_lt_of_le hr_lt hT_le_n
        rcases eq_or_ne r 0 with hr0 | hr_ne
        · rw [show s = n by omega, cyclicShiftR_n]; dsimp only [k]; simp [hr0]
        · dsimp only [k]
          rw [Nat.mod_eq_of_lt hr_n, Nat.mod_eq_of_lt (by omega), show n - r = s by omega]
      rw [show (c' ∘ Fin.cast hsum.symm) = cyclicShiftR k c from rfl, hk_s,
        ← cyclicShiftR_add, show r + s = n by omega, cyclicShiftR_n]
    refine ⟨(c', r), Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨hc'_mem, Finset.mem_range.mpr hr_lt⟩, hshift_eq⟩, ?_⟩
    have hex : ∃ j' ≤ π.length, (π.take j').sum = k := ⟨j, hj_lt.le, hk_eq⟩
    have hjOf_eq : jOf k = j := by
      rw [show jOf k = Nat.find hex by simp only [jOf, hex, ↓reduceDIte]]
      have hspec := Nat.find_spec hex
      rcases lt_trichotomy (Nat.find hex) j with hlt | heq | hgt
      · exact absurd hspec.2
          (ne_of_lt ((take_sum_strictMono_of_pos hπ_1 hlt hj_lt.le).trans_eq hk_eq))
      · exact heq
      · exact absurd hk_eq
          (ne_of_lt ((take_sum_strictMono_of_pos hπ_1 hgt hspec.1).trans_eq hspec.2))
    dsimp only [toK]; rw [hjOf_eq]
    have hπj1 : ∀ x ∈ π.rotate j, 1 ≤ x := fun x hx ↦ hπ_1 x ((List.rotate_perm π j).mem_iff.mp hx)
    rw [← hbm_eq, mergeLens_blockSums hπj1 hls1 (by rw [List.length_rotate]; exact hsum_cl)]
    exact cutsFinset_of_contractedLens hℓ hK_ne hu_lt

/-- Signed inclusion--exclusion appearance count of `c` in `\eqref{jihe}`
(`main.tex:1104-1109`). -/
def signedAppearanceCount (n a b t : ℕ) (c : Fin n → ℤ) : ℤ :=
  (compAppearanceCount a b t c [n] : ℤ) +
    ∑ σ ∈ GammaSet n, (-1 : ℤ) ^ (σ.length - 1) * (compAppearanceCount a b t c σ : ℤ)
theorem signedAppearanceCount_def (n a b t : ℕ) (c : Fin n → ℤ) :
    signedAppearanceCount n a b t c = (compAppearanceCount a b t c [n] : ℤ) +
      ∑ σ ∈ GammaSet n, (-1 : ℤ) ^ (σ.length - 1) * (compAppearanceCount a b t c σ : ℤ) := by rfl

/-- **Proposition 5.3** (`Proposition \ref{prop53}`, `main.tex:1199-1201, 1406-1416`):
every strict-return Catalan path `c ∈ catalanBarPathSet n a b t` has signed appearance count `1`
in `\eqref{jihe}`. -/
theorem prop_53 {n a b t : ℕ} (hn : 1 ≤ n) {c : Fin n → ℤ}
    (hc : c ∈ catalanBarPathSet n a b t) : signedAppearanceCount n a b t c = 1 := by
  classical
  set π := pathComp c; have hπ_sum : π.sum = n := sum_pathComp hc
  have hπ_2 : ∀ x ∈ π, 2 ≤ x := fun x hx ↦ two_le_of_mem_pathComp hc hx
  have hπ_ne : π ≠ [] := fun h0 ↦ by rw [h0, List.sum_nil] at hπ_sum; omega
  have hℓ : 1 ≤ π.length := List.length_pos_iff.mpr hπ_ne
  let U := (Finset.univ : Finset (Fin π.length)).powerset.filter Finset.Nonempty
  let rep : Finset (Fin π.length) → List ℕ := fun K ↦
    if h : 2 ≤ K.card then ((compOrbit (contractedComp π K)).min' ⟨contractedComp π K,
      self_mem_compOrbit (fun h0 ↦ by
        have hlen := congrArg List.length h0
        rw [contractedComp_length, List.length_nil] at hlen; omega)⟩)
    else [n]
  have hrep_gam : ∀ {K : Finset (Fin π.length)}, K.Nonempty → 2 ≤ K.card →
      IsGammaComp n (contractedComp π K) ∧ rep K ∈ GammaSet n ∧
        CompCyclicEquiv (contractedComp π K) (rep K) := fun {K} hK h2 ↦ by
    have hgam : IsGammaComp n (contractedComp π K) := isGammaComp_iff.mpr
      ⟨by rw [contractedComp_length]; exact h2, two_le_of_mem_contractedComp hπ_2 K,
        (contractedComp_sum hK).trans hπ_sum⟩
    have hmin_orb : rep K ∈ compOrbit (contractedComp π K) := by
      simp only [rep, h2, ↓reduceDIte]; exact Finset.min'_mem _ _
    have hmin_eq := (mem_compOrbit_iff hgam.ne_nil).mp hmin_orb
    refine ⟨hgam, mem_GammaSet_iff.mpr ⟨hmin_eq.isGammaComp_iff.mp hgam, fun τ hτ ↦ ?_⟩, hmin_eq⟩
    rw [← compOrbit_eq_of_compCyclicEquiv hmin_eq] at hτ
    simp only [rep, h2, ↓reduceDIte]; exact Finset.min'_le _ _ hτ
  have hrep_mem : ∀ K ∈ U, rep K ∈ insert [n] (GammaSet n) := fun K hK ↦ by
    by_cases h2 : 2 ≤ K.card
    · exact Finset.mem_insert_of_mem (hrep_gam (Finset.mem_filter.mp hK).2 h2).2.1
    · simp only [rep, h2, ↓reduceDIte]; exact Finset.mem_insert_self _ _
  have h_not_mem : [n] ∉ GammaSet n := fun h ↦ by
    have := (isGammaComp_iff.mp (mem_GammaSet_iff.mp h).1).1; simp at this
  have hK1 : ∀ K ∈ U, rep K = [n] → K.card = 1 := fun K hK hr ↦ by
    have hKpos := (Finset.mem_filter.mp hK).2; have := Finset.card_pos.mpr hKpos
    by_contra hne; exact h_not_mem (hr ▸ (hrep_gam hKpos (by omega)).2.1)
  have hK2 : ∀ σ ∈ GammaSet n, ∀ K ∈ U, rep K = σ → 2 ≤ K.card := fun σ hσ K _ hr ↦ by
    by_contra hlt2; have : rep K = [n] := by simp only [rep, hlt2, ↓reduceDIte]
    exact h_not_mem (this ▸ hr ▸ hσ)
  have h_n : (compAppearanceCount a b t c [n] : ℤ) =
      ∑ K ∈ U.filter (fun K ↦ rep K = [n]), (-1 : ℤ) ^ (K.card - 1) := by
    rw [prop_lemma55 hn hc (isComp_iff.mpr ⟨fun x hx ↦ by simp at hx; omega, by simp⟩)]
    have hf : ((Finset.univ : Finset (Fin π.length)).powerset.filter fun K ↦
          K.Nonempty ∧ CompCyclicEquiv (contractedComp π K) [n]) =
        U.filter (fun K ↦ rep K = [n]) := by
      ext K; simp only [U, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and]
      refine ⟨fun ⟨hK, heq⟩ ↦ ⟨hK, by
        simp [rep, show K.card = 1 by rw [← contractedComp_length π K, heq.length_eq]; rfl]⟩,
        fun ⟨hK, hr⟩ ↦ ⟨hK, ?_⟩⟩
      have h1 := hK1 K
        (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), hK⟩) hr
      obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp (by rw [contractedComp_length, h1] :
        (contractedComp π K).length = 1)
      have hsum_x : x = n := by
        have := contractedComp_sum (π := π) hK; rwa [hx, List.sum_singleton, hπ_sum] at this
      rw [hx, hsum_x]; exact CompCyclicEquiv.refl [n]
    rw [hf, Finset.card_eq_sum_ones, Nat.cast_sum]
    refine Finset.sum_congr rfl fun K hK ↦ ?_
    rw [hK1 K (Finset.mem_filter.mp hK).1 (Finset.mem_filter.mp hK).2]; simp
  have h_sigma : ∀ σ ∈ GammaSet n, (-1 : ℤ) ^ (σ.length - 1) * (compAppearanceCount a b t c σ : ℤ) =
      ∑ K ∈ U.filter (fun K ↦ rep K = σ), (-1 : ℤ) ^ (K.card - 1) := by
    intro σ hσ; have hσG := (mem_GammaSet_iff.mp hσ).1; rw [prop_lemma55 hn hc hσG.isComp]
    have hfilt : ((Finset.univ : Finset (Fin π.length)).powerset.filter fun K ↦
        K.Nonempty ∧ CompCyclicEquiv (contractedComp π K) σ) = U.filter (fun K ↦ rep K = σ) := by
      ext K; simp only [U, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and]
      refine ⟨fun ⟨hK, heq⟩ ↦ ⟨hK, ?_⟩, fun ⟨hK, hr⟩ ↦ ⟨hK, ?_⟩⟩
      · have h2 : 2 ≤ K.card := by
          rw [← contractedComp_length π K, heq.length_eq]; exact (isGammaComp_iff.mp hσG).1
        obtain ⟨_, hrep_G, hmin_eq⟩ := hrep_gam hK h2
        exact eq_of_mem_GammaSet_of_compCyclicEquiv hrep_G hσ (hmin_eq.symm.trans heq)
      · exact hr ▸ (hrep_gam hK (hK2 σ hσ K
          (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), hK⟩) hr)).2.2
    rw [hfilt, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun K hK ↦ ?_
    obtain ⟨hK_ne, hr⟩ := Finset.mem_filter.mp hK
    have hlen_eq := (hrep_gam (Finset.mem_filter.mp hK_ne).2 (hK2 σ hσ K hK_ne hr)).2.2.length_eq
    rw [hr, contractedComp_length] at hlen_eq; rw [hlen_eq, Nat.cast_one, mul_one]
  rw [signedAppearanceCount_def, h_n, Finset.sum_congr rfl h_sigma,
    ← Finset.sum_insert h_not_mem (f := fun σ ↦ ∑ K ∈ U.filter (fun K ↦ rep K = σ),
      (-1 : ℤ) ^ (K.card - 1)),
    Finset.sum_fiberwise_of_maps_to hrep_mem (f := fun K ↦ (-1 : ℤ) ^ (K.card - 1))]
  have hsum_alt : ∑ K ∈ (Finset.univ : Finset (Fin π.length)).powerset, (-1 : ℤ) ^ K.card = 0 := by
    have h1 := Finset.prod_one_add (s := (Finset.univ : Finset (Fin π.length)))
      (f := fun _ ↦ (-1 : ℤ))
    simp only [add_neg_cancel, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      zero_pow (Nat.ne_of_gt hℓ)] at h1; exact h1.symm
  have hsplit := Finset.sum_filter_add_sum_filter_not
    (Finset.univ : Finset (Fin π.length)).powerset Finset.Nonempty (fun K ↦ (-1 : ℤ) ^ K.card)
  have h0_filt : (Finset.univ : Finset (Fin π.length)).powerset.filter (fun K ↦ ¬ K.Nonempty) =
      {∅} := by ext K; simp [Finset.not_nonempty_iff_eq_empty]
  rw [hsum_alt, h0_filt, Finset.sum_singleton, Finset.card_empty, pow_zero] at hsplit
  have hneg : ∑ K ∈ U, (-1 : ℤ) ^ (K.card - 1) = - ∑ K ∈ U, (-1 : ℤ) ^ K.card := by
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun K hK ↦ ?_
    have hc_pos : 1 ≤ K.card := Finset.card_pos.mpr (Finset.mem_filter.mp hK).2
    conv_rhs => rw [show K.card = (K.card - 1) + 1 by omega, pow_succ, mul_neg_one]
    rw [neg_neg]
  rw [hneg]; linarith

end CircleContraction

end Papers.arxiv_2110_11549
