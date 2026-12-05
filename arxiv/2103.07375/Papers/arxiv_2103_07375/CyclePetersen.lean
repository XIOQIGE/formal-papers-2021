module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eunjeong Yi, "On the edge dimension and
   fractional edge dimension of graphs", arXiv:2103.07375, https://arxiv.org/abs/2103.07375.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_07375.Trees
public import PaperLib.Combinatorics.GraphMinor.Subdivision.Subcubic
public import Mathlib.Combinatorics.SimpleGraph.Maps

import TauCeti.Combinatorics.SimpleGraph.PathGraph

/-!
# Fractional Metric and Fractional Edge Dimensions of Cycles and the Petersen Graph

This module formalizes the exact evaluations of $\dim_f(G)$ and $\mathrm{edim}_f(G)$ for cycle
graphs $C_n$ ($n \ge 3$) and the Petersen graph $\mathcal{P}$ in Section 3 of Eunjeong Yi, *On
the edge dimension and fractional edge dimension of graphs* (`arXiv:2103.07375v1`):

1. **Cycles $C_n$ ($n \ge 3$)**: $\dim_f(C_n)$ and $\mathrm{edim}_f(C_n)$ equal $n / (n - 1)$ for
   odd $n$ and $n / (n - 2)$ for even $n$, hence $\mathrm{edim}_f(C_n) = \dim_f(C_n)$.
2. **Petersen graph $\mathcal{P}$**: $\dim_f(\mathcal{P}) = 5 / 3$ and
   $\mathrm{edim}_f(\mathcal{P}) = 5 / 2 > \dim_f(\mathcal{P})$.

## Main declarations

* `cycleRot`, `cycleGraph_connected_and_dist`.
* `cycleGraph_fractionalMetricDim_eq`, `cycleGraph_fractionalEdgeMetricDim_eq`,
  `cycleGraph_fractionalEdgeMetricDim_eq_fractionalMetricDim`.
* `petersenGraph_fractionalMetricDim_eq`, `petersenGraph_fractionalEdgeMetricDim_eq`,
  `petersenGraph_dim_frac_lt_edim_frac`.

## Source correspondence

* Section 3 (`main.tex:737-741`, `\label{dim_frac_graph}`(b),(c)):
  `cycleGraph_fractionalMetricDim_eq`, `petersenGraph_fractionalMetricDim_eq`.
* Section 3 (`main.tex:790-805`): `cycleGraph_fractionalEdgeMetricDim_eq`,
  `cycleGraph_fractionalEdgeMetricDim_eq_fractionalMetricDim`.
* Section 3 (`main.tex:806-851`, `\label{edim_frac_petersen}`, `\label{fig_petersen}`):
  `petersenGraph_fractionalEdgeMetricDim_eq`, `petersenGraph_dim_frac_lt_edim_frac`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2103_07375

open SimpleGraph

/-! ### 1. Cycles $C_n$ ($n \ge 3$) -/

section Cycles

private lemma fin_sub_val {n : ℕ} (a b : Fin n) :
    (a - b).val = if b.val ≤ a.val then a.val - b.val else n + a.val - b.val := by
  by_cases hle : b.val ≤ a.val
  · simp only [hle, ↓reduceIte]
    exact Fin.coe_sub_iff_le.mpr (Fin.le_def.mpr hle)
  · simp only [hle, ↓reduceIte]
    have hlt : a < b := Fin.lt_def.mpr (by omega)
    have hc := Fin.coe_sub_iff_lt.mpr hlt
    omega

private lemma fin_add_one_val {n : ℕ} [NeZero n] (hn : 3 ≤ n) (x : Fin n) :
    (x + 1).val = if x.val + 1 < n then x.val + 1 else 0 := by
  rw [Fin.val_add, Fin.val_one' n, Nat.mod_eq_of_lt (by omega : 1 < n)]
  by_cases h : x.val + 1 < n
  · simp [h, Nat.mod_eq_of_lt h]
  · simp [show x.val + 1 = n by omega]

/-- Rotational graph automorphism $x \mapsto x + k$ of the cycle graph $C_n$ ($n \ge 3$). -/
def cycleRot {n : ℕ} (hn : 3 ≤ n) (k : Fin n) : cycleGraph n ≃g cycleGraph n where
  toEquiv :=
    { toFun := (· + k)
      invFun := (· - k)
      left_inv := fun x ↦ by have : NeZero n := ⟨by omega⟩; exact add_sub_cancel_right x k
      right_inv := fun x ↦ by have : NeZero n := ⟨by omega⟩; exact sub_add_cancel x k }
  map_rel_iff' {x y} := by
    have : NeZero n := ⟨by omega⟩
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj h with h1 | h2
      · have hy : y = x + 1 := by
          have h1' : y + k = (x + 1) + k := by simpa [add_assoc, add_comm 1 k] using h1
          exact add_right_cancel h1'
        exact hy ▸ TauCeti.cycleGraph_adj_add_one hn x
      · have hx : x = y + 1 := by
          have h2' : x + k = (y + 1) + k := by simpa [add_assoc, add_comm 1 k] using h2
          exact add_right_cancel h2'
        exact (hx ▸ TauCeti.cycleGraph_adj_add_one hn y).symm
    · rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj h with rfl | rfl
      · change (cycleGraph n).Adj (x + k) ((x + 1) + k)
        rw [show x + 1 + k = (x + k) + 1 by abel]
        exact TauCeti.cycleGraph_adj_add_one hn (x + k)
      · change (cycleGraph n).Adj ((y + 1) + k) (y + k)
        rw [show y + 1 + k = (y + k) + 1 by abel]
        exact (TauCeti.cycleGraph_adj_add_one hn (y + k)).symm

/-- Evaluation of `cycleRot` as modular addition by $k$. -/
@[simp]
theorem cycleRot_apply {n : ℕ} (hn : 3 ≤ n) (k x : Fin n) : cycleRot hn k x = x + k := by
  rfl

/-- Connectedness and explicit circular distance formula on the cycle graph $C_n$ ($n \ge 3$). -/
theorem cycleGraph_connected_and_dist {n : ℕ} (hn : 3 ≤ n) :
    (cycleGraph n).Connected ∧
      ∀ i j : Fin n, (cycleGraph n).dist i j = min (j - i).val (i - j).val := by
  have : NeZero n := ⟨by omega⟩
  have : Nonempty (Fin n) := ⟨0⟩
  let D : Fin n → Fin n → ℕ := fun i j ↦ min (j - i).val (i - j).val
  refine connected_and_dist_eq_of_step (cycleGraph n) D (fun v ↦ by simp [D]) ?_ ?_
  · intro u v huv
    have hpos1 : 0 < (v - u).val := Nat.pos_of_ne_zero fun h ↦
      huv (eq_of_sub_eq_zero (Fin.ext h)).symm
    have hpos2 : 0 < (u - v).val := Nat.pos_of_ne_zero fun h ↦
      huv (eq_of_sub_eq_zero (Fin.ext h))
    have hsum : (v - u).val + (u - v).val = n := by
      rw [fin_sub_val v u, fin_sub_val u v]
      have hne_val : u.val ≠ v.val := Fin.val_ne_of_ne huv
      split_ifs <;> omega
    by_cases hle : (v - u).val ≤ (u - v).val
    · refine ⟨u + 1, TauCeti.cycleGraph_adj_add_one hn u, ?_⟩
      have hd1 : (v - (u + 1)).val = (v - u).val - 1 := by
        have heq : v - (u + 1) = (v - u) - 1 := by abel
        rw [heq, fin_sub_val (v - u) 1, Fin.val_one' n, Nat.mod_eq_of_lt (by omega : 1 < n)]
        simp [show 1 ≤ (v - u).val by omega]
      have hd2 : ((u + 1) - v).val = if (u - v).val + 1 < n then (u - v).val + 1 else 0 := by
        have heq : (u + 1) - v = (u - v) + 1 := by abel
        rw [heq, fin_add_one_val hn (u - v)]
      dsimp only [D]
      rw [hd1, hd2]
      have := (u - v).2
      split_ifs <;> omega
    · refine ⟨u - 1, ?_, ?_⟩
      · have hadj := TauCeti.cycleGraph_adj_add_one hn (u - 1)
        rw [sub_add_cancel] at hadj
        exact hadj.symm
      · have hd1 : (u - 1 - v).val = (u - v).val - 1 := by
          have heq : u - 1 - v = (u - v) - 1 := by abel
          rw [heq, fin_sub_val (u - v) 1, Fin.val_one' n, Nat.mod_eq_of_lt (by omega : 1 < n)]
          simp [show 1 ≤ (u - v).val by omega]
        have hd2 : (v - (u - 1)).val = if (v - u).val + 1 < n then (v - u).val + 1 else 0 := by
          have heq : v - (u - 1) = (v - u) + 1 := by abel
          rw [heq, fin_add_one_val hn (v - u)]
        dsimp only [D]
        rw [hd1, hd2]
        have := (v - u).2
        split_ifs <;> omega
  · intro u w v hadj
    dsimp only [D]
    have step_le : ∀ x : Fin n,
        min (x + 1).val (-(x + 1)).val ≤ min x.val (-x).val + 1 ∧
        min x.val (-x).val ≤ min (x + 1).val (-(x + 1)).val + 1 := fun x ↦ by
      have hneg : ∀ y : Fin n, (-y).val = if y.val = 0 then 0 else n - y.val := fun y ↦ by
        rw [show -y = 0 - y by abel, fin_sub_val 0 y, Fin.val_zero]
        by_cases hy0 : y.val = 0 <;> simp [hy0]
      rw [hneg x, hneg (x + 1), fin_add_one_val hn x]
      have := x.2
      by_cases h : x.val + 1 < n
      · simp only [h, show x.val + 1 ≠ 0 by omega, ↓reduceIte]
        by_cases hx0 : x.val = 0 <;> simp only [hx0, ↓reduceIte] <;> omega
      · simp only [h, show x.val ≠ 0 by omega, ↓reduceIte]
        omega
    rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj with rfl | rfl
    · have h := (step_le (v - (u + 1))).1
      rw [show v - (u + 1) + 1 = v - u by abel, show -(v - u) = u - v by abel,
        show -(v - (u + 1)) = u + 1 - v by abel] at h
      exact h
    · have h := (step_le (v - (w + 1))).2
      rw [show v - (w + 1) + 1 = v - w by abel, show -(v - w) = w - v by abel,
        show -(v - (w + 1)) = w + 1 - v by abel] at h
      exact h

/-- On an odd cycle $C_n$ ($n \ge 3$), every distinct pair satisfies $|R_v\{x, y\}| \ge n - 1$,
and on an even cycle $C_n$ ($n \ge 4$), every distinct pair satisfies
$|R_v\{x, y\}| \ge n - 2$. -/
private lemma cycleGraph_card_vertexResolvingFinset_ge {n : ℕ} (hn : 3 ≤ n) {x y : Fin n}
    (hxy : x ≠ y) :
    (if Odd n then n - 1 else n - 2) ≤ ((cycleGraph n).vertexResolvingFinset x y).card := by
  classical
  have : NeZero n := ⟨by omega⟩
  obtain ⟨hconn, hdist⟩ := cycleGraph_connected_and_dist hn
  -- Rotate by -x so x becomes 0 and y becomes d = y - x ≠ 0:
  let d : Fin n := y - x
  have hd0 : d ≠ 0 := sub_ne_zero.mpr hxy.symm
  have hd_pos : 1 ≤ d.val := Nat.pos_of_ne_zero fun h ↦ hd0 (Fin.ext h)
  have hd_lt : d.val < n := d.2
  have hcard_rot : ((cycleGraph n).vertexResolvingFinset x y).card =
      ((cycleGraph n).vertexResolvingFinset 0 d).card := by
    let rot := cycleRot hn (-x)
    have himg : (cycleGraph n).vertexResolvingFinset (rot x) (rot y) =
        ((cycleGraph n).vertexResolvingFinset x y).image rot := by
      ext w
      simp only [mem_vertexResolvingFinset_iff, Finset.mem_image]
      refine ⟨fun hw ↦ ⟨rot.symm w, ?_, rot.apply_symm_apply w⟩, ?_⟩
      · simpa [mem_vertexResolvingSet_iff] using
          (rot.mem_vertexResolvingSet_iff x y (rot.symm w)).mp (by simpa using hw)
      · rintro ⟨z, hz, rfl⟩
        simpa [mem_vertexResolvingSet_iff] using (rot.mem_vertexResolvingSet_iff x y z).mpr hz
    have hrx : rot x = 0 := by simp [rot]
    have hry : rot y = d := by simp [rot, d, sub_eq_add_neg]
    rw [hrx, hry] at himg
    rw [himg, Finset.card_image_of_injective _ rot.injective]
  rw [hcard_rot]
  let Bad : Finset (Fin n) := Finset.univ.filter fun z ↦
    (cycleGraph n).dist z 0 = (cycleGraph n).dist z d
  have hcompl : ((cycleGraph n).vertexResolvingFinset 0 d)ᶜ = Bad := by
    ext z
    simp only [Finset.mem_compl, mem_vertexResolvingFinset_iff, ← mem_vertexResolvingSet_iff,
      hconn.mem_vertexResolvingSet_iff_dist, not_not, Bad, Finset.mem_filter, Finset.mem_univ,
      true_and]
  have htot := Finset.card_add_card_compl ((cycleGraph n).vertexResolvingFinset 0 d)
  rw [hcompl, Fintype.card_fin] at htot
  have char_bad : ∀ z ∈ Bad, 2 * z.val = d.val ∨ 2 * z.val = d.val + n := by
    intro z hz
    rw [Finset.mem_filter] at hz
    have h := hz.2
    rw [hdist z 0, hdist z d, fin_sub_val 0 z, fin_sub_val z 0, fin_sub_val d z,
      fin_sub_val z d, Fin.val_zero] at h
    have := z.2
    split_ifs at h <;> omega
  by_cases hodd : Odd n
  · simp only [hodd, ↓reduceIte]
    obtain ⟨m, hm⟩ := hodd
    have hbad_le : Bad.card ≤ 1 := by
      refine Finset.card_le_one.mpr fun z₁ hz₁ z₂ hz₂ ↦ ?_
      have c1 := char_bad z₁ hz₁
      have c2 := char_bad z₂ hz₂
      exact Fin.ext (by omega)
    omega
  · simp only [hodd, ↓reduceIte]
    have heven : Even n := Nat.not_odd_iff_even.mp hodd
    obtain ⟨m, hm⟩ := heven
    have hbad_le : Bad.card ≤ 2 := by
      by_contra hgt
      have h2 : 2 < Bad.card := by omega
      obtain ⟨z₁, hz₁, z₂, hz₂, z₃, hz₃, h12, h13, h23⟩ := Finset.two_lt_card.mp h2
      have c1 := char_bad z₁ hz₁
      have c2 := char_bad z₂ hz₂
      have c3 := char_bad z₃ hz₃
      have hn12 := Fin.val_ne_of_ne h12
      have hn13 := Fin.val_ne_of_ne h13
      have hn23 := Fin.val_ne_of_ne h23
      omega
    omega

/-- For $n \ge 3$, $\dim_f(C_n) = n / (n - 1)$ if $n$ is odd, and $n / (n - 2)$ if $n$ is even. -/
theorem cycleGraph_fractionalMetricDim_eq {n : ℕ} (hn : 3 ≤ n) :
    (cycleGraph n).fractionalMetricDim =
      if Odd n then (n : ℝ) / ((n : ℝ) - 1) else (n : ℝ) / ((n : ℝ) - 2) := by
  classical
  have : NeZero n := ⟨by omega⟩
  obtain ⟨hconn, hdist⟩ := cycleGraph_connected_and_dist hn
  apply le_antisymm
  · let denom : ℝ := if Odd n then (n : ℝ) - 1 else (n : ℝ) - 2
    have hdenom_pos : 0 < denom := by
      dsimp [denom]
      split_ifs with hodd
      · have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith
      · have hev : Even n := Nat.not_odd_iff_even.mp hodd
        obtain ⟨m, rfl⟩ := hev
        have hm2 : 2 ≤ m := by omega
        have : (4 : ℝ) ≤ ((m + m : ℕ) : ℝ) := by exact_mod_cast (by omega : 4 ≤ m + m)
        linarith
    let h : Fin n → ℝ := fun _ ↦ 1 / denom
    have hh_res : (cycleGraph n).IsResolvingFun h := by
      refine ⟨fun _ ↦ ⟨by positivity, ?_⟩, fun x y hxy ↦ ?_⟩
      · dsimp [h, denom]
        split_ifs with hodd
        · have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          rw [div_le_iff₀ (by linarith)]; linarith
        · have hev : Even n := Nat.not_odd_iff_even.mp hodd
          obtain ⟨m, rfl⟩ := hev
          have : (4 : ℝ) ≤ ((m + m : ℕ) : ℝ) := by exact_mod_cast (by omega : 4 ≤ m + m)
          rw [div_le_iff₀ (by linarith)]; linarith
      · have hcard := cycleGraph_card_vertexResolvingFinset_ge hn hxy
        have hcardR : denom ≤ (((cycleGraph n).vertexResolvingFinset x y).card : ℝ) := by
          dsimp [denom]
          split_ifs with hodd <;> simp only [hodd, ↓reduceIte] at hcard
          · rw [← Nat.cast_one, ← Nat.cast_sub (by omega : 1 ≤ n)]
            exact_mod_cast hcard
          · have hev : Even n := Nat.not_odd_iff_even.mp hodd
            obtain ⟨m, hm⟩ := hev
            rw [← Nat.cast_ofNat, ← Nat.cast_sub (by omega : 2 ≤ n)]
            exact_mod_cast hcard
        simp only [h, Finset.sum_const, nsmul_eq_mul, mul_one_div]
        exact (div_self hdenom_pos.ne').symm.trans_le
          (div_le_div_of_nonneg_right hcardR hdenom_pos.le)
    refine ((cycleGraph n).fractionalMetricDim_le_sum hh_res).trans_eq ?_
    simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, denom]
    split_ifs <;> ring
  · refine (cycleGraph n).le_fractionalMetricDim_of_forall fun g hg ↦ ?_
    by_cases hodd : Odd n
    · simp only [hodd, ↓reduceIte]
      obtain ⟨m, hm⟩ := hodd
      have hm1 : 1 ≤ m := by omega
      -- For each i : Fin n, R_v{i, i + 1} misses i + ⟨m + 1, _⟩:
      let step : Fin n := ⟨m + 1, by omega⟩
      have per_i : ∀ i : Fin n, 1 ≤ (∑ v : Fin n, g v) - g (i + step) := fun i ↦ by
        have hne : i ≠ i + 1 := fun h ↦ by
          have h1 : (0 : Fin n) = 1 := by simpa using sub_eq_zero.mpr h.symm
          have := congrArg Fin.val h1
          rw [Fin.val_zero, Fin.val_one' n, Nat.mod_eq_of_lt (by omega : 1 < n)] at this
          omega
        have hnot : i + step ∉ (cycleGraph n).vertexResolvingFinset i (i + 1) := by
          rw [mem_vertexResolvingFinset_iff, ← mem_vertexResolvingSet_iff,
            hconn.mem_vertexResolvingSet_iff_dist, not_not, hdist, hdist]
          have h1 : i - (i + step) = -step := by abel
          have h2 : (i + step) - i = step := by abel
          have h3 : (i + 1) - (i + step) = 1 - step := by abel
          have h4 : (i + step) - (i + 1) = step - 1 := by abel
          rw [h1, h2, h3, h4, show -step = 0 - step by abel, fin_sub_val 0 step,
            fin_sub_val 1 step, fin_sub_val step 1, Fin.val_zero, Fin.val_one' n,
            Nat.mod_eq_of_lt (by omega : 1 < n)]
          dsimp [step]
          split_ifs <;> omega
        have hsub : (cycleGraph n).vertexResolvingFinset i (i + 1) ⊆
            Finset.univ.erase (i + step) := fun z hz ↦
          Finset.mem_erase.mpr ⟨fun hEq ↦ hnot (hEq ▸ hz), Finset.mem_univ z⟩
        have hle := (hg.one_le_sum hne).trans
          (Finset.sum_le_sum_of_subset_of_nonneg hsub fun z _ _ ↦ hg.nonneg z)
        have herase := Finset.add_sum_erase Finset.univ g (Finset.mem_univ (i + step))
        linarith
      have hsum_i := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ per_i i
      have hshift : ∑ i : Fin n, g (i + step) = ∑ v : Fin n, g v :=
        Equiv.sum_comp (Equiv.addRight step) g
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, hshift] at hsum_i
      have hn_pos : (0 : ℝ) < (n : ℝ) - 1 := by
        have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith
      rw [div_le_iff₀ hn_pos]
      linarith
    · simp only [hodd, ↓reduceIte]
      have hev : Even n := Nat.not_odd_iff_even.mp hodd
      obtain ⟨m, hm⟩ := hev
      have hm2 : 2 ≤ m := by omega
      -- For each i : Fin n, R_v{i, i + 2} misses both i + 1 and i + (m + 1):
      let s1 : Fin n := 1
      let s2 : Fin n := ⟨m + 1, by omega⟩
      let d2 : Fin n := ⟨2, by omega⟩
      have per_i : ∀ i : Fin n, 1 ≤ (∑ v : Fin n, g v) - g (i + s1) - g (i + s2) := fun i ↦ by
        have hne : i ≠ i + d2 := fun h ↦ by
          have h0 : d2 = 0 := by simpa using sub_eq_zero.mpr h.symm
          have := congrArg Fin.val h0
          dsimp [d2] at this
          omega
        have hs_ne : i + s1 ≠ i + s2 := fun h ↦ by
          have h12 : s1 = s2 := add_left_cancel h
          have := congrArg Fin.val h12
          change (1 : Fin n).val = m + 1 at this
          rw [Fin.val_one' n, Nat.mod_eq_of_lt (by omega : 1 < n)] at this
          omega
        have hnot1 : i + s1 ∉ (cycleGraph n).vertexResolvingFinset i (i + d2) := by
          rw [mem_vertexResolvingFinset_iff, ← mem_vertexResolvingSet_iff,
            hconn.mem_vertexResolvingSet_iff_dist, not_not, hdist, hdist]
          rw [show i - (i + s1) = 0 - s1 by abel, show (i + s1) - i = s1 by abel,
            show (i + d2) - (i + s1) = d2 - s1 by abel,
            show (i + s1) - (i + d2) = s1 - d2 by abel,
            fin_sub_val 0 s1, fin_sub_val d2 s1, fin_sub_val s1 d2, Fin.val_zero]
          have hs1_v : s1.val = 1 := by
            change (1 : Fin n).val = 1
            exact (Fin.val_one' n).trans (Nat.mod_eq_of_lt (by omega : 1 < n))
          have hd2_v : d2.val = 2 := rfl
          rw [hs1_v, hd2_v]
          split_ifs <;> omega
        have hnot2 : i + s2 ∉ (cycleGraph n).vertexResolvingFinset i (i + d2) := by
          rw [mem_vertexResolvingFinset_iff, ← mem_vertexResolvingSet_iff,
            hconn.mem_vertexResolvingSet_iff_dist, not_not, hdist, hdist]
          rw [show i - (i + s2) = 0 - s2 by abel, show (i + s2) - i = s2 by abel,
            show (i + d2) - (i + s2) = d2 - s2 by abel,
            show (i + s2) - (i + d2) = s2 - d2 by abel,
            fin_sub_val 0 s2, fin_sub_val d2 s2, fin_sub_val s2 d2, Fin.val_zero]
          have hs2_v : s2.val = m + 1 := rfl
          have hd2_v : d2.val = 2 := rfl
          rw [hs2_v, hd2_v]
          split_ifs <;> omega
        have hsub : (cycleGraph n).vertexResolvingFinset i (i + d2) ⊆
            (Finset.univ.erase (i + s1)).erase (i + s2) := fun z hz ↦
          Finset.mem_erase.mpr ⟨fun hEq ↦ hnot2 (hEq ▸ hz),
            Finset.mem_erase.mpr ⟨fun hEq ↦ hnot1 (hEq ▸ hz), Finset.mem_univ z⟩⟩
        have hle := (hg.one_le_sum hne).trans
          (Finset.sum_le_sum_of_subset_of_nonneg hsub fun z _ _ ↦ hg.nonneg z)
        have he1 := Finset.add_sum_erase Finset.univ g (Finset.mem_univ (i + s1))
        have he2 := Finset.add_sum_erase (Finset.univ.erase (i + s1)) g
          (Finset.mem_erase.mpr ⟨hs_ne.symm, Finset.mem_univ (i + s2)⟩)
        linarith
      have hsum_i := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ per_i i
      have hsh1 : ∑ i : Fin n, g (i + s1) = ∑ v : Fin n, g v :=
        Equiv.sum_comp (Equiv.addRight s1) g
      have hsh2 : ∑ i : Fin n, g (i + s2) = ∑ v : Fin n, g v :=
        Equiv.sum_comp (Equiv.addRight s2) g
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, hsh1, hsh2] at hsum_i
      have hn_pos : (0 : ℝ) < (n : ℝ) - 2 := by
        have : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 4 ≤ n)
        linarith
      rw [div_le_iff₀ hn_pos]
      linarith

/-- For $n \ge 3$, $\mathrm{edim}_f(C_n) = n / (n - 1)$ if $n$ is odd, and $n / (n - 2)$ if $n$ is
even. -/
theorem cycleGraph_fractionalEdgeMetricDim_eq {n : ℕ} (hn : 3 ≤ n) :
    (cycleGraph n).fractionalEdgeMetricDim =
      if Odd n then (n : ℝ) / ((n : ℝ) - 1) else (n : ℝ) / ((n : ℝ) - 2) := by
  classical
  have : NeZero n := ⟨by omega⟩
  obtain ⟨hconn, hdist⟩ := cycleGraph_connected_and_dist hn
  apply le_antisymm
  · by_cases hodd : Odd n
    · -- Odd n: every pair of distinct edges has |R_e{e₁, e₂}| ≥ n - 1!
      simp only [hodd, ↓reduceIte]
      obtain ⟨m, hm⟩ := hodd
      have hm1 : 1 ≤ m := by omega
      have card_re_ge : ∀ ⦃e₁ e₂ : (cycleGraph n).edgeSet⦄, e₁ ≠ e₂ →
          n - 1 ≤ ((cycleGraph n).edgeResolvingFinset e₁.1 e₂.1).card := by
        intro e₁ e₂ he_ne
        have canon_edge : ∀ e : (cycleGraph n).edgeSet, ∃ i : Fin n, e.1 = s(i, i + 1) := by
          rintro ⟨s, hs⟩
          induction s using Sym2.ind with
          | _ a b =>
            dsimp only
            rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hs with h | h
            · exact ⟨a, h ▸ rfl⟩
            · exact ⟨b, h ▸ Sym2.eq_swap⟩
        obtain ⟨i₁, hi₁⟩ := canon_edge e₁
        obtain ⟨i₂, hi₂⟩ := canon_edge e₂
        let d : Fin n := i₂ - i₁
        have hd0 : d ≠ 0 := fun h0 ↦ he_ne <| Subtype.ext <| by
          have hi : i₂ = i₁ := eq_of_sub_eq_zero h0
          rw [hi₁, hi₂, hi]
        have hd_pos : 1 ≤ d.val := Nat.pos_of_ne_zero fun h ↦ hd0 (Fin.ext h)
        let rot := cycleRot hn (-i₁)
        have hrot1 : e₁.1.map rot = s(0, 1) := by
          rw [hi₁, Sym2.map_mk]
          have h0 : rot i₁ = 0 := by simp [rot]
          have h1 : rot (i₁ + 1) = 1 := by simp [rot]
          rw [h0, h1]
        have hrot2 : e₂.1.map rot = s(d, d + 1) := by
          rw [hi₂, Sym2.map_mk]
          have h0 : rot i₂ = d := by simp [rot, d, sub_eq_add_neg]
          have h1 : rot (i₂ + 1) = d + 1 := by
            simp only [rot, cycleRot_apply, d]
            abel
          rw [h0, h1]
        have hcard_eq : ((cycleGraph n).edgeResolvingFinset e₁.1 e₂.1).card =
            ((cycleGraph n).edgeResolvingFinset s(0, 1) s(d, d + 1)).card := by
          have himg : (cycleGraph n).edgeResolvingFinset (e₁.1.map rot) (e₂.1.map rot) =
              ((cycleGraph n).edgeResolvingFinset e₁.1 e₂.1).image rot := by
            ext w
            simp only [mem_edgeResolvingFinset_iff, Finset.mem_image]
            refine ⟨fun hw ↦ ⟨rot.symm w, ?_, rot.apply_symm_apply w⟩, ?_⟩
            · simpa [mem_edgeResolvingSet_iff] using
                (rot.mem_edgeResolvingSet_iff e₁.1 e₂.1 (rot.symm w)).mp (by simpa using hw)
            · rintro ⟨z, hz, rfl⟩
              simpa [mem_edgeResolvingSet_iff] using
                (rot.mem_edgeResolvingSet_iff e₁.1 e₂.1 z).mpr hz
          rw [hrot1, hrot2] at himg
          rw [himg, Finset.card_image_of_injective _ rot.injective]
        rw [hcard_eq]
        let Bad : Finset (Fin n) := Finset.univ.filter fun z ↦
          (cycleGraph n).edgeDist z s(0, 1) = (cycleGraph n).edgeDist z s(d, d + 1)
        have hcompl : ((cycleGraph n).edgeResolvingFinset s(0, 1) s(d, d + 1))ᶜ = Bad := by
          ext z
          simp only [Finset.mem_compl, mem_edgeResolvingFinset_iff, ← mem_edgeResolvingSet_iff,
            hconn.mem_edgeResolvingSet_iff_dist, not_not, Bad, Finset.mem_filter,
            Finset.mem_univ, true_and]
        have htot := Finset.card_add_card_compl
          ((cycleGraph n).edgeResolvingFinset s(0, 1) s(d, d + 1))
        rw [hcompl, Fintype.card_fin] at htot
        -- Express edgeDist z s(0, 1) and edgeDist z s(d, d + 1) via z' = z - d:
        have eval_ed : ∀ (z a : Fin n),
            (cycleGraph n).edgeDist z s(a, a + 1) =
              if (z - a).val = 0 then 0 else min ((z - a).val - 1) (n - (z - a).val) := by
          intro z a
          simp only [SimpleGraph.edgeDist_mk, hdist]
          have h1 : a - z = 0 - (z - a) := by abel
          have h2 : a + 1 - z = 1 - (z - a) := by abel
          have h3 : z - (a + 1) = (z - a) - 1 := by abel
          rw [h1, h2, h3]
          let u := z - a
          change min (min (0 - u).val u.val) (min (1 - u).val (u - 1).val) =
            if u.val = 0 then 0 else min (u.val - 1) (n - u.val)
          rw [fin_sub_val 0 u, fin_sub_val 1 u, fin_sub_val u 1, Fin.val_zero,
            Fin.val_one' n, Nat.mod_eq_of_lt (by omega : 1 < n)]
          have := u.2
          split_ifs <;> omega
        have char_bad_ed : ∀ z ∈ Bad,
            2 * z.val + n = d.val + 1 ∨ 2 * z.val = d.val + 1 ∨
              2 * z.val = d.val + 1 + n := by
          intro z hz
          have e := (Finset.mem_filter.mp hz).2
          rw [show (s(0, 1) : Sym2 (Fin n)) = s(0, 0 + 1) by rw [zero_add]] at e
          rw [eval_ed z 0, eval_ed z d, sub_zero, fin_sub_val z d] at e
          have := z.2; have := d.2
          split_ifs at e <;> omega
        have hbad_le : Bad.card ≤ 1 := by
          refine Finset.card_le_one.mpr fun z₁ hz₁ z₂ hz₂ ↦ ?_
          have c1 := char_bad_ed z₁ hz₁
          have c2 := char_bad_ed z₂ hz₂
          have := z₁.2; have := z₂.2; have := d.2
          exact Fin.ext (by omega)
        generalize ((cycleGraph n).edgeResolvingFinset s(0, 1) s(d, d + 1)).card = rc at htot ⊢
        omega
      let h : Fin n → ℝ := fun _ ↦ 1 / ((n : ℝ) - 1)
      have hn_pos : (0 : ℝ) < (n : ℝ) - 1 := by
        have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith
      have hh_res : (cycleGraph n).IsEdgeResolvingFun h := by
        refine ⟨fun _ ↦ ⟨by positivity, ?_⟩, fun e₁ e₂ he ↦ ?_⟩
        · dsimp [h]
          have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          rw [div_le_iff₀ hn_pos]; linarith
        · have hc := card_re_ge he
          have hcR : (n : ℝ) - 1 ≤ (((cycleGraph n).edgeResolvingFinset e₁.1 e₂.1).card : ℝ) := by
            rw [← Nat.cast_one, ← Nat.cast_sub (by omega : 1 ≤ n)]
            exact_mod_cast hc
          simp only [h, Finset.sum_const, nsmul_eq_mul, mul_one_div]
          exact (div_self hn_pos.ne').symm.trans_le (div_le_div_of_nonneg_right hcR hn_pos.le)
      refine ((cycleGraph n).fractionalEdgeMetricDim_le_sum hh_res).trans_eq ?_
      simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    · -- Even n: C_n is bipartite, so edim_f(C_n) ≤ dim_f(C_n) = n / (n - 2)!
      have hev : Even n := Nat.not_odd_iff_even.mp hodd
      have hbip : (cycleGraph n).IsBipartite := by
        obtain ⟨m, hm⟩ := hev
        refine ⟨Coloring.mk (fun x : Fin n ↦ (⟨x.val % 2, Nat.mod_lt _ (by omega)⟩ : Fin 2)) ?_⟩
        intro x y hadj heq
        have hmod : x.val % 2 = y.val % 2 := congrArg Fin.val heq
        rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj with rfl | rfl
        · rw [fin_add_one_val hn x] at hmod; have := x.2; split_ifs at hmod <;> omega
        · rw [fin_add_one_val hn y] at hmod; have := y.2; split_ifs at hmod <;> omega
      exact (Connected.fractionalEdgeMetricDim_le_fractionalMetricDim_of_isBipartite hconn
        hbip).trans_eq (by simp only [cycleGraph_fractionalMetricDim_eq hn, hodd, ↓reduceIte])
  · -- Lower bound via adjacent edges e_i = s(i, i + 1) and e_{i+1} = s(i + 1, i + 2):
    refine (cycleGraph n).le_fractionalEdgeMetricDim_of_forall fun g hg ↦ ?_
    let edgeAt : Fin n → (cycleGraph n).edgeSet :=
      fun i ↦ ⟨s(i, i + 1), TauCeti.cycleGraph_adj_add_one hn i⟩
    have edge_ne : ∀ i : Fin n, edgeAt i ≠ edgeAt (i + 1) := fun i hEq ↦ by
      have hm : i ∈ (edgeAt (i + 1)).1 := by
        rw [← congrArg Subtype.val hEq]; exact Sym2.mem_mk_left _ _
      rcases Sym2.mem_iff.mp hm with h1 | h2
      · have h0 : (0 : Fin n) = 1 := by simpa using sub_eq_zero.mpr h1.symm
        have := congrArg Fin.val h0
        rw [Fin.val_zero, Fin.val_one' n, Nat.mod_eq_of_lt (by omega : 1 < n)] at this
        omega
      · have h0 : (0 : Fin n) = ⟨2, by omega⟩ := by
          have : i + 1 + 1 = i + ⟨2, by omega⟩ := by
            rw [add_assoc]; congr 1; ext
            simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < n),
              Nat.mod_eq_of_lt (by omega : 2 < n)]
          rw [this] at h2
          simpa using sub_eq_zero.mpr h2.symm
        have := congrArg Fin.val h0
        simp at this
    have miss_mid : ∀ i : Fin n,
        i + 1 ∉ (cycleGraph n).edgeResolvingFinset (edgeAt i).1 (edgeAt (i + 1)).1 := by
      intro i
      rw [mem_edgeResolvingFinset_iff, ← mem_edgeResolvingSet_iff,
        hconn.mem_edgeResolvingSet_iff_dist, not_not]
      dsimp only [edgeAt]
      simp [SimpleGraph.edgeDist_mk, SimpleGraph.dist_self]
    by_cases hodd : Odd n
    · simp only [hodd, ↓reduceIte]
      have per_i : ∀ i : Fin n, 1 ≤ (∑ v : Fin n, g v) - g (i + 1) := fun i ↦ by
        have hsub : (cycleGraph n).edgeResolvingFinset (edgeAt i).1 (edgeAt (i + 1)).1 ⊆
            Finset.univ.erase (i + 1) := fun z hz ↦
          Finset.mem_erase.mpr ⟨fun hEq ↦ miss_mid i (hEq ▸ hz), Finset.mem_univ z⟩
        have hle := (hg.one_le_sum (edge_ne i)).trans
          (Finset.sum_le_sum_of_subset_of_nonneg hsub fun z _ _ ↦ hg.nonneg z)
        have he1 := Finset.add_sum_erase Finset.univ g (Finset.mem_univ (i + 1))
        linarith
      have hsum_i := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ per_i i
      have hsh : ∑ i : Fin n, g (i + 1) = ∑ v : Fin n, g v :=
        Equiv.sum_comp (Equiv.addRight 1) g
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, hsh] at hsum_i
      have hn_pos : (0 : ℝ) < (n : ℝ) - 1 := by
        have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith
      rw [div_le_iff₀ hn_pos]
      linarith
    · simp only [hodd, ↓reduceIte]
      have hev : Even n := Nat.not_odd_iff_even.mp hodd
      obtain ⟨m, hm⟩ := hev
      have hm2 : 2 ≤ m := by omega
      let opp : Fin n := ⟨m + 1, by omega⟩
      have miss_opp : ∀ i : Fin n,
          i + opp ∉ (cycleGraph n).edgeResolvingFinset (edgeAt i).1 (edgeAt (i + 1)).1 := by
        intro i
        rw [mem_edgeResolvingFinset_iff, ← mem_edgeResolvingSet_iff,
          hconn.mem_edgeResolvingSet_iff_dist, not_not]
        dsimp only [edgeAt]
        have hd2 : i + 1 + 1 = i + ⟨2, by omega⟩ := by
          rw [add_assoc]; congr 1; ext
          simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < n),
            Nat.mod_eq_of_lt (by omega : 2 < n)]
        rw [hd2]
        simp only [SimpleGraph.edgeDist_mk, hdist]
        let d2 : Fin n := ⟨2, by omega⟩
        change min (min (i - (i + opp)).val ((i + opp) - i).val)
            (min (i + 1 - (i + opp)).val ((i + opp) - (i + 1)).val) =
          min (min (i + 1 - (i + opp)).val ((i + opp) - (i + 1)).val)
            (min (i + d2 - (i + opp)).val ((i + opp) - (i + d2)).val)
        rw [show i - (i + opp) = 0 - opp by abel, show (i + opp) - i = opp by abel,
          show i + 1 - (i + opp) = 1 - opp by abel, show (i + opp) - (i + 1) = opp - 1 by abel,
          show i + d2 - (i + opp) = d2 - opp by abel,
          show (i + opp) - (i + d2) = opp - d2 by abel,
          fin_sub_val 0 opp, fin_sub_val 1 opp, fin_sub_val opp 1,
          fin_sub_val d2 opp, fin_sub_val opp d2, Fin.val_zero,
          Fin.val_one' n, Nat.mod_eq_of_lt (by omega : 1 < n)]
        dsimp [opp, d2]
        split_ifs <;> omega
      have per_i : ∀ i : Fin n, 1 ≤ (∑ v : Fin n, g v) - g (i + 1) - g (i + opp) := fun i ↦ by
        have hs_ne : i + 1 ≠ i + opp := fun h ↦ by
          have h12 : (1 : Fin n) = opp := add_left_cancel h
          have := congrArg Fin.val h12
          change (1 : Fin n).val = m + 1 at this
          rw [Fin.val_one' n, Nat.mod_eq_of_lt (by omega : 1 < n)] at this
          omega
        have hsub : (cycleGraph n).edgeResolvingFinset (edgeAt i).1 (edgeAt (i + 1)).1 ⊆
            (Finset.univ.erase (i + 1)).erase (i + opp) := fun z hz ↦
          Finset.mem_erase.mpr ⟨fun hEq ↦ miss_opp i (hEq ▸ hz),
            Finset.mem_erase.mpr ⟨fun hEq ↦ miss_mid i (hEq ▸ hz), Finset.mem_univ z⟩⟩
        have hle := (hg.one_le_sum (edge_ne i)).trans
          (Finset.sum_le_sum_of_subset_of_nonneg hsub fun z _ _ ↦ hg.nonneg z)
        have he1 := Finset.add_sum_erase Finset.univ g (Finset.mem_univ (i + 1))
        have he2 := Finset.add_sum_erase (Finset.univ.erase (i + 1)) g
          (Finset.mem_erase.mpr ⟨hs_ne.symm, Finset.mem_univ (i + opp)⟩)
        linarith
      have hsum_i := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ per_i i
      have hsh1 : ∑ i : Fin n, g (i + 1) = ∑ v : Fin n, g v :=
        Equiv.sum_comp (Equiv.addRight 1) g
      have hsh2 : ∑ i : Fin n, g (i + opp) = ∑ v : Fin n, g v :=
        Equiv.sum_comp (Equiv.addRight opp) g
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, hsh1, hsh2] at hsum_i
      have hn_pos : (0 : ℝ) < (n : ℝ) - 2 := by
        have : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 4 ≤ n)
        linarith
      rw [div_le_iff₀ hn_pos]
      linarith

/-- On every cycle $C_n$ ($n \ge 3$), $\mathrm{edim}_f(C_n) = \dim_f(C_n)$. -/
theorem cycleGraph_fractionalEdgeMetricDim_eq_fractionalMetricDim {n : ℕ} (hn : 3 ≤ n) :
    (cycleGraph n).fractionalEdgeMetricDim = (cycleGraph n).fractionalMetricDim :=
  (cycleGraph_fractionalEdgeMetricDim_eq hn).trans (cycleGraph_fractionalMetricDim_eq hn).symm

end Cycles

/-! ### 2. The Petersen Graph $\mathcal{P}$ -/

section Petersen

private def petersenRot (k : Fin 5) : petersenGraph ≃g petersenGraph where
  toEquiv := (Equiv.addRight k).prodCongr (Equiv.refl Bool)
  map_rel_iff' {x y} := by
    rcases x with ⟨i, b₁⟩
    rcases y with ⟨j, b₂⟩
    cases b₁ <;> cases b₂
    · simp only [petersenGraph_adj, Equiv.prodCongr_apply, Equiv.coe_addRight]
      constructor <;> rintro (h | h)
      · left
        exact add_right_cancel (by simpa [add_assoc, add_comm 1 k] using h : j + k = i + 1 + k)
      · right
        exact add_right_cancel (by simpa [add_assoc, add_comm 1 k] using h : i + k = j + 1 + k)
      · left; dsimp; rw [h]; abel
      · right; dsimp; rw [h]; abel
    · simp [petersenGraph_adj]
    · simp [petersenGraph_adj]
    · simp only [petersenGraph_adj, Equiv.prodCongr_apply, Equiv.coe_addRight]
      constructor <;> rintro (h | h)
      · left
        exact add_right_cancel (by simpa [add_assoc, add_comm 2 k] using h : j + k = i + 2 + k)
      · right
        exact add_right_cancel (by simpa [add_assoc, add_comm 2 k] using h : i + k = j + 2 + k)
      · left; dsimp; rw [h]; abel
      · right; dsimp; rw [h]; abel

private def petersenDist (x y : Fin 5 × Bool) : ℕ :=
  if x = y then 0 else if petersenGraph.Adj x y then 1 else 2

private lemma petersenGraph_connected_and_dist :
    petersenGraph.Connected ∧ ∀ x y : Fin 5 × Bool, petersenGraph.dist x y = petersenDist x y := by
  have diam2_zero : ∀ (b : Bool) (v : Fin 5 × Bool), (0, b) ≠ v → ¬ petersenGraph.Adj (0, b) v →
      ∃ w : Fin 5 × Bool, petersenGraph.Adj (0, b) w ∧ petersenGraph.Adj w v := by
    decide
  refine connected_and_dist_eq_of_step petersenGraph petersenDist
    (fun v ↦ by simp [petersenDist]) ?_ ?_
  · intro u v huv
    by_cases hadj : petersenGraph.Adj u v
    · exact ⟨v, hadj, by simp only [petersenDist, huv, hadj, ↓reduceIte]⟩
    · let rot := petersenRot (-u.1)
      have hru : rot u = (0, u.2) := Prod.ext (by change u.1 + (-u.1) = 0; abel) rfl
      have hne' : (0, u.2) ≠ rot v := hru ▸ rot.injective.ne huv
      have hadj' : ¬ petersenGraph.Adj (0, u.2) (rot v) := fun h ↦
        hadj (rot.map_adj_iff.mp (hru.symm ▸ h))
      obtain ⟨w', hw1, hw2⟩ := diam2_zero u.2 (rot v) hne' hadj'
      refine ⟨rot.symm w', ?_, ?_⟩
      · have hw1' : petersenGraph.Adj (rot u) w' := hru.symm ▸ hw1
        exact (rot.map_adj_iff (v := u) (w := rot.symm w')).mp
          (by simpa [rot.apply_symm_apply] using hw1')
      · have hwv : petersenGraph.Adj (rot.symm w') v :=
          (rot.map_adj_iff (v := rot.symm w') (w := v)).mp
            (by simpa [rot.apply_symm_apply] using hw2)
        have hne_wv : rot.symm w' ≠ v := hwv.ne
        simp only [petersenDist, huv, hadj, hne_wv, hwv, ↓reduceIte]
  · intro u w v hadj
    dsimp only [petersenDist]
    by_cases huv : u = v
    · simp only [huv, ↓reduceIte, zero_le]
    · by_cases hauv : petersenGraph.Adj u v
      · simp only [huv, hauv, ↓reduceIte]
        split_ifs <;> omega
      · by_cases hwv : w = v
        · subst hwv; exact (hauv hadj).elim
        · simp only [huv, hauv, hwv, ↓reduceIte]
          split_ifs <;> omega

/-- For the Petersen graph $\mathcal{P}$, $\dim_f(\mathcal{P}) = 5 / 3$. -/
theorem petersenGraph_fractionalMetricDim_eq :
    petersenGraph.fractionalMetricDim = 5 / 3 := by
  classical
  obtain ⟨hconn, hdist⟩ := petersenGraph_connected_and_dist
  have rv_card_zero : ∀ (b : Bool) (y : Fin 5 × Bool), (0, b) ≠ y →
      (Finset.univ.filter fun z : Fin 5 × Bool ↦
        petersenDist z (0, b) ≠ petersenDist z y).card = 6 := by
    decide
  have rv_card : ∀ {x y : Fin 5 × Bool}, x ≠ y →
      (petersenGraph.vertexResolvingFinset x y).card = 6 := by
    intro x y hxy
    let rot := petersenRot (-x.1)
    have hrx : rot x = (0, x.2) := Prod.ext (by change x.1 + (-x.1) = 0; abel) rfl
    have himg : petersenGraph.vertexResolvingFinset (rot x) (rot y) =
        (petersenGraph.vertexResolvingFinset x y).image rot := by
      ext w
      simp only [mem_vertexResolvingFinset_iff, Finset.mem_image]
      refine ⟨fun hw ↦ ⟨rot.symm w, ?_, rot.apply_symm_apply w⟩, ?_⟩
      · simpa [mem_vertexResolvingSet_iff] using
          (rot.mem_vertexResolvingSet_iff x y (rot.symm w)).mp (by simpa using hw)
      · rintro ⟨z, hz, rfl⟩
        simpa [mem_vertexResolvingSet_iff] using (rot.mem_vertexResolvingSet_iff x y z).mpr hz
    have hcard_eq : (petersenGraph.vertexResolvingFinset x y).card =
        (petersenGraph.vertexResolvingFinset (0, x.2) (rot y)).card := by
      rw [← Finset.card_image_of_injective _ rot.injective, ← himg, hrx]
    have hfilt : petersenGraph.vertexResolvingFinset (0, x.2) (rot y) =
        Finset.univ.filter fun z ↦ petersenDist z (0, x.2) ≠ petersenDist z (rot y) := by
      ext z
      simp [mem_vertexResolvingFinset_iff, ← mem_vertexResolvingSet_iff,
        hconn.mem_vertexResolvingSet_iff_dist, hdist]
    rw [hcard_eq, hfilt]
    exact rv_card_zero x.2 (rot y) (hrx ▸ rot.injective.ne hxy)
  apply le_antisymm
  · let h : Fin 5 × Bool → ℝ := fun _ ↦ 1 / 6
    have hh : petersenGraph.IsResolvingFun h :=
      ⟨fun _ ↦ ⟨by norm_num, by norm_num⟩, fun x y hxy ↦ by
        simp [h, rv_card hxy]⟩
    refine (petersenGraph.fractionalMetricDim_le_sum hh).trans_eq ?_
    simp [h]
    norm_num
  · refine petersenGraph.le_fractionalMetricDim_of_forall fun g hg ↦ ?_
    let Pairs : Finset ((Fin 5 × Bool) × (Fin 5 × Bool)) :=
      Finset.univ.filter fun p ↦ p.1 ≠ p.2
    have hPairs_card : Pairs.card = 90 := by decide
    have per_z_zero : ∀ b : Bool,
        (Pairs.filter fun p ↦ petersenDist (0, b) p.1 ≠ petersenDist (0, b) p.2).card = 54 := by
      decide
    have per_z : ∀ z : Fin 5 × Bool,
        (Pairs.filter fun p ↦ z ∈ petersenGraph.vertexResolvingFinset p.1 p.2).card = 54 := by
      intro z
      let rot := petersenRot (-z.1)
      have hrz : rot z = (0, z.2) := Prod.ext (by change z.1 + (-z.1) = 0; abel) rfl
      let fPair : (Fin 5 × Bool) × (Fin 5 × Bool) ≃ (Fin 5 × Bool) × (Fin 5 × Bool) :=
        rot.toEquiv.prodCongr rot.toEquiv
      have hbij : (Pairs.filter fun p ↦ z ∈ petersenGraph.vertexResolvingFinset p.1 p.2).card =
          (Pairs.filter fun p ↦
            petersenDist (0, z.2) p.1 ≠ petersenDist (0, z.2) p.2).card := by
        refine Finset.card_bij (fun p _ ↦ fPair p) ?_ ?_ ?_
        · intro p hp
          simp only [Finset.mem_filter, Pairs, Finset.mem_univ, true_and,
            mem_vertexResolvingFinset_iff, ← mem_vertexResolvingSet_iff,
            hconn.mem_vertexResolvingSet_iff_dist] at hp ⊢
          refine ⟨rot.injective.ne hp.1, ?_⟩
          have hd1 : petersenGraph.dist (rot z) (rot p.1) = petersenGraph.dist z p.1 :=
            rot.dist_eq z p.1
          have hd2 : petersenGraph.dist (rot z) (rot p.2) = petersenGraph.dist z p.2 :=
            rot.dist_eq z p.2
          rw [hrz, hdist] at hd1 hd2
          exact fun hEq ↦ hp.2 (hd1.symm.trans (hEq.trans hd2))
        · intro p₁ _ p₂ _ hEq; exact fPair.injective hEq
        · intro q hq
          refine ⟨fPair.symm q, ?_, fPair.apply_symm_apply q⟩
          simp only [Finset.mem_filter, Pairs, Finset.mem_univ, true_and,
            mem_vertexResolvingFinset_iff, ← mem_vertexResolvingSet_iff,
            hconn.mem_vertexResolvingSet_iff_dist] at hq ⊢
          refine ⟨rot.symm.injective.ne hq.1, ?_⟩
          have hd1 : petersenGraph.dist (rot z) q.1 = petersenGraph.dist z (rot.symm q.1) := by
            have h := rot.dist_eq z (rot.symm q.1)
            rwa [rot.apply_symm_apply] at h
          have hd2 : petersenGraph.dist (rot z) q.2 = petersenGraph.dist z (rot.symm q.2) := by
            have h := rot.dist_eq z (rot.symm q.2)
            rwa [rot.apply_symm_apply] at h
          rw [hrz, hdist] at hd1 hd2
          change petersenGraph.dist z (rot.symm q.1) ≠ petersenGraph.dist z (rot.symm q.2)
          exact fun hEq ↦ hq.2 (hd1.trans (hEq.trans hd2.symm))
      exact hbij.trans (per_z_zero z.2)
    have hsum_pairs : (90 : ℝ) ≤
        ∑ p ∈ Pairs, ∑ z ∈ petersenGraph.vertexResolvingFinset p.1 p.2, g z := by
      have hle := Finset.sum_le_sum fun p (hp : p ∈ Pairs) ↦
        hg.one_le_sum (Finset.mem_filter.mp hp).2
      simpa [hPairs_card] using hle
    have hswap : (∑ p ∈ Pairs, ∑ z ∈ petersenGraph.vertexResolvingFinset p.1 p.2, g z) =
        54 * ∑ z : Fin 5 × Bool, g z := by
      calc (∑ p ∈ Pairs, ∑ z ∈ petersenGraph.vertexResolvingFinset p.1 p.2, g z)
          = ∑ p ∈ Pairs, ∑ z : Fin 5 × Bool,
              if z ∈ petersenGraph.vertexResolvingFinset p.1 p.2 then g z else 0 := by
              refine Finset.sum_congr rfl fun p _ ↦ ?_
              rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.filter_mem_eq_inter,
                Finset.univ_inter]
        _ = ∑ z : Fin 5 × Bool, ∑ p ∈ Pairs,
              if z ∈ petersenGraph.vertexResolvingFinset p.1 p.2 then g z else 0 := Finset.sum_comm
        _ = ∑ z : Fin 5 × Bool, (54 : ℝ) * g z := by
              refine Finset.sum_congr rfl fun z _ ↦ ?_
              rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
                per_z z, nsmul_eq_mul]
              norm_num
        _ = 54 * ∑ z : Fin 5 × Bool, g z := (Finset.mul_sum _ _ _).symm
    linarith

/-- For the Petersen graph $\mathcal{P}$, $\mathrm{edim}_f(\mathcal{P}) = 5 / 2$. -/
theorem petersenGraph_fractionalEdgeMetricDim_eq :
    petersenGraph.fractionalEdgeMetricDim = 5 / 2 := by
  classical
  obtain ⟨hconn, hdist⟩ := petersenGraph_connected_and_dist
  apply le_antisymm
  · -- Upper bound: constant 1/4 is an edge resolving function since |R_e{e₁, e₂}| ≥ 4!
    let base1 : Fin 3 → Fin 5 × Bool
      | 0 => (0, false)
      | 1 => (0, false)
      | 2 => (0, true)
    let base2 : Fin 3 → Fin 5 × Bool
      | 0 => (1, false)
      | 1 => (0, true)
      | 2 => (2, true)
    have base_check : ∀ c : Fin 3, ∀ p : (Fin 5 × Bool) × (Fin 5 × Bool),
        petersenGraph.Adj p.1 p.2 → s(p.1, p.2) ≠ s(base1 c, base2 c) →
        4 ≤ (Finset.univ.filter fun z : Fin 5 × Bool ↦
          min (petersenDist z (base1 c)) (petersenDist z (base2 c)) ≠
          min (petersenDist z p.1) (petersenDist z p.2)).card := by
      intro c
      fin_cases c <;> decide
    have re_card_ge : ∀ ⦃e₁ e₂ : petersenGraph.edgeSet⦄, e₁ ≠ e₂ →
        4 ≤ (petersenGraph.edgeResolvingFinset e₁.1 e₂.1).card := by
      intro e₁ e₂ he_ne
      have canon_rot : ∃ (k : Fin 5) (c : Fin 3),
          e₁.1.map (petersenRot k) = s(base1 c, base2 c) := by
        rcases e₁ with ⟨s₁, hs₁⟩
        induction s₁ using Sym2.ind with
        | _ u v =>
          dsimp only
          rcases u with ⟨i, b₁⟩
          rcases v with ⟨j, b₂⟩
          cases b₁ <;> cases b₂
          · change j = i + 1 ∨ i = j + 1 at hs₁
            rcases hs₁ with h | h
            · refine ⟨-i, 0, ?_⟩
              rw [h]
              simp [Sym2.map_mk, petersenRot, base1, base2, show i + 1 + -i = 1 by abel]
            · refine ⟨-j, 0, ?_⟩
              rw [h, Sym2.eq_swap]
              simp [Sym2.map_mk, petersenRot, base1, base2, show j + 1 + -j = 1 by abel]
          · change i = j at hs₁
            refine ⟨-i, 1, ?_⟩
            rw [← hs₁]
            simp [Sym2.map_mk, petersenRot, base1, base2]
          · change i = j at hs₁
            refine ⟨-i, 1, ?_⟩
            rw [← hs₁, Sym2.eq_swap]
            simp [Sym2.map_mk, petersenRot, base1, base2]
          · change j = i + 2 ∨ i = j + 2 at hs₁
            rcases hs₁ with h | h
            · refine ⟨-i, 2, ?_⟩
              rw [h]
              simp [Sym2.map_mk, petersenRot, base1, base2, show i + 2 + -i = 2 by abel]
            · refine ⟨-j, 2, ?_⟩
              rw [h, Sym2.eq_swap]
              simp [Sym2.map_mk, petersenRot, base1, base2, show j + 2 + -j = 2 by abel]
      obtain ⟨k, c, hrot1⟩ := canon_rot
      let rot := petersenRot k
      have hcard_eq : (petersenGraph.edgeResolvingFinset e₁.1 e₂.1).card =
          (petersenGraph.edgeResolvingFinset (s(base1 c, base2 c)) (e₂.1.map rot)).card := by
        have himg : petersenGraph.edgeResolvingFinset (e₁.1.map rot) (e₂.1.map rot) =
            (petersenGraph.edgeResolvingFinset e₁.1 e₂.1).image rot := by
          ext w
          simp only [mem_edgeResolvingFinset_iff, Finset.mem_image]
          refine ⟨fun hw ↦ ⟨rot.symm w, ?_, rot.apply_symm_apply w⟩, ?_⟩
          · simpa [mem_edgeResolvingSet_iff] using
              (rot.mem_edgeResolvingSet_iff e₁.1 e₂.1 (rot.symm w)).mp (by simpa using hw)
          · rintro ⟨z, hz, rfl⟩
            simpa [mem_edgeResolvingSet_iff] using
              (rot.mem_edgeResolvingSet_iff e₁.1 e₂.1 z).mpr hz
        rw [hrot1] at himg
        rw [himg, Finset.card_image_of_injective _ rot.injective]
      rw [hcard_eq]
      rcases e₂ with ⟨s₂, hs₂⟩
      induction s₂ using Sym2.ind with
      | _ u₂ v₂ =>
        dsimp only
        rw [Sym2.map_mk]
        have hadj2 : petersenGraph.Adj (rot u₂) (rot v₂) := rot.map_adj_iff.mpr hs₂
        have hne2 : s(rot u₂, rot v₂) ≠ s(base1 c, base2 c) := fun hEq ↦ he_ne <| Subtype.ext <| by
          have hm : (s(u₂, v₂) : Sym2 _).map rot = e₁.1.map rot := by
            simpa [Sym2.map_mk] using hEq.trans hrot1.symm
          exact (Sym2.map.injective rot.injective hm).symm
        have hfilt : petersenGraph.edgeResolvingFinset (s(base1 c, base2 c)) s(rot u₂, rot v₂) =
            Finset.univ.filter fun z ↦
              min (petersenDist z (base1 c)) (petersenDist z (base2 c)) ≠
              min (petersenDist z (rot u₂)) (petersenDist z (rot v₂)) := by
          ext z
          rw [mem_edgeResolvingFinset_iff, ← mem_edgeResolvingSet_iff,
            hconn.mem_edgeResolvingSet_iff_dist]
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, SimpleGraph.edgeDist_mk, hdist]
        rw [hfilt]
        exact base_check c (rot u₂, rot v₂) hadj2 hne2
    let h : Fin 5 × Bool → ℝ := fun _ ↦ 1 / 4
    have hh_res : petersenGraph.IsEdgeResolvingFun h :=
      ⟨fun _ ↦ ⟨by norm_num, by norm_num⟩, fun e₁ e₂ he ↦ by
        have hc : (4 : ℝ) ≤ ((petersenGraph.edgeResolvingFinset e₁.1 e₂.1).card : ℝ) := by
          exact_mod_cast re_card_ge he
        simp only [h, Finset.sum_const, nsmul_eq_mul]
        linarith⟩
    refine (petersenGraph.fractionalEdgeMetricDim_le_sum hh_res).trans_eq ?_
    simp [h]
    norm_num
  · -- Lower bound via R_e{u_i u_{i+1}, w_{i+2} w_{i+4}} = {u_i, u_{i+1}, w_{i+2}, w_{i+4}}:
    refine petersenGraph.le_fractionalEdgeMetricDim_of_forall fun g hg ↦ ?_
    have re_base : (Finset.univ.filter fun z : Fin 5 × Bool ↦
        min (petersenDist z (0, false)) (petersenDist z (1, false)) ≠
        min (petersenDist z (2, true)) (petersenDist z (4, true))) =
        ({(0, false), (1, false), (2, true), (4, true)} : Finset (Fin 5 × Bool)) := by
      decide
    have per_i : ∀ i : Fin 5,
        1 ≤ g (i, false) + g (i + 1, false) + g (i + 2, true) + g (i + 4, true) := fun i ↦ by
      let e₁ : petersenGraph.edgeSet :=
        ⟨s((i, false), (i + 1, false)), Or.inl rfl⟩
      let e₂ : petersenGraph.edgeSet :=
        ⟨s((i + 2, true), (i + 4, true)), Or.inl (by rw [add_assoc]; rfl)⟩
      have he_ne : e₁ ≠ e₂ := fun hEq ↦ by
        have hm : (i, false) ∈ e₂.1 := by
          rw [← congrArg Subtype.val hEq]; exact Sym2.mem_mk_left _ _
        rcases Sym2.mem_iff.mp hm with h | h <;> simp at h
      have hset : petersenGraph.edgeResolvingFinset e₁.1 e₂.1 =
          ({(i, false), (i + 1, false), (i + 2, true), (i + 4, true)} : Finset _) := by
        ext z
        rw [mem_edgeResolvingFinset_iff, ← mem_edgeResolvingSet_iff,
          hconn.mem_edgeResolvingSet_iff_dist]
        dsimp only [e₁, e₂]
        simp only [SimpleGraph.edgeDist_mk]
        let rot := petersenRot (-i)
        have hd : ∀ a : Fin 5 × Bool, petersenGraph.dist z a = petersenDist (rot z) (rot a) :=
          fun a ↦ (rot.dist_eq z a).symm.trans (hdist (rot z) (rot a))
        rw [hd, hd, hd, hd]
        have hr0 : rot (i, false) = (0, false) := Prod.ext (by change i + -i = 0; abel) rfl
        have hr1 : rot (i + 1, false) = (1, false) := Prod.ext (by change i + 1 + -i = 1; abel) rfl
        have hr2 : rot (i + 2, true) = (2, true) := Prod.ext (by change i + 2 + -i = 2; abel) rfl
        have hr4 : rot (i + 4, true) = (4, true) := Prod.ext (by change i + 4 + -i = 4; abel) rfl
        rw [hr0, hr1, hr2, hr4]
        have hmem_iff := Finset.ext_iff.mp re_base (rot z)
        rw [Finset.mem_filter, and_iff_right (Finset.mem_univ _)] at hmem_iff
        rw [hmem_iff]
        simp only [Finset.mem_insert, Finset.mem_singleton, ← hr0, ← hr1, ← hr2, ← hr4,
          rot.injective.eq_iff]
      have h1 := hg.one_le_sum he_ne
      rw [hset] at h1
      have h01 : (i, false) ≠ (i + 1, false) := fun h ↦ by
        have h' : (0 : Fin 5) = 1 := by simpa using sub_eq_zero.mpr (Prod.mk.inj h).1.symm
        revert h'; decide
      rw [Finset.sum_insert (by simp [h01]),
        Finset.sum_insert (by simp),
        Finset.sum_pair (by simp)] at h1
      linarith
    have hsum5 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ per_i i
    have sh1 : ∑ i : Fin 5, g (i + 1, false) = ∑ i : Fin 5, g (i, false) :=
      Equiv.sum_comp (Equiv.addRight 1) (fun i ↦ g (i, false))
    have sh2 : ∑ i : Fin 5, g (i + 2, true) = ∑ i : Fin 5, g (i, true) :=
      Equiv.sum_comp (Equiv.addRight 2) (fun i ↦ g (i, true))
    have sh4 : ∑ i : Fin 5, g (i + 4, true) = ∑ i : Fin 5, g (i, true) :=
      Equiv.sum_comp (Equiv.addRight 4) (fun i ↦ g (i, true))
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_ofNat, mul_one, sh1, sh2, sh4] at hsum5
    have htot : ∑ v : Fin 5 × Bool, g v =
        (∑ i : Fin 5, g (i, false)) + ∑ i : Fin 5, g (i, true) := by
      rw [Fintype.sum_prod_type_right]
      simp [add_comm]
    linarith

/-- For the Petersen graph $\mathcal{P}$, $\dim_f(\mathcal{P}) < \mathrm{edim}_f(\mathcal{P})$. -/
theorem petersenGraph_dim_frac_lt_edim_frac :
    petersenGraph.fractionalMetricDim < petersenGraph.fractionalEdgeMetricDim := by
  rw [petersenGraph_fractionalMetricDim_eq, petersenGraph_fractionalEdgeMetricDim_eq]
  norm_num

end Petersen

end Papers.arxiv_2103_07375

end
