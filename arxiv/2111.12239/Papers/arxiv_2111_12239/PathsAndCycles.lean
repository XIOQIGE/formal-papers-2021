module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jose Mari E. Ortega, Rolito G. Eballe,
   "Harmonic Centrality in Some Graph Families", arXiv:2111.12239 (v2),
   https://arxiv.org/abs/2111.12239, DOI: https://doi.org/10.5281/zenodo.6396942. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_12239.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Nat.Dist
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Harmonic Centrality of Paths, Cycles, Fans, and Wheels

This file derives exact unnormalized and normalized vertex harmonic centrality formulas for path
graphs $P_m$, cycle graphs $C_m$ (split by parity of $m$), fan graphs $F_m$, and wheel graphs $W_m$
under standard Lean axioms, providing both canonical `Fin m` / `Option (Fin m)` formulations and
explicit integer-indexed $u_0, u_1, \dots, u_m$ bridges matching the source paper's vertex
labelings.

## Main declarations

- **Path graph $P_m$**: `rawHarmonic_pathGraph`, `rawHarmonic_pathGraph_zero`,
  `rawHarmonic_pathGraph_last`, `harmonicCentrality_pathGraph`,
  `harmonicCentrality_pathGraph_closed`, `harmonicCentrality_pathGraph_oneIndexed`,
  `harmonicCentrality_pathGraph_three_witness`.
- **Cycle graph $C_m$**: `rawHarmonic_cycleGraph_odd`, `rawHarmonic_cycleGraph_even`,
  `harmonicCentrality_cycleGraph_two_le`, `harmonicCentrality_cycleGraph`,
  `harmonicCentrality_cycleGraph_oneIndexed`.
- **Fan graph $F_m$**: `rawHarmonic_fanGraph_hub`, `rawHarmonic_fanGraph_end`,
  `rawHarmonic_fanGraph_interior`, `harmonicCentrality_fanGraph_hub`,
  `harmonicCentrality_fanGraph_end`, `harmonicCentrality_fanGraph_interior`,
  `harmonicCentrality_fanGraph`, `harmonicCentrality_fanGraph_indexed`,
  `harmonicCentrality_fanGraph_one_some_zero`.
- **Wheel graph $W_m$**: `rawHarmonic_wheelGraph_hub`, `rawHarmonic_wheelGraph_rim`,
  `harmonicCentrality_wheelGraph_hub`, `harmonicCentrality_wheelGraph_rim`,
  `harmonicCentrality_wheelGraph`, `harmonicCentrality_wheelGraph_three_le`,
  `harmonicCentrality_wheelGraph_indexed`, `harmonicCentrality_wheelGraph_two_some_zero`.

## Source correspondence

- Theorem 3.4: `rawHarmonic_pathGraph`, `harmonicCentrality_pathGraph`, and
  `harmonicCentrality_pathGraph_oneIndexed`. In the concluding proof displays of Theorem 3.4 in
  `1_AAMS_Harm.tex`, $H_{i-1} + H_{m-1}$ and $\frac{H_m}{m-1}$ appear as typographical slips for
  $H_{i-1} + H_{m-i}$ and $\frac{H_{m-1}}{m-1}$; `harmonicCentrality_pathGraph_three_witness`
  verifies the theorem statement on $P_3$.
- Theorem 3.5: `rawHarmonic_cycleGraph_odd`, `rawHarmonic_cycleGraph_even`,
  `harmonicCentrality_cycleGraph`, and `harmonicCentrality_cycleGraph_oneIndexed`.
- Theorem 3.6: `rawHarmonic_fanGraph_hub`, `rawHarmonic_fanGraph_end`,
  `rawHarmonic_fanGraph_interior`, `harmonicCentrality_fanGraph_hub`,
  `harmonicCentrality_fanGraph_end`, `harmonicCentrality_fanGraph_interior`,
  `harmonicCentrality_fanGraph`, and `harmonicCentrality_fanGraph_indexed`.
- Theorem 3.7: `rawHarmonic_wheelGraph_hub`, `rawHarmonic_wheelGraph_rim`,
  `harmonicCentrality_wheelGraph_hub`, `harmonicCentrality_wheelGraph_rim`,
  `harmonicCentrality_wheelGraph`, and `harmonicCentrality_wheelGraph_indexed`.
-/

public section

namespace Papers.arxiv_2111_12239

open SimpleGraph

/-! ### Path Graph $P_m$ -/

private theorem natDist_eq_sub_of_le {a b : ℕ} (h : a ≤ b) : Nat.dist a b = b - a := by
  rw [Nat.dist_comm, Nat.dist_eq_sub_of_le_right h]

/-- Unnormalized harmonic centrality on `pathGraph m`: for any vertex `u : Fin m` (corresponding
to $u_i$ with $i = u + 1$), $\mathcal{R}_{P_m}(u) = H_u + H_{m - 1 - u}$. -/
theorem rawHarmonic_pathGraph {m : ℕ} (u : Fin m) :
    (pathGraph m).rawHarmonic u = harmonicReal u.val + harmonicReal (m - 1 - u.val) := by
  rw [rawHarmonic_eq_sum_inv_dist]
  simp_rw [dist_pathGraph_eq_natDist]
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ ((Nat.dist j u.val : ℝ))⁻¹) m]
  have hrange : Finset.range m = Finset.range ((u.val + 1) + (m - 1 - u.val)) :=
    congrArg Finset.range (by omega)
  rw [hrange, Finset.sum_range_add, Finset.sum_range_succ, Nat.dist_self, Nat.cast_zero,
    inv_zero, add_zero]
  have hleft :
      ∑ j ∈ Finset.range u.val, ((Nat.dist j u.val : ℝ))⁻¹ = harmonicReal u.val := by
    have hcongr :
        ∑ j ∈ Finset.range u.val, ((Nat.dist j u.val : ℝ))⁻¹ =
          ∑ j ∈ Finset.range u.val, (((u.val - 1 - j) + 1 : ℕ) : ℝ)⁻¹ := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_lt : j < u.val := Finset.mem_range.mp hj
      have hd : Nat.dist j u.val = (u.val - 1 - j) + 1 := by
        rw [natDist_eq_sub_of_le hj_lt.le]
        omega
      rw [hd]
    rw [hcongr, Finset.sum_range_reflect (fun k ↦ ((k + 1 : ℕ) : ℝ)⁻¹) u.val,
      ← harmonicReal_eq_sum_range]
  have hright :
      ∑ k ∈ Finset.range (m - 1 - u.val), ((Nat.dist (u.val + 1 + k) u.val : ℝ))⁻¹ =
        harmonicReal (m - 1 - u.val) := by
    have hcongr :
        ∑ k ∈ Finset.range (m - 1 - u.val), ((Nat.dist (u.val + 1 + k) u.val : ℝ))⁻¹ =
          ∑ k ∈ Finset.range (m - 1 - u.val), ((k + 1 : ℕ) : ℝ)⁻¹ := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hd : Nat.dist (u.val + 1 + k) u.val = k + 1 := by
        rw [Nat.dist_eq_sub_of_le_right (by omega)]
        omega
      rw [hd]
    rw [hcongr, ← harmonicReal_eq_sum_range]
  rw [hleft, hright]

/-- Unnormalized harmonic centrality at the left endpoint $u_1$ of $P_m$ ($1 \le m$). -/
theorem rawHarmonic_pathGraph_zero {m : ℕ} (hm : 1 ≤ m) :
    (pathGraph m).rawHarmonic ⟨0, hm⟩ = harmonicReal (m - 1) := by
  simp [rawHarmonic_pathGraph]

/-- Unnormalized harmonic centrality at the right endpoint $u_m$ of $P_m$ ($1 \le m$). -/
theorem rawHarmonic_pathGraph_last {m : ℕ} (hm : 1 ≤ m) :
    (pathGraph m).rawHarmonic ⟨m - 1, by omega⟩ = harmonicReal (m - 1) := by
  rw [rawHarmonic_pathGraph]
  simp

/-- Closed-form normalized harmonic centrality on `pathGraph m`. -/
theorem harmonicCentrality_pathGraph_closed {m : ℕ} (u : Fin m) :
    (pathGraph m).harmonicCentrality u =
      (harmonicReal u.val + harmonicReal (m - 1 - u.val)) / ((m : ℝ) - 1) := by
  rw [harmonicCentrality_eq_rawHarmonic_div, rawHarmonic_pathGraph, Fintype.card_fin]

/-- Piecewise normalized harmonic centrality on `pathGraph m` ($2 \le m$), distinguishing the
endpoints `u = 0` and `u = m - 1` from interior vertices. -/
theorem harmonicCentrality_pathGraph {m : ℕ} (hm : 2 ≤ m) (u : Fin m) :
    (pathGraph m).harmonicCentrality u =
      if u.val = 0 ∨ u.val = m - 1 then
        harmonicReal (m - 1) / ((m : ℝ) - 1)
      else
        (harmonicReal u.val + harmonicReal (m - 1 - u.val)) / ((m : ℝ) - 1) := by
  have hm1 : 1 ≤ m := Nat.one_le_of_lt hm
  split_ifs with h
  · rcases h with h0 | hlast
    · have hu : u = ⟨0, hm1⟩ := Fin.ext h0
      rw [hu, harmonicCentrality_eq_rawHarmonic_div, rawHarmonic_pathGraph_zero hm1,
        Fintype.card_fin]
    · have hu : u = ⟨m - 1, by omega⟩ := Fin.ext hlast
      rw [hu, harmonicCentrality_eq_rawHarmonic_div, rawHarmonic_pathGraph_last hm1,
        Fintype.card_fin]
  · exact harmonicCentrality_pathGraph_closed u

/-- $1$-indexed normalized harmonic centrality of vertex $u_i$ ($1 \le i \le m$) in $P_m$
($2 \le m$). -/
theorem harmonicCentrality_pathGraph_oneIndexed {m i : ℕ} (hm : 2 ≤ m) (hi₁ : 1 ≤ i)
    (hi₂ : i ≤ m) :
    (pathGraph m).harmonicCentrality ⟨i - 1, by omega⟩ =
      if i = 1 ∨ i = m then
        harmonicReal (m - 1) / ((m : ℝ) - 1)
      else
        (harmonicReal (i - 1) + harmonicReal (m - i)) / ((m : ℝ) - 1) := by
  rw [harmonicCentrality_pathGraph hm ⟨i - 1, by omega⟩]
  have hcond : (i - 1 = 0 ∨ i - 1 = m - 1) ↔ (i = 1 ∨ i = m) := by omega
  have hsub : m - 1 - (i - 1) = m - i := by omega
  simp only [hcond, hsub]

/-- Concrete check on $P_3$ showing $\mathcal{H}_{P_3}(u_1) = 3 / 4 \neq H_3 / 2 = 11 / 12$ and
$\mathcal{R}_{P_3}(u_2) = 2 \neq H_1 + H_2 = 5 / 2$. -/
theorem harmonicCentrality_pathGraph_three_witness :
    (pathGraph 3).harmonicCentrality 0 = 3 / 4 ∧
      harmonicReal 3 / ((3 : ℝ) - 1) = 11 / 12 ∧
      (pathGraph 3).harmonicCentrality 0 ≠ harmonicReal 3 / ((3 : ℝ) - 1) ∧
      (pathGraph 3).rawHarmonic 1 = 2 ∧
      (pathGraph 3).rawHarmonic 1 ≠ harmonicReal 1 + harmonicReal 2 := by
  have h2 : harmonicReal 2 = 3 / 2 := by
    rw [harmonicReal_succ 1, harmonicReal_one]
    norm_num
  have h3 : harmonicReal 3 = 11 / 6 := by
    rw [harmonicReal_succ 2, h2]
    norm_num
  have hc0 : (pathGraph 3).harmonicCentrality 0 = 3 / 4 := by
    rw [harmonicCentrality_pathGraph (by decide : 2 ≤ 3) 0]
    simp only [Fin.val_zero, true_or, ↓reduceIte, h2]
    norm_num
  have hr1 : (pathGraph 3).rawHarmonic 1 = 2 := by
    rw [rawHarmonic_pathGraph (1 : Fin 3)]
    simp only [Fin.val_one, Nat.reduceSub, harmonicReal_one]
    norm_num
  refine ⟨hc0, ?_, ?_, hr1, ?_⟩
  · rw [h3]; norm_num
  · rw [hc0, h3]; norm_num
  · rw [hr1, harmonicReal_one, h2]; norm_num

/-! ### Cycle Graph $C_m$ -/

private theorem rawHarmonic_cycleGraph_eq_zero_vertex {m : ℕ} (u : Fin m) :
    (cycleGraph m).rawHarmonic u = (cycleGraph m).rawHarmonic ⟨0, u.pos⟩ := by
  have : NeZero m := ⟨u.pos.ne'⟩
  have hz : (⟨0, u.pos⟩ : Fin m) = 0 := rfl
  rw [hz, rawHarmonic_eq_sum_inv_dist, rawHarmonic_eq_sum_inv_dist]
  refine Fintype.sum_equiv (Equiv.subRight u) _ _ fun x ↦ ?_
  simp only [Equiv.subRight_apply, dist_cycleGraph, cycleDist_def, zero_sub, sub_zero]
  have hneg : -(x - u) = u - x := neg_sub x u
  rw [hneg]

private theorem rawHarmonic_cycleGraph_zero_sum {m : ℕ} (hm : 2 ≤ m) :
    (cycleGraph m).rawHarmonic ⟨0, by omega⟩ =
      ∑ k ∈ Finset.range (m - 1), ((min (k + 1) (m - (k + 1)) : ℕ) : ℝ)⁻¹ := by
  have : NeZero m := ⟨by omega⟩
  have hz : (⟨0, by omega⟩ : Fin m) = 0 := rfl
  rw [hz, rawHarmonic_eq_sum_inv_dist]
  have hterm : ∀ x : Fin m,
      (((cycleGraph m).dist x 0 : ℝ))⁻¹ =
        if x.val = 0 then 0 else ((min x.val (m - x.val) : ℕ) : ℝ)⁻¹ := by
    intro x
    rw [dist_cycleGraph, cycleDist_def, zero_sub, sub_zero]
    by_cases hx0 : x.val = 0
    · have hxeq : x = 0 := Fin.ext hx0
      subst hxeq
      simp
    · have hxeq : x ≠ 0 := fun h ↦ hx0 (congrArg Fin.val h)
      have hneg : (-x).val = m - x.val := by
        rw [Fin.val_neg]
        simp [hxeq]
      simp [hx0, hneg, Nat.min_comm]
  simp_rw [hterm]
  rw [Fin.sum_univ_eq_sum_range
    (fun j ↦ if j = 0 then (0 : ℝ) else ((min j (m - j) : ℕ) : ℝ)⁻¹) m]
  have hrange : Finset.range m = Finset.range (1 + (m - 1)) :=
    congrArg Finset.range (by omega)
  rw [hrange, Finset.sum_range_add]
  simp only [Finset.range_one, Finset.sum_singleton, ↓reduceIte, zero_add]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hcomm : 1 + k = k + 1 := Nat.add_comm 1 k
  simp [hcomm]

/-- Unnormalized harmonic centrality on an odd cycle `cycleGraph m` ($3 \le m$):
$\mathcal{R}_{C_m}(u) = 2 H_{(m - 1) / 2}$. -/
theorem rawHarmonic_cycleGraph_odd {m : ℕ} (hm : 3 ≤ m) (hodd : Odd m) (u : Fin m) :
    (cycleGraph m).rawHarmonic u = 2 * harmonicReal ((m - 1) / 2) := by
  rw [rawHarmonic_cycleGraph_eq_zero_vertex u, rawHarmonic_cycleGraph_zero_sum (by omega)]
  obtain ⟨q, hq⟩ := hodd
  have hq_eq : (m - 1) / 2 = q := by omega
  have hm1 : m - 1 = q + q := by omega
  rw [hq_eq, hm1, Finset.sum_range_add]
  have hfirst :
      ∑ k ∈ Finset.range q, ((min (k + 1) (m - (k + 1)) : ℕ) : ℝ)⁻¹ = harmonicReal q := by
    have hcongr :
        ∑ k ∈ Finset.range q, ((min (k + 1) (m - (k + 1)) : ℕ) : ℝ)⁻¹ =
          ∑ k ∈ Finset.range q, ((k + 1 : ℕ) : ℝ)⁻¹ := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_lt : k < q := Finset.mem_range.mp hk
      have hmin : min (k + 1) (m - (k + 1)) = k + 1 := Nat.min_eq_left (by omega)
      rw [hmin]
    rw [hcongr, ← harmonicReal_eq_sum_range]
  have hsecond :
      ∑ k ∈ Finset.range q, ((min (q + k + 1) (m - (q + k + 1)) : ℕ) : ℝ)⁻¹ =
        harmonicReal q := by
    have hcongr :
        ∑ k ∈ Finset.range q, ((min (q + k + 1) (m - (q + k + 1)) : ℕ) : ℝ)⁻¹ =
          ∑ k ∈ Finset.range q, (((q - 1 - k) + 1 : ℕ) : ℝ)⁻¹ := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_lt : k < q := Finset.mem_range.mp hk
      have hmin : min (q + k + 1) (m - (q + k + 1)) = (q - 1 - k) + 1 := by
        rw [Nat.min_eq_right (by omega)]
        omega
      rw [hmin]
    rw [hcongr, Finset.sum_range_reflect (fun k ↦ ((k + 1 : ℕ) : ℝ)⁻¹) q,
      ← harmonicReal_eq_sum_range]
  rw [hfirst, hsecond]
  ring

/-- Unnormalized harmonic centrality on an even cycle `cycleGraph m` ($2 \le m$):
$\mathcal{R}_{C_m}(u) = 2 H_{(m - 2) / 2} + 2 / m$. -/
theorem rawHarmonic_cycleGraph_even {m : ℕ} (hm : 2 ≤ m) (heven : Even m) (u : Fin m) :
    (cycleGraph m).rawHarmonic u = 2 * harmonicReal ((m - 2) / 2) + 2 / (m : ℝ) := by
  rw [rawHarmonic_cycleGraph_eq_zero_vertex u, rawHarmonic_cycleGraph_zero_sum hm]
  obtain ⟨r, hr⟩ := heven
  have hr_pos : 1 ≤ r := by omega
  set q := r - 1
  have hq_eq : (m - 2) / 2 = q := by omega
  have hm_eq : m = 2 * q + 2 := by omega
  have hm1 : m - 1 = (q + 1) + q := by omega
  rw [hq_eq, hm1, Finset.sum_range_add, Finset.sum_range_succ]
  have hfirst :
      ∑ k ∈ Finset.range q, ((min (k + 1) (m - (k + 1)) : ℕ) : ℝ)⁻¹ = harmonicReal q := by
    have hcongr :
        ∑ k ∈ Finset.range q, ((min (k + 1) (m - (k + 1)) : ℕ) : ℝ)⁻¹ =
          ∑ k ∈ Finset.range q, ((k + 1 : ℕ) : ℝ)⁻¹ := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_lt : k < q := Finset.mem_range.mp hk
      have hmin : min (k + 1) (m - (k + 1)) = k + 1 := Nat.min_eq_left (by omega)
      rw [hmin]
    rw [hcongr, ← harmonicReal_eq_sum_range]
  have hmid : ((min (q + 1) (m - (q + 1)) : ℕ) : ℝ)⁻¹ = 2 / (m : ℝ) := by
    have hmin : min (q + 1) (m - (q + 1)) = q + 1 := by
      have hsub : m - (q + 1) = q + 1 := by omega
      rw [hsub, min_self]
    rw [hmin]
    have hm_real : (m : ℝ) = 2 * ((q + 1 : ℕ) : ℝ) := by
      rw [hm_eq]
      push_cast
      ring
    have hq1_ne : ((q + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    rw [hm_real]
    field_simp
  have hsecond :
      ∑ k ∈ Finset.range q, ((min (q + 1 + k + 1) (m - (q + 1 + k + 1)) : ℕ) : ℝ)⁻¹ =
        harmonicReal q := by
    have hcongr :
        ∑ k ∈ Finset.range q, ((min (q + 1 + k + 1) (m - (q + 1 + k + 1)) : ℕ) : ℝ)⁻¹ =
          ∑ k ∈ Finset.range q, (((q - 1 - k) + 1 : ℕ) : ℝ)⁻¹ := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_lt : k < q := Finset.mem_range.mp hk
      have hmin : min (q + 1 + k + 1) (m - (q + 1 + k + 1)) = (q - 1 - k) + 1 := by
        rw [Nat.min_eq_right (by omega)]
        omega
      rw [hmin]
    rw [hcongr, Finset.sum_range_reflect (fun k ↦ ((k + 1 : ℕ) : ℝ)⁻¹) q,
      ← harmonicReal_eq_sum_range]
  rw [hfirst, hmid, hsecond]
  ring

/-- Normalized harmonic centrality on `cycleGraph m` for $2 \le m$, split by whether $m$ is odd or
even. -/
theorem harmonicCentrality_cycleGraph_two_le {m : ℕ} (hm : 2 ≤ m) (u : Fin m) :
    (cycleGraph m).harmonicCentrality u =
      if Odd m then
        (2 / ((m : ℝ) - 1)) * harmonicReal ((m - 1) / 2)
      else
        (2 / ((m : ℝ) - 1)) * (harmonicReal ((m - 2) / 2) + 1 / (m : ℝ)) := by
  have hm1_ne : (m : ℝ) - 1 ≠ 0 := by
    have hgt : (1 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 1 < m)
    exact sub_ne_zero.mpr hgt.ne'
  have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  split_ifs with hodd
  · have hm3 : 3 ≤ m := by
      rcases hodd with ⟨k, rfl⟩
      omega
    rw [harmonicCentrality_eq_rawHarmonic_div, rawHarmonic_cycleGraph_odd hm3 hodd u,
      Fintype.card_fin]
    ring
  · have heven : Even m := Nat.not_odd_iff_even.mp hodd
    rw [harmonicCentrality_eq_rawHarmonic_div, rawHarmonic_cycleGraph_even hm heven u,
      Fintype.card_fin]
    field_simp

/-- Normalized harmonic centrality on the cycle graph $C_m$ ($3 \le m$). -/
theorem harmonicCentrality_cycleGraph {m : ℕ} (hm : 3 ≤ m) (u : Fin m) :
    (cycleGraph m).harmonicCentrality u =
      if Odd m then
        (2 / ((m : ℝ) - 1)) * harmonicReal ((m - 1) / 2)
      else
        (2 / ((m : ℝ) - 1)) * (harmonicReal ((m - 2) / 2) + 1 / (m : ℝ)) :=
  harmonicCentrality_cycleGraph_two_le (by omega) u

/-- $1$-indexed normalized harmonic centrality of vertex $u_i$ ($1 \le i \le m$) in $C_m$
($3 \le m$). -/
theorem harmonicCentrality_cycleGraph_oneIndexed {m i : ℕ} (hm : 3 ≤ m) (hi₁ : 1 ≤ i)
    (hi₂ : i ≤ m) :
    (cycleGraph m).harmonicCentrality ⟨i - 1, by omega⟩ =
      if Odd m then
        (2 / ((m : ℝ) - 1)) * harmonicReal ((m - 1) / 2)
      else
        (2 / ((m : ℝ) - 1)) * (harmonicReal ((m - 2) / 2) + 1 / (m : ℝ)) :=
  harmonicCentrality_cycleGraph hm ⟨i - 1, by omega⟩

/-! ### Fan Graph $F_m$ -/

/-- Unnormalized harmonic centrality of the hub vertex `none` ($u_0$) in `fanGraph m`. -/
theorem rawHarmonic_fanGraph_hub (m : ℕ) : (fanGraph m).rawHarmonic none = (m : ℝ) := by
  rw [(rawHarmonic_eq_card_sub_one_iff_isUniversal (fanGraph m) none).mpr
    (isUniversal_fanGraph_none m), card_fanGraph_verts]
  push_cast
  ring

/-- Unnormalized harmonic centrality of a path endpoint (`i = 0` or `i = m - 1`) in `fanGraph m`
($2 \le m$): $\mathcal{R}_{F_m}(u_1) = \mathcal{R}_{F_m}(u_m) = (m + 2) / 2$. -/
theorem rawHarmonic_fanGraph_end {m : ℕ} (hm : 2 ≤ m) {i : Fin m}
    (hi : i.val = 0 ∨ i.val = m - 1) :
    (fanGraph m).rawHarmonic (some i) = ((m : ℝ) + 2) / 2 := by
  rw [rawHarmonic_eq_of_isUniversal_neighbor (isUniversal_fanGraph_none m)
    (Option.some_ne_none i), card_fanGraph_verts]
  have hdeg : (fanGraph m).degree (some i) = 2 := by
    rcases hi with h0 | hlast
    · have hi_eq : i = ⟨0, by omega⟩ := Fin.ext h0
      rw [hi_eq, degree_fanGraph_some_zero hm]
    · have hi_eq : i = ⟨m - 1, by omega⟩ := Fin.ext hlast
      rw [hi_eq, degree_fanGraph_some_last hm]
  rw [hdeg]
  have hsub : m + 1 - 1 - 2 = m - 2 := by omega
  rw [hsub, Nat.cast_sub hm]
  push_cast
  ring

/-- Unnormalized harmonic centrality of an interior path vertex (`0 < i` and `i + 1 < m`) in
`fanGraph m`: $\mathcal{R}_{F_m}(u_i) = (m + 3) / 2$. -/
theorem rawHarmonic_fanGraph_interior {m : ℕ} {i : Fin m} (h0 : 0 < i.val)
    (h1 : i.val + 1 < m) :
    (fanGraph m).rawHarmonic (some i) = ((m : ℝ) + 3) / 2 := by
  have hm3 : 3 ≤ m := by omega
  rw [rawHarmonic_eq_of_isUniversal_neighbor (isUniversal_fanGraph_none m)
    (Option.some_ne_none i), card_fanGraph_verts, degree_fanGraph_some_interior h0 h1]
  have hsub : m + 1 - 1 - 3 = m - 3 := by omega
  rw [hsub, Nat.cast_sub hm3]
  push_cast
  ring

/-- Normalized harmonic centrality of the hub `none` ($u_0$) in `fanGraph m` ($1 \le m$). -/
theorem harmonicCentrality_fanGraph_hub {m : ℕ} (hm : 1 ≤ m) :
    (fanGraph m).harmonicCentrality none = 1 := by
  have : Nontrivial (Option (Fin m)) := ⟨none, some ⟨0, hm⟩, by simp⟩
  exact (harmonicCentrality_eq_one_iff_isUniversal (fanGraph m) none).mpr
    (isUniversal_fanGraph_none m)

/-- Normalized harmonic centrality of a path endpoint (`i = 0` or `i = m - 1`) in `fanGraph m`
($2 < m$): $\mathcal{H}_{F_m}(u_1) = \mathcal{H}_{F_m}(u_m) = (m + 2) / (2m)$. -/
theorem harmonicCentrality_fanGraph_end {m : ℕ} (hm : 2 < m) {i : Fin m}
    (hi : i.val = 0 ∨ i.val = m - 1) :
    (fanGraph m).harmonicCentrality (some i) = ((m : ℝ) + 2) / (2 * (m : ℝ)) := by
  have : Nontrivial (Option (Fin m)) := ⟨none, some i, by simp⟩
  have hdeg : (fanGraph m).degree (some i) = 2 := by
    rcases hi with h0 | hlast
    · have hi_eq : i = ⟨0, by omega⟩ := Fin.ext h0
      rw [hi_eq, degree_fanGraph_some_zero (by omega)]
    · have hi_eq : i = ⟨m - 1, by omega⟩ := Fin.ext hlast
      rw [hi_eq, degree_fanGraph_some_last (by omega)]
  rw [harmonicCentrality_eq_of_isUniversal_neighbor (isUniversal_fanGraph_none m)
    (Option.some_ne_none i), card_fanGraph_verts, hdeg]
  push_cast
  ring

/-- Normalized harmonic centrality of an interior path vertex (`0 < i` and `i + 1 < m`) in
`fanGraph m` ($2 < m$): $\mathcal{H}_{F_m}(u_i) = (m + 3) / (2m)$. -/
theorem harmonicCentrality_fanGraph_interior {m : ℕ} (hm : 2 < m) {i : Fin m}
    (h0 : 0 < i.val) (h1 : i.val + 1 < m) :
    (fanGraph m).harmonicCentrality (some i) = ((m : ℝ) + 3) / (2 * (m : ℝ)) := by
  have : Nontrivial (Option (Fin m)) := ⟨none, some ⟨0, Nat.zero_lt_of_lt hm⟩, by simp⟩
  rw [harmonicCentrality_eq_of_isUniversal_neighbor (isUniversal_fanGraph_none m)
    (Option.some_ne_none i), card_fanGraph_verts, degree_fanGraph_some_interior h0 h1]
  push_cast
  ring

/-- Complete piecewise normalized harmonic centrality of any vertex in `fanGraph m` ($2 < m$). -/
theorem harmonicCentrality_fanGraph {m : ℕ} (hm : 2 < m) (v : Option (Fin m)) :
    (fanGraph m).harmonicCentrality v =
      match v with
      | none => 1
      | some i =>
        if i.val = 0 ∨ i.val = m - 1 then ((m : ℝ) + 2) / (2 * (m : ℝ))
        else ((m : ℝ) + 3) / (2 * (m : ℝ)) := by
  cases v with
  | none => exact harmonicCentrality_fanGraph_hub (by omega)
  | some i =>
    dsimp only
    split_ifs with hi
    · exact harmonicCentrality_fanGraph_end hm hi
    · have h0 : 0 < i.val := by omega
      have h1 : i.val + 1 < m := by
        have hilt := i.isLt
        omega
      exact harmonicCentrality_fanGraph_interior hm h0 h1

/-- Integer-indexed normalized harmonic centrality of vertex $u_i$ ($0 \le i \le m$, with $u_0$
mapped to `none` and $u_{k+1}$ mapped to `some ⟨k, _⟩`) in `fanGraph m` ($2 < m$). -/
theorem harmonicCentrality_fanGraph_indexed {m : ℕ} (hm : 2 < m) :
    ∀ (i : ℕ) (hi : i ≤ m),
      (fanGraph m).harmonicCentrality
          (match i, hi with | 0, _ => none | k + 1, hk => some ⟨k, by omega⟩) =
        if i = 0 then 1
        else if i = 1 ∨ i = m then ((m : ℝ) + 2) / (2 * (m : ℝ))
        else ((m : ℝ) + 3) / (2 * (m : ℝ))
  | 0, _ => harmonicCentrality_fanGraph_hub (by omega)
  | k + 1, hk => by
    simp only [Nat.add_one_ne_zero, ↓reduceIte]
    split_ifs with h1m
    · exact harmonicCentrality_fanGraph_end hm (by dsimp only; omega)
    · exact harmonicCentrality_fanGraph_interior hm (by dsimp only; omega) (by dsimp only; omega)

/-- Sharpness at $m = 1$: in `fanGraph 1` ($K_2$), the path vertex `some 0` has harmonic centrality
`1`, differing from `(1 + 2) / (2 * 1) = 3 / 2`. -/
theorem harmonicCentrality_fanGraph_one_some_zero :
    (fanGraph 1).harmonicCentrality (some 0) = 1 ∧
      (fanGraph 1).harmonicCentrality (some 0) ≠ ((1 : ℝ) + 2) / (2 * (1 : ℝ)) := by
  have huniv : (fanGraph 1).IsUniversal (some 0) := by
    intro v hv
    cases v with
    | none => exact fanGraph_adj_some_none 1 0
    | some j => exact (hv (congrArg some (Subsingleton.elim 0 j))).elim
  have : Nontrivial (Option (Fin 1)) := ⟨none, some 0, by simp⟩
  have h1 : (fanGraph 1).harmonicCentrality (some 0) = 1 :=
    (harmonicCentrality_eq_one_iff_isUniversal (fanGraph 1) (some 0)).mpr huniv
  refine ⟨h1, ?_⟩
  rw [h1]
  norm_num

/-! ### Wheel Graph $W_m$ -/

/-- Unnormalized harmonic centrality of the hub `none` ($u_0$) in `wheelGraph m`. -/
theorem rawHarmonic_wheelGraph_hub (m : ℕ) : (wheelGraph m).rawHarmonic none = (m : ℝ) := by
  rw [(rawHarmonic_eq_card_sub_one_iff_isUniversal (wheelGraph m) none).mpr
    (isUniversal_wheelGraph_none m), card_fanGraph_verts]
  push_cast
  ring

/-- Unnormalized harmonic centrality of any rim vertex `some i` ($u_{i+1}$) in `wheelGraph m`
($3 \le m$): $\mathcal{R}_{W_m}(u_i) = (m + 3) / 2$. -/
theorem rawHarmonic_wheelGraph_rim {m : ℕ} (hm : 3 ≤ m) (i : Fin m) :
    (wheelGraph m).rawHarmonic (some i) = ((m : ℝ) + 3) / 2 := by
  rw [rawHarmonic_eq_of_isUniversal_neighbor (isUniversal_wheelGraph_none m)
    (Option.some_ne_none i), card_fanGraph_verts, degree_wheelGraph_some hm i]
  have hsub : m + 1 - 1 - 3 = m - 3 := by omega
  rw [hsub, Nat.cast_sub hm]
  push_cast
  ring

/-- Normalized harmonic centrality of the hub `none` ($u_0$) in `wheelGraph m` ($1 \le m$). -/
theorem harmonicCentrality_wheelGraph_hub {m : ℕ} (hm : 1 ≤ m) :
    (wheelGraph m).harmonicCentrality none = 1 := by
  have : Nontrivial (Option (Fin m)) := ⟨none, some ⟨0, hm⟩, by simp⟩
  exact (harmonicCentrality_eq_one_iff_isUniversal (wheelGraph m) none).mpr
    (isUniversal_wheelGraph_none m)

/-- Normalized harmonic centrality of any rim vertex `some i` ($u_{i+1}$) in `wheelGraph m`
($3 \le m$): $\mathcal{H}_{W_m}(u_i) = (m + 3) / (2m)$. -/
theorem harmonicCentrality_wheelGraph_rim {m : ℕ} (hm : 3 ≤ m) (i : Fin m) :
    (wheelGraph m).harmonicCentrality (some i) = ((m : ℝ) + 3) / (2 * (m : ℝ)) := by
  have : Nontrivial (Option (Fin m)) := ⟨none, some i, by simp⟩
  rw [harmonicCentrality_eq_of_isUniversal_neighbor (isUniversal_wheelGraph_none m)
    (Option.some_ne_none i), card_fanGraph_verts, degree_wheelGraph_some hm i]
  push_cast
  ring

/-- Normalized harmonic centrality of any vertex in `wheelGraph m` for $3 \le m$ (including the
boundary case $W_3 \cong K_4$, where $(3 + 3) / (2 \cdot 3) = 1$). -/
theorem harmonicCentrality_wheelGraph_three_le {m : ℕ} (hm : 3 ≤ m) (v : Option (Fin m)) :
    (wheelGraph m).harmonicCentrality v =
      match v with
      | none => 1
      | some _ => ((m : ℝ) + 3) / (2 * (m : ℝ)) := by
  cases v with
  | none => exact harmonicCentrality_wheelGraph_hub (by omega)
  | some i => exact harmonicCentrality_wheelGraph_rim hm i

/-- Normalized harmonic centrality of any vertex in `wheelGraph m` ($3 < m$). -/
theorem harmonicCentrality_wheelGraph {m : ℕ} (hm : 3 < m) (v : Option (Fin m)) :
    (wheelGraph m).harmonicCentrality v =
      match v with
      | none => 1
      | some _ => ((m : ℝ) + 3) / (2 * (m : ℝ)) :=
  harmonicCentrality_wheelGraph_three_le (by omega) v

/-- Integer-indexed normalized harmonic centrality of vertex $u_i$ ($0 \le i \le m$, with $u_0$
mapped to `none` and $u_{k+1}$ mapped to `some ⟨k, _⟩`) in `wheelGraph m` ($3 < m$). -/
theorem harmonicCentrality_wheelGraph_indexed {m : ℕ} (hm : 3 < m) :
    ∀ (i : ℕ) (hi : i ≤ m),
      (wheelGraph m).harmonicCentrality
          (match i, hi with | 0, _ => none | k + 1, hk => some ⟨k, by omega⟩) =
        if i = 0 then 1 else ((m : ℝ) + 3) / (2 * (m : ℝ))
  | 0, _ => harmonicCentrality_wheelGraph_hub (by omega)
  | k + 1, hk => by
    simp only [Nat.add_one_ne_zero, ↓reduceIte]
    exact harmonicCentrality_wheelGraph_rim (by omega) ⟨k, by omega⟩

/-- Sharpness below $m = 3$: in `wheelGraph 2` ($K_3$), rim vertex `some 0` has harmonic
centrality `1`, differing from `(2 + 3) / (2 * 2) = 5 / 4`. -/
theorem harmonicCentrality_wheelGraph_two_some_zero :
    (wheelGraph 2).harmonicCentrality (some 0) = 1 ∧
      (wheelGraph 2).harmonicCentrality (some 0) ≠ ((2 : ℝ) + 3) / (2 * (2 : ℝ)) := by
  have huniv : (wheelGraph 2).IsUniversal (some 0) := by
    intro v hv
    cases v with
    | none => simp
    | some j =>
      simp only [wheelGraph_adj, cycleGraph_two_eq_top, top_adj]
      exact fun h ↦ hv (congrArg some h)
  have : Nontrivial (Option (Fin 2)) := ⟨none, some 0, by simp⟩
  have h1 : (wheelGraph 2).harmonicCentrality (some 0) = 1 :=
    (harmonicCentrality_eq_one_iff_isUniversal (wheelGraph 2) (some 0)).mpr huniv
  refine ⟨h1, ?_⟩
  rw [h1]
  norm_num

end Papers.arxiv_2111_12239
