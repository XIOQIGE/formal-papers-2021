module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shahbaz Ali, Raúl M. Falcón, Muhammad
   Khalid Mahmood, "Local fractional metric dimension of rotationally symmetric planar graphs
   arisen from planar chorded cycles", arXiv:2105.07808 (v1), https://arxiv.org/abs/2105.07808.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_07808.Preliminaries
public import Papers.arxiv_2105_07808.PeriodicStrip
public import Papers.arxiv_2105_07808.Coalescence
public import Papers.arxiv_2105_07808.StripRepresentations
public import Papers.arxiv_2105_07808.ChordedCycles
public import Papers.arxiv_2105_07808.HexagonalStrip
public import Papers.arxiv_2105_07808.HexagonalAffine

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Hexagonal Rotationally Symmetric Planar Graphs: Constant and Linear Cases

Formalizes the first half of Section 4.2 of Shahbaz Ali, Raúl M. Falcón, and Muhammad Khalid
Mahmood, *"Local fractional metric dimension of rotationally symmetric planar graphs arisen from
planar chorded cycles"*, `arXiv:2105.07808v1`, covering the rotationally symmetric graphs
$\mathcal{G}^m(H_i)$ for $i \in \{1, 2, 3, 4, 5, 10, 11, 12, 13, 17\}$ in Lean with standard
axioms.

## Main declarations

* **Bipartite hexagonal cases ($H_1, H_2$)**: `isBipartite_rotSymm_hex1`,
  `isBipartite_rotSymm_hex2`, `localFracMetricDim_rotSymm_hex1`,
  `localFracMetricDim_rotSymm_hex2`.
* **Case $H_3$**: `hexTableH3`, `unrolledDistHex3`, `unrolledStripGraph_dist_hex3`,
  `minLocalResolvingCard_rotSymm_hex3_two`, `minLocalResolvingCard_rotSymm_hex3_two_ne`,
  `minLocalResolvingCard_rotSymm_hex3`, `localFracMetricDim_rotSymm_hex3_le`.
* **Group (2) ($H_4, H_{10}, H_{12}, H_{17}$)**: `hexTableH4`, `hexTableH10`, `hexTableH12`,
  `hexTableH17`, `unrolledDistHex4`, `unrolledDistHex10`, `unrolledDistHex12`,
  `unrolledDistHex17`, `unrolledStripGraph_dist_hex4`, `unrolledStripGraph_dist_hex10`,
  `unrolledStripGraph_dist_hex12`, `unrolledStripGraph_dist_hex17`,
  `minLocalResolvingCard_rotSymm_hex_group2`, `localFracMetricDim_rotSymm_hex_group2_le`.
* **Group (3) ($H_5, H_{11}, H_{13}$)**: `hexTableH5`, `hexTableH11`, `hexTableH13`,
  `unrolledDistHex5`, `unrolledDistHex11`, `unrolledDistHex13`, `unrolledStripGraph_dist_hex5`,
  `unrolledStripGraph_dist_hex11`, `unrolledStripGraph_dist_hex13`,
  `minLocalResolvingCard_rotSymm_hex_group3`, `localFracMetricDim_rotSymm_hex_group3_le`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2105.07808v1`), Section 4.2
(Part 1) and Appendices ``, ``, ``,
``:
* ``(1), ``(2), ``(3): `minLocalResolvingCard_rotSymm_hex3` (repaired at
  `m = 2`), `minLocalResolvingCard_rotSymm_hex_group2`, `minLocalResolvingCard_rotSymm_hex_group3`.
* ``(1), ``(2), ``(3), ``(4):
  `localFracMetricDim_rotSymm_hex1`, `localFracMetricDim_rotSymm_hex2`,
  `localFracMetricDim_rotSymm_hex3_le`, `localFracMetricDim_rotSymm_hex_group2_le`,
  `localFracMetricDim_rotSymm_hex_group3_le`.

## Formalization Notes

* In ``(1) (`main.tex` line 371), it is stated that
  $\ell(\mathcal{G}^m(H_3)) = 2m + 1$ for every $m \ge 2$. At $m = 2$, the edge $v_1^1 v_6^1$
  (corresponding to $(0, 0) - (0, 3)$ in the periodic strip) has complementary resolving
  neighborhood $\{v_4^1, v_4^2, v_5^1, v_5^2\}$ of cardinality $4$ (so
  $|\mathcal{R}\{v_1^1, v_6^1\}| = 4$ rather than $5$); hence
  $\ell(\mathcal{G}^2(H_3)) = 4 \neq 2 \cdot 2 + 1$ (`minLocalResolvingCard_rotSymm_hex3_two`,
  `minLocalResolvingCard_rotSymm_hex3_two_ne`). The value $2m + 1$ holds for all $m \ge 3$
  (`minLocalResolvingCard_rotSymm_hex3`). Nonetheless, ``(2) remains true at $m = 2$
  (`localFracMetricDim_rotSymm_hex3_le`) because assigning weight $1/2$ to
  $v_1^1, v_1^2, v_4^1$ yields a local resolving function of total weight $3/2 \le 8/5$.
* In ``(3) (`main.tex` line 423), the index condition reads
  $i \in \{4, 10, 12, 17\}$ while the conclusion displays $\mathcal{G}^m(H_4)$ instead of
  $\mathcal{G}^m(H_i)$. The bound holds uniformly for all $i \in \{4, 10, 12, 17\}$
  (`localFracMetricDim_rotSymm_hex_group2_le`).
-/

public section

namespace Papers.arxiv_2105_07808

/-! ### 1. Bipartite Cases $H_1$ and $H_2$ -/

section BipartiteHex

private lemma isBipartite_rotSymm_hex_of_parity (i : Fin 17) {m : ℕ} (hm : 2 ≤ m)
    (hpar : ∀ a b : Fin 4, ∀ δ ∈ ([-1, 0, 1] : List ℤ),
      hexStep (hexChordedCycle i) a b δ → a.val % 2 ≠ b.val % 2) :
    (rotSymmGraph (hexChordedCycle i) m).IsBipartite := by
  refine (iso_isBipartite_iff (rotSymmSixIsoStrip (hexChordedCycle i) hm)).mpr ⟨?_⟩
  refine SimpleGraph.Coloring.mk (fun x ↦ ⟨x.2.val % 2, Nat.mod_lt _ two_pos⟩)
    fun {x y} hadj hcol ↦ ?_
  rw [periodicStripGraph_adj] at hadj
  obtain ⟨_, q, hrel⟩ := hadj
  have hsymm_ax := (isSymmStep_iff (hexStep (hexChordedCycle i))).mp (isSymmStep_hexStep _)
  have hsymm : ∃ q' : ℤ,
      hexStep (hexChordedCycle i) x.2 y.2 ((y.1 : ℤ) - (x.1 : ℤ) + q' * (m : ℤ)) :=
    hrel.elim (fun h ↦ ⟨q, h⟩) fun h ↦
      ⟨-q, (hsymm_ax.1 _ _ _).mpr (by convert h using 1; ring)⟩
  obtain ⟨q', hs⟩ := hsymm
  have hbd := abs_le.mp (hexStep_abs_le_one _ _ _ hs)
  have hmem : (y.1 : ℤ) - (x.1 : ℤ) + q' * (m : ℤ) ∈ ([-1, 0, 1] : List ℤ) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
  exact hpar x.2 y.2 _ hmem hs (by simpa using congrArg Fin.val hcol)

/-- The rotationally symmetric graph $\mathcal{G}^m(H_1)$ is bipartite for all `m ≥ 2`. -/
theorem isBipartite_rotSymm_hex1 {m : ℕ} (hm : 2 ≤ m) :
    (rotSymmGraph hexChordedCycle1 m).IsBipartite := by
  rw [← hexChordedCycle_zero]; exact isBipartite_rotSymm_hex_of_parity 0 hm (by decide)

/-- The rotationally symmetric graph $\mathcal{G}^m(H_2)$ is bipartite for all `m ≥ 2`. -/
theorem isBipartite_rotSymm_hex2 {m : ℕ} (hm : 2 ≤ m) :
    (rotSymmGraph hexChordedCycle2 m).IsBipartite := by
  rw [← hexChordedCycle_one]; exact isBipartite_rotSymm_hex_of_parity 1 hm (by decide)

/-- Exact local fractional metric dimension $\mathrm{ldim}_{\mathrm{f}}(\mathcal{G}^m(H_1)) = 1$
for all `m ≥ 2`. -/
theorem localFracMetricDim_rotSymm_hex1 {m : ℕ} (hm : 2 ≤ m) :
    (rotSymmGraph hexChordedCycle1 m).localFracMetricDim = 1 := by
  have hb := isBipartite_rotSymm_hex1 hm; rw [← hexChordedCycle_zero] at hb ⊢
  exact ((connected_rotSymm_hex 0 hm).localFracMetricDim_eq_one_iff_isBipartite
    (by rw [card_rotSymm_hex hm]; omega)).mpr hb

/-- Exact local fractional metric dimension $\mathrm{ldim}_{\mathrm{f}}(\mathcal{G}^m(H_2)) = 1$
for all `m ≥ 2`. -/
theorem localFracMetricDim_rotSymm_hex2 {m : ℕ} (hm : 2 ≤ m) :
    (rotSymmGraph hexChordedCycle2 m).localFracMetricDim = 1 := by
  have hb := isBipartite_rotSymm_hex2 hm; rw [← hexChordedCycle_one] at hb ⊢
  exact ((connected_rotSymm_hex 1 hm).localFracMetricDim_eq_one_iff_isBipartite
    (by rw [card_rotSymm_hex hm]; omega)).mpr hb

end BipartiteHex

/-! ### 2. Case $H_3$ -/

section CaseH3

/-- Piecewise-affine unrolled distance table for $H_3$. -/
@[expose] def hexTableH3 : HexAffineTable :=
  ⟨2,
   #v[#v[0, 0, 1, 1], #v[1, 0, 1, 2], #v[0, -1, 0, 1], #v[-1, -1, 0, 0]],
   #v[#v[0, 1, 0, -1], #v[0, 0, -1, -1], #v[1, 1, 0, 0], #v[1, 2, 1, 0]],
   #v[#v[#v[4, 2, 0, 2, 4], #v[4, 2, 2, 3, 5], #v[5, 3, 1, 2, 4], #v[5, 3, 1, 1, 3]],
      #v[#v[5, 3, 2, 2, 4], #v[4, 2, 0, 2, 4], #v[5, 3, 1, 1, 3], #v[6, 4, 2, 2, 3]],
      #v[#v[4, 2, 1, 3, 5], #v[3, 1, 1, 3, 5], #v[4, 2, 0, 2, 4], #v[5, 3, 1, 2, 4]],
      #v[#v[3, 1, 1, 3, 5], #v[3, 2, 2, 4, 6], #v[4, 2, 1, 3, 5], #v[4, 2, 0, 2, 4]]]⟩

private lemma hexTableH3_valid : isValidFor hexTableH3 (hexChordedCycle 2) = true := by decide

/-- Closed-form unrolled strip distance `(0, a) → (z, b)` for $H_3$. -/
@[expose] def unrolledDistHex3 (a b : Fin 4) (z : ℤ) : ℕ :=
  let az := z.natAbs
  match a.1, b.1 with
  | 0, 0 => 2 * az
  | 0, 1 => if z = 0 then 2 else if 0 ≤ z then 2 * az + 1 else 2 * az
  | 0, 2 => if z = 0 then 1 else if 0 ≤ z then 2 * az else 2 * az + 1
  | 0, 3 => if z = 0 then 1 else if 0 ≤ z then 2 * az - 1 else 2 * az + 1
  | 1, 0 => if z = 0 then 2 else if 0 ≤ z then 2 * az else 2 * az + 1
  | 1, 1 => 2 * az
  | 1, 2 => if z = 0 then 1 else if 0 ≤ z then 2 * az - 1 else 2 * az + 1
  | 1, 3 => if z = 0 ∨ z = 1 then 2 else if 0 ≤ z then 2 * az - 1 else 2 * az + 2
  | 2, 0 => if 0 ≤ z then 2 * az + 1 else 2 * az
  | 2, 1 => if 0 ≤ z then 2 * az + 1 else 2 * az - 1
  | 2, 2 => 2 * az
  | 2, 3 => if z = 0 then 1 else if 0 ≤ z then 2 * az else 2 * az + 1
  | 3, 0 => if 0 ≤ z then 2 * az + 1 else 2 * az - 1
  | 3, 1 => if z = -1 then 2 else if 0 ≤ z then 2 * az + 2 else 2 * az - 1
  | 3, 2 => if 0 ≤ z then 2 * az + 1 else 2 * az
  | _, _ => 2 * az

private lemma hexDist_eq_of_ray_check {G : SimpleGraph (Fin 6)} [DecidableRel G.Adj]
    {T : HexAffineTable} (hval : isValidFor T G = true) {f : Fin 4 → Fin 4 → ℤ → ℕ}
    (hmid : ∀ a b : Fin 4, ∀ z ∈ ([-2, -1, 0, 1, 2] : List ℤ), evalHexDist T a b z = f a b z)
    (hpos : ∀ a b : Fin 4, ∀ w : ℤ,
      3 ≤ w → f a b w = ((T.1 : ℤ) * w + cPosAt T a b).toNat)
    (hneg : ∀ a b : Fin 4, ∀ w : ℤ,
      w ≤ -3 → f a b w = ((T.1 : ℤ) * (-w) + cNegAt T a b).toNat)
    (a b : Fin 4) (z : ℤ) :
    (unrolledStripGraph (hexStep G)).dist (0, a) (z, b) = f a b z := by
  rw [hexDist_eq_of_isValidFor hval]
  exact evalHexDist_eq_of_ray hmid hpos hneg a b z

/-- Exact unrolled strip distances for $H_3$. -/
theorem unrolledStripGraph_dist_hex3 (a b : Fin 4) (z : ℤ) :
    (unrolledStripGraph (hexStep hexChordedCycle3)).dist (0, a) (z, b) =
      unrolledDistHex3 a b z := by
  rw [← hexChordedCycle_two]
  refine hexDist_eq_of_ray_check hexTableH3_valid (by decide) ?_ ?_ a b z
  · intro x y w hw; fin_cases x <;> fin_cases y <;>
      simp only [unrolledDistHex3, cPosAt_apply, hexTableH3] <;> dsimp <;>
      (try split_ifs) <;> zify <;> (try rw [abs_of_nonneg (by omega : 0 ≤ w)]) <;> omega
  · intro x y w hw; fin_cases x <;> fin_cases y <;>
      simp only [unrolledDistHex3, cNegAt_apply, hexTableH3] <;> dsimp <;>
      (try split_ifs) <;> zify <;> (try rw [abs_of_nonpos (by omega : w ≤ 0)]) <;> omega

/-- At `m = 2`, $\ell(\mathcal{G}^2(H_3)) = 4$. -/
theorem minLocalResolvingCard_rotSymm_hex3_two :
    (rotSymmGraph hexChordedCycle3 2).minLocalResolvingCard = 4 := by
  rw [← hexChordedCycle_two]
  exact minLocalResolvingCard_rotSymm_hex_of_table (hexChordedCycle 2) hexTableH3
    (fun m ↦ if m = 2 then 4 else 2 * m + 1) 4 29 31
    (fun q₀ r _ ↦ by split_ifs <;> omega) hexTableH3_valid (by decide) (by decide) (by omega)

/-- At `m = 2`, $\ell(\mathcal{G}^2(H_3)) \neq 2 \cdot 2 + 1$. -/
theorem minLocalResolvingCard_rotSymm_hex3_two_ne :
    (rotSymmGraph hexChordedCycle3 2).minLocalResolvingCard ≠ 2 * 2 + 1 := by
  rw [minLocalResolvingCard_rotSymm_hex3_two]; omega

/-- Sharp formula for $\ell(\mathcal{G}^m(H_3))$ for all `m ≥ 2`. -/
theorem minLocalResolvingCard_rotSymm_hex3 {m : ℕ} (hm : 2 ≤ m) :
    (rotSymmGraph hexChordedCycle3 m).minLocalResolvingCard =
      if m = 2 then 4 else 2 * m + 1 := by
  rw [← hexChordedCycle_two]
  exact minLocalResolvingCard_rotSymm_hex_of_table (hexChordedCycle 2) hexTableH3
    (fun m ↦ if m = 2 then 4 else 2 * m + 1) 4 29 31
    (fun q₀ r _ ↦ by split_ifs <;> omega) hexTableH3_valid (by decide) (by decide) hm

private lemma hex3_two_witness_resolved :
    ∀ u v : Fin 2 × Fin 4,
      (periodicStripGraph (hexStep (hexChordedCycle 2)) 2).Adj u v →
      2 ≤ ([(⟨0, by omega⟩, (0 : Fin 4)), (⟨1, by omega⟩, (0 : Fin 4)),
          (⟨0, by omega⟩, (1 : Fin 4))] : List (Fin 2 × Fin 4)).countP fun w ↦
        decide (min (evalHexDist hexTableH3 u.2 w.2
              (((w.1.val + 2 - u.1.val) % 2 : ℕ) : ℤ))
            (evalHexDist hexTableH3 u.2 w.2
              ((((w.1.val + 2 - u.1.val) % 2 : ℕ) : ℤ) - 2)) ≠
          min (evalHexDist hexTableH3 v.2 w.2
              (((w.1.val + 2 - v.1.val) % 2 : ℕ) : ℤ))
            (evalHexDist hexTableH3 v.2 w.2
              ((((w.1.val + 2 - v.1.val) % 2 : ℕ) : ℤ) - 2))) := by
  decide

private lemma intModFin_two_val (a b : Fin 2) :
    (intModFin (by omega : 0 < 2) ((b.val : ℤ) - (a.val : ℤ))).val = (b.val + 2 - a.val) % 2 := by
  have hc := coe_intModFin (by omega : 0 < 2) ((b.val : ℤ) - (a.val : ℤ))
  have ha := a.isLt; have hb := b.isLt; omega

/-- Upper bound $\mathrm{ldim}_{\mathrm{f}}(\mathcal{G}^m(H_3)) \le \frac{4m}{2m+1}$ for all
`m ≥ 2`. -/
theorem localFracMetricDim_rotSymm_hex3_le {m : ℕ} (hm : 2 ≤ m) :
    (rotSymmGraph hexChordedCycle3 m).localFracMetricDim ≤
      4 * (m : ℝ) / (2 * (m : ℝ) + 1) := by
  by_cases hm2 : m = 2
  · subst hm2
    rw [← hexChordedCycle_two,
      SimpleGraph.Iso.localFracMetricDim_eq (rotSymmSixIsoStrip _ (by omega))]
    let G2 := periodicStripGraph (hexStep (hexChordedCycle 2)) 2
    let S₀ : Finset (Fin 2 × Fin 4) :=
      {(⟨0, by omega⟩, 0), (⟨1, by omega⟩, 0), (⟨0, by omega⟩, 1)}
    let ϑ : Fin 2 × Fin 4 → ℝ := fun w ↦ if w ∈ S₀ then 1 / 2 else 0
    have hdist := hexStrip_dist_pair_eq_min_of_isValidFor hexTableH3_valid (by omega : 2 ≤ 2)
    have hconn : G2.Connected := connected_periodicStrip_of_isValidFor hexTableH3_valid (by omega)
    have hres : G2.IsLocalResolvingFun ϑ := by
      refine (SimpleGraph.isLocalResolvingFun_iff G2 ϑ).mpr
        ⟨fun w ↦ by dsimp [ϑ]; split_ifs <;> norm_num, fun u v hadj ↦ ?_⟩
      let L₀ : List (Fin 2 × Fin 4) :=
        [(⟨0, by omega⟩, 0), (⟨1, by omega⟩, 0), (⟨0, by omega⟩, 1)]
      have hnd : L₀.Nodup := by decide
      have hto : L₀.toFinset = S₀ := by decide
      let F := (G2.localResolvingFinset s(u, v)).filter (· ∈ S₀)
      have hF_card : 2 ≤ F.card := by
        have hF_eq : F = (L₀.filter fun w ↦ decide (G2.dist u w ≠ G2.dist v w)).toFinset := by
          ext w
          simp only [F, Finset.mem_filter, mem_localResolvingFinset_iff_dist hconn, ← hto,
            List.mem_toFinset, List.mem_filter, decide_eq_true_eq, and_comm]
        have hcongr : ∀ w ∈ L₀,
            decide (G2.dist u w ≠ G2.dist v w) = true ↔
            decide (min (evalHexDist hexTableH3 u.2 w.2
                  (((w.1.val + 2 - u.1.val) % 2 : ℕ) : ℤ))
                (evalHexDist hexTableH3 u.2 w.2
                  ((((w.1.val + 2 - u.1.val) % 2 : ℕ) : ℤ) - 2)) ≠
              min (evalHexDist hexTableH3 v.2 w.2
                  (((w.1.val + 2 - v.1.val) % 2 : ℕ) : ℤ))
                (evalHexDist hexTableH3 v.2 w.2
                  ((((w.1.val + 2 - v.1.val) % 2 : ℕ) : ℤ) - 2))) = true := by
          intro w _
          simp only [decide_eq_true_eq, G2, hdist u w, hdist v w, intModFin_two_val]
          norm_cast
        rw [hF_eq, List.toFinset_card_of_nodup (hnd.filter _), ← List.countP_eq_length_filter,
          List.countP_congr hcongr]
        exact hex3_two_witness_resolved u v hadj
      have hsum : ∑ w ∈ G2.localResolvingFinset s(u, v), ϑ w = (F.card : ℝ) * (1 / 2) := by
        dsimp [ϑ]; rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have : (2 : ℝ) ≤ (F.card : ℝ) := Nat.ofNat_le_cast.mpr hF_card
      linarith
    have hsum_ϑ : ∑ w : Fin 2 × Fin 4, ϑ w = 3 / 2 := by
      have hS₀ : S₀.card = 3 := by decide
      have heq : ∑ w : Fin 2 × Fin 4, ϑ w = ∑ _w ∈ S₀, (1 / 2 : ℝ) := by
        dsimp [ϑ]; rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      rw [heq, Finset.sum_const, hS₀, nsmul_eq_mul]; norm_num
    exact (G2.localFracMetricDim_le_of_isLocalResolvingFun hres).trans (by linarith)
  · have hmin := minLocalResolvingCard_rotSymm_hex3 hm
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hm2] at hmin
    have hle := localFracMetricDim_rotSymm_hex_le_of_minCard 2 hm
    rw [hexChordedCycle_two, hmin, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
      Nat.cast_one] at hle
    exact hle

end CaseH3

/-! ### 3. Group (2): $H_4, H_{10}, H_{12}, H_{17}$ -/

section Group2

/-- Piecewise-affine unrolled distance table for $H_4$. -/
@[expose] def hexTableH4 : HexAffineTable :=
  ⟨1,
   #v[#v[3, 2, 2, 3], #v[2, 1, 1, 2], #v[1, 0, 0, 1], #v[2, 1, 1, 2]],
   #v[#v[3, 2, 1, 2], #v[2, 1, 0, 1], #v[2, 1, 0, 1], #v[3, 2, 1, 2]],
   #v[#v[#v[4, 2, 0, 2, 4], #v[4, 3, 3, 3, 4], #v[4, 3, 2, 2, 3], #v[5, 3, 1, 1, 3]],
      #v[#v[4, 3, 3, 3, 4], #v[3, 2, 0, 2, 3], #v[3, 2, 1, 1, 2], #v[4, 3, 2, 2, 3]],
      #v[#v[3, 2, 2, 3, 4], #v[2, 1, 1, 2, 3], #v[2, 1, 0, 1, 2], #v[3, 2, 1, 2, 3]],
      #v[#v[3, 1, 1, 3, 5], #v[3, 2, 2, 3, 4], #v[3, 2, 1, 2, 3], #v[4, 2, 0, 2, 4]]]⟩

/-- Piecewise-affine unrolled distance table for $H_{10}$. -/
@[expose] def hexTableH10 : HexAffineTable :=
  ⟨1,
   #v[#v[1, 2, 2, 1], #v[2, 1, 1, 2], #v[1, 0, 0, 1], #v[0, 1, 1, 0]],
   #v[#v[1, 2, 1, 0], #v[2, 1, 0, 1], #v[2, 1, 0, 1], #v[1, 2, 1, 0]],
   #v[#v[#v[3, 2, 0, 2, 3], #v[4, 3, 3, 3, 4], #v[4, 3, 2, 2, 3], #v[3, 2, 1, 1, 2]],
      #v[#v[4, 3, 3, 3, 4], #v[3, 2, 0, 2, 3], #v[3, 2, 1, 1, 2], #v[4, 3, 2, 2, 3]],
      #v[#v[3, 2, 2, 3, 4], #v[2, 1, 1, 2, 3], #v[2, 1, 0, 1, 2], #v[3, 2, 1, 2, 3]],
      #v[#v[2, 1, 1, 2, 3], #v[3, 2, 2, 3, 4], #v[3, 2, 1, 2, 3], #v[2, 1, 0, 1, 2]]]⟩

/-- Piecewise-affine unrolled distance table for $H_{12}$. -/
@[expose] def hexTableH12 : HexAffineTable :=
  ⟨1,
   #v[#v[1, 1, 1, 2], #v[1, 1, 1, 2], #v[0, 0, 0, 1], #v[1, 1, 1, 2]],
   #v[#v[1, 1, 0, 1], #v[1, 1, 0, 1], #v[1, 1, 0, 1], #v[2, 2, 1, 2]],
   #v[#v[#v[3, 2, 0, 2, 3], #v[3, 2, 2, 2, 3], #v[3, 2, 1, 1, 2], #v[4, 3, 1, 1, 3]],
      #v[#v[3, 2, 2, 2, 3], #v[3, 2, 0, 2, 3], #v[3, 2, 1, 1, 2], #v[4, 3, 2, 2, 3]],
      #v[#v[2, 1, 1, 2, 3], #v[2, 1, 1, 2, 3], #v[2, 1, 0, 1, 2], #v[3, 2, 1, 2, 3]],
      #v[#v[3, 1, 1, 3, 4], #v[3, 2, 2, 3, 4], #v[3, 2, 1, 2, 3], #v[4, 2, 0, 2, 4]]]⟩

/-- Piecewise-affine unrolled distance table for $H_{17}$. -/
@[expose] def hexTableH17 : HexAffineTable :=
  ⟨1,
   #v[#v[1, 1, 1, 1], #v[2, 2, 2, 2], #v[1, 1, 1, 1], #v[0, 0, 0, 0]],
   #v[#v[1, 2, 1, 0], #v[1, 2, 1, 0], #v[1, 2, 1, 0], #v[1, 2, 1, 0]],
   #v[#v[#v[3, 2, 0, 2, 3], #v[3, 2, 2, 3, 4], #v[3, 2, 2, 2, 3], #v[3, 2, 1, 1, 2]],
      #v[#v[4, 3, 2, 2, 3], #v[4, 2, 0, 2, 4], #v[4, 3, 1, 1, 3], #v[4, 3, 2, 1, 2]],
      #v[#v[3, 2, 2, 2, 3], #v[3, 1, 1, 3, 4], #v[3, 2, 0, 2, 3], #v[3, 2, 1, 1, 2]],
      #v[#v[2, 1, 1, 2, 3], #v[2, 1, 2, 3, 4], #v[2, 1, 1, 2, 3], #v[2, 1, 0, 1, 2]]]⟩

private lemma hexTableH4_valid : isValidFor hexTableH4 (hexChordedCycle 3) = true := by decide
private lemma hexTableH10_valid : isValidFor hexTableH10 (hexChordedCycle 9) = true := by decide
private lemma hexTableH12_valid : isValidFor hexTableH12 (hexChordedCycle 11) = true := by decide
private lemma hexTableH17_valid : isValidFor hexTableH17 (hexChordedCycle 16) = true := by decide

/-- Closed-form unrolled strip distance `(0, a) → (z, b)` for $H_4$. -/
@[expose] def unrolledDistHex4 (a b : Fin 4) (z : ℤ) : ℕ :=
  let az := z.natAbs
  match a.1, b.1 with
  | 0, 0 => if z = 0 then 0 else if az ≤ 2 then 2 * az else az + 3
  | 0, 1 => if z = 0 then 3 else az + 2
  | 0, 2 => if z = 0 then 2 else if 0 ≤ z then az + 1 else az + 2
  | 0, 3 => if z = 0 ∨ z = 1 then 1 else if z = -1 ∨ z = 2 then 3
      else if 0 ≤ z then az + 2 else az + 3
  | 1, 0 => if z = 0 then 3 else az + 2
  | 1, 1 => if z = 0 then 0 else az + 1
  | 1, 2 => if z = 0 then 1 else if 0 ≤ z then az else az + 1
  | 1, 3 => if z = 0 then 2 else if 0 ≤ z then az + 1 else az + 2
  | 2, 0 => if 0 ≤ z then az + 2 else az + 1
  | 2, 1 => if 0 ≤ z then az + 1 else az
  | 2, 2 => az
  | 2, 3 => az + 1
  | 3, 0 => if z = 0 ∨ z = -1 then 1 else if z = 1 ∨ z = -2 then 3
      else if 0 ≤ z then az + 3 else az + 2
  | 3, 1 => if 0 ≤ z then az + 2 else az + 1
  | 3, 2 => az + 1
  | _, _ => if z = 0 then 0 else if az = 1 then 2 else az + 2

/-- Closed-form unrolled strip distance `(0, a) → (z, b)` for $H_{10}$. -/
@[expose] def unrolledDistHex10 (a b : Fin 4) (z : ℤ) : ℕ :=
  let az := z.natAbs
  match a.1, b.1 with
  | 0, 0 => if z = 0 then 0 else az + 1
  | 0, 1 => if z = 0 then 3 else az + 2
  | 0, 2 => if z = 0 then 2 else if 0 ≤ z then az + 1 else az + 2
  | 0, 3 => if z = 0 then 1 else if 0 ≤ z then az else az + 1
  | 1, 0 => if z = 0 then 3 else az + 2
  | 1, 1 => if z = 0 then 0 else az + 1
  | 1, 2 => if z = 0 then 1 else if 0 ≤ z then az else az + 1
  | 1, 3 => if z = 0 then 2 else if 0 ≤ z then az + 1 else az + 2
  | 2, 0 => if 0 ≤ z then az + 2 else az + 1
  | 2, 1 => if 0 ≤ z then az + 1 else az
  | 2, 2 => az
  | 2, 3 => az + 1
  | 3, 0 => if 0 ≤ z then az + 1 else az
  | 3, 1 => if 0 ≤ z then az + 2 else az + 1
  | 3, 2 => az + 1
  | _, _ => az

/-- Closed-form unrolled strip distance `(0, a) → (z, b)` for $H_{12}$. -/
@[expose] def unrolledDistHex12 (a b : Fin 4) (z : ℤ) : ℕ :=
  let az := z.natAbs
  match a.1, b.1 with
  | 0, 0 => if z = 0 then 0 else az + 1
  | 0, 1 => if z = 0 then 2 else az + 1
  | 0, 2 => if z = 0 then 1 else if 0 ≤ z then az else az + 1
  | 0, 3 => if z = 1 then 1 else if 0 ≤ z then az + 1 else az + 2
  | 1, 0 => if z = 0 then 2 else az + 1
  | 1, 1 => if z = 0 then 0 else az + 1
  | 1, 2 => if z = 0 then 1 else if 0 ≤ z then az else az + 1
  | 1, 3 => if z = 0 then 2 else if 0 ≤ z then az + 1 else az + 2
  | 2, 0 => if 0 ≤ z then az + 1 else az
  | 2, 1 => if 0 ≤ z then az + 1 else az
  | 2, 2 => az
  | 2, 3 => az + 1
  | 3, 0 => if z = 0 ∨ z = -1 then 1 else if 0 ≤ z then az + 2 else az + 1
  | 3, 1 => if 0 ≤ z then az + 2 else az + 1
  | 3, 2 => az + 1
  | _, _ => if z = 0 then 0 else if az = 1 then 2 else az + 2

/-- Closed-form unrolled strip distance `(0, a) → (z, b)` for $H_{17}$. -/
@[expose] def unrolledDistHex17 (a b : Fin 4) (z : ℤ) : ℕ :=
  let az := z.natAbs
  match a.1, b.1 with
  | 0, 0 => if z = 0 then 0 else az + 1
  | 0, 1 => if 0 ≤ z then az + 2 else az + 1
  | 0, 2 => if z = 0 then 2 else az + 1
  | 0, 3 => if z = 0 then 1 else if 0 ≤ z then az else az + 1
  | 1, 0 => if z = 0 then 2 else if 0 ≤ z then az + 1 else az + 2
  | 1, 1 => if z = 0 then 0 else if az = 1 then 2 else az + 2
  | 1, 2 => if z = 1 then 1 else if 0 ≤ z then az + 1 else az + 2
  | 1, 3 => if z = 0 then 2 else if 0 ≤ z then az else az + 2
  | 2, 0 => if z = 0 then 2 else az + 1
  | 2, 1 => if z = 0 ∨ z = -1 then 1 else if 0 ≤ z then az + 2 else az + 1
  | 2, 2 => if z = 0 then 0 else az + 1
  | 2, 3 => if z = 0 then 1 else if 0 ≤ z then az else az + 1
  | 3, 0 => if 0 ≤ z then az + 1 else az
  | 3, 1 => if 0 ≤ z then az + 2 else az
  | 3, 2 => if 0 ≤ z then az + 1 else az
  | _, _ => az

/-- Exact unrolled strip distances for $H_4$. -/
theorem unrolledStripGraph_dist_hex4 (a b : Fin 4) (z : ℤ) :
    (unrolledStripGraph (hexStep hexChordedCycle4)).dist (0, a) (z, b) =
      unrolledDistHex4 a b z := by
  rw [← hexChordedCycle_three]
  refine hexDist_eq_of_ray_check hexTableH4_valid (by decide) ?_ ?_ a b z
  · intro x y w hw; fin_cases x <;> fin_cases y <;>
      simp only [unrolledDistHex4, cPosAt_apply, hexTableH4] <;> dsimp <;>
      (try split_ifs) <;> zify <;> (try rw [abs_of_nonneg (by omega : 0 ≤ w)]) <;> omega
  · intro x y w hw; fin_cases x <;> fin_cases y <;>
      simp only [unrolledDistHex4, cNegAt_apply, hexTableH4] <;> dsimp <;>
      (try split_ifs) <;> zify <;> (try rw [abs_of_nonpos (by omega : w ≤ 0)]) <;> omega

/-- Exact unrolled strip distances for $H_{10}$. -/
theorem unrolledStripGraph_dist_hex10 (a b : Fin 4) (z : ℤ) :
    (unrolledStripGraph (hexStep hexChordedCycle10)).dist (0, a) (z, b) =
      unrolledDistHex10 a b z := by
  rw [← hexChordedCycle_nine]
  refine hexDist_eq_of_ray_check hexTableH10_valid (by decide) ?_ ?_ a b z
  · intro x y w hw; fin_cases x <;> fin_cases y <;>
      simp only [unrolledDistHex10, cPosAt_apply, hexTableH10] <;> dsimp <;>
      (try split_ifs) <;> zify <;> (try rw [abs_of_nonneg (by omega : 0 ≤ w)]) <;> omega
  · intro x y w hw; fin_cases x <;> fin_cases y <;>
      simp only [unrolledDistHex10, cNegAt_apply, hexTableH10] <;> dsimp <;>
      (try split_ifs) <;> zify <;> (try rw [abs_of_nonpos (by omega : w ≤ 0)]) <;> omega

/-- Exact unrolled strip distances for $H_{12}$. -/
theorem unrolledStripGraph_dist_hex12 (a b : Fin 4) (z : ℤ) :
    (unrolledStripGraph (hexStep hexChordedCycle12)).dist (0, a) (z, b) =
      unrolledDistHex12 a b z := by
  rw [← hexChordedCycle_eleven]
  refine hexDist_eq_of_ray_check hexTableH12_valid (by decide) ?_ ?_ a b z
  · intro x y w hw; fin_cases x <;> fin_cases y <;>
      simp only [unrolledDistHex12, cPosAt_apply, hexTableH12] <;> dsimp <;>
      (try split_ifs) <;> zify <;> (try rw [abs_of_nonneg (by omega : 0 ≤ w)]) <;> omega
  · intro x y w hw; fin_cases x <;> fin_cases y <;>
      simp only [unrolledDistHex12, cNegAt_apply, hexTableH12] <;> dsimp <;>
      (try split_ifs) <;> zify <;> (try rw [abs_of_nonpos (by omega : w ≤ 0)]) <;> omega

/-- Exact unrolled strip distances for $H_{17}$. -/
theorem unrolledStripGraph_dist_hex17 (a b : Fin 4) (z : ℤ) :
    (unrolledStripGraph (hexStep hexChordedCycle17)).dist (0, a) (z, b) =
      unrolledDistHex17 a b z := by
  rw [← hexChordedCycle_sixteen]
  refine hexDist_eq_of_ray_check hexTableH17_valid (by decide) ?_ ?_ a b z
  · intro x y w hw; fin_cases x <;> fin_cases y <;>
      simp only [unrolledDistHex17, cPosAt_apply, hexTableH17] <;> dsimp <;>
      (try split_ifs) <;> zify <;> (try rw [abs_of_nonneg (by omega : 0 ≤ w)]) <;> omega
  · intro x y w hw; fin_cases x <;> fin_cases y <;>
      simp only [unrolledDistHex17, cNegAt_apply, hexTableH17] <;> dsimp <;>
      (try split_ifs) <;> zify <;> (try rw [abs_of_nonpos (by omega : w ≤ 0)]) <;> omega

/-- Exact minimum local resolving neighborhood cardinality $\ell(\mathcal{G}^m(H_i))$ for
$i \in \{4, 10, 12, 17\}$ (0-indexed `{3, 9, 11, 16}`) and all `m ≥ 2`. -/
theorem minLocalResolvingCard_rotSymm_hex_group2
    {i : Fin 17} (hi : i ∈ ({3, 9, 11, 16} : Finset (Fin 17))) {m : ℕ} (hm : 2 ≤ m) :
    (rotSymmGraph (hexChordedCycle i) m).minLocalResolvingCard =
      if m = 2 then 4 else 2 * m + 2 := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl | rfl
  · exact minLocalResolvingCard_rotSymm_hex_of_table (hexChordedCycle 3) hexTableH4
      (fun m ↦ if m = 2 then 4 else 2 * m + 2) 4 30 32
      (fun q₀ r _ ↦ by split_ifs <;> omega) hexTableH4_valid (by decide) (by decide) hm
  · exact minLocalResolvingCard_rotSymm_hex_of_table (hexChordedCycle 9) hexTableH10
      (fun m ↦ if m = 2 then 4 else 2 * m + 2) 4 30 32
      (fun q₀ r _ ↦ by split_ifs <;> omega) hexTableH10_valid (by decide) (by decide) hm
  · exact minLocalResolvingCard_rotSymm_hex_of_table (hexChordedCycle 11) hexTableH12
      (fun m ↦ if m = 2 then 4 else 2 * m + 2) 4 30 32
      (fun q₀ r _ ↦ by split_ifs <;> omega) hexTableH12_valid (by decide) (by decide) hm
  · exact minLocalResolvingCard_rotSymm_hex_of_table (hexChordedCycle 16) hexTableH17
      (fun m ↦ if m = 2 then 4 else 2 * m + 2) 4 30 32
      (fun q₀ r _ ↦ by split_ifs <;> omega) hexTableH17_valid (by decide) (by decide) hm

/-- Upper bound on $\mathrm{ldim}_{\mathrm{f}}(\mathcal{G}^m(H_i))$ for
$i \in \{4, 10, 12, 17\}$ (0-indexed `{3, 9, 11, 16}`) and all `m ≥ 2`. -/
theorem localFracMetricDim_rotSymm_hex_group2_le
    {i : Fin 17} (hi : i ∈ ({3, 9, 11, 16} : Finset (Fin 17))) {m : ℕ} (hm : 2 ≤ m) :
    (rotSymmGraph (hexChordedCycle i) m).localFracMetricDim ≤
      if m = 2 then 2 else (2 * (m : ℝ)) / ((m : ℝ) + 1) := by
  have hle := localFracMetricDim_rotSymm_hex_le_of_minCard i hm
  rw [minLocalResolvingCard_rotSymm_hex_group2 hi hm] at hle
  split_ifs at hle ⊢ with hm2
  · subst hm2; norm_num at hle ⊢; linarith
  · refine hle.trans_eq ?_
    push_cast
    have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
    field_simp; ring

end Group2

/-! ### 4. Group (3): $H_5, H_{11}, H_{13}$ -/

section Group3

/-- Piecewise-affine unrolled distance table for $H_5$. -/
@[expose] def hexTableH5 : HexAffineTable :=
  ⟨2,
   #v[#v[0, 0, 1, 1], #v[1, 0, 1, 2], #v[0, -1, 0, 1], #v[-1, -1, 0, 0]],
   #v[#v[0, 1, 0, -1], #v[0, 0, -1, -1], #v[1, 1, 0, 0], #v[1, 2, 1, 0]],
   #v[#v[#v[4, 2, 0, 2, 4], #v[4, 2, 1, 3, 5], #v[5, 3, 1, 2, 4], #v[5, 3, 1, 1, 3]],
      #v[#v[5, 3, 1, 2, 4], #v[4, 2, 0, 2, 4], #v[5, 3, 1, 1, 3], #v[6, 4, 2, 2, 3]],
      #v[#v[4, 2, 1, 3, 5], #v[3, 1, 1, 3, 5], #v[4, 2, 0, 2, 4], #v[5, 3, 1, 2, 4]],
      #v[#v[3, 1, 1, 3, 5], #v[3, 2, 2, 4, 6], #v[4, 2, 1, 3, 5], #v[4, 2, 0, 2, 4]]]⟩

/-- Piecewise-affine unrolled distance table for $H_{11}$. -/
@[expose] def hexTableH11 : HexAffineTable :=
  ⟨2,
   #v[#v[0, 1, 2, 1], #v[0, 0, 1, 1], #v[-1, -1, 0, 0], #v[-1, 0, 1, 0]],
   #v[#v[0, 0, -1, -1], #v[1, 0, -1, 0], #v[2, 1, 0, 1], #v[1, 1, 0, 0]],
   #v[#v[#v[4, 2, 0, 2, 4], #v[5, 3, 2, 2, 4], #v[6, 4, 2, 1, 3], #v[5, 3, 1, 1, 3]],
      #v[#v[4, 2, 2, 3, 5], #v[4, 2, 0, 2, 4], #v[5, 3, 1, 1, 3], #v[5, 3, 1, 2, 4]],
      #v[#v[3, 1, 2, 4, 6], #v[3, 1, 1, 3, 5], #v[4, 2, 0, 2, 4], #v[4, 2, 1, 3, 5]],
      #v[#v[3, 1, 1, 3, 5], #v[4, 2, 1, 3, 5], #v[5, 3, 1, 2, 4], #v[4, 2, 0, 2, 4]]]⟩

/-- Piecewise-affine unrolled distance table for $H_{13}$. -/
@[expose] def hexTableH13 : HexAffineTable :=
  ⟨2,
   #v[#v[0, 1, 2, 1], #v[0, 0, 1, 1], #v[-1, -1, 0, 0], #v[-1, 0, 1, 0]],
   #v[#v[0, 0, -1, -1], #v[1, 0, -1, 0], #v[2, 1, 0, 1], #v[1, 1, 0, 0]],
   #v[#v[#v[4, 2, 0, 2, 4], #v[5, 3, 1, 2, 4], #v[6, 4, 2, 1, 3], #v[5, 3, 1, 1, 3]],
      #v[#v[4, 2, 1, 3, 5], #v[4, 2, 0, 2, 4], #v[5, 3, 1, 1, 3], #v[5, 3, 1, 2, 4]],
      #v[#v[3, 1, 2, 4, 6], #v[3, 1, 1, 3, 5], #v[4, 2, 0, 2, 4], #v[4, 2, 1, 3, 5]],
      #v[#v[3, 1, 1, 3, 5], #v[4, 2, 1, 3, 5], #v[5, 3, 1, 2, 4], #v[4, 2, 0, 2, 4]]]⟩

private lemma hexTableH5_valid : isValidFor hexTableH5 (hexChordedCycle 4) = true := by decide
private lemma hexTableH11_valid : isValidFor hexTableH11 (hexChordedCycle 10) = true := by decide
private lemma hexTableH13_valid : isValidFor hexTableH13 (hexChordedCycle 12) = true := by decide

/-- Closed-form unrolled strip distance `(0, a) → (z, b)` for $H_5$. -/
@[expose] def unrolledDistHex5 (a b : Fin 4) (z : ℤ) : ℕ :=
  let az := z.natAbs
  match a.1, b.1 with
  | 0, 0 => 2 * az
  | 0, 1 => if 0 ≤ z then 2 * az + 1 else 2 * az
  | 0, 2 => if z = 0 then 1 else if 0 ≤ z then 2 * az else 2 * az + 1
  | 0, 3 => if z = 0 then 1 else if 0 ≤ z then 2 * az - 1 else 2 * az + 1
  | 1, 0 => if z = 0 then 1 else if 0 ≤ z then 2 * az else 2 * az + 1
  | 1, 1 => 2 * az
  | 1, 2 => if z = 0 then 1 else if 0 ≤ z then 2 * az - 1 else 2 * az + 1
  | 1, 3 => if z = 0 ∨ z = 1 then 2 else if 0 ≤ z then 2 * az - 1 else 2 * az + 2
  | 2, 0 => if 0 ≤ z then 2 * az + 1 else 2 * az
  | 2, 1 => if 0 ≤ z then 2 * az + 1 else 2 * az - 1
  | 2, 2 => 2 * az
  | 2, 3 => if z = 0 then 1 else if 0 ≤ z then 2 * az else 2 * az + 1
  | 3, 0 => if 0 ≤ z then 2 * az + 1 else 2 * az - 1
  | 3, 1 => if z = -1 then 2 else if 0 ≤ z then 2 * az + 2 else 2 * az - 1
  | 3, 2 => if 0 ≤ z then 2 * az + 1 else 2 * az
  | _, _ => 2 * az

/-- Closed-form unrolled strip distance `(0, a) → (z, b)` for $H_{11}$. -/
@[expose] def unrolledDistHex11 (a b : Fin 4) (z : ℤ) : ℕ :=
  let az := z.natAbs
  match a.1, b.1 with
  | 0, 0 => 2 * az
  | 0, 1 => if z = 0 then 2 else if 0 ≤ z then 2 * az else 2 * az + 1
  | 0, 2 => if z = 0 then 2 else if 0 ≤ z then 2 * az - 1 else 2 * az + 2
  | 0, 3 => if z = 0 then 1 else if 0 ≤ z then 2 * az - 1 else 2 * az + 1
  | 1, 0 => if z = 0 then 2 else if 0 ≤ z then 2 * az + 1 else 2 * az
  | 1, 1 => 2 * az
  | 1, 2 => if z = 0 then 1 else if 0 ≤ z then 2 * az - 1 else 2 * az + 1
  | 1, 3 => if z = 0 then 1 else if 0 ≤ z then 2 * az else 2 * az + 1
  | 2, 0 => if 0 ≤ z then 2 * az + 2 else 2 * az - 1
  | 2, 1 => if 0 ≤ z then 2 * az + 1 else 2 * az - 1
  | 2, 2 => 2 * az
  | 2, 3 => if 0 ≤ z then 2 * az + 1 else 2 * az
  | 3, 0 => if 0 ≤ z then 2 * az + 1 else 2 * az - 1
  | 3, 1 => if 0 ≤ z then 2 * az + 1 else 2 * az
  | 3, 2 => if z = 0 then 1 else if 0 ≤ z then 2 * az else 2 * az + 1
  | _, _ => 2 * az

/-- Closed-form unrolled strip distance `(0, a) → (z, b)` for $H_{13}$. -/
@[expose] def unrolledDistHex13 (a b : Fin 4) (z : ℤ) : ℕ :=
  let az := z.natAbs
  match a.1, b.1 with
  | 0, 0 => 2 * az
  | 0, 1 => if z = 0 then 1 else if 0 ≤ z then 2 * az else 2 * az + 1
  | 0, 2 => if z = 0 then 2 else if 0 ≤ z then 2 * az - 1 else 2 * az + 2
  | 0, 3 => if z = 0 then 1 else if 0 ≤ z then 2 * az - 1 else 2 * az + 1
  | 1, 0 => if 0 ≤ z then 2 * az + 1 else 2 * az
  | 1, 1 => 2 * az
  | 1, 2 => if z = 0 then 1 else if 0 ≤ z then 2 * az - 1 else 2 * az + 1
  | 1, 3 => if z = 0 then 1 else if 0 ≤ z then 2 * az else 2 * az + 1
  | 2, 0 => if 0 ≤ z then 2 * az + 2 else 2 * az - 1
  | 2, 1 => if 0 ≤ z then 2 * az + 1 else 2 * az - 1
  | 2, 2 => 2 * az
  | 2, 3 => if 0 ≤ z then 2 * az + 1 else 2 * az
  | 3, 0 => if 0 ≤ z then 2 * az + 1 else 2 * az - 1
  | 3, 1 => if 0 ≤ z then 2 * az + 1 else 2 * az
  | 3, 2 => if z = 0 then 1 else if 0 ≤ z then 2 * az else 2 * az + 1
  | _, _ => 2 * az

/-- Exact unrolled strip distances for $H_5$. -/
theorem unrolledStripGraph_dist_hex5 (a b : Fin 4) (z : ℤ) :
    (unrolledStripGraph (hexStep hexChordedCycle5)).dist (0, a) (z, b) =
      unrolledDistHex5 a b z := by
  rw [← hexChordedCycle_four]
  refine hexDist_eq_of_ray_check hexTableH5_valid (by decide) ?_ ?_ a b z
  · intro x y w hw; fin_cases x <;> fin_cases y <;>
      simp only [unrolledDistHex5, cPosAt_apply, hexTableH5] <;> dsimp <;>
      (try split_ifs) <;> zify <;> (try rw [abs_of_nonneg (by omega : 0 ≤ w)]) <;> omega
  · intro x y w hw; fin_cases x <;> fin_cases y <;>
      simp only [unrolledDistHex5, cNegAt_apply, hexTableH5] <;> dsimp <;>
      (try split_ifs) <;> zify <;> (try rw [abs_of_nonpos (by omega : w ≤ 0)]) <;> omega

/-- Exact unrolled strip distances for $H_{11}$. -/
theorem unrolledStripGraph_dist_hex11 (a b : Fin 4) (z : ℤ) :
    (unrolledStripGraph (hexStep hexChordedCycle11)).dist (0, a) (z, b) =
      unrolledDistHex11 a b z := by
  rw [← hexChordedCycle_ten]
  refine hexDist_eq_of_ray_check hexTableH11_valid (by decide) ?_ ?_ a b z
  · intro x y w hw; fin_cases x <;> fin_cases y <;>
      simp only [unrolledDistHex11, cPosAt_apply, hexTableH11] <;> dsimp <;>
      (try split_ifs) <;> zify <;> (try rw [abs_of_nonneg (by omega : 0 ≤ w)]) <;> omega
  · intro x y w hw; fin_cases x <;> fin_cases y <;>
      simp only [unrolledDistHex11, cNegAt_apply, hexTableH11] <;> dsimp <;>
      (try split_ifs) <;> zify <;> (try rw [abs_of_nonpos (by omega : w ≤ 0)]) <;> omega

/-- Exact unrolled strip distances for $H_{13}$. -/
theorem unrolledStripGraph_dist_hex13 (a b : Fin 4) (z : ℤ) :
    (unrolledStripGraph (hexStep hexChordedCycle13)).dist (0, a) (z, b) =
      unrolledDistHex13 a b z := by
  rw [← hexChordedCycle_twelve]
  refine hexDist_eq_of_ray_check hexTableH13_valid (by decide) ?_ ?_ a b z
  · intro x y w hw; fin_cases x <;> fin_cases y <;>
      simp only [unrolledDistHex13, cPosAt_apply, hexTableH13] <;> dsimp <;>
      (try split_ifs) <;> zify <;> (try rw [abs_of_nonneg (by omega : 0 ≤ w)]) <;> omega
  · intro x y w hw; fin_cases x <;> fin_cases y <;>
      simp only [unrolledDistHex13, cNegAt_apply, hexTableH13] <;> dsimp <;>
      (try split_ifs) <;> zify <;> (try rw [abs_of_nonpos (by omega : w ≤ 0)]) <;> omega

/-- Exact minimum local resolving neighborhood cardinality $\ell(\mathcal{G}^m(H_i)) = 2m$ for
$i \in \{5, 11, 13\}$ (0-indexed `{4, 10, 12}`) and all `m ≥ 2`. -/
theorem minLocalResolvingCard_rotSymm_hex_group3
    {i : Fin 17} (hi : i ∈ ({4, 10, 12} : Finset (Fin 17))) {m : ℕ} (hm : 2 ≤ m) :
    (rotSymmGraph (hexChordedCycle i) m).minLocalResolvingCard = 2 * m := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl
  · exact minLocalResolvingCard_rotSymm_hex_of_table (hexChordedCycle 4) hexTableH5
      (fun m ↦ 2 * m) 4 28 30 (fun q₀ r _ ↦ by split_ifs <;> omega)
      hexTableH5_valid (by decide) (by decide) hm
  · exact minLocalResolvingCard_rotSymm_hex_of_table (hexChordedCycle 10) hexTableH11
      (fun m ↦ 2 * m) 4 28 30 (fun q₀ r _ ↦ by split_ifs <;> omega)
      hexTableH11_valid (by decide) (by decide) hm
  · exact minLocalResolvingCard_rotSymm_hex_of_table (hexChordedCycle 12) hexTableH13
      (fun m ↦ 2 * m) 4 28 30 (fun q₀ r _ ↦ by split_ifs <;> omega)
      hexTableH13_valid (by decide) (by decide) hm

/-- Upper bound on $\mathrm{ldim}_{\mathrm{f}}(\mathcal{G}^m(H_i)) \le 2$ for
$i \in \{5, 11, 13\}$ (0-indexed `{4, 10, 12}`) and all `m ≥ 2`. -/
theorem localFracMetricDim_rotSymm_hex_group3_le
    {i : Fin 17} (hi : i ∈ ({4, 10, 12} : Finset (Fin 17))) {m : ℕ} (hm : 2 ≤ m) :
    (rotSymmGraph (hexChordedCycle i) m).localFracMetricDim ≤ 2 := by
  have hle := localFracMetricDim_rotSymm_hex_le_of_minCard i hm
  rw [minLocalResolvingCard_rotSymm_hex_group3 hi hm, Nat.cast_mul, Nat.cast_ofNat] at hle
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine hle.trans_eq ?_; field_simp; ring

end Group3

end Papers.arxiv_2105_07808
