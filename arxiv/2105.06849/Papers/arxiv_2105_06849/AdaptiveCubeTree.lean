module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ido Ben-Shaul, Shai Dekel, "Sparsity-Probe:
   Analysis tool for Deep Learning Models", arXiv:2105.06849 (v1),
   https://arxiv.org/abs/2105.06849. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_06849.Defs

import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Papers.arxiv_2105_06849.SeparabilityAndWavelets
import Papers.arxiv_2105_06849.SparsityAndIndices

/-!
# Adaptive Axis-Aligned Partition Trees for Disjoint Cubes and Boxes

Explicit adaptive axis-aligned binary hyperplane partition tree $\mathcal{T}_A$ for step functions
$f(x) = \sum_{k=1}^K c_k \mathbf{1}_{B_k}(x)$ supported on pairwise disjoint axis-parallel cubes or
boxes $B_k \subseteq \Omega_0 \subseteq \mathbb{R}^n$, proving Lemma 3.2
(``) and its Appendix A proof (`SIMODS_main.tex`, lines 689–708) in
Ben-Shaul and Dekel (`arXiv:2105.06849v1`).

## Main declarations

* `Papers.arxiv_2105_06849.isAxisParallelCube_unitCube`,
  `Papers.arxiv_2105_06849.IsAxisParallelCube.isAxisParallelBox`,
  `Papers.arxiv_2105_06849.isAxisParallelBox_unitCube`,
  `Papers.arxiv_2105_06849.cellMean_sum_indicator_of_disjoint`: axis-parallel cube/box instances
  and continuum cell mean evaluation on disjoint components.
* `Papers.arxiv_2105_06849.exists_adaptiveTree_of_disjoint_boxes`,
  `Papers.arxiv_2105_06849.exists_adaptiveTree_ae_restrict_of_disjoint_boxes`: Banach-space
  adaptive tree existence, vanishing detail wavelets past depth $2 n K$, finite-depth wavelet
  reconstruction on $\mathbb{R}^n$ and $\Omega_0$, $\tau$-sparsity finiteness, and $\tau^* = 0$.
* `Papers.arxiv_2105_06849.exists_adaptiveTree_tauSparsity_lt_top`,
  `Papers.arxiv_2105_06849.exists_adaptiveTree_isCompact_tauSparsity_lt_top`,
  `Papers.arxiv_2105_06849.exists_adaptiveTree_unitCube_tauSparsity_lt_top`: Lemma 3.2 on
  $\Omega_0$ and $[0, 1]^n$, plus `Papers.arxiv_2105_06849.nonvacuity_adaptiveTree_unitCube_two`.

## Source correspondence & errata

* `SIMODS_main.tex`, Section 3.2, lines 319–323 (``) and Appendix A,
  lines 689–719 (`\ref{second_proof_fig}`). Errata: None.
-/

public section

namespace Papers.arxiv_2105_06849

open Filter MeasureTheory Set
open scoped ENNReal RealInnerProductSpace Topology

/-! ### Axis-Parallel Boxes and Cubes: Compactness, Volume, and Diameter -/

private def coordBox {n : ℕ} (a b : Fin n → ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ i : Fin n, x i ∈ Icc (a i) (b i)}

private theorem coordBox_eq_preimage {n : ℕ} (a b : Fin n → ℝ) :
    coordBox a b = (@WithLp.ofLp 2 (Fin n → ℝ)) ⁻¹' Icc a b := by
  ext x; simp [coordBox, Set.mem_Icc, Pi.le_def, forall_and]

private theorem isCompact_coordBox {n : ℕ} (a b : Fin n → ℝ) : IsCompact (coordBox a b) := by
  have heq : coordBox a b = (EuclideanSpace.equiv (Fin n) ℝ).symm '' Icc a b := by
    ext x; refine ⟨fun hx ↦ ⟨x.ofLp, by simpa [coordBox_eq_preimage] using hx, rfl⟩, ?_⟩
    rintro ⟨y, hy, rfl⟩; simpa [coordBox_eq_preimage] using hy
  exact heq ▸ isCompact_Icc.image (EuclideanSpace.equiv (Fin n) ℝ).symm.continuous

private theorem volume_coordBox {n : ℕ} (a b : Fin n → ℝ) :
    volume (coordBox a b) = ∏ i : Fin n, ENNReal.ofReal (b i - a i) := by
  rw [coordBox_eq_preimage,
    (PiLp.volume_preserving_ofLp (ι := Fin n)).measure_preimage isClosed_Icc.nullMeasurableSet,
    Real.volume_Icc_pi]

private theorem volume_coordBox_lt_top {n : ℕ} (a b : Fin n → ℝ) : volume (coordBox a b) < ⊤ :=
  volume_coordBox a b ▸ ENNReal.prod_lt_top fun _ _ ↦ ENNReal.ofReal_lt_top

private theorem volume_coordBox_eq_zero_of_eq {n : ℕ} {a b : Fin n → ℝ} {i : Fin n}
    (hi : b i = a i) : volume (coordBox a b) = 0 :=
  volume_coordBox a b ▸ Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

private theorem volume_coordBox_pos {n : ℕ} {a b : Fin n → ℝ} (hab : ∀ i, a i < b i) :
    0 < volume (coordBox a b) := by
  rw [volume_coordBox, pos_iff_ne_zero, Finset.prod_ne_zero_iff]
  exact fun i _ ↦ (ENNReal.ofReal_pos.mpr (sub_pos.mpr (hab i))).ne'

private theorem diam_subset_coordBox_le {n : ℕ} {S : Set (EuclideanSpace ℝ (Fin n))}
    {a b : Fin n → ℝ} {δ : ℝ} (hS : S ⊆ coordBox a b) (hδ : 0 ≤ δ)
    (hw : ∀ i, b i - a i ≤ δ) : Metric.diam S ≤ Real.sqrt n * δ := by
  refine Metric.diam_le_of_forall_dist_le (by positivity) fun x hx y hy ↦ ?_
  rw [dist_eq_norm, PiLp.norm_eq_of_L2]
  have hcoord : ∀ i : Fin n, ‖(x - y).ofLp i‖ ^ 2 ≤ δ ^ 2 := fun i ↦ by
    have hxi := hS hx i; have hyi := hS hy i
    have habs : |(x - y).ofLp i| ≤ δ := by
      change |x i - y i| ≤ δ; rw [abs_le]
      exact ⟨by linarith [hxi.1, hyi.2, hw i], by linarith [hxi.2, hyi.1, hw i]⟩
    nlinarith [Real.norm_eq_abs ((x - y).ofLp i), abs_nonneg ((x - y).ofLp i)]
  calc Real.sqrt (∑ i : Fin n, ‖(x - y).ofLp i‖ ^ 2)
      ≤ Real.sqrt (∑ _i : Fin n, δ ^ 2) :=
        Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ hcoord i)
    _ = Real.sqrt ((n : ℝ) * δ ^ 2) := by simp
    _ = Real.sqrt n * δ := by rw [Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq hδ]

/-- Every closed axis-parallel cube in $\mathbb{R}^n$ is a closed axis-parallel box. -/
theorem IsAxisParallelCube.isAxisParallelBox {n : ℕ} {B : Set (EuclideanSpace ℝ (Fin n))}
    (hB : IsAxisParallelCube B) : IsAxisParallelBox B := by
  rcases isAxisParallelCube_iff.mp hB with ⟨c, r, hr, rfl⟩
  exact isAxisParallelBox_iff.mpr ⟨c, fun i ↦ c i + r, fun i ↦ by linarith, rfl⟩

/-- The unit cube $[0, 1]^n$ is a closed axis-parallel cube of side length $1$. -/
theorem isAxisParallelCube_unitCube (n : ℕ) : IsAxisParallelCube (unitCube n) :=
  isAxisParallelCube_iff.mpr ⟨0, 1, zero_lt_one, by ext x; simp⟩

/-- The unit cube $[0, 1]^n$ is a closed axis-parallel box. -/
theorem isAxisParallelBox_unitCube (n : ℕ) : IsAxisParallelBox (unitCube n) :=
  (isAxisParallelCube_unitCube n).isAxisParallelBox

/-- Every closed axis-parallel box in $\mathbb{R}^n$ is compact. -/
theorem IsAxisParallelBox.isCompact {n : ℕ} {B : Set (EuclideanSpace ℝ (Fin n))}
    (hB : IsAxisParallelBox B) : IsCompact B := by
  rcases isAxisParallelBox_iff.mp hB with ⟨a, b, _, rfl⟩; exact isCompact_coordBox a b

/-- Every closed axis-parallel box in $\mathbb{R}^n$ is Borel measurable. -/
theorem IsAxisParallelBox.measurableSet {n : ℕ} {B : Set (EuclideanSpace ℝ (Fin n))}
    (hB : IsAxisParallelBox B) : MeasurableSet B := hB.isCompact.isClosed.measurableSet

/-- Every closed axis-parallel box in $\mathbb{R}^n$ is bounded. -/
theorem IsAxisParallelBox.isBounded {n : ℕ} {B : Set (EuclideanSpace ℝ (Fin n))}
    (hB : IsAxisParallelBox B) : Bornology.IsBounded B := hB.isCompact.isBounded

/-- Every closed axis-parallel cube in $\mathbb{R}^n$ has positive finite Lebesgue volume. -/
theorem IsAxisParallelCube.volume_pos_and_lt_top {n : ℕ} {B : Set (EuclideanSpace ℝ (Fin n))}
    (hB : IsAxisParallelCube B) : 0 < volume B ∧ volume B < ⊤ := by
  rcases isAxisParallelCube_iff.mp hB with ⟨c, r, hr, rfl⟩
  exact ⟨volume_coordBox_pos (a := c) (b := fun i ↦ c i + r) (fun i ↦ by linarith),
    volume_coordBox_lt_top c (fun i ↦ c i + r)⟩

private theorem cellMean_eq_of_ae_const {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : EuclideanSpace ℝ (Fin n) → E} {Ω : Set (EuclideanSpace ℝ (Fin n))} {val : E}
    (hmeas : MeasurableSet Ω) (hpos : volume Ω ≠ 0) (hfin : volume Ω ≠ ⊤)
    (hae : ∀ᵐ x ∂volume, x ∈ Ω → f x = val) : cellMean f Ω = val := by
  rw [cellMean_def, MeasureTheory.setAverage_congr_fun hmeas hae,
    MeasureTheory.setAverage_const hpos hfin val]

/-- On any pairwise disjoint family of sets `B`, the continuum cell mean of
`x ↦ ∑ k, (B k).indicator (fun _ ↦ c k) x` over a measurable member `B k₀` of positive finite
volume equals `c k₀`. -/
theorem cellMean_sum_indicator_of_disjoint {n K : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {B : Fin K → Set (EuclideanSpace ℝ (Fin n))} (hdisj : Pairwise (fun j k ↦ Disjoint (B j) (B k)))
    (c : Fin K → E) {k₀ : Fin K} (hmeas : MeasurableSet (B k₀))
    (hpos : volume (B k₀) ≠ 0) (hfin : volume (B k₀) ≠ ⊤) :
    cellMean (fun x ↦ ∑ k : Fin K, (B k).indicator (fun _ ↦ c k) x) (B k₀) = c k₀ := by
  refine cellMean_eq_of_ae_const hmeas hpos hfin (Filter.Eventually.of_forall fun x hx ↦ ?_)
  rw [Finset.sum_eq_single k₀]
  · simp [hx]
  · intro k _ hk; simp [Disjoint.notMem_of_mem_left (hdisj hk.symm) hx]
  · simp

/-! ### Explicit Adaptive Box-Face Partition Tree and Invariants -/

private def boxFaceCuts {n K : ℕ} (a b : Fin K → Fin n → ℝ) : List (Fin n × ℝ) :=
  (List.finRange K).flatMap fun k ↦ (List.finRange n).flatMap fun i ↦ [(i, a k i), (i, b k i)]

private theorem length_boxFaceCuts {n K : ℕ} (a b : Fin K → Fin n → ℝ) :
    (boxFaceCuts a b).length = 2 * n * K := by
  have hinner : ∀ k : Fin K,
      ((List.finRange n).flatMap fun i ↦ [(i, a k i), (i, b k i)]).length = 2 * n :=
    fun _ ↦ by simp [List.length_flatMap, mul_comm]
  simp [boxFaceCuts, List.length_flatMap, hinner, mul_comm, mul_left_comm]

private theorem mem_boxFaceCuts {n K : ℕ} (a b : Fin K → Fin n → ℝ) (k : Fin K) (i : Fin n) :
    (i, a k i) ∈ boxFaceCuts a b ∧ (i, b k i) ∈ boxFaceCuts a b := by
  simp only [boxFaceCuts, List.mem_flatMap, List.mem_finRange, List.mem_cons, List.not_mem_nil,
    or_false, true_and]
  exact ⟨⟨k, i, Or.inl rfl⟩, ⟨k, i, Or.inr rfl⟩⟩

private noncomputable def adaptiveStep {n : ℕ} (hn : 1 ≤ n) (cuts : List (Fin n × ℝ))
    (d : ℕ) (lh : (Fin n → ℝ) × (Fin n → ℝ)) : Fin n × ℝ :=
  if hd : d < cuts.length then (cuts[d].1, max (lh.1 cuts[d].1) (min (lh.2 cuts[d].1) cuts[d].2))
  else (⟨(d - cuts.length) % n, Nat.mod_lt _ hn⟩,
    (lh.1 ⟨(d - cuts.length) % n, Nat.mod_lt _ hn⟩ +
      lh.2 ⟨(d - cuts.length) % n, Nat.mod_lt _ hn⟩) / 2)

private noncomputable def adaptiveBounds {n : ℕ} (hn : 1 ≤ n) (L U : Fin n → ℝ)
    (cuts : List (Fin n × ℝ)) : List Bool → (Fin n → ℝ) × (Fin n → ℝ)
  | [] => (L, U)
  | false :: u =>
      let lh := adaptiveBounds hn L U cuts u; let s := adaptiveStep hn cuts u.length lh
      (lh.1, Function.update lh.2 s.1 s.2)
  | true :: u =>
      let lh := adaptiveBounds hn L U cuts u; let s := adaptiveStep hn cuts u.length lh
      (Function.update lh.1 s.1 s.2, lh.2)

private noncomputable def adaptiveBoxTree {n K : ℕ} (hn : 1 ≤ n)
    (Ω₀ : Set (EuclideanSpace ℝ (Fin n))) (L U : Fin n → ℝ)
    (a b : Fin K → Fin n → ℝ) : BinaryPartitionTree n where
  root := Ω₀
  split u :=
    let s := adaptiveStep hn (boxFaceCuts a b) u.length (adaptiveBounds hn L U (boxFaceCuts a b) u)
    { normal := EuclideanSpace.single s.1 1, threshold := s.2 }

private theorem adaptiveStep_bounds {n : ℕ} (hn : 1 ≤ n) (cuts : List (Fin n × ℝ))
    (d : ℕ) {lh : (Fin n → ℝ) × (Fin n → ℝ)} (hlh : ∀ i, lh.1 i ≤ lh.2 i) :
    lh.1 (adaptiveStep hn cuts d lh).1 ≤ (adaptiveStep hn cuts d lh).2 ∧
      (adaptiveStep hn cuts d lh).2 ≤ lh.2 (adaptiveStep hn cuts d lh).1 := by
  dsimp [adaptiveStep]; split_ifs with hd
  · exact ⟨le_max_left _ _, max_le (hlh _) (min_le_left _ _)⟩
  · have h := hlh ⟨(d - cuts.length) % n, Nat.mod_lt _ hn⟩; exact ⟨by linarith, by linarith⟩

private theorem adaptiveBounds_le {n : ℕ} (hn : 1 ≤ n) {L U : Fin n → ℝ} (hLU : ∀ i, L i ≤ U i)
    (cuts : List (Fin n × ℝ)) (u : List Bool) (i : Fin n) :
    (adaptiveBounds hn L U cuts u).1 i ≤ (adaptiveBounds hn L U cuts u).2 i := by
  induction u generalizing i with
  | nil => exact hLU i
  | cons b v ih =>
    have hstep := adaptiveStep_bounds hn cuts v.length ih
    cases b <;> dsimp [adaptiveBounds] <;>
      by_cases hi : i = (adaptiveStep hn cuts v.length (adaptiveBounds hn L U cuts v)).1
    · subst hi; simp [hstep.1]
    · simp [hi, ih i]
    · subst hi; simp [hstep.2]
    · simp [hi, ih i]

private theorem cellRegion_cons_subset {n : ℕ} (T : BinaryPartitionTree n)
    (bit : Bool) (u : List Bool) : T.cellRegion (bit :: u) ⊆ T.cellRegion u := by
  cases bit <;> simp only [BinaryPartitionTree.cellRegion_false_cons,
    BinaryPartitionTree.cellRegion_true_cons] <;> exact inter_subset_left

private theorem cellRegion_subset_coordBox {n K : ℕ} (hn : 1 ≤ n)
    {Ω₀ : Set (EuclideanSpace ℝ (Fin n))} {L U : Fin n → ℝ} (hΩ₀ : Ω₀ ⊆ coordBox L U)
    (a b : Fin K → Fin n → ℝ) (u : List Bool) :
    (adaptiveBoxTree hn Ω₀ L U a b).cellRegion u ⊆
      coordBox (adaptiveBounds hn L U (boxFaceCuts a b) u).1
        (adaptiveBounds hn L U (boxFaceCuts a b) u).2 := by
  let T := adaptiveBoxTree hn Ω₀ L U a b
  induction u with
  | nil => simpa [T, adaptiveBoxTree, BinaryPartitionTree.cellRegion_nil, adaptiveBounds] using hΩ₀
  | cons bit v ih =>
    intro x hx; cases bit
    · rw [T.cellRegion_false_cons, mem_inter_iff, (T.split v).mem_leftHalfSpace] at hx
      have hxv := ih hx.1
      have hsplit : x (adaptiveStep hn (boxFaceCuts a b) v.length
          (adaptiveBounds hn L U (boxFaceCuts a b) v)).1 ≤
          (adaptiveStep hn (boxFaceCuts a b) v.length
            (adaptiveBounds hn L U (boxFaceCuts a b) v)).2 := by
        simpa [T, adaptiveBoxTree, EuclideanSpace.inner_single_left] using hx.2
      intro i; dsimp [adaptiveBounds]
      by_cases hi : i = (adaptiveStep hn (boxFaceCuts a b) v.length
          (adaptiveBounds hn L U (boxFaceCuts a b) v)).1
      · subst hi; simp [(hxv _).1, hsplit]
      · simp [hi, (hxv i).1, (hxv i).2]
    · rw [T.cellRegion_true_cons, mem_inter_iff, (T.split v).mem_rightHalfSpace] at hx
      have hxv := ih hx.1
      have hsplit : (adaptiveStep hn (boxFaceCuts a b) v.length
          (adaptiveBounds hn L U (boxFaceCuts a b) v)).2 <
          x (adaptiveStep hn (boxFaceCuts a b) v.length
            (adaptiveBounds hn L U (boxFaceCuts a b) v)).1 := by
        simpa [T, adaptiveBoxTree, EuclideanSpace.inner_single_left] using hx.2
      intro i; dsimp [adaptiveBounds]
      by_cases hi : i = (adaptiveStep hn (boxFaceCuts a b) v.length
          (adaptiveBounds hn L U (boxFaceCuts a b) v)).1
      · subst hi; simp [hsplit.le, (hxv _).2]
      · simp [hi, (hxv i).1, (hxv i).2]

private noncomputable def adaptiveWidth {n : ℕ} (hn : 1 ≤ n) (L U : Fin n → ℝ)
    (cuts : List (Fin n × ℝ)) (u : List Bool) (i : Fin n) : ℝ :=
  (adaptiveBounds hn L U cuts u).2 i - (adaptiveBounds hn L U cuts u).1 i

private theorem adaptiveWidth_cons_le {n : ℕ} (hn : 1 ≤ n) {L U : Fin n → ℝ}
    (hLU : ∀ i, L i ≤ U i) (cuts : List (Fin n × ℝ)) (bit : Bool) (u : List Bool) (i : Fin n) :
    adaptiveWidth hn L U cuts (bit :: u) i ≤ adaptiveWidth hn L U cuts u i := by
  have hstep := adaptiveStep_bounds hn cuts u.length (adaptiveBounds_le hn hLU cuts u)
  cases bit <;> dsimp [adaptiveWidth, adaptiveBounds] <;>
    by_cases hi : i = (adaptiveStep hn cuts u.length (adaptiveBounds hn L U cuts u)).1
  · subst hi; simp; linarith [hstep.2]
  · simp [hi]
  · subst hi; simp; linarith [hstep.1]
  · simp [hi]

private theorem adaptiveWidth_le_drop {n : ℕ} (hn : 1 ≤ n) {L U : Fin n → ℝ}
    (hLU : ∀ i, L i ≤ U i) (cuts : List (Fin n × ℝ)) :
    ∀ (t : ℕ) (u : List Bool) (i : Fin n),
      adaptiveWidth hn L U cuts u i ≤ adaptiveWidth hn L U cuts (u.drop t) i
  | 0, _, _ => by simp
  | _ + 1, [], _ => by simp
  | t + 1, bit :: u, i =>
      (adaptiveWidth_cons_le hn hLU cuts bit u i).trans (adaptiveWidth_le_drop hn hLU cuts t u i)

private theorem adaptiveWidth_cons_eq_half {n : ℕ} (hn : 1 ≤ n) (L U : Fin n → ℝ)
    (cuts : List (Fin n × ℝ)) (bit : Bool) {u : List Bool} (hd : cuts.length ≤ u.length) :
    let c : Fin n := ⟨(u.length - cuts.length) % n, Nat.mod_lt _ hn⟩
    adaptiveWidth hn L U cuts (bit :: u) c = adaptiveWidth hn L U cuts u c / 2 := by
  have hnot : ¬ (u.length < cuts.length) := not_lt.mpr hd
  intro c; cases bit <;> simp [adaptiveWidth, adaptiveBounds, adaptiveStep, hnot, c] <;> ring

private theorem adaptiveWidth_le_geom {n : ℕ} (hn : 1 ≤ n) {L U : Fin n → ℝ}
    (hLU : ∀ i, L i ≤ U i) (cuts : List (Fin n × ℝ)) :
    ∀ (m : ℕ) {u : List Bool}, cuts.length + m * n ≤ u.length → ∀ i : Fin n,
      adaptiveWidth hn L U cuts u i ≤ (∑ j : Fin n, (U j - L j)) * (1 / 2 : ℝ) ^ m
  | 0, u, _, i => by
      have hdrop := adaptiveWidth_le_drop hn hLU cuts u.length u i; rw [List.drop_length] at hdrop
      have hle := Finset.single_le_sum (fun j _ ↦ sub_nonneg.mpr (hLU j)) (Finset.mem_univ i)
      simpa [adaptiveWidth, adaptiveBounds] using hdrop.trans hle
  | m + 1, u, hlen, i => by
      let d : ℕ := cuts.length + m * n + i.1
      have hd_lt : d + 1 ≤ u.length := by
        have hi := i.2
        calc d + 1 ≤ cuts.length + m * n + n := by dsimp [d]; omega
          _ = cuts.length + (m + 1) * n := by ring
          _ ≤ u.length := hlen
      let t : ℕ := u.length - (d + 1)
      have hdrop_len : (u.drop t).length = d + 1 := by rw [List.length_drop]; omega
      cases hdrop_eq : u.drop t with
      | nil => rw [hdrop_eq] at hdrop_len; simp at hdrop_len
      | cons bit w =>
          have hw_len : w.length = d := by rw [hdrop_eq, List.length_cons] at hdrop_len; omega
          have hd_cuts : cuts.length ≤ w.length := by dsimp [d] at hw_len; omega
          have hc_eq : (⟨(w.length - cuts.length) % n, Nat.mod_lt _ hn⟩ : Fin n) = i := by
            ext; dsimp
            have hsub : w.length - cuts.length = m * n + i.1 := by dsimp [d] at hw_len; omega
            rw [hsub, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt i.2]
          have h1 : adaptiveWidth hn L U cuts u i ≤ adaptiveWidth hn L U cuts (bit :: w) i := by
            simpa [hdrop_eq] using adaptiveWidth_le_drop hn hLU cuts t u i
          have h2 : adaptiveWidth hn L U cuts (bit :: w) i =
              adaptiveWidth hn L U cuts w i / 2 := by
            simpa [hc_eq] using adaptiveWidth_cons_eq_half hn L U cuts bit hd_cuts
          have h3 : adaptiveWidth hn L U cuts w i ≤
              (∑ j : Fin n, (U j - L j)) * (1 / 2 : ℝ) ^ m :=
            adaptiveWidth_le_geom hn hLU cuts m (by dsimp [d] at hw_len; omega) i
          calc adaptiveWidth hn L U cuts u i ≤ adaptiveWidth hn L U cuts w i / 2 := h1.trans_eq h2
            _ ≤ ((∑ j : Fin n, (U j - L j)) * (1 / 2 : ℝ) ^ m) / 2 := by linarith
            _ = (∑ j : Fin n, (U j - L j)) * (1 / 2 : ℝ) ^ (m + 1) := by ring

private theorem adaptiveBoxTree_isAxisAligned {n K : ℕ} (hn : 1 ≤ n)
    (Ω₀ : Set (EuclideanSpace ℝ (Fin n))) (L U : Fin n → ℝ) (a b : Fin K → Fin n → ℝ) :
    (adaptiveBoxTree hn Ω₀ L U a b).IsAxisAligned := by
  rw [BinaryPartitionTree.isAxisAligned_iff]
  exact fun u ↦ ⟨(adaptiveStep hn (boxFaceCuts a b) u.length
    (adaptiveBounds hn L U (boxFaceCuts a b) u)).1, Or.inl rfl⟩

private theorem adaptiveBoxTree_isRefining {n K : ℕ} (hn : 1 ≤ n)
    {Ω₀ : Set (EuclideanSpace ℝ (Fin n))} {L U : Fin n → ℝ}
    (hLU : ∀ i, L i ≤ U i) (hΩ₀ : Ω₀ ⊆ coordBox L U) (a b : Fin K → Fin n → ℝ) :
    (adaptiveBoxTree hn Ω₀ L U a b).IsRefining := by
  let T := adaptiveBoxTree hn Ω₀ L U a b; let cuts := boxFaceCuts a b
  let W : ℝ := ∑ j : Fin n, (U j - L j)
  have hW_nonneg : 0 ≤ W := Finset.sum_nonneg fun j _ ↦ sub_nonneg.mpr (hLU j)
  rw [BinaryPartitionTree.isRefining_iff]
  refine ⟨(isCompact_coordBox L U).isBounded.subset hΩ₀, ?_⟩
  have hdiv : Tendsto (fun k : ℕ ↦ (k - cuts.length) / n) atTop atTop :=
    tendsto_atTop_atTop.mpr fun M ↦ ⟨cuts.length + M * n, fun k hk ↦
      (Nat.mul_div_cancel M hn).symm.trans_le (Nat.div_le_div_right (by omega))⟩
  have hpow := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
    (by norm_num) (by norm_num)).comp hdiv
  have hbound : Tendsto (fun k ↦ Real.sqrt n * (W * (1 / 2 : ℝ) ^ ((k - cuts.length) / n)))
      atTop (nhds 0) := by simpa using (hpow.const_mul W).const_mul (Real.sqrt n)
  refine squeeze_zero' (Filter.Eventually.of_forall fun k ↦ ?_) ?_ hbound
  · rw [BinaryPartitionTree.meshSize_def]; obtain ⟨u, hu⟩ := levelNodes_nonempty k
    exact Metric.diam_nonneg.trans (Finset.le_sup' (fun v ↦ Metric.diam (T.cellRegion v)) hu)
  · filter_upwards [eventually_ge_atTop cuts.length] with k hk
    rw [BinaryPartitionTree.meshSize_def]
    refine Finset.sup'_le (levelNodes_nonempty k) _ fun u hu ↦ ?_
    have hlen : u.length = k := mem_levelNodes.mp hu
    have hm_le : cuts.length + ((k - cuts.length) / n) * n ≤ u.length := by
      have hmul := Nat.div_mul_le_self (k - cuts.length) n; omega
    exact diam_subset_coordBox_le (cellRegion_subset_coordBox hn hΩ₀ a b u) (by positivity)
      (fun i ↦ adaptiveWidth_le_geom hn hLU cuts _ hm_le i)

/-! ### Cut Isolation, Vanishing Deep Detail Wavelets, and Lemma 3.2 -/

private theorem cellRegion_cut_dichotomy {n K : ℕ} (hn : 1 ≤ n)
    {Ω₀ : Set (EuclideanSpace ℝ (Fin n))} {L U : Fin n → ℝ} (hΩ₀ : Ω₀ ⊆ coordBox L U)
    (a b : Fin K → Fin n → ℝ) {d : ℕ} (hd : d < (boxFaceCuts a b).length) :
    ∀ {v : List Bool}, d < v.length →
      ((∀ x ∈ (adaptiveBoxTree hn Ω₀ L U a b).cellRegion v, x ((boxFaceCuts a b)[d]).1 ≤
          ((boxFaceCuts a b)[d]).2) ∨
        (∀ x ∈ (adaptiveBoxTree hn Ω₀ L U a b).cellRegion v,
          ((boxFaceCuts a b)[d]).2 < x ((boxFaceCuts a b)[d]).1))
  | [], hv => by simp at hv
  | bit :: u, hv => by
      let T := adaptiveBoxTree hn Ω₀ L U a b; let cuts := boxFaceCuts a b
      have hsub := cellRegion_cons_subset T bit u
      rw [List.length_cons] at hv
      rcases Nat.lt_succ_iff_lt_or_eq.mp hv with hlt | rfl
      · exact (cellRegion_cut_dichotomy hn hΩ₀ a b hd hlt).imp
          (fun h x hx ↦ h x (hsub hx)) (fun h x hx ↦ h x (hsub hx))
      · let p := cuts[u.length]; let lh := adaptiveBounds hn L U cuts u
        have hbox := cellRegion_subset_coordBox hn hΩ₀ a b u
        rcases lt_or_ge p.2 (lh.1 p.1) with hlt | hge
        · exact Or.inr fun x hx ↦ hlt.trans_le (hbox (hsub hx) p.1).1
        · rcases le_or_gt (lh.2 p.1) p.2 with hhi | hmid
          · exact Or.inl fun x hx ↦ ((hbox (hsub hx)) p.1).2.trans hhi
          · have hstep_eq : adaptiveStep hn cuts u.length lh = p := by
              ext <;> simp [adaptiveStep, hd, p, cuts, min_eq_right hmid.le, max_eq_right hge]
            cases bit
            · refine Or.inl fun x hx ↦ ?_
              rw [T.cellRegion_false_cons, mem_inter_iff, (T.split u).mem_leftHalfSpace] at hx
              simpa [T, adaptiveBoxTree, cuts, lh, hstep_eq, EuclideanSpace.inner_single_left]
                using hx.2
            · refine Or.inr fun x hx ↦ ?_
              rw [T.cellRegion_true_cons, mem_inter_iff, (T.split u).mem_rightHalfSpace] at hx
              simpa [T, adaptiveBoxTree, cuts, lh, hstep_eq, EuclideanSpace.inner_single_left]
                using hx.2

private theorem cellRegion_subset_or_volume_inter_eq_zero {n K : ℕ} (hn : 1 ≤ n)
    {Ω₀ : Set (EuclideanSpace ℝ (Fin n))} {L U : Fin n → ℝ} (hΩ₀ : Ω₀ ⊆ coordBox L U)
    (a b : Fin K → Fin n → ℝ) {v : List Bool} (hv : 2 * n * K ≤ v.length) (k : Fin K) :
    (adaptiveBoxTree hn Ω₀ L U a b).cellRegion v ⊆ coordBox (a k) (b k) ∨
      volume ((adaptiveBoxTree hn Ω₀ L U a b).cellRegion v ∩ coordBox (a k) (b k)) = 0 := by
  let T := adaptiveBoxTree hn Ω₀ L U a b
  have hv_cuts : (boxFaceCuts a b).length ≤ v.length := (length_boxFaceCuts a b).trans_le hv
  have hlower : ∀ i : Fin n,
      (∀ x ∈ T.cellRegion v, x i ≤ a k i) ∨ (∀ x ∈ T.cellRegion v, a k i < x i) := fun i ↦ by
    obtain ⟨d, hd, hget⟩ := List.mem_iff_getElem.mp (mem_boxFaceCuts a b k i).1
    simpa [hget] using cellRegion_cut_dichotomy hn hΩ₀ a b hd (hd.trans_le hv_cuts)
  have hupper : ∀ i : Fin n,
      (∀ x ∈ T.cellRegion v, x i ≤ b k i) ∨ (∀ x ∈ T.cellRegion v, b k i < x i) := fun i ↦ by
    obtain ⟨d, hd, hget⟩ := List.mem_iff_getElem.mp (mem_boxFaceCuts a b k i).2
    simpa [hget] using cellRegion_cut_dichotomy hn hΩ₀ a b hd (hd.trans_le hv_cuts)
  by_cases hall : ∀ i : Fin n,
      (∀ x ∈ T.cellRegion v, a k i < x i) ∧ (∀ x ∈ T.cellRegion v, x i ≤ b k i)
  · exact Or.inl fun x hx i ↦ ⟨((hall i).1 x hx).le, (hall i).2 x hx⟩
  · push Not at hall; obtain ⟨i, hi⟩ := hall
    by_cases ha : ∀ x ∈ T.cellRegion v, a k i < x i
    · obtain ⟨y, hy, hby⟩ := hi ha
      have hb_gt := (hupper i).resolve_left fun h ↦ not_lt_of_ge (h y hy) hby
      have hempty : T.cellRegion v ∩ coordBox (a k) (b k) = ∅ :=
        eq_empty_iff_forall_notMem.mpr fun x ⟨hxv, hxb⟩ ↦
          lt_irrefl _ ((hb_gt x hxv).trans_le (hxb i).2)
      exact Or.inr (by rw [hempty, measure_empty])
    · have ha_le : ∀ x ∈ T.cellRegion v, x i ≤ a k i := (hlower i).resolve_right ha
      have hsub_deg : T.cellRegion v ∩ coordBox (a k) (b k) ⊆
          coordBox (a k) (Function.update (b k) i (a k i)) := fun x ⟨hxv, hxb⟩ j ↦ by
        by_cases hj : j = i
        · subst hj; simpa using le_antisymm (ha_le x hxv) (hxb j).1
        · simp [hj, (hxb j).1, (hxb j).2]
      exact Or.inr (measure_mono_null hsub_deg (volume_coordBox_eq_zero_of_eq (i := i) (by simp)))

private theorem exists_ae_const_on_cellRegion {n K : ℕ} {E : Type*} [AddCommMonoid E] (hn : 1 ≤ n)
    {Ω₀ : Set (EuclideanSpace ℝ (Fin n))} {L U : Fin n → ℝ} (hΩ₀ : Ω₀ ⊆ coordBox L U)
    {a b : Fin K → Fin n → ℝ}
    (hdisj : Pairwise (fun j k ↦ Disjoint (coordBox (a j) (b j)) (coordBox (a k) (b k))))
    (c : Fin K → E) {v : List Bool} (hv : 2 * n * K ≤ v.length) :
    ∃ val : E, ∀ᵐ x ∂volume, x ∈ (adaptiveBoxTree hn Ω₀ L U a b).cellRegion v →
      (∑ k : Fin K, (coordBox (a k) (b k)).indicator (fun _ ↦ c k) x) = val := by
  let T := adaptiveBoxTree hn Ω₀ L U a b
  by_cases hex : ∃ k₀ : Fin K, T.cellRegion v ⊆ coordBox (a k₀) (b k₀)
  · rcases hex with ⟨k₀, hk₀⟩; refine ⟨c k₀, Filter.Eventually.of_forall fun x hxv ↦ ?_⟩
    rw [Finset.sum_eq_single k₀]
    · simp [hk₀ hxv]
    · intro k _ hk; simp [Disjoint.notMem_of_mem_left (hdisj hk.symm) (hk₀ hxv)]
    · simp
  · have hnull : ∀ k : Fin K, volume (T.cellRegion v ∩ coordBox (a k) (b k)) = 0 := fun k ↦
      (cellRegion_subset_or_volume_inter_eq_zero hn hΩ₀ a b hv k).resolve_left fun h ↦ hex ⟨k, h⟩
    refine ⟨0, ?_⟩
    filter_upwards [compl_mem_ae_iff.mpr (measure_iUnion_null hnull)] with x hx_not hxv
    exact Finset.sum_eq_zero fun k _ ↦
      indicator_of_notMem (fun hxk ↦ hx_not (mem_iUnion.mpr ⟨k, hxv, hxk⟩)) _

private theorem eventually_finset_all {ι α : Type*} {l : Filter α} (s : Finset ι)
    {P : ι → α → Prop} (h : ∀ i ∈ s, ∀ᶠ x in l, P i x) : ∀ᶠ x in l, ∀ i ∈ s, P i x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact Filter.Eventually.of_forall fun _ _ hi ↦ (Finset.notMem_empty _ hi).elim
  | insert a s _ ih =>
    filter_upwards [h a (Finset.mem_insert_self a s),
      ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi)] with x ha hs i hi
    exact (Finset.mem_insert.mp hi).elim (fun hia ↦ hia ▸ ha) (hs i)

/-- Banach-space adaptive tree theorem on any bounded measurable root domain `Ω₀ ⊆ ℝ^n` (`1 ≤ n`)
containing pairwise disjoint axis-parallel boxes `B_k`. -/
theorem exists_adaptiveTree_of_disjoint_boxes {n K : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (hn : 1 ≤ n)
    {Ω₀ : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ₀_meas : MeasurableSet Ω₀) (hΩ₀_bdd : Bornology.IsBounded Ω₀)
    {B : Fin K → Set (EuclideanSpace ℝ (Fin n))} (hB : ∀ k, IsAxisParallelBox (B k))
    (hsub : ∀ k, B k ⊆ Ω₀) (hdisj : Pairwise (fun j k ↦ Disjoint (B j) (B k))) (c : Fin K → E) :
    let f : EuclideanSpace ℝ (Fin n) → E := fun x ↦ ∑ k : Fin K, (B k).indicator (fun _ ↦ c k) x
    ∃ (T : BinaryPartitionTree n) (N₁ : ℕ),
      T.root = Ω₀ ∧ T.IsAxisAligned ∧ T.IsRefining ∧
      (∀ w : List Bool, N₁ < w.length → waveletL2Norm f T w = 0) ∧
      (∀ k : ℕ, N₁ ≤ k → ∀ᵐ x ∂volume,
        fatherWavelet f T x +
          ∑ m ∈ Finset.range k, ∑ u ∈ levelNodes m,
            (detailWavelet f T (false :: u) x + detailWavelet f T (true :: u) x) = f x) ∧
      (∀ τ : ℝ, 0 < τ → treeTauSparsity f T τ < ⊤) ∧
      transitionIndex f (fun _ : Fin 1 ↦ T) = 0 := by
  obtain ⟨R, hR_sub⟩ := hΩ₀_bdd.subset_closedBall 0
  let M : ℝ := max R 0
  let L : Fin n → ℝ := fun _ ↦ -M
  let U : Fin n → ℝ := fun _ ↦ M
  have hM : 0 ≤ M := le_max_right R 0
  have hLU : ∀ i, L i ≤ U i := fun _ ↦ by dsimp [L, U]; linarith
  have hΩ₀_box : Ω₀ ⊆ coordBox L U := fun x hx i ↦ by
    have hball : dist x 0 ≤ M := (Metric.mem_closedBall.mp (hR_sub hx)).trans (le_max_left R 0)
    rw [dist_zero_right] at hball
    have hi : |x i| ≤ M := by
      simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le x i).trans hball
    exact abs_le.mp hi
  choose a b _ hB_eq using fun k ↦ isAxisParallelBox_iff.mp (hB k)
  have hB_box : ∀ k, B k = coordBox (a k) (b k) := hB_eq
  have hdisj' : Pairwise (fun j k ↦ Disjoint (coordBox (a j) (b j)) (coordBox (a k) (b k))) :=
    fun j k hjk ↦ by dsimp; rw [← hB_box j, ← hB_box k]; exact hdisj hjk
  let f : EuclideanSpace ℝ (Fin n) → E := fun x ↦ ∑ k : Fin K, (B k).indicator (fun _ ↦ c k) x
  let g : EuclideanSpace ℝ (Fin n) → E := fun x ↦
    ∑ k : Fin K, (coordBox (a k) (b k)).indicator (fun _ ↦ c k) x
  have hfg : f = g := funext fun x ↦ Finset.sum_congr rfl fun k _ ↦ by rw [hB_box k]
  let T := adaptiveBoxTree hn Ω₀ L U a b
  have hroot_fin : volume T.root < ⊤ := (measure_mono hΩ₀_box).trans_lt (volume_coordBox_lt_top L U)
  have hfin_node (u : List Bool) : volume (T.cellRegion u) ≠ ⊤ :=
    ((measure_mono (T.cellRegion_subset_root u)).trans_lt hroot_fin).ne
  have hzero : ∀ w : List Bool, 2 * n * K < w.length → waveletL2Norm f T w = 0 := by
    intro w hw; cases w with
    | nil => simp at hw
    | cons bit v =>
      rw [hfg, waveletL2Norm_cons]
      by_cases hvol : volume (T.cellRegion (bit :: v)) = 0
      · rw [measureReal_def, hvol, ENNReal.toReal_zero, Real.sqrt_zero, mul_zero]
      · have hvol_v : volume (T.cellRegion v) ≠ 0 :=
          fun hz ↦ hvol (measure_mono_null (cellRegion_cons_subset T bit v) hz)
        obtain ⟨val, hae⟩ :=
          exists_ae_const_on_cellRegion hn hΩ₀_box hdisj' c (Nat.lt_succ_iff.mp hw)
        have hae_c : ∀ᵐ x ∂volume, x ∈ T.cellRegion (bit :: v) → g x = val := by
          filter_upwards [hae] with x hx hxc using hx (cellRegion_cons_subset T bit v hxc)
        have hm1 := cellMean_eq_of_ae_const (T.measurableSet_cellRegion hΩ₀_meas (bit :: v))
          hvol (hfin_node (bit :: v)) hae_c
        have hm2 := cellMean_eq_of_ae_const (T.measurableSet_cellRegion hΩ₀_meas v)
          hvol_v (hfin_node v) hae
        change ‖cellMean g (T.cellRegion (bit :: v)) - cellMean g (T.cellRegion v)‖ * _ = 0
        rw [hm1, hm2, sub_self, norm_zero, zero_mul]
  let S : Finset (List Bool) := (Finset.range (2 * n * K + 1)).biUnion levelNodes
  have hfin_supp : {u : {u : List Bool // u ≠ []} | waveletL2Norm f T u.1 ≠ 0}.Finite := by
    refine (S.finite_toSet.preimage Subtype.val_injective.injOn).subset fun u hu ↦ ?_
    have hle : u.1.length ≤ 2 * n * K := not_lt.mp fun hgt ↦ hu (hzero u.1 hgt)
    exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr
      ⟨u.1.length, Finset.mem_range.mpr (Nat.lt_succ_of_le hle), mem_levelNodes.mpr rfl⟩)
  refine ⟨T, 2 * n * K, rfl, adaptiveBoxTree_isAxisAligned hn Ω₀ L U a b,
    adaptiveBoxTree_isRefining hn hLU hΩ₀_box a b, hzero, fun k hk ↦ ?_,
    fun τ hτ ↦ treeTauSparsity_lt_top_of_finite_support hfin_supp hτ,
    transitionIndex_eq_zero_of_finite_support fun _ ↦ hfin_supp⟩
  have hcell : ∀ v ∈ levelNodes k, ∀ᵐ x ∂volume, x ∈ T.cellRegion v →
      (∑ u ∈ levelNodes k, (T.cellRegion u).indicator (fun _ ↦ cellMean g (T.cellRegion u)) x) =
        g x := fun v hv ↦ by
    by_cases hvol : volume (T.cellRegion v) = 0
    · filter_upwards [compl_mem_ae_iff.mpr hvol] with x hx_not hxv using (hx_not hxv).elim
    · obtain ⟨val, hae⟩ := exists_ae_const_on_cellRegion hn hΩ₀_box hdisj' c
        (hk.trans_eq (mem_levelNodes.mp hv).symm)
      have hm := cellMean_eq_of_ae_const (T.measurableSet_cellRegion hΩ₀_meas v)
        hvol (hfin_node v) hae
      filter_upwards [hae] with x hx hxv
      rw [sum_levelNodes_indicator_cellMean_of_mem g T hv hxv, hm, ← hx hxv]
  filter_upwards [eventually_finset_all (levelNodes k) hcell] with x hx
  change fatherWavelet f T x +
    ∑ m ∈ Finset.range k, ∑ u ∈ levelNodes m,
      (detailWavelet f T (false :: u) x + detailWavelet f T (true :: u) x) = f x
  rw [hfg, fatherWavelet_add_sum_detailWavelet]
  by_cases hxΩ₀ : x ∈ Ω₀
  · have hxU : x ∈ ⋃ v ∈ levelNodes k, T.cellRegion v := by
      rw [T.biUnion_levelNodes_cellRegion k]; exact hxΩ₀
    obtain ⟨v, hv, hxv⟩ := mem_iUnion₂.mp hxU; exact hx v hv hxv
  · have hL : (∑ u ∈ levelNodes k,
        (T.cellRegion u).indicator (fun _ ↦ cellMean g (T.cellRegion u)) x) = 0 :=
      Finset.sum_eq_zero fun u _ ↦ indicator_of_notMem
        (fun hxu ↦ hxΩ₀ (T.cellRegion_subset_root u hxu)) _
    have hR : g x = 0 := by
      rw [← hfg]
      exact Finset.sum_eq_zero fun j _ ↦ indicator_of_notMem (fun hxj ↦ hxΩ₀ (hsub j hxj)) _
    rw [hL, hR]

/-- Finite-depth almost-everywhere continuum wavelet reconstruction on `volume.restrict Ω₀` for
pairwise disjoint axis-parallel boxes `B_k ⊆ Ω₀` inside a bounded measurable root domain
`Ω₀ ⊆ ℝ^n` (`1 ≤ n`). -/
theorem exists_adaptiveTree_ae_restrict_of_disjoint_boxes {n K : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (hn : 1 ≤ n)
    {Ω₀ : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ₀_meas : MeasurableSet Ω₀) (hΩ₀_bdd : Bornology.IsBounded Ω₀)
    {B : Fin K → Set (EuclideanSpace ℝ (Fin n))} (hB : ∀ k, IsAxisParallelBox (B k))
    (hsub : ∀ k, B k ⊆ Ω₀) (hdisj : Pairwise (fun j k ↦ Disjoint (B j) (B k))) (c : Fin K → E) :
    let f : EuclideanSpace ℝ (Fin n) → E := fun x ↦ ∑ k : Fin K, (B k).indicator (fun _ ↦ c k) x
    ∃ (T : BinaryPartitionTree n) (N₁ : ℕ),
      T.root = Ω₀ ∧ T.IsAxisAligned ∧ T.IsRefining ∧
      (∀ k : ℕ, N₁ ≤ k → ∀ᵐ x ∂(volume.restrict Ω₀),
        fatherWavelet f T x +
          ∑ m ∈ Finset.range k, ∑ u ∈ levelNodes m,
            (detailWavelet f T (false :: u) x + detailWavelet f T (true :: u) x) = f x) ∧
      (∀ τ : ℝ, 0 < τ → treeTauSparsity f T τ < ⊤) ∧
      transitionIndex f (fun _ : Fin 1 ↦ T) = 0 := by
  obtain ⟨T, N₁, hroot, haxis, href, _, hrec, hfin, hidx⟩ :=
    exists_adaptiveTree_of_disjoint_boxes hn hΩ₀_meas hΩ₀_bdd hB hsub hdisj c
  exact ⟨T, N₁, hroot, haxis, href, fun k hk ↦ ae_restrict_of_ae (hrec k hk), hfin, hidx⟩

/-- Lemma 3.2 (``): for `f = ∑_{k=1}^K c_k 1_{B_k}` supported on
pairwise disjoint axis-parallel cubes `B_k` inside a bounded measurable root domain `Ω₀ ⊆ ℝ^n`
(`1 ≤ n`, covering arbitrary bounded convex domains), there exists a refining axis-aligned
partition tree `T` of `Ω₀` with `N_τ(f, T) < ∞` for every `τ ∈ (0, 2)` and transition index
`τ* = 0`. -/
theorem exists_adaptiveTree_tauSparsity_lt_top {n K : ℕ} (hn : 1 ≤ n)
    {Ω₀ : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ₀_meas : MeasurableSet Ω₀) (hΩ₀_bdd : Bornology.IsBounded Ω₀)
    {B : Fin K → Set (EuclideanSpace ℝ (Fin n))} (hB : ∀ k, IsAxisParallelCube (B k))
    (hsub : ∀ k, B k ⊆ Ω₀) (hdisj : Pairwise (fun j k ↦ Disjoint (B j) (B k))) (c : Fin K → ℝ) :
    ∃ T : BinaryPartitionTree n,
      T.root = Ω₀ ∧ T.IsAxisAligned ∧ T.IsRefining ∧
      (∀ τ ∈ Ioo (0 : ℝ) 2,
        treeTauSparsity (fun x ↦ ∑ k : Fin K, (B k).indicator (fun _ ↦ c k) x) T τ < ⊤) ∧
      transitionIndex (fun x ↦ ∑ k : Fin K, (B k).indicator (fun _ ↦ c k) x)
        (fun _ : Fin 1 ↦ T) = 0 := by
  obtain ⟨T, _, hroot, haxis, href, _, _, hfin, hidx⟩ :=
    exists_adaptiveTree_of_disjoint_boxes hn hΩ₀_meas hΩ₀_bdd
      (fun k ↦ (hB k).isAxisParallelBox) hsub hdisj c
  exact ⟨T, hroot, haxis, href, fun τ hτ ↦ hfin τ hτ.1, hidx⟩

/-- Compact-domain specialization of Lemma 3.2 (covering arbitrary compact convex root domains
`Ω₀ ⊆ ℝ^n` such as closed balls, ellipsoids, or simplices). -/
theorem exists_adaptiveTree_isCompact_tauSparsity_lt_top {n K : ℕ} (hn : 1 ≤ n)
    {Ω₀ : Set (EuclideanSpace ℝ (Fin n))} (hΩ₀ : IsCompact Ω₀)
    {B : Fin K → Set (EuclideanSpace ℝ (Fin n))} (hB : ∀ k, IsAxisParallelCube (B k))
    (hsub : ∀ k, B k ⊆ Ω₀) (hdisj : Pairwise (fun j k ↦ Disjoint (B j) (B k))) (c : Fin K → ℝ) :
    ∃ T : BinaryPartitionTree n,
      T.root = Ω₀ ∧ T.IsAxisAligned ∧ T.IsRefining ∧
      (∀ τ ∈ Ioo (0 : ℝ) 2,
        treeTauSparsity (fun x ↦ ∑ k : Fin K, (B k).indicator (fun _ ↦ c k) x) T τ < ⊤) ∧
      transitionIndex (fun x ↦ ∑ k : Fin K, (B k).indicator (fun _ ↦ c k) x)
        (fun _ : Fin 1 ↦ T) = 0 :=
  exists_adaptiveTree_tauSparsity_lt_top hn hΩ₀.isClosed.measurableSet hΩ₀.isBounded
    hB hsub hdisj c

/-- Specialization of Lemma 3.2 to the unit cube `Ω₀ = [0, 1]^n` (`1 ≤ n`). -/
theorem exists_adaptiveTree_unitCube_tauSparsity_lt_top {n K : ℕ} (hn : 1 ≤ n)
    {B : Fin K → Set (EuclideanSpace ℝ (Fin n))} (hB : ∀ k, IsAxisParallelCube (B k))
    (hsub : ∀ k, B k ⊆ unitCube n) (hdisj : Pairwise (fun j k ↦ Disjoint (B j) (B k)))
    (c : Fin K → ℝ) :
    ∃ T : BinaryPartitionTree n,
      T.root = unitCube n ∧ T.IsAxisAligned ∧ T.IsRefining ∧
      (∀ τ ∈ Ioo (0 : ℝ) 2,
        treeTauSparsity (fun x ↦ ∑ k : Fin K, (B k).indicator (fun _ ↦ c k) x) T τ < ⊤) ∧
      transitionIndex (fun x ↦ ∑ k : Fin K, (B k).indicator (fun _ ↦ c k) x)
        (fun _ : Fin 1 ↦ T) = 0 :=
  exists_adaptiveTree_tauSparsity_lt_top hn (isAxisParallelBox_unitCube n).measurableSet
    (isAxisParallelBox_unitCube n).isBounded hB hsub hdisj c

/-! ### Concrete Non-Vacuity Witness on `[0, 1]^2` -/

/-- Intended-domain non-vacuity witness on `unitCube 2`: the disjoint squares `[1/8, 3/8]^2` and
`[5/8, 7/8]^2` in `[0, 1]^2` with weights `![1, -1]` jointly satisfy all hypotheses of Lemma 3.2,
realize distinct cell means `1` and `-1`, and admit a refining axis-aligned adaptive tree with at
least one nonzero detail wavelet, finite `τ`-sparsity on `(0, 2)`, and `τ* = 0`. -/
theorem nonvacuity_adaptiveTree_unitCube_two :
    let B : Fin 2 → Set (EuclideanSpace ℝ (Fin 2)) :=
      ![{x | ∀ i, x i ∈ Icc (1 / 8 : ℝ) (3 / 8)}, {x | ∀ i, x i ∈ Icc (5 / 8 : ℝ) (7 / 8)}]
    let c : Fin 2 → ℝ := ![1, -1]
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ ∑ k : Fin 2, (B k).indicator (fun _ ↦ c k) x
    IsAxisParallelBox (unitCube 2) ∧
      (∀ k : Fin 2, IsAxisParallelCube (B k)) ∧
      (∀ k : Fin 2, B k ⊆ unitCube 2) ∧
      Pairwise (fun j k ↦ Disjoint (B j) (B k)) ∧
      cellMean f (B 0) = 1 ∧ cellMean f (B 1) = -1 ∧
      ∃ T : BinaryPartitionTree 2,
        T.root = unitCube 2 ∧ T.IsAxisAligned ∧ T.IsRefining ∧
        (∃ u : List Bool, waveletL2Norm f T u ≠ 0) ∧
        (∀ τ ∈ Ioo (0 : ℝ) 2, treeTauSparsity f T τ < ⊤) ∧
        transitionIndex f (fun _ : Fin 1 ↦ T) = 0 := by
  let B : Fin 2 → Set (EuclideanSpace ℝ (Fin 2)) :=
    ![{x | ∀ i, x i ∈ Icc (1 / 8 : ℝ) (3 / 8)}, {x | ∀ i, x i ∈ Icc (5 / 8 : ℝ) (7 / 8)}]
  let c : Fin 2 → ℝ := ![1, -1]
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ ∑ k : Fin 2, (B k).indicator (fun _ ↦ c k) x
  have hB : ∀ k : Fin 2, IsAxisParallelCube (B k) := fun k ↦ by
    fin_cases k
    · exact isAxisParallelCube_iff.mpr ⟨fun _ ↦ 1 / 8, 1 / 4, by norm_num, by ext x; norm_num [B]⟩
    · exact isAxisParallelCube_iff.mpr ⟨fun _ ↦ 5 / 8, 1 / 4, by norm_num, by ext x; norm_num [B]⟩
  have hsub : ∀ k : Fin 2, B k ⊆ unitCube 2 := fun k x hx ↦ by
    rw [mem_unitCube]; intro i; fin_cases k
    · have hi : (1 / 8 : ℝ) ≤ x i ∧ x i ≤ 3 / 8 := hx i; exact ⟨by linarith, by linarith⟩
    · have hi : (5 / 8 : ℝ) ≤ x i ∧ x i ≤ 7 / 8 := hx i; exact ⟨by linarith, by linarith⟩
  have hdisj : Pairwise (fun j k ↦ Disjoint (B j) (B k)) := by
    have hd01 : Disjoint (B 0) (B 1) := disjoint_left.mpr fun x hx0 hx1 ↦ by
      have h0 : (1 / 8 : ℝ) ≤ x 0 ∧ x 0 ≤ 3 / 8 := hx0 0
      have h1 : (5 / 8 : ℝ) ≤ x 0 ∧ x 0 ≤ 7 / 8 := hx1 0; linarith
    intro j k hjk; fin_cases j <;> fin_cases k
    · exact absurd rfl hjk
    · exact hd01
    · exact hd01.symm
    · exact absurd rfl hjk
  have hm (k : Fin 2) : cellMean f (B k) = c k :=
    cellMean_sum_indicator_of_disjoint hdisj c (hB k).isAxisParallelBox.measurableSet
      (hB k).volume_pos_and_lt_top.1.ne' (hB k).volume_pos_and_lt_top.2.ne
  have hm0 : cellMean f (B 0) = 1 := hm 0
  have hm1 : cellMean f (B 1) = -1 := hm 1
  obtain ⟨T, N₁, hroot, haxis, href, _, hrec, hfin, hidx⟩ :=
    exists_adaptiveTree_of_disjoint_boxes (by decide) (isAxisParallelBox_unitCube 2).measurableSet
      (isAxisParallelBox_unitCube 2).isBounded
      (fun k ↦ (hB k).isAxisParallelBox) hsub hdisj c
  have hroot_fin : volume T.root < ⊤ :=
    hroot ▸ (isAxisParallelCube_unitCube 2).volume_pos_and_lt_top.2
  have hne : ∃ u : List Bool, waveletL2Norm f T u ≠ 0 := by
    by_contra! hall
    have hdet_ae : ∀ w : List Bool, ∀ᵐ x ∂volume, detailWavelet f T w x = 0 := fun w ↦ by
      cases w with
      | nil => simp
      | cons bit u =>
        by_cases hvol : volume (T.cellRegion (bit :: u)) = 0
        · filter_upwards [compl_mem_ae_iff.mpr hvol] with x hx_not
          rw [detailWavelet_cons, indicator_of_notMem hx_not]
        · have hfin_u :=
            ((measure_mono (T.cellRegion_subset_root (bit :: u))).trans_lt hroot_fin).ne
          have hsq := (Real.sqrt_pos.mpr (ENNReal.toReal_pos hvol hfin_u)).ne'
          have hz := hall (bit :: u); rw [waveletL2Norm_cons, mul_eq_zero] at hz
          have hmean_eq := norm_eq_zero.mp (hz.resolve_right hsq)
          exact Filter.Eventually.of_forall fun x ↦ by simp [hmean_eq]
    let S : Finset (List Bool) := (Finset.range (N₁ + 1)).biUnion levelNodes
    have hS_ae := eventually_finset_all S fun w _ ↦ hdet_ae w
    have hf_ae : ∀ᵐ x ∂volume, f x = fatherWavelet f T x := by
      filter_upwards [hrec N₁ le_rfl, hS_ae] with x h1 hS
      have hsum : (∑ m ∈ Finset.range N₁, ∑ u ∈ levelNodes m,
          (detailWavelet f T (false :: u) x + detailWavelet f T (true :: u) x)) = 0 :=
        Finset.sum_eq_zero fun m hm ↦ Finset.sum_eq_zero fun u hu ↦ by
          have hmem (b : Bool) : b :: u ∈ S := Finset.mem_biUnion.mpr
            ⟨m + 1, Finset.mem_range.mpr (Nat.succ_lt_succ (Finset.mem_range.mp hm)),
              mem_levelNodes.mpr (by simp [mem_levelNodes.mp hu])⟩
          rw [hS _ (hmem false), hS _ (hmem true), add_zero]
      change fatherWavelet f T x + _ = f x at h1; rw [hsum, add_zero] at h1; exact h1.symm
    have hc (k : Fin 2) : cellMean f (B k) = cellMean f T.root := by
      refine cellMean_eq_of_ae_const (hB k).isAxisParallelBox.measurableSet
        (hB k).volume_pos_and_lt_top.1.ne' (hB k).volume_pos_and_lt_top.2.ne ?_
      filter_upwards [hf_ae] with x hx hxk
      rw [hx, fatherWavelet_apply, indicator_of_mem (hroot.symm ▸ hsub k hxk)]
    linarith [hm0, hm1, hc 0, hc 1]
  exact ⟨isAxisParallelBox_unitCube 2, hB, hsub, hdisj, hm0, hm1,
    T, hroot, haxis, href, hne, fun τ hτ ↦ hfin τ hτ.1, hidx⟩

end Papers.arxiv_2105_06849
