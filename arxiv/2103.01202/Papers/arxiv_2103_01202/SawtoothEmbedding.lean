module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paweł Krupski, "On the descriptive
   complexity of homogeneous continua", arXiv:2103.01202, https://arxiv.org/abs/2103.01202, DOI:
   https://doi.org/10.1016/j.topol.2021.107794. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2103_01202.Cube

import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Sawtooth Embedding of $I^\omega$ into Subcontinua of $I^n$

This module formalizes the sawtooth embedding $f : I^\omega \to C(I^2)$ and its lifts
$f_n : I^\omega \to C(I^n)$ ($2 \le n \le \omega$) from Paweł Krupski, *On the descriptive
complexity of homogeneous continua* (`arXiv:2103.01202`), together with the sequence spaces $c_0$
and $\hat{c}_0$, the homogeneity characterization $f(x) \in \mathcal{H}(I^2) \iff x \in \hat{c}_0$,
and the resulting closed embedding $\hat{c}_0 \hookrightarrow \mathcal{H}(I^n)$.

## Main declarations

- `Papers.arxiv_2103_01202.cZeroSet`,
  `Papers.arxiv_2103_01202.cZeroCube`: $c_0 \subseteq \mathbb{R}^\omega$ and
  $\hat{c}_0 \subseteq I^\omega$.
- `Papers.arxiv_2103_01202.sawtoothSegA`, `sawtoothSegB`, `leftEdge`, `topEdge`,
  `rightEdge`, `sawtoothProdSet`, `sawtoothSet`, `sawtooth`, `isClosedEmbedding_sawtooth`:
  sawtooth continua and closed embedding `sawtooth : HilbertCube → ContinuumSpace 2`.
- `Papers.arxiv_2103_01202.circleHomeomorphSawtooth`,
  `sawtooth_mem_homogeneousContinua_of_mem`, `sawtooth_notMem_homogeneousContinua_of_notMem`,
  `sawtooth_mem_homogeneousContinua_iff`, `image_sawtooth_cZeroCube`: homogeneity characterization.
- `Papers.arxiv_2103_01202.sawtoothN`, `isClosedEmbedding_sawtoothN`,
  `sawtoothN_mem_homogeneousContinua_iff`, `image_sawtoothN_cZeroCube`,
  `exists_closedEmbedding_cZeroCube_homogeneousContinua`: lifts ($2 \le n \le \omega$) and closed
  embedding $\hat{c}_0 \hookrightarrow \mathcal{H}(I^n)$.
- `Papers.arxiv_2103_01202.hilbertCubeZero_mem_cZeroCube`,
  `hilbertCubeOne_notMem_cZeroCube`, `sawtoothN_hilbertCubeZero_mem_homogeneousContinua`,
  `sawtoothN_hilbertCubeOne_notMem_homogeneousContinua`: constant `0` / `1` benchmarks.

## Source correspondence

- `main.tex` (`arXiv:2103.01202`):
  - $c_0$ (lines 60, 142) and $\hat{c}_0$ (line 146): `cZeroSet`, `cZeroCube`.
  - Sawtooth embedding $f : I^\omega \to C(I^2)$ (lines 146–149): `sawtoothSegA`, `sawtoothSegB`,
    `leftEdge`, `topEdge`, `rightEdge`, `sawtoothProdSet`, `sawtoothSet`, `sawtooth`,
    `isClosedEmbedding_sawtooth`.
  - Homogeneity characterization (lines 146–149): `circleHomeomorphSawtooth`,
    `sawtooth_mem_homogeneousContinua_of_mem`, `sawtooth_notMem_homogeneousContinua_of_notMem`,
    `sawtooth_mem_homogeneousContinua_iff`, `image_sawtooth_cZeroCube`.
  - Lifts for $2 \le n \le \omega$ (line 149): `sawtoothN`, `isClosedEmbedding_sawtoothN`,
    `sawtoothN_mem_homogeneousContinua_iff`, `image_sawtoothN_cZeroCube`,
    `exists_closedEmbedding_cZeroCube_homogeneousContinua`.

## Formalization Notes

- Lines 147–148 of `main.tex` write $A_k$ and $B_k$ with $1/k$
  and $1/(k+1)$, implicitly indexing by $k \ge 1$. On zero-indexed `HilbertCube := ℕ → Icc 0 1`,
  index `k : ℕ` corresponds to $k + 1 \ge 1$, giving endpoints $1/(k+1)$ and $1/(k+2)$.
- When $x_k = 0$, $B_{k+1}$ degenerates to $(1/(k+2), 0)$ and $A_{k+1}$ becomes
  $[1/(k+2), 1/(k+1)] \times \{0\}$, preserving homeomorphism with $S^1$ for $x \in \hat{c}_0$.
-/

@[expose] public section

namespace Papers.arxiv_2103_01202

open Filter Function Set Topology TopologicalSpace

/-! ### Part 1: Sequence Spaces $c_0$ and $\hat{c}_0$ -/

/-- Sequence space $c_0 = \{x : \mathbb{N} \to \mathbb{R} \mid \lim_{k \to \infty} x_k = 0\}$. -/
def cZeroSet : Set (ℕ → ℝ) := {x : ℕ → ℝ | Tendsto x atTop (nhds 0)}
/-- Definitional unfolding of `cZeroSet`. -/
lemma cZeroSet_def : cZeroSet = {x : ℕ → ℝ | Tendsto x atTop (nhds 0)} := rfl
/-- Membership characterization for `cZeroSet`. -/
@[simp, grind =] lemma mem_cZeroSet_iff {x : ℕ → ℝ} :
    x ∈ cZeroSet ↔ Tendsto x atTop (nhds 0) := Iff.rfl

/-- Compact-cube sequence space $\hat{c}_0 = \{x \in I^\omega \mid \lim_k x_k = 0\}$. -/
def cZeroCube : Set HilbertCube := {x : HilbertCube | Tendsto (fun k ↦ (x k : ℝ)) atTop (nhds 0)}
/-- Definitional unfolding of `cZeroCube`. -/
lemma cZeroCube_def : cZeroCube = {x : HilbertCube | Tendsto (fun k ↦ (x k : ℝ)) atTop (nhds 0)} :=
  rfl
/-- Membership characterization for `cZeroCube`. -/
@[simp, grind =] lemma mem_cZeroCube_iff {x : HilbertCube} :
    x ∈ cZeroCube ↔ Tendsto (fun k ↦ (x k : ℝ)) atTop (nhds 0) := Iff.rfl

/-! ### Part 2: Sawtooth Construction on $I \times I$ and $I^2$ -/

private lemma segAX_mem (k : ℕ) (t : unitInterval) :
    (1 - (t : ℝ)) / ((k : ℝ) + 1) + (t : ℝ) / ((k : ℝ) + 2) ∈ unitInterval := by
  have h1 : 1 / ((k : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
  have h2 : 1 / ((k : ℝ) + 2) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
  have ht0 := unitInterval.nonneg t; have ht1 := unitInterval.one_sub_nonneg t
  exact ⟨by positivity, by nlinarith [show (1 - (t : ℝ)) / ((k : ℝ) + 1) + (t : ℝ) / ((k : ℝ) + 2) =
    (1 - (t : ℝ)) * (1 / ((k : ℝ) + 1)) + (t : ℝ) * (1 / ((k : ℝ) + 2)) by ring]⟩

private lemma segBX_mem (k : ℕ) : 1 / ((k : ℝ) + 2) ∈ unitInterval :=
  ⟨by positivity, div_le_one_of_le₀ (by linarith) (by positivity)⟩

private lemma segY_mem (xk t : unitInterval) : (t : ℝ) * ((xk : ℝ) / 2) ∈ unitInterval :=
  ⟨by have := unitInterval.nonneg t; have := unitInterval.nonneg xk; positivity,
   by nlinarith [unitInterval.nonneg t, unitInterval.le_one t,
        unitInterval.nonneg xk, unitInterval.le_one xk]⟩

/-- Parameterization of $A_{k+1}$ from $(1/(k+1), 0)$ to $(1/(k+2), x_k/2)$ in $I \times I$. -/
@[no_expose] noncomputable def sawtoothSegAMap (k : ℕ) (xk t : unitInterval) :
    unitInterval × unitInterval :=
  (⟨(1 - (t : ℝ)) / ((k : ℝ) + 1) + (t : ℝ) / ((k : ℝ) + 2), segAX_mem k t⟩,
   ⟨(t : ℝ) * ((xk : ℝ) / 2), segY_mem xk t⟩)

/-- Parameterization of $B_{k+1}$ from $(1/(k+2), 0)$ to $(1/(k+2), x_k/2)$ in $I \times I$. -/
@[no_expose] noncomputable def sawtoothSegBMap (k : ℕ) (xk t : unitInterval) :
    unitInterval × unitInterval :=
  (⟨1 / ((k : ℝ) + 2), segBX_mem k⟩, ⟨(t : ℝ) * ((xk : ℝ) / 2), segY_mem xk t⟩)

private lemma sawtoothSegAMap_fst (k : ℕ) (xk t : unitInterval) : ((sawtoothSegAMap k xk t).1 : ℝ) =
    (1 - (t : ℝ)) / ((k : ℝ) + 1) + (t : ℝ) / ((k : ℝ) + 2) := rfl
private lemma sawtoothSegAMap_snd (k : ℕ) (xk t : unitInterval) :
    ((sawtoothSegAMap k xk t).2 : ℝ) = (t : ℝ) * ((xk : ℝ) / 2) := rfl
private lemma sawtoothSegBMap_fst (k : ℕ) (xk t : unitInterval) :
    ((sawtoothSegBMap k xk t).1 : ℝ) = 1 / ((k : ℝ) + 2) := rfl
private lemma sawtoothSegBMap_snd (k : ℕ) (xk t : unitInterval) :
    ((sawtoothSegBMap k xk t).2 : ℝ) = (t : ℝ) * ((xk : ℝ) / 2) := rfl

/-- The descending tooth segment $A_{k+1}$ in `unitInterval × unitInterval`. -/
noncomputable def sawtoothSegA (k : ℕ) (xk : unitInterval) : Set (unitInterval × unitInterval) :=
  Set.range (sawtoothSegAMap k xk)
/-- Definitional unfolding of `sawtoothSegA`. -/
lemma sawtoothSegA_def (k : ℕ) (xk : unitInterval) :
    sawtoothSegA k xk = Set.range (sawtoothSegAMap k xk) := rfl
/-- Membership characterization for `sawtoothSegA`. -/
@[simp, grind =] lemma mem_sawtoothSegA_iff {k : ℕ} {xk : unitInterval}
    {p : unitInterval × unitInterval} :
    p ∈ sawtoothSegA k xk ↔ ∃ t : unitInterval, sawtoothSegAMap k xk t = p := Iff.rfl

/-- The vertical tooth segment $B_{k+1}$ in `unitInterval × unitInterval`. -/
noncomputable def sawtoothSegB (k : ℕ) (xk : unitInterval) : Set (unitInterval × unitInterval) :=
  Set.range (sawtoothSegBMap k xk)
/-- Definitional unfolding of `sawtoothSegB`. -/
lemma sawtoothSegB_def (k : ℕ) (xk : unitInterval) :
    sawtoothSegB k xk = Set.range (sawtoothSegBMap k xk) := rfl
/-- Membership characterization for `sawtoothSegB`. -/
@[simp, grind =] lemma mem_sawtoothSegB_iff {k : ℕ} {xk : unitInterval}
    {p : unitInterval × unitInterval} :
    p ∈ sawtoothSegB k xk ↔ ∃ t : unitInterval, sawtoothSegBMap k xk t = p := Iff.rfl

private lemma continuous_sawtoothSegAMap (k : ℕ) (xk : unitInterval) :
    Continuous (sawtoothSegAMap k xk) := Continuous.prodMk (Continuous.subtype_mk
  (((continuous_const.sub continuous_subtype_val).div_const _).add
    (continuous_subtype_val.div_const _)) _)
  (Continuous.subtype_mk (continuous_subtype_val.mul continuous_const) _)

private lemma continuous_sawtoothSegBMap (k : ℕ) (xk : unitInterval) :
    Continuous (sawtoothSegBMap k xk) :=
  continuous_const.prodMk (Continuous.subtype_mk (continuous_subtype_val.mul continuous_const) _)

private lemma sawtoothSegAMap_one_eq_sawtoothSegBMap_one (k : ℕ) (xk : unitInterval) :
    sawtoothSegAMap k xk 1 = sawtoothSegBMap k xk 1 := by
  ext <;> simp [sawtoothSegAMap_fst, sawtoothSegAMap_snd, sawtoothSegBMap_fst, sawtoothSegBMap_snd]

private lemma isConnected_tooth (k : ℕ) (xk : unitInterval) :
    IsConnected (sawtoothSegA k xk ∪ sawtoothSegB k xk) :=
  (isConnected_range (continuous_sawtoothSegAMap k xk)).union ⟨sawtoothSegAMap k xk 1,
    ⟨1, rfl⟩, ⟨1, (sawtoothSegAMap_one_eq_sawtoothSegBMap_one k xk).symm⟩⟩
    (isConnected_range (continuous_sawtoothSegBMap k xk))

private lemma toothDiff_pos (k : ℕ) : (0 : ℝ) < 1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2) :=
  sub_pos.mpr (by gcongr; linarith)

private lemma sawtoothSegAMap_fst_bounds (k : ℕ) (xk t : unitInterval) :
    1 / ((k : ℝ) + 2) ≤ ((sawtoothSegAMap k xk t).1 : ℝ) ∧
      ((sawtoothSegAMap k xk t).1 : ℝ) ≤ 1 / ((k : ℝ) + 1) := by
  rw [sawtoothSegAMap_fst]
  have hle : (1 : ℝ) / ((k : ℝ) + 2) ≤ 1 / ((k : ℝ) + 1) := (sub_pos.mp (toothDiff_pos k)).le
  have ht0 := unitInterval.nonneg t; have ht1 := unitInterval.one_sub_nonneg t
  rw [show (1 - (t : ℝ)) / ((k : ℝ) + 1) + (t : ℝ) / ((k : ℝ) + 2) =
    (1 - (t : ℝ)) * (1 / ((k : ℝ) + 1)) + (t : ℝ) * (1 / ((k : ℝ) + 2)) by ring]
  exact ⟨by nlinarith, by nlinarith⟩

private lemma sawtoothSeg_fst_bounds {k : ℕ} {xk : unitInterval} {p : unitInterval × unitInterval}
    (hp : p ∈ sawtoothSegA k xk ∪ sawtoothSegB k xk) :
    1 / ((k : ℝ) + 2) ≤ (p.1 : ℝ) ∧ (p.1 : ℝ) ≤ 1 / ((k : ℝ) + 1) := by
  rcases hp with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · exact sawtoothSegAMap_fst_bounds k xk t
  · rw [sawtoothSegBMap_fst]; exact ⟨le_rfl, (sub_pos.mp (toothDiff_pos k)).le⟩

private lemma sawtoothSeg_snd_le {k : ℕ} {xk : unitInterval} {p : unitInterval × unitInterval}
    (hp : p ∈ sawtoothSegA k xk ∪ sawtoothSegB k xk) : (p.2 : ℝ) ≤ (xk : ℝ) / 2 := by
  rcases hp with ⟨t, rfl⟩ | ⟨t, rfl⟩ <;> [rw [sawtoothSegAMap_snd]; rw [sawtoothSegBMap_snd]] <;>
    nlinarith [unitInterval.nonneg xk, unitInterval.le_one t]

/-- The left boundary edge $\{0\} \times I$ in `unitInterval × unitInterval`. -/
def leftEdge : Set (unitInterval × unitInterval) := {p : unitInterval × unitInterval | p.1 = 0}
/-- Definitional unfolding of `leftEdge`. -/
lemma leftEdge_def : leftEdge = {p : unitInterval × unitInterval | p.1 = 0} := rfl
/-- Membership characterization for `leftEdge`. -/
@[simp, grind =] lemma mem_leftEdge_iff {p : unitInterval × unitInterval} :
    p ∈ leftEdge ↔ p.1 = 0 := Iff.rfl

/-- The top boundary edge $I \times \{1\}$ in `unitInterval × unitInterval`. -/
def topEdge : Set (unitInterval × unitInterval) := {p : unitInterval × unitInterval | p.2 = 1}
/-- Definitional unfolding of `topEdge`. -/
lemma topEdge_def : topEdge = {p : unitInterval × unitInterval | p.2 = 1} := rfl
/-- Membership characterization for `topEdge`. -/
@[simp, grind =] lemma mem_topEdge_iff {p : unitInterval × unitInterval} :
    p ∈ topEdge ↔ p.2 = 1 := Iff.rfl

/-- The right boundary edge $\{1\} \times I$ in `unitInterval × unitInterval`. -/
def rightEdge : Set (unitInterval × unitInterval) := {p : unitInterval × unitInterval | p.1 = 1}
/-- Definitional unfolding of `rightEdge`. -/
lemma rightEdge_def : rightEdge = {p : unitInterval × unitInterval | p.1 = 1} := rfl
/-- Membership characterization for `rightEdge`. -/
@[simp, grind =] lemma mem_rightEdge_iff {p : unitInterval × unitInterval} :
    p ∈ rightEdge ↔ p.1 = 1 := Iff.rfl

/-- The sawtooth subset inside `unitInterval × unitInterval` associated with `x : HilbertCube`. -/
noncomputable def sawtoothProdSet (x : HilbertCube) : Set (unitInterval × unitInterval) :=
  leftEdge ∪ topEdge ∪ rightEdge ∪ ⋃ k : ℕ, (sawtoothSegA k (x k) ∪ sawtoothSegB k (x k))
/-- Definitional unfolding of `sawtoothProdSet`. -/
lemma sawtoothProdSet_def (x : HilbertCube) : sawtoothProdSet x =
    leftEdge ∪ topEdge ∪ rightEdge ∪ ⋃ k : ℕ, (sawtoothSegA k (x k) ∪ sawtoothSegB k (x k)) := rfl
/-- Membership characterization for `sawtoothProdSet`. -/
@[simp, grind =] lemma mem_sawtoothProdSet_iff {x : HilbertCube} {p : unitInterval × unitInterval} :
    p ∈ sawtoothProdSet x ↔ p ∈ leftEdge ∨ p ∈ topEdge ∨ p ∈ rightEdge ∨
      ∃ k : ℕ, p ∈ sawtoothSegA k (x k) ∨ p ∈ sawtoothSegB k (x k) := by
  simp only [sawtoothProdSet, mem_union, mem_iUnion, or_assoc]

/-- `sawtoothProdSet x` is nonempty, containing `(0, 0)`. -/
theorem nonempty_sawtoothProdSet (x : HilbertCube) : (sawtoothProdSet x).Nonempty :=
  ⟨(0, 0), mem_sawtoothProdSet_iff.mpr (Or.inl rfl)⟩

/-- `sawtoothProdSet x` is closed in `unitInterval × unitInterval`. -/
theorem isClosed_sawtoothProdSet (x : HilbertCube) : IsClosed (sawtoothProdSet x) := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]; intro q hq
  have hq_pos : (0 : ℝ) < (q.1 : ℝ) := lt_of_le_of_ne (unitInterval.nonneg q.1) fun h ↦
    hq (mem_sawtoothProdSet_iff.mpr (Or.inl (Subtype.ext h.symm)))
  obtain ⟨K, hK⟩ := exists_nat_one_div_lt hq_pos
  let FK : Set (unitInterval × unitInterval) := leftEdge ∪ topEdge ∪ rightEdge ∪
    ⋃ k ∈ Finset.range (K + 1), (sawtoothSegA k (x k) ∪ sawtoothSegB k (x k))
  have hFK : IsClosed FK := (((isClosed_eq continuous_fst continuous_const).union
      (isClosed_eq continuous_snd continuous_const)).union
      (isClosed_eq continuous_fst continuous_const)).union (isClosed_biUnion_finset fun k _ ↦
      (isCompact_range (continuous_sawtoothSegAMap k (x k))).isClosed.union
        (isCompact_range (continuous_sawtoothSegBMap k (x k))).isClosed)
  refine ⟨FKᶜ ∩ {p | 1 / ((K : ℝ) + 1) < (p.1 : ℝ)}, fun p hp hp_mem ↦ ?_,
    hFK.isOpen_compl.inter (isOpen_Ioi.preimage (continuous_subtype_val.comp continuous_fst)),
    ⟨fun hmem ↦ hq ?_, hK⟩⟩
  · rcases mem_sawtoothProdSet_iff.mp hp_mem with h | h | h | ⟨k, hk⟩
    · exact hp.1 (Or.inl (Or.inl (Or.inl h)))
    · exact hp.1 (Or.inl (Or.inl (Or.inr h)))
    · exact hp.1 (Or.inl (Or.inr h))
    · by_cases hkK : k < K + 1
      · exact hp.1 (Or.inr (mem_biUnion (Finset.mem_range.mpr hkK) hk))
      · have hk_ge : (K : ℝ) + 1 ≤ (k : ℝ) + 1 :=
          by exact_mod_cast Nat.le_trans (not_lt.mp hkK) (Nat.le_succ k)
        have hle' : 1 / ((k : ℝ) + 1) ≤ 1 / ((K : ℝ) + 1) := by gcongr
        have hp1 : 1 / ((K : ℝ) + 1) < (p.1 : ℝ) := hp.2
        linarith [(sawtoothSeg_fst_bounds hk).2]
  · rcases hmem with ((h | h) | h) | h
    exacts [mem_sawtoothProdSet_iff.mpr (Or.inl h), mem_sawtoothProdSet_iff.mpr (Or.inr (Or.inl h)),
      mem_sawtoothProdSet_iff.mpr (Or.inr (Or.inr (Or.inl h))), let ⟨k, _, hk⟩ := mem_iUnion₂.mp h
      mem_sawtoothProdSet_iff.mpr (Or.inr (Or.inr (Or.inr ⟨k, hk⟩)))]

/-- `sawtoothProdSet x` is connected in `unitInterval × unitInterval`. -/
theorem isConnected_sawtoothProdSet (x : HilbertCube) : IsConnected (sawtoothProdSet x) := by
  have hL : IsConnected leftEdge := (by ext ⟨a, b⟩; simp [eq_comm] :
    Set.range (fun t : unitInterval ↦ (0, t)) = leftEdge) ▸
      isConnected_range (continuous_const.prodMk continuous_id)
  have hT : IsConnected topEdge := (by ext ⟨a, b⟩; simp [eq_comm] :
    Set.range (fun t : unitInterval ↦ (t, 1)) = topEdge) ▸
      isConnected_range (continuous_id.prodMk continuous_const)
  have hR : IsConnected rightEdge := (by ext ⟨a, b⟩; simp [eq_comm] :
    Set.range (fun t : unitInterval ↦ (1, t)) = rightEdge) ▸
      isConnected_range (continuous_const.prodMk continuous_id)
  let E : Set (unitInterval × unitInterval) := leftEdge ∪ topEdge ∪ rightEdge
  have hE : IsConnected E := (hL.union ⟨(0, 1), rfl, rfl⟩ hT).union ⟨(1, 1), Or.inr rfl, rfl⟩ hR
  let S : ℕ → Set (unitInterval × unitInterval) := fun k ↦
    E ∪ ⋃ j ∈ Set.Iic k, (sawtoothSegA j (x j) ∪ sawtoothSegB j (x j))
  have hS_conn : ∀ k : ℕ, IsConnected (S k) := fun k ↦ by
    induction k with
    | zero =>
      rw [show S 0 = E ∪ (sawtoothSegA 0 (x 0) ∪ sawtoothSegB 0 (x 0)) by ext p; simp [S]]
      refine hE.union ⟨(1, 0), Or.inr rfl, Or.inl ⟨0, ?_⟩⟩ (isConnected_tooth 0 (x 0))
      ext <;> simp [sawtoothSegAMap_fst, sawtoothSegAMap_snd]
    | succ k ih =>
      have hk : S (k + 1) = S k ∪ (sawtoothSegA (k + 1) (x (k + 1)) ∪
          sawtoothSegB (k + 1) (x (k + 1))) := by
        ext p; simp only [S, mem_union, mem_iUnion, mem_Iic, exists_prop]
        refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
        · rcases h with hp | ⟨j, hj, hp⟩
          · exact Or.inl (Or.inl hp)
          · rcases Nat.eq_or_lt_of_le hj with rfl | hlt
            exacts [Or.inr hp, Or.inl (Or.inr ⟨j, Nat.lt_succ_iff.mp hlt, hp⟩)]
        · rcases h with (hp | ⟨j, hj, hp⟩) | hp
          exacts [Or.inl hp, Or.inr ⟨j, Nat.le_succ_of_le hj, hp⟩, Or.inr ⟨k + 1, le_rfl, hp⟩]
      rw [hk]; refine ih.union ?_ (isConnected_tooth (k + 1) (x (k + 1)))
      refine ⟨(⟨1 / ((k : ℝ) + 2), segBX_mem k⟩, 0),
        Or.inr (mem_biUnion (mem_Iic.mpr le_rfl) (Or.inr ⟨0, ?_⟩)), Or.inl ⟨0, ?_⟩⟩
      · ext <;> simp [sawtoothSegBMap_fst, sawtoothSegBMap_snd]
      · ext <;> simp [sawtoothSegAMap_fst, sawtoothSegAMap_snd]; ring
  have hUnion : ⋃ k : ℕ, S k = sawtoothProdSet x := by
    ext p; simp only [S, E, mem_iUnion, mem_union, mem_Iic, exists_prop, mem_sawtoothProdSet_iff]
    refine ⟨fun ⟨_, h⟩ ↦ ?_, fun h ↦ ?_⟩
    · rcases h with ((h | h) | h) | ⟨j, _, h⟩
      exacts [Or.inl h, Or.inr (Or.inl h), Or.inr (Or.inr (Or.inl h)),
        Or.inr (Or.inr (Or.inr ⟨j, h⟩))]
    · rcases h with h | h | h | ⟨k, h⟩
      exacts [⟨0, Or.inl (Or.inl (Or.inl h))⟩, ⟨0, Or.inl (Or.inl (Or.inr h))⟩,
        ⟨0, Or.inl (Or.inr h)⟩, ⟨k, Or.inr ⟨k, le_rfl, h⟩⟩]
  rw [← hUnion]; exact ⟨⟨(0, 1), mem_iUnion.mpr ⟨0, Or.inl (Or.inl (Or.inr rfl))⟩⟩,
    isPreconnected_iUnion ⟨(0, 1), mem_iInter.mpr fun _ ↦ Or.inl (Or.inl (Or.inr rfl))⟩
      fun k ↦ (hS_conn k).isPreconnected⟩

/-- `sawtoothProdSet x` bundled in `NonemptyCompacts (unitInterval × unitInterval)`. -/
noncomputable def sawtoothProd (x : HilbertCube) : NonemptyCompacts (unitInterval × unitInterval) :=
  ⟨⟨sawtoothProdSet x, (isClosed_sawtoothProdSet x).isCompact⟩, nonempty_sawtoothProdSet x⟩
/-- Coercion of `sawtoothProd x` to `Set (unitInterval × unitInterval)`. -/
@[simp, grind =] lemma coe_sawtoothProd (x : HilbertCube) :
    (sawtoothProd x : Set (unitInterval × unitInterval)) = sawtoothProdSet x := rfl

/-- The sawtooth subset of `Cube 2` associated with `x : HilbertCube`. -/
noncomputable def sawtoothSet (x : HilbertCube) : Set (Cube 2) :=
  cubeTwoHomeomorphProd.symm '' sawtoothProdSet x
/-- Definitional unfolding of `sawtoothSet`. -/
lemma sawtoothSet_def (x : HilbertCube) : sawtoothSet x =
    cubeTwoHomeomorphProd.symm '' sawtoothProdSet x := rfl

/-- The sawtooth continuum $f(x) \in C(I^2)$ associated with `x : HilbertCube`. -/
noncomputable def sawtooth (x : HilbertCube) : ContinuumSpace 2 :=
  ⟨(sawtoothProd x).map cubeTwoHomeomorphProd.symm cubeTwoHomeomorphProd.symm.continuous,
    show IsConnected ((NonemptyCompacts.map cubeTwoHomeomorphProd.symm
        cubeTwoHomeomorphProd.symm.continuous (sawtoothProd x) : Set (Cube 2))) from by
      rw [NonemptyCompacts.coe_map]
      exact (isConnected_sawtoothProdSet x).image _
        cubeTwoHomeomorphProd.symm.continuous.continuousOn⟩
/-- Set-level coercion of `(sawtooth x).1` in `Cube 2`. -/
@[simp, grind =] lemma coe_sawtooth (x : HilbertCube) :
    ((sawtooth x).1 : Set (Cube 2)) = sawtoothSet x := rfl

/-! ### Part 3: Closed Embedding `sawtooth : HilbertCube → ContinuumSpace 2` -/

private lemma dist_segY_le (xk yk t : unitInterval) {r : ℝ} (hxy : |(xk : ℝ) - (yk : ℝ)| / 2 ≤ r) :
    dist (⟨(t : ℝ) * ((xk : ℝ) / 2), segY_mem xk t⟩ : unitInterval)
      ⟨(t : ℝ) * ((yk : ℝ) / 2), segY_mem yk t⟩ ≤ r := by
  rw [Subtype.dist_eq, Real.dist_eq, show |(t : ℝ) * ((xk : ℝ) / 2) - (t : ℝ) * ((yk : ℝ) / 2)| =
    (t : ℝ) * (|(xk : ℝ) - (yk : ℝ)| / 2) by rw [← mul_sub, abs_mul,
    abs_of_nonneg (unitInterval.nonneg t), ← sub_div, abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]]
  exact (mul_le_of_le_one_left (by positivity) (unitInterval.le_one t)).trans hxy

private lemma forall_mem_sawtoothProdSet_exists_dist_le (x y : HilbertCube) (K : ℕ) {r : ℝ}
    (hr : 0 ≤ r) (hK : 1 / ((K : ℝ) + 1) ≤ r) (hxy : ∀ k < K, |(x k : ℝ) - (y k : ℝ)| / 2 ≤ r)
    {p : unitInterval × unitInterval} (hp : p ∈ sawtoothProdSet x) :
    ∃ q ∈ sawtoothProdSet y, dist p q ≤ r := by
  rcases mem_sawtoothProdSet_iff.mp hp with hp_l | hp_t | hp_r | ⟨k, hp_k⟩
  · exact ⟨p, mem_sawtoothProdSet_iff.mpr (Or.inl hp_l), by rw [dist_self]; exact hr⟩
  · exact ⟨p, mem_sawtoothProdSet_iff.mpr (Or.inr (Or.inl hp_t)), by rw [dist_self]; exact hr⟩
  · exact ⟨p, mem_sawtoothProdSet_iff.mpr (Or.inr (Or.inr (Or.inl hp_r))),
      by rw [dist_self]; exact hr⟩
  · by_cases hkK : k < K
    · rcases hp_k with ⟨t, rfl⟩ | ⟨t, rfl⟩
      · refine ⟨sawtoothSegAMap k (y k) t, mem_sawtoothProdSet_iff.mpr (Or.inr (Or.inr (Or.inr
          ⟨k, Or.inl ⟨t, rfl⟩⟩))), ?_⟩; rw [Prod.dist_eq]
        exact max_le (by rw [Subtype.dist_eq, Real.dist_eq, sawtoothSegAMap_fst,
          sawtoothSegAMap_fst, sub_self, abs_zero]; exact hr)
          (by simpa [sawtoothSegAMap] using dist_segY_le (x k) (y k) t (hxy k hkK))
      · refine ⟨sawtoothSegBMap k (y k) t, mem_sawtoothProdSet_iff.mpr (Or.inr (Or.inr (Or.inr
          ⟨k, Or.inr ⟨t, rfl⟩⟩))), ?_⟩; rw [Prod.dist_eq]
        exact max_le (by rw [Subtype.dist_eq, Real.dist_eq, sawtoothSegBMap_fst,
          sawtoothSegBMap_fst, sub_self, abs_zero]; exact hr)
          (by simpa [sawtoothSegBMap] using dist_segY_le (x k) (y k) t (hxy k hkK))
    · refine ⟨(0, p.2), mem_sawtoothProdSet_iff.mpr (Or.inl rfl), ?_⟩
      rw [Prod.dist_eq]; refine max_le ?_ (by rw [dist_self]; exact hr)
      rw [Subtype.dist_eq, Real.dist_eq, Set.Icc.coe_zero, sub_zero,
        abs_of_nonneg (unitInterval.nonneg p.1)]
      have hk_ge : (K : ℝ) + 1 ≤ (k : ℝ) + 1 :=
        by exact_mod_cast Nat.add_le_add_right (not_lt.mp hkK) 1
      exact (sawtoothSeg_fst_bounds hp_k).2.trans
        ((by gcongr : 1 / ((k : ℝ) + 1) ≤ 1 / ((K : ℝ) + 1)).trans hK)

/-- Continuity of `sawtoothProd : HilbertCube → NonemptyCompacts (unitInterval × unitInterval)`. -/
theorem continuous_sawtoothProd : Continuous sawtoothProd := by
  rw [continuous_iff_continuousAt]; intro x
  rw [ContinuousAt, NonemptyCompacts.tendsto_iff_tendsto_hausdorffDist, Metric.tendsto_nhds]
  intro ε hε; obtain ⟨K, hK⟩ := exists_nat_one_div_lt (half_pos hε)
  have hmem : ∀ᶠ y in nhds x, ∀ k ∈ Finset.range K, dist (y k) (x k) < ε := by
    rw [Filter.eventually_all_finset]
    exact fun k _ ↦ (continuous_apply k).continuousAt (Metric.ball_mem_nhds (x k) hε)
  filter_upwards [hmem] with y hy
  rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.hausdorffDist_nonneg, coe_sawtoothProd,
    coe_sawtoothProd]
  have hxy : ∀ k < K, |(y k : ℝ) - (x k : ℝ)| / 2 ≤ ε / 2 := fun k hk ↦ by
    have hdist := hy k (Finset.mem_range.mpr hk); rw [Subtype.dist_eq, Real.dist_eq] at hdist
    linarith
  refine (Metric.hausdorffDist_le_of_mem_dist (half_pos hε).le
    (fun p hp ↦ forall_mem_sawtoothProdSet_exists_dist_le y x K (half_pos hε).le hK.le hxy hp)
    (fun q hq ↦ forall_mem_sawtoothProdSet_exists_dist_le x y K (half_pos hε).le hK.le
      (fun k hk ↦ by rw [abs_sub_comm]; exact hxy k hk) hq)).trans_lt (half_lt_self hε)

/-- Continuity of `sawtooth : HilbertCube → ContinuumSpace 2`. -/
theorem continuous_sawtooth : Continuous sawtooth := Continuous.subtype_mk
  ((cubeTwoHomeomorphProd.symm.continuous.nonemptyCompacts_map).comp continuous_sawtoothProd) _

private lemma peak_mem_sawtoothProdSet (x : HilbertCube) (k : ℕ) :
    sawtoothSegBMap k (x k) 1 ∈ sawtoothProdSet x :=
  mem_sawtoothProdSet_iff.mpr (Or.inr (Or.inr (Or.inr ⟨k, Or.inr ⟨1, rfl⟩⟩)))

private lemma peak_notMem_sawtoothProdSet_of_lt {x y : HilbertCube} {k : ℕ}
    (hk : (y k : ℝ) < (x k : ℝ)) : sawtoothSegBMap k (x k) 1 ∉ sawtoothProdSet y := by
  intro hmem; set p := sawtoothSegBMap k (x k) 1
  have hp1 : (p.1 : ℝ) = 1 / ((k : ℝ) + 2) := sawtoothSegBMap_fst k (x k) 1
  have hp2 : (p.2 : ℝ) = (x k : ℝ) / 2 := by rw [sawtoothSegBMap_snd]; simp
  rcases mem_sawtoothProdSet_iff.mp hmem with h | h | h | ⟨j, hp_j⟩
  · linarith [show (p.1 : ℝ) = 0 from congrArg Subtype.val h,
      show (0 : ℝ) < 1 / ((k : ℝ) + 2) by positivity]
  · linarith [show (p.2 : ℝ) = 1 from congrArg Subtype.val h, unitInterval.le_one (x k)]
  · have : (1 : ℝ) / ((k : ℝ) + 2) < 1 := div_lt_one (by positivity) |>.mpr (by linarith)
    linarith [show (p.1 : ℝ) = 1 from congrArg Subtype.val h]
  · rcases hp_j with ⟨t, ht⟩ | ⟨t, ht⟩
    · have hb := sawtoothSegAMap_fst_bounds j (y j) t
      have ht1 : (1 - (t : ℝ)) / ((j : ℝ) + 1) + (t : ℝ) / ((j : ℝ) + 2) = 1 / ((k : ℝ) + 2) :=
        (sawtoothSegAMap_fst j (y j) t).symm.trans ((congrArg (fun q ↦ (q.1 : ℝ)) ht).trans hp1)
      have ht2 : (t : ℝ) * ((y j : ℝ) / 2) = (x k : ℝ) / 2 :=
        (sawtoothSegAMap_snd j (y j) t).symm.trans ((congrArg (fun q ↦ (q.2 : ℝ)) ht).trans hp2)
      have hj1 : k + 2 ≤ j + 2 := by
        have h1 : (1 : ℝ) / ((j : ℝ) + 2) ≤ 1 / ((k : ℝ) + 2) := ht1 ▸ hb.1
        rw [one_div, one_div] at h1; exact_mod_cast (inv_le_inv₀ (by positivity)
          (by positivity)).mp h1
      have hj2 : j + 1 ≤ k + 2 := by
        have h2 : (1 : ℝ) / ((k : ℝ) + 2) ≤ 1 / ((j : ℝ) + 1) := ht1 ▸ hb.2
        rw [one_div, one_div] at h2; exact_mod_cast (inv_le_inv₀ (by positivity)
          (by positivity)).mp h2
      rcases (by omega : j = k ∨ j = k + 1) with rfl | rfl
      · have hmul : (1 - (t : ℝ)) * (1 / ((j : ℝ) + 1) - 1 / ((j : ℝ) + 2)) = 0 :=
          by linear_combination ht1
        have ht_one : (t : ℝ) = 1 :=
          by linarith [(mul_eq_zero.mp hmul).resolve_right (toothDiff_pos j).ne']
        rw [ht_one, one_mul] at ht2; linarith
      · have hmul : (t : ℝ) * (1 / (((k + 1 : ℕ) : ℝ) + 1) -
            1 / (((k + 1 : ℕ) : ℝ) + 2)) = 0 := by push_cast at ht1 ⊢; linear_combination -ht1
        rw [(mul_eq_zero.mp hmul).resolve_right (toothDiff_pos (k + 1)).ne', zero_mul] at ht2
        linarith [unitInterval.nonneg (y k)]
    · have ht1 : (1 : ℝ) / ((j : ℝ) + 2) = 1 / ((k : ℝ) + 2) :=
        (sawtoothSegBMap_fst j (y j) t).symm.trans ((congrArg (fun q ↦ (q.1 : ℝ)) ht).trans hp1)
      have ht2 : (t : ℝ) * ((y j : ℝ) / 2) = (x k : ℝ) / 2 :=
        (sawtoothSegBMap_snd j (y j) t).symm.trans ((congrArg (fun q ↦ (q.2 : ℝ)) ht).trans hp2)
      have hjk : j = k := by
        rw [one_div, one_div] at ht1
        exact_mod_cast (by linarith [inv_injective ht1] : (j : ℝ) = (k : ℝ))
      subst hjk; have hy : 0 ≤ (y j : ℝ) / 2 := div_nonneg (unitInterval.nonneg (y j)) two_pos.le
      linarith [mul_le_of_le_one_left hy (unitInterval.le_one t)]

/-- Injectivity of `sawtooth : HilbertCube → ContinuumSpace 2`. -/
theorem injective_sawtooth : Injective sawtooth := by
  intro x y hxy
  have hset : sawtoothProdSet x = sawtoothProdSet y :=
    cubeTwoHomeomorphProd.symm.injective.image_injective
      (by simpa [coe_sawtooth, sawtoothSet_def] using
        congrArg (fun K : ContinuumSpace 2 ↦ (K.1 : Set (Cube 2))) hxy)
  funext k; by_contra hne
  rcases lt_or_gt_of_ne (fun h ↦ hne (Subtype.ext h)) with hlt | hgt
  · exact peak_notMem_sawtoothProdSet_of_lt hlt (hset ▸ peak_mem_sawtoothProdSet y k)
  · exact peak_notMem_sawtoothProdSet_of_lt hgt (hset.symm ▸ peak_mem_sawtoothProdSet x k)

/-- `sawtooth : HilbertCube → ContinuumSpace 2` is a closed topological embedding. -/
theorem isClosedEmbedding_sawtooth : Topology.IsClosedEmbedding sawtooth :=
  continuous_sawtooth.isClosedEmbedding injective_sawtooth

/-! ### Part 4: Circle Homeomorphism for $x \in \hat{c}_0$ -/

private noncomputable def toothLeft (k : ℕ) : ℝ := 1 / ((k : ℝ) + 2)
private noncomputable def toothRight (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)
private noncomputable def toothMid (k : ℕ) : ℝ := (toothLeft k + toothRight k) / 2
private lemma toothLeft_pos (k : ℕ) : 0 < toothLeft k := by rw [toothLeft]; positivity
private lemma toothLeft_lt_toothRight (k : ℕ) : toothLeft k < toothRight k :=
  sub_pos.mp (toothDiff_pos k)
private lemma toothLeft_lt_toothMid (k : ℕ) : toothLeft k < toothMid k := by
  rw [toothMid]; linarith [toothLeft_lt_toothRight k]
private lemma toothMid_lt_toothRight (k : ℕ) : toothMid k < toothRight k := by
  rw [toothMid]; linarith [toothLeft_lt_toothRight k]
private lemma toothRight_le_one (k : ℕ) : toothRight k ≤ 1 := by
  rw [toothRight]; exact div_le_one_of_le₀ (by linarith) (by positivity)
private lemma toothRight_succ (k : ℕ) : toothRight (k + 1) = toothLeft k := by
  rw [toothRight, toothLeft]; push_cast; ring

private noncomputable def toothFun (k : ℕ) (xk : unitInterval) (s : ℝ) :
    unitInterval × unitInterval :=
  if (xk : ℝ) = 0 then (Set.projIcc 0 1 zero_le_one s, 0)
  else if s ≤ toothMid k then sawtoothSegBMap k xk
    (Set.projIcc 0 1 zero_le_one ((s - toothLeft k) / (toothMid k - toothLeft k)))
  else sawtoothSegAMap k xk
    (Set.projIcc 0 1 zero_le_one ((toothRight k - s) / (toothRight k - toothMid k)))

private lemma continuous_toothFun (k : ℕ) (xk : unitInterval) : Continuous (toothFun k xk) := by
  by_cases h0 : (xk : ℝ) = 0
  · exact (by ext s <;> simp [toothFun, h0] : toothFun k xk = fun s ↦
      (Set.projIcc 0 1 zero_le_one s, 0)) ▸ continuous_projIcc.prodMk continuous_const
  · rw [show toothFun k xk = fun s ↦ if s ≤ toothMid k then sawtoothSegBMap k xk
      (Set.projIcc 0 1 zero_le_one ((s - toothLeft k) / (toothMid k - toothLeft k)))
      else sawtoothSegAMap k xk (Set.projIcc 0 1 zero_le_one ((toothRight k - s) /
      (toothRight k - toothMid k))) by ext s <;> simp [toothFun, h0]]
    refine Continuous.if_le ((continuous_sawtoothSegBMap k xk).comp (continuous_projIcc.comp
      ((continuous_id.sub continuous_const).div_const _))) ((continuous_sawtoothSegAMap k xk).comp
      (continuous_projIcc.comp ((continuous_const.sub continuous_id).div_const _)))
      continuous_id continuous_const fun s hs ↦ ?_
    rw [hs, div_self (sub_pos.mpr (toothLeft_lt_toothMid k)).ne', div_self (sub_pos.mpr
      (toothMid_lt_toothRight k)).ne', Set.projIcc_right]
    exact (sawtoothSegAMap_one_eq_sawtoothSegBMap_one k xk).symm

private lemma toothFun_left (k : ℕ) (xk : unitInterval) :
    toothFun k xk (toothLeft k) = (⟨toothLeft k, segBX_mem k⟩, 0) := by
  by_cases h0 : (xk : ℝ) = 0
  · simp only [toothFun, h0, ↓reduceIte]; ext; · rw [Set.projIcc_of_mem zero_le_one
      ⟨(toothLeft_pos k).le, (toothLeft_lt_toothRight k).le.trans (toothRight_le_one k)⟩]
    · rfl
  · simp only [toothFun, h0, ↓reduceIte, (toothLeft_lt_toothMid k).le, sub_self, zero_div,
      Set.projIcc_left]; ext; · exact sawtoothSegBMap_fst k xk 0
    · rw [sawtoothSegBMap_snd]; simp

private lemma toothFun_right (k : ℕ) (xk : unitInterval) : toothFun k xk (toothRight k) =
    (⟨toothRight k, (toothLeft_pos k).le.trans (toothLeft_lt_toothRight k).le,
      toothRight_le_one k⟩, 0) := by
  by_cases h0 : (xk : ℝ) = 0
  · simp only [toothFun, h0, ↓reduceIte]; ext; · rw [Set.projIcc_of_mem zero_le_one
      ⟨(toothLeft_pos k).le.trans (toothLeft_lt_toothRight k).le, toothRight_le_one k⟩]
    · rfl
  · simp only [toothFun, h0, ↓reduceIte, not_le.mpr (toothMid_lt_toothRight k), sub_self,
      zero_div, Set.projIcc_left]; ext; · rw [sawtoothSegAMap_fst]; simp [toothRight]
    · rw [sawtoothSegAMap_snd]; simp

private lemma toothFun_image_Icc (k : ℕ) (xk : unitInterval) :
    toothFun k xk '' Icc (toothLeft k) (toothRight k) = sawtoothSegA k xk ∪ sawtoothSegB k xk := by
  ext p; by_cases h0 : (xk : ℝ) = 0
  · have hB : sawtoothSegB k xk = {(⟨toothLeft k, segBX_mem k⟩, 0)} :=
      Set.eq_singleton_iff_unique_mem.mpr ⟨⟨0, by ext <;> simp [sawtoothSegBMap_fst,
        sawtoothSegBMap_snd, toothLeft]⟩, fun q ⟨t, ht⟩ ↦ ht ▸ (by
        ext; · exact sawtoothSegBMap_fst k xk t
        · rw [sawtoothSegBMap_snd, h0]; simp)⟩
    constructor
    · rintro ⟨s, hs, rfl⟩
      refine Or.inl ⟨⟨(toothRight k - s) / (toothRight k - toothLeft k),
        div_nonneg (sub_nonneg.mpr hs.2) (sub_nonneg.mpr (toothLeft_lt_toothRight k).le),
        div_le_one_of_le₀ (sub_le_sub_left hs.1 _) (sub_nonneg.mpr (toothLeft_lt_toothRight k).le)⟩,
        ?_⟩
      ext; · simp only [toothFun, h0, ↓reduceIte, sawtoothSegAMap_fst]
             rw [Set.projIcc_of_mem zero_le_one ⟨(toothLeft_pos k).le.trans hs.1,
               hs.2.trans (toothRight_le_one k)⟩]
             have := (toothDiff_pos k).ne'; dsimp only [toothLeft, toothRight]; field_simp; ring
      · simp [sawtoothSegAMap_snd, toothFun, h0]
    · rintro (⟨t, rfl⟩ | hpB)
      · have hb := sawtoothSegAMap_fst_bounds k xk t
        refine ⟨(sawtoothSegAMap k xk t).1, ⟨hb.1, hb.2⟩, ?_⟩
        ext; · simp only [toothFun, h0, ↓reduceIte]; rw [Set.projIcc_of_mem zero_le_one
                 ⟨(toothLeft_pos k).le.trans hb.1, hb.2.trans (toothRight_le_one k)⟩]
        · simp [toothFun, h0, sawtoothSegAMap_snd]
      · rw [hB, mem_singleton_iff] at hpB; subst hpB
        exact ⟨toothLeft k, ⟨le_rfl, (toothLeft_lt_toothRight k).le⟩, toothFun_left k xk⟩
  · constructor
    · rintro ⟨s, _, rfl⟩; by_cases hsm : s ≤ toothMid k
      · exact Or.inr ⟨Set.projIcc 0 1 zero_le_one ((s - toothLeft k) / (toothMid k - toothLeft k)),
          by simp [toothFun, h0, hsm]⟩
      · exact Or.inl ⟨Set.projIcc 0 1 zero_le_one
          ((toothRight k - s) / (toothRight k - toothMid k)), by simp [toothFun, h0, hsm]⟩
    · rintro (⟨t, rfl⟩ | ⟨t, rfl⟩)
      · refine ⟨(1 - (t : ℝ)) * toothRight k + (t : ℝ) * toothMid k,
          ⟨by nlinarith [unitInterval.nonneg t, unitInterval.one_sub_nonneg t,
              toothLeft_lt_toothMid k, toothMid_lt_toothRight k],
            by nlinarith [unitInterval.nonneg t, unitInterval.one_sub_nonneg t,
              toothMid_lt_toothRight k]⟩, ?_⟩
        have hm : 0 < toothRight k - toothMid k := sub_pos.mpr (toothMid_lt_toothRight k)
        by_cases ht1 : (t : ℝ) = 1
        · have h1 : t = 1 := Subtype.ext ht1; subst h1
          simp only [toothFun, h0, ↓reduceIte, Set.Icc.coe_one, one_mul, zero_mul, zero_add,
            sub_self, le_rfl]
          rw [div_self (sub_pos.mpr (toothLeft_lt_toothMid k)).ne', Set.projIcc_right]
          exact (sawtoothSegAMap_one_eq_sawtoothSegBMap_one k xk).symm
        · have hgt : toothMid k < (1 - (t : ℝ)) * toothRight k + (t : ℝ) * toothMid k := by
            nlinarith [lt_of_le_of_ne (unitInterval.le_one t) ht1, toothMid_lt_toothRight k]
          simp only [toothFun, h0, ↓reduceIte, not_le.mpr hgt]; congr 1; ext
          rw [show (toothRight k - ((1 - (t : ℝ)) * toothRight k + (t : ℝ) * toothMid k)) /
              (toothRight k - toothMid k) = (t : ℝ) by field_simp [hm.ne']; ring,
            Set.projIcc_of_mem zero_le_one t.2]
      · refine ⟨(1 - (t : ℝ)) * toothLeft k + (t : ℝ) * toothMid k,
          ⟨by nlinarith [unitInterval.nonneg t, unitInterval.one_sub_nonneg t,
                toothLeft_lt_toothMid k],
            by nlinarith [unitInterval.nonneg t, unitInterval.one_sub_nonneg t,
                toothLeft_lt_toothMid k, toothMid_lt_toothRight k]⟩, ?_⟩
        have hl : 0 < toothMid k - toothLeft k := sub_pos.mpr (toothLeft_lt_toothMid k)
        have hle : (1 - (t : ℝ)) * toothLeft k + (t : ℝ) * toothMid k ≤ toothMid k := by
          nlinarith [unitInterval.nonneg t, unitInterval.one_sub_nonneg t, toothLeft_lt_toothMid k]
        simp only [toothFun, h0, ↓reduceIte, hle]; congr 1; ext
        rw [show ((1 - (t : ℝ)) * toothLeft k + (t : ℝ) * toothMid k - toothLeft k) /
            (toothMid k - toothLeft k) = (t : ℝ) by field_simp [hl.ne']; ring,
          Set.projIcc_of_mem zero_le_one t.2]

private noncomputable def toothParam (k : ℕ) (xk : unitInterval)
    (p : unitInterval × unitInterval) : ℝ :=
  if (xk : ℝ) = 0 then (p.1 : ℝ)
  else if (p.1 : ℝ) = toothLeft k then
    toothLeft k + (2 * (p.2 : ℝ) / (xk : ℝ)) * (toothMid k - toothLeft k)
  else toothRight k - ((toothRight k - (p.1 : ℝ)) / (toothRight k - toothLeft k)) *
      (toothRight k - toothMid k)

private lemma toothParam_toothFun {k : ℕ} {xk : unitInterval} {s : ℝ}
    (hs : s ∈ Icc (toothLeft k) (toothRight k)) : toothParam k xk (toothFun k xk s) = s := by
  by_cases h0 : (xk : ℝ) = 0
  · simp only [toothParam, toothFun, h0, ↓reduceIte]
    exact congrArg Subtype.val (Set.projIcc_of_mem zero_le_one
      ⟨(toothLeft_pos k).le.trans hs.1, hs.2.trans (toothRight_le_one k)⟩)
  · have hm1 : 0 < toothMid k - toothLeft k := sub_pos.mpr (toothLeft_lt_toothMid k)
    have hm2 : 0 < toothRight k - toothMid k := sub_pos.mpr (toothMid_lt_toothRight k)
    have hdiff : 0 < toothRight k - toothLeft k := sub_pos.mpr (toothLeft_lt_toothRight k)
    by_cases hsm : s ≤ toothMid k
    · have hu_mem : (s - toothLeft k) / (toothMid k - toothLeft k) ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (sub_nonneg.mpr hs.1) hm1.le, div_le_one_of_le₀ (sub_le_sub_right hsm _) hm1.le⟩
      simp only [toothParam, toothFun, h0, ↓reduceIte, hsm,
        sawtoothSegBMap_fst, sawtoothSegBMap_snd]
      split_ifs with heq
      · rw [Set.projIcc_of_mem zero_le_one hu_mem]; field_simp [h0, hm1.ne']; ring
      · exact False.elim (heq rfl)
    · have hv_mem : (toothRight k - s) / (toothRight k - toothMid k) ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (sub_nonneg.mpr hs.2) hm2.le,
         div_le_one_of_le₀ (sub_le_sub_left (not_le.mp hsm).le _) hm2.le⟩
      have hv_coe : ((Set.projIcc 0 1 zero_le_one ((toothRight k - s) /
          (toothRight k - toothMid k)) : unitInterval) : ℝ) =
          (toothRight k - s) / (toothRight k - toothMid k) :=
        congrArg Subtype.val (Set.projIcc_of_mem zero_le_one hv_mem)
      have hfst_gt : toothLeft k < (toothFun k xk s).1 := by
        simp only [toothFun, h0, ↓reduceIte, hsm, sawtoothSegAMap_fst]; rw [hv_coe, toothLeft]
        have hv_lt : (toothRight k - s) / (toothRight k - toothMid k) < 1 :=
          (div_lt_one hm2).mpr (by linarith [not_le.mp hsm])
        have hcalc : (1 - (toothRight k - s) / (toothRight k - toothMid k)) / ((k : ℝ) + 1) +
            ((toothRight k - s) / (toothRight k - toothMid k)) / ((k : ℝ) + 2) -
            1 / ((k : ℝ) + 2) = (1 - (toothRight k - s) / (toothRight k - toothMid k)) *
              (1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2)) := by ring
        nlinarith [sub_pos.mpr hv_lt, toothDiff_pos k]
      simp only [toothParam, toothFun, h0, ↓reduceIte, hsm, sawtoothSegAMap_fst]
      split_ifs with heq
      · exact False.elim (hfst_gt.ne' (by simpa [toothFun, h0, hsm, sawtoothSegAMap_fst] using heq))
      · rw [hv_coe, show (toothRight k - ((1 - (toothRight k - s) / (toothRight k - toothMid k)) /
          ((k : ℝ) + 1) + ((toothRight k - s) / (toothRight k - toothMid k)) / ((k : ℝ) + 2))) /
          (toothRight k - toothLeft k) = (toothRight k - s) / (toothRight k - toothMid k) by
          dsimp only [toothLeft, toothRight] at hdiff ⊢; field_simp [hdiff.ne', hm2.ne']; ring]
        field_simp [hm2.ne']; ring

private lemma toothFun_injOn (k : ℕ) (xk : unitInterval) :
    InjOn (toothFun k xk) (Icc (toothLeft k) (toothRight k)) := fun _ hs₁ _ hs₂ heq ↦ by
  have h := congrArg (toothParam k xk) heq
  rwa [toothParam_toothFun hs₁, toothParam_toothFun hs₂] at h

private noncomputable def toothIndex (s : ℝ) : ℕ := Nat.floor (1 / s) - 1

private lemma mem_Ioc_tooth_iff {k : ℕ} {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) :
    s ∈ Ioc (toothLeft k) (toothRight k) ↔ toothIndex s = k := by
  have hfl_pos : 1 ≤ Nat.floor (1 / s) := Nat.le_floor (by exact_mod_cast one_le_one_div hs0 hs1)
  constructor
  · rintro ⟨hl, hr⟩; rw [toothLeft] at hl; rw [toothRight] at hr
    have hlo : (k : ℝ) + 1 ≤ 1 / s := (le_div_iff₀ hs0).mpr
      (by have := (le_div_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 1)).mp hr; linarith)
    have hhi : 1 / s < (k : ℝ) + 2 := (div_lt_iff₀ hs0).mpr
      (by have := (div_lt_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 2)).mp hl; linarith)
    have hfl : Nat.floor (1 / s) = k + 1 :=
      Nat.floor_eq_iff (by positivity) |>.mpr ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩
    dsimp [toothIndex]; rw [hfl]; omega
  · intro hk; rw [toothIndex] at hk; have hfl : Nat.floor (1 / s) = k + 1 := by omega
    have hlo : ((k + 1 : ℕ) : ℝ) ≤ 1 / s := by rw [← hfl]; exact Nat.floor_le (by positivity)
    have hhi : 1 / s < ((k + 1 : ℕ) : ℝ) + 1 := by rw [← hfl]; exact Nat.lt_floor_add_one (1 / s)
    push_cast at hlo hhi; rw [toothLeft, toothRight]
    exact ⟨(div_lt_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 2)).mpr
        (by have := (div_lt_iff₀ hs0).mp hhi; linarith),
      (le_div_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 1)).mpr
        (by have := (le_div_iff₀ hs0).mp hlo; linarith)⟩

private lemma mem_Ioc_toothIndex {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) :
    s ∈ Ioc (toothLeft (toothIndex s)) (toothRight (toothIndex s)) :=
  (mem_Ioc_tooth_iff hs0 hs1).mpr rfl

private noncomputable def bottomCurve (x : HilbertCube) (s : ℝ) : unitInterval × unitInterval :=
  if s ≤ 0 then (0, 0) else if 1 ≤ s then (1, 0) else toothFun (toothIndex s) (x (toothIndex s)) s
private lemma bottomCurve_zero (x : HilbertCube) : bottomCurve x 0 = (0, 0) := by simp [bottomCurve]
private lemma bottomCurve_one (x : HilbertCube) : bottomCurve x 1 = (1, 0) := by simp [bottomCurve]

private lemma bottomCurve_eq_toothFun_of_mem_Icc (x : HilbertCube) (k : ℕ) {s : ℝ}
    (hs : s ∈ Icc (toothLeft k) (toothRight k)) : bottomCurve x s = toothFun k (x k) s := by
  have hs0 : 0 < s := (toothLeft_pos k).trans_le hs.1
  have hs1 : s ≤ 1 := hs.2.trans (toothRight_le_one k)
  rcases eq_or_lt_of_le hs.1 with rfl | hlt
  · have hk1 : toothLeft k < 1 := (toothLeft_lt_toothRight k).trans_le (toothRight_le_one k)
    have hlt_succ : toothLeft (k + 1) < toothLeft k := by
      have h := toothLeft_lt_toothRight (k + 1); rwa [toothRight_succ] at h
    have hidx : toothIndex (toothLeft k) = k + 1 :=
      (mem_Ioc_tooth_iff hs0 hs1).mp ⟨hlt_succ, (toothRight_succ k).symm.le⟩
    simp only [bottomCurve, not_le.mpr hs0, ↓reduceIte, not_le.mpr hk1, hidx]
    have h_eq : toothFun (k + 1) (x (k + 1)) (toothRight (k + 1)) =
        toothFun k (x k) (toothLeft k) :=
      by rw [toothFun_right, toothFun_left]; ext <;> simp [toothRight_succ]
    simpa [toothRight_succ] using h_eq
  · rcases eq_or_lt_of_le hs1 with hs_eq1 | hs_lt1
    · subst hs_eq1
      have hk0 : k = 0 := by
        have h1 : toothIndex 1 = k := (mem_Ioc_tooth_iff zero_lt_one le_rfl).mp ⟨hlt, hs.2⟩
        simpa [toothIndex] using h1.symm
      subst hk0
      have h_eq : (1, 0) = toothFun 0 (x 0) (toothRight 0) :=
        by rw [toothFun_right]; ext <;> simp [toothRight]
      rw [bottomCurve_one]; simpa [toothRight] using h_eq
    · have hidx : toothIndex s = k := (mem_Ioc_tooth_iff hs0 hs1).mp ⟨hlt, hs.2⟩
      simp [bottomCurve, not_le.mpr hs0, not_le.mpr hs_lt1, hidx]

private lemma bottomCurve_mem_tooth_of_mem_Ioc (x : HilbertCube) {s : ℝ} (hs : s ∈ Ioc 0 1) :
    bottomCurve x s ∈ sawtoothSegA (toothIndex s) (x (toothIndex s)) ∪
      sawtoothSegB (toothIndex s) (x (toothIndex s)) := by
  have hs_mem := mem_Ioc_toothIndex hs.1 hs.2
  rw [bottomCurve_eq_toothFun_of_mem_Icc x (toothIndex s) (Ioc_subset_Icc_self hs_mem),
    ← toothFun_image_Icc]
  exact mem_image_of_mem _ (Ioc_subset_Icc_self hs_mem)

private lemma bottomCurve_mem_sawtoothProdSet (x : HilbertCube) {s : ℝ} (hs : s ∈ Icc 0 1) :
    bottomCurve x s ∈ sawtoothProdSet x := by
  rcases eq_or_lt_of_le hs.1 with rfl | hs0
  · rw [bottomCurve_zero]; exact mem_sawtoothProdSet_iff.mpr (Or.inl rfl)
  · exact mem_sawtoothProdSet_iff.mpr
      (Or.inr (Or.inr (Or.inr ⟨toothIndex s, bottomCurve_mem_tooth_of_mem_Ioc x ⟨hs0, hs.2⟩⟩)))

private lemma bottomCurve_fst_pos_of_mem_Ioc (x : HilbertCube) {s : ℝ} (hs : s ∈ Ioc 0 1) :
    0 < ((bottomCurve x s).1 : ℝ) :=
  (toothLeft_pos (toothIndex s)).trans_le
    (sawtoothSeg_fst_bounds (bottomCurve_mem_tooth_of_mem_Ioc x hs)).1

private lemma bottomCurve_fst_lt_one_of_mem_Ioo (x : HilbertCube) {s : ℝ} (hs : s ∈ Ioo 0 1) :
    ((bottomCurve x s).1 : ℝ) < 1 := by
  have hs_mem := mem_Ioc_toothIndex hs.1 hs.2.le; set k := toothIndex s
  rcases eq_or_ne k 0 with hk0 | hk_pos
  · rw [bottomCurve_eq_toothFun_of_mem_Icc x k (Ioc_subset_Icc_self hs_mem), hk0]
    by_cases h0 : (x 0 : ℝ) = 0
    · simp only [toothFun, h0, ↓reduceIte]
      rw [Set.projIcc_of_mem zero_le_one ⟨hs.1.le, hs.2.le⟩]; exact hs.2
    · by_cases hsm : s ≤ toothMid 0
      · simp only [toothFun, h0, ↓reduceIte, hsm, sawtoothSegBMap_fst]; norm_num
      · have hm2 : 0 < toothRight 0 - toothMid 0 := sub_pos.mpr (toothMid_lt_toothRight 0)
        have hv : 0 < (toothRight 0 - s) / (toothRight 0 - toothMid 0) :=
          div_pos (by rw [toothRight]; push_cast; linarith [hs.2]) hm2
        have hv1 : (toothRight 0 - s) / (toothRight 0 - toothMid 0) ≤ 1 :=
          div_le_one_of_le₀ (by linarith [not_le.mp hsm]) hm2.le
        simp only [toothFun, h0, ↓reduceIte, hsm, sawtoothSegAMap_fst]
        rw [Set.projIcc_of_mem zero_le_one ⟨hv.le, hv1⟩]; push_cast; linarith
  · have hle : ((bottomCurve x s).1 : ℝ) ≤ 1 / ((k : ℝ) + 1) :=
      (sawtoothSeg_fst_bounds (bottomCurve_mem_tooth_of_mem_Ioc x ⟨hs.1, hs.2.le⟩)).2
    have hlt : 1 / ((k : ℝ) + 1) < 1 := div_lt_one (by positivity) |>.mpr
      (by exact_mod_cast Nat.lt_succ_of_le (Nat.one_le_iff_ne_zero.mpr hk_pos))
    exact hle.trans_lt hlt

private lemma bottomCurve_snd_lt_one_of_mem_Ioo (x : HilbertCube) {s : ℝ} (hs : s ∈ Ioo 0 1) :
    ((bottomCurve x s).2 : ℝ) < 1 :=
  lt_of_le_of_lt (sawtoothSeg_snd_le (bottomCurve_mem_tooth_of_mem_Ioc x ⟨hs.1, hs.2.le⟩))
    (by linarith [unitInterval.le_one (x (toothIndex s))])

private lemma toothFun_Ioc_disjoint_of_lt (x : HilbertCube) {k₁ k₂ : ℕ} (hk : k₁ < k₂)
    {s₁ s₂ : ℝ} (hs₁ : s₁ ∈ Ioc (toothLeft k₁) (toothRight k₁))
    (hs₂ : s₂ ∈ Ioc (toothLeft k₂) (toothRight k₂)) :
    toothFun k₁ (x k₁) s₁ ≠ toothFun k₂ (x k₂) s₂ := by
  intro heq
  have hp1 : toothFun k₁ (x k₁) s₁ ∈ sawtoothSegA k₁ (x k₁) ∪ sawtoothSegB k₁ (x k₁) :=
    (toothFun_image_Icc k₁ (x k₁)).symm ▸ mem_image_of_mem _ (Ioc_subset_Icc_self hs₁)
  have hp2 : toothFun k₂ (x k₂) s₂ ∈ sawtoothSegA k₂ (x k₂) ∪ sawtoothSegB k₂ (x k₂) :=
    (toothFun_image_Icc k₂ (x k₂)).symm ▸ mem_image_of_mem _ (Ioc_subset_Icc_self hs₂)
  have hfst := congrArg (fun p : unitInterval × unitInterval ↦ (p.1 : ℝ)) heq
  have h_le : (1 : ℝ) / ((k₂ : ℝ) + 1) ≤ 1 / ((k₁ : ℝ) + 2) := by
    have hk_cast : ((k₁ + 2 : ℕ) : ℝ) ≤ ((k₂ + 1 : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
    push_cast at hk_cast; gcongr
  have h_eq1 : ((toothFun k₁ (x k₁) s₁).1 : ℝ) = toothLeft k₁ := by
    rw [toothLeft]; linarith [(sawtoothSeg_fst_bounds hp1).1, (sawtoothSeg_fst_bounds hp2).2, hfst]
  have h_eq2 : ((toothFun k₂ (x k₂) s₂).1 : ℝ) = toothRight k₂ := by
    rw [toothRight]; linarith [(sawtoothSeg_fst_bounds hp1).1, (sawtoothSeg_fst_bounds hp2).2, hfst]
  have h_snd2 : ((toothFun k₂ (x k₂) s₂).2 : ℝ) = 0 := by
    rcases hp2 with ⟨t, ht⟩ | ⟨t, ht⟩
    · have ht1 : (1 - (t : ℝ)) / ((k₂ : ℝ) + 1) + (t : ℝ) / ((k₂ : ℝ) + 2) =
          1 / ((k₂ : ℝ) + 1) := (sawtoothSegAMap_fst k₂ (x k₂) t).symm.trans
            ((congrArg (fun p ↦ (p.1 : ℝ)) ht).trans h_eq2)
      have ht2 := (sawtoothSegAMap_snd k₂ (x k₂) t).symm.trans (congrArg (fun p ↦ (p.2 : ℝ)) ht)
      have hmul : (t : ℝ) * (1 / ((k₂ : ℝ) + 1) - 1 / ((k₂ : ℝ) + 2)) = 0 :=
        by linear_combination -ht1
      rw [(mul_eq_zero.mp hmul).resolve_right (toothDiff_pos k₂).ne', zero_mul] at ht2
      exact ht2.symm
    · exact False.elim ((toothLeft_lt_toothRight k₂).ne
        ((sawtoothSegBMap_fst k₂ (x k₂) t).symm.trans
          ((congrArg (fun p ↦ (p.1 : ℝ)) ht).trans h_eq2)))
  have h_p1_eq : toothFun k₁ (x k₁) s₁ = toothFun k₁ (x k₁) (toothLeft k₁) := by
    rw [toothFun_left]; ext; · exact h_eq1
    · rw [← congrArg (fun p : unitInterval × unitInterval ↦ (p.2 : ℝ)) heq] at h_snd2; exact h_snd2
  exact hs₁.1.ne' (toothFun_injOn k₁ (x k₁) (Ioc_subset_Icc_self hs₁)
    ⟨le_rfl, (toothLeft_lt_toothRight k₁).le⟩ h_p1_eq)

private lemma bottomCurve_injOn (x : HilbertCube) : InjOn (bottomCurve x) (Icc 0 1) := by
  intro s₁ hs₁ s₂ hs₂ heq
  rcases eq_or_lt_of_le hs₁.1 with rfl | hs₁0 <;> rcases eq_or_lt_of_le hs₂.1 with rfl | hs₂0
  · rfl
  · exact False.elim ((bottomCurve_fst_pos_of_mem_Ioc x ⟨hs₂0, hs₂.2⟩).ne'
      (by rw [← heq, bottomCurve_zero]; rfl))
  · exact False.elim ((bottomCurve_fst_pos_of_mem_Ioc x ⟨hs₁0, hs₁.2⟩).ne'
      (by rw [heq, bottomCurve_zero]; rfl))
  · have hm₁ := mem_Ioc_toothIndex hs₁0 hs₁.2; have hm₂ := mem_Ioc_toothIndex hs₂0 hs₂.2
    rw [bottomCurve_eq_toothFun_of_mem_Icc x (toothIndex s₁) (Ioc_subset_Icc_self hm₁),
      bottomCurve_eq_toothFun_of_mem_Icc x (toothIndex s₂) (Ioc_subset_Icc_self hm₂)] at heq
    rcases lt_trichotomy (toothIndex s₁) (toothIndex s₂) with hlt | heqk | hgt
    · exact False.elim (toothFun_Ioc_disjoint_of_lt x hlt hm₁ hm₂ heq)
    · have heq' : toothFun (toothIndex s₁) (x (toothIndex s₁)) s₁ =
          toothFun (toothIndex s₁) (x (toothIndex s₁)) s₂ := by simpa [heqk] using heq
      exact toothFun_injOn (toothIndex s₁) (x (toothIndex s₁)) (Ioc_subset_Icc_self hm₁)
        (by rw [heqk]; exact Ioc_subset_Icc_self hm₂) heq'
    · exact False.elim (toothFun_Ioc_disjoint_of_lt x hgt hm₂ hm₁ heq.symm)

private lemma continuousOn_bottomCurve_Icc (x : HilbertCube) (K : ℕ) :
    ContinuousOn (bottomCurve x) (Icc (toothLeft K) 1) := by
  induction K with
  | zero => exact (by simp [toothRight] : Icc (toothLeft 0) 1 = Icc (toothLeft 0) (toothRight 0)) ▸
      (continuous_toothFun 0 (x 0)).continuousOn.congr fun s hs ↦
        bottomCurve_eq_toothFun_of_mem_Icc x 0 hs
  | succ K ih =>
    have hsplit : Icc (toothLeft (K + 1)) 1 =
        Icc (toothLeft (K + 1)) (toothRight (K + 1)) ∪ Icc (toothLeft K) 1 := by
      have hle : toothRight (K + 1) ≤ 1 :=
        (toothRight_succ K).symm ▸ (toothLeft_lt_toothRight K).le.trans (toothRight_le_one K)
      rw [← Icc_union_Icc_eq_Icc (toothLeft_lt_toothRight (K + 1)).le hle, toothRight_succ]
    rw [hsplit, continuousOn_union_iff_of_isClosed isClosed_Icc isClosed_Icc]
    exact ⟨(continuous_toothFun (K + 1) (x (K + 1))).continuousOn.congr fun s hs ↦
      bottomCurve_eq_toothFun_of_mem_Icc x (K + 1) hs, ih⟩

private lemma continuous_bottomCurve (x : HilbertCube) (hx : x ∈ cZeroCube) :
    Continuous (bottomCurve x) := by
  rw [continuous_iff_continuousAt]; intro s; rcases lt_trichotomy s 0 with hs_lt | rfl | hs_gt
  · refine (continuousAt_const (y := (0, 0))).congr ?_
    filter_upwards [isOpen_Iio.mem_nhds hs_lt] with t ht; simp [bottomCurve, (ht : t < 0).le]
  · rw [ContinuousAt, bottomCurve_zero, Prod.tendsto_iff]; constructor
    · rw [tendsto_subtype_rng, Metric.tendsto_nhds]; intro ε hε
      filter_upwards [Metric.ball_mem_nhds 0 (lt_min (half_pos hε) one_pos)] with s hs
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hs
      simp only [Real.dist_eq, Set.Icc.coe_zero, sub_zero, abs_of_nonneg (unitInterval.nonneg _)]
      by_cases hs0 : s ≤ 0; · simp [bottomCurve, hs0, hε]
      · have hs_abs := abs_lt.mp hs; have hs1 : s < 1 := hs_abs.2.trans_le (min_le_right _ _)
        have hs_mem := mem_Ioc_toothIndex (not_le.mp hs0) hs1.le
        have hle1 : ((bottomCurve x s).1 : ℝ) ≤ 1 / ((toothIndex s : ℝ) + 1) :=
          (sawtoothSeg_fst_bounds (bottomCurve_mem_tooth_of_mem_Ioc x ⟨not_le.mp hs0, hs1.le⟩)).2
        have hle2 : (1 : ℝ) / ((toothIndex s : ℝ) + 1) ≤ 2 * (1 / ((toothIndex s : ℝ) + 2)) := by
          rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]; linarith
        have h3 : (1 : ℝ) / ((toothIndex s : ℝ) + 2) < s := hs_mem.1
        linarith [hs_abs.2, min_le_left (ε / 2) 1]
    · rw [tendsto_subtype_rng, Metric.tendsto_nhds]; intro ε hε
      rw [mem_cZeroCube_iff, Metric.tendsto_atTop] at hx; obtain ⟨K, hK⟩ := hx ε hε
      filter_upwards [Metric.ball_mem_nhds 0 (toothLeft_pos K)] with s hs
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hs
      simp only [Real.dist_eq, Set.Icc.coe_zero, sub_zero, abs_of_nonneg (unitInterval.nonneg _)]
      by_cases hs0 : s ≤ 0; · simp [bottomCurve, hs0, hε]
      · have hs_lt_K : s < toothLeft K := (abs_lt.mp hs).2
        have hs1 : s ≤ 1 :=
          hs_lt_K.le.trans ((toothLeft_lt_toothRight K).le.trans (toothRight_le_one K))
        have hK_le : K ≤ toothIndex s := by
          have hlt : toothLeft (toothIndex s) < toothLeft K :=
            (mem_Ioc_toothIndex (not_le.mp hs0) hs1).1.trans hs_lt_K
          rw [toothLeft, toothLeft, one_div, one_div] at hlt
          have hnat : K + 1 < toothIndex s + 1 + 1 := by exact_mod_cast
            (by linarith [(inv_lt_inv₀ (by positivity) (by positivity)).mp hlt] :
              (K : ℝ) + 1 < ((toothIndex s : ℝ) + 1) + 1)
          omega
        have hxk := hK (toothIndex s) hK_le
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (unitInterval.nonneg _)] at hxk
        linarith [sawtoothSeg_snd_le (bottomCurve_mem_tooth_of_mem_Ioc x ⟨not_le.mp hs0, hs1⟩),
          unitInterval.nonneg (x (toothIndex s))]
  · rcases lt_or_ge s 1 with hs_lt1 | hs_ge1
    · obtain ⟨K, hK⟩ := exists_nat_one_div_lt hs_gt
      have hK_lt : toothLeft K < s :=
        (by rw [toothLeft]; gcongr; linarith : toothLeft K < 1 / ((K : ℝ) + 1)).trans hK
      exact (continuousOn_bottomCurve_Icc x K).continuousAt (Icc_mem_nhds hK_lt hs_lt1)
    · rcases eq_or_lt_of_le hs_ge1 with rfl | hs_gt1
      · have heq : EqOn (bottomCurve x) (fun _ ↦ (1, 0)) (Ici 1) := fun t ht ↦ by
          have ht1 : 1 ≤ t := mem_Ici.mp ht
          simp [bottomCurve, not_le.mpr (zero_lt_one.trans_le ht1), ht1]
        exact continuousAt_iff_continuous_left_right.mpr ⟨((continuousOn_bottomCurve_Icc x
          0).continuousWithinAt ⟨by rw [toothLeft]; norm_num, le_rfl⟩).mono_of_mem_nhdsWithin
          (Icc_mem_nhdsLE (by rw [toothLeft]; norm_num)),
          continuousWithinAt_const.congr heq (by simp [bottomCurve])⟩
      · refine (continuousAt_const (y := (1, 0))).congr ?_
        filter_upwards [isOpen_Ioi.mem_nhds hs_gt1] with t ht
        have ht1 : 1 ≤ t := (ht : 1 < t).le
        simp [bottomCurve, not_le.mpr (zero_lt_one.trans_le ht1), ht1]

private noncomputable def loopMap (x : HilbertCube) (s : ℝ) : unitInterval × unitInterval :=
  if s ≤ 1 then bottomCurve x s else if s ≤ 2 then (1, Set.projIcc 0 1 zero_le_one (s - 1))
  else if s ≤ 3 then (Set.projIcc 0 1 zero_le_one (3 - s), 1)
  else (0, Set.projIcc 0 1 zero_le_one (4 - s))

private lemma continuous_loopMap (x : HilbertCube) (hx : x ∈ cZeroCube) :
    Continuous (loopMap x) :=
  Continuous.if_le (continuous_bottomCurve x hx) (Continuous.if_le (continuous_const.prodMk
    (continuous_projIcc.comp (continuous_id.sub continuous_const))) (Continuous.if_le
    ((continuous_projIcc.comp (continuous_const.sub continuous_id)).prodMk continuous_const)
    (continuous_const.prodMk (continuous_projIcc.comp (continuous_const.sub continuous_id)))
    continuous_id continuous_const fun s hs ↦ by norm_num [hs])
    continuous_id continuous_const fun s hs ↦ by norm_num [hs])
    continuous_id continuous_const fun s hs ↦ by norm_num [hs, bottomCurve_one]

private lemma loopMap_zero (x : HilbertCube) : loopMap x 0 = (0, 0) := by
  simp [loopMap, bottomCurve_zero]
private lemma loopMap_four (x : HilbertCube) : loopMap x 4 = (0, 0) := by norm_num [loopMap]

private lemma loopMap_image_Ico (x : HilbertCube) :
    loopMap x '' Ico 0 4 = sawtoothProdSet x := by
  ext p; constructor
  · rintro ⟨s, hs, rfl⟩; by_cases h1 : s ≤ 1
    · simp only [loopMap, h1, ↓reduceIte]; exact bottomCurve_mem_sawtoothProdSet x ⟨hs.1, h1⟩
    · by_cases h2 : s ≤ 2
      · simp only [loopMap, h1, h2, ↓reduceIte]
        exact mem_sawtoothProdSet_iff.mpr (Or.inr (Or.inr (Or.inl rfl)))
      · by_cases h3 : s ≤ 3 <;> simp only [loopMap, h1, h2, h3, ↓reduceIte]
        · exact mem_sawtoothProdSet_iff.mpr (Or.inr (Or.inl rfl))
        · exact mem_sawtoothProdSet_iff.mpr (Or.inl rfl)
  · intro hp; rcases mem_sawtoothProdSet_iff.mp hp with hp_l | hp_t | hp_r | ⟨k, hp_k⟩
    · have hp1 : p.1 = 0 := hp_l
      rcases eq_or_lt_of_le (unitInterval.nonneg p.2) with hp20 | hp2_pos
      · exact ⟨0, ⟨le_rfl, by norm_num⟩, by rw [loopMap_zero]; ext <;> simp [hp1, hp20.symm]⟩
      · rcases eq_or_lt_of_le (unitInterval.le_one p.2) with hp21 | hp2_lt1
        · exact ⟨3, ⟨by norm_num, by norm_num⟩, by norm_num [loopMap]; ext <;> simp [hp1, hp21]⟩
        · refine ⟨4 - (p.2 : ℝ), ⟨by linarith, by linarith⟩, ?_⟩
          simp only [loopMap, show ¬ (4 - (p.2 : ℝ) ≤ 1) by linarith,
            show ¬ (4 - (p.2 : ℝ) ≤ 2) by linarith,
            show ¬ (4 - (p.2 : ℝ) ≤ 3) by linarith, ↓reduceIte]
          ext; · simp [hp1]
          · rw [show 4 - (4 - (p.2 : ℝ)) = (p.2 : ℝ) by ring,
              Set.projIcc_of_mem zero_le_one p.2.2]
    · have hp2 : p.2 = 1 := hp_t
      refine ⟨3 - (p.1 : ℝ), ⟨by linarith [unitInterval.le_one p.1],
        by linarith [unitInterval.nonneg p.1]⟩, ?_⟩
      rcases eq_or_lt_of_le (unitInterval.le_one p.1) with hp11 | hp1_lt1
      · norm_num [loopMap, hp11]; ext <;> simp [hp11, hp2]
      · simp only [loopMap, show ¬ (3 - (p.1 : ℝ) ≤ 1) by linarith,
          show ¬ (3 - (p.1 : ℝ) ≤ 2) by linarith,
          show 3 - (p.1 : ℝ) ≤ 3 by linarith [unitInterval.nonneg p.1], ↓reduceIte]
        ext; · rw [show 3 - (3 - (p.1 : ℝ)) = (p.1 : ℝ) by ring,
          Set.projIcc_of_mem zero_le_one p.1.2]
        · simp [hp2]
    · have hp1 : p.1 = 1 := hp_r
      refine ⟨1 + (p.2 : ℝ), ⟨by linarith [unitInterval.nonneg p.2],
        by linarith [unitInterval.le_one p.2]⟩, ?_⟩
      rcases eq_or_lt_of_le (unitInterval.nonneg p.2) with hp20 | hp2_pos
      · simp only [loopMap, ← hp20, add_zero, le_rfl, ↓reduceIte, bottomCurve_one]
        ext <;> simp [hp1, hp20.symm]
      · simp only [loopMap, show ¬ (1 + (p.2 : ℝ) ≤ 1) by linarith,
          show 1 + (p.2 : ℝ) ≤ 2 by linarith [unitInterval.le_one p.2], ↓reduceIte]
        ext; · simp [hp1]
        · rw [show 1 + (p.2 : ℝ) - 1 = (p.2 : ℝ) by ring, Set.projIcc_of_mem zero_le_one p.2.2]
    · have hp_k' : p ∈ toothFun k (x k) '' Icc (toothLeft k) (toothRight k) := by
        rw [toothFun_image_Icc]; exact hp_k
      obtain ⟨s, hs, rfl⟩ := hp_k'
      have hs01 : s ∈ Icc (0 : ℝ) 1 :=
        ⟨(toothLeft_pos k).le.trans hs.1, hs.2.trans (toothRight_le_one k)⟩
      refine ⟨s, ⟨hs01.1, hs01.2.trans_lt (by norm_num)⟩, ?_⟩
      simp only [loopMap, hs01.2, ↓reduceIte]; exact bottomCurve_eq_toothFun_of_mem_Icc x k hs

private noncomputable def edgeParam (p : unitInterval × unitInterval) : ℝ :=
  if p.1 = 1 then 1 + (p.2 : ℝ) else if p.2 = 1 then 3 - (p.1 : ℝ) else 4 - (p.2 : ℝ)

private lemma edgeParam_loopMap {x : HilbertCube} {s : ℝ} (hs : s ∈ Ico 1 4) :
    edgeParam (loopMap x s) = s := by
  rcases eq_or_lt_of_le hs.1 with rfl | hs1
  · norm_num [loopMap, bottomCurve_one, edgeParam]
  · by_cases hs2 : s ≤ 2
    · simp only [loopMap, not_le.mpr hs1, hs2, ↓reduceIte, edgeParam]
      rw [Set.projIcc_of_mem zero_le_one ⟨by linarith, by linarith⟩]; ring
    · by_cases hs3 : s ≤ 3
      · simp only [loopMap, not_le.mpr hs1, hs2, hs3, ↓reduceIte, edgeParam]
        have hcoe : (Set.projIcc 0 1 zero_le_one (3 - s) : ℝ) = 3 - s :=
          congrArg Subtype.val (Set.projIcc_of_mem zero_le_one ⟨by linarith, by linarith⟩)
        split_ifs with h1
        · have h1' : (3 - s) = 1 := hcoe.symm.trans (congrArg Subtype.val h1); linarith
        · rw [hcoe]; ring
      · simp only [loopMap, not_le.mpr hs1, hs2, hs3, ↓reduceIte, edgeParam]
        have hcoe : (Set.projIcc 0 1 zero_le_one (4 - s) : ℝ) = 4 - s :=
          congrArg Subtype.val (Set.projIcc_of_mem zero_le_one ⟨by linarith [hs.2], by linarith⟩)
        split_ifs with h1 h2
        · exact False.elim (zero_ne_one h1)
        · have h2' : (4 - s) = 1 := hcoe.symm.trans (congrArg Subtype.val h2); linarith
        · rw [hcoe]; ring

private lemma loopMap_Ioo_ne_Ico {x : HilbertCube} {s₁ s₂ : ℝ}
    (hs₁ : s₁ ∈ Ico 0 1) (hs₂ : s₂ ∈ Ico 1 4) : loopMap x s₁ ≠ loopMap x s₂ := by
  intro heq
  have h2_prop : (loopMap x s₂).1 = 0 ∨ (loopMap x s₂).1 = 1 ∨ (loopMap x s₂).2 = 1 := by
    rcases eq_or_lt_of_le hs₂.1 with rfl | h1
    · simp [loopMap, bottomCurve_one]
    · by_cases h2 : s₂ ≤ 2
      · simp [loopMap, not_le.mpr h1, h2]
      · by_cases h3 : s₂ ≤ 3 <;> simp [loopMap, not_le.mpr h1, h2, h3]
  rcases eq_or_lt_of_le hs₁.1 with rfl | hs₁_pos
  · rw [loopMap_zero] at heq; rcases eq_or_lt_of_le hs₂.1 with rfl | h1
    · simp only [loopMap, le_rfl, ↓reduceIte, bottomCurve_one, Prod.mk.injEq] at heq
      exact zero_ne_one heq.1
    · by_cases h2 : s₂ ≤ 2
      · simp only [loopMap, not_le.mpr h1, h2, ↓reduceIte, Prod.mk.injEq] at heq
        exact zero_ne_one heq.1
      · by_cases h3 : s₂ ≤ 3 <;> simp only [loopMap, not_le.mpr h1, h2, h3, ↓reduceIte,
          Prod.mk.injEq] at heq
        · exact zero_ne_one heq.2
        · have h_snd := congrArg Subtype.val heq.2
          rw [Set.Icc.coe_zero, Set.projIcc_of_mem zero_le_one
            ⟨by linarith [hs₂.2], by linarith⟩] at h_snd; linarith [hs₂.2]
  · have hp : ((loopMap x s₁).1 : ℝ) ∈ Ioo 0 1 ∧ ((loopMap x s₁).2 : ℝ) < 1 := by
      simp only [loopMap, hs₁.2.le, ↓reduceIte]
      exact ⟨⟨bottomCurve_fst_pos_of_mem_Ioc x ⟨hs₁_pos, hs₁.2.le⟩,
        bottomCurve_fst_lt_one_of_mem_Ioo x ⟨hs₁_pos, hs₁.2⟩⟩,
        bottomCurve_snd_lt_one_of_mem_Ioo x ⟨hs₁_pos, hs₁.2⟩⟩
    rcases h2_prop with h | h | h <;> rw [← heq] at h <;> rw [h] at hp
    · exact hp.1.1.ne rfl
    · exact hp.1.2.ne rfl
    · exact hp.2.ne rfl

private lemma loopMap_injOn_Ico (x : HilbertCube) : InjOn (loopMap x) (Ico 0 4) := by
  intro s₁ hs₁ s₂ hs₂ heq; by_cases ha1 : s₁ < 1 <;> by_cases ha2 : s₂ < 1
  · simp only [loopMap, ha1.le, ha2.le, ↓reduceIte] at heq
    exact bottomCurve_injOn x ⟨hs₁.1, ha1.le⟩ ⟨hs₂.1, ha2.le⟩ heq
  · exact False.elim (loopMap_Ioo_ne_Ico ⟨hs₁.1, ha1⟩ ⟨not_lt.mp ha2, hs₂.2⟩ heq)
  · exact False.elim (loopMap_Ioo_ne_Ico ⟨hs₂.1, ha2⟩ ⟨not_lt.mp ha1, hs₁.2⟩ heq.symm)
  · have h := congrArg edgeParam heq
    rwa [edgeParam_loopMap ⟨not_lt.mp ha1, hs₁.2⟩,
      edgeParam_loopMap ⟨not_lt.mp ha2, hs₂.2⟩] at h

/-- Explicit homeomorphism `Circle ≃ₜ (sawtooth x).1` when `x ∈ cZeroCube`. -/
@[no_expose]
noncomputable def circleHomeomorphSawtooth (x : HilbertCube) (hx : x ∈ cZeroCube) :
    Circle ≃ₜ (sawtooth x).1 := by
  have h4 : Fact ((0 : ℝ) < 4) := ⟨by norm_num⟩
  let F : AddCircle (4 : ℝ) → sawtoothProdSet x := fun z ↦
    ⟨AddCircle.liftIco 4 0 (loopMap x) z, by
      obtain ⟨s, hs, rfl⟩ := AddCircle.eq_coe_Ico z
      rw [AddCircle.liftIco_zero_coe_apply hs, ← loopMap_image_Ico x]
      exact mem_image_of_mem _ hs⟩
  have hF_cont : Continuous F := Continuous.subtype_mk (AddCircle.liftIco_zero_continuous
    ((loopMap_zero x).trans (loopMap_four x).symm) (continuous_loopMap x hx).continuousOn) _
  have hF_bij : Bijective F := ⟨fun z₁ z₂ hz ↦ by
      obtain ⟨s₁, hs₁, rfl⟩ := AddCircle.eq_coe_Ico z₁
      obtain ⟨s₂, hs₂, rfl⟩ := AddCircle.eq_coe_Ico z₂
      have hval := congrArg Subtype.val hz
      simp only [F, AddCircle.liftIco_zero_coe_apply hs₁,
        AddCircle.liftIco_zero_coe_apply hs₂] at hval
      exact congrArg ((↑) : ℝ → AddCircle (4 : ℝ)) (loopMap_injOn_Ico x hs₁ hs₂ hval),
    fun ⟨p, hp⟩ ↦ by
      rw [← loopMap_image_Ico x] at hp; obtain ⟨s, hs, rfl⟩ := hp
      refine ⟨(s : AddCircle (4 : ℝ)), Subtype.ext ?_⟩
      change AddCircle.liftIco 4 0 (loopMap x) (s : AddCircle (4 : ℝ)) = loopMap x s
      exact AddCircle.liftIco_zero_coe_apply hs⟩
  have hrng : cubeTwoHomeomorphProd.symm '' sawtoothProdSet x = ((sawtooth x).1 : Set (Cube 2)) :=
    ((coe_sawtooth x).trans (sawtoothSet_def x)).symm
  exact ((AddCircle.homeomorphCircle (by norm_num : (4 : ℝ) ≠ 0)).symm).trans
    ((Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective F hF_bij) hF_cont).trans
      ((cubeTwoHomeomorphProd.symm.isEmbedding.homeomorphImage (sawtoothProdSet x)).trans
        (Homeomorph.setCongr hrng)))

/-- If `x ∈ cZeroCube`, then `sawtooth x` is homogeneous (homeomorphic to `Circle`), hence
belongs to `homogeneousContinua 2`. -/
theorem sawtooth_mem_homogeneousContinua_of_mem {x : HilbertCube} (hx : x ∈ cZeroCube) :
    sawtooth x ∈ homogeneousContinua 2 := by
  rw [mem_homogeneousContinua_iff_isTopologicallyHomogeneous]
  exact (circleHomeomorphSawtooth x hx).isTopologicallyHomogeneous

/-! ### Part 5: Non-Homogeneity for $x \notin \hat{c}_0$ -/

private lemma exists_pos_le_one_frequently_of_notMem_cZeroCube {x : HilbertCube}
    (hx : x ∉ cZeroCube) : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ N : ℕ, ∃ k ≥ N, δ ≤ (x k : ℝ) := by
  rw [mem_cZeroCube_iff, Metric.tendsto_atTop] at hx; push Not at hx
  obtain ⟨δ, hδ_pos, hfreq⟩ := hx; obtain ⟨k₀, -, hk₀⟩ := hfreq 0
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (unitInterval.nonneg (x k₀))] at hk₀
  refine ⟨δ, hδ_pos, hk₀.trans (unitInterval.le_one (x k₀)), fun N ↦ ?_⟩
  obtain ⟨k, hkN, hk⟩ := hfreq N
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (unitInterval.nonneg (x k))] at hk; exact ⟨k, hkN, hk⟩

private lemma eq_topEdge_of_mem_Wp {x : HilbertCube} {z : unitInterval × unitInterval}
    (hz : z ∈ sawtoothProdSet x) (h1 : 1 / 4 < (z.1 : ℝ)) (h2 : (z.1 : ℝ) < 3 / 4)
    (h3 : 3 / 4 < (z.2 : ℝ)) : (z.2 : ℝ) = 1 := by
  rcases mem_sawtoothProdSet_iff.mp hz with hl | ht | hr | ⟨k, hk⟩
  · linarith [show (z.1 : ℝ) = 0 from congrArg Subtype.val hl]
  · exact congrArg Subtype.val ht
  · linarith [show (z.1 : ℝ) = 1 from congrArg Subtype.val hr]
  · linarith [sawtoothSeg_snd_le hk, unitInterval.le_one (x k)]

private lemma strip_disjoint_Vq {x : HilbertCube} {δ : ℝ} (hδ1 : δ ≤ 1) {k : ℕ}
    {z : unitInterval × unitInterval} (hz : z ∈ sawtoothProdSet x)
    (hz1 : (z.1 : ℝ) < 1 / 2) (hz2_lo : δ / 8 < (z.2 : ℝ)) (hz2_hi : (z.2 : ℝ) < 3 * δ / 8) :
    ¬ (1 / ((k : ℝ) + 2) - (δ / 4) * (1 / ((k : ℝ) + 2) - 1 / ((k : ℝ) + 3)) < (z.1 : ℝ) ∧
        (z.1 : ℝ) < 1 / ((k : ℝ) + 2)) := by
  rintro ⟨h_lo, h_hi⟩
  have hdiff_pos : 0 < 1 / ((k : ℝ) + 2) - 1 / ((k : ℝ) + 3) :=
    sub_pos.mpr (by gcongr; linarith : (1 : ℝ) / ((k : ℝ) + 3) < 1 / ((k : ℝ) + 2))
  have h_ak_gt : 1 / ((k : ℝ) + 3) <
      1 / ((k : ℝ) + 2) - (δ / 4) * (1 / ((k : ℝ) + 2) - 1 / ((k : ℝ) + 3)) := by
    have : (δ / 4) * (1 / ((k : ℝ) + 2) - 1 / ((k : ℝ) + 3)) <
        1 * (1 / ((k : ℝ) + 2) - 1 / ((k : ℝ) + 3)) := by gcongr; linarith
    linarith
  rcases mem_sawtoothProdSet_iff.mp hz with hl | ht | hr | ⟨j, hj⟩
  · linarith [show (z.1 : ℝ) = 0 from congrArg Subtype.val hl,
      show (0 : ℝ) < 1 / ((k : ℝ) + 3) by positivity]
  · linarith [show (z.2 : ℝ) = 1 from congrArg Subtype.val ht]
  · linarith [show (z.1 : ℝ) = 1 from congrArg Subtype.val hr]
  · rcases hj with ⟨t, rfl⟩ | ⟨t, rfl⟩
    · have hb := sawtoothSegAMap_fst_bounds j (x j) t
      have hj_le : j + 1 < k + 3 := by
        have h_gt1 : (1 : ℝ) / ((k : ℝ) + 3) < 1 / ((j : ℝ) + 1) := by linarith [hb.2]
        rw [one_div, one_div] at h_gt1; exact_mod_cast (inv_lt_inv₀ (by positivity)
          (by positivity)).mp h_gt1
      have hk_lt : k + 2 < j + 2 := by
        have h_lt2 : (1 : ℝ) / ((j : ℝ) + 2) < 1 / ((k : ℝ) + 2) := by linarith [hb.1]
        rw [one_div, one_div] at h_lt2; exact_mod_cast (inv_lt_inv₀ (by positivity)
          (by positivity)).mp h_lt2
      have hjk : j = k + 1 := by omega
      subst hjk; rw [sawtoothSegAMap_snd] at hz2_lo; rw [sawtoothSegAMap_fst] at h_lo
      have ht_gt : δ / 4 < (t : ℝ) := by
        have hmul : (t : ℝ) * ((x (k + 1) : ℝ) / 2) ≤ (t : ℝ) * (1 / 2) :=
          by gcongr; exacts [unitInterval.nonneg t, unitInterval.le_one _]
        linarith
      have hlin : (1 - (t : ℝ)) / (((k + 1 : ℕ) : ℝ) + 1) + (t : ℝ) / (((k + 1 : ℕ) : ℝ) + 2) =
          1 / ((k : ℝ) + 2) - (t : ℝ) * (1 / ((k : ℝ) + 2) - 1 / ((k : ℝ) + 3)) :=
        by push_cast; ring
      linarith [mul_lt_mul_of_pos_right ht_gt hdiff_pos]
    · rw [sawtoothSegBMap_fst] at h_lo h_hi
      have hk1 : j + 2 < k + 3 := by
        have h1 : (1 : ℝ) / ((k : ℝ) + 3) < 1 / ((j : ℝ) + 2) := h_ak_gt.trans h_lo
        rw [one_div, one_div] at h1; exact_mod_cast (inv_lt_inv₀ (by positivity)
          (by positivity)).mp h1
      have hk2 : k + 2 < j + 2 := by
        rw [one_div, one_div] at h_hi; exact_mod_cast (inv_lt_inv₀ (by positivity)
          (by positivity)).mp h_hi
      omega

private lemma isOpen_box_sawtoothProdSet {x : HilbertCube} {a b c d : ℝ} :
    IsOpen {z : sawtoothProdSet x | (a < (z.1.1 : ℝ) ∧ (z.1.1 : ℝ) < b) ∧
      (c < (z.1.2 : ℝ) ∧ (z.1.2 : ℝ) < d)} :=
  ((isOpen_Ioo : IsOpen {t : ℝ | a < t ∧ t < b}).preimage (continuous_subtype_val.comp
    (continuous_fst.comp continuous_subtype_val))).inter ((isOpen_Ioo : IsOpen
    {t : ℝ | c < t ∧ t < d}).preimage (continuous_subtype_val.comp
    (continuous_snd.comp continuous_subtype_val)))

/-- If `x ∉ cZeroCube`, then `sawtooth x` is not homogeneous, hence does not belong to
`homogeneousContinua 2`. -/
theorem sawtooth_notMem_homogeneousContinua_of_notMem {x : HilbertCube} (hx : x ∉ cZeroCube) :
    sawtooth x ∉ homogeneousContinua 2 := by
  intro hhom; rw [mem_homogeneousContinua_iff_isTopologicallyHomogeneous] at hhom
  obtain ⟨δ, hδ_pos, hδ1, hfreq⟩ := exists_pos_le_one_frequently_of_notMem_cZeroCube hx
  have hrng : cubeTwoHomeomorphProd.symm '' sawtoothProdSet x = ((sawtooth x).1 : Set (Cube 2)) :=
    ((coe_sawtooth x).trans (sawtoothSet_def x)).symm
  let eProd : (sawtooth x).1 ≃ₜ sawtoothProdSet x := ((cubeTwoHomeomorphProd.symm.isEmbedding
    (Y := Cube 2)).homeomorphImage (sawtoothProdSet x) |>.trans (Homeomorph.setCongr hrng)).symm
  let p_pt : unitInterval × unitInterval := (⟨1 / 2, by norm_num, by norm_num⟩, 1)
  let p : sawtoothProdSet x := ⟨p_pt, mem_sawtoothProdSet_iff.mpr (Or.inr (Or.inl rfl))⟩
  let q_pt : unitInterval × unitInterval := (0, ⟨δ / 4, by positivity, by linarith⟩)
  let q : sawtoothProdSet x := ⟨q_pt, mem_sawtoothProdSet_iff.mpr (Or.inl rfl)⟩
  obtain ⟨h, hhq⟩ := eProd.isTopologicallyHomogeneous.exists_homeomorph_apply_eq q p
  let Wp : Set (sawtoothProdSet x) := {z | (1 / 4 < (z.1.1 : ℝ) ∧ (z.1.1 : ℝ) < 3 / 4) ∧
    (3 / 4 < (z.1.2 : ℝ) ∧ (z.1.2 : ℝ) < 2)}
  let Vq : Set (sawtoothProdSet x) := {z | (-1 < (z.1.1 : ℝ) ∧ (z.1.1 : ℝ) < 1 / 2) ∧
    (δ / 8 < (z.1.2 : ℝ) ∧ (z.1.2 : ℝ) < 3 * δ / 8)}
  let U0 : Set (sawtoothProdSet x) := h ⁻¹' Wp ∩ Vq
  have hU0_open : IsOpen U0 := ((isOpen_box_sawtoothProdSet : IsOpen Wp).preimage
    h.continuous).inter isOpen_box_sawtoothProdSet
  obtain ⟨r0, hr0_pos, hr0_ball⟩ := Metric.isOpen_iff.mp (h.isOpenMap U0 hU0_open) p
    ⟨q, ⟨by simp only [mem_preimage, hhq, Wp, p, p_pt]; norm_num,
      by dsimp [Vq, q, q_pt]; constructor <;> constructor <;> linarith⟩, hhq⟩
  let r : ℝ := min r0 (1 / 4)
  have hr_pos : 0 < r := lt_min hr0_pos (by norm_num)
  have hr_le : r ≤ 1 / 4 := min_le_right _ _; have hr_le0 : r ≤ r0 := min_le_left _ _
  let Jr : Set (sawtoothProdSet x) := {z | (1 / 2 - r < (z.1.1 : ℝ) ∧ (z.1.1 : ℝ) < 1 / 2 + r) ∧
    (3 / 4 < (z.1.2 : ℝ) ∧ (z.1.2 : ℝ) < 2)}
  have hJr_sub : Jr ⊆ h '' U0 := fun z hz ↦ hr0_ball <| by
    have hz2_eq : (z.1.2 : ℝ) = 1 :=
      eq_topEdge_of_mem_Wp z.2 (by linarith [hz.1.1, hr_le]) (by linarith [hz.1.2, hr_le]) hz.2.1
    rw [Metric.mem_ball, Subtype.dist_eq, Prod.dist_eq, Subtype.dist_eq, Subtype.dist_eq,
      Real.dist_eq, Real.dist_eq]; dsimp only [p, p_pt]
    refine max_lt (abs_lt.mpr ⟨by linarith [hz.1.1, hr_le0], by linarith [hz.1.2, hr_le0]⟩) ?_
    rw [hz2_eq, Set.Icc.coe_one, sub_self, abs_zero]; exact hr0_pos
  have hJr_conn : IsConnected Jr := by
    let γ : Ioo (1 / 2 - r) (1 / 2 + r) → sawtoothProdSet x := fun t ↦
      ⟨(⟨t.1, by linarith [t.2.1, hr_le], by linarith [t.2.2, hr_le]⟩, 1),
        mem_sawtoothProdSet_iff.mpr (Or.inr (Or.inl rfl))⟩
    have hγ_rng : Set.range γ = Jr := by
      ext z; constructor; · rintro ⟨t, rfl⟩; exact ⟨⟨t.2.1, t.2.2⟩, by dsimp [γ]; norm_num⟩
      · intro hz; refine ⟨⟨(z.1.1 : ℝ), hz.1.1, hz.1.2⟩, Prod.ext (Subtype.ext rfl)
          (Subtype.ext (eq_topEdge_of_mem_Wp z.2 (by linarith [hz.1.1, hr_le])
            (by linarith [hz.1.2, hr_le]) hz.2.1).symm) |> Subtype.ext⟩
    have : ConnectedSpace (Ioo (1 / 2 - r) (1 / 2 + r)) := Subtype.connectedSpace
      (isConnected_Ioo (by linarith))
    rw [← hγ_rng, ← image_univ]; exact isConnected_univ.image γ (Continuous.subtype_mk
      ((Continuous.subtype_mk continuous_subtype_val _).prodMk continuous_const) _).continuousOn
  let U : Set (sawtoothProdSet x) := h ⁻¹' Jr
  have hU_conn : IsConnected U := (by ext z; simp [U, mem_image, h.symm_apply_eq] :
    h.symm '' Jr = U) ▸ hJr_conn.image h.symm h.symm.continuous.continuousOn
  have hU_sub : U ⊆ Vq := fun z hz ↦ let ⟨w, hw, hzw⟩ := hJr_sub hz; (h.injective hzw) ▸ hw.2
  have hq_U : q ∈ U := by change h q ∈ Jr; rw [hhq]; exact ⟨⟨by linarith, by linarith⟩,
    by dsimp [p, p_pt]; norm_num⟩
  obtain ⟨η, hη_pos, hη_ball⟩ := Metric.isOpen_iff.mp
    ((isOpen_box_sawtoothProdSet : IsOpen Jr).preimage h.continuous) q hq_U
  obtain ⟨N₀, hN₀⟩ := exists_nat_one_div_lt hη_pos; obtain ⟨k, hkN, hxk⟩ := hfreq (max N₀ 1)
  have hxk_pos : 0 < (x k : ℝ) := lt_of_lt_of_le hδ_pos hxk
  have hk_lt_η : 1 / ((k : ℝ) + 2) < η := by
    have h1 : (N₀ : ℝ) + 1 ≤ (k : ℝ) + 2 := by exact_mod_cast (by omega : N₀ + 1 ≤ k + 2)
    exact (by gcongr : 1 / ((k : ℝ) + 2) ≤ 1 / ((N₀ : ℝ) + 1)).trans_lt hN₀
  let zk_pt : unitInterval × unitInterval :=
    (⟨1 / ((k : ℝ) + 2), segBX_mem k⟩, ⟨δ / 4, by positivity, by linarith⟩)
  let zk : sawtoothProdSet x := ⟨zk_pt, mem_sawtoothProdSet_iff.mpr (Or.inr (Or.inr (Or.inr
    ⟨k, Or.inr ⟨⟨δ / (2 * (x k : ℝ)), by positivity, div_le_one_of_le₀ (by linarith)
      (by positivity)⟩, Prod.ext (Subtype.ext (sawtoothSegBMap_fst k (x k) _)) (Subtype.ext (by
      rw [sawtoothSegBMap_snd]; dsimp [zk_pt]; field_simp [hxk_pos.ne']; norm_num))⟩⟩)))⟩
  have hzk_U : zk ∈ U := hη_ball <| by
    rw [Metric.mem_ball, Subtype.dist_eq, Prod.dist_eq, Subtype.dist_eq, Subtype.dist_eq,
      Real.dist_eq, Real.dist_eq]; refine max_lt ?_ (by simp [zk, zk_pt, q, q_pt, hη_pos])
    rw [show (zk.1.1 : ℝ) = 1 / ((k : ℝ) + 2) from rfl, show (q.1.1 : ℝ) = 0 from rfl, sub_zero,
      abs_of_pos (by positivity)]; exact hk_lt_η
  let ak : ℝ := 1 / ((k : ℝ) + 2) - (δ / 4) * (1 / ((k : ℝ) + 2) - 1 / ((k : ℝ) + 3))
  have hak_lt : ak < 1 / ((k : ℝ) + 2) := sub_lt_self _ (mul_pos (by positivity)
    (sub_pos.mpr (by gcongr; linarith : (1 : ℝ) / ((k : ℝ) + 3) < 1 / ((k : ℝ) + 2))))
  obtain ⟨z, hzU, hzO1, hzO2⟩ := hU_conn.isPreconnected {z | (z.1.1 : ℝ) < 1 / ((k : ℝ) + 2)}
    {z | ak < (z.1.1 : ℝ)}
    (isOpen_Iio.preimage (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)))
    (isOpen_Ioi.preimage (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)))
    (fun z _ ↦ (lt_or_ge (z.1.1 : ℝ) (1 / ((k : ℝ) + 2))).imp id (fun hge ↦ hak_lt.trans_le hge))
    ⟨q, hq_U, by dsimp [q, q_pt]; positivity⟩ ⟨zk, hzk_U, hak_lt⟩
  have hzVq := hU_sub hzU; exact strip_disjoint_Vq hδ1 z.2 hzVq.1.2 hzVq.2.1 hzVq.2.2 ⟨hzO2, hzO1⟩

/-- Exact characterization of homogeneity for `sawtooth x`: `sawtooth x ∈ homogeneousContinua 2`
if and only if `x ∈ cZeroCube`. -/
@[grind =] theorem sawtooth_mem_homogeneousContinua_iff {x : HilbertCube} :
    sawtooth x ∈ homogeneousContinua 2 ↔ x ∈ cZeroCube :=
  ⟨fun h ↦ by_contra fun hx ↦ sawtooth_notMem_homogeneousContinua_of_notMem hx h,
   sawtooth_mem_homogeneousContinua_of_mem⟩

/-- Image identity `sawtooth '' cZeroCube = Set.range sawtooth ∩ homogeneousContinua 2`. -/
theorem image_sawtooth_cZeroCube :
    sawtooth '' cZeroCube = Set.range sawtooth ∩ homogeneousContinua 2 := by
  ext K; simp only [mem_image, mem_inter_iff, mem_range]; constructor
  · rintro ⟨x, hx, rfl⟩; exact ⟨⟨x, rfl⟩, sawtooth_mem_homogeneousContinua_of_mem hx⟩
  · rintro ⟨⟨x, rfl⟩, hK⟩; exact ⟨x, sawtooth_mem_homogeneousContinua_iff.mp hK, rfl⟩

/-! ### Part 6: Lifts to $C(I^n)$ for $2 \le n \le \omega$ and Benchmarks -/

/-- Lift $f_n : I^\omega \to C(I^n)$ ($2 \le n \le \omega$) obtained by composing `sawtooth` with
`continuumTwoEmbed n hn`. -/
noncomputable def sawtoothN (n : ℕ∞) (hn : 2 ≤ n) : HilbertCube → ContinuumSpace n :=
  continuumTwoEmbed n hn ∘ sawtooth
/-- Definitional unfolding of `sawtoothN`. -/
lemma sawtoothN_def (n : ℕ∞) (hn : 2 ≤ n) :
    sawtoothN n hn = continuumTwoEmbed n hn ∘ sawtooth := rfl
/-- Evaluation formula for `sawtoothN`. -/
@[simp, grind =] lemma sawtoothN_apply (n : ℕ∞) (hn : 2 ≤ n) (x : HilbertCube) :
    sawtoothN n hn x = continuumTwoEmbed n hn (sawtooth x) := rfl

/-- For every `2 ≤ n`, `sawtoothN n hn : HilbertCube → ContinuumSpace n` is a closed topological
embedding. -/
theorem isClosedEmbedding_sawtoothN {n : ℕ∞} (hn : 2 ≤ n) :
    Topology.IsClosedEmbedding (sawtoothN n hn) :=
  (isClosedEmbedding_continuumTwoEmbed n hn).comp isClosedEmbedding_sawtooth

/-- For every `2 ≤ n`, `sawtoothN n hn x` is homogeneous if and only if `x ∈ cZeroCube`. -/
@[grind =] theorem sawtoothN_mem_homogeneousContinua_iff {n : ℕ∞} (hn : 2 ≤ n)
    {x : HilbertCube} : sawtoothN n hn x ∈ homogeneousContinua n ↔ x ∈ cZeroCube := by
  rw [sawtoothN_apply, continuumTwoEmbed_mem_homogeneousContinua_iff hn,
    sawtooth_mem_homogeneousContinua_iff]

/-- Image identity for `sawtoothN n hn` on `cZeroCube` for every `2 ≤ n`. -/
theorem image_sawtoothN_cZeroCube {n : ℕ∞} (hn : 2 ≤ n) :
    sawtoothN n hn '' cZeroCube = Set.range (sawtoothN n hn) ∩ homogeneousContinua n := by
  ext K; simp only [mem_image, mem_inter_iff, mem_range]; constructor
  · rintro ⟨x, hx, rfl⟩; exact ⟨⟨x, rfl⟩, (sawtoothN_mem_homogeneousContinua_iff hn).mpr hx⟩
  · rintro ⟨⟨x, rfl⟩, hK⟩; exact ⟨x, (sawtoothN_mem_homogeneousContinua_iff hn).mp hK, rfl⟩

/-- For every `n : ℕ∞` with `2 ≤ n`, $\hat{c}_0$ (`cZeroCube`) embeds as a closed subspace of
`homogeneousContinua n`. -/
theorem exists_closedEmbedding_cZeroCube_homogeneousContinua {n : ℕ∞} (hn : 2 ≤ n) :
    ∃ g : cZeroCube → homogeneousContinua n, Topology.IsClosedEmbedding g := by
  let g : cZeroCube → homogeneousContinua n :=
    fun x ↦ ⟨sawtoothN n hn x.1, (sawtoothN_mem_homogeneousContinua_iff hn).mpr x.2⟩
  have hcomp : Topology.IsEmbedding (Subtype.val ∘ g) :=
    (isClosedEmbedding_sawtoothN hn).isEmbedding.comp Topology.IsEmbedding.subtypeVal
  have hrng : Set.range g = Subtype.val ⁻¹' Set.range (sawtoothN n hn) := by
    ext ⟨K, hK⟩; simp only [mem_range, Subtype.exists, mem_preimage, g]
    exact ⟨fun ⟨x, _, h⟩ ↦ ⟨x, congrArg Subtype.val h⟩,
      fun ⟨x, hx⟩ ↦ ⟨x, (sawtoothN_mem_homogeneousContinua_iff hn).mp (hx ▸ hK), Subtype.ext hx⟩⟩
  refine ⟨g, ⟨Topology.IsEmbedding.subtypeVal.of_comp_iff.mp hcomp, ?_⟩⟩
  rw [hrng]; exact (isClosedEmbedding_sawtoothN hn).isClosed_range.preimage continuous_subtype_val

/-- Positive benchmark check: constant zero sequence `hilbertCubeZero` belongs to `cZeroCube`. -/
theorem hilbertCubeZero_mem_cZeroCube : hilbertCubeZero ∈ cZeroCube := by
  rw [mem_cZeroCube_iff]; simpa only [coe_hilbertCubeZero_apply] using tendsto_const_nhds

/-- Negative benchmark check: constant one sequence `hilbertCubeOne` is not in `cZeroCube`. -/
theorem hilbertCubeOne_notMem_cZeroCube : hilbertCubeOne ∉ cZeroCube := fun h ↦
  one_ne_zero (tendsto_nhds_unique
    (by simpa only [coe_hilbertCubeOne_apply] using tendsto_const_nhds) (mem_cZeroCube_iff.mp h))

/-- Positive benchmark check: for `2 ≤ n`, `sawtoothN n hn hilbertCubeZero` is homogeneous. -/
theorem sawtoothN_hilbertCubeZero_mem_homogeneousContinua {n : ℕ∞} (hn : 2 ≤ n) :
    sawtoothN n hn hilbertCubeZero ∈ homogeneousContinua n :=
  (sawtoothN_mem_homogeneousContinua_iff hn).mpr hilbertCubeZero_mem_cZeroCube

/-- Negative benchmark check: for `2 ≤ n`, `sawtoothN n hn hilbertCubeOne` is non-homogeneous. -/
theorem sawtoothN_hilbertCubeOne_notMem_homogeneousContinua {n : ℕ∞} (hn : 2 ≤ n) :
    sawtoothN n hn hilbertCubeOne ∉ homogeneousContinua n :=
  mt (sawtoothN_mem_homogeneousContinua_iff hn).mp hilbertCubeOne_notMem_cZeroCube

end Papers.arxiv_2103_01202
