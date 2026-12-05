module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: JOZEF BOBOK, JERNEJ ČINČ, PIOTR OPROCHA,
   SERGE TROUBETZKOY, "S-limit shadowing is generic for continuous Lebesgue measure-preserving
   circle maps", arXiv:2104.03999, https://arxiv.org/abs/2104.03999, DOI:
   https://doi.org/10.1017/etds.2021.112. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_03999.Defs
public import PaperLib.Dynamics.Circle.ExpandingMap
public import PaperLib.Dynamics.IntervalMap.IntervalCover

import Mathlib.Analysis.Real.Cardinality
import Mathlib.Topology.Baire.CompleteMetrizable

/-!
# Shadowing Engine, Conditions (C1)–(C6), and Baire Tree Genericity (`arXiv:2104.03999`)

Marked circle partitions, subarc subdivision geometry, refinement (`RefinesMarked`), perturbation
conditions `(C1)–(C6)`, nearest-lift perturbation stability, Lemma 18 pseudo-orbit tracing,
periodic pseudo-orbit tracing, the subarc switching lemma, and the Baire tree genericity engine
on closed subspaces of `CircleMap` (standard Lean axioms).

## Source correspondence (`main.tex`)

- Section 3.3 (`(C1)–(C5)`):
  `MarkedCirclePartition`, `RefinesMarked`, `SatisfiesPerturbationConditions`.
- Section 3.4 (`(C6)`, Lemma 18, Baire tree):
  `exists_tracing_of_isPseudoOrbit`, `exists_periodicPt_tracing_of_isPeriodicPseudoOrbit`,
  `ball_two_delta_image_subset_of_C5`, `isGeneric_sLimitShadowing_on_closed`.
-/

public section

namespace Papers.arxiv_2104_03999

open Dynamics Filter Set

section MarkedPartition

/-- A finite circle partition $\mathcal{Q}$ of `UnitAddCircle` with at least $3$ arcs and a
5-subarc subdivision $L_1^J, L_2^J, M^J, R_2^J, R_1^J$ of each partition arc $J$. -/
structure MarkedCirclePartition where
  /-- Number of arcs in the partition (`≥ 3`). -/
  size : ℕ
  /-- At least three arcs prevent degenerate cyclic adjacency (`prev = next`). -/
  three_le : 3 ≤ size
  /-- Strictly increasing partition nodes on `[q 0, q 0 + 1]`. -/
  q : Fin (size + 1) → ℝ
  /-- Strict monotonicity of partition nodes. -/
  strictMono_q : StrictMono q
  /-- Total span equals `1`. -/
  span_one : q (Fin.last size) = q 0 + 1
  /-- Right endpoint of `L1 i` / left endpoint of `L2 i`. -/
  a : Fin size → ℝ
  /-- Right endpoint of `L2 i` / left endpoint of `M i`. -/
  b : Fin size → ℝ
  /-- Right endpoint of `M i` / left endpoint of `R2 i`. -/
  c : Fin size → ℝ
  /-- Right endpoint of `R2 i` / left endpoint of `R1 i`. -/
  d : Fin size → ℝ
  /-- `q i < a i` on every arc. -/
  lt_a : ∀ i, q i.castSucc < a i
  /-- `a i < b i` on every arc. -/
  a_lt_b : ∀ i, a i < b i
  /-- `b i < c i` on every arc. -/
  b_lt_c : ∀ i, b i < c i
  /-- `c i < d i` on every arc. -/
  c_lt_d : ∀ i, c i < d i
  /-- `d i < q (i + 1)` on every arc. -/
  d_lt : ∀ i, d i < q i.succ

namespace MarkedCirclePartition

/-- The `i`-th closed partition arc $J_i = [q_i, q_{i+1}]_{\mathbb{S}}$. -/
def arc (P : MarkedCirclePartition) (i : Fin P.size) : Set UnitAddCircle :=
  circleIcc (P.q i.castSucc) (P.q i.succ)
lemma arc_def (P : MarkedCirclePartition) (i : Fin P.size) :
    P.arc i = circleIcc (P.q i.castSucc) (P.q i.succ) := by rfl

/-- The left outer subarc $L_1^{J_i} = [q_i, a_i]_{\mathbb{S}}$. -/
def L1 (P : MarkedCirclePartition) (i : Fin P.size) : Set UnitAddCircle :=
  circleIcc (P.q i.castSucc) (P.a i)
lemma L1_def (P : MarkedCirclePartition) (i : Fin P.size) :
    P.L1 i = circleIcc (P.q i.castSucc) (P.a i) := by rfl

/-- The left inner subarc $L_2^{J_i} = [a_i, b_i]_{\mathbb{S}}$. -/
def L2 (P : MarkedCirclePartition) (i : Fin P.size) : Set UnitAddCircle :=
  circleIcc (P.a i) (P.b i)
lemma L2_def (P : MarkedCirclePartition) (i : Fin P.size) :
    P.L2 i = circleIcc (P.a i) (P.b i) := by rfl

/-- The middle subarc $M^{J_i} = [b_i, c_i]_{\mathbb{S}}$. -/
def M (P : MarkedCirclePartition) (i : Fin P.size) : Set UnitAddCircle :=
  circleIcc (P.b i) (P.c i)
lemma M_def (P : MarkedCirclePartition) (i : Fin P.size) :
    P.M i = circleIcc (P.b i) (P.c i) := by rfl

/-- The right inner subarc $R_2^{J_i} = [c_i, d_i]_{\mathbb{S}}$. -/
def R2 (P : MarkedCirclePartition) (i : Fin P.size) : Set UnitAddCircle :=
  circleIcc (P.c i) (P.d i)
lemma R2_def (P : MarkedCirclePartition) (i : Fin P.size) :
    P.R2 i = circleIcc (P.c i) (P.d i) := by rfl

/-- The right outer subarc $R_1^{J_i} = [d_i, q_{i+1}]_{\mathbb{S}}$. -/
def R1 (P : MarkedCirclePartition) (i : Fin P.size) : Set UnitAddCircle :=
  circleIcc (P.d i) (P.q i.succ)
lemma R1_def (P : MarkedCirclePartition) (i : Fin P.size) :
    P.R1 i = circleIcc (P.d i) (P.q i.succ) := by rfl

/-- Mesh `‖P‖`: maximum arc length `q (i + 1) - q i` across `i : Fin P.size`. -/
def mesh (P : MarkedCirclePartition) : ℝ :=
  Finset.univ.sup' ⟨⟨0, by have := P.three_le; omega⟩, Finset.mem_univ _⟩
    (fun i : Fin P.size ↦ P.q i.succ - P.q i.castSucc)
lemma mesh_def (P : MarkedCirclePartition) :
    P.mesh = Finset.univ.sup' ⟨⟨0, by have := P.three_le; omega⟩, Finset.mem_univ _⟩
      (fun i : Fin P.size ↦ P.q i.succ - P.q i.castSucc) := by rfl

/-- Set of outer partition vertices `q i` on `UnitAddCircle`. -/
def vertices (P : MarkedCirclePartition) : Set UnitAddCircle :=
  Set.range (fun i : Fin P.size ↦ (P.q i.castSucc : UnitAddCircle))
@[simp, grind =]
lemma mem_vertices_iff (P : MarkedCirclePartition) {x : UnitAddCircle} :
    x ∈ P.vertices ↔ ∃ i : Fin P.size, (P.q i.castSucc : UnitAddCircle) = x := Iff.rfl
lemma vertices_def (P : MarkedCirclePartition) :
    P.vertices = Set.range (fun i : Fin P.size ↦ (P.q i.castSucc : UnitAddCircle)) := by rfl

/-- Set of all cutpoints `E(Q) ∪ Q` on `UnitAddCircle`. -/
def cutpoints (P : MarkedCirclePartition) : Set UnitAddCircle :=
  P.vertices ∪ Set.range (fun i : Fin P.size ↦ (P.a i : UnitAddCircle)) ∪
    Set.range (fun i : Fin P.size ↦ (P.b i : UnitAddCircle)) ∪
    Set.range (fun i : Fin P.size ↦ (P.c i : UnitAddCircle)) ∪
    Set.range (fun i : Fin P.size ↦ (P.d i : UnitAddCircle))
@[simp, grind =]
lemma mem_cutpoints_iff (P : MarkedCirclePartition) {x : UnitAddCircle} :
    x ∈ P.cutpoints ↔
      x ∈ P.vertices ∨ (∃ i : Fin P.size, (P.a i : UnitAddCircle) = x) ∨
      (∃ i : Fin P.size, (P.b i : UnitAddCircle) = x) ∨
      (∃ i : Fin P.size, (P.c i : UnitAddCircle) = x) ∨
      (∃ i : Fin P.size, (P.d i : UnitAddCircle) = x) := by
  simp only [cutpoints, Set.mem_union, Set.mem_range, or_assoc]

/-- Every outer partition vertex belongs to `P.cutpoints`. -/
theorem vertices_subset_cutpoints (P : MarkedCirclePartition) : P.vertices ⊆ P.cutpoints :=
  fun _ hx ↦ P.mem_cutpoints_iff.mpr (Or.inl hx)

/-- Cyclic predecessor index `i - 1` in `Fin P.size`. -/
def prev (P : MarkedCirclePartition) (i : Fin P.size) : Fin P.size :=
  ⟨if i.val = 0 then P.size - 1 else i.val - 1,
    by have := P.three_le; have := i.isLt; split_ifs <;> omega⟩
lemma prev_def (P : MarkedCirclePartition) (i : Fin P.size) :
    P.prev i = ⟨if i.val = 0 then P.size - 1 else i.val - 1,
      by have := P.three_le; have := i.isLt; split_ifs <;> omega⟩ := by rfl

/-- Cyclic successor index `i + 1` in `Fin P.size`. -/
def next (P : MarkedCirclePartition) (i : Fin P.size) : Fin P.size :=
  ⟨if i.val + 1 = P.size then 0 else i.val + 1,
    by have := P.three_le; have := i.isLt; split_ifs <;> omega⟩
lemma next_def (P : MarkedCirclePartition) (i : Fin P.size) :
    P.next i = ⟨if i.val + 1 = P.size then 0 else i.val + 1,
      by have := P.three_le; have := i.isLt; split_ifs <;> omega⟩ := by rfl

@[simp] lemma prev_next (P : MarkedCirclePartition) (i : Fin P.size) :
    P.prev (P.next i) = i := by
  have := P.three_le; have := i.isLt; ext; simp [prev_def, next_def]; split_ifs <;> omega
@[simp] lemma next_prev (P : MarkedCirclePartition) (i : Fin P.size) :
    P.next (P.prev i) = i := by
  have := P.three_le; have := i.isLt; ext; simp [prev_def, next_def]; split_ifs <;> omega
lemma prev_ne (P : MarkedCirclePartition) (i : Fin P.size) : P.prev i ≠ i := fun h ↦ by
  have := P.three_le; have hv := congrArg Fin.val h
  simp [prev_def] at hv; split_ifs at hv <;> omega
lemma next_ne (P : MarkedCirclePartition) (i : Fin P.size) : P.next i ≠ i := fun h ↦ by
  have := P.three_le; have hv := congrArg Fin.val h
  simp [next_def] at hv; split_ifs at hv <;> omega
lemma prev_ne_next (P : MarkedCirclePartition) (i : Fin P.size) : P.prev i ≠ P.next i := by
  intro h; have := P.three_le; have := i.isLt; have hv := congrArg Fin.val h
  simp [prev_def, next_def] at hv; split_ifs at hv <;> omega
lemma next_eq_iff_eq_prev (P : MarkedCirclePartition) {k i : Fin P.size} :
    i = P.next k ↔ k = P.prev i :=
  ⟨fun h ↦ by rw [h, P.prev_next], fun h ↦ by rw [h, P.next_prev]⟩
lemma q_castSucc_lt_succ (P : MarkedCirclePartition) (i : Fin P.size) :
    P.q i.castSucc < P.q i.succ := P.strictMono_q i.castSucc_lt_succ

private lemma q_lt_b (P : MarkedCirclePartition) (i : Fin P.size) : P.q i.castSucc < P.b i :=
  (P.lt_a i).trans (P.a_lt_b i)
private lemma q_lt_c (P : MarkedCirclePartition) (i : Fin P.size) : P.q i.castSucc < P.c i :=
  (P.q_lt_b i).trans (P.b_lt_c i)
private lemma q_lt_d (P : MarkedCirclePartition) (i : Fin P.size) : P.q i.castSucc < P.d i :=
  (P.q_lt_c i).trans (P.c_lt_d i)
private lemma a_lt_q (P : MarkedCirclePartition) (i : Fin P.size) : P.a i < P.q i.succ :=
  ((P.a_lt_b i).trans (P.b_lt_c i)).trans ((P.c_lt_d i).trans (P.d_lt i))
private lemma b_lt_q (P : MarkedCirclePartition) (i : Fin P.size) : P.b i < P.q i.succ :=
  ((P.b_lt_c i).trans (P.c_lt_d i)).trans (P.d_lt i)
private lemma c_lt_q (P : MarkedCirclePartition) (i : Fin P.size) : P.c i < P.q i.succ :=
  (P.c_lt_d i).trans (P.d_lt i)
private lemma q0_le (P : MarkedCirclePartition) (i : Fin P.size) : P.q 0 ≤ P.q i.castSucc :=
  P.strictMono_q.monotone (Fin.zero_le _)
private lemma q_le_last (P : MarkedCirclePartition) (i : Fin P.size) :
    P.q i.succ ≤ P.q (Fin.last P.size) := P.strictMono_q.monotone (Fin.le_last _)

lemma q_castSucc_mem_Ico (P : MarkedCirclePartition) (i : Fin P.size) :
    P.q i.castSucc ∈ Set.Ico (P.q 0) (P.q 0 + 1) :=
  ⟨P.q0_le i, P.span_one ▸ P.strictMono_q (Fin.castSucc_lt_last i)⟩
lemma a_mem_Ioo (P : MarkedCirclePartition) (i : Fin P.size) :
    P.a i ∈ Set.Ioo (P.q 0) (P.q 0 + 1) :=
  ⟨(P.q0_le i).trans_lt (P.lt_a i), (P.a_lt_q i).trans_le (P.span_one ▸ P.q_le_last i)⟩

lemma q_prev_succ_eq (P : MarkedCirclePartition) (i : Fin P.size) :
    P.q (P.prev i).succ = if i.val = 0 then P.q i.castSucc + 1 else P.q i.castSucc := by
  have := P.three_le; have := i.isLt; split_ifs with h
  · rw [(Fin.ext (by simp [prev_def, h]; omega) : (P.prev i).succ = Fin.last P.size),
      P.span_one, (Fin.ext h : i.castSucc = 0)]
  · exact congrArg P.q (Fin.ext (by simp [prev_def, h]; omega))
lemma coe_q_prev_succ (P : MarkedCirclePartition) (i : Fin P.size) :
    ((P.q (P.prev i).succ : ℝ) : UnitAddCircle) = (P.q i.castSucc : UnitAddCircle) := by
  rw [P.q_prev_succ_eq]; split_ifs <;> [exact AddCircle.coe_add_period 1 _; rfl]
lemma q_succ_eq_next (P : MarkedCirclePartition) (i : Fin P.size) :
    P.q i.succ = if i.val + 1 = P.size then P.q (P.next i).castSucc + 1
      else P.q (P.next i).castSucc := by
  split_ifs with h
  · rw [(Fin.ext (by simp [h]) : i.succ = Fin.last P.size), P.span_one,
      (Fin.ext (by simp [next_def, h]) : (P.next i).castSucc = 0)]
  · exact congrArg P.q (Fin.ext (by simp [next_def, h]))
lemma coe_q_succ_eq_next (P : MarkedCirclePartition) (i : Fin P.size) :
    ((P.q i.succ : ℝ) : UnitAddCircle) = (P.q (P.next i).castSucc : UnitAddCircle) := by
  rw [P.q_succ_eq_next]; split_ifs <;> [exact AddCircle.coe_add_period 1 _; rfl]

lemma sub_le_mesh (P : MarkedCirclePartition) (i : Fin P.size) :
    P.q i.succ - P.q i.castSucc ≤ P.mesh :=
  mesh_def P ▸ Finset.le_sup' (fun j ↦ P.q j.succ - P.q j.castSucc) (Finset.mem_univ i)
lemma mesh_pos (P : MarkedCirclePartition) : 0 < P.mesh :=
  (sub_pos.mpr (P.q_castSucc_lt_succ ⟨0, by have := P.three_le; omega⟩)).trans_le
    (P.sub_le_mesh _)
lemma diam_arc_le_mesh (P : MarkedCirclePartition) (i : Fin P.size) :
    Metric.diam (P.arc i) ≤ P.mesh :=
  (P.arc_def i ▸ diam_circleIcc (P.q_castSucc_lt_succ i).le).trans_le
    ((min_le_left _ _).trans (P.sub_le_mesh i))

lemma arc_nonempty (P : MarkedCirclePartition) (i : Fin P.size) : (P.arc i).Nonempty :=
  P.arc_def i ▸ circleIcc_nonempty (P.q_castSucc_lt_succ i).le
lemma L1_nonempty (P : MarkedCirclePartition) (i : Fin P.size) : (P.L1 i).Nonempty :=
  P.L1_def i ▸ circleIcc_nonempty (P.lt_a i).le
lemma R1_nonempty (P : MarkedCirclePartition) (i : Fin P.size) : (P.R1 i).Nonempty :=
  P.R1_def i ▸ circleIcc_nonempty (P.d_lt i).le
lemma isClosed_arc (P : MarkedCirclePartition) (i : Fin P.size) : IsClosed (P.arc i) :=
  P.arc_def i ▸ isClosed_circleIcc _ _
lemma isClosed_L1 (P : MarkedCirclePartition) (i : Fin P.size) : IsClosed (P.L1 i) :=
  P.L1_def i ▸ isClosed_circleIcc _ _
lemma isClosed_R1 (P : MarkedCirclePartition) (i : Fin P.size) : IsClosed (P.R1 i) :=
  P.R1_def i ▸ isClosed_circleIcc _ _

private lemma circleIcc_union_of_le {u v w : ℝ} (huv : u ≤ v) (hvw : v ≤ w) :
    circleIcc u v ∪ circleIcc v w = circleIcc u w := by
  rw [circleIcc_def, circleIcc_def, circleIcc_def, ← Set.image_union,
    Set.Icc_union_Icc_eq_Icc huv hvw]

lemma L1_union_L2 (P : MarkedCirclePartition) (i : Fin P.size) :
    P.L1 i ∪ P.L2 i = circleIcc (P.q i.castSucc) (P.b i) := by
  rw [L1_def, L2_def, circleIcc_union_of_le (P.lt_a i).le (P.a_lt_b i).le]
lemma R2_union_R1 (P : MarkedCirclePartition) (i : Fin P.size) :
    P.R2 i ∪ P.R1 i = circleIcc (P.c i) (P.q i.succ) := by
  rw [R2_def, R1_def, circleIcc_union_of_le (P.c_lt_d i).le (P.d_lt i).le]
lemma L2_union_M_union_R2 (P : MarkedCirclePartition) (i : Fin P.size) :
    P.L2 i ∪ P.M i ∪ P.R2 i = circleIcc (P.a i) (P.d i) := by
  rw [L2_def, M_def, R2_def, circleIcc_union_of_le (P.a_lt_b i).le (P.b_lt_c i).le,
    circleIcc_union_of_le ((P.a_lt_b i).trans (P.b_lt_c i)).le (P.c_lt_d i).le]
lemma subarcs_union_eq_arc (P : MarkedCirclePartition) (i : Fin P.size) :
    P.L1 i ∪ P.L2 i ∪ P.M i ∪ P.R2 i ∪ P.R1 i = P.arc i := by
  rw [Set.union_assoc (P.L1 i), Set.union_assoc (P.L1 i), P.L2_union_M_union_R2, P.L1_def,
    P.R1_def, P.arc_def, circleIcc_union_of_le (P.lt_a i).le (P.a_lt_b i |>.trans
      ((P.b_lt_c i).trans (P.c_lt_d i))).le, circleIcc_union_of_le (P.q_lt_d i).le (P.d_lt i).le]
lemma L1_subset_arc (P : MarkedCirclePartition) (i : Fin P.size) : P.L1 i ⊆ P.arc i :=
  fun _ h ↦ P.subarcs_union_eq_arc i ▸ Or.inl (Or.inl (Or.inl (Or.inl h)))
lemma R1_subset_arc (P : MarkedCirclePartition) (i : Fin P.size) : P.R1 i ⊆ P.arc i :=
  fun _ h ↦ P.subarcs_union_eq_arc i ▸ Or.inr h

/-- The arcs `P.arc i` cover the entire circle `UnitAddCircle`. -/
lemma iUnion_arc_eq_univ (P : MarkedCirclePartition) :
    (⋃ i : Fin P.size, P.arc i) = Set.univ := by
  refine Set.eq_univ_iff_forall.mpr fun z ↦ ?_
  induction z using QuotientAddGroup.induction_on with | H x =>
  let r := AddCircle.equivIco (1 : ℝ) (P.q 0) (x : UnitAddCircle)
  obtain ⟨i, hi, -⟩ := (Order.isIntervalSubdivision_iff.mpr
    ⟨P.strictMono_q.monotone, rfl, P.span_one⟩).existsUnique_mem_Ico r.2
  exact Set.mem_iUnion.mpr ⟨i, (P.arc_def i ▸ mem_circleIcc_iff _ _ _).mpr
    ⟨(r : ℝ), Set.Ico_subset_Icc_self hi, AddCircle.coe_equivIco⟩⟩

private lemma real_eq_of_coe_eq_of_mem_Ioo_left (P : MarkedCirclePartition) {x y : ℝ}
    (hx : x ∈ Set.Ioo (P.q 0) (P.q 0 + 1)) (hy : y ∈ Set.Icc (P.q 0) (P.q 0 + 1))
    (hcoe : (x : UnitAddCircle) = (y : UnitAddCircle)) : x = y := by
  rcases eq_or_lt_of_le hy.2 with rfl | hy_lt
  · have := UnitAddCircle.injOn_coe_Ico (P.q 0) (Set.Ioo_subset_Ico_self hx) ⟨le_rfl, by linarith⟩
      (hcoe.trans (AddCircle.coe_add_period 1 (P.q 0))); linarith [hx.1]
  · exact UnitAddCircle.injOn_coe_Ico (P.q 0) (Set.Ioo_subset_Ico_self hx) ⟨hy.1, hy_lt⟩ hcoe

/-- Outer subarcs `P.R1 k` and `P.L1 i` intersect iff `i = P.next k`. -/
lemma R1_inter_L1_nonempty_iff (P : MarkedCirclePartition) (k i : Fin P.size) :
    (P.R1 k ∩ P.L1 i).Nonempty ↔ i = P.next k := by
  rw [P.R1_def, P.L1_def]; constructor
  · rintro ⟨_, hzR, hzL⟩
    obtain ⟨x, hx, rfl⟩ := (mem_circleIcc_iff _ _ _).mp hzR
    obtain ⟨y, hy, hxy⟩ := (mem_circleIcc_iff _ _ _).mp hzL
    have hy_mem : y ∈ Set.Ico (P.q 0) (P.q 0 + 1) :=
      ⟨(P.q0_le i).trans hy.1, hy.2.trans_lt (P.a_mem_Ioo i).2⟩
    rcases eq_or_lt_of_le (hx.2.trans (P.span_one ▸ P.q_le_last k)) with hx_eq | hx_lt
    · have hy0 := UnitAddCircle.injOn_coe_Ico (P.q 0) hy_mem ⟨le_rfl, by linarith⟩
        (hxy.trans (hx_eq ▸ AddCircle.coe_add_period 1 (P.q 0)))
      have hi0 : i.val = 0 := by
        simpa using Nat.le_zero.mp (Fin.le_iff_val_le_val.mp
          (P.strictMono_q.le_iff_le.mp (hy0 ▸ hy.1 : P.q i.castSucc ≤ P.q 0)))
      have hk_last : k.val + 1 = P.size := by
        simpa using congrArg Fin.val
          (P.strictMono_q.injective (le_antisymm (P.q_le_last k) (P.span_one ▸ hx_eq ▸ hx.2)))
      exact Fin.ext (by simp [next_def, hk_last, hi0])
    · obtain rfl := P.real_eq_of_coe_eq_of_mem_Ioo_left
        ⟨(P.q0_le k).trans_lt ((P.q_lt_d k).trans_le hx.1), hx_lt⟩
        (Set.Ico_subset_Icc_self hy_mem) hxy.symm
      have h1 := P.strictMono_q.le_iff_le.mp (hy.1.trans hx.2)
      have h2 := P.strictMono_q.lt_iff_lt.mp
        ((P.q_lt_d k).trans (hx.1.trans_lt (hy.2.trans_lt (P.a_lt_q i))))
      have hne : i.val ≠ k.val := fun h ↦ by
        obtain rfl : i = k := Fin.ext h
        linarith [hx.1, hy.2, P.a_lt_b i, P.b_lt_c i, P.c_lt_d i]
      simp only [Fin.le_iff_val_le_val, Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at h1 h2
      exact Fin.ext (by simp only [next_def, Fin.val_mk]; split_ifs <;> omega)
  · rintro rfl; exact ⟨(P.q k.succ : UnitAddCircle),
      (mem_circleIcc_iff _ _ _).mpr ⟨P.q k.succ, ⟨(P.d_lt k).le, le_rfl⟩, rfl⟩,
      (mem_circleIcc_iff _ _ _).mpr
        ⟨P.q (P.next k).castSucc, ⟨le_rfl, (P.lt_a _).le⟩, (P.coe_q_succ_eq_next k).symm⟩⟩

/-- Interior subarcs of `i` are disjoint from `P.arc j` whenever `i ≠ j`. -/
lemma mid_inter_arc_eq_empty_of_ne (P : MarkedCirclePartition) {i j : Fin P.size} (hij : i ≠ j) :
    (P.L2 i ∪ P.M i ∪ P.R2 i) ∩ P.arc j = ∅ := by
  rw [P.L2_union_M_union_R2, P.arc_def, Set.eq_empty_iff_forall_notMem]; rintro _ ⟨hz1, hz2⟩
  obtain ⟨x, hx, rfl⟩ := (mem_circleIcc_iff _ _ _).mp hz1
  obtain ⟨y, hy, hxy⟩ := (mem_circleIcc_iff _ _ _).mp hz2
  obtain rfl := P.real_eq_of_coe_eq_of_mem_Ioo_left
    ⟨(P.q0_le i).trans_lt ((P.lt_a i).trans_le hx.1),
      hx.2.trans_lt ((P.d_lt i).trans_le (P.span_one ▸ P.q_le_last i))⟩
    ⟨(P.q0_le j).trans hy.1, hy.2.trans (P.span_one ▸ P.q_le_last j)⟩ hxy.symm
  have h1 := P.strictMono_q.lt_iff_lt.mp ((P.lt_a i).trans_le (hx.1.trans hy.2))
  have h2 := P.strictMono_q.lt_iff_lt.mp ((hy.1.trans hx.2).trans_lt (P.d_lt i))
  simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at h1 h2; exact hij (Fin.ext (by omega))

private lemma k_prev_shift_mem (P : MarkedCirclePartition) (i : Fin P.size) :
    P.q (P.prev i).succ + ((if i.val = 0 then (-1 : ℤ) else 0) : ℤ) = P.q i.castSucc := by
  rw [P.q_prev_succ_eq]; split_ifs <;> simp
private lemma k_next_shift_mem (P : MarkedCirclePartition) (i : Fin P.size) :
    P.q (P.next i).castSucc + ((if i.val + 1 = P.size then (1 : ℤ) else 0) : ℤ) = P.q i.succ := by
  rw [P.q_succ_eq_next]; split_ifs <;> simp

private lemma left_collar_eq (P : MarkedCirclePartition) (i : Fin P.size) :
    let k : ℤ := if i.val = 0 then -1 else 0
    P.c (P.prev i) + k ≤ P.q i.castSucc ∧ (P.R2 (P.prev i) ∪ P.R1 (P.prev i)) ∪
      (P.L1 i ∪ P.L2 i) = circleIcc (P.c (P.prev i) + k) (P.b i) := by
  intro k; have h := P.k_prev_shift_mem i
  have hle : P.c (P.prev i) + k ≤ P.q i.castSucc := by linarith [P.c_lt_q (P.prev i)]
  exact ⟨hle, by rw [P.R2_union_R1, ← circleIcc_add_int _ _ k, h, P.L1_union_L2 i,
    circleIcc_union_of_le hle (P.q_lt_b i).le]⟩

private lemma right_collar_eq (P : MarkedCirclePartition) (i : Fin P.size) :
    let k : ℤ := if i.val + 1 = P.size then 1 else 0
    P.q i.succ ≤ P.b (P.next i) + k ∧ (P.R2 i ∪ P.R1 i) ∪
      (P.L1 (P.next i) ∪ P.L2 (P.next i)) = circleIcc (P.c i) (P.b (P.next i) + k) := by
  intro k; have h := P.k_next_shift_mem i
  have hle : P.q i.succ ≤ P.b (P.next i) + k := by linarith [P.q_lt_b (P.next i)]
  exact ⟨hle, by rw [P.L1_union_L2, ← circleIcc_add_int _ _ k, h, P.R2_union_R1 i,
    circleIcc_union_of_le (P.c_lt_q i).le hle]⟩

private lemma lt_dist_of_mem_circleIcc_not_mem (u₀ v₀ : ℝ) {u v d : ℝ}
    (hd₁ : d < u - u₀) (hd₂ : d < v₀ - v) {w y : UnitAddCircle}
    (hw : w ∈ circleIcc u v) (hy : y ∉ circleIcc u₀ v₀) : d < dist w y := by
  by_cases hd0 : d < 0; · exact hd0.trans_le dist_nonneg
  obtain ⟨w', hw', rfl⟩ := (mem_circleIcc_iff u v w).mp hw
  have hy'_not : circleNearestLift w' y ∉ Set.Icc u₀ v₀ :=
    fun hm ↦ hy ((mem_circleIcc_iff u₀ v₀ y).mpr ⟨_, hm, coe_circleNearestLift w' y⟩)
  rw [show dist (w' : UnitAddCircle) y = |circleNearestLift w' y - w'| by
    rw [dist_comm, ← dist_circleNearestLift_self w' y, Real.dist_eq]]
  rcases not_and_or.mp hy'_not with h | h <;> have := not_le.mp h
  · rw [abs_sub_comm, abs_of_pos (by linarith [hw'.1])]; linarith [hw'.1]
  · rw [abs_of_pos (by linarith [hw'.2])]; linarith [hw'.2]

/-- Points outside `R2 (prev i) ∪ R1 (prev i) ∪ L1 i ∪ L2 i` are `> 2 * δ` away from `L1 i`. -/
lemma two_delta_lt_dist_L1_of_not_mem (P : MarkedCirclePartition) {δ : ℝ}
    (hsub : ∀ k : Fin P.size,
      2 * δ < P.a k - P.q k.castSucc ∧ 2 * δ < P.b k - P.a k ∧
      2 * δ < P.c k - P.b k ∧ 2 * δ < P.d k - P.c k ∧ 2 * δ < P.q k.succ - P.d k)
    {i : Fin P.size} {w y : UnitAddCircle} (hw : w ∈ P.L1 i)
    (hy : y ∉ P.R2 (P.prev i) ∪ P.R1 (P.prev i) ∪ P.L1 i ∪ P.L2 i) : 2 * δ < dist w y := by
  by_cases hδ : 2 * δ < 0
  · exact hδ.trans_le dist_nonneg
  have hδ0 : 0 ≤ 2 * δ := not_lt.mp hδ
  refine lt_dist_of_mem_circleIcc_not_mem
    (P.c (P.prev i) + ((if i.val = 0 then (-1 : ℤ) else 0) : ℤ))
    (P.b i) ?_ (hsub i).2.1 (P.L1_def i ▸ hw) fun h ↦ hy ?_
  · linarith [(hsub (P.prev i)).2.2.2.1, (hsub (P.prev i)).2.2.2.2, P.k_prev_shift_mem i]
  · rw [← (P.left_collar_eq i).2] at h; simpa only [Set.union_assoc] using h

/-- Points outside `R2 i ∪ R1 i ∪ L1 (next i) ∪ L2 (next i)` are `> 2 * δ` away from `R1 i`. -/
lemma two_delta_lt_dist_R1_of_not_mem (P : MarkedCirclePartition) {δ : ℝ}
    (hsub : ∀ k : Fin P.size,
      2 * δ < P.a k - P.q k.castSucc ∧ 2 * δ < P.b k - P.a k ∧
      2 * δ < P.c k - P.b k ∧ 2 * δ < P.d k - P.c k ∧ 2 * δ < P.q k.succ - P.d k)
    {i : Fin P.size} {w y : UnitAddCircle} (hw : w ∈ P.R1 i)
    (hy : y ∉ P.R2 i ∪ P.R1 i ∪ P.L1 (P.next i) ∪ P.L2 (P.next i)) : 2 * δ < dist w y := by
  by_cases hδ : 2 * δ < 0
  · exact hδ.trans_le dist_nonneg
  have hδ0 : 0 ≤ 2 * δ := not_lt.mp hδ
  refine lt_dist_of_mem_circleIcc_not_mem (P.c i)
    (P.b (P.next i) + ((if i.val + 1 = P.size then (1 : ℤ) else 0) : ℤ))
    (hsub i).2.2.2.1 ?_ (P.R1_def i ▸ hw) fun h ↦ hy ?_
  · linarith [(hsub (P.next i)).1, (hsub (P.next i)).2.1, P.k_next_shift_mem i]
  · rw [← (P.right_collar_eq i).2] at h; simpa only [Set.union_assoc] using h

/-- Any point within `2 * δ` of `P.arc j` lies in `R1 (prev j) ∪ arc j ∪ L1 (next j)`. -/
lemma mem_neighbor_union_of_dist_lt_two_delta (P : MarkedCirclePartition) {δ : ℝ}
    (hsub : ∀ k : Fin P.size,
      2 * δ < P.a k - P.q k.castSucc ∧ 2 * δ < P.b k - P.a k ∧
      2 * δ < P.c k - P.b k ∧ 2 * δ < P.d k - P.c k ∧ 2 * δ < P.q k.succ - P.d k)
    {j : Fin P.size} {w x : UnitAddCircle} (hx : x ∈ P.arc j) (hdist : dist w x < 2 * δ) :
    w ∈ P.R1 (P.prev j) ∪ P.arc j ∪ P.L1 (P.next j) := by
  let kp : ℤ := if j.val = 0 then -1 else 0; let kn : ℤ := if j.val + 1 = P.size then 1 else 0
  have hdp : P.d (P.prev j) + kp ≤ P.q j.castSucc := by
    linarith [P.d_lt (P.prev j), P.k_prev_shift_mem j]
  have hqa : P.q j.succ ≤ P.a (P.next j) + kn := by
    linarith [P.lt_a (P.next j), P.k_next_shift_mem j]
  by_contra hnot
  have hlt := lt_dist_of_mem_circleIcc_not_mem (P.d (P.prev j) + kp) (P.a (P.next j) + kn)
    (d := 2 * δ) (by linarith [(hsub (P.prev j)).2.2.2.2, P.k_prev_shift_mem j])
    (by linarith [(hsub (P.next j)).1, P.k_next_shift_mem j]) (P.arc_def j ▸ hx) fun h ↦
      hnot <| by rwa [P.R1_def, ← circleIcc_add_int _ _ kp, P.k_prev_shift_mem j, P.arc_def,
        P.L1_def, ← circleIcc_add_int (P.q (P.next j).castSucc) _ kn, P.k_next_shift_mem j,
        circleIcc_union_of_le hdp (P.q_castSucc_lt_succ j).le,
        circleIcc_union_of_le (hdp.trans (P.q_castSucc_lt_succ j).le) hqa]
  rw [dist_comm] at hlt; linarith

end MarkedCirclePartition

/-- Marked partition refinement `P ≺ Q`: every cutpoint of `P` is an outer vertex of `Q`. -/
def RefinesMarked (P Q : MarkedCirclePartition) : Prop := ∀ x ∈ P.cutpoints, x ∈ Q.vertices

@[simp, grind =]
lemma refinesMarked_iff {P Q : MarkedCirclePartition} :
    RefinesMarked P Q ↔
      ∀ x ∈ P.cutpoints, ∃ j : Fin Q.size, (Q.q j.castSucc : UnitAddCircle) = x := Iff.rfl

lemma refinesMarked_def (P Q : MarkedCirclePartition) :
    RefinesMarked P Q = (∀ x ∈ P.cutpoints, x ∈ Q.vertices) := propext refinesMarked_iff

/-- Transitivity of `RefinesMarked`. -/
theorem RefinesMarked.trans {P Q R : MarkedCirclePartition}
    (hPQ : RefinesMarked P Q) (hQR : RefinesMarked Q R) : RefinesMarked P R :=
  fun x hx ↦ hQR x (Q.vertices_subset_cutpoints (hPQ x hx))

/-- `RefinesMarked` is strictly refining (irreflexive). -/
theorem not_refinesMarked_self (P : MarkedCirclePartition) : ¬ RefinesMarked P P := fun h ↦ by
  have h3 := P.three_le; let i0 : Fin P.size := ⟨0, by omega⟩
  obtain ⟨j, hj⟩ := h (P.a i0 : UnitAddCircle) (by simp)
  have ha_eq := UnitAddCircle.injOn_coe_Ico (P.q 0) (P.q_castSucc_mem_Ico j)
    (Set.Ioo_subset_Ico_self (P.a_mem_Ioo i0)) hj
  rcases eq_or_ne j.val 0 with hj0 | hj0
  · linarith [congrArg P.q (Fin.ext (by simp [hj0, i0]) : j.castSucc = i0.castSucc),
      ha_eq, P.lt_a i0]
  · linarith [P.strictMono_q.monotone (Fin.le_iff_val_le_val.mpr (by simp [i0]; omega) :
      i0.succ ≤ j.castSucc), P.a_lt_q i0, ha_eq]

private lemma no_cutpoint_in_open_arc (P Q : MarkedCirclePartition) (hPQ : RefinesMarked P Q)
    (r : Fin Q.size) {x : ℝ} (hx : x ∈ Set.Ioo (Q.q r.castSucc) (Q.q r.succ)) :
    (x : UnitAddCircle) ∉ P.cutpoints := fun hmem ↦ by
  obtain ⟨j, hj⟩ := hPQ _ hmem
  have heq := UnitAddCircle.injOn_coe_Ico (Q.q 0) (Q.q_castSucc_mem_Ico j)
    ⟨(Q.q0_le r).trans hx.1.le, hx.2.trans_le (Q.span_one ▸ Q.q_le_last r)⟩ hj
  have h1 := Q.strictMono_q.lt_iff_lt.mp (heq ▸ hx.1)
  have h2 := Q.strictMono_q.lt_iff_lt.mp (heq ▸ hx.2)
  simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at h1 h2; omega

/-- If `P ≺ Q`, every arc `Q.arc r` lies inside one of `L1 i`, `L2 i`, `M i`, `R2 i`, or
`R1 i` for some `i : Fin P.size`. -/
theorem RefinesMarked.arc_subset_subarc {P Q : MarkedCirclePartition}
    (hPQ : RefinesMarked P Q) (r : Fin Q.size) :
    ∃ i : Fin P.size,
      Q.arc r ⊆ P.L1 i ∨ Q.arc r ⊆ P.L2 i ∨ Q.arc r ⊆ P.M i ∨
        Q.arc r ⊆ P.R2 i ∨ Q.arc r ⊆ P.R1 i := by
  let x_mid : ℝ := (Q.q r.castSucc + Q.q r.succ) / 2
  have hx_lt1 : Q.q r.castSucc < x_mid := by dsimp [x_mid]; linarith [Q.q_castSucc_lt_succ r]
  have hx_lt2 : x_mid < Q.q r.succ := by dsimp [x_mid]; linarith [Q.q_castSucc_lt_succ r]
  have hx_not_cut := no_cutpoint_in_open_arc P Q hPQ r ⟨hx_lt1, hx_lt2⟩
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (by rw [P.iUnion_arc_eq_univ]; trivial :
    (x_mid : UnitAddCircle) ∈ ⋃ i, P.arc i)
  have hsub_oo : ∀ {s t : ℝ}, (s : UnitAddCircle) ∈ P.cutpoints →
      (t : UnitAddCircle) ∈ P.cutpoints → (x_mid : UnitAddCircle) ∈ circleIcc s t →
      Q.arc r ⊆ circleIcc s t := fun {s t} hs ht hmem ↦ by
    obtain ⟨u, hu, hu_eq⟩ := (mem_circleIcc_iff s t _).mp hmem
    obtain ⟨k, hk⟩ := (UnitAddCircle.coe_eq_coe_iff_exists_int_sub u x_mid).mp hu_eq
    have hx_st : x_mid + k ∈ Set.Ioo s t := by
      rw [show x_mid + k = u by linarith]
      exact ⟨lt_of_le_of_ne hu.1 fun h ↦ hx_not_cut (by rw [← hu_eq, ← h]; exact hs),
        lt_of_le_of_ne hu.2 fun h ↦ hx_not_cut (by rw [← hu_eq, h]; exact ht)⟩
    have hnot : ∀ {y : ℝ}, (y : UnitAddCircle) ∈ P.cutpoints →
        (y : UnitAddCircle) ∉ circleIoo (Q.q r.castSucc) (Q.q r.succ) :=
      fun hy ⟨_, hv, he⟩ ↦ no_cutpoint_in_open_arc P Q hPQ r hv (he ▸ hy)
    have hs_le : s ≤ Q.q r.castSucc + k := by
      by_contra! hlt; apply hnot hs; rw [← circleIoo_add_int (Q.q r.castSucc) (Q.q r.succ) k]
      exact (mem_circleIoo_iff _ _ _).mpr ⟨s, ⟨hlt, by linarith [hx_st.1, hx_lt2]⟩, rfl⟩
    have ht_ge : Q.q r.succ + k ≤ t := by
      by_contra! hlt; apply hnot ht; rw [← circleIoo_add_int (Q.q r.castSucc) (Q.q r.succ) k]
      exact (mem_circleIoo_iff _ _ _).mpr ⟨t, ⟨by linarith [hx_st.2, hx_lt1], hlt⟩, rfl⟩
    rw [Q.arc_def, ← circleIcc_add_int _ _ k, circleIcc_def, circleIcc_def]
    exact Set.image_mono (Set.Icc_subset_Icc hs_le ht_ge)
  rw [← P.subarcs_union_eq_arc i] at hi
  rcases hi with (((h | h) | h) | h) | h
  · exact ⟨i, Or.inl (P.L1_def i ▸ hsub_oo (by simp) (by simp) (P.L1_def i ▸ h))⟩
  · exact ⟨i, Or.inr <| Or.inl (P.L2_def i ▸ hsub_oo (by simp) (by simp) (P.L2_def i ▸ h))⟩
  · exact ⟨i, Or.inr <| Or.inr <| Or.inl (P.M_def i ▸ hsub_oo (by simp) (by simp) (P.M_def i ▸ h))⟩
  · exact ⟨i, Or.inr <| Or.inr <| Or.inr <| Or.inl
      (P.R2_def i ▸ hsub_oo (by simp) (by simp) (P.R2_def i ▸ h))⟩
  · exact ⟨i, Or.inr <| Or.inr <| Or.inr <| Or.inr
      (P.R1_def i ▸ hsub_oo (by simp) (by rw [P.coe_q_succ_eq_next]; simp) (P.R1_def i ▸ h))⟩

end MarkedPartition

section PerturbationConditions

/-- Perturbation conditions `(C1)–(C6)` together with small-mesh and small-lift-span control
for a circle map `θ` and marked partition `P` at scale `ε` with margins `η` and `δ`. -/
structure SatisfiesPerturbationConditions
    (θ : CircleMap) (P : MarkedCirclePartition) (ε η δ : ℝ) : Prop where
  /-- Tracing precision `ε` is positive. -/
  eps_pos : 0 < ε
  /-- Pseudo-orbit / perturbation radius `δ` is positive. -/
  delta_pos : 0 < δ
  /-- `δ < η`. -/
  delta_lt_eta : δ < η
  /-- `η < 1 / 16` ensures `4 * η < 1 / 4` (no circle wraparound on image margins). -/
  eta_lt : η < 1 / 16
  /-- Mesh bound `‖P‖ < min ε (1 / 4)`. -/
  mesh_lt : P.mesh < min ε (1 / 4)
  /-- `(C6)`: every subarc has length strictly larger than `2 * δ`. -/
  subarc_diam_gt : ∀ i : Fin P.size,
    2 * δ < P.a i - P.q i.castSucc ∧ 2 * δ < P.b i - P.a i ∧
    2 * δ < P.c i - P.b i ∧ 2 * δ < P.d i - P.c i ∧ 2 * δ < P.q i.succ - P.d i
  /-- `(C1)`: every arc image `θ(J_i)` covers at least one arc `J_j`. -/
  C1 : ∀ i : Fin P.size, ∃ j : Fin P.size, P.arc j ⊆ θ '' P.arc i
  /-- `(C2)`: hitting `L_1^i ∪ L_2^i` forces covering `L_1^i ∪ L_2^i` and
  `R_1^{prev i} ∪ R_2^{prev i}`. -/
  C2 : ∀ i j : Fin P.size,
    (θ '' P.arc j ∩ (P.L1 i ∪ P.L2 i)).Nonempty →
      P.L1 i ∪ P.L2 i ⊆ θ '' P.arc j ∧ P.R1 (P.prev i) ∪ P.R2 (P.prev i) ⊆ θ '' P.arc j
  /-- `(C3)`: hitting `R_1^i ∪ R_2^i` forces covering `R_1^i ∪ R_2^i` and
  `L_1^{next i} ∪ L_2^{next i}`. -/
  C3 : ∀ i j : Fin P.size,
    (θ '' P.arc j ∩ (P.R1 i ∪ P.R2 i)).Nonempty →
      P.R1 i ∪ P.R2 i ⊆ θ '' P.arc j ∧ P.L1 (P.next i) ∪ P.L2 (P.next i) ⊆ θ '' P.arc j
  /-- `(C4)`: `θ(L_1^i) = θ(J_i)` and `θ(R_1^i) = θ(J_i)` for every arc `J_i`. -/
  C4 : ∀ i : Fin P.size, θ '' P.L1 i = θ '' P.arc i ∧ θ '' P.R1 i = θ '' P.arc i
  /-- `(C5)`: `4η`-neighborhood of `θ(L_2^i ∪ M^i ∪ R_2^i)` lies inside `θ(J_i)`. -/
  C5 : ∀ i : Fin P.size, ∀ z : UnitAddCircle,
    (∃ y ∈ θ '' (P.L2 i ∪ P.M i ∪ P.R2 i), dist z y < 4 * η) → z ∈ θ '' P.arc i
  /-- Small real-lift image span `< 1 / 4` on each partition arc (no wraparound). -/
  lift_span_lt : ∀ i : Fin P.size, ∃ a b : ℝ,
    b - a < 1 / 4 ∧ circleMapLift θ '' Set.Icc (P.q i.castSucc) (P.q i.succ) ⊆ Set.Icc a b

/-- Nearest real lift of `τ` centered at `circleMapLift θ x`. -/
noncomputable def nearestCircleLift (θ τ : CircleMap) (x : ℝ) : ℝ :=
  circleNearestLift (circleMapLift θ x) (τ (x : UnitAddCircle))

lemma nearestCircleLift_def (θ τ : CircleMap) (x : ℝ) :
    nearestCircleLift θ τ x = circleNearestLift (circleMapLift θ x) (τ (x : UnitAddCircle)) :=
  by rfl

/-- Pointwise distance between `nearestCircleLift θ τ x` and `circleMapLift θ x` equals
`dist (τ x) (θ x)`. -/
theorem abs_nearestCircleLift_sub_eq (θ τ : CircleMap) (x : ℝ) :
    |nearestCircleLift θ τ x - circleMapLift θ x| =
      dist (τ (x : UnitAddCircle)) (θ (x : UnitAddCircle)) := by
  rw [nearestCircleLift_def, ← Real.dist_eq, dist_circleNearestLift_self,
    (isCircleMapLift_circleMapLift θ.continuous).semiconj x]

/-- When `dist τ θ < δ`, `|nearestCircleLift θ τ x - circleMapLift θ x| < δ` everywhere. -/
theorem abs_nearestCircleLift_sub_lt {θ τ : CircleMap} {δ : ℝ} (hτ : dist τ θ < δ) (x : ℝ) :
    |nearestCircleLift θ τ x - circleMapLift θ x| < δ :=
  abs_nearestCircleLift_sub_eq θ τ x ▸
    (ContinuousMap.dist_apply_le_dist (x : UnitAddCircle)).trans_lt hτ

/-- When `dist τ θ < 1 / 4`, `nearestCircleLift θ τ` is a continuous lift of `τ`. -/
theorem isCircleMapLift_nearestCircleLift {θ τ : CircleMap} (hτ : dist τ θ < 1 / 4) :
    IsCircleMapLift (nearestCircleLift θ τ) τ := by
  have hθ := isCircleMapLift_circleMapLift θ.continuous
  refine ⟨continuous_iff_continuousAt.mpr fun x₀ ↦ ?_, fun x ↦ coe_circleNearestLift _ _⟩
  set y₀ : ℝ := circleMapLift θ x₀
  have hdist₀ : dist (τ (x₀ : UnitAddCircle)) (y₀ : UnitAddCircle) < 1 / 4 :=
    (hθ.semiconj x₀).symm ▸ (ContinuousMap.dist_apply_le_dist (x₀ : UnitAddCircle)).trans_lt hτ
  refine (((continuousAt_circleNearestLift hdist₀).comp τ.continuous.continuousAt).comp
    (AddCircle.continuous_mk' 1).continuousAt).congr ?_
  filter_upwards [Metric.tendsto_nhds.mp hθ.continuous_lift.continuousAt.tendsto
    ((1 / 4 - dist τ θ) / 4) (by linarith)] with x hx
  have hθx :
      dist (θ (x : UnitAddCircle)) (y₀ : UnitAddCircle) ≤ dist (circleMapLift θ x) y₀ := by
    rw [← hθ.semiconj x, Real.dist_eq]
    simpa using UnitAddCircle.dist_coe_le_abs_add_int_sub (circleMapLift θ x) y₀ 0
  have habs := abs_lt.mp (Real.dist_eq _ _ ▸ (by
    linarith [dist_circleNearestLift_self y₀ (τ (x : UnitAddCircle)),
      dist_triangle (τ (x : UnitAddCircle)) (θ (x : UnitAddCircle)) (y₀ : UnitAddCircle),
      ContinuousMap.dist_apply_le_dist (f := τ) (g := θ) (x : UnitAddCircle),
      dist_triangle_right (circleNearestLift y₀ (τ (x : UnitAddCircle)))
        (circleMapLift θ x) y₀] :
    dist (circleNearestLift y₀ (τ (x : UnitAddCircle))) (circleMapLift θ x) < 1 / 2))
  dsimp only [Function.comp_apply]
  exact eq_circleNearestLift_of_mem_Ico ⟨by linarith, by linarith⟩ (coe_circleNearestLift _ _)

private lemma exists_int_Icc_add_subset_of_circleIcc_subset {α β c d : ℝ}
    (hαβ : α ≤ β) (hsum : (d - c) + (β - α) < 1) (hsub : circleIcc α β ⊆ circleIcc c d) :
    ∃ k : ℤ, Set.Icc (α + k) (β + k) ⊆ Set.Icc c d := by
  obtain ⟨u, hu, hu_eq⟩ := (mem_circleIcc_iff c d _).mp
    (hsub <| (mem_circleIcc_iff α β _).mpr ⟨α, ⟨le_rfl, hαβ⟩, rfl⟩)
  obtain ⟨v, hv, hv_eq⟩ := (mem_circleIcc_iff c d _).mp
    (hsub <| (mem_circleIcc_iff α β _).mpr ⟨β, ⟨hαβ, le_rfl⟩, rfl⟩)
  obtain ⟨k₁, hk₁⟩ := (UnitAddCircle.coe_eq_coe_iff_exists_int_sub u α).mp hu_eq
  obtain ⟨k₂, hk₂⟩ := (UnitAddCircle.coe_eq_coe_iff_exists_int_sub v β).mp hv_eq
  have hk_diff : ((k₂ - k₁ : ℤ) : ℝ) = (v - u) - (β - α) := by push_cast; linarith
  have h1 : (-1 : ℤ) < k₂ - k₁ := by
    exact_mod_cast (by linarith [hv.1, hu.2, hk_diff, hsum] : (-1 : ℝ) < ↑(k₂ - k₁))
  have h2 : k₂ - k₁ < (1 : ℤ) := by
    exact_mod_cast (by linarith [hv.2, hu.1, hk_diff, hsum, hαβ] : (↑(k₂ - k₁) : ℝ) < 1)
  obtain rfl : k₂ = k₁ := by omega
  exact ⟨k₂, Set.Icc_subset_Icc (by linarith [hu.1, hk₁]) (by linarith [hv.2, hk₂])⟩

private lemma lift_image_circleIcc_eq {fLift : ℝ → ℝ} {f : UnitAddCircle → UnitAddCircle}
    (hf : IsCircleMapLift fLift f) {u v : ℝ} (huv : u ≤ v) :
    let c := sInf (fLift '' Set.Icc u v); let d := sSup (fLift '' Set.Icc u v)
    c ≤ d ∧ fLift '' Set.Icc u v = Set.Icc c d ∧ f '' circleIcc u v = circleIcc c d := by
  have hcpt : IsCompact (fLift '' Set.Icc u v) := isCompact_Icc.image hf.continuous_lift
  have hne := (Set.nonempty_Icc.mpr huv).image fLift
  obtain ⟨pu, hpu, hcpu⟩ := hcpt.isClosed.csInf_mem hne hcpt.bddBelow
  obtain ⟨pv, hpv, hdpv⟩ := hcpt.isClosed.csSup_mem hne hcpt.bddAbove
  have himg : fLift '' Set.Icc u v = Set.Icc _ _ := Set.Subset.antisymm
    (fun _ hy ↦ ⟨csInf_le hcpt.bddBelow hy, le_csSup hcpt.bddAbove hy⟩)
    fun _ hy ↦ isPreconnected_Icc.intermediate_value hpu hpv hf.continuous_lift.continuousOn
      ⟨by linarith [hy.1, hcpu], by linarith [hy.2, hdpv]⟩
  refine ⟨hcpu ▸ le_csSup hcpt.bddAbove ⟨pu, hpu, rfl⟩, himg, ?_⟩
  conv_lhs => rw [circleIcc_def, ← Set.image_comp, show f ∘ ((↑) : ℝ → UnitAddCircle) =
    ((↑) : ℝ → UnitAddCircle) ∘ fLift from funext fun x ↦ (hf.semiconj x).symm,
    Set.image_comp, himg, ← circleIcc_def]

private lemma exists_Icc_image_eq_of_arc_subset (θ : CircleMap) (P : MarkedCirclePartition)
    (i : Fin P.size) {a₀ b₀ : ℝ} (hb₀ : b₀ - a₀ < 1 / 4)
    (hspan : circleMapLift θ '' Set.Icc (P.q i.castSucc) (P.q i.succ) ⊆ Set.Icc a₀ b₀)
    {u v : ℝ} (huv : u ≤ v) (hsub_arc : Set.Icc u v ⊆ Set.Icc (P.q i.castSucc) (P.q i.succ)) :
    ∃ c d : ℝ, c ≤ d ∧ d - c < 1 / 4 ∧
      circleMapLift θ '' Set.Icc u v = Set.Icc c d ∧ θ '' circleIcc u v = circleIcc c d := by
  obtain ⟨hcd, himg, hproj⟩ :=
    lift_image_circleIcc_eq (isCircleMapLift_circleMapLift θ.continuous) huv
  have hs := himg ▸ (Set.image_mono hsub_arc).trans hspan
  exact ⟨_, _, hcd, by linarith [(hs ⟨le_rfl, hcd⟩).1, (hs ⟨hcd, le_rfl⟩).2], himg, hproj⟩

private lemma subarc_subset_image_of_cov {θ τ : CircleMap} {P : MarkedCirclePartition}
    {ε η δ : ℝ} (hcond : SatisfiesPerturbationConditions θ P ε η δ) (hτ : dist τ θ < δ)
    {i : Fin P.size} (b_prev : Bool) {α₀ α β β₀ : ℝ}
    (hαβ₀ : α₀ ≤ α) (hαβ : α ≤ β) (hβ₀ : β ≤ β₀) (hlen : β₀ - α₀ < 1 / 2)
    (hmarg₁ : δ ≤ α - α₀) (hmarg₂ : δ ≤ β₀ - β) (hcov : circleIcc α₀ β₀ ⊆ θ '' P.arc i) :
    circleIcc α β ⊆ τ '' (if b_prev then P.L1 i else P.R1 i) := by
  let u := if b_prev then P.q i.castSucc else P.d i
  let v := if b_prev then P.a i else P.q i.succ
  have hsub_uv : u ≤ v ∧ Set.Icc u v ⊆ Set.Icc (P.q i.castSucc) (P.q i.succ) ∧
      (if b_prev then P.L1 i else P.R1 i) = circleIcc u v := by
    cases b_prev
    · exact ⟨(P.d_lt i).le, Set.Icc_subset_Icc (P.q_lt_d i).le le_rfl, P.R1_def i⟩
    · exact ⟨(P.lt_a i).le, Set.Icc_subset_Icc le_rfl (P.a_lt_q i).le, P.L1_def i⟩
  have hcov' : circleIcc α₀ β₀ ⊆ θ '' circleIcc u v := hsub_uv.2.2 ▸ hcov.trans (by
    cases b_prev <;> [exact (hcond.C4 i).2.symm.subset; exact (hcond.C4 i).1.symm.subset])
  rw [hsub_uv.2.2]; obtain ⟨a₀, b₀, hb₀, hspan⟩ := hcond.lift_span_lt i
  obtain ⟨c, d, hcd, hdc, himg_θ, hproj_θ⟩ :=
    exists_Icc_image_eq_of_arc_subset θ P i hb₀ hspan hsub_uv.1 hsub_uv.2.1
  obtain ⟨k, hk_sub⟩ := exists_int_Icc_add_subset_of_circleIcc_subset
    (hαβ₀.trans (hαβ.trans hβ₀)) (by linarith) (hproj_θ ▸ hcov')
  let tauLift := nearestCircleLift θ τ
  have htauLift := isCircleMapLift_nearestCircleLift
    (by linarith [hτ, hcond.delta_lt_eta, hcond.eta_lt] : dist τ θ < 1 / 4)
  have hdiff := abs_nearestCircleLift_sub_lt hτ
  obtain ⟨p, hp, _⟩ := himg_θ ▸ Set.left_mem_Icc.mpr hcd
  obtain ⟨q, hq, _⟩ := himg_θ ▸ Set.right_mem_Icc.mpr hcd
  have hreal_cov : CoversInterval tauLift (Set.Icc u v) (Set.Icc (α + k) (β + k)) :=
    coversInterval_Icc_of_exists_le_ge htauLift.continuous_lift.continuousOn
      ⟨p, hp, by linarith [(abs_lt.mp (hdiff p)).2, (hk_sub ⟨le_rfl, by linarith⟩).1]⟩
      ⟨q, hq, by linarith [(abs_lt.mp (hdiff q)).1, (hk_sub ⟨by linarith, le_rfl⟩).2]⟩
  rw [← circleIcc_add_int α β k, circleIcc_def, circleIcc_def, ← Set.image_comp,
    show τ ∘ ((↑) : ℝ → UnitAddCircle) = ((↑) : ℝ → UnitAddCircle) ∘ tauLift from
      funext fun x ↦ (htauLift.semiconj x).symm, Set.image_comp]
  rw [coversInterval_def] at hreal_cov; exact Set.image_mono hreal_cov

private lemma L1_subset_image_of_cov_L1L2 (θ τ : CircleMap) (P : MarkedCirclePartition)
    {ε η δ : ℝ} (hcond : SatisfiesPerturbationConditions θ P ε η δ) (hτ : dist τ θ < δ)
    {i j : Fin P.size} (b_prev : Bool) (hcovL : P.L1 j ∪ P.L2 j ⊆ θ '' P.arc i)
    (hcovR : P.R1 (P.prev j) ∪ P.R2 (P.prev j) ⊆ θ '' P.arc i) :
    P.L1 j ⊆ τ '' (if b_prev then P.L1 i else P.R1 i) := by
  obtain ⟨hcd_le, hcol⟩ := P.left_collar_eq j
  have hm := fun k ↦ (P.sub_le_mesh k).trans_lt (hcond.mesh_lt.trans_le (min_le_right _ _))
  have h1 := hcond.subarc_diam_gt (P.prev j); have h2 := hcond.subarc_diam_gt j
  refine P.L1_def j ▸ subarc_subset_image_of_cov hcond hτ b_prev hcd_le (P.lt_a j).le
    (P.a_lt_b j).le ?_ ?_ ?_ (hcol ▸ Set.union_subset (Set.union_comm _ _ ▸ hcovR) hcovL)
  · linarith [hm j, hm (P.prev j), P.k_prev_shift_mem j, P.q_lt_c (P.prev j), P.b_lt_q j]
  · linarith [h1.2.2.2.1, h1.2.2.2.2, hcond.delta_pos, P.k_prev_shift_mem j]
  · linarith [h2.2.1, hcond.delta_pos]

private lemma R1_subset_image_of_cov_R1R2 (θ τ : CircleMap) (P : MarkedCirclePartition)
    {ε η δ : ℝ} (hcond : SatisfiesPerturbationConditions θ P ε η δ) (hτ : dist τ θ < δ)
    {i j : Fin P.size} (b_prev : Bool) (hcovR : P.R1 j ∪ P.R2 j ⊆ θ '' P.arc i)
    (hcovL : P.L1 (P.next j) ∪ P.L2 (P.next j) ⊆ θ '' P.arc i) :
    P.R1 j ⊆ τ '' (if b_prev then P.L1 i else P.R1 i) := by
  obtain ⟨hqb_le, hcol⟩ := P.right_collar_eq j
  have hm := fun k ↦ (P.sub_le_mesh k).trans_lt (hcond.mesh_lt.trans_le (min_le_right _ _))
  have h1 := hcond.subarc_diam_gt j; have h2 := hcond.subarc_diam_gt (P.next j)
  refine P.R1_def j ▸ subarc_subset_image_of_cov hcond hτ b_prev (P.c_lt_d j).le (P.d_lt j).le
    hqb_le ?_ ?_ ?_ (hcol ▸ Set.union_subset (Set.union_comm _ _ ▸ hcovR) hcovL)
  · linarith [hm j, hm (P.next j), P.k_next_shift_mem j, P.q_lt_c j, P.b_lt_q (P.next j)]
  · linarith [h1.2.2.2.1, hcond.delta_pos]
  · linarith [h2.1, h2.2.1, hcond.delta_pos, P.k_next_shift_mem j]

private lemma mid_not_only_covered (θ : CircleMap) (P : MarkedCirclePartition)
    {ε η δ : ℝ} (hcond : SatisfiesPerturbationConditions θ P ε η δ) (i j : Fin P.size)
    (hmem : ∃ w ∈ θ '' P.arc i, w ∈ P.M j) :
    (θ '' P.arc i ∩ (P.L1 j ∪ P.L2 j)).Nonempty ∨
      (θ '' P.arc i ∩ (P.R1 j ∪ P.R2 j)).Nonempty := by
  by_contra! hnot
  have hconn : IsPreconnected (θ '' P.arc i) := by
    rw [P.arc_def, circleIcc_def, ← Set.image_comp]
    exact isPreconnected_Icc.image _ (θ.continuous.comp (AddCircle.continuous_mk' 1)).continuousOn
  have hsub_union : θ '' P.arc i ⊆ circleIoo (P.b j) (P.c j) ∪ (P.M j)ᶜ := fun z hz ↦ by
    by_cases hzM : z ∈ P.M j; swap; · exact Or.inr hzM
    obtain ⟨x, hx, rfl⟩ := (P.M_def j ▸ mem_circleIcc_iff _ _ _).mp hzM
    refine Or.inl ((mem_circleIoo_iff _ _ _).mpr ⟨x,
      ⟨lt_of_le_of_ne hx.1 fun h ↦ Set.eq_empty_iff_forall_notMem.mp hnot.1 _
          ⟨hz, Or.inr ((P.L2_def j ▸ mem_circleIcc_iff _ _ _).mpr
            ⟨_, ⟨(P.a_lt_b j).le, le_rfl⟩, h ▸ rfl⟩)⟩,
        lt_of_le_of_ne hx.2 fun h ↦ Set.eq_empty_iff_forall_notMem.mp hnot.2 _
          ⟨hz, Or.inr ((P.R2_def j ▸ mem_circleIcc_iff _ _ _).mpr
            ⟨_, ⟨le_rfl, (P.c_lt_d j).le⟩, h ▸ rfl⟩)⟩⟩, rfl⟩)
  obtain ⟨w, hw1, hw2⟩ := hmem
  have hsub_M : θ '' P.arc i ⊆ P.M j := (hconn.subset_left_of_subset_union (isOpen_circleIoo _ _)
    (P.M_def j ▸ isClosed_circleIcc _ _).isOpen_compl (Set.disjoint_compl_right_iff_subset.mpr
      (P.M_def j ▸ circleIoo_subset_circleIcc _ _)) hsub_union
    ⟨w, hw1, (hsub_union hw1).elim id fun h ↦ absurd hw2 h⟩).trans
      (P.M_def j ▸ circleIoo_subset_circleIcc _ _)
  obtain ⟨k, hk⟩ := hcond.C1 i; have hk_sub := hk.trans hsub_M
  rcases eq_or_ne k j with rfl | hkj
  · obtain ⟨x, hx, hx_eq⟩ := (P.M_def k ▸ mem_circleIcc_iff _ _ _).mp (hk_sub ((P.arc_def k ▸
      mem_circleIcc_iff _ _ _).mpr ⟨_, ⟨le_rfl, (P.q_castSucc_lt_succ k).le⟩, rfl⟩))
    linarith [P.real_eq_of_coe_eq_of_mem_Ioo_left
      ⟨(P.q0_le k).trans_lt ((P.q_lt_b k).trans_le hx.1),
        hx.2.trans_lt ((P.c_lt_q k).trans_le (P.span_one ▸ P.q_le_last k))⟩
      (Set.Ico_subset_Icc_self (P.q_castSucc_mem_Ico k)) hx_eq, hx.1, P.q_lt_b k]
  · obtain ⟨z, hz⟩ := P.arc_nonempty k
    exact (P.mid_inter_arc_eq_empty_of_ne hkj.symm).subset ⟨Or.inl (Or.inr (hk_sub hz)), hz⟩

private lemma hitL_subset_L1 {θ τ : CircleMap} {P : MarkedCirclePartition} {ε η δ : ℝ}
    (hcond : SatisfiesPerturbationConditions θ P ε η δ) (hτ : dist τ θ < δ)
    {i k : Fin P.size} (hk : (θ '' P.arc i ∩ (P.L1 k ∪ P.L2 k)).Nonempty) (b_prev : Bool) :
    P.L1 k ⊆ τ '' (if b_prev then P.L1 i else P.R1 i) :=
  let ⟨hL, hR⟩ := hcond.C2 k i hk; L1_subset_image_of_cov_L1L2 θ τ P hcond hτ b_prev hL hR
private lemma hitR_subset_R1 {θ τ : CircleMap} {P : MarkedCirclePartition} {ε η δ : ℝ}
    (hcond : SatisfiesPerturbationConditions θ P ε η δ) (hτ : dist τ θ < δ)
    {i k : Fin P.size} (hk : (θ '' P.arc i ∩ (P.R1 k ∪ P.R2 k)).Nonempty) (b_prev : Bool) :
    P.R1 k ⊆ τ '' (if b_prev then P.L1 i else P.R1 i) :=
  let ⟨hR, hL⟩ := hcond.C3 k i hk; R1_subset_image_of_cov_R1R2 θ τ P hcond hτ b_prev hR hL

/-- Lemma 18 single-step covering: under `(C1)–(C6)` and `dist τ θ < δ`, any transition
`x_prev ∈ P.arc i`, `x_next ∈ P.arc j` with `dist (τ x_prev) x_next < δ` admits `b : Bool`
such that `P.L1 j` (if `b = true`) or `P.R1 j` (if `b = false`) is covered by `τ '' Q_prev`
regardless of `b_prev : Bool`. -/
theorem exists_bool_subarc_subset_image_of_dist_lt {θ τ : CircleMap}
    {P : MarkedCirclePartition} {ε η δ : ℝ}
    (hcond : SatisfiesPerturbationConditions θ P ε η δ) (hτ : dist τ θ < δ)
    {i j : Fin P.size} {x_prev x_next : UnitAddCircle}
    (hprev : x_prev ∈ P.arc i) (hnext : x_next ∈ P.arc j)
    (hstep : dist (τ x_prev) x_next < δ) :
    ∃ b : Bool, ∀ b_prev : Bool,
      (if b then P.L1 j else P.R1 j) ⊆ τ '' (if b_prev then P.L1 i else P.R1 i) := by
  have hdist_θ : dist (θ x_prev) x_next < 2 * δ := (dist_triangle _ (τ x_prev) _).trans_lt (by
    linarith [dist_comm (θ x_prev) (τ x_prev) ▸
      (ContinuousMap.dist_apply_le_dist x_prev).trans_lt hτ])
  have hθx : θ x_prev ∈ θ '' P.arc i := ⟨x_prev, hprev, rfl⟩
  rcases P.mem_neighbor_union_of_dist_lt_two_delta hcond.subarc_diam_gt hnext hdist_θ with
      (hR_prev | hJ) | hL_next
  · exact ⟨true, fun b_prev ↦ let ⟨hR, hL⟩ := hcond.C3 (P.prev j) i ⟨_, hθx, Or.inl hR_prev⟩
      L1_subset_image_of_cov_L1L2 θ τ P hcond hτ b_prev (P.next_prev j ▸ hL) hR⟩
  · rw [← P.subarcs_union_eq_arc j] at hJ
    rcases hJ with ((hL | hM) | hR2) | hR1
    · exact ⟨true, hitL_subset_L1 hcond hτ ⟨_, hθx, hL⟩⟩
    · rcases mid_not_only_covered θ P hcond i j ⟨_, hθx, hM⟩ with hL | hR
      · exact ⟨true, hitL_subset_L1 hcond hτ hL⟩
      · exact ⟨false, hitR_subset_R1 hcond hτ hR⟩
    · exact ⟨false, hitR_subset_R1 hcond hτ ⟨_, hθx, Or.inr hR2⟩⟩
    · exact ⟨false, hitR_subset_R1 hcond hτ ⟨_, hθx, Or.inl hR1⟩⟩
  · exact ⟨false, fun b_prev ↦ let ⟨hL, hR⟩ := hcond.C2 (P.next j) i ⟨_, hθx, Or.inl hL_next⟩
      R1_subset_image_of_cov_R1R2 θ τ P hcond hτ b_prev (P.prev_next j ▸ hR) hL⟩

/-- Dichotomy helper for s-limit switching: if a nonempty subset `W ⊆ P.L1 j` stays within
`2 * δ` of `θ x_prev` (`x_prev ∈ P.arc i`), then `W ⊆ τ '' Q_prev`. -/
theorem subset_image_of_subset_L1_of_dist_lt {θ τ : CircleMap}
    {P : MarkedCirclePartition} {ε η δ : ℝ}
    (hcond : SatisfiesPerturbationConditions θ P ε η δ) (hτ : dist τ θ < δ)
    {i j : Fin P.size} (b_prev : Bool) {x_prev : UnitAddCircle} (hprev : x_prev ∈ P.arc i)
    {W : Set UnitAddCircle} (hW_ne : W.Nonempty) (hW_sub : W ⊆ P.L1 j)
    (hW_dist : ∀ w ∈ W, dist w (θ x_prev) < 2 * δ) :
    W ⊆ τ '' (if b_prev then P.L1 i else P.R1 i) := by
  obtain ⟨w₀, hw₀⟩ := hW_ne
  have hnot_out : θ x_prev ∈ (P.R1 (P.prev j) ∪ P.R2 (P.prev j)) ∪ (P.L1 j ∪ P.L2 j) := by
    by_contra hnot; linarith [hW_dist w₀ hw₀, P.two_delta_lt_dist_L1_of_not_mem
      hcond.subarc_diam_gt (hW_sub hw₀) fun h ↦ hnot (by simp only [Set.mem_union] at h ⊢; tauto)]
  rcases hnot_out with hR | hL
  · obtain ⟨hR', hL'⟩ := hcond.C3 (P.prev j) i ⟨_, ⟨x_prev, hprev, rfl⟩, hR⟩
    exact hW_sub.trans
      (L1_subset_image_of_cov_L1L2 θ τ P hcond hτ b_prev (P.next_prev j ▸ hL') hR')
  · exact hW_sub.trans (hitL_subset_L1 hcond hτ ⟨_, ⟨x_prev, hprev, rfl⟩, hL⟩ b_prev)

/-- Symmetric dichotomy helper for `W ⊆ P.R1 j`. -/
theorem subset_image_of_subset_R1_of_dist_lt {θ τ : CircleMap}
    {P : MarkedCirclePartition} {ε η δ : ℝ}
    (hcond : SatisfiesPerturbationConditions θ P ε η δ) (hτ : dist τ θ < δ)
    {i j : Fin P.size} (b_prev : Bool) {x_prev : UnitAddCircle} (hprev : x_prev ∈ P.arc i)
    {W : Set UnitAddCircle} (hW_ne : W.Nonempty) (hW_sub : W ⊆ P.R1 j)
    (hW_dist : ∀ w ∈ W, dist w (θ x_prev) < 2 * δ) :
    W ⊆ τ '' (if b_prev then P.L1 i else P.R1 i) := by
  obtain ⟨w₀, hw₀⟩ := hW_ne
  have hnot_out : θ x_prev ∈ (P.R1 j ∪ P.R2 j) ∪ (P.L1 (P.next j) ∪ P.L2 (P.next j)) := by
    by_contra hnot; linarith [hW_dist w₀ hw₀, P.two_delta_lt_dist_R1_of_not_mem
      hcond.subarc_diam_gt (hW_sub hw₀) fun h ↦ hnot (by simp only [Set.mem_union] at h ⊢; tauto)]
  rcases hnot_out with hR | hL
  · exact hW_sub.trans (hitR_subset_R1 hcond hτ ⟨_, ⟨x_prev, hprev, rfl⟩, hR⟩ b_prev)
  · obtain ⟨hL', hR'⟩ := hcond.C2 (P.next j) i ⟨_, ⟨x_prev, hprev, rfl⟩, hL⟩
    exact hW_sub.trans
      (R1_subset_image_of_cov_R1R2 θ τ P hcond hτ b_prev (P.prev_next j ▸ hR') hL')

/-- **Switching Lemma**: under `(C4)–(C6)` and `dist τ θ < δ`, if `W ⊆ P.L2 j ∪ P.M j ∪ P.R2 j`
and `Q ∈ {P.L1 j, P.R1 j}`, then the `2δ`-neighborhood of `τ '' W` is covered by `τ '' Q`. -/
theorem ball_two_delta_image_subset_of_C5 {θ τ : CircleMap}
    {P : MarkedCirclePartition} {ε η δ : ℝ}
    (hcond : SatisfiesPerturbationConditions θ P ε η δ) (hτ : dist τ θ < δ)
    {j : Fin P.size} {W : Set UnitAddCircle} (hW : W ⊆ P.L2 j ∪ P.M j ∪ P.R2 j) (b : Bool) :
    ∀ z : UnitAddCircle, (∃ w ∈ W, dist z (τ w) < 2 * δ) →
      z ∈ τ '' (if b then P.L1 j else P.R1 j) := by
  rintro z ⟨w, hw, hzw⟩
  have hy_in : θ w ∈ θ '' (P.L2 j ∪ P.M j ∪ P.R2 j) := ⟨w, hW hw, rfl⟩
  obtain ⟨a₀, b₀, hb₀, hspan⟩ := hcond.lift_span_lt j
  obtain ⟨c, d, _, _, _, hproj⟩ := exists_Icc_image_eq_of_arc_subset θ P j hb₀ hspan
    (P.q_castSucc_lt_succ j).le Set.Subset.rfl
  have hθ_img : θ '' P.arc j = circleIcc c d := P.arc_def j ▸ hproj
  obtain ⟨y', hy', hy'_eq⟩ := (mem_circleIcc_iff c d _).mp (hθ_img ▸ hcond.C5 j (θ w)
    ⟨θ w, hy_in, by rw [dist_self]; linarith [hcond.delta_pos, hcond.delta_lt_eta]⟩)
  have hball_sub : ∀ r : ℝ, |r| < 4 * η → y' + r ∈ Set.Icc c d := fun r hr ↦ by
    obtain ⟨t, ht, ht_eq⟩ := (mem_circleIcc_iff c d _).mp (hθ_img ▸ hcond.C5 j _ ⟨θ w, hy_in,
      hy'_eq ▸ (UnitAddCircle.dist_coe_le_abs_add_int_sub (y' + r) y' 0).trans_lt (by simpa)⟩)
    obtain ⟨k, hk⟩ := (UnitAddCircle.coe_eq_coe_iff_exists_int_sub t (y' + r)).mp ht_eq
    have h1 : (-1 : ℤ) < k := by
      exact_mod_cast (by linarith [ht.1, hy'.2, (abs_lt.mp hr).2, hcond.eta_lt] : (-1 : ℝ) < k)
    have h2 : k < (1 : ℤ) := by
      exact_mod_cast (by linarith [ht.2, hy'.1, (abs_lt.mp hr).1, hcond.eta_lt] : (k : ℝ) < 1)
    obtain rfl : k = 0 := by omega
    push_cast at hk; simpa [show t = y' + r by linarith] using ht
  have h4δ : 0 < 4 * δ := by linarith [hcond.delta_pos]
  have h4η : |-(4 * δ)| < 4 * η := by
    rw [abs_neg, abs_of_pos h4δ]; linarith [hcond.delta_lt_eta]
  let z' : ℝ := circleNearestLift y' z
  have habs_z : -(3 * δ) < z' - y' ∧ z' - y' < 3 * δ := abs_lt.mp (by
    rw [← Real.dist_eq, dist_circleNearestLift_self, hy'_eq]
    exact (dist_triangle z (τ w) (θ w)).trans_lt
      (by linarith [(ContinuousMap.dist_apply_le_dist w).trans_lt hτ]))
  have hcov_z : circleIcc (y' - 4 * δ) (y' + 4 * δ) ⊆ θ '' P.arc j := by
    rw [hθ_img, circleIcc_def, circleIcc_def]
    exact Set.image_mono (Set.Icc_subset_Icc
      (by linarith [(hball_sub _ h4η).1]) (hball_sub (4 * δ) (by simpa using h4η)).2)
  exact subarc_subset_image_of_cov hcond hτ b (by linarith [habs_z.1, hcond.delta_pos]) le_rfl
    (by linarith [habs_z.2, hcond.delta_pos]) (by linarith [hcond.delta_lt_eta, hcond.eta_lt])
    (by linarith [habs_z.1]) (by linarith [habs_z.2]) hcov_z
    ((mem_circleIcc_iff z' z' z).mpr ⟨z', ⟨le_rfl, le_rfl⟩, coe_circleNearestLift y' z⟩)

end PerturbationConditions

section ShadowingLemmas

/-- Compact covering-chain intersection on `UnitAddCircle`. -/
theorem exists_mem_iterate_mem_of_subset_image {f : UnitAddCircle → UnitAddCircle}
    (hf : Continuous f) {Q : ℕ → Set UnitAddCircle} (hclosed : ∀ n, IsClosed (Q n))
    (hne : ∀ n, (Q n).Nonempty) (hcov : ∀ n, Q (n + 1) ⊆ f '' Q n) :
    ∃ z ∈ Q 0, ∀ n : ℕ, f^[n] z ∈ Q n := by
  let K : ℕ → Set UnitAddCircle := fun N ↦ Q 0 ∩ ⋂ k ≤ N, (f^[k]) ⁻¹' Q k
  have hK_closed : ∀ N, IsClosed (K N) := fun N ↦ (hclosed 0).inter
    (isClosed_iInter fun k ↦ isClosed_iInter fun _ ↦ (hclosed k).preimage (hf.iterate k))
  have hback : ∀ N : ℕ, ∀ y ∈ Q N, ∃ z ∈ K N, f^[N] z = y := fun N ↦ by
    induction N with
    | zero => exact fun y hy ↦ ⟨y, ⟨hy, Set.mem_iInter₂.mpr fun _ hk ↦
      (Nat.eq_zero_of_le_zero hk) ▸ hy⟩, rfl⟩
    | succ N ih =>
      intro y hy; obtain ⟨w, hwQ, hfw⟩ := hcov N hy; obtain ⟨z, hzK, hfz⟩ := ih w hwQ
      refine ⟨z, ⟨hzK.1, Set.mem_iInter₂.mpr fun k hk ↦ (lt_or_eq_of_le hk).elim
        (fun hlt ↦ Set.mem_iInter₂.mp hzK.2 k (Nat.lt_succ_iff.mp hlt)) fun he ↦ ?_⟩,
        by simp [Function.iterate_succ_apply', hfz, hfw]⟩
      subst he; rw [Set.mem_preimage, Function.iterate_succ_apply', hfz, hfw]; exact hy
  obtain ⟨z, hz⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed K
    (fun N _ hz ↦ ⟨hz.1, Set.mem_iInter₂.mpr fun k hk ↦
      Set.mem_iInter₂.mp hz.2 k (hk.trans (Nat.le_succ N))⟩)
    (fun N ↦ let ⟨y, hy⟩ := hne N; let ⟨z, hz, _⟩ := hback N y hy; ⟨z, hz⟩)
    (hK_closed 0).isCompact hK_closed
  exact ⟨z, (Set.mem_iInter.mp hz 0).1,
    fun n ↦ Set.mem_iInter₂.mp (Set.mem_iInter.mp hz n).2 n le_rfl⟩

/-- **Lemma 18**: under `(C1)–(C6)` and `dist τ θ < δ`, every `δ`-pseudo-orbit of `τ` is
`ε`-shadowed by a genuine orbit of `τ`. -/
theorem exists_tracing_of_isPseudoOrbit {θ τ : CircleMap}
    {P : MarkedCirclePartition} {ε η δ : ℝ}
    (hcond : SatisfiesPerturbationConditions θ P ε η δ) (hτ : dist τ θ < δ)
    {x : ℕ → UnitAddCircle} (hx : IsPseudoOrbit (τ : UnitAddCircle → UnitAddCircle) δ x) :
    ∃ z : UnitAddCircle, Shadows (τ : UnitAddCircle → UnitAddCircle) ε x z := by
  have hi_ex : ∀ n : ℕ, ∃ i : Fin P.size, x n ∈ P.arc i :=
    fun n ↦ Set.mem_iUnion.mp (by rw [P.iUnion_arc_eq_univ]; trivial)
  let idx := fun n ↦ Classical.choose (hi_ex n)
  have hidx : ∀ n, x n ∈ P.arc (idx n) := fun n ↦ Classical.choose_spec (hi_ex n)
  have hstep_ex := fun n ↦
    exists_bool_subarc_subset_image_of_dist_lt hcond hτ (hidx n) (hidx (n + 1)) (hx n)
  let b : ℕ → Bool := fun | 0 => true | n + 1 => Classical.choose (hstep_ex n)
  let Q : ℕ → Set UnitAddCircle := fun n ↦ if b n then P.L1 (idx n) else P.R1 (idx n)
  obtain ⟨z, -, hz_it⟩ := exists_mem_iterate_mem_of_subset_image τ.continuous (Q := Q)
    (fun n ↦ by dsimp [Q]; split_ifs <;> [exact P.isClosed_L1 _; exact P.isClosed_R1 _])
    (fun n ↦ by dsimp [Q]; split_ifs <;> [exact P.L1_nonempty _; exact P.R1_nonempty _])
    fun n ↦ by dsimp [Q]; exact Classical.choose_spec (hstep_ex n) (b n)
  exact ⟨z, fun n ↦ (Metric.dist_le_diam_of_mem (P.isClosed_arc (idx n)).isCompact.isBounded
    ((by dsimp [Q]; split_ifs <;> [exact P.L1_subset_arc _; exact P.R1_subset_arc _] :
      Q n ⊆ P.arc (idx n)) (hz_it n)) (hidx n)).trans_lt
    ((P.diam_arc_le_mesh _).trans_lt (hcond.mesh_lt.trans_le (min_le_left _ _)))⟩

private lemma periodic_eq_mod {α : Type*} {g : ℕ → α} {N : ℕ}
    (hper : ∀ k, g (k + N) = g k) (n : ℕ) : g n = g (n % N) := by
  have hdiv : ∀ q r : ℕ, g (r + q * N) = g r := fun q r ↦ by
    induction q with | zero => simp | succ q ih => rw [Nat.succ_mul, ← add_assoc, hper, ih]
  conv_lhs => rw [← Nat.mod_add_div n N, mul_comm N (n / N)]; exact hdiv (n / N) (n % N)

/-- **Periodic Shadowing**: under `(C1)–(C6)` and `dist τ θ < δ`, every `N`-periodic
`δ`-pseudo-orbit of `τ` is `ε`-shadowed by a genuine periodic point of `τ`. -/
theorem exists_periodicPt_tracing_of_isPeriodicPseudoOrbit {θ τ : CircleMap}
    {P : MarkedCirclePartition} {ε η δ : ℝ}
    (hcond : SatisfiesPerturbationConditions θ P ε η δ) (hτ : dist τ θ < δ)
    {N : ℕ} {x : ℕ → UnitAddCircle}
    (hx : IsPeriodicPseudoOrbit (τ : UnitAddCircle → UnitAddCircle) δ N x) :
    ∃ z ∈ Function.periodicPts (τ : UnitAddCircle → UnitAddCircle),
      Shadows (τ : UnitAddCircle → UnitAddCircle) ε x z := by
  rw [isPeriodicPseudoOrbit_iff] at hx; rcases hx with ⟨hx_po, hN_pos, hx_per⟩
  have hx_mod := periodic_eq_mod hx_per
  have hi_ex : ∀ r : ℕ, ∃ i : Fin P.size, x r ∈ P.arc i :=
    fun r ↦ Set.mem_iUnion.mp (by rw [P.iUnion_arc_eq_univ]; trivial)
  let idx : ℕ → Fin P.size := fun n ↦ Classical.choose (hi_ex (n % N))
  have hidx : ∀ n, x n ∈ P.arc (idx n) :=
    fun n ↦ hx_mod n ▸ Classical.choose_spec (hi_ex (n % N))
  have hidx_per : idx N = idx 0 := by dsimp [idx]; simp
  have hstep_ex := fun k ↦
    exists_bool_subarc_subset_image_of_dist_lt hcond hτ (hidx k) (hidx (k + 1)) (hx_po k)
  let b : ℕ → Bool := fun k ↦ if k = 0 ∨ k = N then Classical.choose (hstep_ex (N - 1))
    else Classical.choose (hstep_ex (k - 1))
  let Q : ℕ → Set UnitAddCircle := fun k ↦ if b k then P.L1 (idx k) else P.R1 (idx k)
  have hQ_loop : ∀ k < N, Q (k + 1) ⊆ τ '' Q k := fun k hk ↦ by
    by_cases h : k + 1 = N
    · obtain rfl : k = N - 1 := by omega
      simpa [Q, b, Nat.sub_add_cancel hN_pos] using
        Classical.choose_spec (hstep_ex (N - 1)) (b (N - 1))
    · simpa [Q, show b (k + 1) = Classical.choose (hstep_ex k) by dsimp [b]; simp [h]] using
        Classical.choose_spec (hstep_ex k) (b k)
  let tauLift := nearestCircleLift θ τ
  have htauLift := isCircleMapLift_nearestCircleLift
    (by linarith [hτ, hcond.delta_lt_eta, hcond.eta_lt] : dist τ θ < 1 / 4)
  let u : ℕ → ℝ := fun k ↦ if b k then P.q (idx k).castSucc else P.d (idx k)
  let v : ℕ → ℝ := fun k ↦ if b k then P.a (idx k) else P.q (idx k).succ
  have hsub_uv : ∀ k, u k ≤ v k ∧
      Set.Icc (u k) (v k) ⊆ Set.Icc (P.q (idx k).castSucc) (P.q (idx k).succ) ∧
      Q k = circleIcc (u k) (v k) := fun k ↦ by
    dsimp [u, v, Q]; split_ifs
    · exact ⟨(P.lt_a _).le, Set.Icc_subset_Icc le_rfl (P.a_lt_q _).le, P.L1_def _⟩
    · exact ⟨(P.d_lt _).le, Set.Icc_subset_Icc (P.q_lt_d _).le le_rfl, P.R1_def _⟩
  have hvu_lt : ∀ k, v k - u k < 1 / 4 := fun k ↦ (sub_le_sub
    ((hsub_uv k).2.1 ⟨(hsub_uv k).1, le_rfl⟩).2 ((hsub_uv k).2.1 ⟨le_rfl, (hsub_uv k).1⟩).1
    ).trans_lt ((P.sub_le_mesh _).trans_lt (hcond.mesh_lt.trans_le (min_le_right _ _)))
  have hstep_lift : ∀ k < N, ∃ m : ℤ,
      Set.Icc (u (k + 1) + m) (v (k + 1) + m) ⊆ tauLift '' Set.Icc (u k) (v k) := fun k hk ↦ by
    obtain ⟨hcd, himg_eq, hproj⟩ := lift_image_circleIcc_eq htauLift (hsub_uv k).1
    obtain ⟨a₀, b₀, hb₀, hspan⟩ := hcond.lift_span_lt (idx k)
    have hc_mem : sInf (tauLift '' Set.Icc (u k) (v k)) ∈ tauLift '' Set.Icc (u k) (v k) := by
      have h0 := Set.left_mem_Icc.mpr hcd; rwa [← himg_eq] at h0
    have hd_mem : sSup (tauLift '' Set.Icc (u k) (v k)) ∈ tauLift '' Set.Icc (u k) (v k) := by
      have h0 := Set.right_mem_Icc.mpr hcd; rwa [← himg_eq] at h0
    obtain ⟨p, hp, hpc⟩ := hc_mem
    obtain ⟨q, hq, hqd⟩ := hd_mem
    rw [himg_eq]; exact exists_int_Icc_add_subset_of_circleIcc_subset (hsub_uv (k + 1)).1
      (by linarith [(hspan ⟨p, (hsub_uv k).2.1 hp, rfl⟩).1,
          (abs_lt.mp (abs_nearestCircleLift_sub_lt hτ p)).1, hpc,
          (hspan ⟨q, (hsub_uv k).2.1 hq, rfl⟩).2,
          (abs_lt.mp (abs_nearestCircleLift_sub_lt hτ q)).2, hqd,
          hcond.delta_lt_eta, hcond.eta_lt, hvu_lt (k + 1)])
      (by rw [← hproj, ← (hsub_uv k).2.2, ← (hsub_uv (k + 1)).2.2]; exact hQ_loop k hk)
  let m : ℕ → ℤ := fun k ↦ if hk : k < N then Classical.choose (hstep_lift k hk) else 0
  let S : ℕ → ℤ := Nat.rec 0 fun k sk ↦ m k + sk * circleLiftDegree tauLift
  have hchain :
      IsCoveringChain tauLift (fun k ↦
        Set.Icc (u k + (Int.cast (S k) : ℝ)) (v k + (Int.cast (S k) : ℝ))) N := by
    rw [isCoveringChain_iff]; intro k hk y hy
    have hm_sub : Set.Icc (u (k + 1) + (Int.cast (m k) : ℝ))
        (v (k + 1) + (Int.cast (m k) : ℝ)) ⊆ tauLift '' Set.Icc (u k) (v k) := by
      dsimp [m]; simp only [hk, ↓reduceDIte]; exact Classical.choose_spec (hstep_lift k hk)
    obtain ⟨x₀, hx₀, hfx₀⟩ := hm_sub
      (show y - (Int.cast (S k) : ℝ) * (Int.cast (circleLiftDegree tauLift) : ℝ) ∈
          Set.Icc (u (k + 1) + (Int.cast (m k) : ℝ)) (v (k + 1) + (Int.cast (m k) : ℝ)) by
        have hy' := hy
        rw [show S (k + 1) = m k + S k * circleLiftDegree tauLift from rfl,
          Int.cast_add, Int.cast_mul] at hy'
        exact ⟨by linarith [hy'.1], by linarith [hy'.2]⟩)
    exact ⟨x₀ + (Int.cast (S k) : ℝ), ⟨by linarith [hx₀.1], by linarith [hx₀.2]⟩, by
      dsimp [tauLift] at hfx₀ ⊢
      rw [htauLift.map_add_int_eq_add_mul_degree x₀ (S k), hfx₀, circleLiftDegree_apply]; ring⟩
  obtain ⟨u₀, v₀, hu₀_lo, huv₀, hv₀_hi, hit, _, hcov_it⟩ :=
    exists_Icc_subset_itinerary_and_coversInterval_iterate htauLift.continuous_lift
      (fun k _ ↦ by linarith [(hsub_uv k).1]) hchain
  have hF_self : IsSelfCovering (fun t ↦ tauLift^[N] t - (Int.cast (S N) : ℝ))
      (Set.Icc u₀ v₀) := by
    rw [isSelfCovering_iff, coversInterval_def]; intro t ht
    obtain ⟨s, hs, hfs⟩ := hcov_it
      (show t + (Int.cast (S N) : ℝ) ∈
          Set.Icc (u N + (Int.cast (S N) : ℝ)) (v N + (Int.cast (S N) : ℝ)) by
        rw [show (S 0 : ℝ) = 0 by simp [S], add_zero] at hu₀_lo hv₀_hi
        rw [show u N = u 0 by dsimp [u, b]; simp [hidx_per],
          show v N = v 0 by dsimp [v, b]; simp [hidx_per]]
        exact ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    exact ⟨s, hs, by dsimp; linarith⟩
  obtain ⟨t₀, ht₀, hfix⟩ := exists_mem_Icc_isFixedPt_of_isSelfCovering huv₀
    ((htauLift.continuous_lift.iterate N).sub continuous_const).continuousOn hF_self
  have hz_per :
      Function.IsPeriodicPt (τ : UnitAddCircle → UnitAddCircle) N (t₀ : UnitAddCircle) := by
    dsimp [Function.IsPeriodicPt, Function.IsFixedPt] at hfix ⊢
    rw [← (htauLift.iterate N).semiconj t₀,
      show tauLift^[N] t₀ = t₀ + (Int.cast (S N) : ℝ) by linarith,
      UnitAddCircle.coe_add_int]
  refine ⟨(t₀ : UnitAddCircle), ⟨N, hN_pos, hz_per⟩, fun n ↦ ?_⟩
  have hn_eq : τ^[n] (t₀ : UnitAddCircle) = τ^[n % N] (t₀ : UnitAddCircle) :=
    periodic_eq_mod (g := fun k ↦ τ^[k] (t₀ : UnitAddCircle))
      (fun k ↦ by rw [Function.iterate_add_apply, hz_per.eq]) n
  have hz_Q : τ^[n] (t₀ : UnitAddCircle) ∈ Q (n % N) := by
    rw [hn_eq, ← (htauLift.iterate (n % N)).semiconj t₀, (hsub_uv _).2.2,
      ← circleIcc_add_int _ _ (S _)]
    exact (mem_circleIcc_iff _ _ _).mpr ⟨_, hit t₀ ht₀ (n % N) (Nat.mod_lt n hN_pos).le, rfl⟩
  exact (Metric.dist_le_diam_of_mem (P.isClosed_arc (idx (n % N))).isCompact.isBounded
    ((by dsimp [Q]; split_ifs <;> [exact P.L1_subset_arc _; exact P.R1_subset_arc _] :
      Q (n % N) ⊆ P.arc (idx (n % N))) hz_Q) (hx_mod n ▸ hidx (n % N))).trans_lt
    ((P.diam_arc_le_mesh _).trans_lt (hcond.mesh_lt.trans_le (min_le_left _ _)))

end ShadowingLemmas

section BaireTreeGenericity

/-- On any metric space without isolated points, every tail `{g m | K ≤ m}` of a dense sequence
is still dense. -/
theorem dense_tail_of_dense_of_no_isolated {X : Type*} [MetricSpace X]
    {g : ℕ → X} (hg : DenseRange g)
    (hno_iso : ∀ (x : X) (r : ℝ), 0 < r → ∃ y : X, y ≠ x ∧ dist y x < r) (K : ℕ) :
    ∀ (x : X) (r : ℝ), 0 < r → ∃ m : ℕ, K ≤ m ∧ dist (g m) x < r := by
  classical
  have havoid : ∀ (F : Finset X) (x : X) (r : ℝ), 0 < r → ∃ y : X, dist y x < r ∧ y ∉ F := by
    intro F; induction F using Finset.induction with
    | empty => exact fun x r hr ↦ ⟨x, by simpa using hr, Finset.notMem_empty _⟩
    | @insert a F' _ ih =>
      intro x r hr; obtain ⟨y₀, hy₀, hny⟩ := ih x r hr
      by_cases hy₀a : y₀ = a
      · subst hy₀a; obtain ⟨ρ, hρ, hsub⟩ := Metric.isOpen_iff.mp
          (Metric.isOpen_ball.inter F'.finite_toSet.isClosed.isOpen_compl) y₀ ⟨hy₀, hny⟩
        obtain ⟨y₁, hne, hdist⟩ := hno_iso y₀ ρ hρ; have hm := hsub (Metric.mem_ball.mpr hdist)
        exact ⟨y₁, hm.1, by simp only [Finset.mem_insert, not_or]; exact ⟨hne, fun h ↦ hm.2 h⟩⟩
      · exact ⟨y₀, hy₀, by simp [hy₀a, hny]⟩
  intro x r hr
  obtain ⟨y, hy, hny⟩ := havoid (Finset.image g (Finset.range K)) x r hr
  obtain ⟨m, hm_ball, hm_not⟩ := hg.exists_mem_open
    (Metric.isOpen_ball.inter (Finset.finite_toSet _).isClosed.isOpen_compl) ⟨y, hy, hny⟩
  exact ⟨m, by_contra fun hm ↦ hm_not (Finset.mem_coe.mpr <| Finset.mem_image.mpr
    ⟨m, Finset.mem_range.mpr (not_le.mp hm), rfl⟩), Metric.mem_ball.mp hm_ball⟩

private abbrev PerturbHyp {S : Set CircleMap} (g : ℕ → S)
    (Inv : MarkedCirclePartition → Prop) : Prop :=
  ∀ (m : ℕ) (ρ : ℝ), 0 < ρ → ∀ P_opt : Option MarkedCirclePartition,
    (∀ P₀, P_opt = some P₀ → Inv P₀) →
    ∃ (θ : CircleMap) (Q : MarkedCirclePartition) (η δ : ℝ),
      θ ∈ S ∧ dist θ (g m : CircleMap) < ρ ∧
      SatisfiesPerturbationConditions θ Q (1 / ((m : ℝ) + 1)) η δ ∧
      Inv Q ∧ ∀ P₀, P_opt = some P₀ → RefinesMarked P₀ Q

private structure BaireNode {S : Set CircleMap} (g : ℕ → S)
    (Inv : MarkedCirclePartition → Prop) where
  idx : ℕ
  θ : S
  Q : MarkedCirclePartition
  η : ℝ
  δ : ℝ
  r : ℝ
  r_pos : 0 < r
  r_lt_delta : r < δ
  dist_center : dist θ (g idx) < 1 / ((idx : ℝ) + 1)
  sphere_avoid : ∀ k : ℕ, dist (g k) θ ≠ r
  cond : SatisfiesPerturbationConditions (θ : CircleMap) Q (1 / ((idx : ℝ) + 1)) η δ
  inv : Inv Q

private structure BairePrefix {S : Set CircleMap} (g : ℕ → S)
    (Inv : MarkedCirclePartition → Prop) (n : ℕ) where
  nodes : Fin n → BaireNode g Inv
  node_idx : ∀ a : Fin n, (nodes a).idx = a.val
  compat : ∀ {a b : Fin n}, a.val < b.val →
    (Metric.ball (nodes a).θ (nodes a).r ∩ Metric.ball (nodes b).θ (nodes b).r).Nonempty →
      Metric.ball (nodes b).θ (nodes b).r ⊆ Metric.ball (nodes a).θ (nodes a).r ∧
        RefinesMarked (nodes a).Q (nodes b).Q

private lemma exists_bairePrefix_step {S : Set CircleMap} (g : ℕ → S)
    (Inv : MarkedCirclePartition → Prop) (hpert : PerturbHyp g Inv)
    (n : ℕ) (P : BairePrefix g Inv n) :
    ∃ P' : BairePrefix g Inv (n + 1), ∀ a : Fin n, P'.nodes a.castSucc = P.nodes a := by
  let I : Finset (Fin n) :=
    Finset.univ.filter fun a ↦ dist (g n) (P.nodes a).θ < (P.nodes a).r
  let margin : Fin n → ℝ := fun a ↦ |dist (g n) (P.nodes a).θ - (P.nodes a).r|
  let ρ : ℝ := if hn : n = 0 then 1 / ((n : ℝ) + 1) else min (1 / ((n : ℝ) + 1))
    (Finset.univ.inf' ⟨⟨0, Nat.pos_of_ne_zero hn⟩, Finset.mem_univ _⟩ margin)
  have hρ_pos : 0 < ρ := by
    dsimp [ρ]; split_ifs
    · positivity
    · exact lt_min (by positivity) ((Finset.lt_inf'_iff _).mpr fun a _ ↦
        abs_pos.mpr (sub_ne_zero.mpr ((P.nodes a).sphere_avoid n)))
  have hρ_margin : ∀ a : Fin n, ρ ≤ margin a := fun a ↦ by
    dsimp [ρ]; split_ifs
    · exact absurd a.isLt (by omega)
    · exact (min_le_right _ _).trans (Finset.inf'_le margin (Finset.mem_univ a))
  let P_opt : Option MarkedCirclePartition :=
    if hI : I.Nonempty then some (P.nodes (I.max' hI)).Q else none
  obtain ⟨θ_raw, Q_new, η_new, δ_new, hθS, hdist_raw, hcond_new, hinv_new, href_new⟩ :=
    hpert n (ρ / 2) (half_pos hρ_pos) P_opt fun P₀ h ↦ by
      dsimp [P_opt] at h; split_ifs at h with hI; cases h; exact (P.nodes (I.max' hI)).inv
  obtain ⟨r_new, hr_spec⟩ : (Set.Ioo (0 : ℝ) (min (ρ / 2) δ_new) \
      Set.range fun k : ℕ ↦ dist (g k) (⟨θ_raw, hθS⟩ : S)).Nonempty := by
    by_contra! h; have hcnt := (Set.countable_range _).mono (Set.sdiff_eq_empty.mp h)
    rw [Cardinal.Real.Ioo_countable_iff] at hcnt
    linarith [lt_min (half_pos hρ_pos) hcond_new.delta_pos]
  let newNode : BaireNode g Inv :=
    { idx := n, θ := ⟨θ_raw, hθS⟩, Q := Q_new, η := η_new, δ := δ_new, r := r_new
      r_pos := hr_spec.1.1, r_lt_delta := hr_spec.1.2.trans_le (min_le_right _ _)
      dist_center := hdist_raw.trans_le ((half_le_self_iff.mpr hρ_pos.le).trans
        (by dsimp [ρ]; split_ifs <;> [rfl; exact min_le_left _ _]))
      sphere_avoid := fun k hk ↦ hr_spec.2 ⟨k, hk⟩, cond := hcond_new, inv := hinv_new }
  let nodes' : Fin (n + 1) → BaireNode g Inv := Fin.snoc P.nodes newNode
  have hnodes_lt : ∀ a : Fin n, nodes' a.castSucc = P.nodes a := fun a ↦ Fin.snoc_castSucc _ _ a
  have hdist_S : dist newNode.θ (g n) < ρ / 2 := hdist_raw
  refine ⟨⟨nodes', fun a ↦ ?_, fun {a b} hab hne ↦ ?_⟩, hnodes_lt⟩
  · rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp a.isLt) with ha_lt | ha_eq
    · rw [(Fin.ext rfl : a = Fin.castSucc ⟨a.val, ha_lt⟩), hnodes_lt]; exact P.node_idx _
    · rw [(Fin.ext ha_eq : a = Fin.last n)]; dsimp [nodes']; rw [Fin.snoc_last]
  · rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp b.isLt) with hb_lt | hb_eq
    · let a' : Fin n := ⟨a.val, hab.trans hb_lt⟩; let b' : Fin n := ⟨b.val, hb_lt⟩
      rw [(Fin.ext rfl : a = a'.castSucc), (Fin.ext rfl : b = b'.castSucc),
        hnodes_lt, hnodes_lt] at hne ⊢
      exact P.compat hab hne
    · let a' : Fin n := ⟨a.val, by omega⟩
      rw [(Fin.ext rfl : a = a'.castSucc), (Fin.ext hb_eq : b = Fin.last n), hnodes_lt] at hne ⊢
      dsimp [nodes'] at hne ⊢; rw [Fin.snoc_last] at hne ⊢
      have hr_half := hr_spec.1.2.trans_le (min_le_left _ _)
      have ha'_mem : a' ∈ I := by
        by_contra ha'_not
        have hmarg := hρ_margin a'; dsimp [margin] at hmarg
        rw [abs_of_nonneg (sub_nonneg.mpr (not_lt.mp (by simpa [I] using ha'_not)))] at hmarg
        obtain ⟨z, hza, hzb⟩ := hne; rw [Metric.mem_ball] at hza hzb
        have hz_gn : dist (g n) z < ρ :=
          dist_comm (g n) z ▸ (dist_triangle z newNode.θ (g n)).trans_lt (by linarith)
        linarith [dist_triangle (g n) z (P.nodes a').θ]
      have ha'_lt := (Finset.mem_filter.mp ha'_mem).2
      have hmarg : margin a' = (P.nodes a').r - dist (g n) (P.nodes a').θ := by
        dsimp [margin]; rw [abs_of_neg (sub_neg.mpr ha'_lt)]; ring
      refine ⟨fun z hz ↦ Metric.mem_ball.mpr (by
        rw [Metric.mem_ball] at hz
        linarith [dist_triangle z newNode.θ (g n), dist_triangle z (g n) (P.nodes a').θ,
          hmarg ▸ hρ_margin a']), ?_⟩
      have hI : I.Nonempty := ⟨a', ha'_mem⟩
      have hopt_ref : RefinesMarked (P.nodes (I.max' hI)).Q newNode.Q :=
        href_new _ (by dsimp [P_opt]; simp only [hI, ↓reduceDIte])
      rcases eq_or_lt_of_le (Fin.le_iff_val_le_val.mp (I.le_max' a' ha'_mem)) with heq | hlt
      · exact (congrArg (fun x ↦ (P.nodes x).Q) (Fin.ext heq)).symm ▸ hopt_ref
      · exact (P.compat hlt ⟨g n, Metric.mem_ball.mpr ha'_lt,
          Metric.mem_ball.mpr (Finset.mem_filter.mp (I.max'_mem hI)).2⟩).2.trans hopt_ref

private noncomputable def buildBairePrefix {S : Set CircleMap} (g : ℕ → S)
    (Inv : MarkedCirclePartition → Prop) (hpert : PerturbHyp g Inv) :
    (n : ℕ) → BairePrefix g Inv n
  | 0 => ⟨Fin.elim0, fun a ↦ Fin.elim0 a, fun {a} ↦ Fin.elim0 a⟩
  | n + 1 =>
    Classical.choose (exists_bairePrefix_step g Inv hpert n (buildBairePrefix g Inv hpert n))

private lemma buildBairePrefix_nodes_eq {S : Set CircleMap} (g : ℕ → S)
    (Inv : MarkedCirclePartition → Prop) (hpert : PerturbHyp g Inv) :
    ∀ (n i : ℕ) (hi : i < n), (buildBairePrefix g Inv hpert n).nodes ⟨i, hi⟩ =
      (buildBairePrefix g Inv hpert (i + 1)).nodes (Fin.last i) := fun n ↦ by
  induction n with
  | zero => exact fun _ hi ↦ absurd hi (Nat.not_lt_zero _)
  | succ n ih =>
    intro i hi; rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
    · exact (Classical.choose_spec (exists_bairePrefix_step g Inv hpert n
        (buildBairePrefix g Inv hpert n)) ⟨i, hlt⟩).trans (ih i hlt)
    · rfl

private structure TraceState (P : ℕ → MarkedCirclePartition) (N : ℕ → ℕ)
    (x : ℕ → UnitAddCircle) (n : ℕ) where
  k : ℕ
  hk_lo : N k ≤ n
  hk_hi : n < N (k + 1)
  lvl : ℕ
  hlvl_ge : k - 1 ≤ lvl
  subarc : Set UnitAddCircle
  is_closed : IsClosed subarc
  nonempty : subarc.Nonempty
  sub_arc : ∃ i : Fin (P lvl).size, subarc ⊆ (P lvl).arc i ∧ x n ∈ (P lvl).arc i
  step_ready :
    (lvl = k ∧ ∃ i : Fin (P k).size, ∃ b : Bool,
      x n ∈ (P k).arc i ∧ subarc = if b then (P k).L1 i else (P k).R1 i) ∨
    (n = N k ∧ 0 < k ∧ lvl = k - 1 ∧ ∃ i : Fin (P (k - 1)).size, ∃ b : Bool, ∃ r : Fin (P k).size,
      subarc = (if b then (P (k - 1)).L1 i else (P (k - 1)).R1 i) ∧ x n ∈ (P k).arc r ∧
      (P k).arc r ⊆ (P (k - 1)).L2 i ∪ (P (k - 1)).M i ∪ (P (k - 1)).R2 i)

private lemma subarc_props (P : MarkedCirclePartition) (i : Fin P.size) (b : Bool) :
    IsClosed (if b then P.L1 i else P.R1 i) ∧ (if b then P.L1 i else P.R1 i).Nonempty ∧
      (if b then P.L1 i else P.R1 i) ⊆ P.arc i := by
  cases b <;> simp [P.isClosed_L1, P.isClosed_R1, P.L1_nonempty, P.R1_nonempty,
    P.L1_subset_arc, P.R1_subset_arc]

private lemma exists_nextTraceState {τ : CircleMap}
    {θ : ℕ → CircleMap} {P : ℕ → MarkedCirclePartition} {ε η δ : ℕ → ℝ}
    (hcond : ∀ k, SatisfiesPerturbationConditions (θ k) (P k) (ε k) (η k) (δ k))
    (hτ : ∀ k, dist τ (θ k) < δ k) (href : ∀ k, RefinesMarked (P k) (P (k + 1)))
    (hmesh_lt : ∀ k, (P (k + 1)).mesh < δ k / 2)
    {N : ℕ → ℕ} (hN_step : ∀ k, N k + 2 ≤ N (k + 1)) {x : ℕ → UnitAddCircle}
    (hx_tail : ∀ k n, N k ≤ n → dist (τ (x n)) (x (n + 1)) < δ k)
    (hx_switch : ∀ k n, N (k + 1) - 1 ≤ n → dist (τ (x n)) (x (n + 1)) < δ k / 2)
    (n : ℕ) (s : TraceState P N x n) :
    ∃ s' : TraceState P N x (n + 1), s'.subarc ⊆ τ '' s.subarc := by
  have hi_ex : ∀ k, ∃ r : Fin (P k).size, x (n + 1) ∈ (P k).arc r :=
    fun k ↦ Set.mem_iUnion.mp (by rw [(P k).iUnion_arc_eq_univ]; trivial)
  have mk_settled : ∀ {k' : ℕ} {i' : Fin (P k').size} (hlo' : N k' ≤ n + 1)
      (hhi' : n + 1 < N (k' + 1)) (b' : Bool) (hx' : x (n + 1) ∈ (P k').arc i'),
      (if b' then (P k').L1 i' else (P k').R1 i') ⊆ τ '' s.subarc →
      ∃ s' : TraceState P N x (n + 1), s'.subarc ⊆ τ '' s.subarc := fun hlo' hhi' b' hx' hcov ↦
    let ⟨hcl, hne, hsub⟩ := subarc_props (P _) _ b'
    ⟨⟨_, hlo', hhi', _, Nat.sub_le _ 1, _, hcl, hne, ⟨_, hsub, hx'⟩,
      Or.inl ⟨rfl, _, b', hx', rfl⟩⟩, hcov⟩
  rcases lt_or_eq_of_le (Nat.succ_le_of_lt s.hk_hi) with hlt | heq
  · rcases s.step_ready with
        ⟨_, i, b, hxi, hsub_eq⟩ | ⟨hn, hk_pos, _, i, b, r, hsub_eq, hxr, hmid⟩
    · obtain ⟨idx', hx'⟩ := hi_ex s.k
      obtain ⟨b', hb'⟩ := exists_bool_subarc_subset_image_of_dist_lt (hcond s.k) (hτ s.k)
        hxi hx' (hx_tail s.k n s.hk_lo)
      exact mk_settled (s.hk_lo.trans (Nat.le_succ _)) hlt b' hx' (hsub_eq.symm ▸ hb' b)
    · obtain ⟨idx', hx'⟩ := hi_ex s.k
      refine mk_settled (s.hk_lo.trans (Nat.le_succ _)) hlt true hx' fun z hz ↦ ?_
      have hk1 : s.k - 1 + 1 = s.k := Nat.sub_add_cancel hk_pos
      have hdist_zx :=
        (Metric.dist_le_diam_of_mem ((P s.k).isClosed_arc idx').isCompact.isBounded
          ((P s.k).L1_subset_arc idx' hz) hx').trans ((P s.k).diam_arc_le_mesh idx')
      have hmesh_k : (P s.k).mesh < δ (s.k - 1) / 2 := by simpa [hk1] using hmesh_lt (s.k - 1)
      have hstep_k := hx_switch (s.k - 1) n (by rw [hk1, ← hn]; exact Nat.sub_le _ _)
      have htri := dist_comm (x (n + 1)) (τ (x n)) ▸ dist_triangle z (x (n + 1)) (τ (x n))
      exact hsub_eq.symm ▸ ball_two_delta_image_subset_of_C5 (hcond (s.k - 1)) (hτ (s.k - 1))
        hmid b z ⟨x n, hxr, by linarith [(hcond (s.k - 1)).delta_pos]⟩
  · have hn_gt : N s.k < n := by have := hN_step s.k; omega
    obtain ⟨_, i, b, hxi, hsub_eq⟩ := s.step_ready.resolve_right fun h ↦ absurd h.1 hn_gt.ne'
    obtain ⟨r, hxr⟩ := hi_ex (s.k + 1); obtain ⟨j, hj_disj⟩ := (href s.k).arc_subset_subarc r
    have hdist_all : ∀ w ∈ (P (s.k + 1)).arc r, dist w (θ s.k (x n)) < 2 * δ s.k := fun w hw ↦ by
      have hdw :=
        (Metric.dist_le_diam_of_mem ((P (s.k + 1)).isClosed_arc r).isCompact.isBounded
          hw hxr).trans ((P (s.k + 1)).diam_arc_le_mesh r)
      have hstep := dist_comm (x (n + 1)) (τ (x n)) ▸ hx_switch s.k n (by omega)
      have hτθ := (ContinuousMap.dist_apply_le_dist (x n)).trans_lt (hτ s.k)
      linarith [dist_triangle w (x (n + 1)) (θ s.k (x n)),
        dist_triangle (x (n + 1)) (τ (x n)) (θ s.k (x n)), hmesh_lt s.k]
    have hhi' : n + 1 < N (s.k + 2) := by
      have := hN_step (s.k + 1); rw [show s.k + 1 + 1 = s.k + 2 by omega] at this; omega
    have handle_mid : (P (s.k + 1)).arc r ⊆ (P s.k).L2 j ∪ (P s.k).M j ∪ (P s.k).R2 j →
        ∃ s' : TraceState P N x (n + 1), s'.subarc ⊆ τ '' s.subarc := fun hmid ↦ by
      have hxj : x (n + 1) ∈ (P s.k).arc j := by
        rw [← (P s.k).subarcs_union_eq_arc j]; rcases hmid hxr with (h | h) | h <;> simp [h]
      obtain ⟨b', hb'⟩ := exists_bool_subarc_subset_image_of_dist_lt (hcond s.k) (hτ s.k)
        hxi hxj (hx_tail s.k n s.hk_lo)
      obtain ⟨hcl, hne, hsub⟩ := subarc_props (P s.k) j b'
      exact ⟨⟨s.k + 1, heq.ge, hhi', s.k, by omega, _, hcl, hne, ⟨j, hsub, hxj⟩,
        Or.inr ⟨heq, Nat.succ_pos _, rfl, j, b', r, rfl, hxr, hmid⟩⟩, hsub_eq.symm ▸ hb' b⟩
    have hL1_arc := (P (s.k + 1)).L1_subset_arc r
    rcases hj_disj with hL1 | hL2 | hM | hR2 | hR1
    · exact mk_settled heq.ge hhi' true hxr (hsub_eq.symm ▸ subset_image_of_subset_L1_of_dist_lt
        (hcond s.k) (hτ s.k) b hxi ((P (s.k + 1)).L1_nonempty r) (hL1_arc.trans hL1)
        fun w hw ↦ hdist_all w (hL1_arc hw))
    · exact handle_mid (hL2.trans (Set.subset_union_left.trans Set.subset_union_left))
    · exact handle_mid (hM.trans (Set.subset_union_right.trans Set.subset_union_left))
    · exact handle_mid (hR2.trans Set.subset_union_right)
    · exact mk_settled heq.ge hhi' true hxr (hsub_eq.symm ▸ subset_image_of_subset_R1_of_dist_lt
        (hcond s.k) (hτ s.k) b hxi ((P (s.k + 1)).L1_nonempty r) (hL1_arc.trans hR1)
        fun w hw ↦ hdist_all w (hL1_arc hw))

private lemma exists_sLimit_trace_point {τ : CircleMap}
    {θ : ℕ → CircleMap} {P : ℕ → MarkedCirclePartition} {ε η δ : ℕ → ℝ}
    (hcond : ∀ k, SatisfiesPerturbationConditions (θ k) (P k) (ε k) (η k) (δ k))
    (hτ : ∀ k, dist τ (θ k) < δ k) (href : ∀ k, RefinesMarked (P k) (P (k + 1)))
    (hmesh_lt : ∀ k, (P (k + 1)).mesh < δ k / 2)
    {N : ℕ → ℕ} (hN_step : ∀ k, N k + 2 ≤ N (k + 1)) (hN0 : N 0 = 0)
    {x : ℕ → UnitAddCircle}
    (hx_tail : ∀ k n, N k ≤ n → dist (τ (x n)) (x (n + 1)) < δ k)
    (hx_switch : ∀ k n, N (k + 1) - 1 ≤ n → dist (τ (x n)) (x (n + 1)) < δ k / 2) :
    ∃ p : UnitAddCircle, ∀ n : ℕ, ∃ k lvl : ℕ,
      N k ≤ n ∧ n < N (k + 1) ∧ k - 1 ≤ lvl ∧ dist (τ^[n] p) (x n) < ε lvl := by
  have h0_ex : ∃ i : Fin (P 0).size, x 0 ∈ (P 0).arc i :=
    Set.mem_iUnion.mp (by rw [(P 0).iUnion_arc_eq_univ]; trivial)
  let s0 : TraceState P N x 0 := ⟨0, hN0.le, by have := hN_step 0; omega, 0, le_rfl,
    (P 0).L1 (Classical.choose h0_ex), (P 0).isClosed_L1 _, (P 0).L1_nonempty _,
    ⟨_, (P 0).L1_subset_arc _, Classical.choose_spec h0_ex⟩,
    Or.inl ⟨rfl, _, true, Classical.choose_spec h0_ex, rfl⟩⟩
  let hstep := exists_nextTraceState hcond hτ href hmesh_lt hN_step hx_tail hx_switch
  let seq : (n : ℕ) → TraceState P N x n := Nat.rec s0 fun n sn ↦ Classical.choose (hstep n sn)
  obtain ⟨p, -, hp_it⟩ := exists_mem_iterate_mem_of_subset_image τ.continuous
    (fun n ↦ (seq n).is_closed) (fun n ↦ (seq n).nonempty)
    fun n ↦ Classical.choose_spec (hstep n (seq n))
  refine ⟨p, fun n ↦ ⟨(seq n).k, (seq n).lvl, (seq n).hk_lo, (seq n).hk_hi, (seq n).hlvl_ge, ?_⟩⟩
  obtain ⟨i, hsub_arc, hx_arc⟩ := (seq n).sub_arc
  exact (Metric.dist_le_diam_of_mem ((P (seq n).lvl).isClosed_arc i).isCompact.isBounded
    (hsub_arc (hp_it n)) hx_arc).trans_lt (((P (seq n).lvl).diam_arc_le_mesh i).trans_lt
      ((hcond (seq n).lvl).mesh_lt.trans_le (min_le_left _ _)))

private lemma exists_nat_one_div_lt {ε : ℝ} (hε : 0 < ε) : ∃ K : ℕ, 1 / ((K : ℝ) + 1) < ε :=
  ⟨Nat.ceil (1 / ε), (div_lt_iff₀ (by positivity)).mpr <| by
    have h := mul_le_mul_of_nonneg_right (Nat.le_ceil (1 / ε)) hε.le
    rw [one_div_mul_cancel hε.ne'] at h; linarith⟩

/-- **Baire Tree Genericity Engine (Dense-Tail Version)**: on any closed subset `S ⊆ CircleMap`
with a sequence `g : ℕ → S` having dense tails and satisfying `hpert`, there exists a dense
$G_\delta$ subset `A ⊆ S` whose maps satisfy s-limit, periodic, limit, and classical shadowing. -/
theorem isGeneric_sLimitShadowing_on_closed_of_dense_tail
    {S : Set CircleMap} (hS_closed : IsClosed S)
    {g : ℕ → S} (hg_tail : ∀ (K : ℕ) (f : S) (r : ℝ), 0 < r → ∃ m : ℕ, K ≤ m ∧ dist (g m) f < r)
    (Inv : MarkedCirclePartition → Prop)
    (hpert : ∀ (m : ℕ) (ρ : ℝ), 0 < ρ → ∀ P_opt : Option MarkedCirclePartition,
      (∀ P₀, P_opt = some P₀ → Inv P₀) →
      ∃ (θ : CircleMap) (Q : MarkedCirclePartition) (η δ : ℝ),
        θ ∈ S ∧ dist θ (g m : CircleMap) < ρ ∧
        SatisfiesPerturbationConditions θ Q (1 / ((m : ℝ) + 1)) η δ ∧
        Inv Q ∧ ∀ P₀, P_opt = some P₀ → RefinesMarked P₀ Q) :
    ∃ A : Set S, IsGδ A ∧ Dense A ∧
      ∀ τ ∈ A,
        HasSLimitShadowing ((τ : CircleMap) : UnitAddCircle → UnitAddCircle) ∧
        HasPeriodicShadowing ((τ : CircleMap) : UnitAddCircle → UnitAddCircle) ∧
        HasLimitShadowing ((τ : CircleMap) : UnitAddCircle → UnitAddCircle) ∧
        HasShadowingProperty ((τ : CircleMap) : UnitAddCircle → UnitAddCircle) := by
  have : CompleteSpace S := completeSpace_coe_iff_isComplete.mpr hS_closed.isComplete
  let node : ℕ → BaireNode g Inv :=
    fun m ↦ (buildBairePrefix g Inv hpert (m + 1)).nodes (Fin.last m)
  have hnode_idx : ∀ m, (node m).idx = m :=
    fun m ↦ (buildBairePrefix g Inv hpert (m + 1)).node_idx (Fin.last m)
  have hcompat : ∀ {a b : ℕ}, a < b →
      (Metric.ball (node a).θ (node a).r ∩ Metric.ball (node b).θ (node b).r).Nonempty →
        Metric.ball (node b).θ (node b).r ⊆ Metric.ball (node a).θ (node a).r ∧
          RefinesMarked (node a).Q (node b).Q := fun {a b} hab hne ↦ by
    have hcomp := (buildBairePrefix g Inv hpert (b + 1)).compat
      (Fin.lt_def.mpr hab : (⟨a, Nat.lt_succ_of_lt hab⟩ : Fin (b + 1)) < ⟨b, Nat.lt_succ_self b⟩)
    rw [buildBairePrefix_nodes_eq g Inv hpert (b + 1) a (Nat.lt_succ_of_lt hab),
      buildBairePrefix_nodes_eq g Inv hpert (b + 1) b (Nat.lt_succ_self b)] at hcomp
    exact hcomp hne
  have hone_div : ∀ {a b : ℕ}, a ≤ b → 1 / ((b : ℝ) + 1) ≤ 1 / ((a : ℝ) + 1) := fun hab ↦
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hab 1)
  let U : ℕ → Set S := fun m ↦ Metric.ball (node m).θ (node m).r
  let V : ℕ → Set S := fun K ↦ ⋃ m ≥ K, U m
  have hV_open : ∀ K, IsOpen (V K) :=
    fun _ ↦ isOpen_iUnion fun _ ↦ isOpen_iUnion fun _ ↦ Metric.isOpen_ball
  have hV_dense : ∀ K, Dense (V K) := fun K ↦ Metric.dense_iff.mpr fun f ε hε ↦ by
    obtain ⟨M₀, hM₀⟩ := exists_nat_one_div_lt (half_pos hε)
    obtain ⟨m, hmM, hdist_gm⟩ := hg_tail (max K M₀) f (ε / 2) (half_pos hε)
    have hinv_le := hone_div ((le_max_right K M₀).trans hmM)
    have hdc := (node m).dist_center; rw [hnode_idx m] at hdc
    exact ⟨(node m).θ, (dist_triangle (node m).θ (g m) f).trans_lt (by linarith),
      Set.mem_iUnion.mpr ⟨m, Set.mem_iUnion.mpr
        ⟨(le_max_left K M₀).trans hmM, Metric.mem_ball_self (node m).r_pos⟩⟩⟩
  refine ⟨⋂ K : ℕ, V K, IsGδ.iInter_of_isOpen hV_open,
    dense_iInter_of_isOpen hV_open hV_dense, fun τ hτ ↦ ?_⟩
  have hτ_tail : ∀ K : ℕ, ∃ m : ℕ, K ≤ m ∧ τ ∈ U m := fun K ↦
    let ⟨m, hm⟩ := Set.mem_iUnion.mp (Set.mem_iInter.mp hτ K)
    let ⟨hmK, hτm⟩ := Set.mem_iUnion.mp hm; ⟨m, hmK, hτm⟩
  have pick_node : ∀ {ε : ℝ}, 0 < ε → ∃ m₀ : ℕ, τ ∈ U m₀ ∧
      SatisfiesPerturbationConditions ((node m₀).θ : CircleMap) (node m₀).Q
        (1 / ((m₀ : ℝ) + 1)) (node m₀).η (node m₀).δ ∧
      dist (τ : CircleMap) (node m₀).θ < (node m₀).δ ∧ 1 / ((m₀ : ℝ) + 1) < ε := by
    intro ε hε; obtain ⟨K₀, hK₀⟩ := exists_nat_one_div_lt hε
    obtain ⟨m₀, hm₀K, hτ_m₀⟩ := hτ_tail K₀
    have hcond₀ := (node m₀).cond; rw [hnode_idx m₀] at hcond₀
    exact ⟨m₀, hτ_m₀, hcond₀, (Metric.mem_ball.mp hτ_m₀).trans (node m₀).r_lt_delta,
      (hone_div hm₀K).trans_lt hK₀⟩
  have hSL : HasSLimitShadowing ((τ : CircleMap) : UnitAddCircle → UnitAddCircle) := by
    rw [hasSLimitShadowing_iff]; intro ε hε
    obtain ⟨m₀, hτ_m₀, hcond₀, hdist_m₀, hε_m₀⟩ := pick_node hε
    refine ⟨(node m₀).δ, hcond₀.delta_pos, fun x hx ↦ ?_, fun x hx_asym ↦ ?_⟩
    · obtain ⟨p, hp⟩ := exists_tracing_of_isPseudoOrbit hcond₀ hdist_m₀ hx
      exact ⟨p, fun n ↦ (hp n).trans hε_m₀⟩
    · rw [isAsymptoticDeltaPseudoOrbit_iff] at hx_asym; rcases hx_asym with ⟨hx_po, hx_lim⟩
      have hm_step : ∀ m_prev : ℕ, ∃ m_next : ℕ, m_prev < m_next ∧ τ ∈ U m_next ∧
          1 / ((m_next : ℝ) + 1) < (node m_prev).δ / 2 := fun m_prev ↦ by
        have hcond_p := (node m_prev).cond; rw [hnode_idx m_prev] at hcond_p
        obtain ⟨K₁, hK₁⟩ := exists_nat_one_div_lt (half_pos hcond_p.delta_pos)
        obtain ⟨m_next, hm_nextK, hτ_next⟩ := hτ_tail (max (m_prev + 1) K₁)
        exact ⟨m_next, Nat.lt_of_succ_le ((le_max_left _ _).trans hm_nextK), hτ_next,
          (hone_div ((le_max_right _ _).trans hm_nextK)).trans_lt hK₁⟩
      let m : ℕ → ℕ := Nat.rec m₀ fun _ mp ↦ Classical.choose (hm_step mp)
      have hm_lt : ∀ k, m k < m (k + 1) := fun k ↦ (Classical.choose_spec (hm_step (m k))).1
      have hm_mono : StrictMono m := strictMono_nat_of_lt_succ hm_lt
      have hm_mem : ∀ k, τ ∈ U (m k) := fun
        | 0 => hτ_m₀ | k + 1 => (Classical.choose_spec (hm_step (m k))).2.1
      have hcond_k : ∀ k, SatisfiesPerturbationConditions ((node (m k)).θ : CircleMap)
          (node (m k)).Q (1 / ((Nat.cast (m k) : ℝ) + 1)) (node (m k)).η (node (m k)).δ :=
        fun k ↦ by have h := (node (m k)).cond; rwa [hnode_idx (m k)] at h
      have hx_ten : ∀ k : ℕ, ∃ T : ℕ, ∀ n ≥ T, dist ((τ : CircleMap) (x n)) (x (n + 1)) <
          min (node (m (k + 1))).δ ((node (m k)).δ / 2) := fun k ↦ by
        obtain ⟨T, hT⟩ := Metric.tendsto_atTop.mp (isAsymptoticPseudoOrbit_iff.mp hx_lim) _
          (lt_min (hcond_k (k + 1)).delta_pos (half_pos (hcond_k k).delta_pos))
        exact ⟨T, fun n hn ↦ by simpa [Real.dist_eq, abs_of_nonneg dist_nonneg] using hT n hn⟩
      let N : ℕ → ℕ := Nat.rec 0 fun k nk ↦ max (nk + 2) (Classical.choose (hx_ten k) + 1)
      have hN_step : ∀ k, N k + 2 ≤ N (k + 1) := fun k ↦ le_max_left _ _
      have hN_mono : StrictMono N := strictMono_nat_of_lt_succ fun k ↦ by have := hN_step k; omega
      let Pseq : ℕ → MarkedCirclePartition := fun k ↦ (node (m k)).Q
      let θseq : ℕ → CircleMap := fun k ↦ ((node (m k)).θ : CircleMap)
      have hτseq : ∀ k, dist (τ : CircleMap) (θseq k) < (node (m k)).δ :=
        fun k ↦ (Metric.mem_ball.mp (hm_mem k)).trans (node (m k)).r_lt_delta
      have href : ∀ k, RefinesMarked (Pseq k) (Pseq (k + 1)) :=
        fun k ↦ (hcompat (hm_lt k) ⟨τ, hm_mem k, hm_mem (k + 1)⟩).2
      have hm_mesh : ∀ k, (Pseq (k + 1)).mesh < (node (m k)).δ / 2 := fun k ↦
        ((hcond_k (k + 1)).mesh_lt.trans_le (min_le_left _ _)).trans
          (Classical.choose_spec (hm_step (m k))).2.2
      have hx_t : ∀ k n, N k ≤ n → dist ((τ : CircleMap) (x n)) (x (n + 1)) < (node (m k)).δ :=
        fun k ↦ by cases k with
          | zero => exact fun n _ ↦ hx_po n
          | succ k => exact fun n hn ↦ (Classical.choose_spec (hx_ten k) n
              (((Nat.le_succ _).trans (le_max_right _ _)).trans hn)).trans_le (min_le_left _ _)
      have hx_sw : ∀ k n, N (k + 1) - 1 ≤ n →
          dist ((τ : CircleMap) (x n)) (x (n + 1)) < (node (m k)).δ / 2 := fun k n hn ↦
        (Classical.choose_spec (hx_ten k) n
          ((Nat.le_sub_of_add_le (le_max_right _ _)).trans hn)).trans_le (min_le_right _ _)
      obtain ⟨p, hp⟩ :=
        exists_sLimit_trace_point hcond_k hτseq href hm_mesh hN_step rfl hx_t hx_sw
      refine ⟨p, fun n ↦ (hp n).elim fun _ h ↦ h.elim fun _ h ↦ h.2.2.2.trans_le
          ((hone_div (hm_mono.monotone (Nat.zero_le _))).trans hε_m₀.le), ?_⟩
      rw [Metric.tendsto_atTop]; intro γ hγ; obtain ⟨K, hK⟩ := exists_nat_one_div_lt hγ
      refine ⟨N (K + 1), fun n hn ↦ ?_⟩
      obtain ⟨k, lvl, _, hk_hi, hlvl_ge, hdn⟩ := hp n
      have hk_ge : K + 1 ≤ k := Nat.lt_succ_iff.mp (hN_mono.lt_iff_lt.mp (hn.trans_lt hk_hi))
      have hε_le := hone_div ((by omega : K ≤ lvl).trans (hm_mono.id_le _))
      rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg]; exact hdn.trans (hε_le.trans_lt hK)
  have hPer : HasPeriodicShadowing ((τ : CircleMap) : UnitAddCircle → UnitAddCircle) := by
    rw [hasPeriodicShadowing_iff]; intro ε hε
    obtain ⟨m₀, _, hcond₀, hdist_m₀, hε_m₀⟩ := pick_node hε
    refine ⟨(node m₀).δ, hcond₀.delta_pos, fun N x hx ↦ ?_⟩
    obtain ⟨z, hz_p, hz_s⟩ :=
      exists_periodicPt_tracing_of_isPeriodicPseudoOrbit hcond₀ hdist_m₀ hx
    exact ⟨z, hz_p, fun n ↦ (hz_s n).trans hε_m₀⟩
  exact ⟨hSL, hPer, hasLimitShadowing_of_hasSLimitShadowing hSL,
    hasShadowingProperty_of_hasSLimitShadowing hSL⟩

/-- **Baire Tree Genericity Engine**: on any closed subset `S ⊆ CircleMap` without isolated points
having a dense sequence `g : ℕ → S` and satisfying `hpert`, there exists a dense $G_\delta$ subset
`A ⊆ S` whose maps satisfy s-limit, periodic, limit, and classical shadowing. -/
theorem isGeneric_sLimitShadowing_on_closed
    {S : Set CircleMap} (hS_closed : IsClosed S)
    {g : ℕ → S} (hg_dense : DenseRange g)
    (hno_iso : ∀ (f : S) (r : ℝ), 0 < r → ∃ f' : S, f' ≠ f ∧ dist f' f < r)
    (Inv : MarkedCirclePartition → Prop)
    (hpert : ∀ (m : ℕ) (ρ : ℝ), 0 < ρ → ∀ P_opt : Option MarkedCirclePartition,
      (∀ P₀, P_opt = some P₀ → Inv P₀) →
      ∃ (θ : CircleMap) (Q : MarkedCirclePartition) (η δ : ℝ),
        θ ∈ S ∧ dist θ (g m : CircleMap) < ρ ∧
        SatisfiesPerturbationConditions θ Q (1 / ((m : ℝ) + 1)) η δ ∧
        Inv Q ∧ ∀ P₀, P_opt = some P₀ → RefinesMarked P₀ Q) :
    ∃ A : Set S, IsGδ A ∧ Dense A ∧
      ∀ τ ∈ A,
        HasSLimitShadowing ((τ : CircleMap) : UnitAddCircle → UnitAddCircle) ∧
        HasPeriodicShadowing ((τ : CircleMap) : UnitAddCircle → UnitAddCircle) ∧
        HasLimitShadowing ((τ : CircleMap) : UnitAddCircle → UnitAddCircle) ∧
        HasShadowingProperty ((τ : CircleMap) : UnitAddCircle → UnitAddCircle) :=
  isGeneric_sLimitShadowing_on_closed_of_dense_tail hS_closed
    (dense_tail_of_dense_of_no_isolated hg_dense hno_iso) Inv hpert

end BaireTreeGenericity

end Papers.arxiv_2104_03999
