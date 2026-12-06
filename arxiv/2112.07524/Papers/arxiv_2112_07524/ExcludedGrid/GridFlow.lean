module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Loïc Magne, Christophe Paul, Abhijat
   Sharma, Dimitrios M. Thilikos, "Edge-trewidth: Algorithmic and combinatorial properties",
   arXiv:2112.07524, https://arxiv.org/abs/2112.07524. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/


public import Papers.arxiv_2112_07524.ExcludedGrid.GridTree

/-!
# Weighted Cluster Flows

Weighted lists of cluster walks with pair-capacity (`flowLoad`, `RespectsCap`),
vertex load (`flowVertexLoad`), scaling, reversal, and linearity.
-/

open scoped Finset

namespace Papers.arxiv_2112_07524.ExcludedGrid

open SimpleGraph

public section GridFlow

/-! ### Weighted cluster flows -/

/-- A weighted collection of cluster walks `List α` with real weights. -/
abbrev ClusterFlow (α : Type*) := List (List α × ℝ)

section ClusterFlow

variable {α : Type*}

/-- Total value (sum of weights) of a `ClusterFlow`. -/
@[expose]
def flowValue (F : ClusterFlow α) : ℝ :=
  (F.map Prod.snd).sum

@[simp]
theorem flowValue_nil : flowValue ([] : ClusterFlow α) = 0 := rfl

@[simp]
theorem flowValue_cons (e : List α × ℝ) (F : ClusterFlow α) :
    flowValue (e :: F) = e.2 + flowValue F := rfl

@[simp]
theorem flowValue_append (F₁ F₂ : ClusterFlow α) :
    flowValue (F₁ ++ F₂) = flowValue F₁ + flowValue F₂ := by
  simp [flowValue]

/-- Nonnegativity of all path weights in a `ClusterFlow`. -/
@[expose]
def IsNonnegFlow (F : ClusterFlow α) : Prop :=
  ∀ e ∈ F, 0 ≤ e.2

theorem isNonnegFlow_nil : IsNonnegFlow ([] : ClusterFlow α) := by
  intro _ h; cases h

theorem isNonnegFlow_append {F₁ F₂ : ClusterFlow α}
    (h1 : IsNonnegFlow F₁) (h2 : IsNonnegFlow F₂) : IsNonnegFlow (F₁ ++ F₂) := by
  intro e he
  rcases List.mem_append.mp he with h | h
  · exact h1 e h
  · exact h2 e h

theorem flowValue_nonneg {F : ClusterFlow α} (h : IsNonnegFlow F) : 0 ≤ flowValue F := by
  induction F with
  | nil => exact le_rfl
  | cons hd tl ih =>
      rw [flowValue_cons]
      exact add_nonneg (h hd (List.mem_cons_self ..))
        (ih fun e he ↦ h e (List.mem_cons_of_mem _ he))

/-- Scale all path weights in `F` by `c`. -/
@[expose]
def flowScale (c : ℝ) (F : ClusterFlow α) : ClusterFlow α :=
  F.map fun pw ↦ (pw.1, c * pw.2)

@[simp]
theorem flowScale_nil (c : ℝ) : flowScale c ([] : ClusterFlow α) = [] := rfl

@[simp]
theorem flowScale_cons (c : ℝ) (e : List α × ℝ) (F : ClusterFlow α) :
    flowScale c (e :: F) = (e.1, c * e.2) :: flowScale c F := rfl

theorem mem_flowScale {c : ℝ} {F : ClusterFlow α} {pw : List α × ℝ} :
    pw ∈ flowScale c F ↔ ∃ q ∈ F, pw = (q.1, c * q.2) := by
  simp [flowScale, eq_comm]

@[simp]
theorem flowValue_scale (c : ℝ) (F : ClusterFlow α) :
    flowValue (flowScale c F) = c * flowValue F := by
  induction F with
  | nil => simp [flowScale, flowValue]
  | cons hd tl ih =>
      simp only [flowScale, List.map_cons, flowValue_cons] at ih ⊢
      rw [ih, mul_add]

theorem isNonnegFlow_scale {c : ℝ} (hc : 0 ≤ c) {F : ClusterFlow α} (h : IsNonnegFlow F) :
    IsNonnegFlow (flowScale c F) := by
  intro e he
  obtain ⟨pw, hpw, rfl⟩ := List.mem_map.mp he
  exact mul_nonneg hc (h pw hpw)

/-- Reverse every walk in `F`, preserving weights. -/
@[expose]
def flowReverse (F : ClusterFlow α) : ClusterFlow α :=
  F.map fun pw ↦ (pw.1.reverse, pw.2)

theorem mem_flowReverse {F : ClusterFlow α} {pw : List α × ℝ} :
    pw ∈ flowReverse F ↔ ∃ q ∈ F, pw = (q.1.reverse, q.2) := by
  simp [flowReverse, eq_comm]

@[simp]
theorem flowValue_reverse (F : ClusterFlow α) :
    flowValue (flowReverse F) = flowValue F := by
  simp [flowValue, flowReverse, List.map_map, Function.comp_def]

theorem isNonnegFlow_reverse {F : ClusterFlow α} (h : IsNonnegFlow F) :
    IsNonnegFlow (flowReverse F) := by
  intro e he
  obtain ⟨pw, hpw, rfl⟩ := List.mem_map.mp he
  exact h pw hpw

/-- Append a vertex `z` to the end of every walk in `F`, preserving weights. -/
@[expose]
def flowExtend (F : ClusterFlow α) (z : α) : ClusterFlow α :=
  F.map fun pw ↦ (pw.1 ++ [z], pw.2)

@[simp]
theorem flowExtend_nil (z : α) : flowExtend ([] : ClusterFlow α) z = [] := rfl

@[simp]
theorem flowExtend_cons (e : List α × ℝ) (F : ClusterFlow α) (z : α) :
    flowExtend (e :: F) z = (e.1 ++ [z], e.2) :: flowExtend F z := rfl

theorem mem_flowExtend {F : ClusterFlow α} {z : α} {pw : List α × ℝ} :
    pw ∈ flowExtend F z ↔ ∃ q ∈ F, pw = (q.1 ++ [z], q.2) := by
  simp [flowExtend, eq_comm]

@[simp]
theorem flowValue_extend (F : ClusterFlow α) (z : α) :
    flowValue (flowExtend F z) = flowValue F := by
  simp [flowValue, flowExtend, List.map_map, Function.comp_def]

theorem isNonnegFlow_extend {F : ClusterFlow α} (h : IsNonnegFlow F) (z : α) :
    IsNonnegFlow (flowExtend F z) := by
  intro e he
  obtain ⟨pw, hpw, rfl⟩ := List.mem_map.mp he
  exact h pw hpw

/-- Number of times undirected edge `e` is traversed by a walk `p`. -/
@[expose]
def pathEdgeCount [DecidableEq α] (p : List α) (e : Sym2 α) : ℕ :=
  (BuildTree.pathEdges p).countP fun ab ↦ decide (s(ab.1, ab.2) = e)

theorem pathEdgeCount_def [DecidableEq α] (p : List α) (e : Sym2 α) :
    pathEdgeCount p e = (BuildTree.pathEdges p).countP fun ab ↦ decide (s(ab.1, ab.2) = e) := rfl

theorem pathEdgeCount_reverse [DecidableEq α] (p : List α) (e : Sym2 α) :
    pathEdgeCount p.reverse e = pathEdgeCount p e := by
  unfold pathEdgeCount
  rw [BuildTree.pathEdges_reverse, List.countP_map, List.countP_reverse]
  congr 1
  ext ⟨a, b⟩
  simp [Sym2.eq_swap]

theorem pathEdgeCount_append_singleton [DecidableEq α] {p : List α} {y z : α}
    (hp : p.getLast? = some y) (e : Sym2 α) :
    pathEdgeCount (p ++ [z]) e = pathEdgeCount p e + if s(y, z) = e then 1 else 0 := by
  unfold pathEdgeCount
  rw [BuildTree.pathEdges_append hp rfl, BuildTree.pathEdges_singleton,
    List.countP_append, List.countP_cons, List.countP_nil]
  split_ifs <;> simp_all

/-- Total flow load carried by undirected edge `e`. -/
@[expose]
def flowEdgeLoad [DecidableEq α] (F : ClusterFlow α) (e : Sym2 α) : ℝ :=
  (F.map fun pw ↦ (pathEdgeCount pw.1 e : ℝ) * pw.2).sum

@[simp]
theorem flowEdgeLoad_nil [DecidableEq α] (e : Sym2 α) :
    flowEdgeLoad ([] : ClusterFlow α) e = 0 := rfl

@[simp]
theorem flowEdgeLoad_cons [DecidableEq α] (p : List α × ℝ) (F : ClusterFlow α) (e : Sym2 α) :
    flowEdgeLoad (p :: F) e = (pathEdgeCount p.1 e : ℝ) * p.2 + flowEdgeLoad F e := rfl

@[simp]
theorem flowEdgeLoad_append [DecidableEq α] (F₁ F₂ : ClusterFlow α) (e : Sym2 α) :
    flowEdgeLoad (F₁ ++ F₂) e = flowEdgeLoad F₁ e + flowEdgeLoad F₂ e := by
  simp [flowEdgeLoad]

@[simp]
theorem flowEdgeLoad_scale [DecidableEq α] (c : ℝ) (F : ClusterFlow α) (e : Sym2 α) :
    flowEdgeLoad (flowScale c F) e = c * flowEdgeLoad F e := by
  induction F with
  | nil => simp [flowScale, flowEdgeLoad]
  | cons hd tl ih =>
      simp only [flowScale, List.map_cons, flowEdgeLoad, List.sum_cons] at ih ⊢
      rw [ih]; ring

@[simp]
theorem flowEdgeLoad_reverse [DecidableEq α] (F : ClusterFlow α) (e : Sym2 α) :
    flowEdgeLoad (flowReverse F) e = flowEdgeLoad F e := by
  induction F with
  | nil => rfl
  | cons hd tl ih =>
      simp only [flowReverse, List.map_cons, flowEdgeLoad, List.sum_cons,
        pathEdgeCount_reverse] at ih ⊢
      rw [ih]

theorem flowEdgeLoad_extend [DecidableEq α] {F : ClusterFlow α} {y z : α}
    (hlast : ∀ pw ∈ F, pw.1.getLast? = some y) (e : Sym2 α) :
    flowEdgeLoad (flowExtend F z) e =
      flowEdgeLoad F e + if s(y, z) = e then flowValue F else 0 := by
  induction F with
  | nil => simp [flowExtend, flowEdgeLoad, flowValue]
  | cons hd tl ih =>
      have hhd := hlast hd (List.mem_cons_self ..)
      have htl := ih fun pw hpw ↦ hlast pw (List.mem_cons_of_mem _ hpw)
      simp only [flowExtend, List.map_cons, flowEdgeLoad, List.sum_cons, flowValue_cons] at htl ⊢
      rw [pathEdgeCount_append_singleton hhd, htl]
      split_ifs <;> push_cast <;> ring

theorem flowEdgeLoad_nonneg [DecidableEq α] {F : ClusterFlow α}
    (h : IsNonnegFlow F) (e : Sym2 α) : 0 ≤ flowEdgeLoad F e := by
  induction F with
  | nil => exact le_rfl
  | cons hd tl ih =>
      simp only [flowEdgeLoad, List.map_cons, List.sum_cons]
      exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) (h hd (List.mem_cons_self ..)))
        (ih fun pw hpw ↦ h pw (List.mem_cons_of_mem _ hpw))

/-- Capacity constraint: every undirected edge load is at most `cap e`. -/
@[expose]
def RespectsCap [DecidableEq α] (cap : Sym2 α → ℝ) (F : ClusterFlow α) : Prop :=
  ∀ e : Sym2 α, flowEdgeLoad F e ≤ cap e

/-- Total weight of walks in `F` that visit vertex `x`. -/
@[expose]
def flowVertexLoad [DecidableEq α] (F : ClusterFlow α) (x : α) : ℝ :=
  (F.map fun pw ↦ if x ∈ pw.1 then pw.2 else 0).sum

@[simp]
theorem flowVertexLoad_nil [DecidableEq α] (x : α) :
    flowVertexLoad ([] : ClusterFlow α) x = 0 := rfl

@[simp]
theorem flowVertexLoad_append [DecidableEq α] (F₁ F₂ : ClusterFlow α) (x : α) :
    flowVertexLoad (F₁ ++ F₂) x = flowVertexLoad F₁ x + flowVertexLoad F₂ x := by
  simp [flowVertexLoad]

@[simp]
theorem flowVertexLoad_scale [DecidableEq α] (c : ℝ) (F : ClusterFlow α) (x : α) :
    flowVertexLoad (flowScale c F) x = c * flowVertexLoad F x := by
  induction F with
  | nil => simp [flowScale, flowVertexLoad]
  | cons hd tl ih =>
      simp only [flowScale, List.map_cons, flowVertexLoad, List.sum_cons] at ih ⊢
      rw [ih]
      split_ifs <;> ring

@[simp]
theorem flowVertexLoad_reverse [DecidableEq α] (F : ClusterFlow α) (x : α) :
    flowVertexLoad (flowReverse F) x = flowVertexLoad F x := by
  induction F with
  | nil => rfl
  | cons hd tl ih =>
      simp only [flowReverse, List.map_cons, flowVertexLoad, List.sum_cons,
        List.mem_reverse] at ih ⊢
      rw [ih]

theorem flowVertexLoad_nonneg [DecidableEq α] {F : ClusterFlow α}
    (h : IsNonnegFlow F) (x : α) : 0 ≤ flowVertexLoad F x := by
  induction F with
  | nil => exact le_rfl
  | cons hd tl ih =>
      simp only [flowVertexLoad, List.map_cons, List.sum_cons]
      refine add_nonneg ?_ (ih fun pw hpw ↦ h pw (List.mem_cons_of_mem _ hpw))
      split_ifs
      · exact h hd (List.mem_cons_self ..)
      · exact le_rfl

theorem flowVertexLoad_le_flowValue [DecidableEq α] {F : ClusterFlow α}
    (h : IsNonnegFlow F) (x : α) : flowVertexLoad F x ≤ flowValue F := by
  induction F with
  | nil => exact le_rfl
  | cons hd tl ih =>
      simp only [flowVertexLoad, flowValue_cons, List.map_cons, List.sum_cons]
      refine add_le_add ?_ (ih fun pw hpw ↦ h pw (List.mem_cons_of_mem _ hpw))
      split_ifs
      · exact le_rfl
      · exact h hd (List.mem_cons_self ..)

/-- **Flow-Cut Inequality**: if every walk in a nonnegative flow `F` starts in `S`, ends outside
`S`, and has all crossing edges contained in `cutE`, then
`flowValue F ≤ ∑ e ∈ cutE, flowEdgeLoad F e`. -/
theorem flowValue_le_sum_flowEdgeLoad_cut [DecidableEq α] {F : ClusterFlow α}
    {S : Finset α} {cutE : Finset (Sym2 α)}
    (hnn : IsNonnegFlow F)
    (hcross : ∀ pw ∈ F, ∃ a ∈ S, ∃ b, b ∉ S ∧
      pw.1.head? = some a ∧ pw.1.getLast? = some b)
    (hmemE : ∀ pw ∈ F, ∀ e ∈ BuildTree.pathEdges pw.1,
      e.1 ∈ S → e.2 ∉ S → s(e.1, e.2) ∈ cutE) :
    flowValue F ≤ ∑ e ∈ cutE, flowEdgeLoad F e := by
  induction F with
  | nil =>
      simp [flowValue, flowEdgeLoad]
  | cons hd tl ih =>
      have hhd_nn : 0 ≤ hd.2 := hnn hd (List.mem_cons_self ..)
      obtain ⟨a, haS, b, hbS, hhead, hlast⟩ := hcross hd (List.mem_cons_self ..)
      obtain ⟨e₀, he₀, h1, h2⟩ := BuildTree.exists_crossing_pathEdges hhead hlast haS hbS
      have he₀_mem : s(e₀.1, e₀.2) ∈ cutE :=
        hmemE hd (List.mem_cons_self ..) e₀ he₀ h1 h2
      have hcnt_pos : 1 ≤ pathEdgeCount hd.1 s(e₀.1, e₀.2) := by
        unfold pathEdgeCount
        exact List.countP_pos_iff.mpr ⟨e₀, he₀, by simp⟩
      have hhd_le : hd.2 ≤ ∑ e ∈ cutE, (pathEdgeCount hd.1 e : ℝ) * hd.2 := by
        have h1le : hd.2 ≤ (pathEdgeCount hd.1 s(e₀.1, e₀.2) : ℝ) * hd.2 := by
          have : (1 : ℝ) ≤ (pathEdgeCount hd.1 s(e₀.1, e₀.2) : ℝ) := by
            exact_mod_cast hcnt_pos
          nlinarith
        exact h1le.trans (Finset.single_le_sum
          (f := fun e ↦ (pathEdgeCount hd.1 e : ℝ) * hd.2)
          (fun e _ ↦ mul_nonneg (Nat.cast_nonneg _) hhd_nn) he₀_mem)
      have htl := ih (fun pw hpw ↦ hnn pw (List.mem_cons_of_mem _ hpw))
        (fun pw hpw ↦ hcross pw (List.mem_cons_of_mem _ hpw))
        (fun pw hpw ↦ hmemE pw (List.mem_cons_of_mem _ hpw))
      simp only [flowValue_cons, flowEdgeLoad, List.map_cons, List.sum_cons,
        Finset.sum_add_distrib] at htl ⊢
      exact add_le_add hhd_le htl

/-- **Capacity Flow-Cut Bound**: under `RespectsCap cap F`,
`flowValue F ≤ ∑ e ∈ cutE, cap e`. -/
theorem flowValue_le_sum_cap_cut [DecidableEq α] {F : ClusterFlow α}
    {S : Finset α} {cutE : Finset (Sym2 α)} {cap : Sym2 α → ℝ}
    (hnn : IsNonnegFlow F) (hcap : RespectsCap cap F)
    (hcross : ∀ pw ∈ F, ∃ a ∈ S, ∃ b, b ∉ S ∧
      pw.1.head? = some a ∧ pw.1.getLast? = some b)
    (hmemE : ∀ pw ∈ F, ∀ e ∈ BuildTree.pathEdges pw.1,
      e.1 ∈ S → e.2 ∉ S → s(e.1, e.2) ∈ cutE) :
    flowValue F ≤ ∑ e ∈ cutE, cap e :=
  (flowValue_le_sum_flowEdgeLoad_cut hnn hcross hmemE).trans
    (Finset.sum_le_sum fun e _ ↦ hcap e)

end ClusterFlow

end GridFlow

end Papers.arxiv_2112_07524.ExcludedGrid
