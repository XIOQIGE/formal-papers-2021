module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eun-Kyung Cho, Ilkyoo Choi, Hyemin Kwon,
   Boram Park, "Tight bound for independent domination of cubic graphs without $4$-cycles",
   arXiv:2112.11720, https://arxiv.org/abs/2112.11720, DOI: https://doi.org/10.1002/jgt.22968.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_11720.TwoThreeStructure

/-!
# Cycle Decomposition, Common-Neighbor Restrictions, and Discharging Contradiction

Formalizes the cycle sets $X, Y, Y_1, Y_2, X^*, Y^*, U = N[X \cup Y]$ around a `GoodCycle`,
Claims 2.5, 2.6, and 2.7, and
the discharging contradiction (`IsMinimalCounterexample.false_of_no_deg_one`) from Section 2
(lines 587–719) of Cho, Choi, Kwon, and Park (`arXiv:2112.11720`), using only
standard Lean axioms. All declarations live in `namespace Papers.arxiv_2112_11720`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2112_11720

open SimpleGraph

/-! ### 1. Local Arithmetic, Partition, and Neighborhood Helpers -/

section LocalHelpers

variable {V : Type*}

private lemma sum_insert_le [DecidableEq V] (a : V) (s : Finset V) (f : V → ℕ) :
    ∑ u ∈ insert a s, f u ≤ f a + ∑ u ∈ s, f u := by by_cases h : a ∈ s <;> simp [h]
private lemma sum_pair_le [DecidableEq V] (a b : V) (f : V → ℕ) :
    ∑ u ∈ ({a, b} : Finset V), f u ≤ f a + f b := by
  have := sum_insert_le a {b} f; rwa [Finset.sum_singleton] at this
private lemma sum_triple_le [DecidableEq V] (a b c : V) (f : V → ℕ) :
    ∑ u ∈ ({a, b, c} : Finset V), f u ≤ f a + f b + f c := by
  have := sum_insert_le a {b, c} f; have := sum_pair_le b c f; omega

variable {G : SimpleGraph V} [G.LocallyFinite]

private lemma zmod_natCast_ne_zero {k a : ℕ} (ha0 : 0 < a) (hak : a < k) : (a : ZMod k) ≠ 0 :=
  fun h ↦ by have : NeZero k := ⟨by omega⟩
             have := congrArg ZMod.val h; rw [ZMod.val_zero, ZMod.val_natCast_of_lt hak] at this
             omega
private lemma neighborFinset_eq_pair' [DecidableEq V] {v a b : V} (hd : G.degree v = 2)
    (hab : a ≠ b) (ha : G.Adj v a) (hb : G.Adj v b) : G.neighborFinset v = {a, b} :=
  (Finset.eq_of_subset_of_card_le (fun z hz ↦ by
      rcases (by simpa using hz : z = a ∨ z = b) with rfl | rfl <;>
        exact (mem_neighborFinset ..).mpr ‹_›)
    (by rw [card_neighborFinset_eq_degree, hd, Finset.card_pair hab])).symm
private lemma neighborFinset_eq_triple' [DecidableEq V] {v a b c : V} (hd : G.degree v = 3)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (ha : G.Adj v a) (hb : G.Adj v b)
    (hc : G.Adj v c) : G.neighborFinset v = {a, b, c} :=
  (Finset.eq_of_subset_of_card_le (fun z hz ↦ by
      rcases (by simpa using hz : z = a ∨ z = b ∨ z = c) with rfl | rfl | rfl <;>
        exact (mem_neighborFinset ..).mpr ‹_›)
    (by rw [card_neighborFinset_eq_degree, hd, Finset.card_insert_of_notMem (by simp [hab, hac]),
      Finset.card_pair hbc])).symm
private lemma degreeNeighborCount_eq_zero_of_forall {k : ℕ} {v : V}
    (h : ∀ w, G.Adj v w → G.degree w ≠ k) : degreeNeighborCount G k v = 0 := by
  rw [degreeNeighborCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  exact fun x hx ↦ let ⟨ha, hd⟩ := (mem_degreeNeighborFinset G k v x).mp hx; h x ha hd
private lemma unique_deg_neighbor_of_card_one {k : ℕ} {v u₁ u₂ : V}
    (hc : degreeNeighborCount G k v = 1) (h1 : G.Adj v u₁) (hd1 : G.degree u₁ = k)
    (h2 : G.Adj v u₂) (hd2 : G.degree u₂ = k) : u₁ = u₂ :=
  Finset.card_le_one.mp (le_of_eq (degreeNeighborCount_def G k v ▸ hc)) u₁
    ((mem_degreeNeighborFinset G k v u₁).mpr ⟨h1, hd1⟩) u₂
    ((mem_degreeNeighborFinset G k v u₂).mpr ⟨h2, hd2⟩)
private lemma exists_other_neighbor_of_deg_two {v u : V} (hd : G.degree v = 2) (hvu : G.Adj v u) :
    ∃ w : V, w ≠ u ∧ G.Adj v w ∧ ∀ z : V, G.Adj v z → z = u ∨ z = w := by classical
  obtain ⟨w, hw⟩ := Finset.card_eq_one.mp (show ((G.neighborFinset v).erase u).card = 1 by
    rw [Finset.card_erase_of_mem ((mem_neighborFinset G v u).mpr hvu),
      card_neighborFinset_eq_degree, hd])
  have hwm := Finset.mem_erase.mp (hw ▸ Finset.mem_singleton_self w)
  exact ⟨w, hwm.1, (mem_neighborFinset G v w).mp hwm.2, fun z hvz ↦ by_cases (Or.inl ·)
    fun h ↦ .inr (Finset.mem_singleton.mp
      (hw ▸ Finset.mem_erase.mpr ⟨h, (mem_neighborFinset G v z).mpr hvz⟩))⟩
private lemma setWeight_eq_mul_card (S : Finset V) (c : ℕ) (h : ∀ u ∈ S, vertexWeight G u = c) :
    setWeight G S = c * S.card := by
  rw [setWeight_def, Finset.sum_congr rfl h, Finset.sum_const, smul_eq_mul, mul_comm]
private lemma card_sdiff_le_sub_one [DecidableEq V] (U : Finset V) (k : ℕ) {u x : V} (hxU : x ∈ U)
    (hux : G.Adj u x) (hdx : G.degree x = k) :
    (degreeNeighborFinset G k u \ U).card ≤ degreeNeighborCount G k u - 1 := by
  have hc := Finset.card_le_card (show degreeNeighborFinset G k u \ U ⊆
      (degreeNeighborFinset G k u).erase x from fun _ hw ↦
    let ⟨h1, h2⟩ := Finset.mem_sdiff.mp hw; Finset.mem_erase.mpr ⟨(h2 <| · ▸ hxU), h1⟩)
  rwa [Finset.card_erase_of_mem ((mem_degreeNeighborFinset G k u x).mpr ⟨hux, hdx⟩),
    ← degreeNeighborCount_def] at hc

variable [Fintype V]

private lemma vert_add_ne (C : GoodCycle G) (i : ZMod C.k) {a b : ℕ} (ha : a < C.k) (hb : b < C.k)
    (hab : a ≠ b) : C.vert (i + (a : ZMod C.k)) ≠ C.vert (i + (b : ZMod C.k)) := fun h ↦ by
  have heq := C.injective h
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · exact zmod_natCast_ne_zero (k := C.k) (a := b - a) (by omega) (by omega)
      (by rw [Nat.cast_sub (by omega)]; linear_combination -heq)
  · exact zmod_natCast_ne_zero (k := C.k) (a := a - b) (by omega) (by omega)
      (by rw [Nat.cast_sub (by omega)]; linear_combination heq)
private lemma zmod_add_ne_sub_one (C : GoodCycle G) (i : ZMod C.k) : i + 1 ≠ i - 1 := fun h ↦
  zmod_natCast_ne_zero (k := C.k) (by omega) (by have := C.hk; omega)
    (show ((2 : ℕ) : ZMod C.k) = 0 by push_cast; linear_combination h)
private lemma setA_disjoint_setB {i j : ℕ} {v : V} (hA : v ∈ setA G i) (hB : v ∈ setB G j) :
    False := by rw [mem_setA] at hA; rw [mem_setB] at hB; omega
private lemma setA_ne_of_ne {i j : ℕ} {v : V} (hij : i ≠ j) (hi : v ∈ setA G i)
    (hj : v ∈ setA G j) : False := by rw [mem_setA] at hi hj; omega
private lemma setB_ne_of_ne {i j : ℕ} {v : V} (hij : i ≠ j) (hi : v ∈ setB G i)
    (hj : v ∈ setB G j) : False := by rw [mem_setB] at hi hj; omega
private lemma neighborFinset_vert_B1 [DecidableEq V] {C : GoodCycle G} {r : ZMod C.k}
    (hr : C.vert r ∈ setB G 1) : G.neighborFinset (C.vert r) = {C.vert (r - 1), C.vert (r + 1)} :=
  neighborFinset_eq_pair' ((mem_setB G 1 _).mp hr).1
    (C.vert_ne_of_ne (zmod_add_ne_sub_one C r).symm) (C.adj_pred r) (C.adj_succ r)
private lemma neighborFinset_vert_A2_B0 [DecidableEq V] {C : GoodCycle G} {r : ZMod C.k} {y : V}
    (hr : C.vert r ∈ setA G 2) (hy : y ∈ setB G 0) (hry : G.Adj (C.vert r) y) :
    G.neighborFinset (C.vert r) = {C.vert (r - 1), C.vert (r + 1), y} :=
  let hne : ∀ s, C.vert s ≠ y := fun s h ↦ (C.mem_A2_or_B1 s).elim
    (fun hA ↦ setA_disjoint_setB hA (h ▸ hy)) (fun hB ↦ setB_ne_of_ne (by omega) (h ▸ hy) hB)
  neighborFinset_eq_triple' ((mem_setA G 2 _).mp hr).1
    (C.vert_ne_of_ne (zmod_add_ne_sub_one C r).symm) (hne _) (hne _)
    (C.adj_pred r) (C.adj_succ r) hry
private lemma unique_setB_zero_neighbor_of_mem_setA_two (hG : IsMinimalCounterexample G)
    (hno1 : ∀ v : V, G.degree v ≠ 1) {v y₁ y₂ : V} (hv : v ∈ setA G 2) (hy₁ : y₁ ∈ setB G 0)
    (hy₂ : y₂ ∈ setB G 0) (h1 : G.Adj v y₁) (h2 : G.Adj v y₂) : y₁ = y₂ := by
  obtain ⟨u₃, u₁, u₂, _, _, _, _, hd3, _, _, hall, hcases⟩ := hG.neighbors_of_mem_setA_two hno1 hv
  have h12 : ∀ {y}, y ∈ setB G 0 → G.Adj v y → y = u₁ ∨ y = u₂ := fun hy hvy ↦ by
    have := (mem_setB G 0 _).mp hy
    rcases hall _ hvy with rfl | rfl | rfl <;> [omega; exact .inl rfl; exact .inr rfl]
  have h01 : ∀ {z}, z ∈ setB G 0 → z ∈ setB G 1 → False := fun a b ↦ setB_ne_of_ne (by omega) a b
  rcases hcases with ⟨_, h1B, h2B⟩ | ⟨_, h1B, h2B⟩ | ⟨_, ⟨_, h2B⟩ | ⟨h1B, _⟩⟩ <;>
    rcases h12 hy₁ h1 with rfl | rfl <;> try exact absurd ‹_ ∈ setB G 1› (h01 hy₁)
  · rcases h12 hy₂ h2 with rfl | rfl <;> [rfl; exact absurd h2B (h01 hy₂)]
  · rcases h12 hy₂ h2 with rfl | rfl <;> [exact absurd h1B (h01 hy₂); rfl]
private lemma degreeNeighborCount_three_eq (hG : IsMinimalCounterexample G)
    (hno1 : ∀ v : V, G.degree v ≠ 1) (v : V) :
    degreeNeighborCount G 3 v = G.degree v - degreeNeighborCount G 2 v := by
  have := sum_degreeNeighborCount_eq_degree hG.isSubcubic v
  have := degreeNeighborCount_eq_zero_of_forall (G := G) (k := 1) (v := v) fun w _ ↦ hno1 w; omega
private lemma unique_deg_two_neighbor_of_mem_setA_one {v u₁ u₂ : V} (hv : v ∈ setA G 1)
    (h1 : G.Adj v u₁) (hd1 : G.degree u₁ = 2) (h2 : G.Adj v u₂) (hd2 : G.degree u₂ = 2) :
    u₁ = u₂ := unique_deg_neighbor_of_card_one ((mem_setA G 1 v).mp hv).2 h1 hd1 h2 hd2
private lemma unique_deg_three_neighbor_of_mem_setA_two (hG : IsMinimalCounterexample G)
    (hno1 : ∀ v : V, G.degree v ≠ 1) {v u₁ u₂ : V} (hv : v ∈ setA G 2) (h1 : G.Adj v u₁)
    (hd1 : G.degree u₁ = 3) (h2 : G.Adj v u₂) (hd2 : G.degree u₂ = 3) : u₁ = u₂ :=
  unique_deg_neighbor_of_card_one
    (by have := (mem_setA G 2 v).mp hv; have := degreeNeighborCount_three_eq hG hno1 v; omega)
    h1 hd1 h2 hd2
private lemma deg_three_of_adj_setB_zero (hG : IsMinimalCounterexample G)
    (hno1 : ∀ v : V, G.degree v ≠ 1) {y u : V} (hy : y ∈ setB G 0) (hyu : G.Adj y u) :
    G.degree u = 3 := (hG.degree_eq_two_or_three_of_no_deg_one hno1 u).resolve_left fun h2 ↦ by
  have := (mem_setB G 0 y).mp hy
  have : 0 < degreeNeighborCount G 2 y := degreeNeighborCount_def G 2 y ▸
    Finset.card_pos.mpr ⟨u, (mem_degreeNeighborFinset G 2 y u).mpr ⟨hyu, h2⟩⟩; omega
private lemma eq_of_common_setB_zero_path (hG : IsMinimalCounterexample G)
    (hno1 : ∀ v : V, G.degree v ≠ 1) {a b y b₁ b₂ c : V} (ha : a ∈ setA G 2) (hb : b ∈ setA G 2)
    (hab : a ≠ b) (hy : y ∈ setB G 0) (hya : G.Adj y a) (hyb : G.Adj y b) (hb₁ : b₁ ∈ setB G 1)
    (hb₂ : b₂ ∈ setB G 1) (hc : c ∈ setA G 2) (h1 : G.Adj a b₁) (h2 : G.Adj b₁ b₂)
    (h3 : G.Adj b₂ c) : b = c := by
  obtain ⟨u₁, hu₁, u₂, hu₂, ha1, h12, h2b⟩ :=
    hG.five_cycle_of_common_setB_zero_neighbor hno1 ha hb hab hy hya hyb
  obtain ⟨⟨_, _, hU1⟩, _⟩ :=
    hG.mem_setA_two_of_adj_setA_two_with_setB_zero hno1 ha ⟨y, hy, hya.symm⟩
  obtain rfl : u₁ = b₁ := (hU1 _ ⟨hu₁, ha1⟩).trans (hU1 _ ⟨hb₁, h1⟩).symm
  obtain ⟨⟨_, _, hU2⟩, _⟩ := hG.exists_unique_setB_one_neighbor hno1 hb₁
  obtain rfl : u₂ = b₂ := (hU2 _ ⟨hu₂, h12⟩).trans (hU2 _ ⟨hb₂, h2⟩).symm
  obtain ⟨_, ⟨_, _, hU3⟩⟩ := hG.exists_unique_setB_one_neighbor hno1 hb₂
  exact (hU3 _ ⟨((mem_setA G 2 b).mp hb).1, h2b⟩).trans
    (hU3 _ ⟨((mem_setA G 2 c).mp hc).1, h3⟩).symm
private lemma setWeight_closedNeighborFinset_of_mem (hG : IsMinimalCounterexample G)
    [DecidableEq V] (hno1 : ∀ v : V, G.degree v ≠ 1) {v : V} :
    (v ∈ setB G 1 → setWeight G (G.closedNeighborFinset v) = 17) ∧
    (v ∈ setA G 1 → setWeight G (G.closedNeighborFinset v) = 21) ∧
    (v ∈ setA G 2 → setWeight G (G.closedNeighborFinset v) = 22) := by
  have h1 := degreeNeighborCount_eq_zero_of_forall (G := G) (k := 1) (v := v) fun w _ ↦ hno1 w
  have := degreeNeighborCount_three_eq hG hno1 v
  have hsw := setWeight_closedNeighborFinset_eq hG.isSubcubic v
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩ <;>
    [have h' := (mem_setB G 1 v).mp h; have h' := (mem_setA G 1 v).mp h;
     have h' := (mem_setA G 2 v).mp h] <;>
    [rw [h1, h'.2, vertexWeight_of_degree_two h'.1] at hsw;
     rw [h1, h'.2, vertexWeight_of_degree_three h'.1] at hsw;
     rw [h1, h'.2, vertexWeight_of_degree_three h'.1] at hsw] <;> omega
omit [Fintype V] in
private lemma sum_cutNeighborCount_symm (A B : Finset V) :
    ∑ u ∈ A, cutNeighborCount G B u = ∑ v ∈ B, cutNeighborCount G A v := by classical
  simp_rw [show ∀ (S : Finset V) (u : V), cutNeighborCount G S u =
      ∑ w ∈ S, if G.Adj u w then 1 else 0 from fun S u ↦ by
    rw [cutNeighborCount_def, Finset.sum_boole, Nat.cast_id]; congr 1; ext w; simp [and_comm]]
  exact Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ by rw [G.adj_comm])

end LocalHelpers

/-! ### 2. Cycle Sets $X, Y, Y_1, Y_2, X^*, Y^*, U$ and Structural Lemmas -/

section CycleSets

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [G.LocallyFinite]

/-- The vertex set $V(C)$ of a `GoodCycle`. -/
noncomputable def cycleVerts (C : GoodCycle G) : Finset V :=
  by have := C.neZero_k; classical exact Finset.univ.image C.vert
@[simp] lemma mem_cycleVerts (C : GoodCycle G) (v : V) :
    v ∈ cycleVerts C ↔ ∃ i : ZMod C.k, C.vert i = v :=
  by have := C.neZero_k; classical simp [cycleVerts]
/-- Indices $i$ with $x_i, x_{i+1} \in B_1$ and $x_{i-1} \in A_2$. -/
noncomputable def cycleXIdx (C : GoodCycle G) : Finset (ZMod C.k) := by
  have := C.neZero_k; classical
  exact Finset.univ.filter fun i ↦
    C.vert i ∈ setB G 1 ∧ C.vert (i - 1) ∈ setA G 2 ∧ C.vert (i + 1) ∈ setB G 1
@[simp] lemma mem_cycleXIdx (C : GoodCycle G) (i : ZMod C.k) : i ∈ cycleXIdx C ↔
    C.vert i ∈ setB G 1 ∧ C.vert (i - 1) ∈ setA G 2 ∧ C.vert (i + 1) ∈ setB G 1 :=
  by have := C.neZero_k; classical simp [cycleXIdx]
/-- The set $X = \{x_i \in B_1 \mid x_{i-1} \in A_2,\; x_{i+1} \in B_1\}$. -/
noncomputable def cycleX (C : GoodCycle G) : Finset V :=
  by classical exact (cycleXIdx C).image C.vert
@[simp] lemma mem_cycleX (C : GoodCycle G) (v : V) :
    v ∈ cycleX C ↔ ∃ i ∈ cycleXIdx C, C.vert i = v := by classical simp [cycleX]
/-- Indices $i \in \mathbb{Z}/k\mathbb{Z}$ with $x_i, x_{i+1} \in A_2$. -/
noncomputable def cycleYIdx (C : GoodCycle G) : Finset (ZMod C.k) := by
  have := C.neZero_k; classical
  exact Finset.univ.filter fun i ↦ C.vert i ∈ setA G 2 ∧ C.vert (i + 1) ∈ setA G 2
@[simp] lemma mem_cycleYIdx (C : GoodCycle G) (i : ZMod C.k) :
    i ∈ cycleYIdx C ↔ C.vert i ∈ setA G 2 ∧ C.vert (i + 1) ∈ setA G 2 :=
  by have := C.neZero_k; classical simp [cycleYIdx]
/-- The set $Y$ of $B_0$-neighbors $y_i$ of $x_i$ for $i$ with $x_i, x_{i+1} \in A_2$. -/
noncomputable def cycleY (C : GoodCycle G) : Finset V := by
  classical exact Finset.univ.filter fun y ↦ y ∈ setB G 0 ∧ ∃ i ∈ cycleYIdx C, G.Adj (C.vert i) y
@[simp] lemma mem_cycleY (C : GoodCycle G) (y : V) :
    y ∈ cycleY C ↔ y ∈ setB G 0 ∧ ∃ i ∈ cycleYIdx C, G.Adj (C.vert i) y :=
  by classical simp [cycleY]
/-- The subset $Y_1 \subseteq Y$ of vertices with exactly one $A_2$-neighbor. -/
noncomputable def cycleY1 (C : GoodCycle G) : Finset V := by
  classical exact (cycleY C).filter fun y ↦ (G.neighborFinset y ∩ setA G 2).card = 1
lemma mem_cycleY1 [DecidableEq V] (C : GoodCycle G) (y : V) :
    y ∈ cycleY1 C ↔ y ∈ cycleY C ∧ (G.neighborFinset y ∩ setA G 2).card = 1 := by
  classical simp only [cycleY1, Finset.mem_filter]; congr!
/-- The subset $Y_2 \subseteq Y$ of vertices with exactly two $A_2$-neighbors. -/
noncomputable def cycleY2 (C : GoodCycle G) : Finset V := by
  classical exact (cycleY C).filter fun y ↦ (G.neighborFinset y ∩ setA G 2).card = 2
lemma mem_cycleY2 [DecidableEq V] (C : GoodCycle G) (y : V) :
    y ∈ cycleY2 C ↔ y ∈ cycleY C ∧ (G.neighborFinset y ∩ setA G 2).card = 2 := by
  classical simp only [cycleY2, Finset.mem_filter]; congr!
/-- The boundary set $X^* = \{x_{i-1} \mid x_i \in X\} \setminus N(Y)$. -/
noncomputable def cycleXStar (C : GoodCycle G) : Finset V := by
  classical exact ((cycleXIdx C).image fun i ↦ C.vert (i - 1)).filter fun v ↦
    ∀ y ∈ cycleY C, ¬ G.Adj v y
@[simp] lemma mem_cycleXStar (C : GoodCycle G) (v : V) : v ∈ cycleXStar C ↔
    (∃ i ∈ cycleXIdx C, C.vert (i - 1) = v) ∧ ∀ y ∈ cycleY C, ¬ G.Adj v y :=
  by classical simp [cycleXStar]
/-- The boundary set $Y^*$ of $A_1$-neighbors of vertices in $Y_1$. -/
noncomputable def cycleYStar (C : GoodCycle G) : Finset V := by
  classical exact Finset.univ.filter fun z ↦ z ∈ setA G 1 ∧ ∃ y ∈ cycleY1 C, G.Adj y z
@[simp] lemma mem_cycleYStar (C : GoodCycle G) (z : V) :
    z ∈ cycleYStar C ↔ z ∈ setA G 1 ∧ ∃ y ∈ cycleY1 C, G.Adj y z := by classical simp [cycleYStar]
/-- The closed neighborhood $U = N[X \cup Y]$ of the independent set $X \cup Y$. -/
noncomputable def cycleU (C : GoodCycle G) : Finset V := by
  classical exact G.finsetClosedNeighborFinset (cycleX C ∪ cycleY C)
@[simp] lemma mem_cycleU (C : GoodCycle G) (v : V) : v ∈ cycleU C ↔
    (v ∈ cycleX C ∨ v ∈ cycleY C) ∨ ∃ s, (s ∈ cycleX C ∨ s ∈ cycleY C) ∧ G.Adj s v :=
  by classical simp [cycleU, G.mem_finsetClosedNeighborFinset]
private lemma mem_setB0_of_Y1 {C : GoodCycle G} {y : V} (hy : y ∈ cycleY1 C) : y ∈ setB G 0 :=
  by classical exact ((mem_cycleY C y).mp ((mem_cycleY1 C y).mp hy).1).1

/-- Every `GoodCycle` has nonempty set $X$. -/
theorem cycleX_nonempty (C : GoodCycle G) : (cycleX C).Nonempty := by
  have from_B1 : ∀ r : ZMod C.k, C.vert r ∈ setB G 1 → (cycleX C).Nonempty := fun r hr ↦
    (C.B1_neighbor_pattern r hr).elim
      (fun ⟨hm1, _⟩ ↦ ⟨C.vert (r - 1), (mem_cycleX C _).mpr ⟨r - 1, (mem_cycleXIdx C _).mpr ⟨hm1,
        (C.B1_neighbor_pattern (r - 1) hm1).elim
          (fun ⟨_, h⟩ ↦ absurd (by convert h using 2; ring) (setA_disjoint_setB · hr))
          And.left, by convert hr using 2; ring⟩, rfl⟩⟩)
      (fun ⟨hm1, hp1⟩ ↦ ⟨C.vert r, (mem_cycleX C _).mpr ⟨r, (mem_cycleXIdx C _).mpr
        ⟨hr, hm1, hp1⟩, rfl⟩⟩)
  exact (C.mem_A2_or_B1 0).elim (fun h0A ↦ (C.mem_A2_or_B1 1).elim
    (fun h1A ↦ from_B1 (0 - 1) ((C.mem_A2_or_B1 (0 - 1)).resolve_left fun hm1A ↦
      C.not_both_A2_neighbors 0 h0A ⟨hm1A, by simpa using h1A⟩)) (from_B1 1)) (from_B1 0)
/-- $X$ and $Y$ are disjoint. -/
theorem disjoint_cycleX_cycleY (C : GoodCycle G) : Disjoint (cycleX C) (cycleY C) :=
  Finset.disjoint_left.mpr fun v hvX hvY ↦ let ⟨i, hi, heq⟩ := (mem_cycleX C v).mp hvX
    setB_ne_of_ne (by omega) ((mem_cycleY C v).mp hvY).1 (heq ▸ ((mem_cycleXIdx C i).mp hi).1)
/-- $X \cup Y$ is an independent set in $G$. -/
theorem isIndepSet_cycleX_union_cycleY [DecidableEq V] (hG : IsMinimalCounterexample G)
    (hno1 : ∀ v : V, G.degree v ≠ 1) (C : GoodCycle G) :
    G.IsIndepSet ((cycleX C ∪ cycleY C : Finset V) : Set V) := by
  intro u hu v hv huv hadj; simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe] at hu hv
  have hXY : ∀ {a b}, a ∈ cycleX C → b ∈ cycleY C → ¬ G.Adj a b := fun ha hb hab ↦ by
    obtain ⟨i, hi, rfl⟩ := (mem_cycleX C _).mp ha
    have := ((mem_setB G 1 _).mp ((mem_cycleXIdx C i).mp hi).1).1
    have := deg_three_of_adj_setB_zero hG hno1 ((mem_cycleY C _).mp hb).1 hab.symm; omega
  rcases hu with huX | huY <;> rcases hv with hvX | hvY
  · obtain ⟨i, hi, rfl⟩ := (mem_cycleX C u).mp huX; obtain ⟨j, hj, rfl⟩ := (mem_cycleX C v).mp hvX
    have hi' := (mem_cycleXIdx C i).mp hi; have hj' := (mem_cycleXIdx C j).mp hj
    obtain ⟨⟨_, _, huniq⟩, _⟩ := hG.exists_unique_setB_one_neighbor hno1 hi'.1
    have hj_idx : j = i + 1 := C.injective
      ((huniq _ ⟨hj'.1, hadj⟩).trans (huniq _ ⟨hi'.2.2, C.adj_succ i⟩).symm)
    exact setA_disjoint_setB (by convert hj'.2.1 using 2; rw [hj_idx]; ring) hi'.1
  · exact hXY huX hvY hadj
  · exact hXY hvX huY hadj.symm
  · exact isIndepSet_setB_zero G ((mem_cycleY C u).mp huY).1 ((mem_cycleY C v).mp hvY).1 huv hadj
private lemma mem_cycleXIdx_sub_two_of_mem_cycleYIdx {C : GoodCycle G} {i : ZMod C.k}
    (hi : i ∈ cycleYIdx C) : i - 2 ∈ cycleXIdx C :=
  let hp := C.pred_B1_of_adj_A2 ((mem_cycleYIdx C i).mp hi).1 ((mem_cycleYIdx C i).mp hi).2
  (mem_cycleXIdx C _).mpr ⟨hp.2.1, by convert hp.2.2.1 using 2; ring, by convert hp.1 using 2; ring⟩
private lemma other_neighbor_eq_sub_three_of_mem_cycleYIdx (hG : IsMinimalCounterexample G)
    (hno1 : ∀ v : V, G.degree v ≠ 1) {C : GoodCycle G} {i : ZMod C.k} {y w : V}
    (hi : i ∈ cycleYIdx C) (hy : y ∈ setB G 0) (hiy : G.Adj (C.vert i) y)
    (hwA2 : w ∈ setA G 2) (hwne : w ≠ C.vert i) (hyw : G.Adj y w) : w = C.vert (i - 3) := by
  have hi' := (mem_cycleYIdx C i).mp hi; have hp := C.pred_B1_of_adj_A2 hi'.1 hi'.2
  exact eq_of_common_setB_zero_path hG hno1 hi'.1 hwA2 hwne.symm hy hiy.symm hyw hp.1 hp.2.1
    hp.2.2.1 (C.adj_pred i) (by convert C.adj_pred (i - 1) using 2; ring)
    (by convert C.adj_pred (i - 2) using 2; ring)
private lemma cycleY_neighbor_dichotomy (hG : IsMinimalCounterexample G)
    (hno1 : ∀ v : V, G.degree v ≠ 1) {C : GoodCycle G} {y : V} (hy : y ∈ cycleY C) :
    ∃ i ∈ cycleYIdx C, G.Adj (C.vert i) y ∧
      ((y ∈ cycleY1 C ∧ ∃ z ∈ setA G 1, G.Adj y z ∧
          ∀ w : V, G.Adj y w → w = C.vert i ∨ w = z) ∨
       (y ∈ cycleY2 C ∧ G.Adj y (C.vert (i - 3)) ∧
          ∀ w : V, G.Adj y w → w = C.vert i ∨ w = C.vert (i - 3))) := by classical
  obtain ⟨hyB0, i, hi, hiy⟩ := (mem_cycleY C y).mp hy
  have hi' := (mem_cycleYIdx C i).mp hi; have hy' := (mem_setB G 0 y).mp hyB0
  obtain ⟨w, hwi, hyw, hall⟩ := exists_other_neighbor_of_deg_two hy'.1 hiy.symm
  have hdw3 := deg_three_of_adj_setB_zero hG hno1 hyB0 hyw
  have hnw := neighborFinset_eq_pair' hy'.1 hwi.symm hiy.symm hyw
  have ht2w : 1 ≤ degreeNeighborCount G 2 w := degreeNeighborCount_def G 2 w ▸
    Finset.card_pos.mpr ⟨y, (mem_degreeNeighborFinset G 2 w y).mpr ⟨hyw.symm, hy'.1⟩⟩
  have hwA12 : w ∈ setA G 1 ∨ w ∈ setA G 2 := by
    rcases hG.mem_partition_AB hno1 w with h | h | h | h | h <;> first
      | exact Or.inl h | exact Or.inr h | (rw [mem_setA] at h; omega) | (rw [mem_setB] at h; omega)
  refine ⟨i, hi, hiy, hwA12.elim (fun hwA1 ↦ Or.inl ⟨(mem_cycleY1 C y).mpr ⟨hy, by
    rw [show G.neighborFinset y ∩ setA G 2 = {C.vert i} by
      ext u; simp only [Finset.mem_inter, hnw, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun ⟨h, h2⟩ ↦ h.resolve_right fun h' ↦ setA_ne_of_ne (by omega) hwA1 (h' ▸ h2),
        fun h ↦ ⟨Or.inl h, h ▸ hi'.1⟩⟩, Finset.card_singleton]⟩, w, hwA1, hyw, hall⟩) fun hwA2 ↦ ?_⟩
  obtain rfl := other_neighbor_eq_sub_three_of_mem_cycleYIdx hG hno1 hi hyB0 hiy hwA2 hwi hyw
  exact Or.inr ⟨(mem_cycleY2 C y).mpr ⟨hy, by
    rw [show G.neighborFinset y ∩ setA G 2 = {C.vert i, C.vert (i - 3)} by
      ext u; simp only [Finset.mem_inter, hnw, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨And.left, fun h ↦ ⟨h, h.elim (· ▸ hi'.1) (· ▸ hwA2)⟩⟩,
      Finset.card_pair hwi.symm]⟩, hyw, hall⟩
/-- $Y$ is the disjoint union $Y_1 \cup Y_2$. -/
theorem cycleY_eq_union [DecidableEq V] (hG : IsMinimalCounterexample G)
    (hno1 : ∀ v : V, G.degree v ≠ 1) (C : GoodCycle G) :
    cycleY C = cycleY1 C ∪ cycleY2 C ∧ Disjoint (cycleY1 C) (cycleY2 C) := by classical
  exact ⟨Finset.ext fun y ↦ ⟨fun hy ↦ Finset.mem_union.mpr
    (let ⟨_, _, _, h⟩ := cycleY_neighbor_dichotomy hG hno1 hy; h.imp And.left And.left),
    fun hy ↦ (Finset.mem_union.mp hy).elim
      (fun h ↦ ((mem_cycleY1 C y).mp h).1) (fun h ↦ ((mem_cycleY2 C y).mp h).1)⟩,
    Finset.disjoint_left.mpr fun y h1 h2 ↦ by
      have := ((mem_cycleY1 C y).mp h1).2; have := ((mem_cycleY2 C y).mp h2).2; omega⟩
private lemma card_cycleY_eq_card_cycleYIdx (hG : IsMinimalCounterexample G)
    (hno1 : ∀ v : V, G.degree v ≠ 1) (C : GoodCycle G) :
    (cycleY C).card = (cycleYIdx C).card := by classical
  have hex : ∀ i ∈ cycleYIdx C, ∃ y ∈ cycleY C, G.Adj (C.vert i) y := fun i hi ↦
    let ⟨y, hyB0, hiy⟩ := C.adj_A2_has_B0 i ((mem_cycleYIdx C i).mp hi).1
      ((mem_cycleYIdx C i).mp hi).2
    ⟨y, (mem_cycleY C y).mpr ⟨hyB0, i, hi, hiy⟩, hiy⟩
  exact (Finset.card_bij (fun i hi ↦ Classical.choose (hex i hi))
    (fun i hi ↦ (Classical.choose_spec (hex i hi)).1)
    (fun i₁ hi₁ i₂ hi₂ heq ↦ by
      by_contra hij; have hs1 := Classical.choose_spec (hex i₁ hi₁)
      have h2 := C.injective (other_neighbor_eq_sub_three_of_mem_cycleYIdx hG hno1 hi₁
        ((mem_cycleY C _).mp hs1.1).1 hs1.2 ((mem_cycleYIdx C i₂).mp hi₂).1
        (C.vert_ne_of_ne (Ne.symm hij)) (heq ▸ (Classical.choose_spec (hex i₂ hi₂)).2).symm)
      exact setA_disjoint_setB (by convert ((mem_cycleYIdx C i₂).mp hi₂).2 using 2; rw [h2]; ring)
        (C.pred_B1_of_adj_A2 ((mem_cycleYIdx C i₁).mp hi₁).1 ((mem_cycleYIdx C i₁).mp hi₁).2).2.1)
    (fun y hy ↦ let ⟨hyB0, i, hi, hiy⟩ := (mem_cycleY C y).mp hy
      let hs := Classical.choose_spec (hex i hi)
      ⟨i, hi, unique_setB_zero_neighbor_of_mem_setA_two hG hno1 ((mem_cycleYIdx C i).mp hi).1
        ((mem_cycleY C _).mp hs.1).1 hyB0 hs.2 hiy⟩)).symm
/-- $|X^*| + |Y_2| = |X|$. -/
theorem card_cycleXStar (hG : IsMinimalCounterexample G) (hno1 : ∀ v : V, G.degree v ≠ 1)
    (C : GoodCycle G) : (cycleXStar C).card + (cycleY2 C).card = (cycleX C).card := by classical
  let Xpred : Finset V := (cycleXIdx C).image fun r ↦ C.vert (r - 1)
  have hsplit := Finset.card_filter_add_card_filter_not (s := Xpred)
    (p := fun v ↦ ∀ y ∈ cycleY C, ¬ G.Adj v y)
  have hex : ∀ y ∈ cycleY2 C, ∃ v ∈ Xpred.filter (fun v ↦ ¬ ∀ y ∈ cycleY C, ¬ G.Adj v y),
      G.Adj y v := fun y hy2 ↦ by
    obtain ⟨i, hi, _, ⟨h1, _⟩ | ⟨_, hy3, _⟩⟩ :=
      cycleY_neighbor_dichotomy hG hno1 ((mem_cycleY2 C y).mp hy2).1
    · exact absurd hy2 (Finset.disjoint_left.mp (cycleY_eq_union hG hno1 C).2 h1)
    · exact ⟨C.vert (i - 3), Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
        ⟨i - 2, mem_cycleXIdx_sub_two_of_mem_cycleYIdx hi, by congr 1; ring⟩,
        fun hall ↦ hall y ((mem_cycleY2 C y).mp hy2).1 hy3.symm⟩, hy3⟩
  have hcomp : (Xpred.filter fun v ↦ ¬ ∀ y ∈ cycleY C, ¬ G.Adj v y).card = (cycleY2 C).card := by
    refine (Finset.card_bij (fun y hy ↦ Classical.choose (hex y hy))
      (fun y hy ↦ (Classical.choose_spec (hex y hy)).1) (fun y₁ hy₁ y₂ hy₂ heq ↦ ?_)
      (fun v hv ↦ ?_)).symm
    · have hs1 := Classical.choose_spec (hex y₁ hy₁); have hs2 := Classical.choose_spec (hex y₂ hy₂)
      obtain ⟨r, hr, hreq⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hs1.1).1
      exact unique_setB_zero_neighbor_of_mem_setA_two hG hno1
        (hreq ▸ ((mem_cycleXIdx C r).mp hr).2.1)
        ((mem_cycleY C y₁).mp ((mem_cycleY2 C y₁).mp hy₁).1).1
        ((mem_cycleY C y₂).mp ((mem_cycleY2 C y₂).mp hy₂).1).1 hs1.2.symm (heq ▸ hs2.2).symm
    · obtain ⟨hvX, hvex⟩ := Finset.mem_filter.mp hv; push Not at hvex
      obtain ⟨y, hy, hvy⟩ := hvex; obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hvX
      obtain ⟨i, hi, _, ⟨_, z, hzA1, _, hall⟩ | ⟨h2, _, hall⟩⟩ :=
        cycleY_neighbor_dichotomy hG hno1 hy
      · exact (hall _ hvy.symm).elim (fun h ↦ absurd ((eq_add_of_sub_eq (C.injective h)) ▸
          ((mem_cycleXIdx C r).mp hr).1) (setA_disjoint_setB ((mem_cycleYIdx C i).mp hi).2))
          fun h ↦ absurd (h ▸ hzA1) (setA_ne_of_ne (by omega) ((mem_cycleXIdx C r).mp hr).2.1)
      · have hs := Classical.choose_spec (hex y h2)
        have hnoti : ∀ w ∈ Xpred, w ≠ C.vert i := fun w hw heq ↦
          let ⟨r', hr', hreq⟩ := Finset.mem_image.mp hw
          setA_disjoint_setB ((mem_cycleYIdx C i).mp hi).2
            ((eq_add_of_sub_eq (C.injective (hreq.trans heq))) ▸ ((mem_cycleXIdx C r').mp hr').1)
        exact ⟨y, h2, ((hall _ hs.2).resolve_left (hnoti _ (Finset.mem_filter.mp hs.1).1)).trans
          ((hall _ hvy.symm).resolve_left (hnoti _ hvX)).symm⟩
  rwa [show Xpred.filter (fun v ↦ ∀ y ∈ cycleY C, ¬ G.Adj v y) = cycleXStar C from rfl, hcomp,
    show Xpred.card = (cycleX C).card by rw [Finset.card_image_of_injective _
      (fun _ _ h ↦ sub_left_inj.mp (C.injective h)), cycleX,
      Finset.card_image_of_injective _ C.injective]] at hsplit
/-- $|Y^*| = |Y_1|$. -/
theorem card_cycleYStar (hG : IsMinimalCounterexample G) (hno1 : ∀ v : V, G.degree v ≠ 1)
    (C : GoodCycle G) : (cycleYStar C).card = (cycleY1 C).card := by classical
  have hex : ∀ y ∈ cycleY1 C, ∃ z ∈ cycleYStar C, G.Adj y z := fun y hy1 ↦ by
    obtain ⟨_, _, _, ⟨_, z, hzA1, hyz, _⟩ | ⟨h2, _⟩⟩ :=
      cycleY_neighbor_dichotomy hG hno1 ((mem_cycleY1 C y).mp hy1).1
    · exact ⟨z, (mem_cycleYStar C z).mpr ⟨hzA1, y, hy1, hyz⟩, hyz⟩
    · exact absurd h2 (Finset.disjoint_left.mp (cycleY_eq_union hG hno1 C).2 hy1)
  refine (Finset.card_bij (fun y hy ↦ Classical.choose (hex y hy))
    (fun y hy ↦ (Classical.choose_spec (hex y hy)).1) (fun y₁ hy₁ y₂ hy₂ heq ↦ ?_)
    (fun z hz ↦ ?_)).symm
  · have hs1 := Classical.choose_spec (hex y₁ hy₁); have hs2 := Classical.choose_spec (hex y₂ hy₂)
    exact unique_deg_two_neighbor_of_mem_setA_one ((mem_cycleYStar C _).mp hs1.1).1 hs1.2.symm
      ((mem_setB G 0 y₁).mp (mem_setB0_of_Y1 hy₁)).1 (heq ▸ hs2.2).symm
      ((mem_setB G 0 y₂).mp (mem_setB0_of_Y1 hy₂)).1
  · obtain ⟨hzA1, y, hy1, hyz⟩ := (mem_cycleYStar C z).mp hz
    have hs := Classical.choose_spec (hex y hy1)
    obtain ⟨i, hi, _, ⟨_, _, _, _, hall⟩ | ⟨h2, _⟩⟩ :=
      cycleY_neighbor_dichotomy hG hno1 ((mem_cycleY1 C y).mp hy1).1
    · have hne : ∀ w ∈ setA G 1, w ≠ C.vert i := fun w hw heq ↦
        setA_ne_of_ne (by omega) hw (heq ▸ ((mem_cycleYIdx C i).mp hi).1)
      exact ⟨y, hy1, ((hall _ hs.2).resolve_left (hne _ ((mem_cycleYStar C _).mp hs.1).1)).trans
        ((hall _ hyz).resolve_left (hne _ hzA1)).symm⟩
    · exact absurd h2 (Finset.disjoint_left.mp (cycleY_eq_union hG hno1 C).2 hy1)
/-- Every vertex of $C$ lies in $U = N[X \cup Y]$. -/
theorem cycleVerts_subset_cycleU (C : GoodCycle G) : cycleVerts C ⊆ cycleU C := by
  intro v hv; obtain ⟨i, rfl⟩ := (mem_cycleVerts C v).mp hv; rw [mem_cycleU]
  rcases C.mem_A2_or_B1 i with hiA | hiB
  · rcases C.mem_A2_or_B1 (i + 1) with hpA | hpB
    · obtain ⟨y, hyB0, hiy⟩ := C.adj_A2_has_B0 i hiA hpA
      exact .inr ⟨y, .inr ((mem_cycleY C y).mpr ⟨hyB0, i, (mem_cycleYIdx C i).mpr ⟨hiA, hpA⟩, hiy⟩),
        hiy.symm⟩
    · exact .inr ⟨C.vert (i + 1), .inl ((mem_cycleX C _).mpr ⟨i + 1, (mem_cycleXIdx C _).mpr
        ⟨hpB, by convert hiA using 2; ring, (C.B1_neighbor_pattern (i + 1) hpB).elim
          (fun ⟨h, _⟩ ↦ absurd (by convert h using 2; ring) (setA_disjoint_setB hiA))
          And.right⟩, rfl⟩), (C.adj_succ i).symm⟩
  · rcases C.B1_neighbor_pattern i hiB with ⟨hmB, _⟩ | ⟨hmA, hpB⟩
    · exact .inr ⟨C.vert (i - 1), .inl ((mem_cycleX C _).mpr ⟨i - 1, (mem_cycleXIdx C _).mpr
        ⟨hmB, (C.B1_neighbor_pattern (i - 1) hmB).elim (fun ⟨_, h⟩ ↦ absurd
          (by convert h using 2; ring) (setA_disjoint_setB · hiB)) And.left,
          by convert hiB using 2; ring⟩, rfl⟩), (C.adj_pred i).symm⟩
    · exact .inl (.inl ((mem_cycleX C _).mpr ⟨i, (mem_cycleXIdx C i).mpr ⟨hiB, hmA, hpB⟩, rfl⟩))
/-- Exact weight formula $w_G(U) = 17|X| + 16|Y_1| + 11|Y_2|$. -/
theorem setWeight_cycleU (hG : IsMinimalCounterexample G) (hno1 : ∀ v : V, G.degree v ≠ 1)
    (C : GoodCycle G) : setWeight G (cycleU C) =
      17 * (cycleX C).card + 16 * (cycleY1 C).card + 11 * (cycleY2 C).card := by classical
  let A : Finset V := (cycleXIdx C).biUnion fun r ↦ G.closedNeighborFinset (C.vert r)
  let B : Finset V := (cycleYIdx C).image C.vert
  have hA_tr : ∀ r ∈ cycleXIdx C, G.closedNeighborFinset (C.vert r) =
      {C.vert r, C.vert (r - 1), C.vert (r + 1)} := fun r hr ↦ by
    rw [closedNeighborFinset_def, neighborFinset_vert_B1 ((mem_cycleXIdx C r).mp hr).1]
  have hA_disj : ((cycleXIdx C : Finset (ZMod C.k)) : Set (ZMod C.k)).PairwiseDisjoint
      fun r ↦ G.closedNeighborFinset (C.vert r) := fun r₁ hr₁ r₂ hr₂ hne ↦ by
    rw [Function.onFun, hA_tr r₁ hr₁, hA_tr r₂ hr₂, Finset.disjoint_left]; intro u hu1 hu2
    have h1 := (mem_cycleXIdx C r₁).mp hr₁; have h2 := (mem_cycleXIdx C r₂).mp hr₂
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu1 hu2
    rcases hu1 with rfl | rfl | rfl <;> rcases hu2 with e | e | e <;> first
      | exact hne (C.injective e) | exact hne (sub_left_inj.mp (C.injective e))
      | exact hne (add_right_cancel (C.injective e))
      | exact setA_disjoint_setB h2.2.1 (e.symm ▸ h1.1)
      | exact setA_disjoint_setB h1.2.1 (e ▸ h2.1) | exact setA_disjoint_setB h1.2.1 (e ▸ h2.2.2)
      | exact setA_disjoint_setB h2.2.1 (e.symm ▸ h1.2.2)
      | exact setA_disjoint_setB (eq_sub_of_add_eq (C.injective e).symm ▸ h1.2.1) h2.1
      | exact setA_disjoint_setB (eq_sub_of_add_eq (C.injective e) ▸ h2.2.1) h1.1
  have hU_eq : cycleU C = A ∪ B ∪ cycleY C ∪ cycleYStar C := by
    ext u; simp only [Finset.mem_union, A, Finset.mem_biUnion, G.mem_closedNeighborFinset]
    refine ⟨fun hu ↦ ?_, fun hu ↦ ?_⟩
    · rcases (mem_cycleU C u).mp hu with (hX | hY) | ⟨s, hsX | hsY, hsu⟩
      · obtain ⟨r, hr, rfl⟩ := (mem_cycleX C u).mp hX; exact .inl (.inl (.inl ⟨r, hr, .inl rfl⟩))
      · exact .inl (.inr hY)
      · obtain ⟨r, hr, rfl⟩ := (mem_cycleX C s).mp hsX; exact .inl (.inl (.inl ⟨r, hr, .inr hsu⟩))
      · obtain ⟨i, hi, _, ⟨h1, z, hzA1, _, hall⟩ | ⟨_, _, hall⟩⟩ :=
          cycleY_neighbor_dichotomy hG hno1 hsY
        · exact (hall u hsu).elim (fun h ↦ .inl (.inl (.inr (Finset.mem_image.mpr
            ⟨i, hi, h.symm⟩)))) fun h ↦ .inr ((mem_cycleYStar C u).mpr ⟨h ▸ hzA1, s, h1, hsu⟩)
        · exact (hall u hsu).elim (fun h ↦ .inl (.inl (.inr (Finset.mem_image.mpr
            ⟨i, hi, h.symm⟩)))) fun h ↦ .inl (.inl (.inl ⟨i - 2,
              mem_cycleXIdx_sub_two_of_mem_cycleYIdx hi,
              .inr (h ▸ by convert C.adj_pred (i - 2) using 2; ring)⟩))
    · rcases hu with (((⟨r, hr, rfl | h⟩ | huB) | huY) | huYS)
      · exact (mem_cycleU C _).mpr (.inl (.inl ((mem_cycleX C _).mpr ⟨r, hr, rfl⟩)))
      · exact (mem_cycleU C u).mpr (.inr ⟨C.vert r, .inl ((mem_cycleX C _).mpr ⟨r, hr, rfl⟩), h⟩)
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp huB
        obtain ⟨y, hyB0, hiy⟩ := C.adj_A2_has_B0 i ((mem_cycleYIdx C i).mp hi).1
          ((mem_cycleYIdx C i).mp hi).2
        exact (mem_cycleU C _).mpr
          (.inr ⟨y, .inr ((mem_cycleY C y).mpr ⟨hyB0, i, hi, hiy⟩), hiy.symm⟩)
      · exact (mem_cycleU C u).mpr (.inl (.inr huY))
      · obtain ⟨_, y, hy1, hyu⟩ := (mem_cycleYStar C u).mp huYS
        exact (mem_cycleU C u).mpr (.inr ⟨y, .inr ((mem_cycleY1 C y).mp hy1).1, hyu⟩)
  have hAB_mem : ∀ u ∈ A ∪ B, u ∈ setA G 2 ∨ u ∈ setB G 1 := fun u hu ↦
    (Finset.mem_union.mp hu).elim (fun huA ↦ by
      obtain ⟨r, hr, hur⟩ := Finset.mem_biUnion.mp huA; have hr' := (mem_cycleXIdx C r).mp hr
      rw [hA_tr r hr] at hur; simp only [Finset.mem_insert, Finset.mem_singleton] at hur
      rcases hur with rfl | rfl | rfl <;>
        [exact .inr hr'.1; exact .inl hr'.2.1; exact .inr hr'.2.2])
      fun huB ↦ let ⟨i, hi, e⟩ := Finset.mem_image.mp huB; .inl (e ▸ ((mem_cycleYIdx C i).mp hi).1)
  have hAB : Disjoint A B := Finset.disjoint_left.mpr fun u huA huB ↦ by
    obtain ⟨r, hr, hur⟩ := Finset.mem_biUnion.mp huA; obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp huB
    have hr' := (mem_cycleXIdx C r).mp hr; have hi' := (mem_cycleYIdx C i).mp hi
    rw [hA_tr r hr] at hur; simp only [Finset.mem_insert, Finset.mem_singleton] at hur
    rcases hur with h | h | h <;> [exact setA_disjoint_setB hi'.1 (h ▸ hr'.1);
      exact setA_disjoint_setB hi'.2 ((eq_add_of_sub_eq (C.injective h.symm)) ▸ hr'.1);
      exact setA_disjoint_setB hi'.1 (h ▸ hr'.2.2)]
  have hAB_Y : Disjoint (A ∪ B) (cycleY C) := Finset.disjoint_left.mpr fun u huAB huY ↦
    (hAB_mem u huAB).elim (setA_disjoint_setB · ((mem_cycleY C u).mp huY).1)
      (setB_ne_of_ne (by omega) ((mem_cycleY C u).mp huY).1)
  have hABY_YS : Disjoint (A ∪ B ∪ cycleY C) (cycleYStar C) :=
    Finset.disjoint_left.mpr fun u hu huYS ↦ (Finset.mem_union.mp hu).elim
      (fun huAB ↦ (hAB_mem u huAB).elim (setA_ne_of_ne (by omega) ((mem_cycleYStar C u).mp huYS).1)
        (setA_disjoint_setB ((mem_cycleYStar C u).mp huYS).1))
      (fun huY ↦ setA_disjoint_setB ((mem_cycleYStar C u).mp huYS).1 ((mem_cycleY C u).mp huY).1)
  obtain ⟨hYeq, hYdisj⟩ := cycleY_eq_union hG hno1 C
  rw [hU_eq, setWeight_union_of_disjoint G hABY_YS, setWeight_union_of_disjoint G hAB_Y,
    setWeight_union_of_disjoint G hAB,
    show setWeight G A = 17 * (cycleX C).card by
      rw [setWeight_def, Finset.sum_biUnion hA_disj, Finset.sum_congr (g := fun _ ↦ 17) rfl
          fun r hr ↦ setWeight_def G _ ▸
            (setWeight_closedNeighborFinset_of_mem hG hno1).1 ((mem_cycleXIdx C r).mp hr).1,
        Finset.sum_const, smul_eq_mul, mul_comm, cycleX,
        Finset.card_image_of_injective _ C.injective],
    setWeight_eq_mul_card B 5 fun u hu ↦ let ⟨i, hi, e⟩ := Finset.mem_image.mp hu
      vertexWeight_of_degree_three (e ▸ ((mem_setA G 2 _).mp ((mem_cycleYIdx C i).mp hi).1).1),
    Finset.card_image_of_injective _ C.injective, ← card_cycleY_eq_card_cycleYIdx hG hno1 C,
    setWeight_eq_mul_card (cycleY C) 6 fun u hu ↦
      vertexWeight_of_degree_two ((mem_setB G 0 u).mp ((mem_cycleY C u).mp hu).1).1,
    setWeight_eq_mul_card (cycleYStar C) 5 fun u hu ↦
      vertexWeight_of_degree_three ((mem_setA G 1 u).mp ((mem_cycleYStar C u).mp hu).1).1,
    card_cycleYStar hG hno1 C, hYeq, Finset.card_union_of_disjoint hYdisj]; omega
/-- $X^*$ and $Y^*$ are disjoint ($X^* \subseteq A_2$ and $Y^* \subseteq A_1$). -/
theorem disjoint_cycleXStar_cycleYStar (C : GoodCycle G) :
    Disjoint (cycleXStar C) (cycleYStar C) := Finset.disjoint_left.mpr fun u huX huY ↦
  let ⟨⟨r, hr, e⟩, _⟩ := (mem_cycleXStar C u).mp huX
  setA_ne_of_ne (by omega) ((mem_cycleYStar C _).mp huY).1 (e ▸ ((mem_cycleXIdx C r).mp hr).2.1)
/-- $X^* \subseteq U$. -/
lemma cycleXStar_subset_cycleU (C : GoodCycle G) : cycleXStar C ⊆ cycleU C := fun u hu ↦
  let ⟨⟨r, _, heq⟩, _⟩ := (mem_cycleXStar C u).mp hu
  cycleVerts_subset_cycleU C ((mem_cycleVerts C _).mpr ⟨r - 1, heq⟩)
/-- $Y^* \subseteq U$. -/
lemma cycleYStar_subset_cycleU (C : GoodCycle G) : cycleYStar C ⊆ cycleU C := fun z hz ↦ by
  classical
  obtain ⟨_, y, hy1, hyz⟩ := (mem_cycleYStar C z).mp hz
  exact (mem_cycleU C z).mpr (.inr ⟨y, .inr ((mem_cycleY1 C y).mp hy1).1, hyz⟩)
/-- Every cut edge leaving $U$ is incident to a vertex in $X^* \cup Y^*$. -/
theorem mem_cycleXStar_or_cycleYStar_of_adj_compl (hG : IsMinimalCounterexample G)
    (hno1 : ∀ v : V, G.degree v ≠ 1) (C : GoodCycle G) {u v : V}
    (hu : u ∈ cycleU C) (hv : v ∉ cycleU C) (huv : G.Adj u v) :
    u ∈ cycleXStar C ∨ u ∈ cycleYStar C := by classical
  have hcycle_Y : ∀ (k : ZMod C.k) (y : V), C.vert k ∈ setA G 2 → y ∈ cycleY C →
      G.Adj (C.vert k) y → G.Adj (C.vert k) v → False := fun k y hkA2 hy hky hkv ↦ by
    have hvm := (mem_neighborFinset G _ v).mpr hkv
    rw [neighborFinset_vert_A2_B0 hkA2 ((mem_cycleY C y).mp hy).1 hky] at hvm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hvm
    rcases hvm with rfl | rfl | rfl <;> first
      | exact hv (cycleVerts_subset_cycleU C ((mem_cycleVerts C _).mpr ⟨_, rfl⟩))
      | exact hv ((mem_cycleU C v).mpr (.inl (.inr hy)))
  rcases (mem_cycleU C u).mp hu with hXY | ⟨s, hsX | hsY, hsu⟩
  · exact absurd ((mem_cycleU C v).mpr (.inr ⟨u, hXY, huv⟩)) hv
  · obtain ⟨r, hr, rfl⟩ := (mem_cycleX C s).mp hsX; have hr' := (mem_cycleXIdx C r).mp hr
    have hum := (mem_neighborFinset G _ u).mpr hsu
    rw [neighborFinset_vert_B1 hr'.1, Finset.mem_insert, Finset.mem_singleton] at hum
    rcases hum with rfl | rfl
    · exact .inl ((mem_cycleXStar C _).mpr
        ⟨⟨r, hr, rfl⟩, fun y hy hadjy ↦ hcycle_Y (r - 1) y hr'.2.1 hy hadjy huv⟩)
    · have hvm := (mem_neighborFinset G _ v).mpr huv
      rw [neighborFinset_vert_B1 hr'.2.2, Finset.mem_insert, Finset.mem_singleton] at hvm
      rcases hvm with rfl | rfl <;>
        exact absurd (cycleVerts_subset_cycleU C ((mem_cycleVerts C _).mpr ⟨_, rfl⟩)) hv
  · obtain ⟨i, hi, his, ⟨h1, z, hzA1, _, hall⟩ | ⟨_, _, hall⟩⟩ :=
      cycleY_neighbor_dichotomy hG hno1 hsY
    · exact (hall u hsu).elim (fun h ↦ absurd (hcycle_Y i s ((mem_cycleYIdx C i).mp hi).1 hsY
        his (h ▸ huv)) id) fun h ↦ .inr ((mem_cycleYStar C u).mpr ⟨h ▸ hzA1, s, h1, hsu⟩)
    · rcases hall u hsu with rfl | rfl <;>
        [exact absurd (hcycle_Y i s ((mem_cycleYIdx C i).mp hi).1 hsY his huv) id;
         exact absurd (hcycle_Y (i - 3) s (C.pred_B1_of_adj_A2 ((mem_cycleYIdx C i).mp hi).1
           ((mem_cycleYIdx C i).mp hi).2).2.2.1 hsY hsu.symm huv) id]
/-- Every $X^*$-vertex is incident to at most one edge of $\partial(U)$. -/
theorem cutNeighborCount_compl_le_one_of_mem_cycleXStar [DecidableEq V] (C : GoodCycle G) {u : V}
    (hu : u ∈ cycleXStar C) : cutNeighborCount G (cycleU C)ᶜ u ≤ 1 := by classical
  obtain ⟨⟨r, hr, rfl⟩, _⟩ := (mem_cycleXStar C u).mp hu; rw [cutNeighborCount_def]
  have hc := Finset.card_le_card (show G.neighborFinset (C.vert (r - 1)) ∩ (cycleU C)ᶜ ⊆
      ((G.neighborFinset (C.vert (r - 1))).erase (C.vert r)).erase (C.vert (r - 1 - 1)) by
    intro w hw; simp only [Finset.mem_inter, mem_neighborFinset, Finset.mem_compl] at hw
    exact Finset.mem_erase.mpr ⟨(hw.2 <| · ▸ cycleVerts_subset_cycleU C
      ((mem_cycleVerts C _).mpr ⟨_, rfl⟩)), Finset.mem_erase.mpr ⟨(hw.2 <| · ▸
        cycleVerts_subset_cycleU C ((mem_cycleVerts C _).mpr ⟨_, rfl⟩)),
      (mem_neighborFinset ..).mpr hw.1⟩⟩)
  rwa [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨C.vert_ne_of_ne fun h ↦
      zmod_add_ne_sub_one C (r - 1) (by convert h.symm using 1; ring),
      (mem_neighborFinset ..).mpr (C.adj_pred (r - 1))⟩),
    Finset.card_erase_of_mem ((mem_neighborFinset ..).mpr (C.adj_pred r).symm),
    card_neighborFinset_eq_degree, ((mem_setA G 2 _).mp ((mem_cycleXIdx C r).mp hr).2.1).1] at hc
/-- Every $Y^*$-vertex is incident to at most two edges of $\partial(U)$. -/
theorem cutNeighborCount_compl_le_two_of_mem_cycleYStar [DecidableEq V] (C : GoodCycle G) {u : V}
    (hu : u ∈ cycleYStar C) : cutNeighborCount G (cycleU C)ᶜ u ≤ 2 := by classical
  obtain ⟨huA1, y, hy1, hyu⟩ := (mem_cycleYStar C u).mp hu; rw [cutNeighborCount_def]
  have hc := Finset.card_le_card (show G.neighborFinset u ∩ (cycleU C)ᶜ ⊆
      (G.neighborFinset u).erase y by
    intro w hw; simp only [Finset.mem_inter, mem_neighborFinset, Finset.mem_compl] at hw
    exact Finset.mem_erase.mpr ⟨(hw.2 <| · ▸ (mem_cycleU C y).mpr
      (.inl (.inr ((mem_cycleY1 C y).mp hy1).1))), (mem_neighborFinset ..).mpr hw.1⟩)
  rwa [Finset.card_erase_of_mem ((mem_neighborFinset ..).mpr hyu.symm),
    card_neighborFinset_eq_degree, ((mem_setA G 1 u).mp huA1).1] at hc
/-- Key Lemma inequality (`\eqref{eq:C}`): $3|X^*| + 2|Y^*| < c_G(U)$. -/
theorem three_mul_card_XStar_add_two_mul_card_YStar_lt_weightChange (hG : IsMinimalCounterexample G)
    (hno1 : ∀ v : V, G.degree v ≠ 1) (C : GoodCycle G) :
    3 * (cycleXStar C).card + 2 * (cycleYStar C).card < weightChange G (cycleU C) := by classical
  have hkey := hG.keyLemma ((cycleX_nonempty C).mono Finset.subset_union_left)
    (isIndepSet_cycleX_union_cycleY hG hno1 C)
  obtain ⟨hYeq, hYdisj⟩ := cycleY_eq_union hG hno1 C
  rw [show G.finsetClosedNeighborFinset (cycleX C ∪ cycleY C) = cycleU C by simp only [cycleU],
    setWeight_cycleU hG hno1 C, Finset.card_union_of_disjoint (disjoint_cycleX_cycleY C),
    hYeq, Finset.card_union_of_disjoint hYdisj] at hkey
  have := card_cycleXStar hG hno1 C; have := card_cycleYStar hG hno1 C; omega

end CycleSets

/-! ### 3. Claims 2.5 and 2.6: Common Neighbors of $X^*$ and $Y^*$ -/

section CommonNeighbors

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [G.LocallyFinite]

/-- **Claim 2.5**: If two distinct $X^*$-vertices have a common neighbor
`v ∉ V(C)`, then `v` is a `3`-vertex. -/
theorem degree_eq_three_of_common_neighbor_cycleXStar (hG : IsMinimalCounterexample G)
    (hno1 : ∀ v : V, G.degree v ≠ 1) (C : GoodCycle G) {x₁ x₂ v : V}
    (hx₁ : x₁ ∈ cycleXStar C) (hx₂ : x₂ ∈ cycleXStar C) (hne : x₁ ≠ x₂)
    (hvC : v ∉ cycleVerts C) (hv1 : G.Adj v x₁) (hv2 : G.Adj v x₂) : G.degree v = 3 := by classical
  refine (hG.degree_eq_two_or_three_of_no_deg_one hno1 v).resolve_left fun hd2 ↦ ?_
  obtain ⟨⟨r₁, hr₁, rfl⟩, _⟩ := (mem_cycleXStar C x₁).mp hx₁
  obtain ⟨⟨r₂, hr₂, rfl⟩, _⟩ := (mem_cycleXStar C x₂).mp hx₂
  have hr₁' := (mem_cycleXIdx C r₁).mp hr₁; have hr₂' := (mem_cycleXIdx C r₂).mp hr₂
  have hvB0 : v ∈ setB G 0 := (mem_setB G 0 v).mpr ⟨hd2, degreeNeighborCount_eq_zero_of_forall
    fun w hvw ↦ by
      have hm := (mem_neighborFinset G v w).mpr hvw
      rw [neighborFinset_eq_pair' hd2 hne hv1 hv2, Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl <;>
        [have := ((mem_setA G 2 _).mp hr₁'.2.1).1; have := ((mem_setA G 2 _).mp hr₂'.2.1).1] <;>
        omega⟩
  have hp2A : C.vert (r₁ + 1 + 1) ∈ setA G 2 := (C.B1_neighbor_pattern (r₁ + 1) hr₁'.2.2).elim
    And.right fun ⟨h, _⟩ ↦ absurd (by convert h using 2; ring) (setA_disjoint_setB · hr₁'.1)
  have hr2_idx : r₂ - 1 = r₁ + 1 + 1 := C.injective (eq_of_common_setB_zero_path hG hno1
    hr₁'.2.1 hr₂'.2.1 hne hvB0 hv1 hv2 hr₁'.1 hr₁'.2.2 hp2A (C.adj_pred r₁).symm (C.adj_succ r₁)
    (C.adj_succ (r₁ + 1)))
  have h12 : C.vert (r₁ + 1) ≠ C.vert r₂ := C.vert_ne_of_ne fun h ↦
    zmod_natCast_ne_zero (by omega) (by have := C.hk; omega)
      (show ((2 : ℕ) : ZMod C.k) = 0 by push_cast; linear_combination -hr2_idx - h)
  have hcard := Finset.card_le_card (show ({C.vert (r₁ + 1), C.vert r₂, v} : Finset V) ⊆
      degreeNeighborFinset G 2 (C.vert (r₂ - 1)) by
    intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;> rw [mem_degreeNeighborFinset] <;> first
      | exact ⟨hr2_idx.symm ▸ (C.adj_succ (r₁ + 1)).symm, ((mem_setB G 1 _).mp hr₁'.2.2).1⟩
      | exact ⟨(C.adj_pred r₂).symm, ((mem_setB G 1 _).mp hr₂'.1).1⟩ | exact ⟨hv2.symm, hd2⟩)
  have h1v : C.vert (r₁ + 1) ≠ v := fun h ↦ hvC ((mem_cycleVerts C v).mpr ⟨r₁ + 1, h⟩)
  have h2v : C.vert r₂ ≠ v := fun h ↦ hvC ((mem_cycleVerts C v).mpr ⟨r₂, h⟩)
  rw [Finset.card_insert_of_notMem (by simp [h12, h1v]), Finset.card_pair h2v,
    ← degreeNeighborCount_def, ((mem_setA G 2 _).mp hr₂'.2.1).2] at hcard; omega
private lemma card_sdiff_deg_le [DecidableEq V] (hG : IsMinimalCounterexample G)
    (hno1 : ∀ v : V, G.degree v ≠ 1) (U : Finset V) {u : V} :
    (u ∈ setB G 1 → (degreeNeighborFinset G 3 u \ U).card ≤ 1 ∧
      (degreeNeighborFinset G 2 u \ U).card ≤ 1) ∧
    (u ∈ setA G 2 → (degreeNeighborFinset G 3 u \ U).card ≤ 1 ∧
      (degreeNeighborFinset G 2 u \ U).card ≤ 2) := by
  have := degreeNeighborCount_three_eq hG hno1 u
  have hle : ∀ k, (degreeNeighborFinset G k u \ U).card ≤ degreeNeighborCount G k u := fun k ↦
    degreeNeighborCount_def G k u ▸ Finset.card_le_card Finset.sdiff_subset
  have := hle 3; have := hle 2
  exact ⟨fun h ↦ by have := (mem_setB G 1 u).mp h; omega,
    fun h ↦ by have := (mem_setA G 2 u).mp h; omega⟩
private lemma card_sdiff_deg3_sub1 [DecidableEq V] (hG : IsMinimalCounterexample G)
    (hno1 : ∀ v : V, G.degree v ≠ 1) (U : Finset V) {u x : V}
    (hxU : x ∈ U) (hux : G.Adj u x) (hdx : G.degree x = 3) :
    (u ∈ setA G 0 → (degreeNeighborFinset G 3 u \ U).card ≤ 2) ∧
    (u ∈ setA G 1 → (degreeNeighborFinset G 3 u \ U).card ≤ 1) ∧
    (u ∈ setB G 0 → (degreeNeighborFinset G 3 u \ U).card ≤ 1) := by
  have := degreeNeighborCount_three_eq hG hno1 u; have := card_sdiff_le_sub_one U 3 hxU hux hdx
  exact ⟨fun h ↦ by have := (mem_setA G 0 u).mp h; omega,
    fun h ↦ by have := (mem_setA G 1 u).mp h; omega,
    fun h ↦ by have := (mem_setB G 0 u).mp h; omega⟩
private lemma keyLemma_pair_of_disjoint [DecidableEq V] (hG : IsMinimalCounterexample G) {a b : V}
    (hd : Disjoint (G.closedNeighborFinset a) (G.closedNeighborFinset b)) :
    setWeight G (G.closedNeighborFinset a) + setWeight G (G.closedNeighborFinset b) <
      28 + weightChange G (G.closedNeighborFinset a ∪ G.closedNeighborFinset b) := by
  have h1 : a ≠ b ∧ ¬ G.Adj a b := ⟨fun e ↦ Finset.disjoint_left.mp hd
    ((G.mem_closedNeighborFinset ..).mpr (.inl rfl)) ((G.mem_closedNeighborFinset ..).mpr (.inl e)),
    fun h ↦ Finset.disjoint_left.mp hd ((G.mem_closedNeighborFinset ..).mpr (.inr h))
      ((G.mem_closedNeighborFinset ..).mpr (.inl rfl))⟩
  have hkey := hG.keyLemma (S := {a, b}) (by simp) fun x hx y hy hxy hadj ↦ by
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
      first | exact hxy rfl | exact h1.2 hadj | exact h1.2 hadj.symm
  rwa [show G.finsetClosedNeighborFinset {a, b} =
      G.closedNeighborFinset a ∪ G.closedNeighborFinset b by
      ext w; simp [G.mem_finsetClosedNeighborFinset, G.mem_closedNeighborFinset]; tauto,
    setWeight_union_of_disjoint G hd, Finset.card_pair h1.1] at hkey
private lemma keyLemma_triple_of_disjoint [DecidableEq V] (hG : IsMinimalCounterexample G)
    {a b c : V} (hab : Disjoint (G.closedNeighborFinset a) (G.closedNeighborFinset b))
    (hac : Disjoint (G.closedNeighborFinset a) (G.closedNeighborFinset c))
    (hbc : Disjoint (G.closedNeighborFinset b) (G.closedNeighborFinset c)) :
    setWeight G (G.closedNeighborFinset a) + setWeight G (G.closedNeighborFinset b) +
      setWeight G (G.closedNeighborFinset c) < 42 + weightChange G
        (G.closedNeighborFinset a ∪ G.closedNeighborFinset b ∪ G.closedNeighborFinset c) := by
  have hd : ∀ {x y}, Disjoint (G.closedNeighborFinset x) (G.closedNeighborFinset y) →
      x ≠ y ∧ ¬ G.Adj x y := fun h ↦ ⟨fun e ↦ Finset.disjoint_left.mp h
    ((G.mem_closedNeighborFinset ..).mpr (.inl rfl)) ((G.mem_closedNeighborFinset ..).mpr (.inl e)),
    fun a ↦ Finset.disjoint_left.mp h ((G.mem_closedNeighborFinset ..).mpr (.inr a))
      ((G.mem_closedNeighborFinset ..).mpr (.inl rfl))⟩
  have h1 := hd hab; have h2 := hd hac; have h3 := hd hbc
  have hkey := hG.keyLemma (S := {a, b, c}) (by simp) fun x hx y hy hxy hadj ↦ by
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> first
      | exact hxy rfl | exact h1.2 hadj | exact h1.2 hadj.symm | exact h2.2 hadj
      | exact h2.2 hadj.symm | exact h3.2 hadj | exact h3.2 hadj.symm
  rwa [show G.finsetClosedNeighborFinset {a, b, c} =
      G.closedNeighborFinset a ∪ G.closedNeighborFinset b ∪ G.closedNeighborFinset c by
      ext w; simp [G.mem_finsetClosedNeighborFinset, G.mem_closedNeighborFinset]; tauto,
    setWeight_union_of_disjoint G (Finset.disjoint_union_left.mpr ⟨hac, hbc⟩),
    setWeight_union_of_disjoint G hab, show ({a, b, c} : Finset V).card = 3 by
      rw [Finset.card_insert_of_notMem (by simp [h1.1, h2.1]), Finset.card_pair h3.1]] at hkey
private lemma weightChange_le_boundary_bound [DecidableEq V] (hG : IsMinimalCounterexample G)
    (hno1 : ∀ v : V, G.degree v ≠ 1) (U A3 A2 P : Finset V)
    (h3 : ∀ w : V, w ∉ U → G.degree w = 3 → cutNeighborCount G U w ≤ 1)
    (hA3 : ∀ w u : V, w ∉ U → u ∈ U → G.Adj w u → G.degree w = 3 → u ∈ A3)
    (hA2 : ∀ w u : V, w ∉ U → u ∈ U → G.Adj w u → G.degree w = 2 → u ∈ A2)
    (hP : ∀ w : V, w ∉ U → G.degree w = 2 → 2 ≤ cutNeighborCount G U w → w ∈ P) :
    weightChange G U ≤ (∑ u ∈ A3, (degreeNeighborFinset G 3 u \ U).card) +
      3 * (∑ u ∈ A2, (degreeNeighborFinset G 2 u \ U).card) + 2 * P.card := by classical
  rw [weightChange_eq_sum_vertexWeightOfDegree G hG.isSubcubic U]
  have hcut_le : ∀ (w : V) (A : Finset V), (∀ u ∈ U, G.Adj w u → u ∈ A) →
      cutNeighborCount G U w ≤ ∑ u ∈ A, if G.Adj w u then 1 else 0 := fun w A hA ↦ by
    rw [cutNeighborCount_def, Finset.sum_boole, Nat.cast_id]
    exact Finset.card_le_card fun u hu ↦ let ⟨h1, h2⟩ := Finset.mem_inter.mp hu
      Finset.mem_filter.mpr ⟨hA u h2 ((mem_neighborFinset ..).mp h1), (mem_neighborFinset ..).mp h1⟩
  have hswap : ∀ (k : ℕ) (A : Finset V),
      (∑ w : ↑(U : Set V)ᶜ, if G.degree w.1 = k then ∑ u ∈ A, if G.Adj w.1 u then 1 else 0 else 0) =
        ∑ u ∈ A, (degreeNeighborFinset G k u \ U).card := fun k A ↦ by
    rw [Finset.sum_congr rfl fun w _ ↦ (by by_cases hk : G.degree w.1 = k <;> simp [hk] :
      (if G.degree w.1 = k then ∑ u ∈ A, if G.Adj w.1 u then 1 else 0 else 0) =
        ∑ u ∈ A, if G.degree w.1 = k ∧ G.Adj w.1 u then 1 else 0), Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ ↦ ?_; rw [Finset.sum_boole, Nat.cast_id]
    exact Finset.card_bij (fun w _ ↦ w.1) (fun w hw ↦ let ⟨_, hk, ha⟩ := Finset.mem_filter.mp hw
        Finset.mem_sdiff.mpr ⟨(mem_degreeNeighborFinset ..).mpr ⟨ha.symm, hk⟩, w.2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h) fun z hz ↦ let ⟨h1, h2⟩ := Finset.mem_sdiff.mp hz
        let ⟨ha, hk⟩ := (mem_degreeNeighborFinset ..).mp h1
        ⟨⟨z, h2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk, ha.symm⟩, rfl⟩
  have hPsum : (∑ w : ↑(U : Set V)ᶜ, if w.1 ∈ P then 2 else 0) ≤ 2 * P.card := by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, mul_comm]
    exact Nat.mul_le_mul_left 2 (Finset.card_le_card_of_injOn Subtype.val
      (fun _ hw ↦ (Finset.mem_filter.mp hw).2) Subtype.val_injective.injOn)
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset ↑(U : Set V)ᶜ)) fun w _ ↦ show
      vertexWeightOfDegree (G.degree w.1 - cutNeighborCount G U w.1) -
        vertexWeightOfDegree (G.degree w.1) ≤
      (if G.degree w.1 = 3 then ∑ u ∈ A3, if G.Adj w.1 u then 1 else 0 else 0) +
      3 * (if G.degree w.1 = 2 then ∑ u ∈ A2, if G.Adj w.1 u then 1 else 0 else 0) +
      (if w.1 ∈ P then 2 else 0) by
    have := induce_compl_degree_add_cutNeighborCount G U w
    rcases hG.degree_eq_two_or_three_of_no_deg_one hno1 w.1 with hd2 | hd3
    · have : cutNeighborCount G U w.1 ≤ 2 := by omega
      have := hcut_le w.1 A2 (hA2 w.1 · w.2 · · hd2)
      have : (if 2 ≤ cutNeighborCount G U w.1 then 2 else 0) ≤ if w.1 ∈ P then 2 else 0 := by
        split_ifs with h1 h2 <;> [omega; exact absurd (hP w.1 w.2 hd2 h1) h2; omega; omega]
      simp only [hd2, show (2 : ℕ) ≠ 3 by omega, ↓reduceIte, zero_add]
      have : vertexWeightOfDegree (2 - cutNeighborCount G U w.1) - vertexWeightOfDegree 2 =
          3 * cutNeighborCount G U w.1 + if 2 ≤ cutNeighborCount G U w.1 then 2 else 0 := by
        interval_cases cutNeighborCount G U w.1 <;> simp
      omega
    · have := h3 w.1 w.2 hd3; have := hcut_le w.1 A3 (hA3 w.1 · w.2 · · hd3)
      simp only [hd3, show (3 : ℕ) ≠ 2 by omega, ↓reduceIte, mul_zero, add_zero]
      have : vertexWeightOfDegree (3 - cutNeighborCount G U w.1) - vertexWeightOfDegree 3 =
          cutNeighborCount G U w.1 := by interval_cases cutNeighborCount G U w.1 <;> simp
      omega
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hswap] at hsum; omega
private lemma adj_outside_pred_B1 [DecidableEq V] {C : GoodCycle G} {r : ZMod C.k} {U : Finset V}
    (hrm : C.vert (r - 1) ∈ setB G 1) (hsub : G.closedNeighborFinset (C.vert r) ⊆ U) {w : V}
    (hwU : w ∉ U) (hw : G.Adj w (C.vert (r - 1))) : w = C.vert (r - 2) := by
  have hm := (mem_neighborFinset G _ w).mpr hw.symm
  rw [neighborFinset_vert_B1 hrm, Finset.mem_insert, Finset.mem_singleton] at hm
  exact hm.elim (fun h1 ↦ by convert h1 using 2; ring) fun h2 ↦
    absurd (hsub ((G.mem_closedNeighborFinset ..).mpr (.inl (by convert h2 using 2; ring)))) hwU
private lemma adj_outside_closedNeighbor_cycleY_block [DecidableEq V]
    (hG : IsMinimalCounterexample G) (hno1 : ∀ v : V, G.degree v ≠ 1) {C : GoodCycle G}
    {r : ZMod C.k} {y z : V} {U : Finset V} (hr : r ∈ cycleYIdx C) (hyB0 : y ∈ setB G 0)
    (hry : G.Adj (C.vert r) y) (hzA1 : z ∈ setA G 1) (hyz : G.Adj y z)
    (hsub : G.closedNeighborFinset (C.vert r) ⊆ U) {w u : V} (hwU : w ∉ U)
    (hu : u ∈ G.closedNeighborFinset (C.vert r)) (hwu : G.Adj w u) :
    (u = C.vert (r - 1) ∧ w = C.vert (r - 2)) ∨ (u = C.vert (r + 1) ∧ G.degree w = 2) ∨
      (u = y ∧ w = z) := by
  have hr' := (mem_cycleYIdx C r).mp hr; have hpr := C.pred_B1_of_adj_A2 hr'.1 hr'.2
  rw [closedNeighborFinset_def, neighborFinset_vert_A2_B0 hr'.1 hyB0 hry] at hu
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu
  rcases hu with rfl | rfl | rfl | rfl
  · exact absurd (hsub ((G.mem_closedNeighborFinset ..).mpr (.inr hwu.symm))) hwU
  · exact .inl ⟨rfl, adj_outside_pred_B1 hpr.1 hsub hwU hwu⟩
  · exact .inr (.inl ⟨rfl, (hG.degree_eq_two_or_three_of_no_deg_one hno1 w).resolve_right
      fun h3 ↦ hwU (hsub ((G.mem_closedNeighborFinset ..).mpr (.inl
        (unique_deg_three_neighbor_of_mem_setA_two hG hno1 hr'.2 hwu.symm h3
          (C.adj_succ r).symm ((mem_setA G 2 _).mp hr'.1).1))))⟩)
  · have hm := (mem_neighborFinset G u w).mpr hwu.symm
    rw [neighborFinset_eq_pair' ((mem_setB G 0 u).mp hyB0).1
      (fun h ↦ setA_ne_of_ne (by omega) hzA1 (h ▸ hr'.1)) hry.symm hyz,
      Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl <;>
      [exact absurd (hsub ((G.mem_closedNeighborFinset ..).mpr (.inl rfl))) hwU;
       exact .inr (.inr ⟨rfl, rfl⟩)]
private lemma adj_outside_closedNeighbor_vert_B1 [DecidableEq V] {C : GoodCycle G}
    {r : ZMod C.k} {y : V} {U : Finset V} (hr : C.vert r ∈ setB G 1)
    (hrm : C.vert (r - 1) ∈ setB G 1) (hrp : C.vert (r + 1) ∈ setA G 2) (hyB0 : y ∈ setB G 0)
    (hrpy : G.Adj (C.vert (r + 1)) y) (hsub : G.closedNeighborFinset (C.vert r) ⊆ U)
    {w u : V} (hwU : w ∉ U) (hu : u ∈ G.closedNeighborFinset (C.vert r)) (hwu : G.Adj w u) :
    (u = C.vert (r - 1) ∧ w = C.vert (r - 2)) ∨
      (u = C.vert (r + 1) ∧ (w = C.vert (r + 2) ∨ w = y)) := by
  rw [closedNeighborFinset_def, neighborFinset_vert_B1 hr] at hu
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu
  rcases hu with rfl | rfl | rfl
  · exact absurd (hsub ((G.mem_closedNeighborFinset ..).mpr (.inr hwu.symm))) hwU
  · exact .inl ⟨rfl, adj_outside_pred_B1 hrm hsub hwU hwu⟩
  · have hm := (mem_neighborFinset G _ w).mpr hwu.symm
    rw [neighborFinset_vert_A2_B0 hrp hyB0 hrpy] at hm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with h1 | h2 | rfl
    · exact absurd (hsub ((G.mem_closedNeighborFinset ..).mpr
        (.inl (by convert h1 using 2; ring)))) hwU
    · exact .inr ⟨rfl, .inl (by convert h2 using 2; ring)⟩
    · exact .inr ⟨rfl, .inr rfl⟩
private lemma not_two_adj_pred_succ [DecidableEq V] (hG : IsMinimalCounterexample G)
    {C : GoodCycle G} {U : Finset V} {r : ZMod C.k} {w : V}
    (hsub : G.closedNeighborFinset (C.vert r) ⊆ U) (hwU : w ∉ U)
    (h1 : G.Adj w (C.vert (r - 1))) (h2 : G.Adj w (C.vert (r + 1))) : False :=
  not_two_neighbors_in_closedNeighborSet hG.isC4Free
    (fun h ↦ hwU (hsub ((G.mem_closedNeighborFinset ..).mpr ((G.mem_closedNeighborSet ..).mp h))))
    (C.vert_ne_of_ne (zmod_add_ne_sub_one C r).symm)
    ((G.mem_closedNeighborSet ..).mpr (.inr (C.adj_pred r)))
    ((G.mem_closedNeighborSet ..).mpr (.inr (C.adj_succ r))) h1 h2
private lemma not_mem_setA_zero_of_adj_cycleYStar (hG : IsMinimalCounterexample G)
    (hno1 : ∀ v : V, G.degree v ≠ 1) {C : GoodCycle G} {i : ZMod C.k} {y₁ z₁ v : V}
    (hi : i ∈ cycleYIdx C) (hy₁ : y₁ ∈ cycleY1 C) (hiy₁ : G.Adj (C.vert i) y₁)
    (hz₁A1 : z₁ ∈ setA G 1) (hy₁z₁ : G.Adj y₁ z₁) (hv1 : G.Adj v z₁) (hvA0 : v ∈ setA G 0) :
    False := by classical
  have hi' := (mem_cycleYIdx C i).mp hi; have hp := C.pred_B1_of_adj_A2 hi'.1 hi'.2
  have hy₁B0 := mem_setB0_of_Y1 hy₁; have hz₁' := (mem_setA G 1 z₁).mp hz₁A1
  have hv' := (mem_setA G 0 v).mp hvA0
  obtain ⟨z₁', hz₁'v, hz₁z₁', hz₁'deg⟩ : ∃ z₁' : V, z₁' ≠ v ∧ G.Adj z₁ z₁' ∧ G.degree z₁' = 3 := by
    obtain ⟨z₁', hm⟩ := Finset.card_pos.mp (show 0 < ((degreeNeighborFinset G 3 z₁).erase v).card by
      rw [Finset.card_erase_of_mem ((mem_degreeNeighborFinset ..).mpr ⟨hv1.symm, hv'.1⟩),
        ← degreeNeighborCount_def, degreeNeighborCount_three_eq hG hno1 z₁, hz₁'.1, hz₁'.2]; omega)
    rw [Finset.mem_erase, mem_degreeNeighborFinset] at hm; exact ⟨z₁', hm.1, hm.2.1, hm.2.2⟩
  have hz₁'A2 :=
    hG.mem_setA_two_of_adj_setA_one_adj_setA_zero hno1 hvA0 hz₁A1 hv1 hz₁z₁' hz₁'deg hz₁'v
  have hnz₁ : G.neighborFinset z₁ = {y₁, v, z₁'} :=
    neighborFinset_eq_triple' hz₁'.1 (fun h ↦ setA_disjoint_setB hvA0 (h ▸ hy₁B0))
      (fun h ↦ setA_disjoint_setB hz₁'A2 (h ▸ hy₁B0)) hz₁'v.symm hy₁z₁.symm hv1.symm hz₁z₁'
  have hny₁ : G.neighborFinset y₁ = {C.vert i, z₁} :=
    neighborFinset_eq_pair' ((mem_setB G 0 y₁).mp hy₁B0).1
      (fun h ↦ setA_ne_of_ne (by omega) hz₁A1 (h ▸ hi'.1)) hiy₁.symm hy₁z₁
  have hdisj : Disjoint (G.closedNeighborFinset (C.vert (i - 1))) (G.closedNeighborFinset z₁) :=
    Finset.disjoint_left.mpr fun w hw1 hw2 ↦ by
      rw [closedNeighborFinset_def, neighborFinset_vert_B1 hp.1] at hw1
      rw [closedNeighborFinset_def, hnz₁] at hw2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw1 hw2
      have hnotB1 : w ∉ setB G 1 := fun hB1 ↦ by rcases hw2 with rfl | rfl | rfl | rfl <;> first
        | exact setA_disjoint_setB hz₁A1 hB1 | exact setB_ne_of_ne (by omega) hy₁B0 hB1
        | exact setA_disjoint_setB hvA0 hB1 | exact setA_disjoint_setB hz₁'A2 hB1
      rcases hw1 with rfl | rfl | h
      · exact hnotB1 hp.1
      · exact hnotB1 (by convert hp.2.1 using 2; ring)
      · obtain rfl : w = C.vert i := by convert h using 2; ring
        rcases hw2 with h | h | h | h <;> first
          | exact setA_ne_of_ne (by omega) (h ▸ hz₁A1) hi'.1
          | exact setA_disjoint_setB hi'.1 (h ▸ hy₁B0)
          | exact setA_ne_of_ne (by omega) (h ▸ hvA0) hi'.1
          | exact hG.not_triangle_with_degree_two ((mem_setB G 0 y₁).mp hy₁B0).1 hy₁z₁
              (h ▸ hz₁z₁') hiy₁
  let U₀ : Finset V := G.closedNeighborFinset (C.vert (i - 1)) ∪ G.closedNeighborFinset z₁
  have hcl : ∀ {w u : V}, w ∉ U₀ → u ∈ U₀ → G.Adj w u → (G.degree w = 2 → u = z₁') ∧
      (G.degree w = 3 → (u = C.vert (i - 2) ∧ w = C.vert (i - 3)) ∨
        (u = C.vert i ∧ w = C.vert (i + 1)) ∨ u = v) := fun {w u} hwU huU hwu ↦ by
    rcases Finset.mem_union.mp huU with hu1 | hu2
    · rcases adj_outside_closedNeighbor_vert_B1 hp.1 (by convert hp.2.1 using 2; ring)
        (by convert hi'.1 using 2; ring) hy₁B0 (by convert hiy₁ using 2; ring)
        Finset.subset_union_left hwU hu1 hwu with ⟨h1, h2⟩ | ⟨h1, h2 | rfl⟩
      · have hw : w = C.vert (i - 3) := by convert h2 using 2; ring
        have := ((mem_setA G 2 _).mp hp.2.2.1).1
        exact ⟨fun _ ↦ by rw [hw] at *; omega, fun _ ↦ .inl ⟨by convert h1 using 2; ring, hw⟩⟩
      · have hw : w = C.vert (i + 1) := by convert h2 using 2; ring
        have := ((mem_setA G 2 _).mp hi'.2).1
        exact ⟨fun _ ↦ by rw [hw] at *; omega,
          fun _ ↦ .inr (.inl ⟨by convert h1 using 2; ring, hw⟩)⟩
      · exact absurd (by simp [U₀, G.mem_closedNeighborFinset, hy₁z₁.symm]) hwU
    · rw [closedNeighborFinset_def, hnz₁] at hu2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu2
      rcases hu2 with rfl | rfl | rfl | rfl
      · exact absurd (by simp [U₀, G.mem_closedNeighborFinset, hwu.symm]) hwU
      · have hm := (mem_neighborFinset G _ w).mpr hwu.symm
        rw [hny₁, Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl <;>
          exact absurd (by simp [U₀, G.mem_closedNeighborFinset, (C.adj_pred i).symm]) hwU
      · have hd3 : G.degree w = 3 := (hG.degree_eq_two_or_three_of_no_deg_one hno1 w).resolve_left
          fun h2 ↦ by have : 0 < degreeNeighborCount G 2 u := degreeNeighborCount_def G 2 u ▸
            Finset.card_pos.mpr ⟨w, (mem_degreeNeighborFinset ..).mpr ⟨hwu.symm, h2⟩⟩; omega
        exact ⟨fun _ ↦ by omega, fun _ ↦ .inr (.inr rfl)⟩
      · have hd2 : G.degree w = 2 := (hG.degree_eq_two_or_three_of_no_deg_one hno1 w).resolve_right
          fun h3 ↦ hwU (Finset.mem_union_right _ ((G.mem_closedNeighborFinset ..).mpr (.inl
            (unique_deg_three_neighbor_of_mem_setA_two hG hno1 hz₁'A2 hwu.symm h3
              hz₁z₁'.symm hz₁'.1))))
        exact ⟨fun _ ↦ rfl, fun _ ↦ by omega⟩
  have hcut1 : ∀ w : V, w ∉ U₀ → cutNeighborCount G U₀ w ≤ 1 := fun w hwU ↦ by
    rw [cutNeighborCount_def, Finset.card_le_one]; intro a ha b hb
    rw [Finset.mem_inter, mem_neighborFinset] at ha hb
    rcases hG.degree_eq_two_or_three_of_no_deg_one hno1 w with hd2 | hd3
    · exact ((hcl hwU ha.2 ha.1).1 hd2).trans ((hcl hwU hb.2 hb.1).1 hd2).symm
    · have hne4 : C.vert (i - 3) ≠ C.vert (i + 1) := by
        have := C.hk
        convert vert_add_ne C (i - 3) (a := 0) (b := 4) (by omega) (by omega) (by omega) using 2 <;>
          [simp; (push_cast; ring)]
      have h02 : ∀ {x}, x ∈ setA G 2 → ¬ G.Adj v x := hG.not_adj_setA_zero_setA_two hno1 hvA0
      rcases (hcl hwU ha.2 ha.1).2 hd3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | rfl
      · rcases (hcl hwU hb.2 hb.1).2 hd3 with ⟨rfl, _⟩ | ⟨rfl, hw⟩ | rfl <;>
          [rfl; exact absurd hw hne4; exact absurd hb.1.symm (h02 hp.2.2.1)]
      · rcases (hcl hwU hb.2 hb.1).2 hd3 with ⟨rfl, hw⟩ | ⟨rfl, _⟩ | rfl <;>
          [exact absurd hw.symm hne4; rfl; exact absurd hb.1.symm (h02 hi'.2)]
      · rcases (hcl hwU hb.2 hb.1).2 hd3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | rfl <;>
          [exact absurd ha.1.symm (h02 hp.2.2.1); exact absurd ha.1.symm (h02 hi'.2); rfl]
  have hwc := weightChange_le_boundary_bound hG hno1 U₀ {C.vert (i - 2), C.vert i, v} {z₁'} ∅
    (fun w hw _ ↦ hcut1 w hw)
    (fun _ _ hw hu hwu d3 ↦ by rcases (hcl hw hu hwu).2 d3 with ⟨rfl, _⟩ | ⟨rfl, _⟩ | rfl <;> simp)
    (fun _ _ hw hu hwu hd2 ↦ by rw [(hcl hw hu hwu).1 hd2]; simp)
    (fun w hw _ h2 ↦ absurd (hcut1 w hw) (by omega))
  have := (card_sdiff_deg_le hG hno1 U₀).1 hp.2.1; have := (card_sdiff_deg_le hG hno1 U₀).2 hi'.1
  have := (card_sdiff_deg_le hG hno1 U₀).2 hz₁'A2
  have := (card_sdiff_deg3_sub1 hG hno1 U₀ (by simp [U₀, G.mem_closedNeighborFinset])
    hv1 hz₁'.1).1 hvA0
  have := sum_triple_le (C.vert (i - 2)) (C.vert i) v
    (fun u ↦ (degreeNeighborFinset G 3 u \ U₀).card)
  rw [Finset.sum_singleton, Finset.card_empty] at hwc
  have hkey := keyLemma_pair_of_disjoint hG hdisj
  rw [(setWeight_closedNeighborFinset_of_mem hG hno1).1 hp.1,
    (setWeight_closedNeighborFinset_of_mem hG hno1).2.1 hz₁A1] at hkey
  change 17 + 21 < 28 + weightChange G U₀ at hkey; omega
private lemma k_eq_eight_of_common_neighbor_cycleYStar (hG : IsMinimalCounterexample G)
    (hno1 : ∀ v : V, G.degree v ≠ 1) {C : GoodCycle G} {i j : ZMod C.k} {y₁ y₂ z₁ z₂ v : V}
    (hi : i ∈ cycleYIdx C) (hj : j ∈ cycleYIdx C) (hij : i ≠ j)
    (hy₁ : y₁ ∈ cycleY1 C) (hy₂ : y₂ ∈ cycleY1 C) (hyy : y₁ ≠ y₂)
    (hiy₁ : G.Adj (C.vert i) y₁) (hjy₂ : G.Adj (C.vert j) y₂)
    (hz₁A1 : z₁ ∈ setA G 1) (hz₂A1 : z₂ ∈ setA G 1) (hzz : z₁ ≠ z₂)
    (hy₁z₁ : G.Adj y₁ z₁) (hy₂z₂ : G.Adj y₂ z₂) (hv1 : G.Adj v z₁) (hv2 : G.Adj v z₂)
    (hvA1 : v ∈ setA G 1) : C.k = 8 ∧ j = i + 4 := by classical
  have hi' := (mem_cycleYIdx C i).mp hi; have hj' := (mem_cycleYIdx C j).mp hj
  have hpi := C.pred_B1_of_adj_A2 hi'.1 hi'.2; have hpj := C.pred_B1_of_adj_A2 hj'.1 hj'.2
  have hy₁B0 := mem_setB0_of_Y1 hy₁; have hy₂B0 := mem_setB0_of_Y1 hy₂
  have hv' := (mem_setA G 1 v).mp hvA1
  obtain ⟨v', hv'mem⟩ := Finset.card_pos.mp
    (by rw [← degreeNeighborCount_def, hv'.2]; omega : 0 < (degreeNeighborFinset G 2 v).card)
  rw [mem_degreeNeighborFinset] at hv'mem
  have hv'B0 : v' ∈ setB G 0 := by
    rcases hG.mem_partition_AB hno1 v' with h | h | h | h | h <;> first
      | exact h | (rw [mem_setA] at h; omega)
      | exact absurd (hG.mem_setA_two_of_adj_setB_one hno1 h hv'mem.1.symm hv'.1)
          (setA_ne_of_ne (by omega) hvA1)
  have hv'ne : ∀ {y z}, y ∈ setB G 0 → G.Adj y z → G.Adj v z → v' ≠ y := fun {y _} hyB hyz hvz h ↦
    hG.not_triangle_with_degree_two ((mem_setB G 0 y).mp hyB).1 hyz hvz.symm (h ▸ hv'mem.1)
  have hnv : G.neighborFinset v = {z₁, z₂, v'} := neighborFinset_eq_triple' hv'.1 hzz
    (fun h ↦ setA_disjoint_setB hz₁A1 (h ▸ hv'B0)) (fun h ↦ setA_disjoint_setB hz₂A1 (h ▸ hv'B0))
    hv1 hv2 hv'mem.1
  have hdv : ∀ {r : ZMod C.k} {y : V}, r ∈ cycleYIdx C → y ∈ setB G 0 → G.Adj (C.vert r) y →
      v' ≠ y → Disjoint (G.closedNeighborFinset v) (G.closedNeighborFinset (C.vert r)) := by
    intro r y hr hyB0 hry hne; have hr' := (mem_cycleYIdx C r).mp hr
    have hpr := C.pred_B1_of_adj_A2 hr'.1 hr'.2; rw [Finset.disjoint_left]; intro w hw1 hw2
    rw [closedNeighborFinset_def, hnv] at hw1
    rw [closedNeighborFinset_def, neighborFinset_vert_A2_B0 hr'.1 hyB0 hry] at hw2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw1 hw2
    have hnotA1 : w ∉ setA G 1 := fun h1 ↦ by rcases hw2 with rfl | rfl | rfl | rfl <;> first
      | exact setA_ne_of_ne (by omega) h1 hr'.1 | exact setA_disjoint_setB h1 hpr.1
      | exact setA_ne_of_ne (by omega) h1 hr'.2 | exact setA_disjoint_setB h1 hyB0
    rcases hw1 with rfl | rfl | rfl | rfl <;>
      [exact hnotA1 hvA1; exact hnotA1 hz₁A1; exact hnotA1 hz₂A1;
       rcases hw2 with h | h | h | h <;>
         [exact setA_disjoint_setB (h ▸ hr'.1) hv'B0;
          exact setB_ne_of_ne (by omega) hv'B0 (h ▸ hpr.1);
          exact setA_disjoint_setB (h ▸ hr'.2) hv'B0; exact hne h]]
  have hdij : Disjoint (G.closedNeighborFinset (C.vert i)) (G.closedNeighborFinset (C.vert j)) := by
    rw [Finset.disjoint_left]; intro w hw1 hw2
    rw [closedNeighborFinset_def, neighborFinset_vert_A2_B0 hi'.1 hy₁B0 hiy₁] at hw1
    rw [closedNeighborFinset_def, neighborFinset_vert_A2_B0 hj'.1 hy₂B0 hjy₂] at hw2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw1 hw2
    have hp1j : i + 1 ≠ j := fun h ↦ setA_disjoint_setB (by convert hj'.2 using 2; rw [← h]; ring)
      hpi.2.2.2.1
    have hjp1i : j + 1 ≠ i := fun h ↦ setA_disjoint_setB (by convert hi'.2 using 2; rw [← h]; ring)
      hpj.2.2.2.1
    rcases hw1 with rfl | rfl | rfl | rfl <;> rcases hw2 with h | h | h | h <;> first
      | exact hij (C.injective h) | exact hij (sub_left_inj.mp (C.injective h))
      | exact hij (add_right_cancel (C.injective h)) | exact hp1j (C.injective h)
      | exact hjp1i (C.injective h).symm | exact hyy h
      | exact setA_disjoint_setB (h ▸ hj'.1) hpi.1 | exact setA_disjoint_setB (h ▸ hj'.2) hpi.1
      | exact setA_disjoint_setB (h ▸ hj'.1) hy₁B0 | exact setA_disjoint_setB (h ▸ hj'.2) hy₁B0
      | exact setA_disjoint_setB hi'.1 (h.symm ▸ hpj.1)
      | exact setA_disjoint_setB hi'.2 (h.symm ▸ hpj.1)
      | exact setA_disjoint_setB hi'.1 (h.symm ▸ hy₂B0)
      | exact setA_disjoint_setB hi'.2 (h.symm ▸ hy₂B0)
      | exact setB_ne_of_ne (by omega) (h ▸ hy₂B0) hpi.1
      | exact setB_ne_of_ne (by omega) hy₁B0 (h ▸ hpj.1)
  let U₁ :=
    G.closedNeighborFinset v ∪ G.closedNeighborFinset (C.vert i) ∪ G.closedNeighborFinset (C.vert j)
  have hcl : ∀ {w u : V}, w ∉ U₁ → u ∈ U₁ → G.Adj w u →
      (G.degree w = 3 → u ∈ ({v', z₁, z₂} : Finset V)) ∧
      (G.degree w = 2 → (u = C.vert (i - 1) ∧ w = C.vert (i - 2)) ∨
        (u = C.vert (j - 1) ∧ w = C.vert (j - 2)) ∨
        u = C.vert (i + 1) ∨ u = C.vert (j + 1)) := fun {w u} hwU huU hwu ↦ by
    rcases Finset.mem_union.mp huU with hu1 | huj
    · rcases Finset.mem_union.mp hu1 with huv | hui
      · rw [closedNeighborFinset_def, hnv] at huv
        simp only [Finset.mem_insert, Finset.mem_singleton] at huv
        have hz3 : ∀ {z y}, z ∈ setA G 1 → y ∈ setB G 0 → G.Adj y z → y ∈ U₁ → G.Adj w z →
            G.degree w = 3 := fun hz hy hyz hyU hwz ↦
          (hG.degree_eq_two_or_three_of_no_deg_one hno1 w).resolve_left fun h2 ↦
            hwU ((unique_deg_two_neighbor_of_mem_setA_one hz hwz.symm h2 hyz.symm
              ((mem_setB G 0 _).mp hy).1) ▸ hyU)
        have h3 : u ∈ ({v', z₁, z₂} : Finset V) ∧ G.degree w = 3 := by
          rcases huv with rfl | rfl | rfl | rfl
          · exact absurd (by simp [U₁, G.mem_closedNeighborFinset, hwu.symm]) hwU
          · exact ⟨by simp,
              hz3 hz₁A1 hy₁B0 hy₁z₁ (by simp [U₁, G.mem_closedNeighborFinset, hiy₁]) hwu⟩
          · exact ⟨by simp,
              hz3 hz₂A1 hy₂B0 hy₂z₂ (by simp [U₁, G.mem_closedNeighborFinset, hjy₂]) hwu⟩
          · exact ⟨by simp, deg_three_of_adj_setB_zero hG hno1 hv'B0 hwu.symm⟩
        exact ⟨fun _ ↦ h3.1, fun _ ↦ by omega⟩
      · rcases adj_outside_closedNeighbor_cycleY_block hG hno1 hi hy₁B0 hiy₁ hz₁A1 hy₁z₁
          (Finset.subset_union_right.trans Finset.subset_union_left) hwU hui hwu with
          ⟨rfl, rfl⟩ | ⟨rfl, h2⟩ | ⟨_, rfl⟩
        · have := ((mem_setB G 1 _).mp hpi.2.1).1; exact ⟨fun _ ↦ by omega, fun _ ↦ .inl ⟨rfl, rfl⟩⟩
        · exact ⟨fun _ ↦ by omega, fun _ ↦ .inr (.inr (.inl rfl))⟩
        · exact absurd (by simp [U₁, G.mem_closedNeighborFinset, hv1]) hwU
    · rcases adj_outside_closedNeighbor_cycleY_block hG hno1 hj hy₂B0 hjy₂ hz₂A1 hy₂z₂
        Finset.subset_union_right hwU huj hwu with ⟨rfl, rfl⟩ | ⟨rfl, h2⟩ | ⟨_, rfl⟩
      · have := ((mem_setB G 1 _).mp hpj.2.1).1
        exact ⟨fun _ ↦ by omega, fun _ ↦ .inr (.inl ⟨rfl, rfl⟩)⟩
      · exact ⟨fun _ ↦ by omega, fun _ ↦ .inr (.inr (.inr rfl))⟩
      · exact absurd (by simp [U₁, G.mem_closedNeighborFinset, hv2]) hwU
  have h3_le1 : ∀ w : V, w ∉ U₁ → G.degree w = 3 → cutNeighborCount G U₁ w ≤ 1 := fun w hwU hd3 ↦ by
    rw [cutNeighborCount_def, Finset.card_le_one]; intro a ha b hb; by_contra hab
    rw [Finset.mem_inter, mem_neighborFinset] at ha hb
    have hmem_v : ∀ {u}, u ∈ U₁ → G.Adj w u → u ∈ G.closedNeighborSet v := fun hu hwu ↦ by
      have hm := (hcl hwU hu hwu).1 hd3; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl | rfl <;> exact (G.mem_closedNeighborSet v _).mpr
        (.inr (by first | exact hv'mem.1 | exact hv1 | exact hv2))
    exact not_two_neighbors_in_closedNeighborSet hG.isC4Free
      (fun h ↦ hwU (by simp [U₁, G.mem_closedNeighborFinset, (G.mem_closedNeighborSet v w).mp h]))
      hab (hmem_v ha.2 ha.1) (hmem_v hb.2 hb.1) ha.1 hb.1
  have hnot_p1 : ∀ w : V, G.degree w = 2 →
      G.Adj w (C.vert (i + 1)) → G.Adj w (C.vert (j + 1)) → False := fun w hdw2 hwi hwj ↦ by
    have hne : C.vert (i + 1) ≠ C.vert (j + 1) := C.vert_ne_of_ne fun h ↦ hij (add_right_cancel h)
    have hwB0 : w ∈ setB G 0 := by
      rcases hG.mem_partition_AB hno1 w with h | h | h | h | h <;> first
        | exact h | (rw [mem_setA] at h; omega)
        | (exfalso; obtain ⟨_, ⟨_, _, hU3⟩⟩ := hG.exists_unique_setB_one_neighbor hno1 h
           exact hne ((hU3 _ ⟨((mem_setA G 2 _).mp hi'.2).1, hwi⟩).trans
             (hU3 _ ⟨((mem_setA G 2 _).mp hj'.2).1, hwj⟩).symm))
    have hj1 : j + 1 = i + 4 := C.injective (eq_of_common_setB_zero_path hG hno1 hi'.2 hj'.2 hne
      hwB0 hwi hwj hpi.2.2.2.1 hpi.2.2.2.2.1 hpi.2.2.2.2.2
      (by convert C.adj_succ (i + 1) using 2; ring) (by convert C.adj_succ (i + 2) using 2; ring)
      (by convert C.adj_succ (i + 3) using 2; ring))
    exact setA_disjoint_setB (by convert hj'.1 using 2; linear_combination -hj1) hpi.2.2.2.2.1
  have hpair_char : ∀ w : V, w ∉ U₁ → G.degree w = 2 → 2 ≤ cutNeighborCount G U₁ w →
      (w = C.vert (i - 2) ∧ i - 2 = j + 2) ∨ (w = C.vert (j - 2) ∧ j - 2 = i + 2) := by
    intro w hwU hd2 hc2; rw [cutNeighborCount_def] at hc2
    obtain ⟨a, ha, b, hb, hab⟩ :=
      Finset.one_lt_card.mp (by omega : 1 < (G.neighborFinset w ∩ U₁).card)
    rw [Finset.mem_inter, mem_neighborFinset] at ha hb
    have hsi : G.closedNeighborFinset (C.vert i) ⊆ U₁ :=
      Finset.subset_union_right.trans Finset.subset_union_left
    have huniq : ∀ r s : ZMod C.k, r ∈ cycleYIdx C → s ∈ cycleYIdx C →
        G.Adj (C.vert (r - 2)) (C.vert (s + 1)) → r - 2 = s + 2 := fun r s hr hs hadj ↦ by
      have hpr := C.pred_B1_of_adj_A2 ((mem_cycleYIdx C r).mp hr).1 ((mem_cycleYIdx C r).mp hr).2
      obtain ⟨_, ⟨_, _, hU⟩⟩ := hG.exists_unique_setB_one_neighbor hno1 hpr.2.1
      have hs1 : s + 1 = r - 3 := C.injective ((hU _ ⟨((mem_setA G 2 _).mp
        ((mem_cycleYIdx C s).mp hs).2).1, hadj⟩).trans (hU _ ⟨((mem_setA G 2 _).mp hpr.2.2.1).1,
        by convert C.adj_pred (r - 2) using 2; ring⟩).symm)
      linear_combination -hs1
    rcases (hcl hwU ha.2 ha.1).2 hd2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | rfl | rfl <;>
      rcases (hcl hwU hb.2 hb.1).2 hd2 with ⟨rfl, e⟩ | ⟨rfl, e⟩ | rfl | rfl <;> first
      | exact absurd rfl hab | exact absurd (sub_left_inj.mp (C.injective e)) hij
      | exact absurd (sub_left_inj.mp (C.injective e)).symm hij
      | exact absurd (not_two_adj_pred_succ hG hsi hwU ha.1 hb.1) id
      | exact absurd (not_two_adj_pred_succ hG hsi hwU hb.1 ha.1) id
      | exact absurd (not_two_adj_pred_succ hG Finset.subset_union_right hwU ha.1 hb.1) id
      | exact absurd (not_two_adj_pred_succ hG Finset.subset_union_right hwU hb.1 ha.1) id
      | exact absurd (hnot_p1 w hd2 ha.1 hb.1) id | exact absurd (hnot_p1 w hd2 hb.1 ha.1) id
      | exact .inl ⟨rfl, huniq i j hi hj hb.1⟩ | exact .inl ⟨e, huniq i j hi hj (e ▸ ha.1)⟩
      | exact .inr ⟨rfl, huniq j i hj hi hb.1⟩ | exact .inr ⟨e, huniq j i hj hi (e ▸ ha.1)⟩
  have hboth : i - 2 = j + 2 ∧ j - 2 = i + 2 := by
    by_contra hnot
    let P : Finset V := (if i - 2 = j + 2 then {C.vert (i - 2)} else ∅) ∪
      (if j - 2 = i + 2 then {C.vert (j - 2)} else ∅)
    have hPcard : P.card ≤ 1 := by
      simp only [P]; split_ifs <;> first | exact absurd ⟨‹_›, ‹_›⟩ hnot | simp
    have hwc := weightChange_le_boundary_bound hG hno1 U₁ {v', z₁, z₂}
      {C.vert (i - 1), C.vert (j - 1), C.vert (i + 1), C.vert (j + 1)} P h3_le1
      (fun _ _ hw hu hwu hd3 ↦ (hcl hw hu hwu).1 hd3)
      (fun _ _ hw hu hwu hd2 ↦ by
        rcases (hcl hw hu hwu).2 hd2 with ⟨rfl, _⟩ | ⟨rfl, _⟩ | rfl | rfl <;> simp)
      (fun w hw hd2 hc2 ↦ by
        rcases hpair_char w hw hd2 hc2 with ⟨rfl, h1⟩ | ⟨rfl, h2⟩ <;> simp [P, *])
    have hvU : v ∈ U₁ := by simp [U₁, G.mem_closedNeighborFinset]
    have := (card_sdiff_deg3_sub1 hG hno1 U₁ hvU hv'mem.1.symm hv'.1).2.2 hv'B0
    have := (card_sdiff_deg3_sub1 hG hno1 U₁ hvU hv1.symm hv'.1).2.1 hz₁A1
    have := (card_sdiff_deg3_sub1 hG hno1 U₁ hvU hv2.symm hv'.1).2.1 hz₂A1
    have := (card_sdiff_deg_le hG hno1 U₁).1 hpi.1; have := (card_sdiff_deg_le hG hno1 U₁).1 hpj.1
    have := (card_sdiff_deg_le hG hno1 U₁).2 hi'.2; have := (card_sdiff_deg_le hG hno1 U₁).2 hj'.2
    have := sum_triple_le v' z₁ z₂ (fun u ↦ (degreeNeighborFinset G 3 u \ U₁).card)
    have := sum_insert_le (C.vert (i - 1)) {C.vert (j - 1), C.vert (i + 1), C.vert (j + 1)}
      (fun u ↦ (degreeNeighborFinset G 2 u \ U₁).card)
    have := sum_triple_le (C.vert (j - 1)) (C.vert (i + 1)) (C.vert (j + 1))
      (fun u ↦ (degreeNeighborFinset G 2 u \ U₁).card)
    have hkey := keyLemma_triple_of_disjoint hG (hdv hi hy₁B0 hiy₁ (hv'ne hy₁B0 hy₁z₁ hv1))
      (hdv hj hy₂B0 hjy₂ (hv'ne hy₂B0 hy₂z₂ hv2)) hdij
    rw [(setWeight_closedNeighborFinset_of_mem hG hno1).2.1 hvA1,
      (setWeight_closedNeighborFinset_of_mem hG hno1).2.2 hi'.1,
      (setWeight_closedNeighborFinset_of_mem hG hno1).2.2 hj'.1] at hkey
    change 21 + 22 + 22 < 42 + weightChange G U₁ at hkey; omega
  have hdvd : C.k ∣ 8 := (ZMod.natCast_eq_zero_iff 8 C.k).mp
    (by push_cast; linear_combination -hboth.1 - hboth.2)
  have := C.hk; have := Nat.le_of_dvd (by omega) hdvd
  exact ⟨by rcases (by omega : C.k = 5 ∨ C.k = 6 ∨ C.k = 7 ∨ C.k = 8) with h | h | h | h <;>
    first | exact h | (rw [h] at hdvd; norm_num at hdvd), by linear_combination hboth.2⟩
private lemma false_of_k_eq_eight_cycleYStar (hG : IsMinimalCounterexample G)
    (hno1 : ∀ v : V, G.degree v ≠ 1) {C : GoodCycle G} {i : ZMod C.k} {y₁ y₂ z₁ : V}
    (hk8 : C.k = 8) (hi : i ∈ cycleYIdx C) (hj : i + 4 ∈ cycleYIdx C)
    (hy₁ : y₁ ∈ cycleY1 C) (hy₂ : y₂ ∈ cycleY1 C) (hiy₁ : G.Adj (C.vert i) y₁)
    (hjy₂ : G.Adj (C.vert (i + 4)) y₂) (hz₁A1 : z₁ ∈ setA G 1) (hy₁z₁ : G.Adj y₁ z₁) :
    False := by classical
  have hi' := (mem_cycleYIdx C i).mp hi; have hj' := (mem_cycleYIdx C (i + 4)).mp hj
  have hpi := C.pred_B1_of_adj_A2 hi'.1 hi'.2
  have hy₁B0 := mem_setB0_of_Y1 hy₁; have hy₂B0 := mem_setB0_of_Y1 hy₂
  have h8 : (8 : ZMod C.k) = 0 := by simpa [hk8] using ZMod.natCast_self C.k
  have hm1_eq : i - 1 = i + (7 : ZMod C.k) := by linear_combination -h8
  have hdisj : Disjoint (G.closedNeighborFinset (C.vert i))
      (G.closedNeighborFinset (C.vert (i + 3))) := Finset.disjoint_left.mpr fun w hw1 hw2 ↦ by
    rw [closedNeighborFinset_def, neighborFinset_vert_A2_B0 hi'.1 hy₁B0 hiy₁] at hw1
    rw [closedNeighborFinset_def, neighborFinset_vert_B1 hpi.2.2.2.2.1] at hw2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw1 hw2
    rw [show C.vert (i + 3 - 1) = C.vert (i + 2) by congr 1; ring,
      show C.vert (i + 3 + 1) = C.vert (i + 4) by congr 1; ring] at hw2
    have hne : ∀ a b : ℕ, a < 8 → b < 8 → a ≠ b →
        C.vert (i + (a : ZMod C.k)) ≠ C.vert (i + (b : ZMod C.k)) :=
      fun _ _ ha hb hab ↦ vert_add_ne C i (by omega) (by omega) hab
    have hB1 : w = C.vert (i + 3) ∨ w = C.vert (i + 2) → w ∈ setB G 1 :=
      (·.elim (· ▸ hpi.2.2.2.2.1) (· ▸ hpi.2.2.2.1))
    rcases hw1 with rfl | rfl | rfl | rfl <;> rcases hw2 with h | h | h <;> first
      | exact hne 0 4 (by omega) (by omega) (by omega) (by simpa using h)
      | exact hne 1 4 (by omega) (by omega) (by omega) (by simpa using h)
      | (rw [hm1_eq] at h; exact hne 7 3 (by omega) (by omega) (by omega) (by simpa using h))
      | (rw [hm1_eq] at h; exact hne 7 2 (by omega) (by omega) (by omega) (by simpa using h))
      | exact setA_disjoint_setB hi'.1 (hB1 (by simp [h]))
      | exact setA_disjoint_setB hi'.2 (hB1 (by simp [h]))
      | exact setA_disjoint_setB (h ▸ hj'.1) hpi.1 | exact setA_disjoint_setB (h ▸ hj'.1) hy₁B0
      | exact setB_ne_of_ne (by omega) hy₁B0 (hB1 (by simp [h]))
  let U₂ := G.closedNeighborFinset (C.vert i) ∪ G.closedNeighborFinset (C.vert (i + 3))
  have hp5A2 : C.vert (i + 5) ∈ setA G 2 := by convert hj'.2 using 2; ring
  have hcl : ∀ {w u : V}, w ∉ U₂ → u ∈ U₂ → G.Adj w u →
      (G.degree w = 2 → (u = C.vert (i - 1) ∧ w = C.vert (i - 2)) ∨ u = C.vert (i + 1) ∨
        (u = C.vert (i + 4) ∧ w = y₂)) ∧
      (G.degree w = 3 → (u = y₁ ∧ w = z₁) ∨ (u = C.vert (i + 4) ∧ w = C.vert (i + 5))) := by
    intro w u hwU huU hwu; rcases Finset.mem_union.mp huU with hu1 | hu2
    · rcases adj_outside_closedNeighbor_cycleY_block hG hno1 hi hy₁B0 hiy₁ hz₁A1 hy₁z₁
        Finset.subset_union_left hwU hu1 hwu with ⟨rfl, rfl⟩ | ⟨rfl, h2⟩ | ⟨rfl, rfl⟩
      · have := ((mem_setB G 1 _).mp hpi.2.1).1; exact ⟨fun _ ↦ .inl ⟨rfl, rfl⟩, fun _ ↦ by omega⟩
      · exact ⟨fun _ ↦ .inr (.inl rfl), fun _ ↦ by omega⟩
      · have := ((mem_setA G 1 _).mp hz₁A1).1; exact ⟨fun _ ↦ by omega, fun _ ↦ .inl ⟨rfl, rfl⟩⟩
    · rcases adj_outside_closedNeighbor_vert_B1 hpi.2.2.2.2.1
        (by convert hpi.2.2.2.1 using 2; ring) (by convert hj'.1 using 2; ring) hy₂B0
        (by convert hjy₂ using 2; ring) Finset.subset_union_right hwU hu2 hwu with
        ⟨_, h2⟩ | ⟨h1, h2 | rfl⟩
      · exact absurd (Finset.mem_union_left _ ((G.mem_closedNeighborFinset ..).mpr
          (.inr (by rw [h2]; convert C.adj_succ i using 2; ring)))) hwU
      · have hw : w = C.vert (i + 5) := by convert h2 using 2; ring
        have := ((mem_setA G 2 _).mp hp5A2).1
        exact ⟨fun _ ↦ by rw [hw] at *; omega, fun _ ↦ .inr ⟨by convert h1 using 2; ring, hw⟩⟩
      · have := ((mem_setB G 0 _).mp hy₂B0).1
        exact ⟨fun _ ↦ .inr (.inr ⟨by convert h1 using 2; ring, rfl⟩), fun _ ↦ by omega⟩
  have hnot_y₂_p1 : ¬ G.Adj y₂ (C.vert (i + 1)) := fun hadj ↦ by
    obtain ⟨j', _, _, ⟨_, z', hz'A1, _, hall⟩ | ⟨h2, _⟩⟩ :=
      cycleY_neighbor_dichotomy hG hno1 ((mem_cycleY1 C y₂).mp hy₂).1
    · have hj'eq : j' = i + 4 := (hall _ hjy₂.symm).elim (fun h ↦ (C.injective h).symm)
        (fun h ↦ absurd (h ▸ hz'A1) (setA_ne_of_ne (by omega) · hj'.1))
      rcases hall (C.vert (i + 1)) hadj with h | h <;>
        [rw [hj'eq] at h; exact setA_ne_of_ne (by omega) (h ▸ hz'A1) hi'.2]
      exact vert_add_ne C i (a := 1) (b := 4) (by omega) (by omega) (by omega) (by simpa using h)
    · exact Finset.disjoint_left.mp (cycleY_eq_union hG hno1 C).2 hy₂ h2
  have hcut1 : ∀ w : V, w ∉ U₂ → cutNeighborCount G U₂ w ≤ 1 := fun w hwU ↦ by
    rw [cutNeighborCount_def, Finset.card_le_one]; intro a ha b hb
    rw [Finset.mem_inter, mem_neighborFinset] at ha hb
    rcases hG.degree_eq_two_or_three_of_no_deg_one hno1 w with hd2 | hd3
    · rcases (hcl hwU ha.2 ha.1).1 hd2 with ⟨rfl, rfl⟩ | rfl | ⟨rfl, rfl⟩
      · rcases (hcl hwU hb.2 hb.1).1 hd2 with ⟨rfl, _⟩ | rfl | ⟨rfl, hw⟩ <;>
          [rfl; exact absurd (not_two_adj_pred_succ hG Finset.subset_union_left hwU ha.1 hb.1) id;
           exact False.elim (setB_ne_of_ne (by omega) hy₂B0 (hw ▸ hpi.2.1))]
      · rcases (hcl hwU hb.2 hb.1).1 hd2 with ⟨rfl, _⟩ | rfl | ⟨rfl, rfl⟩ <;>
          [exact absurd (not_two_adj_pred_succ hG Finset.subset_union_left hwU hb.1 ha.1) id; rfl;
           exact absurd ha.1 hnot_y₂_p1]
      · rcases (hcl hwU hb.2 hb.1).1 hd2 with ⟨rfl, hw⟩ | rfl | ⟨rfl, _⟩ <;>
          [exact False.elim (setB_ne_of_ne (by omega) hy₂B0 (hw.symm ▸ hpi.2.1));
           exact absurd hb.1 hnot_y₂_p1; rfl]
    · rcases (hcl hwU ha.2 ha.1).2 hd3 with ⟨rfl, hw1⟩ | ⟨rfl, hw1⟩ <;>
        rcases (hcl hwU hb.2 hb.1).2 hd3 with ⟨rfl, hw2⟩ | ⟨rfl, hw2⟩ <;> first
        | rfl | exact False.elim (setA_ne_of_ne (by omega) hz₁A1 ((hw1.symm.trans hw2) ▸ hp5A2))
  have hwc := weightChange_le_boundary_bound hG hno1 U₂ {y₁, C.vert (i + 4)}
    {C.vert (i - 1), C.vert (i + 1), C.vert (i + 4)} ∅ (fun w hw _ ↦ hcut1 w hw)
    (fun _ _ hw hu hwu d3 ↦ by rcases (hcl hw hu hwu).2 d3 with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp)
    (fun _ _ hw hu hwu d2 ↦ by rcases (hcl hw hu hwu).1 d2 with ⟨rfl, _⟩ | rfl | ⟨rfl, _⟩ <;> simp)
    (fun w hw _ h2 ↦ absurd (hcut1 w hw) (by omega))
  have := (card_sdiff_deg3_sub1 hG hno1 U₂ (by simp [U₂, G.mem_closedNeighborFinset]) hiy₁.symm
    ((mem_setA G 2 _).mp hi'.1).1).2.2 hy₁B0
  have := (card_sdiff_deg_le hG hno1 U₂).2 hj'.1; have := (card_sdiff_deg_le hG hno1 U₂).1 hpi.1
  have := card_sdiff_le_sub_one U₂ 2 (Finset.mem_union_right _ ((G.mem_closedNeighborFinset ..).mpr
    (.inr (by convert C.adj_pred (i + 3) using 2; ring))))
    (by convert C.adj_succ (i + 1) using 2; ring) ((mem_setB G 1 _).mp hpi.2.2.2.1).1
  have := (mem_setA G 2 _).mp hi'.2; have := (mem_setA G 2 _).mp hj'.1
  have := card_sdiff_le_sub_one U₂ 2 (by simp [U₂, G.mem_closedNeighborFinset])
    (by convert C.adj_pred (i + 4) using 2; ring) ((mem_setB G 1 _).mp hpi.2.2.2.2.1).1
  have := sum_pair_le y₁ (C.vert (i + 4)) (fun u ↦ (degreeNeighborFinset G 3 u \ U₂).card)
  have := sum_triple_le (C.vert (i - 1)) (C.vert (i + 1)) (C.vert (i + 4))
    (fun u ↦ (degreeNeighborFinset G 2 u \ U₂).card)
  rw [Finset.card_empty] at hwc; have hkey := keyLemma_pair_of_disjoint hG hdisj
  rw [(setWeight_closedNeighborFinset_of_mem hG hno1).2.2 hi'.1,
    (setWeight_closedNeighborFinset_of_mem hG hno1).1 hpi.2.2.2.2.1] at hkey
  change 22 + 17 < 28 + weightChange G U₂ at hkey; omega
/-- **Claim 2.6**: Two distinct $Y^*$-vertices do not have a common neighbor. -/
theorem not_common_neighbor_cycleYStar (hG : IsMinimalCounterexample G)
    (hno1 : ∀ v : V, G.degree v ≠ 1) (C : GoodCycle G) {z₁ z₂ v : V}
    (hz₁ : z₁ ∈ cycleYStar C) (hz₂ : z₂ ∈ cycleYStar C) (hzz : z₁ ≠ z₂)
    (hv1 : G.Adj v z₁) (hv2 : G.Adj v z₂) : False := by classical
  obtain ⟨hz₁A1, y₁, hy₁, hy₁z₁⟩ := (mem_cycleYStar C z₁).mp hz₁
  obtain ⟨hz₂A1, y₂, hy₂, hy₂z₂⟩ := (mem_cycleYStar C z₂).mp hz₂
  obtain ⟨hy₁B0, i, hi, hiy₁⟩ := (mem_cycleY C y₁).mp ((mem_cycleY1 C y₁).mp hy₁).1
  obtain ⟨hy₂B0, j, hj, hjy₂⟩ := (mem_cycleY C y₂).mp ((mem_cycleY1 C y₂).mp hy₂).1
  have hyy : y₁ ≠ y₂ := fun h ↦ by
    subst h; have hm := (mem_neighborFinset G y₁ z₂).mpr hy₂z₂
    rw [neighborFinset_eq_pair' ((mem_setB G 0 y₁).mp hy₁B0).1
      (fun e ↦ setA_ne_of_ne (by omega) hz₁A1 (e ▸ ((mem_cycleYIdx C i).mp hi).1))
      hiy₁.symm hy₁z₁, Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl <;>
      [exact setA_ne_of_ne (by omega) hz₂A1 ((mem_cycleYIdx C i).mp hi).1; exact hzz rfl]
  have hij : i ≠ j := fun h ↦ hyy (unique_setB_zero_neighbor_of_mem_setA_two hG hno1
    ((mem_cycleYIdx C i).mp hi).1 hy₁B0 hy₂B0 hiy₁ (h ▸ hjy₂))
  have hdv3 : G.degree v = 3 := (hG.degree_eq_two_or_three_of_no_deg_one hno1 v).resolve_left
    fun hd2 ↦ hyy ((unique_deg_two_neighbor_of_mem_setA_one hz₁A1 hv1.symm hd2 hy₁z₁.symm
      ((mem_setB G 0 y₁).mp hy₁B0).1).symm.trans (unique_deg_two_neighbor_of_mem_setA_one hz₂A1
      hv2.symm hd2 hy₂z₂.symm ((mem_setB G 0 y₂).mp hy₂B0).1))
  have ht3v : 2 ≤ degreeNeighborCount G 3 v := by
    have := Finset.card_le_card (show ({z₁, z₂} : Finset V) ⊆ degreeNeighborFinset G 3 v by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> rw [mem_degreeNeighborFinset] <;>
        [exact ⟨hv1, ((mem_setA G 1 _).mp hz₁A1).1⟩; exact ⟨hv2, ((mem_setA G 1 _).mp hz₂A1).1⟩])
    rwa [Finset.card_pair hzz, ← degreeNeighborCount_def] at this
  have := degreeNeighborCount_three_eq hG hno1 v
  rcases hG.mem_partition_AB hno1 v with h | h | h | h | h <;> first
    | (rw [mem_setA] at h; omega) | (rw [mem_setB] at h; omega)
    | exact not_mem_setA_zero_of_adj_cycleYStar hG hno1 hi hy₁ hiy₁ hz₁A1 hy₁z₁ hv1 h
    | (obtain ⟨hk8, rfl⟩ := k_eq_eight_of_common_neighbor_cycleYStar hG hno1 hi hj hij hy₁ hy₂ hyy
        hiy₁ hjy₂ hz₁A1 hz₂A1 hzz hy₁z₁ hy₂z₂ hv1 hv2 h
       exact false_of_k_eq_eight_cycleYStar hG hno1 hk8 hi hj hy₁ hy₂ hiy₁ hjy₂ hz₁A1 hy₁z₁)

end CommonNeighbors

/-! ### 4. Discharging, Claim 2.7, and Final Contradiction -/

section Discharging

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [G.LocallyFinite]

/-- Initial charge $\mu(u)$ assigned to each vertex $u \in X^* \cup Y^* \cup (V(G) \setminus U)$. -/
noncomputable def initialCharge (C : GoodCycle G) (u : V) : ℤ := by
  classical exact if u ∈ cycleXStar C then -3 else if u ∈ cycleYStar C then -2
    else if hu : u ∉ cycleU C then
      (vertexWeight (G.induce (cycleU C : Set V)ᶜ) ⟨u, hu⟩ : ℤ) - (vertexWeight G u : ℤ)
    else 0
/-- Final charge $\mu^*(u)$ after each $u \in X^*$ sends $-3$ across each edge of $\partial(U)$
and each $u \in Y^*$ sends $-1$ across each edge of $\partial(U)$. -/
noncomputable def finalCharge (C : GoodCycle G) (u : V) : ℤ := by
  classical exact if u ∈ cycleXStar C then -3 + 3 * (cutNeighborCount G (cycleU C)ᶜ u : ℤ)
    else if u ∈ cycleYStar C then -2 + (cutNeighborCount G (cycleU C)ᶜ u : ℤ)
    else if hu : u ∉ cycleU C then
      (vertexWeight (G.induce (cycleU C : Set V)ᶜ) ⟨u, hu⟩ : ℤ) - (vertexWeight G u : ℤ) -
        3 * (cutNeighborCount G (cycleXStar C) u : ℤ) - (cutNeighborCount G (cycleYStar C) u : ℤ)
    else 0
omit [Fintype V] [G.LocallyFinite] in
private lemma vertexWeight_induce_congr {S : Set V} (h1 h2 : (G.induce S).LocallyFinite) (v : S) :
    @vertexWeight _ (G.induce S) h1 v = @vertexWeight _ (G.induce S) h2 v := by
  simp only [vertexWeight_def, ← SimpleGraph.card_neighborSet_eq_degree, Fintype.card_eq_nat_card]
private lemma disjoint_cycleXStar_union_cycleYStar_compl [DecidableEq V] (C : GoodCycle G) :
    Disjoint (cycleXStar C ∪ cycleYStar C) (cycleU C)ᶜ := Finset.disjoint_union_left.mpr
  ⟨Finset.disjoint_left.mpr fun _ h hc ↦ Finset.mem_compl.mp hc (cycleXStar_subset_cycleU C h),
   Finset.disjoint_left.mpr fun _ h hc ↦ Finset.mem_compl.mp hc (cycleYStar_subset_cycleU C h)⟩
lemma initialCharge_of_mem_cycleXStar (C : GoodCycle G) {u : V} (hu : u ∈ cycleXStar C) :
    initialCharge C u = -3 := by classical simp [initialCharge, hu]
lemma initialCharge_of_mem_cycleYStar (C : GoodCycle G) {u : V} (hu : u ∈ cycleYStar C) :
    initialCharge C u = -2 := by
  classical simp [initialCharge, Finset.disjoint_right.mp (disjoint_cycleXStar_cycleYStar C) hu, hu]
lemma initialCharge_of_notMem_cycleU (C : GoodCycle G)
    [(G.induce (cycleU C : Set V)ᶜ).LocallyFinite] {u : V} (hu : u ∉ cycleU C) :
    initialCharge C u =
      (vertexWeight (G.induce (cycleU C : Set V)ᶜ) ⟨u, hu⟩ : ℤ) - (vertexWeight G u : ℤ) := by
  classical
  simp only [initialCharge, show u ∉ cycleXStar C from (hu <| cycleXStar_subset_cycleU C ·),
    show u ∉ cycleYStar C from (hu <| cycleYStar_subset_cycleU C ·), hu, not_false_eq_true,
    ↓reduceIte, ↓reduceDIte]; congr 2; exact vertexWeight_induce_congr _ _ _
lemma finalCharge_of_mem_cycleXStar [DecidableEq V] (C : GoodCycle G) {u : V}
    (hu : u ∈ cycleXStar C) :
    finalCharge C u = -3 + 3 * (cutNeighborCount G (cycleU C)ᶜ u : ℤ) := by classical
  simp only [finalCharge, hu, ↓reduceIte]
  congr 3; rw [cutNeighborCount_def, cutNeighborCount_def]; congr 2; ext w; simp
lemma finalCharge_of_mem_cycleYStar [DecidableEq V] (C : GoodCycle G) {u : V}
    (hu : u ∈ cycleYStar C) :
    finalCharge C u = -2 + (cutNeighborCount G (cycleU C)ᶜ u : ℤ) := by classical
  simp only [finalCharge, Finset.disjoint_right.mp (disjoint_cycleXStar_cycleYStar C) hu, hu,
    ↓reduceIte]; congr 2; rw [cutNeighborCount_def, cutNeighborCount_def]; congr 2; ext w; simp
lemma finalCharge_of_notMem_cycleU (C : GoodCycle G)
    [(G.induce (cycleU C : Set V)ᶜ).LocallyFinite] {u : V} (hu : u ∉ cycleU C) :
    finalCharge C u =
      (vertexWeight (G.induce (cycleU C : Set V)ᶜ) ⟨u, hu⟩ : ℤ) - (vertexWeight G u : ℤ) -
        3 * (cutNeighborCount G (cycleXStar C) u : ℤ) -
          (cutNeighborCount G (cycleYStar C) u : ℤ) := by classical
  simp only [finalCharge, show u ∉ cycleXStar C from (hu <| cycleXStar_subset_cycleU C ·),
    show u ∉ cycleYStar C from (hu <| cycleYStar_subset_cycleU C ·), hu, not_false_eq_true,
    ↓reduceIte, ↓reduceDIte]; congr 4; exact vertexWeight_induce_congr _ _ _
/-- The discharging rule preserves total charge over $X^* \cup Y^* \cup (V(G) \setminus U)$. -/
theorem sum_finalCharge_eq_sum_initialCharge [DecidableEq V] (C : GoodCycle G) :
    ∑ u ∈ cycleXStar C ∪ cycleYStar C ∪ (cycleU C)ᶜ, finalCharge C u =
      ∑ u ∈ cycleXStar C ∪ cycleYStar C ∪ (cycleU C)ᶜ, initialCharge C u := by classical
  rw [Finset.sum_union (disjoint_cycleXStar_union_cycleYStar_compl C),
    Finset.sum_union (disjoint_cycleXStar_cycleYStar C),
    Finset.sum_union (disjoint_cycleXStar_union_cycleYStar_compl C),
    Finset.sum_union (disjoint_cycleXStar_cycleYStar C),
    Finset.sum_congr (s₁ := cycleXStar C) rfl (g := fun u ↦ initialCharge C u +
      3 * (cutNeighborCount G (cycleU C)ᶜ u : ℤ)) fun u hu ↦ by
        rw [finalCharge_of_mem_cycleXStar C hu, initialCharge_of_mem_cycleXStar C hu],
    Finset.sum_congr (s₁ := cycleYStar C) rfl (g := fun u ↦ initialCharge C u +
      (cutNeighborCount G (cycleU C)ᶜ u : ℤ)) fun u hu ↦ by
        rw [finalCharge_of_mem_cycleYStar C hu, initialCharge_of_mem_cycleYStar C hu],
    Finset.sum_congr (s₁ := (cycleU C)ᶜ) rfl (g := fun u ↦ initialCharge C u -
      3 * (cutNeighborCount G (cycleXStar C) u : ℤ) - (cutNeighborCount G (cycleYStar C) u : ℤ))
      fun u hu ↦ by rw [finalCharge_of_notMem_cycleU C (Finset.mem_compl.mp hu),
        initialCharge_of_notMem_cycleU C (Finset.mem_compl.mp hu)]]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have h1 : ∑ u ∈ cycleXStar C, (cutNeighborCount G (cycleU C)ᶜ u : ℤ) =
      ∑ u ∈ (cycleU C)ᶜ, (cutNeighborCount G (cycleXStar C) u : ℤ) :=
    by exact_mod_cast sum_cutNeighborCount_symm (cycleXStar C) (cycleU C)ᶜ
  have h2 : ∑ u ∈ cycleYStar C, (cutNeighborCount G (cycleU C)ᶜ u : ℤ) =
      ∑ u ∈ (cycleU C)ᶜ, (cutNeighborCount G (cycleYStar C) u : ℤ) :=
    by exact_mod_cast sum_cutNeighborCount_symm (cycleYStar C) (cycleU C)ᶜ
  linarith
/-- The total initial charge is strictly positive by the Key Lemma inequality `\eqref{eq:C}`. -/
theorem zero_lt_sum_initialCharge [DecidableEq V] (hG : IsMinimalCounterexample G)
    (hno1 : ∀ v : V, G.degree v ≠ 1) (C : GoodCycle G) :
    0 < ∑ u ∈ cycleXStar C ∪ cycleYStar C ∪ (cycleU C)ᶜ, initialCharge C u := by classical
  rw [Finset.sum_union (disjoint_cycleXStar_union_cycleYStar_compl C),
    Finset.sum_union (disjoint_cycleXStar_cycleYStar C),
    Finset.sum_congr rfl (g := fun _ ↦ (-3 : ℤ)) fun _ h ↦ initialCharge_of_mem_cycleXStar C h,
    Finset.sum_congr rfl (g := fun _ ↦ (-2 : ℤ)) fun _ h ↦ initialCharge_of_mem_cycleYStar C h,
    Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul,
    show ∑ u ∈ (cycleU C)ᶜ, initialCharge C u = (weightChange G (cycleU C) : ℤ) by
      rw [weightChange_eq_sum_induce_compl G (cycleU C), Nat.cast_sum,
        (Finset.sum_bij (fun (w : ↑(cycleU C : Set V)ᶜ) _ ↦ w.1)
          (fun w _ ↦ Finset.mem_compl.mpr w.2) (fun _ _ _ _ h ↦ Subtype.ext h)
          (fun u hu ↦ ⟨⟨u, Finset.mem_compl.mp hu⟩, Finset.mem_univ _, rfl⟩)
          fun _ _ ↦ rfl).symm]
      refine Finset.sum_congr rfl fun ⟨w, hw⟩ _ ↦ ?_
      dsimp only; rw [initialCharge_of_notMem_cycleU C hw]
      have := induce_compl_degree_add_cutNeighborCount G (cycleU C) ⟨w, hw⟩
      have := (isSubcubic_def G).mp hG.isSubcubic w
      have : vertexWeight G w ≤ vertexWeight (G.induce (cycleU C : Set V)ᶜ) ⟨w, hw⟩ := by
        have : (G.induce (cycleU C : Set V)ᶜ).degree ⟨w, hw⟩ ≤ G.degree w := by dsimp at *; omega
        rw [vertexWeight_def, vertexWeight_def]; interval_cases G.degree w <;>
          interval_cases (G.induce (cycleU C : Set V)ᶜ).degree ⟨w, hw⟩ <;> simp at *
      omega]
  have := three_mul_card_XStar_add_two_mul_card_YStar_lt_weightChange hG hno1 C; omega
/-- **Claim 2.7**: Every vertex in $X^* \cup Y^* \cup (V(G) \setminus U)$
has non-positive final charge. -/
theorem finalCharge_le_zero [DecidableEq V] (hG : IsMinimalCounterexample G)
    (hno1 : ∀ v : V, G.degree v ≠ 1) (C : GoodCycle G) :
    ∀ v ∈ cycleXStar C ∪ cycleYStar C ∪ (cycleU C)ᶜ, finalCharge C v ≤ 0 := by classical
  intro v hv; rcases Finset.mem_union.mp hv with hvXY | hvU
  · rcases Finset.mem_union.mp hvXY with hvX | hvY
    · rw [finalCharge_of_mem_cycleXStar C hvX]
      have := cutNeighborCount_compl_le_one_of_mem_cycleXStar C hvX; omega
    · rw [finalCharge_of_mem_cycleYStar C hvY]
      have := cutNeighborCount_compl_le_two_of_mem_cycleYStar C hvY; omega
  · have hnvU : v ∉ cycleU C := Finset.mem_compl.mp hvU
    rw [finalCharge_of_notMem_cycleU C hnvU]
    set a := cutNeighborCount G (cycleXStar C) v; set b := cutNeighborCount G (cycleYStar C) v
    have hcut_eq : cutNeighborCount G (cycleU C) v = a + b := by
      rw [cutNeighborCount_def, show a = _ from cutNeighborCount_def ..,
        show b = _ from cutNeighborCount_def .., ← Finset.card_union_of_disjoint
          (Finset.disjoint_left.mpr fun u h1 h2 ↦ Finset.disjoint_left.mp
            (disjoint_cycleXStar_cycleYStar C) (Finset.mem_inter.mp h1).2
            (Finset.mem_inter.mp h2).2)]
      congr 1; ext u; simp only [Finset.mem_inter, Finset.mem_union, mem_neighborFinset]
      exact ⟨fun ⟨h, huU⟩ ↦ (mem_cycleXStar_or_cycleYStar_of_adj_compl hG hno1 C huU hnvU
          h.symm).imp (⟨h, ·⟩) (⟨h, ·⟩),
        fun h ↦ h.elim (fun ⟨h, hX⟩ ↦ ⟨h, cycleXStar_subset_cycleU C hX⟩)
          fun ⟨h, hY⟩ ↦ ⟨h, cycleYStar_subset_cycleU C hY⟩⟩
    have hdeg := induce_compl_degree_add_cutNeighborCount G (cycleU C) ⟨v, hnvU⟩
    dsimp only at hdeg; have hle_deg : a + b ≤ G.degree v := by omega
    rw [vertexWeight_def, vertexWeight_def, show (G.induce (cycleU C : Set V)ᶜ).degree ⟨v, hnvU⟩ =
      G.degree v - (a + b) by omega]
    by_cases hb0 : b = 0
    · rw [hb0] at hle_deg ⊢; simp only [add_zero, Nat.cast_zero, sub_zero]
      rcases hG.degree_eq_two_or_three_of_no_deg_one hno1 v with hd2 | hd3
      · rw [hd2] at hle_deg ⊢
        rcases (by omega : a = 0 ∨ a = 1 ∨ a = 2) with ha | ha | ha <;> [simp [ha]; simp [ha]; skip]
        obtain ⟨x₁, hx₁, x₂, hx₂, hne⟩ := Finset.one_lt_card.mp
          (by rw [← cutNeighborCount_def]; omega : 1 < (G.neighborFinset v ∩ cycleXStar C).card)
        rw [Finset.mem_inter, mem_neighborFinset] at hx₁ hx₂
        have := degree_eq_three_of_common_neighbor_cycleXStar hG hno1 C hx₁.2 hx₂.2 hne
          (fun h ↦ hnvU (cycleVerts_subset_cycleU C h)) hx₁.1 hx₂.1; omega
      · rw [hd3] at hle_deg ⊢; have : a ≤ 3 := by omega
        interval_cases a <;> simp
    · obtain ⟨z, hz⟩ := Finset.card_pos.mp
        (by rw [← cutNeighborCount_def]; omega : 0 < (G.neighborFinset v ∩ cycleYStar C).card)
      rw [Finset.mem_inter, mem_neighborFinset] at hz
      have hb1 : b = 1 := le_antisymm (by
        rw [show b = _ from cutNeighborCount_def .., Finset.card_le_one]; intro z₁ h1 z₂ h2
        by_contra hne; rw [Finset.mem_inter, mem_neighborFinset] at h1 h2
        exact not_common_neighbor_cycleYStar hG hno1 C h1.2 h2.2 hne h1.1 h2.1) (by omega)
      have hdv3 : G.degree v = 3 := (hG.degree_eq_two_or_three_of_no_deg_one hno1 v).resolve_left
        fun hd2 ↦ let ⟨hzA1, y, hy1, hyz⟩ := (mem_cycleYStar C z).mp hz.2
          hnvU ((unique_deg_two_neighbor_of_mem_setA_one hzA1 hz.1.symm hd2 hyz.symm
            ((mem_setB G 0 y).mp (mem_setB0_of_Y1 hy1)).1) ▸ (mem_cycleU C y).mpr
              (.inl (.inr ((mem_cycleY1 C y).mp hy1).1)))
      rw [hb1, hdv3] at hle_deg ⊢
      rcases (by omega : a = 0 ∨ a = 1 ∨ a = 2) with ha | ha | ha <;> [simp [ha]; simp [ha]; skip]
      obtain ⟨x₁, hx₁, x₂, hx₂, hxne⟩ := Finset.one_lt_card.mp
        (by rw [← cutNeighborCount_def]; omega : 1 < (G.neighborFinset v ∩ cycleXStar C).card)
      rw [Finset.mem_inter, mem_neighborFinset] at hx₁ hx₂
      have hxA2 : ∀ {x}, x ∈ cycleXStar C → x ∈ setA G 2 := fun hx ↦
        let ⟨⟨r, hr, e⟩, _⟩ := (mem_cycleXStar C _).mp hx; e ▸ ((mem_cycleXIdx C r).mp hr).2.1
      have hx₁A2 := hxA2 hx₁.2; have hx₂A2 := hxA2 hx₂.2
      have hzA1 := ((mem_cycleYStar C z).mp hz.2).1
      have hnv := neighborFinset_eq_triple' hdv3 hxne
        (fun h ↦ setA_ne_of_ne (by omega) hzA1 (h ▸ hx₁A2))
        (fun h ↦ setA_ne_of_ne (by omega) hzA1 (h ▸ hx₂A2)) hx₁.1 hx₂.1 hz.1
      exact absurd hx₁.1 (hG.not_adj_setA_zero_setA_two hno1 ((mem_setA G 0 v).mpr
        ⟨hdv3, degreeNeighborCount_eq_zero_of_forall fun w hvw ↦ by
          have hm := (mem_neighborFinset G v w).mpr hvw
          rw [hnv, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with rfl | rfl | rfl <;>
            [have := ((mem_setA G 2 _).mp hx₁A2).1; have := ((mem_setA G 2 _).mp hx₂A2).1;
             have := ((mem_setA G 1 _).mp hzA1).1] <;> omega⟩) hx₁A2)
/-- A minimal counterexample with no degree-$1$ vertices cannot exist (combining the existence of a
good cycle, the Key Lemma inequality, and the discharging argument). -/
theorem IsMinimalCounterexample.false_of_no_deg_one (hG : IsMinimalCounterexample G)
    (hno1 : ∀ v : V, G.degree v ≠ 1) : False := by classical
  obtain ⟨C⟩ := hG.exists_goodCycle hno1; have hpos := zero_lt_sum_initialCharge hG hno1 C
  rw [← sum_finalCharge_eq_sum_initialCharge C] at hpos
  have := Finset.sum_nonpos (finalCharge_le_zero hG hno1 C); omega

end Discharging

end Papers.arxiv_2112_11720
