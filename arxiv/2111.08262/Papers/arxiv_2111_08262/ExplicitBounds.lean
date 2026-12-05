module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthias Christandl, Omar Fawzi, Hoang Ta,
   Jeroen Zuiddam, "Larger Corner-Free Sets from Combinatorial Degenerations", arXiv:2111.08262,
   https://arxiv.org/abs/2111.08262, DOI: https://doi.org/10.4230/LIPIcs.ITCS.2022.48. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_08262.CombDegeneration
public import Papers.arxiv_2111_08262.CornerDefs

/-!
# Explicit Combinatorial Degeneration Lower Bounds over `\mathbb{F}_3` and `\mathbb{F}_2`

This module formalizes the explicit integer-programming combinatorial degeneration lower bounds
of Section 2.3 (L1274–1611) of Christandl, Fawzi, Ta, and Zuiddam (`arXiv:2111.08262v1`):

* Theorem 25 (`\label{cor:lower_F3}`, L1274–1313): `\beta(H_{\cor,\mathbb{F}_3}) \ge 7` and
  `\Theta(H_{\cor,\mathbb{F}_3}) \ge 7`.
* Theorem 26 (`\label{cor:lower_sqrt10}`, L1318–1611):
  `\beta(H_{\cor,\mathbb{F}_2}^{\boxtimes 2}) \ge 11`,
  `\beta(H_{\cor,\mathbb{F}_2}^{\boxtimes 3}) \ge 39`, and
  `\Theta(H_{\cor,\mathbb{F}_2}) \ge 39^{1/3}`.

## Main declarations

* `Papers.arxiv_2111_08262.isLoopless_cornerHypergraph` and
  `Papers.arxiv_2111_08262.isLoopless_f2CornerHypergraphFin4`: looplessness of corner
  hypergraphs.
* `Papers.arxiv_2111_08262.f3VertexEquiv`, `Papers.arxiv_2111_08262.f3Subset`,
  `Papers.arxiv_2111_08262.f3Weight`,
  `Papers.arxiv_2111_08262.isCombDegeneration_f3Subset`,
  `Papers.arxiv_2111_08262.seven_le_combDegenNum_cornerHypergraph_zmod3`,
  `Papers.arxiv_2111_08262.seven_le_shannonCapacity_cornerHypergraph_zmod3`: Theorem 25.
* `Papers.arxiv_2111_08262.f2n2Subset`, `Papers.arxiv_2111_08262.f2n2Weight`,
  `Papers.arxiv_2111_08262.eleven_le_combDegenNum_cornerHypergraph_zmod2_strongPow_two`:
  Theorem 26 (`n = 2`).
* `Papers.arxiv_2111_08262.f2n3Subset`, `Papers.arxiv_2111_08262.f2n3Weight`,
  `Papers.arxiv_2111_08262.thirtyNine_le_combDegenNum_cornerHypergraph_zmod2_strongPow_three`,
  `Papers.arxiv_2111_08262.rpow_thirtyNine_le_shannonCapacity_cornerHypergraph_zmod2`:
  Theorem 26 (`n = 3` and Shannon capacity corollary).

## Source correspondence

* `larger-corner-free-sets-itcs-arxiv.tex`, Section 2.3: Theorem 25 (`\label{cor:lower_F3}`,
  L1274–1313) and Theorem 26 (`\label{cor:lower_sqrt10}`, L1318–1611).
-/

public section

namespace Papers.arxiv_2111_08262

/-! ### Looplessness of corner hypergraphs -/

/-- Every corner hypergraph `cornerHypergraph G` is loopless. -/
theorem isLoopless_cornerHypergraph (G : Type*) [AddCommGroup G] :
    (cornerHypergraph G).IsLoopless := by
  rw [DirectedHypergraph.isLoopless_iff]
  rintro ⟨g₁, g₂⟩ he
  rw [mem_cornerHypergraph_edges_iff] at he
  rcases he with ⟨x, y, d, hd, h⟩
  have h0 : g₁ = x := congr_arg Prod.fst (congr_fun h 0)
  have h1 : g₁ = x + d := congr_arg Prod.fst (congr_fun h 1)
  have heq : x + d = x := h1.symm.trans h0
  exact hd (add_eq_left.mp heq)

/-- The `4`-vertex `\mathbb{F}_2` corner hypergraph `f2CornerHypergraphFin4` is loopless. -/
theorem isLoopless_f2CornerHypergraphFin4 : f2CornerHypergraphFin4.IsLoopless := by
  rw [DirectedHypergraph.isLoopless_iff]
  intro v hv
  rw [mem_f2CornerHypergraphFin4_edges_iff] at hv
  rcases hv with h | h | h | h
  · have h0 := congr_fun h 0
    have h1 := congr_fun h 1
    exact absurd (h0.symm.trans h1) (by decide)
  · have h0 := congr_fun h 0
    have h1 := congr_fun h 1
    exact absurd (h0.symm.trans h1) (by decide)
  · have h0 := congr_fun h 0
    have h1 := congr_fun h 1
    exact absurd (h0.symm.trans h1) (by decide)
  · have h0 := congr_fun h 0
    have h1 := congr_fun h 1
    exact absurd (h0.symm.trans h1) (by decide)

/-! ### Theorem 25: `\beta(H_{\cor, \mathbb{F}_3}) \ge 7` and `\Theta \ge 7` -/

/-- Vertex bijection `(a, b) \mapsto 3a + b` from `ZMod 3 × ZMod 3` to `Fin 9` (L1281). -/
def f3VertexEquiv : ZMod 3 × ZMod 3 ≃ Fin 9 where
  toFun p := ⟨3 * p.1.val + p.2.val, by
    have h1 := ZMod.val_lt p.1
    have h2 := ZMod.val_lt p.2
    omega⟩
  invFun i := ((i.val / 3 : ℕ), (i.val % 3 : ℕ))
  left_inv p := by
    rcases p with ⟨a, b⟩
    fin_cases a <;> fin_cases b <;> decide
  right_inv i := by
    fin_cases i <;> decide

/-- Target vertex subset `S = {0, 1, 2, 3, 4, 7, 8}` of `ZMod 3 × ZMod 3` (L1290). -/
def f3Subset : Finset (ZMod 3 × ZMod 3) :=
  {(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (2, 1), (2, 2)}

@[simp]
lemma card_f3Subset : f3Subset.card = 7 := by
  decide

lemma image_f3VertexEquiv_f3Subset :
    f3Subset.image f3VertexEquiv = ({0, 1, 2, 3, 4, 7, 8} : Finset (Fin 9)) := by
  decide

/-- Degeneration weight table indexed by `Fin 9` for Theorem 25 (L1300–1309). -/
def f3WeightFin9 : Fin 9 → Fin 3 → ℤ
  | 0 => ![-5, 1, 4]
  | 1 => ![-5, 4, 1]
  | 2 => ![-5, 1, 4]
  | 3 => ![-5, 5, 0]
  | 4 => ![-3, 2, 1]
  | 5 => ![-1, 5, 5]
  | 6 => ![-1, 5, 5]
  | 7 => ![-3, 2, 1]
  | 8 => ![-5, 5, 0]

/-- Degeneration weights `u_1, u_2, u_3 : ZMod 3 × ZMod 3 → ℤ` from the table L1300–1309. -/
def f3Weight (i : Fin 3) (p : ZMod 3 × ZMod 3) : ℤ :=
  f3WeightFin9 (f3VertexEquiv p) i

lemma f3Weight_def (i : Fin 3) (p : ZMod 3 × ZMod 3) :
    f3Weight i p = f3WeightFin9 (f3VertexEquiv p) i := by
  rfl

private lemma f3Weight_corner_pos (g₁ g₂ d : ZMod 3) (hd : d ≠ 0) :
    0 < f3Weight 0 (g₁, g₂) + f3Weight 1 (g₁ + d, g₂) + f3Weight 2 (g₁, g₂ + d) := by
  revert g₁ g₂ d hd
  decide

private lemma f3Weight_diag_not_mem_pos (v : ZMod 3 × ZMod 3) (hv : v ∉ f3Subset) :
    0 < f3Weight 0 v + f3Weight 1 v + f3Weight 2 v := by
  revert v hv
  decide

private lemma f3Weight_diag_mem_eq_zero (v : ZMod 3 × ZMod 3) (hv : v ∈ f3Subset) :
    f3Weight 0 v + f3Weight 1 v + f3Weight 2 v = 0 := by
  revert v hv
  decide

/-- Explicit combinatorial degeneration witness for Theorem 25 (`\label{cor:lower_F3}`). -/
theorem isCombDegeneration_f3Subset :
    IsCombDegeneration (cornerHypergraph (ZMod 3)).adjSupport
      (diagTuples 3 (f3Subset : Set (ZMod 3 × ZMod 3))) := by
  rw [isCombDegeneration_iff]
  refine ⟨?_, f3Weight, ?_, ?_⟩
  · intro e he
    obtain ⟨v, -, rfl⟩ := mem_diagTuples_iff.mp he
    exact (DirectedHypergraph.mem_adjSupport_iff).mpr (Or.inr ⟨v, rfl⟩)
  · rintro e ⟨heΨ, heΦ⟩
    rcases (DirectedHypergraph.mem_adjSupport_iff).mp heΨ with heE | ⟨v, rfl⟩
    · rw [mem_cornerHypergraph_edges_iff] at heE
      rcases heE with ⟨g₁, g₂, d, hd, rfl⟩
      simpa [Fin.sum_univ_three] using f3Weight_corner_pos g₁ g₂ d hd
    · have hv : v ∉ f3Subset := fun h ↦ heΦ (mem_diagTuples_iff.mpr ⟨v, h, rfl⟩)
      simpa [Fin.sum_univ_three] using f3Weight_diag_not_mem_pos v hv
  · intro e he
    obtain ⟨v, hv, rfl⟩ := mem_diagTuples_iff.mp he
    simpa [Fin.sum_univ_three] using f3Weight_diag_mem_eq_zero v (Finset.mem_coe.mp hv)

/-- Theorem 25 first claim (`\label{cor:lower_F3}`, L1276):
`\beta(H_{\cor, \mathbb{F}_3}) \ge 7`. -/
theorem seven_le_combDegenNum_cornerHypergraph_zmod3 :
    7 ≤ combDegenNum (cornerHypergraph (ZMod 3)) := by
  simpa only [card_f3Subset] using card_le_combDegenNum isCombDegeneration_f3Subset

/-- Theorem 25 second claim (`\label{cor:lower_F3}`, L1276):
`\Theta(H_{\cor, \mathbb{F}_3}) \ge 7`. -/
theorem seven_le_shannonCapacity_cornerHypergraph_zmod3 :
    (7 : ℝ) ≤ (cornerHypergraph (ZMod 3)).shannonCapacity := by
  have h := shannonCapacity_ge_of_combDegeneration (cornerHypergraph (ZMod 3))
    (fun s _ ↦ DirectedHypergraph.isLoopless_iff.mp (isLoopless_cornerHypergraph (ZMod 3)) s)
    isCombDegeneration_f3Subset
  simpa only [card_f3Subset, Nat.cast_ofNat] using h

/-! ### Shared support parametrization for powers of `f2CornerHypergraphFin4` -/

private def f2AdjTriple : Fin 8 → Fin 3 → Fin 4
  | 0 => ![0, 0, 0]
  | 1 => ![1, 1, 1]
  | 2 => ![2, 2, 2]
  | 3 => ![3, 3, 3]
  | 4 => ![0, 2, 1]
  | 5 => ![1, 3, 0]
  | 6 => ![2, 0, 3]
  | 7 => ![3, 1, 2]

private lemma f2AdjTriple_cast (x : Fin 4) :
    f2AdjTriple ⟨x.1, by omega⟩ = fun _ ↦ x := by
  ext i
  revert x i
  decide

private lemma mem_f2AdjSupport_iff_exists {e : Fin 3 → Fin 4} :
    e ∈ f2CornerHypergraphFin4.adjSupport ↔ ∃ t : Fin 8, e = f2AdjTriple t := by
  rw [DirectedHypergraph.mem_adjSupport_iff, mem_f2CornerHypergraphFin4_edges_iff]
  constructor
  · rintro ((rfl | rfl | rfl | rfl) | ⟨v, rfl⟩)
    · exact ⟨4, rfl⟩
    · exact ⟨5, rfl⟩
    · exact ⟨6, rfl⟩
    · exact ⟨7, rfl⟩
    · match v with
      | 0 => exact ⟨0, by ext i; match i with | 0 | 1 | 2 => rfl⟩
      | 1 => exact ⟨1, by ext i; match i with | 0 | 1 | 2 => rfl⟩
      | 2 => exact ⟨2, by ext i; match i with | 0 | 1 | 2 => rfl⟩
      | 3 => exact ⟨3, by ext i; match i with | 0 | 1 | 2 => rfl⟩
  · rintro ⟨t, rfl⟩
    match t with
    | 0 => exact Or.inr ⟨0, by ext i; match i with | 0 | 1 | 2 => rfl⟩
    | 1 => exact Or.inr ⟨1, by ext i; match i with | 0 | 1 | 2 => rfl⟩
    | 2 => exact Or.inr ⟨2, by ext i; match i with | 0 | 1 | 2 => rfl⟩
    | 3 => exact Or.inr ⟨3, by ext i; match i with | 0 | 1 | 2 => rfl⟩
    | 4 => exact Or.inl (Or.inl rfl)
    | 5 => exact Or.inl (Or.inr (Or.inl rfl))
    | 6 => exact Or.inl (Or.inr (Or.inr (Or.inl rfl)))
    | 7 => exact Or.inl (Or.inr (Or.inr (Or.inr rfl)))

/-! ### Theorem 26, Part 1 (`n = 2`): `\beta(H_{\cor, \mathbb{F}_2}^{\boxtimes 2}) \ge 11` -/

/-- Membership and weight table for Theorem 26 (`n = 2`, L1414–1437). -/
def f2n2Row : Fin 4 → Fin 4 → Bool × ℤ × ℤ × ℤ
  | 0, 0 => (true, -10, 0, 10)
  | 0, 1 => (true, -10, 0, 10)
  | 0, 2 => (false, 10, 1, -1)
  | 0, 3 => (false, 10, 1, 1)
  | 1, 0 => (true, -10, 0, 10)
  | 1, 1 => (false, -8, 10, 10)
  | 1, 2 => (true, 7, 3, -10)
  | 1, 3 => (true, 1, 5, -6)
  | 2, 0 => (true, -5, 1, 4)
  | 2, 1 => (true, -6, 1, 5)
  | 2, 2 => (true, 9, 1, -10)
  | 2, 3 => (false, 10, 3, -7)
  | 3, 0 => (false, -3, 1, 10)
  | 3, 1 => (true, -8, 1, 7)
  | 3, 2 => (true, 8, 1, -9)
  | 3, 3 => (true, 9, -1, -8)

/-- Size-`11` subset `S` of `Fin 2 → Fin 4` for Theorem 26 (`n = 2`, L1414). -/
def f2n2Subset : Finset (Fin 2 → Fin 4) :=
  Finset.univ.filter fun v ↦ (f2n2Row (v 0) (v 1)).1 = true

@[simp]
lemma mem_f2n2Subset_iff {v : Fin 2 → Fin 4} :
    v ∈ f2n2Subset ↔ (f2n2Row (v 0) (v 1)).1 = true := by
  simp [f2n2Subset]

lemma f2n2Subset_eq :
    f2n2Subset = {![0, 0], ![0, 1], ![1, 0], ![1, 2], ![1, 3], ![2, 0], ![2, 1],
      ![2, 2], ![3, 1], ![3, 2], ![3, 3]} := by
  decide

@[simp]
lemma card_f2n2Subset : f2n2Subset.card = 11 := by
  decide

/-- Degeneration weights `u_1, u_2, u_3 : (Fin 2 → Fin 4) → ℤ` from L1422–1437. -/
def f2n2Weight (i : Fin 3) (v : Fin 2 → Fin 4) : ℤ :=
  let r := f2n2Row (v 0) (v 1)
  match i with
  | 0 => r.2.1
  | 1 => r.2.2.1
  | 2 => r.2.2.2

lemma f2n2Weight_def (i : Fin 3) (v : Fin 2 → Fin 4) :
    f2n2Weight i v =
      match i with
      | 0 => (f2n2Row (v 0) (v 1)).2.1
      | 1 => (f2n2Row (v 0) (v 1)).2.2.1
      | 2 => (f2n2Row (v 0) (v 1)).2.2.2 := by
  rfl

private def checkF2n2Pair (t0 t1 : Fin 8) : Bool :=
  let a0 := f2AdjTriple t0 0
  let b0 := f2AdjTriple t1 0
  let a1 := f2AdjTriple t0 1
  let b1 := f2AdjTriple t1 1
  let a2 := f2AdjTriple t0 2
  let b2 := f2AdjTriple t1 2
  let r0 := f2n2Row a0 b0
  let r1 := f2n2Row a1 b1
  let r2 := f2n2Row a2 b2
  let s : ℤ := r0.2.1 + r1.2.2.1 + r2.2.2.2
  let isDiagInS : Bool := (a0 == a1 && a1 == a2) && (b0 == b1 && b1 == b2) && r0.1
  if isDiagInS then decide (s = 0) else decide (0 < s)

private def checkF2n2Slice (t0 : Fin 8) : Bool :=
  (List.finRange 8).all fun t1 ↦ checkF2n2Pair t0 t1

private lemma checkF2n2Slice_eq_true (t0 : Fin 8) : checkF2n2Slice t0 = true := by
  fin_cases t0 <;> decide

private lemma checkF2n2Pair_eq_true (t0 t1 : Fin 8) : checkF2n2Pair t0 t1 = true := by
  have h := checkF2n2Slice_eq_true t0
  simp only [checkF2n2Slice, List.all_eq_true] at h
  exact h t1 (List.mem_finRange t1)

private lemma f2n2Pair_sound (t0 t1 : Fin 8) :
    let e : Fin 3 → Fin 2 → Fin 4 := fun i j ↦ f2AdjTriple (![t0, t1] j) i
    (e ∈ diagTuples 3 (f2n2Subset : Set (Fin 2 → Fin 4)) →
      ∑ i : Fin 3, f2n2Weight i (e i) = 0) ∧
    (e ∉ diagTuples 3 (f2n2Subset : Set (Fin 2 → Fin 4)) →
      0 < ∑ i : Fin 3, f2n2Weight i (e i)) := by
  intro e
  have hchk := checkF2n2Pair_eq_true t0 t1
  dsimp only [checkF2n2Pair] at hchk
  have hsum : ∑ i : Fin 3, f2n2Weight i (e i) =
      (f2n2Row (f2AdjTriple t0 0) (f2AdjTriple t1 0)).2.1 +
      (f2n2Row (f2AdjTriple t0 1) (f2AdjTriple t1 1)).2.2.1 +
      (f2n2Row (f2AdjTriple t0 2) (f2AdjTriple t1 2)).2.2.2 := by
    simp [Fin.sum_univ_three, f2n2Weight, e]
  rw [hsum]
  by_cases hdiag :
      ((f2AdjTriple t0 0 == f2AdjTriple t0 1 && f2AdjTriple t0 1 == f2AdjTriple t0 2) &&
        (f2AdjTriple t1 0 == f2AdjTriple t1 1 && f2AdjTriple t1 1 == f2AdjTriple t1 2) &&
        (f2n2Row (f2AdjTriple t0 0) (f2AdjTriple t1 0)).1) = true
  · have he_mem : e ∈ diagTuples 3 (f2n2Subset : Set (Fin 2 → Fin 4)) := by
      simp only [Bool.and_eq_true, beq_iff_eq] at hdiag
      rcases hdiag with ⟨⟨⟨ha01, ha12⟩, ⟨hb01, hb12⟩⟩, hr0⟩
      refine mem_diagTuples_iff.mpr ⟨e 0, ?_, ?_⟩
      · simp only [Finset.mem_coe, mem_f2n2Subset_iff]
        simpa [e] using hr0
      · ext i j
        fin_cases i <;> fin_cases j <;> simp [e, ha01, ha12, hb01, hb12]
    simp only [hdiag, ↓reduceIte, decide_eq_true_eq] at hchk
    exact ⟨fun _ ↦ hchk, fun hnot ↦ False.elim (hnot he_mem)⟩
  · have he_not : e ∉ diagTuples 3 (f2n2Subset : Set (Fin 2 → Fin 4)) := by
      intro hmem
      obtain ⟨v, hv, hev⟩ := mem_diagTuples_iff.mp hmem
      have h0 : e 0 = v := congr_fun hev 0
      have h1 : e 1 = v := congr_fun hev 1
      have h2 : e 2 = v := congr_fun hev 2
      have ha01 : f2AdjTriple t0 0 = f2AdjTriple t0 1 :=
        (congr_fun h0 0).trans (congr_fun h1 0).symm
      have ha12 : f2AdjTriple t0 1 = f2AdjTriple t0 2 :=
        (congr_fun h1 0).trans (congr_fun h2 0).symm
      have hb01 : f2AdjTriple t1 0 = f2AdjTriple t1 1 :=
        (congr_fun h0 1).trans (congr_fun h1 1).symm
      have hb12 : f2AdjTriple t1 1 = f2AdjTriple t1 2 :=
        (congr_fun h1 1).trans (congr_fun h2 1).symm
      have hr0 : (f2n2Row (f2AdjTriple t0 0) (f2AdjTriple t1 0)).1 = true := by
        have hv' := mem_f2n2Subset_iff.mp (Finset.mem_coe.mp hv)
        simpa [e, ← h0] using hv'
      apply hdiag
      simp [← ha01, ← ha12, ← hb01, ← hb12, hr0]
    simp only [hdiag, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hchk
    exact ⟨fun hmem ↦ False.elim (he_not hmem), fun _ ↦ hchk⟩

/-- Combinatorial degeneration witness on `f2CornerHypergraphFin4.strongPow 2` (Theorem 26,
L1414–1439). -/
theorem isCombDegeneration_f2n2Subset :
    IsCombDegeneration (f2CornerHypergraphFin4.strongPow 2).adjSupport
      (diagTuples 3 (f2n2Subset : Set (Fin 2 → Fin 4))) := by
  rw [isCombDegeneration_iff]
  refine ⟨?_, f2n2Weight, ?_, ?_⟩
  · intro e he
    obtain ⟨v, -, rfl⟩ := mem_diagTuples_iff.mp he
    exact (DirectedHypergraph.mem_adjSupport_iff).mpr (Or.inr ⟨v, rfl⟩)
  · rintro e ⟨heΨ, heΦ⟩
    rw [DirectedHypergraph.mem_strongPow_adjSupport_iff (by decide)] at heΨ
    obtain ⟨t0, ht0⟩ := mem_f2AdjSupport_iff_exists.mp (heΨ 0)
    obtain ⟨t1, ht1⟩ := mem_f2AdjSupport_iff_exists.mp (heΨ 1)
    have he_eq : e = fun i j ↦ f2AdjTriple (![t0, t1] j) i := by
      funext i j
      match j with
      | 0 => exact congr_fun ht0 i
      | 1 => exact congr_fun ht1 i
    rw [he_eq]
    exact (f2n2Pair_sound t0 t1).2 (he_eq ▸ heΦ)
  · intro e he
    obtain ⟨v, hv, rfl⟩ := mem_diagTuples_iff.mp he
    let t0 : Fin 8 := ⟨(v 0).1, by omega⟩
    let t1 : Fin 8 := ⟨(v 1).1, by omega⟩
    have he_eq : (fun (_ : Fin 3) ↦ v) = fun i j ↦ f2AdjTriple (![t0, t1] j) i := by
      funext i j
      match j with
      | 0 => exact (congr_fun (f2AdjTriple_cast (v 0)) i).symm
      | 1 => exact (congr_fun (f2AdjTriple_cast (v 1)) i).symm
    rw [he_eq]
    exact (f2n2Pair_sound t0 t1).1 (he_eq ▸ mem_diagTuples_iff.mpr ⟨v, hv, rfl⟩)

/-- Theorem 26 first bound (`\label{cor:lower_sqrt10}`, L1322):
`\beta(H_{\cor, \mathbb{F}_2}^{\boxtimes 2}) \ge 11`. -/
theorem eleven_le_combDegenNum_f2CornerHypergraphFin4_strongPow_two :
    11 ≤ combDegenNum (f2CornerHypergraphFin4.strongPow 2) := by
  simpa only [card_f2n2Subset] using card_le_combDegenNum isCombDegeneration_f2n2Subset

/-- Theorem 26 first bound on `cornerHypergraph (ZMod 2)` (`\label{cor:lower_sqrt10}`, L1322):
`\beta(H_{\cor, \mathbb{F}_2}^{\boxtimes 2}) \ge 11`. -/
theorem eleven_le_combDegenNum_cornerHypergraph_zmod2_strongPow_two :
    11 ≤ combDegenNum ((cornerHypergraph (ZMod 2)).strongPow 2) := by
  rw [(cornerHypergraphZModTwoIso.strongPow 2).combDegenNum_eq]
  exact eleven_le_combDegenNum_f2CornerHypergraphFin4_strongPow_two

/-! ### Theorem 26, Part 2 (`n = 3`): `\beta(H_{\cor, \mathbb{F}_2}^{\boxtimes 3}) \ge 39` -/

/-- Membership and weight table for Theorem 26 (`n = 3`, L1528–1606). -/
def f2n3Row : Fin 4 → Fin 4 → Fin 4 → Bool × ℤ × ℤ × ℤ
  | 0, 0, 0 => (true, 1, -4, 3)
  | 0, 0, 1 => (true, -15, -4, 19)
  | 0, 0, 2 => (true, -3, -17, 20)
  | 0, 0, 3 => (false, 20, 20, 20)
  | 0, 1, 0 => (true, -5, 7, -2)
  | 0, 1, 1 => (false, 20, 20, 20)
  | 0, 1, 2 => (true, -5, 20, -15)
  | 0, 1, 3 => (true, 1, 0, -1)
  | 0, 2, 0 => (false, 20, 5, 20)
  | 0, 2, 1 => (true, 5, -4, -1)
  | 0, 2, 2 => (false, 20, 20, 7)
  | 0, 2, 3 => (true, 1, 18, -19)
  | 0, 3, 0 => (true, -4, 3, 1)
  | 0, 3, 1 => (true, 20, -20, 0)
  | 0, 3, 2 => (false, 20, 20, 20)
  | 0, 3, 3 => (true, 20, -20, 0)
  | 1, 0, 0 => (false, 20, 20, 20)
  | 1, 0, 1 => (false, 20, 20, 20)
  | 1, 0, 2 => (true, -2, -14, 16)
  | 1, 0, 3 => (false, 9, 20, 20)
  | 1, 1, 0 => (true, -16, 20, -4)
  | 1, 1, 1 => (true, 0, 1, -1)
  | 1, 1, 2 => (false, 20, 20, 20)
  | 1, 1, 3 => (true, -4, 5, -1)
  | 1, 2, 0 => (false, 20, 20, 20)
  | 1, 2, 1 => (true, -5, 1, 4)
  | 1, 2, 2 => (true, 18, 2, -20)
  | 1, 2, 3 => (true, 20, 0, -20)
  | 1, 3, 0 => (false, 20, 20, 20)
  | 1, 3, 1 => (true, -4, -11, 15)
  | 1, 3, 2 => (true, 1, 2, -3)
  | 1, 3, 3 => (true, 20, -15, -5)
  | 2, 0, 0 => (true, 5, -5, 0)
  | 2, 0, 1 => (true, -4, 4, 0)
  | 2, 0, 2 => (false, 20, 20, 20)
  | 2, 0, 3 => (true, -15, 5, 10)
  | 2, 1, 0 => (false, 20, 20, 20)
  | 2, 1, 1 => (false, 20, 20, 20)
  | 2, 1, 2 => (true, -9, 7, 2)
  | 2, 1, 3 => (true, 1, 1, -2)
  | 2, 2, 0 => (true, 2, 5, -7)
  | 2, 2, 1 => (false, 20, 20, 20)
  | 2, 2, 2 => (true, 9, 1, -10)
  | 2, 2, 3 => (false, 20, 20, 20)
  | 2, 3, 0 => (true, -4, 0, 4)
  | 2, 3, 1 => (false, 20, 20, 20)
  | 2, 3, 2 => (true, 4, -10, 6)
  | 2, 3, 3 => (true, 12, -9, -3)
  | 3, 0, 0 => (true, 15, -16, 1)
  | 3, 0, 1 => (true, -19, 6, 13)
  | 3, 0, 2 => (true, -3, -17, 20)
  | 3, 0, 3 => (false, 3, 20, 20)
  | 3, 1, 0 => (false, -1, 19, 20)
  | 3, 1, 1 => (false, 20, 20, 13)
  | 3, 1, 2 => (true, -17, -3, 20)
  | 3, 1, 3 => (false, 20, 20, 20)
  | 3, 2, 0 => (true, -2, 4, -2)
  | 3, 2, 1 => (true, 8, 7, -15)
  | 3, 2, 2 => (false, 9, 20, 20)
  | 3, 2, 3 => (true, 10, 0, -10)
  | 3, 3, 0 => (false, 20, 20, 20)
  | 3, 3, 1 => (false, 20, 20, 20)
  | 3, 3, 2 => (true, -7, -2, 9)
  | 3, 3, 3 => (false, 20, 20, 20)

/-- Size-`39` subset `S` of `Fin 3 → Fin 4` for Theorem 26 (`n = 3`, L1528). -/
def f2n3Subset : Finset (Fin 3 → Fin 4) :=
  Finset.univ.filter fun v ↦ (f2n3Row (v 0) (v 1) (v 2)).1 = true

@[simp]
lemma mem_f2n3Subset_iff {v : Fin 3 → Fin 4} :
    v ∈ f2n3Subset ↔ (f2n3Row (v 0) (v 1) (v 2)).1 = true := by
  simp [f2n3Subset]

@[simp]
lemma card_f2n3Subset : f2n3Subset.card = 39 := by
  have hbij : f2n3Subset.card =
      ((Finset.univ : Finset (Fin 4 × Fin 4 × Fin 4)).filter
        fun p ↦ (f2n3Row p.1 p.2.1 p.2.2).1 = true).card := by
    refine Finset.card_bij (fun v _ ↦ (v 0, v 1, v 2)) ?_ ?_ ?_
    · intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact mem_f2n3Subset_iff.mp hv
    · intro v₁ _ v₂ _ heq
      funext j
      match j with
      | 0 => exact congr_arg Prod.fst heq
      | 1 => exact congr_arg (Prod.fst ∘ Prod.snd) heq
      | 2 => exact congr_arg (Prod.snd ∘ Prod.snd) heq
    · intro p hp
      refine ⟨![p.1, p.2.1, p.2.2], ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      exact mem_f2n3Subset_iff.mpr hp
  rw [hbij]
  decide

/-- Degeneration weights `u_1, u_2, u_3 : (Fin 3 → Fin 4) → ℤ` from the table L1537–1606. -/
def f2n3Weight (i : Fin 3) (v : Fin 3 → Fin 4) : ℤ :=
  let r := f2n3Row (v 0) (v 1) (v 2)
  match i with
  | 0 => r.2.1
  | 1 => r.2.2.1
  | 2 => r.2.2.2

lemma f2n3Weight_def (i : Fin 3) (v : Fin 3 → Fin 4) :
    f2n3Weight i v =
      match i with
      | 0 => (f2n3Row (v 0) (v 1) (v 2)).2.1
      | 1 => (f2n3Row (v 0) (v 1) (v 2)).2.2.1
      | 2 => (f2n3Row (v 0) (v 1) (v 2)).2.2.2 := by
  rfl

private def checkF2n3Triple (t0 t1 t2 : Fin 8) : Bool :=
  let a0 := f2AdjTriple t0 0
  let b0 := f2AdjTriple t1 0
  let c0 := f2AdjTriple t2 0
  let a1 := f2AdjTriple t0 1
  let b1 := f2AdjTriple t1 1
  let c1 := f2AdjTriple t2 1
  let a2 := f2AdjTriple t0 2
  let b2 := f2AdjTriple t1 2
  let c2 := f2AdjTriple t2 2
  let r0 := f2n3Row a0 b0 c0
  let r1 := f2n3Row a1 b1 c1
  let r2 := f2n3Row a2 b2 c2
  let s : ℤ := r0.2.1 + r1.2.2.1 + r2.2.2.2
  let isDiagInS : Bool :=
    (a0 == a1 && a1 == a2) &&
    (b0 == b1 && b1 == b2) &&
    (c0 == c1 && c1 == c2) && r0.1
  if isDiagInS then decide (s = 0) else decide (0 < s)

private def checkF2n3Slice (t0 : Fin 8) : Bool :=
  (List.finRange 8).all fun t1 ↦ (List.finRange 8).all fun t2 ↦ checkF2n3Triple t0 t1 t2

private lemma checkF2n3Slice_eq_true (t0 : Fin 8) : checkF2n3Slice t0 = true := by
  fin_cases t0 <;> decide

private lemma checkF2n3Triple_eq_true (t0 t1 t2 : Fin 8) : checkF2n3Triple t0 t1 t2 = true := by
  have h := checkF2n3Slice_eq_true t0
  simp only [checkF2n3Slice, List.all_eq_true] at h
  exact h t1 (List.mem_finRange t1) t2 (List.mem_finRange t2)

private lemma f2n3Triple_sound (t0 t1 t2 : Fin 8) :
    let e : Fin 3 → Fin 3 → Fin 4 := fun i j ↦ f2AdjTriple (![t0, t1, t2] j) i
    (e ∈ diagTuples 3 (f2n3Subset : Set (Fin 3 → Fin 4)) →
      ∑ i : Fin 3, f2n3Weight i (e i) = 0) ∧
    (e ∉ diagTuples 3 (f2n3Subset : Set (Fin 3 → Fin 4)) →
      0 < ∑ i : Fin 3, f2n3Weight i (e i)) := by
  intro e
  have hchk := checkF2n3Triple_eq_true t0 t1 t2
  dsimp only [checkF2n3Triple] at hchk
  have hsum : ∑ i : Fin 3, f2n3Weight i (e i) =
      (f2n3Row (f2AdjTriple t0 0) (f2AdjTriple t1 0) (f2AdjTriple t2 0)).2.1 +
      (f2n3Row (f2AdjTriple t0 1) (f2AdjTriple t1 1) (f2AdjTriple t2 1)).2.2.1 +
      (f2n3Row (f2AdjTriple t0 2) (f2AdjTriple t1 2) (f2AdjTriple t2 2)).2.2.2 := by
    simp [Fin.sum_univ_three, f2n3Weight, e]
  rw [hsum]
  by_cases hdiag :
      ((f2AdjTriple t0 0 == f2AdjTriple t0 1 && f2AdjTriple t0 1 == f2AdjTriple t0 2) &&
        (f2AdjTriple t1 0 == f2AdjTriple t1 1 && f2AdjTriple t1 1 == f2AdjTriple t1 2) &&
        (f2AdjTriple t2 0 == f2AdjTriple t2 1 && f2AdjTriple t2 1 == f2AdjTriple t2 2) &&
        (f2n3Row (f2AdjTriple t0 0) (f2AdjTriple t1 0) (f2AdjTriple t2 0)).1) = true
  · have he_mem : e ∈ diagTuples 3 (f2n3Subset : Set (Fin 3 → Fin 4)) := by
      simp only [Bool.and_eq_true, beq_iff_eq] at hdiag
      rcases hdiag with ⟨⟨⟨⟨ha01, ha12⟩, ⟨hb01, hb12⟩⟩, ⟨hc01, hc12⟩⟩, hr0⟩
      refine mem_diagTuples_iff.mpr ⟨e 0, ?_, ?_⟩
      · simp only [Finset.mem_coe, mem_f2n3Subset_iff]
        simpa [e] using hr0
      · ext i j
        fin_cases i <;> fin_cases j <;> simp [e, ha01, ha12, hb01, hb12, hc01, hc12]
    simp only [hdiag, ↓reduceIte, decide_eq_true_eq] at hchk
    exact ⟨fun _ ↦ hchk, fun hnot ↦ False.elim (hnot he_mem)⟩
  · have he_not : e ∉ diagTuples 3 (f2n3Subset : Set (Fin 3 → Fin 4)) := by
      intro hmem
      obtain ⟨v, hv, hev⟩ := mem_diagTuples_iff.mp hmem
      have h0 : e 0 = v := congr_fun hev 0
      have h1 : e 1 = v := congr_fun hev 1
      have h2 : e 2 = v := congr_fun hev 2
      have ha01 : f2AdjTriple t0 0 = f2AdjTriple t0 1 :=
        (congr_fun h0 0).trans (congr_fun h1 0).symm
      have ha12 : f2AdjTriple t0 1 = f2AdjTriple t0 2 :=
        (congr_fun h1 0).trans (congr_fun h2 0).symm
      have hb01 : f2AdjTriple t1 0 = f2AdjTriple t1 1 :=
        (congr_fun h0 1).trans (congr_fun h1 1).symm
      have hb12 : f2AdjTriple t1 1 = f2AdjTriple t1 2 :=
        (congr_fun h1 1).trans (congr_fun h2 1).symm
      have hc01 : f2AdjTriple t2 0 = f2AdjTriple t2 1 :=
        (congr_fun h0 2).trans (congr_fun h1 2).symm
      have hc12 : f2AdjTriple t2 1 = f2AdjTriple t2 2 :=
        (congr_fun h1 2).trans (congr_fun h2 2).symm
      have hr0 : (f2n3Row (f2AdjTriple t0 0) (f2AdjTriple t1 0) (f2AdjTriple t2 0)).1 = true := by
        have hv' := mem_f2n3Subset_iff.mp (Finset.mem_coe.mp hv)
        simpa [e, ← h0] using hv'
      apply hdiag
      simp [← ha01, ← ha12, ← hb01, ← hb12, ← hc01, ← hc12, hr0]
    simp only [hdiag, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hchk
    exact ⟨fun hmem ↦ False.elim (he_not hmem), fun _ ↦ hchk⟩

/-- Combinatorial degeneration witness on `f2CornerHypergraphFin4.strongPow 3` (Theorem 26,
L1526–1610). -/
theorem isCombDegeneration_f2n3Subset :
    IsCombDegeneration (f2CornerHypergraphFin4.strongPow 3).adjSupport
      (diagTuples 3 (f2n3Subset : Set (Fin 3 → Fin 4))) := by
  rw [isCombDegeneration_iff]
  refine ⟨?_, f2n3Weight, ?_, ?_⟩
  · intro e he
    obtain ⟨v, -, rfl⟩ := mem_diagTuples_iff.mp he
    exact (DirectedHypergraph.mem_adjSupport_iff).mpr (Or.inr ⟨v, rfl⟩)
  · rintro e ⟨heΨ, heΦ⟩
    rw [DirectedHypergraph.mem_strongPow_adjSupport_iff (by decide)] at heΨ
    obtain ⟨t0, ht0⟩ := mem_f2AdjSupport_iff_exists.mp (heΨ 0)
    obtain ⟨t1, ht1⟩ := mem_f2AdjSupport_iff_exists.mp (heΨ 1)
    obtain ⟨t2, ht2⟩ := mem_f2AdjSupport_iff_exists.mp (heΨ 2)
    have he_eq : e = fun i j ↦ f2AdjTriple (![t0, t1, t2] j) i := by
      funext i j
      match j with
      | 0 => exact congr_fun ht0 i
      | 1 => exact congr_fun ht1 i
      | 2 => exact congr_fun ht2 i
    rw [he_eq]
    exact (f2n3Triple_sound t0 t1 t2).2 (he_eq ▸ heΦ)
  · intro e he
    obtain ⟨v, hv, rfl⟩ := mem_diagTuples_iff.mp he
    let t0 : Fin 8 := ⟨(v 0).1, by omega⟩
    let t1 : Fin 8 := ⟨(v 1).1, by omega⟩
    let t2 : Fin 8 := ⟨(v 2).1, by omega⟩
    have he_eq : (fun (_ : Fin 3) ↦ v) = fun i j ↦ f2AdjTriple (![t0, t1, t2] j) i := by
      funext i j
      match j with
      | 0 => exact (congr_fun (f2AdjTriple_cast (v 0)) i).symm
      | 1 => exact (congr_fun (f2AdjTriple_cast (v 1)) i).symm
      | 2 => exact (congr_fun (f2AdjTriple_cast (v 2)) i).symm
    rw [he_eq]
    exact (f2n3Triple_sound t0 t1 t2).1 (he_eq ▸ mem_diagTuples_iff.mpr ⟨v, hv, rfl⟩)

/-- Theorem 26 second bound (`\label{cor:lower_sqrt10}`, L1322):
`\beta(H_{\cor, \mathbb{F}_2}^{\boxtimes 3}) \ge 39`. -/
theorem thirtyNine_le_combDegenNum_f2CornerHypergraphFin4_strongPow_three :
    39 ≤ combDegenNum (f2CornerHypergraphFin4.strongPow 3) := by
  simpa only [card_f2n3Subset] using card_le_combDegenNum isCombDegeneration_f2n3Subset

/-- Theorem 26 second bound on `cornerHypergraph (ZMod 2)` (`\label{cor:lower_sqrt10}`, L1322):
`\beta(H_{\cor, \mathbb{F}_2}^{\boxtimes 3}) \ge 39`. -/
theorem thirtyNine_le_combDegenNum_cornerHypergraph_zmod2_strongPow_three :
    39 ≤ combDegenNum ((cornerHypergraph (ZMod 2)).strongPow 3) := by
  rw [(cornerHypergraphZModTwoIso.strongPow 3).combDegenNum_eq]
  exact thirtyNine_le_combDegenNum_f2CornerHypergraphFin4_strongPow_three

/-- Theorem 26 Shannon capacity consequence (`\label{cor:lower_sqrt10}`, L1322):
`\Theta(H_{\cor, \mathbb{F}_2}) \ge 39^{1/3}`. -/
theorem rpow_thirtyNine_le_shannonCapacity_cornerHypergraph_zmod2 :
    (39 : ℝ) ^ (1 / 3 : ℝ) ≤ (cornerHypergraph (ZMod 2)).shannonCapacity := by
  have hbeta : (39 : ℝ) ≤ (combDegenNum ((cornerHypergraph (ZMod 2)).strongPow 3) : ℝ) := by
    exact_mod_cast thirtyNine_le_combDegenNum_cornerHypergraph_zmod2_strongPow_three
  have hrpow : (39 : ℝ) ^ (1 / 3 : ℝ) ≤
      (combDegenNum ((cornerHypergraph (ZMod 2)).strongPow 3) : ℝ) ^ (1 / (3 : ℕ) : ℝ) := by
    norm_num
    exact Real.rpow_le_rpow (by positivity) hbeta (by positivity)
  exact hrpow.trans <| rpow_combDegenNum_strongPow_le_shannonCapacity (by decide)
    (isLoopless_cornerHypergraph (ZMod 2)) (by decide)

end Papers.arxiv_2111_08262
