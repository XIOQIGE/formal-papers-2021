module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Haythorpe, Alex Newcombe, "The
   Secure Domination Number of Cartesian Products of Small Graphs with Paths and Cycles",
   arXiv:2103.01406, https://arxiv.org/abs/2103.01406. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2103_01406.P3CyclePatterns

/-!
# Forbidden Patterns, Trimming, and Gap Extraction for $P_3 \mathbin{\square} C_k$

Monotonicity padding, dihedral reversal-rotation helpers, forbidden local cyclic windows
(`011`, `01111`, `1012`), cycle-to-path block trimming, pigeonhole excess-`2` gap extraction,
and adjacent-`00` exclusion on $P_3 \mathbin{\square} C_k$, formalized in Lean with standard Lean
axioms.

## Main declarations

- **Padding and reversal helpers**: `IsSecureDominatingSet.mono`,
  `exists_isSecureDominatingSet_card_eq_of_le`, `colMask_cylColRevRot`, `colType_cylColRevRot`.
- **Forbidden cyclic windows**: `not_pattern_ne7_zero_one_one`, `not_pattern_zero_four_one`,
  `not_pattern_t1_zero_t1_t2`.
- **Trimming and gap extraction**: `gamma_p3_c1_le_two`, `cycle_trim_to_path`,
  `not_pattern_zero_zero_of_typeCount_three_eq_zero`, `exists_excess_two_gap`.

## Source correspondence

- Section 7 (`P_3 \Box C_n`): window pruning and block/gap infrastructure supporting
  `\label{lem-P3Cnm3}`, `\label{lem-P3Cn011}`, `\label{lem-P3Cnm02}`, and `\label{thm-P3Cn}`
  (`sdresultsels.tex`, lines 580–627), which are proved in `P3CycleStructural.lean`,
  `P3CycleSmall.lean`, and `P3Cycle.lean`.

## Formalization notes

None (see `P3CycleStructural.lean` for Section 7 errata on `\label{lem-P3Cnm3}` and
`\label{lem-P3Cnm02}`).
-/

public section

namespace Papers.arxiv_2103_01406

open SimpleGraph

/-! ### 1. Superset Monotonicity, Padding, and Reversal Helpers -/

section PaddingAndSymmetries

lemma IsSecureDominatingSet.mono {V : Type*} {G : SimpleGraph V} {S T : Set V}
    (hS : IsSecureDominatingSet G S) (hST : S ⊆ T) :
    IsSecureDominatingSet G T := by
  rw [isSecureDominatingSet_iff_forall_notMem] at hS ⊢
  intro v hvT
  obtain ⟨w, hwS, hvw, hdom⟩ := hS v fun hvS ↦ hvT (hST hvS)
  exact ⟨w, hST hwS, hvw,
    hdom.mono (Set.union_subset_union_left _ (Set.sdiff_subset_sdiff_left hST))⟩

lemma exists_isSecureDominatingSet_card_eq_of_le {V : Type*} [Fintype V]
    {G : SimpleGraph V} {m : ℕ} (hle : secureDominationNumber G ≤ m)
    (hcard : m ≤ Fintype.card V) :
    ∃ S : Finset V, IsSecureDominatingSet G (S : Set V) ∧ S.card = m := by
  classical
  obtain ⟨S₀, hS₀, hc₀⟩ := exists_isSecureDominatingSet_card_eq G
  have hm₀ : S₀.card ≤ m := hc₀.symm ▸ hle
  have hdiff : m - S₀.card ≤ (Finset.univ \ S₀).card := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ S₀), Finset.card_univ]
    omega
  obtain ⟨T, hT_sub, hT_card⟩ := Finset.exists_subset_card_eq hdiff
  have hdisj : Disjoint S₀ T :=
    Finset.disjoint_left.mpr fun x hxS hxT ↦ (Finset.mem_sdiff.mp (hT_sub hxT)).2 hxS
  refine ⟨S₀ ∪ T, hS₀.mono (by simp), ?_⟩
  rw [Finset.card_union_of_disjoint hdisj, hT_card]; omega

private lemma rev_rot_index {k r j : ℕ} (hk : 0 < k) (hr : r < k) (hj : j < k) :
    (⟨((k - 1 - r) + j) % k, Nat.mod_lt _ hk⟩ : Fin k).rev =
      ⟨(r + (k - j)) % k, Nat.mod_lt _ hk⟩ := by
  ext; simp only [Fin.val_rev]
  by_cases hle : j ≤ r
  · have hlt : k - 1 - r + j < k := by omega
    rw [Nat.mod_eq_of_lt hlt, show r + (k - j) = (r - j) + 1 * k by omega,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    omega
  · have heq : k - 1 - r + j = (j - r - 1) + 1 * k := by omega
    rw [heq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
    omega

lemma colMask_cylColRevRot {k : ℕ} (hk : 0 < k) (r : ℕ) (hr : r < k)
    (S : Finset (Fin 3 × Fin k)) (j : Fin k) :
    colMask ((S.map (cylColRev k).toEquiv.toEmbedding).map
        (cylColRot k (k - 1 - r)).toEquiv.toEmbedding) j =
      colMask S ⟨(r + (k - j.val)) % k, Nat.mod_lt _ hk⟩ := by
  rw [colMask_map_cylColRot hk, colMask_map_cylColRev, rev_rot_index hk hr j.isLt]

lemma colType_cylColRevRot {k : ℕ} (hk : 0 < k) (r : ℕ) (hr : r < k)
    (S : Finset (Fin 3 × Fin k)) (j : Fin k) :
    colType ((S.map (cylColRev k).toEquiv.toEmbedding).map
        (cylColRot k (k - 1 - r)).toEquiv.toEmbedding) j =
      colType S ⟨(r + (k - j.val)) % k, Nat.mod_lt _ hk⟩ := by
  rw [colType_eq_maskCard_colMask, colType_eq_maskCard_colMask, colMask_cylColRevRot hk r hr]

end PaddingAndSymmetries

/-! ### 2. Forbidden Local Window Lemmas (`011`, `01111`, `1012`) -/

section ForbiddenWindows

private lemma not_window_ne7_zero_one_one_bool :
    (List.finRange 8).all (fun a ↦ (a == 7) ||
      ([1, 2, 4] : List (Fin 8)).all fun m₁ ↦ ([1, 2, 4] : List (Fin 8)).all fun m₂ ↦
        (List.finRange 8).all fun x ↦ (List.finRange 8).all fun y ↦
          !(fastWindowInterior [x, a, 0, m₁, m₂, y])) = true := by
  decide

private def checkWindowSevenFourOne (m₁ : Fin 8) : Bool :=
  ([1, 2, 4] : List (Fin 8)).all fun m₂ ↦
    ([1, 2, 4] : List (Fin 8)).all fun m₃ ↦
      ([1, 2, 4] : List (Fin 8)).all fun m₄ ↦
        (List.finRange 8).all fun x ↦ (List.finRange 8).all fun y ↦
          !(fastWindowInterior [x, 7, 0, m₁, m₂, m₃, m₄, y])

private lemma checkWindowSevenFourOne_1 : checkWindowSevenFourOne 1 = true := by decide
private lemma checkWindowSevenFourOne_2 : checkWindowSevenFourOne 2 = true := by decide
private lemma checkWindowSevenFourOne_4 : checkWindowSevenFourOne 4 = true := by decide

private lemma not_window_t1_zero_t1_t2_bool :
    ([1, 2, 4] : List (Fin 8)).all (fun a ↦ ([1, 2, 4] : List (Fin 8)).all fun m₁ ↦
      ([3, 5, 6] : List (Fin 8)).all fun t₁ ↦
        (List.finRange 8).all fun x ↦ (List.finRange 8).all fun y ↦
          !(fastWindowInterior [x, a, 0, m₁, t₁, y])) = true := by
  decide

lemma not_pattern_ne7_zero_one_one {k : ℕ} (hk : 6 ≤ k) (s : ℕ)
    {S : Finset (Fin 3 × Fin k)}
    (hS : IsSecureDominatingSet (pathGraph 3 □ cycleGraph k) (S : Set (Fin 3 × Fin k)))
    (hne7 : colMask S ⟨(s + 1) % k, Nat.mod_lt _ (by omega)⟩ ≠ 7)
    (h0 : colType S ⟨(s + 2) % k, Nat.mod_lt _ (by omega)⟩ = 0)
    (h1 : colType S ⟨(s + 3) % k, Nat.mod_lt _ (by omega)⟩ = 1)
    (h2 : colType S ⟨(s + 4) % k, Nat.mod_lt _ (by omega)⟩ = 1) : False := by
  have hwin := fastWindowInterior_of_isSecure (m := 6) (by omega) hk s hS
  have hlist : (List.ofFn fun i : Fin 6 ↦
      colMask S ⟨(s + i.val) % k, Nat.mod_lt _ (by omega)⟩) =
      [colMask S ⟨(s + 0) % k, Nat.mod_lt _ (by omega)⟩,
       colMask S ⟨(s + 1) % k, Nat.mod_lt _ (by omega)⟩,
       0,
       colMask S ⟨(s + 3) % k, Nat.mod_lt _ (by omega)⟩,
       colMask S ⟨(s + 4) % k, Nat.mod_lt _ (by omega)⟩,
       colMask S ⟨(s + 5) % k, Nat.mod_lt _ (by omega)⟩] := by
    simp only [List.ofFn_succ, List.ofFn_zero, Fin.val_zero, Fin.val_succ]
    rw [colMask_eq_zero_iff.mpr h0]
  rw [hlist] at hwin
  have ha := List.all_eq_true.mp not_window_ne7_zero_one_one_bool
    (colMask S ⟨(s + 1) % k, Nat.mod_lt _ (by omega)⟩) (List.mem_finRange _)
  simp only [beq_eq_false_iff_ne.mpr hne7, Bool.false_or] at ha
  have hm1 := List.all_eq_true.mp ha _ (mem_t1_list (colMask_mem_type1_iff.mpr h1))
  have hm2 := List.all_eq_true.mp hm1 _ (mem_t1_list (colMask_mem_type1_iff.mpr h2))
  have hxy := List.all_eq_true.mp
    (List.all_eq_true.mp hm2 (colMask S ⟨(s + 0) % k, Nat.mod_lt _ (by omega)⟩)
      (List.mem_finRange _))
    (colMask S ⟨(s + 5) % k, Nat.mod_lt _ (by omega)⟩) (List.mem_finRange _)
  rw [hwin] at hxy; exact Bool.noConfusion hxy

lemma not_pattern_zero_four_one {k : ℕ} (hk : 8 ≤ k) (s : ℕ)
    {S : Finset (Fin 3 × Fin k)}
    (hS : IsSecureDominatingSet (pathGraph 3 □ cycleGraph k) (S : Set (Fin 3 × Fin k)))
    (h0 : colType S ⟨(s + 2) % k, Nat.mod_lt _ (by omega)⟩ = 0)
    (h1 : colType S ⟨(s + 3) % k, Nat.mod_lt _ (by omega)⟩ = 1)
    (h2 : colType S ⟨(s + 4) % k, Nat.mod_lt _ (by omega)⟩ = 1)
    (h3 : colType S ⟨(s + 5) % k, Nat.mod_lt _ (by omega)⟩ = 1)
    (h4 : colType S ⟨(s + 6) % k, Nat.mod_lt _ (by omega)⟩ = 1) : False := by
  by_cases h7 : colMask S ⟨(s + 1) % k, Nat.mod_lt _ (by omega)⟩ = 7
  · have hwin := fastWindowInterior_of_isSecure (m := 8) (by omega) hk s hS
    have hlist : (List.ofFn fun i : Fin 8 ↦
        colMask S ⟨(s + i.val) % k, Nat.mod_lt _ (by omega)⟩) =
        [colMask S ⟨(s + 0) % k, Nat.mod_lt _ (by omega)⟩,
         7, 0,
         colMask S ⟨(s + 3) % k, Nat.mod_lt _ (by omega)⟩,
         colMask S ⟨(s + 4) % k, Nat.mod_lt _ (by omega)⟩,
         colMask S ⟨(s + 5) % k, Nat.mod_lt _ (by omega)⟩,
         colMask S ⟨(s + 6) % k, Nat.mod_lt _ (by omega)⟩,
         colMask S ⟨(s + 7) % k, Nat.mod_lt _ (by omega)⟩] := by
      simp only [List.ofFn_succ, List.ofFn_zero, Fin.val_zero, Fin.val_succ]
      rw [h7, colMask_eq_zero_iff.mpr h0]
    rw [hlist] at hwin
    have hm1 : checkWindowSevenFourOne (colMask S ⟨(s + 3) % k, Nat.mod_lt _ (by omega)⟩) =
        true := by
      rcases List.mem_cons.mp (mem_t1_list (colMask_mem_type1_iff.mpr h1)) with hm | hm
      · exact hm ▸ checkWindowSevenFourOne_1
      · rcases List.mem_cons.mp hm with hm | hm
        · exact hm ▸ checkWindowSevenFourOne_2
        · rcases List.mem_cons.mp hm with hm | hm
          · exact hm ▸ checkWindowSevenFourOne_4
          · cases hm
    have hf := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
      (List.all_eq_true.mp (List.all_eq_true.mp hm1
        (colMask S ⟨(s + 4) % k, Nat.mod_lt _ (by omega)⟩)
        (mem_t1_list (colMask_mem_type1_iff.mpr h2)))
        (colMask S ⟨(s + 5) % k, Nat.mod_lt _ (by omega)⟩)
        (mem_t1_list (colMask_mem_type1_iff.mpr h3)))
        (colMask S ⟨(s + 6) % k, Nat.mod_lt _ (by omega)⟩)
        (mem_t1_list (colMask_mem_type1_iff.mpr h4)))
      (colMask S ⟨(s + 0) % k, Nat.mod_lt _ (by omega)⟩) (List.mem_finRange _))
      (colMask S ⟨(s + 7) % k, Nat.mod_lt _ (by omega)⟩) (List.mem_finRange _)
    rw [hwin] at hf; exact Bool.noConfusion hf
  · exact not_pattern_ne7_zero_one_one (by omega) s hS h7 h0 h1 h2

lemma not_pattern_t1_zero_t1_t2 {k : ℕ} (hk : 6 ≤ k) (s : ℕ)
    {S : Finset (Fin 3 × Fin k)}
    (hS : IsSecureDominatingSet (pathGraph 3 □ cycleGraph k) (S : Set (Fin 3 × Fin k)))
    (ha : colType S ⟨(s + 1) % k, Nat.mod_lt _ (by omega)⟩ = 1)
    (h0 : colType S ⟨(s + 2) % k, Nat.mod_lt _ (by omega)⟩ = 0)
    (h1 : colType S ⟨(s + 3) % k, Nat.mod_lt _ (by omega)⟩ = 1)
    (h2 : colType S ⟨(s + 4) % k, Nat.mod_lt _ (by omega)⟩ = 2) : False := by
  have hwin := fastWindowInterior_of_isSecure (m := 6) (by omega) hk s hS
  have hlist : (List.ofFn fun i : Fin 6 ↦
      colMask S ⟨(s + i.val) % k, Nat.mod_lt _ (by omega)⟩) =
      [colMask S ⟨(s + 0) % k, Nat.mod_lt _ (by omega)⟩,
       colMask S ⟨(s + 1) % k, Nat.mod_lt _ (by omega)⟩,
       0,
       colMask S ⟨(s + 3) % k, Nat.mod_lt _ (by omega)⟩,
       colMask S ⟨(s + 4) % k, Nat.mod_lt _ (by omega)⟩,
       colMask S ⟨(s + 5) % k, Nat.mod_lt _ (by omega)⟩] := by
    simp only [List.ofFn_succ, List.ofFn_zero, Fin.val_zero, Fin.val_succ]
    rw [colMask_eq_zero_iff.mpr h0]
  rw [hlist] at hwin
  have hf := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp not_window_t1_zero_t1_t2_bool
      (colMask S ⟨(s + 1) % k, Nat.mod_lt _ (by omega)⟩)
      (mem_t1_list (colMask_mem_type1_iff.mpr ha)))
      (colMask S ⟨(s + 3) % k, Nat.mod_lt _ (by omega)⟩)
      (mem_t1_list (colMask_mem_type1_iff.mpr h1)))
      (colMask S ⟨(s + 4) % k, Nat.mod_lt _ (by omega)⟩)
      (mem_t2_list (colMask_mem_type2_iff.mpr h2)))
    (colMask S ⟨(s + 0) % k, Nat.mod_lt _ (by omega)⟩) (List.mem_finRange _))
    (colMask S ⟨(s + 5) % k, Nat.mod_lt _ (by omega)⟩) (List.mem_finRange _)
  rw [hwin] at hf; exact Bool.noConfusion hf

end ForbiddenWindows

/-! ### 3. Cycle-to-Path Block Trimming and Gap Extraction -/

section BlockTrimmingAndGaps

lemma gamma_p3_c1_le_two :
    secureDominationNumber (pathGraph 3 □ cycleGraph 1) ≤ 2 := by
  let S : Finset (Fin 3 × Fin 1) := {(0, 0), (2, 0)}
  have hsec : IsSecureDominatingSet (pathGraph 3 □ cycleGraph 1) (S : Set (Fin 3 × Fin 1)) := by
    refine isSecureDominatingSet_of_local fun ⟨r, c⟩ hv ↦ ?_
    have hc : c = 0 := Fin.ext (by have := c.isLt; omega)
    subst hc
    have hr : r = 1 := by
      have := r.isLt
      by_contra hr1
      rcases (show r.val = 0 ∨ r.val = 2 by omega) with h0 | h2
      · exact hv (by simp [S, (Fin.ext h0 : r = 0)])
      · exact hv (by simp [S, (Fin.ext h2 : r = 2)])
    subst hr
    refine ⟨(0, 0), by simp [S], Or.inl ⟨by simp [pathGraph_adj], rfl⟩, fun ⟨rz, cz⟩ hzS hzv _ ↦ ?_⟩
    have hcz : cz = 0 := Fin.ext (by have := cz.isLt; omega)
    subst hcz
    have := rz.isLt
    rcases (show rz.val = 0 ∨ rz.val = 1 ∨ rz.val = 2 by omega) with h0 | h1 | h2
    · exact absurd (by simp [S, (Fin.ext h0 : rz = 0)]) hzS
    · exact False.elim (hzv (Prod.ext (Fin.ext h1) rfl))
    · exact absurd (by simp [S, (Fin.ext h2 : rz = 2)]) hzS
  exact (secureDominationNumber_le_of_isSecureDominatingSet hsec).trans
    (Finset.card_le_two)

private def cylComplPrefixIso {k l : ℕ} (hl : 1 ≤ l) (hlk : l ≤ k) :
    (pathGraph 3 □ cycleGraph k).induce {x : Fin 3 × Fin k | ¬ x.2.val < l} ≃g
      pathGraph 3 □ pathGraph (k - l) where
  toFun x := (x.1.1, ⟨x.1.2.val - l, by have := x.1.2.isLt; have := x.2; dsimp at this; omega⟩)
  invFun y := ⟨(y.1, ⟨y.2.val + l, by omega⟩), by dsimp; omega⟩
  left_inv := fun ⟨⟨_, _⟩, hc⟩ ↦ by dsimp at hc ⊢; ext <;> [rfl; (dsimp only; omega)]
  right_inv := fun ⟨_, _⟩ ↦ by ext <;> [rfl; (dsimp only; omega)]
  map_rel_iff' := by
    rintro ⟨⟨r₁, c₁⟩, hc₁⟩ ⟨⟨r₂, c₂⟩, hc₂⟩; dsimp at hc₁ hc₂; have := c₁.isLt; have := c₂.isLt
    simp only [Equiv.coe_fn_mk, boxProd_adj, pathGraph_adj, comap_adj,
      Function.Embedding.coe_subtype, Fin.ext_iff]
    refine or_congr ⟨fun ⟨hG, heq⟩ ↦ ⟨hG, by omega⟩, fun ⟨hG, heq⟩ ↦ ⟨hG, by omega⟩⟩
      (and_congr_left fun _ ↦ ?_)
    match k with
    | 0 => exact c₁.elim0
    | 1 => omega
    | m + 2 =>
      rw [cycleGraph_adj', fin_sub_val_eq_one_iff (by omega), fin_sub_val_eq_one_iff (by omega)]
      omega

lemma cycle_trim_to_path {k l : ℕ} (hk : 0 < k) (hl : 1 ≤ l) (hlk : l < k)
    {S : Finset (Fin 3 × Fin k)}
    (hS : IsSecureDominatingSet (pathGraph 3 □ cycleGraph k) (S : Set (Fin 3 × Fin k)))
    (h0 : colType S ⟨0, hk⟩ = 0) (hl0 : colType S ⟨l - 1, by omega⟩ = 0) :
    ∃ T : Finset (Fin 3 × Fin (k - l)),
      IsSecureDominatingSet (pathGraph 3 □ pathGraph (k - l)) (T : Set (Fin 3 × Fin (k - l))) ∧
      T.card + ∑ j : Fin l, colType S ⟨j.val, by omega⟩ = S.card ∧
      (∀ j : Fin (k - l), colMask T j = colMask S ⟨l + j.val, by omega⟩) := by
  let U : Set (Fin 3 × Fin k) := {x | x.2.val < l}
  have hU : ∀ a ∈ U, ∀ b ∉ U, (pathGraph 3 □ cycleGraph k).Adj a b → a ∉ (S : Set _) := by
    intro ⟨ra, ca⟩ ha ⟨rb, cb⟩ hb hadj haS
    simp only [U, Set.mem_ofPred_eq] at ha hb
    rcases boxProd_adj.mp hadj with ⟨_, heq⟩ | ⟨hc, _⟩
    · dsimp only at heq; exact absurd (heq ▸ ha) hb
    · have := ca.isLt; have := cb.isLt
      by_cases ha0 : ca.val = 0
      · exact (colType_eq_zero_iff S ⟨0, hk⟩).mp h0 ra ((Fin.ext ha0 : ca = ⟨0, hk⟩) ▸ haS)
      · have hk3 : 3 ≤ k := by omega
        dsimp only at hc
        rw [cycleGraph_adj_val_iff hk3] at hc
        have hal : ca.val = l - 1 := by omega
        have hca_eq : ca = ⟨l - 1, by omega⟩ := Fin.ext hal
        exact (colType_eq_zero_iff S ⟨l - 1, by omega⟩).mp hl0 ra (hca_eq ▸ haS)
  have hind := hS.induce_compl_of_boundary_notMem hU
  let e := cylComplPrefixIso hl hlk.le
  let T : Finset (Fin 3 × Fin (k - l)) :=
    Finset.univ.filter fun y ↦ (y.1, ⟨l + y.2.val, by omega⟩) ∈ S
  have himg : e '' (Subtype.val ⁻¹' (S : Set (Fin 3 × Fin k))) =
      (T : Set (Fin 3 × Fin (k - l))) := by
    ext ⟨r, j⟩; simp only [Set.mem_image, Set.mem_preimage, Finset.mem_coe, T, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨⟨r', c'⟩, hc'⟩, hS', heq⟩
      have h1 : r' = r := congrArg Prod.fst heq
      have h2 : c'.val - l = j.val := congrArg (fun p ↦ p.2.val) heq
      have hc'ge : l ≤ c'.val := by simpa [U] using hc'
      subst h1
      convert hS' using 2; ext; dsimp; omega
    · intro hS'
      refine ⟨⟨(r, ⟨l + j.val, by omega⟩), by simp⟩, hS', ?_⟩
      ext <;> simp [e, cylComplPrefixIso]
  have hTsec : IsSecureDominatingSet (pathGraph 3 □ pathGraph (k - l)) (T : Set _) := by
    rw [← himg]; exact (Iso.isSecureDominatingSet_image_iff e _).mpr hind
  have hTcol : ∀ j : Fin (k - l), colType T j = colType S ⟨l + j.val, by omega⟩ := fun j ↦ by
    rw [colType_def, colType_def]; congr 1; ext r; simp [mem_colFinset, T]
  have hTmask : ∀ j : Fin (k - l), colMask T j = colMask S ⟨l + j.val, by omega⟩ := fun j ↦ by
    apply finsetOfMask_inj
    rw [← colFinset_eq_finsetOfMask, ← colFinset_eq_finsetOfMask]
    ext r; simp [mem_colFinset, T]
  have hTcard : T.card + ∑ j : Fin l, colType S ⟨j.val, by omega⟩ = S.card := by
    rw [← sum_colType_eq_card T, ← sum_colType_eq_card S]
    let g : ℕ → ℕ := fun i ↦ if hi : i < k then colType S ⟨i, hi⟩ else 0
    have h1 : ∑ j : Fin (k - l), colType T j = ∑ i ∈ Finset.range (k - l), g (l + i) := by
      rw [← Fin.sum_univ_eq_sum_range (fun i ↦ g (l + i)) (k - l)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hTcol]; simp [g, show l + j.val < k by omega]
    have h2 : ∑ j : Fin l, colType S ⟨j.val, by omega⟩ = ∑ i ∈ Finset.range l, g i := by
      rw [← Fin.sum_univ_eq_sum_range g l]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [g, show j.val < k by omega]
    have h3 : ∑ i : Fin k, colType S i = ∑ i ∈ Finset.range k, g i := by
      rw [← Fin.sum_univ_eq_sum_range g k]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [g, i.isLt]
    rw [h1, h2, add_comm, ← Finset.sum_range_add g l (k - l), show l + (k - l) = k by omega, h3]
  exact ⟨T, hTsec, hTcard, hTmask⟩

lemma le_typeCount_of_mem {k t : ℕ} {S : Finset (Fin 3 × Fin k)} {i : Fin k}
    (hi : colType S i = t) : 1 ≤ typeCount S t :=
  typeCount_def S t ▸ Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩

lemma two_le_typeCount_of_ne {k t : ℕ} {S : Finset (Fin 3 × Fin k)} {i j : Fin k}
    (hij : i ≠ j) (hi : colType S i = t) (hj : colType S j = t) : 2 ≤ typeCount S t := by
  rw [typeCount_def]
  refine (Finset.card_pair hij).symm.trans_le (Finset.card_le_card fun x hx ↦ ?_)
  rcases Finset.mem_insert.mp hx with rfl | hx <;>
    [simp [hi]; simp [Finset.mem_singleton.mp hx, hj]]

lemma not_pattern_zero_zero_of_typeCount_three_eq_zero {k : ℕ} (hk : 3 ≤ k)
    {S : Finset (Fin 3 × Fin k)}
    (hS : IsSecureDominatingSet (pathGraph 3 □ cycleGraph k) (S : Set (Fin 3 × Fin k)))
    (hm3 : typeCount S 3 = 0) (s : Fin k) :
    ¬ (colType S s = 0 ∧ colType S ⟨(s.val + 1) % k, Nat.mod_lt _ (by omega)⟩ = 0) := by
  rintro ⟨hs0, hs1⟩
  let S' := S.map (cylColRot k s.val).toEquiv.toEmbedding
  have hS' := isSecure_map_cylColRot (s := s.val) hS
  have hs0' : colType S' ⟨0, by omega⟩ = 0 := by
    rw [colType_map_cylColRot (by omega)]
    exact (congrArg (colType S) (Fin.ext (by simp [Nat.mod_eq_of_lt s.isLt]))).trans hs0
  have hs1' : colType S' ⟨1, by omega⟩ = 0 := by
    rw [colType_map_cylColRot (by omega)]
    exact hs1
  have hcol_last3 : colType S' ⟨k - 1, by omega⟩ = 3 := by
    rw [colType_def, Finset.card_eq_three]
    refine ⟨0, 1, 2, by decide, by decide, by decide, ?_⟩
    ext r; simp only [mem_colFinset, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun _ ↦ by fin_cases r <;> simp, fun _ ↦ ?_⟩
    have hr0 : (r, ⟨0, by omega⟩) ∉ S' := (colType_eq_zero_iff S' ⟨0, by omega⟩).mp hs0' r
    obtain ⟨⟨rw_, cw⟩, hwS, hadj⟩ := hS'.isDominatingSet (r, ⟨0, by omega⟩) hr0
    have := cw.isLt
    rcases boxProd_adj.mp hadj with ⟨_, hcw⟩ | ⟨hcw, hrw⟩
    · dsimp only at hcw
      have hcw0 : cw = ⟨0, by omega⟩ := hcw.symm
      exact absurd (hcw0 ▸ hwS) ((colType_eq_zero_iff S' ⟨0, by omega⟩).mp hs0' rw_)
    · dsimp only at hcw hrw
      rw [cycleGraph_adj_val_iff hk] at hcw; dsimp at hcw
      rcases hcw with h1 | h1 | ⟨h1, _⟩ | ⟨h1, _⟩
      · have hcw1 : cw = ⟨1, by omega⟩ := Fin.ext h1.symm
        exact absurd (hcw1 ▸ hwS) ((colType_eq_zero_iff S' ⟨1, by omega⟩).mp hs1' rw_)
      · omega
      · omega
      · subst hrw; exact (Fin.ext h1 : cw = ⟨k - 1, by omega⟩) ▸ hwS
  have hm3' : typeCount S' 3 = 0 := (typeCount_map_cylColRot (by omega) s.val S 3).trans hm3
  have hle := le_typeCount_of_mem hcol_last3
  omega

private lemma list_zip_tail_length {α : Type*} :
    ∀ (l : List α) (b : α), l ≠ [] → (l.zip (l.tail ++ [b])).length = l.length := by
  intro l b hne
  rw [List.length_zip, List.length_append, List.length_tail, List.length_singleton]
  have := List.length_pos_of_ne_nil hne; omega

private lemma list_nodup_zip_left {α β : Type*} :
    ∀ {l : List α} {m : List β}, l.Nodup → (l.zip m).Nodup := by
  intro l m hnodup
  induction l generalizing m with
  | nil => simp
  | cons a t ih =>
    cases m with
    | nil => simp
    | cons b s =>
      rw [List.nodup_cons] at hnodup
      rw [List.zip_cons_cons, List.nodup_cons]
      exact ⟨fun hmem ↦ hnodup.1 (List.of_mem_zip hmem).1, ih hnodup.2⟩

private lemma list_zip_sum_sub (k : ℕ) :
    ∀ (m : List ℕ) (hm : m ≠ []), (∀ x ∈ m, x < k) → m.Pairwise (· < ·) →
      ((m.zip (m.tail ++ [k])).map (fun p ↦ p.2 - p.1)).sum = k - m.head hm := by
  intro m hm hlt hsort
  induction m with
  | nil => exact absurd rfl hm
  | cons a t ih =>
    cases t with
    | nil => simp
    | cons b t' =>
      obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp hsort
      have hab : a < b := hhead b (by simp)
      have hb : b < k := hlt b (by simp)
      have hih := ih (List.cons_ne_nil _ _) (fun x hx ↦ hlt x (by simp [hx])) htail
      simp only [List.tail_cons, List.cons_append, List.zip_cons_cons, List.map_cons,
        List.sum_cons, List.head_cons] at hih ⊢
      omega

private lemma list_zip_sum_Ico (k : ℕ) (f : ℕ → ℕ) :
    ∀ (m : List ℕ) (hm : m ≠ []), (∀ x ∈ m, x < k) → m.Pairwise (· < ·) →
      (∀ x ∈ m, f x = 0) →
      ((m.zip (m.tail ++ [k])).map (fun p ↦ ∑ i ∈ Finset.Ico (p.1 + 1) p.2, f i)).sum =
        ∑ i ∈ Finset.Ico (m.head hm) k, f i := by
  intro m hm hlt hsort hf0
  induction m with
  | nil => exact absurd rfl hm
  | cons a t ih =>
    have ha0 : f a = 0 := hf0 a (by simp)
    have ha_lt : a < k := hlt a (by simp)
    cases t with
    | nil =>
      simp only [List.tail_cons, List.nil_append, List.zip_cons_cons, List.zip_nil_right,
        List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, List.head_cons]
      rw [Finset.sum_eq_sum_Ico_succ_bot ha_lt, ha0, zero_add]
    | cons b t' =>
      obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp hsort
      have hab : a < b := hhead b (by simp)
      have hb : b < k := hlt b (by simp)
      have hih := ih (List.cons_ne_nil _ _) (fun x hx ↦ hlt x (by simp [hx]))
        htail (fun x hx ↦ hf0 x (by simp [hx]))
      simp only [List.tail_cons, List.cons_append, List.zip_cons_cons, List.map_cons,
        List.sum_cons, List.head_cons] at hih ⊢
      have hbot : ∑ i ∈ Finset.Ico (a + 1) b, f i = ∑ i ∈ Finset.Ico a b, f i := by
        rw [Finset.sum_eq_sum_Ico_succ_bot hab, ha0, zero_add]
      rw [hih, hbot, Finset.sum_Ico_consecutive f hab.le hb.le]

lemma list_zip_mem_bounds (k : ℕ) :
    ∀ (m : List ℕ), (∀ x ∈ m, x < k) → m.Pairwise (· < ·) →
      ∀ p ∈ m.zip (m.tail ++ [k]), p.1 < p.2 ∧ p.2 ≤ k ∧
        ∀ i : ℕ, p.1 < i → i < p.2 → i ∉ m := by
  intro m hlt hsort p hp
  induction m with
  | nil => simp at hp
  | cons a t ih =>
    cases t with
    | nil =>
      simp only [List.tail_cons, List.nil_append, List.zip_cons_cons, List.zip_nil_right,
        List.mem_singleton] at hp
      subst hp
      refine ⟨hlt a (by simp), le_rfl, fun i hi1 hi2 him ↦ ?_⟩
      simp at him; omega
    | cons b t' =>
      obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp hsort
      simp only [List.tail_cons, List.cons_append, List.zip_cons_cons, List.mem_cons] at hp
      have hab : a < b := hhead b (by simp)
      rcases hp with rfl | hp
      · refine ⟨hab, (hlt b (by simp)).le, fun i hi1 hi2 him ↦ ?_⟩
        rcases List.mem_cons.mp him with rfl | him
        · omega
        · rcases List.mem_cons.mp him with rfl | him
          · omega
          · have := (List.pairwise_cons.mp htail).1 i him; omega
      · obtain ⟨h1, h2, h3⟩ := ih (fun x hx ↦ hlt x (by simp [hx])) htail hp
        refine ⟨h1, h2, fun i hi1 hi2 him ↦ h3 i hi1 hi2 ?_⟩
        rcases List.mem_cons.mp him with rfl | him
        · have : p.1 ∈ b :: t' := (List.of_mem_zip hp).1
          have := hhead p.1 this; omega
        · exact him

private lemma exists_two_mem_of_sum_eq_length_add_one :
    ∀ (L : List ℕ), (∀ x ∈ L, 1 ≤ x) → L.sum = L.length + 1 → 2 ∈ L := by
  have hlen_le_sum : ∀ (M : List ℕ), (∀ x ∈ M, 1 ≤ x) → M.length ≤ M.sum := by
    intro M hM
    induction M with
    | nil => simp
    | cons a s ihs =>
      have ha := hM a (by simp)
      have hs := ihs fun y hy ↦ hM y (by simp [hy])
      simp; omega
  have hge3 : ∀ (L : List ℕ), (∀ x ∈ L, 1 ≤ x) → (∃ x ∈ L, 3 ≤ x) → L.length + 2 ≤ L.sum := by
    intro L
    induction L with
    | nil => rintro _ ⟨_, h, _⟩; cases h
    | cons a t ih =>
      intro hge ⟨x, hx, hx3⟩
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · have hsum := hlen_le_sum t fun y hy ↦ hge y (by simp [hy])
        simp; omega
      · have ha := hge a (by simp)
        have ht := ih (fun y hy ↦ hge y (by simp [hy])) ⟨x, hx, hx3⟩
        simp; omega
  have hones : ∀ (L : List ℕ), (∀ x ∈ L, x = 1) → L.sum = L.length := by
    intro L h1
    induction L with
    | nil => simp
    | cons a t ih =>
      have h1a := h1 a (by simp)
      simp only [List.sum_cons, List.length_cons]
      rw [h1a, ih fun y hy ↦ h1 y (by simp [hy]), add_comm]
  intro L hge hsum
  by_contra h2
  by_cases hex : ∃ x ∈ L, 3 ≤ x
  · have := hge3 L hge hex; omega
  · have h1 : ∀ x ∈ L, x = 1 := fun x hx ↦ by
      have hx1 := hge x hx
      have hx3 : ¬ 3 ≤ x := fun h ↦ hex ⟨x, hx, h⟩
      have hx2 : x ≠ 2 := fun h ↦ h2 (h ▸ hx)
      omega
    have := hones L h1; omega

private lemma list_two_mem_sum_le {P : List (ℕ × ℕ)} (hnodup : P.Nodup) {p q : ℕ × ℕ}
    (hp : p ∈ P) (hq : q ∈ P) (hpq : p ≠ q) :
    (p.2 - p.1) + (q.2 - q.1) ≤ (P.map fun r ↦ r.2 - r.1).sum := by
  have h1 : ∀ {L : List (ℕ × ℕ)} {x : ℕ × ℕ}, x ∈ L →
      x.2 - x.1 ≤ (L.map fun r ↦ r.2 - r.1).sum := by
    intro L x hx
    induction L with
    | nil => cases hx
    | cons a t ih =>
      rcases List.mem_cons.mp hx with rfl | hx'
      · simp
      · have := ih hx'; simp only [List.map_cons, List.sum_cons]; omega
  induction P with
  | nil => cases hp
  | cons a t ih =>
    rw [List.nodup_cons] at hnodup
    rcases List.mem_cons.mp hp with rfl | hp'
    · rcases List.mem_cons.mp hq with rfl | hq'
      · exact absurd rfl hpq
      · have := h1 hq'; simp only [List.map_cons, List.sum_cons]; omega
    · rcases List.mem_cons.mp hq with rfl | hq'
      · have := h1 hp'; simp only [List.map_cons, List.sum_cons]; omega
      · have := ih hnodup.2 hp' hq'; simp only [List.map_cons, List.sum_cons]; omega

lemma exists_excess_two_gap {k : ℕ} (hk : 4 ≤ k) {S : Finset (Fin 3 × Fin k)}
    (hS : IsSecureDominatingSet (pathGraph 3 □ cycleGraph k) (S : Set (Fin 3 × Fin k)))
    (hcard : S.card = k + 1) (hm0 : 2 ≤ typeCount S 0)
    (hno00 : ∀ i : Fin k,
      ¬ (colType S i = 0 ∧ colType S ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩ = 0)) :
    ∃ s d : ℕ, ∃ (_ : 1 ≤ d) (_ : d + 3 ≤ k),
      let S' := S.map (cylColRot k s).toEquiv.toEmbedding
      colType S' ⟨0, by omega⟩ = 0 ∧
      colType S' ⟨d + 1, by omega⟩ = 0 ∧
      (∀ j : Fin d, 1 ≤ colType S' ⟨j.val + 1, by omega⟩) ∧
      (∑ j : Fin d, (colType S' ⟨j.val + 1, by omega⟩ - 1)) = 2 := by
  have hz0 : ∃ z₀ : Fin k, colType S z₀ = 0 := by
    rw [typeCount_def] at hm0
    obtain ⟨z₀, hz₀⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter fun i : Fin k ↦
      colType S i = 0).card)
    exact ⟨z₀, (Finset.mem_filter.mp hz₀).2⟩
  obtain ⟨z₀, hz₀⟩ := hz0
  let S₀ := S.map (cylColRot k z₀.val).toEquiv.toEmbedding
  have hS₀ := isSecure_map_cylColRot (s := z₀.val) hS
  have hcard₀ : S₀.card = k + 1 := (Finset.card_map _).trans hcard
  have hm0₀ : 2 ≤ typeCount S₀ 0 := (typeCount_map_cylColRot (by omega) z₀.val S 0).symm ▸ hm0
  have h0_zero : colType S₀ ⟨0, by omega⟩ = 0 := by
    rw [colType_map_cylColRot (by omega)]
    exact (congrArg (colType S) (Fin.ext (by simp [Nat.mod_eq_of_lt z₀.isLt]))).trans hz₀
  have hno00₀ : ∀ i : Fin k,
      ¬ (colType S₀ i = 0 ∧ colType S₀ ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩ = 0) := by
    rintro i ⟨hi0, hi1⟩
    rw [colType_map_cylColRot (by omega)] at hi0 hi1
    refine hno00 ⟨(z₀.val + i.val) % k, Nat.mod_lt _ (by omega)⟩ ⟨hi0, ?_⟩
    convert hi1 using 2; ext; dsimp
    rw [Nat.mod_add_mod, Nat.add_mod z₀.val ((i.val + 1) % k) k, Nat.mod_mod, ← Nat.add_mod,
      add_assoc]
  let f : ℕ → ℕ := fun i ↦ if hi : i < k then colType S₀ ⟨i, hi⟩ else 0
  let zs : List ℕ := (List.range k).filter fun i ↦ decide (f i = 0)
  have hzs_mem : ∀ x, x ∈ zs ↔ x < k ∧ f x = 0 := fun x ↦ by
    simp [zs, List.mem_filter, List.mem_range]
  have hzs_head_mem : 0 ∈ zs := (hzs_mem 0).mpr ⟨by omega, by simp [f, h0_zero]⟩
  have hzs_ne : zs ≠ [] := List.ne_nil_of_mem hzs_head_mem
  have hzs_sort : zs.Pairwise (· < ·) := List.Pairwise.filter _ List.pairwise_lt_range
  have hzs_head0 : zs.head hzs_ne = 0 := by
    have aux : ∀ (l : List ℕ) (hl : l ≠ []), l.Pairwise (· < ·) → 0 ∈ l → l.head hl = 0 := by
      rintro (_ | ⟨h, t⟩) hl hs h0
      · exact absurd rfl hl
      · rcases List.mem_cons.mp h0 with rfl | ht
        · rfl
        · have := (List.pairwise_cons.mp hs).1 0 ht; omega
    exact aux zs hzs_ne hzs_sort hzs_head_mem
  have hzs_len : zs.length = typeCount S₀ 0 := by
    rw [typeCount_def, ← List.toFinset_card_of_nodup hzs_sort.nodup]
    refine Finset.card_bij (fun x hx ↦ ⟨x, (hzs_mem x).mp (List.mem_toFinset.mp hx) |>.1⟩)
      ?_ ?_ ?_
    · intro x hx
      rw [List.mem_toFinset, hzs_mem] at hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [f, hx.1] using hx.2⟩
    · intro a _ b _ h; exact congrArg Fin.val h
    · intro i hi
      refine ⟨i.val, List.mem_toFinset.mpr ((hzs_mem i.val).mpr ⟨i.isLt, ?_⟩), rfl⟩
      simpa [f, i.isLt] using (Finset.mem_filter.mp hi).2
  let pairs := zs.zip (zs.tail ++ [k])
  have hgap_ge : ∀ p ∈ pairs, 1 ≤ ∑ i ∈ Finset.Ico (p.1 + 1) p.2, (f i - 1) ∧
      p.1 + 2 ≤ p.2 := by
    intro p hp
    obtain ⟨_, hp2k, hnot⟩ := list_zip_mem_bounds k zs
      (fun x hx ↦ (hzs_mem x).mp hx |>.1) hzs_sort p hp
    have hp1_mem : p.1 ∈ zs := (List.of_mem_zip hp).1
    have hp1_0 : f p.1 = 0 := ((hzs_mem p.1).mp hp1_mem).2
    have hp1_lt : p.1 < k := ((hzs_mem p.1).mp hp1_mem).1
    have hp2_0 : colType S₀ ⟨p.2 % k, Nat.mod_lt _ (by omega)⟩ = 0 := by
      by_cases hp2_eq : p.2 = k
      · exact (congrArg (colType S₀) (Fin.ext (by simp [hp2_eq]))).trans h0_zero
      · have hp2_mem : p.2 ∈ zs := by
          have := (List.of_mem_zip hp).2
          rw [List.mem_append, List.mem_singleton] at this
          exact this.elim List.mem_of_mem_tail (fun h ↦ absurd h hp2_eq)
        have hlt2 := ((hzs_mem p.2).mp hp2_mem).1
        have hf2 := ((hzs_mem p.2).mp hp2_mem).2
        have hcol2 : colType S₀ ⟨p.2, hlt2⟩ = 0 := by simpa [f, hlt2] using hf2
        exact (congrArg (colType S₀) (Fin.ext (by simp [Nat.mod_eq_of_lt hlt2]))).trans hcol2
    have hp_no00 : p.1 + 2 ≤ p.2 := by
      by_contra hlt
      have heq : p.2 = p.1 + 1 := by omega
      have h10 : colType S₀ ⟨p.1, hp1_lt⟩ = 0 := by simpa [f, hp1_lt] using hp1_0
      exact hno00₀ ⟨p.1, hp1_lt⟩ ⟨h10, heq ▸ hp2_0⟩
    have hd_pos : 1 ≤ p.2 - p.1 - 1 := by omega
    have hidx0 : colType S₀ ⟨(p.2 % k) % k, Nat.mod_lt _ (by omega)⟩ = 0 := by
      simpa [Nat.mod_mod] using hp2_0
    have hidx_end : colType S₀ ⟨(p.2 % k + (k - (p.2 - p.1 - 1)) - 1) % k,
        Nat.mod_lt _ (by omega)⟩ = 0 := by
      have hidx : (p.2 % k + (k - (p.2 - p.1 - 1)) - 1) % k = p.1 := by
        by_cases hp2_eq : p.2 = k
        · rw [hp2_eq, Nat.mod_self, zero_add,
            show k - (k - p.1 - 1) - 1 = p.1 by omega, Nat.mod_eq_of_lt hp1_lt]
        · have hp2_lt : p.2 < k := by omega
          rw [Nat.mod_eq_of_lt hp2_lt,
            show p.2 + (k - (p.2 - p.1 - 1)) - 1 = p.1 + 1 * k by omega,
            Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hp1_lt]
      exact (congrArg (colType S₀) (Fin.ext hidx)).trans (by simpa [f, hp1_lt] using hp1_0)
    have htrim := cycle_trim_block (by omega) (l := k - (p.2 - p.1 - 1)) (by omega) (by omega)
      (p.2 % k) hS₀ hidx0 hidx_end
    have hsub : k - (k - (p.2 - p.1 - 1)) = p.2 - p.1 - 1 := by omega
    rw [hsub] at htrim
    have htrim' : secureDominationNumber (pathGraph 3 □ pathGraph (p.2 - p.1 - 1)) +
        ∑ j : Fin (k - (p.2 - p.1 - 1)),
          colType S₀ ⟨(p.2 % k + j.val) % k, Nat.mod_lt _ (by omega)⟩ ≤ S₀.card := htrim
    have hge := succ_le_secureDominationNumber_pathGraph_three_boxProd_pathGraph hd_pos
    have hcomp : ∑ j : Fin (k - (p.2 - p.1 - 1)),
        colType S₀ ⟨(p.2 % k + j.val) % k, Nat.mod_lt _ (by omega)⟩ +
        ∑ i ∈ Finset.Ico (p.1 + 1) p.2, f i = S₀.card := by
      rw [← sum_colType_eq_card S₀]
      have hsum_all : (∑ i : Fin k, colType S₀ i) = ∑ x ∈ Finset.range k, f x := by
        rw [← Fin.sum_univ_eq_sum_range f k]
        exact Finset.sum_congr rfl fun x _ ↦ by simp [f, x.isLt]
      let g₁ : ℕ → ℕ := fun j ↦ colType S₀ ⟨(p.2 % k + j) % k, Nat.mod_lt _ (by omega)⟩
      have hrot_sum : (∑ j : Fin (k - (p.2 - p.1 - 1)),
          colType S₀ ⟨(p.2 % k + j.val) % k, Nat.mod_lt _ (by omega)⟩) =
          ∑ i ∈ Finset.Ico p.2 k, f i + ∑ i ∈ Finset.range (p.1 + 1), f i := by
        change (∑ j : Fin (k - (p.2 - p.1 - 1)), g₁ j.val) = _
        rw [Fin.sum_univ_eq_sum_range g₁ (k - (p.2 - p.1 - 1)),
          show k - (p.2 - p.1 - 1) = (k - p.2) + (p.1 + 1) by omega, Finset.sum_range_add]
        refine congrArg₂ (· + ·) ?_ ?_
        · rw [Finset.sum_Ico_eq_sum_range]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hj_lt : j < k - p.2 := Finset.mem_range.mp hj
          simp only [g₁, f, show p.2 + j < k by omega, dite_true]
          exact congrArg (colType S₀) (Fin.ext (by
            dsimp only; rw [Nat.mod_add_mod, Nat.mod_eq_of_lt (by omega)]))
        · refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hj_lt : j < p.1 + 1 := Finset.mem_range.mp hj
          simp only [g₁, f, show j < k by omega, dite_true]
          exact congrArg (colType S₀) (Fin.ext (by
            dsimp only; rw [Nat.mod_add_mod, show p.2 + (k - p.2 + j) = j + 1 * k by omega,
              Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]))
      have h_s1 := Finset.sum_Ico_consecutive f (Nat.zero_le (p.1 + 1)) (by omega : p.1 + 1 ≤ p.2)
      have h_s2 := Finset.sum_Ico_consecutive f (Nat.zero_le p.2) hp2k
      simp only [← Finset.range_eq_Ico] at h_s1 h_s2
      rw [hsum_all, hrot_sum]
      omega
    have hw_ge : p.2 - p.1 ≤ ∑ i ∈ Finset.Ico (p.1 + 1) p.2, f i := by omega
    have hnonneg : ∀ i ∈ Finset.Ico (p.1 + 1) p.2, 1 ≤ f i := fun i hi ↦ by
      rw [Finset.mem_Ico] at hi
      by_contra h0
      exact hnot i (by omega) hi.2 ((hzs_mem i).mpr ⟨by omega, by omega⟩)
    have hsum_sub : ∑ i ∈ Finset.Ico (p.1 + 1) p.2, (f i - 1) + (p.2 - p.1 - 1) =
        ∑ i ∈ Finset.Ico (p.1 + 1) p.2, f i := by
      have hadd := Finset.sum_add_distrib (s := Finset.Ico (p.1 + 1) p.2)
        (f := fun i ↦ f i - 1) (g := fun _ ↦ 1)
      have hcon : ∑ i ∈ Finset.Ico (p.1 + 1) p.2, (f i - 1 + 1) =
          ∑ i ∈ Finset.Ico (p.1 + 1) p.2, f i :=
        Finset.sum_congr rfl fun i hi ↦ by have := hnonneg i hi; omega
      simp only [Finset.sum_const, Nat.card_Ico, smul_eq_mul, mul_one] at hadd
      rw [show p.2 - (p.1 + 1) = p.2 - p.1 - 1 by omega] at hadd
      rw [← hadd, hcon]
    exact ⟨by omega, hp_no00⟩
  let L := pairs.map (fun p ↦ ∑ i ∈ Finset.Ico (p.1 + 1) p.2, (f i - 1))
  have hL_ge : ∀ x ∈ L, 1 ≤ x := by
    intro x hx; rw [List.mem_map] at hx
    rcases hx with ⟨p, hp, rfl⟩; exact (hgap_ge p hp).1
  have hL_sum : L.sum = L.length + 1 := by
    have hzs_len_pos : 0 < zs.length := List.length_pos_of_ne_nil hzs_ne
    have hlen : L.length = zs.length := by
      dsimp [L, pairs]
      rw [List.length_map, list_zip_tail_length zs k hzs_ne]
    have hsub : ((pairs.map (fun p ↦ p.2 - p.1)).sum) = k := by
      simpa [hzs_head0] using list_zip_sum_sub k zs hzs_ne (fun x hx ↦ (hzs_mem x).mp hx |>.1)
        hzs_sort
    have hfsum : (pairs.map (fun p ↦ ∑ i ∈ Finset.Ico (p.1 + 1) p.2, f i)).sum = k + 1 := by
      rw [list_zip_sum_Ico k f zs hzs_ne (fun x hx ↦ (hzs_mem x).mp hx |>.1) hzs_sort
        (fun x hx ↦ (hzs_mem x).mp hx |>.2), hzs_head0, ← Finset.range_eq_Ico]
      rw [← hcard₀, ← sum_colType_eq_card S₀, ← Fin.sum_univ_eq_sum_range f k]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [f, i.isLt]
    have hpair_eq : ∀ p ∈ pairs,
        ∑ i ∈ Finset.Ico (p.1 + 1) p.2, (f i - 1) + (p.2 - p.1 - 1) =
          ∑ i ∈ Finset.Ico (p.1 + 1) p.2, f i := fun p hp ↦ by
      obtain ⟨_, hp2k, hnot⟩ := list_zip_mem_bounds k zs
        (fun x hx ↦ (hzs_mem x).mp hx |>.1) hzs_sort p hp
      have hnonneg : ∀ i ∈ Finset.Ico (p.1 + 1) p.2, 1 ≤ f i := fun i hi ↦ by
        rw [Finset.mem_Ico] at hi
        by_contra h0
        exact hnot i (by omega) hi.2 ((hzs_mem i).mpr ⟨by omega, by omega⟩)
      have hadd := Finset.sum_add_distrib (s := Finset.Ico (p.1 + 1) p.2)
        (f := fun i ↦ f i - 1) (g := fun _ ↦ 1)
      have hcon : ∑ i ∈ Finset.Ico (p.1 + 1) p.2, (f i - 1 + 1) =
          ∑ i ∈ Finset.Ico (p.1 + 1) p.2, f i :=
        Finset.sum_congr rfl fun i hi ↦ by have := hnonneg i hi; omega
      simp only [Finset.sum_const, Nat.card_Ico, smul_eq_mul, mul_one] at hadd
      rw [show p.2 - (p.1 + 1) = p.2 - p.1 - 1 by omega] at hadd
      rw [← hadd, hcon]
    have hm_sum : ∀ (P : List (ℕ × ℕ)) (g₁ g₂ g₃ : ℕ × ℕ → ℕ),
        (∀ p ∈ P, g₁ p + g₂ p = g₃ p) →
        (P.map g₁).sum + (P.map g₂).sum = (P.map g₃).sum := by
      intro P g₁ g₂ g₃ h
      induction P with
      | nil => simp
      | cons a t ih =>
        have ha := h a (by simp)
        have ht := ih fun p hp ↦ h p (by simp [hp])
        simp; omega
    have h1 := hm_sum pairs (fun p ↦ ∑ i ∈ Finset.Ico (p.1 + 1) p.2, (f i - 1))
      (fun p ↦ p.2 - p.1 - 1) (fun p ↦ ∑ i ∈ Finset.Ico (p.1 + 1) p.2, f i) hpair_eq
    have h2 := hm_sum pairs (fun p ↦ p.2 - p.1 - 1) (fun _ ↦ 1) (fun p ↦ p.2 - p.1)
      fun p hp ↦ by have := (hgap_ge p hp).2; omega
    have h3 : (pairs.map (fun _ : ℕ × ℕ ↦ 1)).sum = zs.length := by
      have hconst : ∀ (P : List (ℕ × ℕ)), (P.map (fun _ : ℕ × ℕ ↦ 1)).sum = P.length := by
        intro P; induction P with | nil => simp | cons _ _ ih => simp; omega
      rw [hconst, list_zip_tail_length zs k hzs_ne]
    dsimp [L] at *
    omega
  obtain ⟨p, hp, hp_ex⟩ : ∃ p ∈ pairs, ∑ i ∈ Finset.Ico (p.1 + 1) p.2, (f i - 1) = 2 := by
    have hmem := exists_two_mem_of_sum_eq_length_add_one L hL_ge hL_sum
    rw [List.mem_map] at hmem; exact hmem
  obtain ⟨hp12, hp2k, hnot⟩ := list_zip_mem_bounds k zs
    (fun x hx ↦ (hzs_mem x).mp hx |>.1) hzs_sort p hp
  have hp_len := (hgap_ge p hp).2
  have hmax_len : p.2 - p.1 - 1 ≤ k - 3 := by
    have hnodup : pairs.Nodup := list_nodup_zip_left hzs_sort.nodup
    have hplen : pairs.length = zs.length := list_zip_tail_length zs k hzs_ne
    have hother : ∃ q ∈ pairs, q ≠ p := by
      by_contra hnone; push Not at hnone
      have hlen : pairs.length ≤ 1 := by
        rcases hp_eq : pairs with _ | ⟨a, t⟩
        · simp
        · rcases t with _ | ⟨b, t'⟩
          · simp
          · have ha := hnone a (hp_eq ▸ by simp)
            have hb := hnone b (hp_eq ▸ by simp)
            have hnd := hp_eq ▸ hnodup
            have hab : a ≠ b := fun heq ↦ (List.nodup_cons.mp hnd).1 (heq ▸ by simp)
            exact absurd (ha.trans hb.symm) hab
      omega
    obtain ⟨q, hq, hqp⟩ := hother
    have hq_len := (hgap_ge q hq).2
    have h2_sum := list_two_mem_sum_le hnodup hp hq hqp.symm
    have hsub := list_zip_sum_sub k zs hzs_ne (fun x hx ↦ (hzs_mem x).mp hx |>.1) hzs_sort
    rw [hzs_head0, Nat.sub_zero] at hsub
    change (pairs.map (fun r ↦ r.2 - r.1)).sum = k at hsub
    omega
  have hp1_lt : p.1 < k := ((hzs_mem p.1).mp (List.of_mem_zip hp).1).1
  refine ⟨z₀.val + p.1, p.2 - p.1 - 1, by omega, by omega, ?_, ?_, ?_, ?_⟩
  · rw [colType_map_cylColRot (by omega)]
    have h0' := ((hzs_mem p.1).mp (List.of_mem_zip hp).1).2
    have heq := colType_map_cylColRot (by omega) z₀.val S ⟨p.1, hp1_lt⟩
    simp only [f, hp1_lt, dite_true] at h0'
    exact heq.symm.trans h0'
  · rw [colType_map_cylColRot (by omega)]
    have hmod : (z₀.val + p.1 + (p.2 - p.1 - 1 + 1)) % k = (z₀.val + p.2 % k) % k := by
      rw [show z₀.val + p.1 + (p.2 - p.1 - 1 + 1) = z₀.val + p.2 by omega, Nat.add_mod,
        Nat.mod_eq_of_lt z₀.isLt]
    have hp2_0 : colType S₀ ⟨p.2 % k, Nat.mod_lt _ (by omega)⟩ = 0 := by
      by_cases hp2_eq : p.2 = k
      · exact (congrArg (colType S₀) (Fin.ext (by simp [hp2_eq]))).trans h0_zero
      · have hp2_mem : p.2 ∈ zs := by
          have := (List.of_mem_zip hp).2
          rw [List.mem_append, List.mem_singleton] at this
          exact this.elim List.mem_of_mem_tail (fun h ↦ absurd h hp2_eq)
        have hlt2 := ((hzs_mem p.2).mp hp2_mem).1
        have hf2 := ((hzs_mem p.2).mp hp2_mem).2
        have hcol2 : colType S₀ ⟨p.2, hlt2⟩ = 0 := by simpa [f, hlt2] using hf2
        exact (congrArg (colType S₀) (Fin.ext (by simp [Nat.mod_eq_of_lt hlt2]))).trans hcol2
    have heq := colType_map_cylColRot (by omega) z₀.val S ⟨p.2 % k, Nat.mod_lt _ (by omega)⟩
    convert heq.symm.trans hp2_0 using 2; exact Fin.ext hmod
  · intro j
    rw [colType_map_cylColRot (by omega)]
    have hj_lt : p.1 + 1 + j.val < p.2 := by have := j.isLt; omega
    have hj_k : p.1 + 1 + j.val < k := lt_of_lt_of_le hj_lt hp2k
    have hnotj : ¬ f (p.1 + 1 + j.val) = 0 := fun h0 ↦
      hnot (p.1 + 1 + j.val) (by omega) hj_lt ((hzs_mem _).mpr ⟨hj_k, h0⟩)
    have heq := colType_map_cylColRot (by omega) z₀.val S ⟨p.1 + 1 + j.val, hj_k⟩
    have hmod : (z₀.val + p.1 + (j.val + 1)) % k = (z₀.val + (p.1 + 1 + j.val)) % k := by
      congr 1; omega
    rw [show (⟨(z₀.val + p.1 + (j.val + 1)) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) =
        ⟨(z₀.val + (p.1 + 1 + j.val)) % k, Nat.mod_lt _ (by omega)⟩ from Fin.ext hmod, ← heq]
    simp only [f, hj_k, dite_true] at hnotj
    change 1 ≤ colType S₀ ⟨p.1 + 1 + j.val, hj_k⟩
    omega
  · have hsum_lhs : (∑ j : Fin (p.2 - p.1 - 1),
        (colType (S.map (cylColRot k (z₀.val + p.1)).toEquiv.toEmbedding)
          ⟨j.val + 1, by omega⟩ - 1)) =
        ∑ i ∈ Finset.Ico (p.1 + 1) p.2, (f i - 1) := by
      rw [Finset.sum_Ico_eq_sum_range, show p.2 - (p.1 + 1) = p.2 - p.1 - 1 by omega,
        ← Fin.sum_univ_eq_sum_range (fun j ↦ f (p.1 + 1 + j) - 1) (p.2 - p.1 - 1)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hjk : p.1 + 1 + j.val < k := by have := j.isLt; omega
      rw [colType_map_cylColRot (by omega)]
      have heq := colType_map_cylColRot (by omega) z₀.val S ⟨p.1 + 1 + j.val, hjk⟩
      have hmod : (z₀.val + p.1 + (j.val + 1)) % k = (z₀.val + (p.1 + 1 + j.val)) % k := by
        congr 1; omega
      rw [show (⟨(z₀.val + p.1 + (j.val + 1)) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) =
          ⟨(z₀.val + (p.1 + 1 + j.val)) % k, Nat.mod_lt _ (by omega)⟩ from Fin.ext hmod, ← heq]
      simp only [f, hjk, dite_true]
      rfl
    exact hsum_lhs.trans hp_ex

end BlockTrimmingAndGaps

end Papers.arxiv_2103_01406
