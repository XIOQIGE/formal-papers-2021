module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Deepak Sehrawat, Bikash Bhattacharjya, "RNA
   Number of Some Parity Signed Generalized Petersen Graphs", arXiv:2110.03264,
   https://arxiv.org/abs/2110.03264. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_03264.ForbiddenCuts

/-!
# Main *rna* Number Bounds and `P(n, 1)` Evaluation (`arXiv:2110.03264`, Section 4.1)

This module formalizes the Section 4 introduction and Subsection 4.1 of `arXiv:2110.03264` on
generalized Petersen graphs `SimpleGraph.generalizedPetersenGraph n k` under standard Lean axioms:

1. **Edge-connectivity lower bound and sharp general bounds (Theorems 6–7)**:
   - `Papers.arxiv_2110_03264.rnaNumber_ge_of_edgeConnectivity_eq`: `κ'(G) = k → k ≤ σ⁻(G)`.
   - `Papers.arxiv_2110_03264.gpUpperParityEquiv` and
     `Papers.arxiv_2110_03264.negEdgeCount_paritySignature_gpUpperParityEquiv`: explicit parity
     labeling `f(u_i) = 2i + 1`, `f(v_i) = 2i + 2` achieving `n` negative edges.
   - `Papers.arxiv_2110_03264.rnaNumber_generalizedPetersenGraph_bounds`: `3 ≤ σ⁻(P(n, k)) ≤ n`.
2. **Coprime inner-cycle lower bounds and Remark 1 (Theorems 8–9, Remark 1)**:
   - `Papers.arxiv_2110_03264.rnaNumber_generalizedPetersenGraph_bounds_of_coprime`:
     `5 ≤ σ⁻(P(n, k)) ≤ n` for `n ≥ 5`, `k ≥ 2`, `gcd(n, k) = 1`.
   - `Papers.arxiv_2110_03264.four_le_rnaNumber_generalizedPetersenGraph`:
     `4 ≤ σ⁻(P(n, k))` for `n ≥ 4`.
   - `Papers.arxiv_2110_03264.rnaNumber_generalizedPetersenGraph_bounds_of_even_coprime`:
     `6 ≤ σ⁻(P(n, k)) ≤ n` for even `n ≥ 8`, `k ≥ 3`, `gcd(n, k) = 1`.
3. **Exact *rna* number of `P(n, 1)` (Lemma 4 and Theorem 10)**:
   - `Papers.arxiv_2110_03264.rnaNumber_generalizedPetersenGraph_three_one`: `σ⁻(P(3, 1)) = 3`.
   - `Papers.arxiv_2110_03264.gpEvenStepOneParityEquiv`,
     `Papers.arxiv_2110_03264.negEdgeCount_paritySignature_gpEvenStepOneParityEquiv`,
     `Papers.arxiv_2110_03264.gpOddStepOneParityEquiv`, and
     `Papers.arxiv_2110_03264.negEdgeCount_paritySignature_gpOddStepOneParityEquiv`:
     explicit parity labelings for `P(2l, 1)` and `P(2l + 1, 1)`.
   - `Papers.arxiv_2110_03264.rnaNumber_generalizedPetersenGraph_even_step_one`,
     `Papers.arxiv_2110_03264.rnaNumber_generalizedPetersenGraph_odd_step_one`, and
     `Papers.arxiv_2110_03264.rnaNumber_generalizedPetersenGraph_step_one`.

## Main declarations

* `Papers.arxiv_2110_03264.rnaNumber_ge_of_edgeConnectivity_eq`
* `Papers.arxiv_2110_03264.gpUpperParityEquiv`,
  `Papers.arxiv_2110_03264.negEdgeCount_paritySignature_gpUpperParityEquiv`,
  `Papers.arxiv_2110_03264.rnaNumber_generalizedPetersenGraph_bounds`
* `Papers.arxiv_2110_03264.rnaNumber_generalizedPetersenGraph_bounds_of_coprime`
* `Papers.arxiv_2110_03264.four_le_rnaNumber_generalizedPetersenGraph`
* `Papers.arxiv_2110_03264.rnaNumber_generalizedPetersenGraph_bounds_of_even_coprime`
* `Papers.arxiv_2110_03264.rnaNumber_generalizedPetersenGraph_three_one`
* `Papers.arxiv_2110_03264.gpEvenStepOneParityEquiv`,
  `Papers.arxiv_2110_03264.negEdgeCount_paritySignature_gpEvenStepOneParityEquiv`,
  `Papers.arxiv_2110_03264.gpOddStepOneParityEquiv`,
  `Papers.arxiv_2110_03264.negEdgeCount_paritySignature_gpOddStepOneParityEquiv`,
  `Papers.arxiv_2110_03264.rnaNumber_generalizedPetersenGraph_even_step_one`,
  `Papers.arxiv_2110_03264.rnaNumber_generalizedPetersenGraph_odd_step_one`,
  `Papers.arxiv_2110_03264.rnaNumber_generalizedPetersenGraph_step_one`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2110.03264`), Section 4 intro
and Subsection 4.1:

* Theorem 6 (``):
  `Papers.arxiv_2110_03264.rnaNumber_ge_of_edgeConnectivity_eq`.
* Theorem 7 (``):
  `Papers.arxiv_2110_03264.rnaNumber_generalizedPetersenGraph_bounds`.
* Theorem 8 (``):
  `Papers.arxiv_2110_03264.rnaNumber_generalizedPetersenGraph_bounds_of_coprime`.
* Remark 1 (``):
  `Papers.arxiv_2110_03264.four_le_rnaNumber_generalizedPetersenGraph`.
* Theorem 9 (``):
  `Papers.arxiv_2110_03264.rnaNumber_generalizedPetersenGraph_bounds_of_even_coprime`.
* Lemma 4 (``):
  `Papers.arxiv_2110_03264.rnaNumber_generalizedPetersenGraph_three_one`.
* Theorem 10 (``):
  `Papers.arxiv_2110_03264.rnaNumber_generalizedPetersenGraph_even_step_one`,
  `Papers.arxiv_2110_03264.rnaNumber_generalizedPetersenGraph_odd_step_one`,
  `Papers.arxiv_2110_03264.rnaNumber_generalizedPetersenGraph_step_one`.

## Formalization Notes

None for Section 4 intro and Subsection 4.1.
-/

public section

namespace Papers.arxiv_2110_03264

open SimpleGraph Finset

/-! ### 1. General Lower Bound and Sharp Bounds on `GP(n, k)` (Theorems 6–7) -/

section GeneralBounds

/-- Any finite simple graph `G` with finite edge-connectivity `G.edgeConnectivity = k` satisfies
`k ≤ G.rnaNumber`. -/
theorem rnaNumber_ge_of_edgeConnectivity_eq {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} (hk : G.edgeConnectivity = k) :
    k ≤ G.rnaNumber :=
  SimpleGraph.le_rnaNumber_of_edgeConnectivity_eq_nat hk

/-- Explicit parity vertex labeling `f(u_i) = 2i + 1`, `f(v_i) = 2i + 2` on `GP(n, k)`
(represented in 0-based `Fin |V|`). -/
@[expose] def gpUpperParityEquiv (n : ℕ) [NeZero n] :
    (ZMod n ⊕ ZMod n) ≃ Fin (Fintype.card (ZMod n ⊕ ZMod n)) where
  toFun
    | .inl i => ⟨2 * i.val, by
        have hlt := ZMod.val_lt i
        rw [Fintype.card_sum, ZMod.card n]
        omega⟩
    | .inr i => ⟨2 * i.val + 1, by
        have hlt := ZMod.val_lt i
        rw [Fintype.card_sum, ZMod.card n]
        omega⟩
  invFun x :=
    if x.val % 2 = 0 then .inl ((x.val / 2 : ℕ) : ZMod n)
    else .inr ((x.val / 2 : ℕ) : ZMod n)
  left_inv x := by
    cases x with
    | inl i =>
      simp only [Nat.mul_mod_right, ↓reduceIte,
        show 2 * i.val / 2 = i.val by omega, ZMod.natCast_zmod_val]
    | inr i =>
      have hmod : (2 * i.val + 1) % 2 = 1 := by omega
      simp only [hmod, one_ne_zero, ↓reduceIte,
        show (2 * i.val + 1) / 2 = i.val by omega, ZMod.natCast_zmod_val]
  right_inv x := by
    have hcard : Fintype.card (ZMod n ⊕ ZMod n) = 2 * n := by
      rw [Fintype.card_sum, ZMod.card n]
      omega
    have hx : x.val < 2 * n := hcard ▸ x.isLt
    by_cases h : x.val % 2 = 0
    · simp only [h, ↓reduceIte]
      apply Fin.ext
      dsimp only
      rw [ZMod.val_natCast_of_lt (by omega)]
      omega
    · simp only [h, ↓reduceIte]
      apply Fin.ext
      dsimp only
      rw [ZMod.val_natCast_of_lt (by omega)]
      omega

/-- Evaluation of `gpUpperParityEquiv n` on outer vertices `.inl i`. -/
@[simp, grind =]
theorem gpUpperParityEquiv_inl_val (n : ℕ) [NeZero n] (i : ZMod n) :
    (gpUpperParityEquiv n (.inl i)).val = 2 * i.val := rfl

/-- Evaluation of `gpUpperParityEquiv n` on inner vertices `.inr i`. -/
@[simp, grind =]
theorem gpUpperParityEquiv_inr_val (n : ℕ) [NeZero n] (i : ZMod n) :
    (gpUpperParityEquiv n (.inr i)).val = 2 * i.val + 1 := rfl

private lemma oddParitySet_gpUpperParityEquiv (n : ℕ) [NeZero n] :
    oddParitySet (gpUpperParityEquiv n) = Finset.univ.image Sum.inl := by
  ext x
  cases x with
  | inl i =>
    simp [mem_oddParitySet_iff]
  | inr i =>
    simp only [mem_oddParitySet_iff, gpUpperParityEquiv_inr_val, Finset.mem_image,
      Finset.mem_univ, reduceCtorEq, and_false, exists_false, iff_false]
    omega

private lemma gpOuterSet_image_inl (n : ℕ) [NeZero n] :
    gpOuterSet n (Finset.univ.image (Sum.inl : ZMod n → ZMod n ⊕ ZMod n)) = Finset.univ := by
  ext i
  simp [mem_gpOuterSet_iff]

private lemma gpInnerSet_image_inl (n : ℕ) [NeZero n] :
    gpInnerSet n (Finset.univ.image (Sum.inl : ZMod n → ZMod n ⊕ ZMod n)) = ∅ := by
  ext i
  simp [mem_gpInnerSet_iff]

private lemma gpSpokeCrossFinset_image_inl (n : ℕ) [NeZero n] :
    gpSpokeCrossFinset n (Finset.univ.image (Sum.inl : ZMod n → ZMod n ⊕ ZMod n)) =
      Finset.univ := by
  ext i
  simp [mem_gpSpokeCrossFinset_iff]

/-- The explicit parity signature induced by `gpUpperParityEquiv n` has exactly `n` negative
edges in `GP(n, k)`. -/
theorem negEdgeCount_paritySignature_gpUpperParityEquiv {n k : ℕ} [NeZero n] (hn : 3 ≤ n)
    (hk : 1 ≤ k) (hnk : 2 * k < n) :
    negEdgeCount
        (paritySignature (G := generalizedPetersenGraph n k) (gpUpperParityEquiv n)) = n := by
  rw [paritySignature_eq_switchSet_evenParitySet, negEdgeCount_switchSet_allPositive,
    ← edgeBoundaryFinset_compl, compl_evenParitySet, oddParitySet_gpUpperParityEquiv,
    card_edgeBoundaryFinset_generalizedPetersenGraph hn hk hnk, gpOuterSet_image_inl,
    gpInnerSet_image_inl, gpSpokeCrossFinset_image_inl]
  simp [ZMod.card n]

/-- For `3 ≤ n`, `1 ≤ k`, and `2 * k < n`, `3 ≤ (generalizedPetersenGraph n k).rnaNumber ≤ n`. -/
theorem rnaNumber_generalizedPetersenGraph_bounds {n k : ℕ} [NeZero n] (hn : 3 ≤ n)
    (hk : 1 ≤ k) (hnk : 2 * k < n) :
    3 ≤ (generalizedPetersenGraph n k).rnaNumber ∧
      (generalizedPetersenGraph n k).rnaNumber ≤ n := by
  refine ⟨rnaNumber_ge_of_edgeConnectivity_eq
    (edgeConnectivity_generalizedPetersenGraph hn hk hnk), ?_⟩
  have hA : (Finset.univ.image (Sum.inl : ZMod n → ZMod n ⊕ ZMod n)).card = n := by
    rw [Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_univ, ZMod.card n]
  calc
    (generalizedPetersenGraph n k).rnaNumber ≤
        ((generalizedPetersenGraph n k).edgeBoundaryFinset
          (Finset.univ.image (Sum.inl : ZMod n → ZMod n ⊕ ZMod n))).card :=
      rnaNumber_generalizedPetersenGraph_le_of_set hA
    _ = n := by
      rw [card_edgeBoundaryFinset_generalizedPetersenGraph hn hk hnk, gpOuterSet_image_inl,
        gpInnerSet_image_inl, gpSpokeCrossFinset_image_inl]
      simp [ZMod.card n]

end GeneralBounds

/-! ### 2. Coprime Bounds and Remark 1 (Theorems 8–9, Remark 1) -/

section CoprimeBounds

private lemma gpOuterSet_eq_gpInnerSet_of_spokes_zero {n : ℕ} [NeZero n]
    {A : Finset (ZMod n ⊕ ZMod n)} (hsp : (gpSpokeCrossFinset n A).card = 0) :
    gpOuterSet n A = gpInnerSet n A := by
  have hsp_empty : gpSpokeCrossFinset n A = ∅ := Finset.card_eq_zero.mp hsp
  ext i
  rw [mem_gpOuterSet_iff, mem_gpInnerSet_iff]
  have hi : ZMod.finEquiv n i ∉ gpSpokeCrossFinset n A := by simp [hsp_empty]
  rw [mem_gpSpokeCrossFinset_iff] at hi
  tauto

private lemma mem_stepArc_one_zero_iff {n m : ℕ} [NeZero n] (hm : m ≤ n) (x : Fin n) :
    x ∈ stepArc 1 (0 : Fin n) m ↔ x.val < m := by
  rw [mem_stepArc_iff]
  constructor
  · rintro ⟨t, ht, rfl⟩
    simp only [stepAdvance_def, Fin.val_zero, zero_add, mul_one]
    rw [Nat.mod_eq_of_lt (by omega)]
    exact ht
  · intro hx
    refine ⟨x.val, hx, ?_⟩
    apply Fin.ext
    simp only [stepAdvance_def, Fin.val_zero, zero_add, mul_one]
    exact Nat.mod_eq_of_lt x.isLt

private lemma card_le_stepExitFinset_stepArc_one_zero {n k : ℕ} [NeZero n] (hk : 2 ≤ k)
    (hnk : 2 * k < n) (heven : Even n) :
    k ≤ (stepExitFinset n k (by omega) (stepArc 1 (0 : Fin n) (n / 2))).card := by
  obtain ⟨m, rfl⟩ := heven
  have hm_eq : (m + m) / 2 = m := by omega
  have hkm : k < m := by omega
  rw [hm_eq]
  calc
    k = (Finset.Ico (m - k) m).card := by rw [Nat.card_Ico]; omega
    _ ≤ (stepExitFinset (m + m) k (by omega) (stepArc 1 (0 : Fin (m + m)) m)).card := by
      let f : ℕ → Fin (m + m) := fun i ↦ if hi : i < m + m then ⟨i, hi⟩ else 0
      have hf : ∀ i, i < m + m → (f i).val = i := fun i hi ↦ by simp [f, hi]
      refine Finset.card_le_card_of_injOn f ?_ ?_
      · intro i hi
        simp only [Finset.mem_coe, Finset.mem_Ico] at hi
        rw [Finset.mem_coe, mem_stepExitFinset_iff, mem_stepArc_one_zero_iff (by omega),
          mem_stepArc_one_zero_iff (by omega), hf i (by omega)]
        refine ⟨hi.2, ?_⟩
        simp only [Fin.val_add, hf i (by omega)]
        rw [Nat.mod_eq_of_lt (by omega)]
        omega
      · intro a ha b hb hab
        simp only [Finset.mem_coe, Finset.mem_Ico] at ha hb
        have hval := congrArg Fin.val hab
        rwa [hf a (by omega), hf b (by omega)] at hval

/-- For `5 ≤ n`, `2 ≤ k`, `2 * k < n`, and `Nat.gcd n k = 1`,
`5 ≤ (generalizedPetersenGraph n k).rnaNumber ≤ n`. -/
theorem rnaNumber_generalizedPetersenGraph_bounds_of_coprime {n k : ℕ} [NeZero n]
    (hn : 5 ≤ n) (hk : 2 ≤ k) (hnk : 2 * k < n) (hcop : Nat.gcd n k = 1) :
    5 ≤ (generalizedPetersenGraph n k).rnaNumber ∧
      (generalizedPetersenGraph n k).rnaNumber ≤ n := by
  refine ⟨?_, (rnaNumber_generalizedPetersenGraph_bounds (by omega) (by omega) hnk).2⟩
  rw [SimpleGraph.le_rnaNumber_iff]
  intro A hA_half
  have hcard_half : Fintype.card (ZMod n ⊕ ZMod n) / 2 = n := by
    rw [Fintype.card_sum, ZMod.card n]
    omega
  have hA : A.card = n := hA_half.trans hcard_half
  have h3 : 3 ≤ ((generalizedPetersenGraph n k).edgeBoundaryFinset A).card :=
    (rnaNumber_generalizedPetersenGraph_bounds (by omega) (by omega) hnk).1.trans
      (rnaNumber_generalizedPetersenGraph_le_of_set hA)
  have hne3 : ((generalizedPetersenGraph n k).edgeBoundaryFinset A).card ≠ 3 :=
    gp_no_equicut_three (by omega) (by omega) hnk hA
  rcases Nat.even_or_odd n with heven | hodd
  · by_contra hlt
    have hcut4 : ((generalizedPetersenGraph n k).edgeBoundaryFinset A).card = 4 := by omega
    have hn6 : 6 ≤ n := by
      obtain ⟨l, _⟩ := heven
      omega
    have hdecomp := card_edgeBoundaryFinset_generalizedPetersenGraph (by omega) (by omega) hnk A
    have hsp_lt : (gpSpokeCrossFinset n A).card < n := by omega
    obtain ⟨hU, hUc, hV, hVc⟩ := gpOuter_inner_proper_nonempty_of_spokes_lt hA hsp_lt
    have hU_ge : 2 ≤ ((stepGraph n 1).edgeBoundaryFinset (gpOuterSet n A)).card :=
      two_le_card_edgeBoundaryFinset_stepGraph_of_coprime (by omega) (by omega)
        (Nat.gcd_one_right n) hU hUc
    have hV_ge : 2 ≤ ((stepGraph n k).edgeBoundaryFinset (gpInnerSet n A)).card :=
      two_le_card_edgeBoundaryFinset_stepGraph_of_coprime (by omega) hnk hcop hV hVc
    have hU2 : ((stepGraph n 1).edgeBoundaryFinset (gpOuterSet n A)).card = 2 := by omega
    have hV2 : ((stepGraph n k).edgeBoundaryFinset (gpInnerSet n A)).card = 2 := by omega
    have hsp0 : (gpSpokeCrossFinset n A).card = 0 := by omega
    have hUV : gpOuterSet n A = gpInnerSet n A :=
      gpOuterSet_eq_gpInnerSet_of_spokes_zero hsp0
    have hsum := card_gpOuterSet_add_card_gpInnerSet A
    have hU_card : (gpOuterSet n A).card = n / 2 := by
      rw [← hUV] at hsum
      omega
    obtain ⟨j, hU_arc⟩ := exists_eq_stepArc_of_card_edgeBoundaryFinset_stepGraph_eq_two
      (by omega) (by omega) (Nat.gcd_one_right n) hU2
    rw [hU_card] at hU_arc
    let S₀ : Finset (Fin n) := stepArc 1 (0 : Fin n) (n / 2)
    have hmap : S₀.map (Equiv.addRight j).toEmbedding = gpInnerSet n A := by
      rw [← hUV, hU_arc]
      exact stepArc_zero_map_addRight 1 j (n / 2)
    have hS0_cut : ((stepGraph n k).edgeBoundaryFinset S₀).card = 2 := by
      rw [← card_edgeBoundaryFinset_stepGraph_map_addRight j S₀, hmap, hV2]
    have hexits_eq : (stepExitFinset n k (by omega) S₀).card = 1 := by
      have h := card_edgeBoundaryFinset_stepGraph_eq_two_mul_exits (by omega) hnk S₀
      omega
    have hexits_ge := card_le_stepExitFinset_stepArc_one_zero hk hnk heven
    change k ≤ (stepExitFinset n k (by omega) S₀).card at hexits_ge
    omega
  · have hodd_cut := gp_odd_equicut_of_odd hn hodd (by omega) hnk hA
    obtain ⟨m, hm⟩ := hodd_cut
    omega

/-- For `4 ≤ n`, `1 ≤ k`, and `2 * k < n`, `4 ≤ (generalizedPetersenGraph n k).rnaNumber`. -/
theorem four_le_rnaNumber_generalizedPetersenGraph {n k : ℕ} [NeZero n] (hn : 4 ≤ n)
    (hk : 1 ≤ k) (hnk : 2 * k < n) :
    4 ≤ (generalizedPetersenGraph n k).rnaNumber := by
  rw [SimpleGraph.le_rnaNumber_iff]
  intro A hA_half
  have hcard_half : Fintype.card (ZMod n ⊕ ZMod n) / 2 = n := by
    rw [Fintype.card_sum, ZMod.card n]
    omega
  have hA : A.card = n := hA_half.trans hcard_half
  have h3 : 3 ≤ ((generalizedPetersenGraph n k).edgeBoundaryFinset A).card :=
    (rnaNumber_generalizedPetersenGraph_bounds (by omega) hk hnk).1.trans
      (rnaNumber_generalizedPetersenGraph_le_of_set hA)
  have hne3 : ((generalizedPetersenGraph n k).edgeBoundaryFinset A).card ≠ 3 :=
    gp_no_equicut_three hn hk hnk hA
  omega

/-- For even `n ≥ 8`, `k ≥ 3`, `2 * k < n`, and `Nat.gcd n k = 1`,
`6 ≤ (generalizedPetersenGraph n k).rnaNumber ≤ n`. -/
theorem rnaNumber_generalizedPetersenGraph_bounds_of_even_coprime {n k : ℕ} [NeZero n]
    (hn : 8 ≤ n) (heven : Even n) (hk : 3 ≤ k) (hnk : 2 * k < n) (hcop : Nat.gcd n k = 1) :
    6 ≤ (generalizedPetersenGraph n k).rnaNumber ∧
      (generalizedPetersenGraph n k).rnaNumber ≤ n := by
  have h8 := rnaNumber_generalizedPetersenGraph_bounds_of_coprime (by omega) (by omega) hnk hcop
  refine ⟨?_, h8.2⟩
  obtain ⟨A, hA_half, hA_cut⟩ :=
    exists_card_edgeBoundaryFinset_eq_rnaNumber (generalizedPetersenGraph n k)
  have hcard_half : Fintype.card (ZMod n ⊕ ZMod n) / 2 = n := by
    rw [Fintype.card_sum, ZMod.card n]
    omega
  have hA : A.card = n := hA_half.trans hcard_half
  have heven_cut := gp_even_equicut_of_even (by omega) heven (by omega) hnk hA
  rw [hA_cut] at heven_cut
  obtain ⟨m, hm⟩ := heven_cut
  omega

end CoprimeBounds

/-! ### 3. Exact *rna* Number of `P(n, 1)` (Lemma 4 and Theorem 10) -/

section StepOne

/-- The *rna* number of `GP(3, 1)` equals `3`. -/
theorem rnaNumber_generalizedPetersenGraph_three_one :
    (generalizedPetersenGraph 3 1).rnaNumber = 3 := by
  have h := rnaNumber_generalizedPetersenGraph_bounds (n := 3) (k := 1)
    (by decide) (by decide) (by decide)
  exact le_antisymm h.2 h.1

private lemma zmod_finEquiv_val {n : ℕ} [NeZero n] (i : Fin n) :
    (ZMod.finEquiv n i).val = i.val := by
  cases n with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ m => rfl

/-- Explicit `0`-based parity vertex labeling of `GP(2 * l, 1)` attaining `4` negative edges. -/
@[expose] def gpEvenStepOneParityEquiv (l : ℕ) [NeZero (2 * l)] :
    (ZMod (2 * l) ⊕ ZMod (2 * l)) ≃ Fin (Fintype.card (ZMod (2 * l) ⊕ ZMod (2 * l))) where
  toFun
    | .inl i =>
      ⟨if i.val < l then 2 * i.val + 1 else 2 * (i.val - l), by
        have hlt := ZMod.val_lt i
        rw [Fintype.card_sum, ZMod.card (2 * l)]
        split_ifs <;> omega⟩
    | .inr i =>
      ⟨if i.val < l then 2 * i.val + 2 * l + 1 else 2 * i.val, by
        have hlt := ZMod.val_lt i
        rw [Fintype.card_sum, ZMod.card (2 * l)]
        split_ifs <;> omega⟩
  invFun x :=
    if x.val % 2 = 0 then
      if x.val < 2 * l then .inl ((x.val / 2 + l : ℕ) : ZMod (2 * l))
      else .inr ((x.val / 2 : ℕ) : ZMod (2 * l))
    else
      if x.val < 2 * l then .inl ((x.val / 2 : ℕ) : ZMod (2 * l))
      else .inr (((x.val - 2 * l) / 2 : ℕ) : ZMod (2 * l))
  left_inv x := by
    cases x with
    | inl i =>
      have hlt := ZMod.val_lt i
      by_cases hi : i.val < l
      · have hmod : (2 * i.val + 1) % 2 = 1 := by omega
        have hlt2 : 2 * i.val + 1 < 2 * l := by omega
        simp only [hi, ↓reduceIte, hmod, one_ne_zero, hlt2,
          show (2 * i.val + 1) / 2 = i.val by omega, ZMod.natCast_zmod_val]
      · have hmod : (2 * (i.val - l)) % 2 = 0 := by omega
        have hlt2 : 2 * (i.val - l) < 2 * l := by omega
        simp only [hi, ↓reduceIte, hmod, hlt2,
          show 2 * (i.val - l) / 2 + l = i.val by omega, ZMod.natCast_zmod_val]
    | inr i =>
      have hlt := ZMod.val_lt i
      by_cases hi : i.val < l
      · have hmod : (2 * i.val + 2 * l + 1) % 2 = 1 := by omega
        have hnot : ¬ (2 * i.val + 2 * l + 1 < 2 * l) := by omega
        simp only [hi, ↓reduceIte, hmod, one_ne_zero, hnot,
          show (2 * i.val + 2 * l + 1 - 2 * l) / 2 = i.val by omega, ZMod.natCast_zmod_val]
      · have hmod : (2 * i.val) % 2 = 0 := by omega
        have hnot : ¬ (2 * i.val < 2 * l) := by omega
        simp only [hi, ↓reduceIte, hmod, hnot,
          show 2 * i.val / 2 = i.val by omega, ZMod.natCast_zmod_val]
  right_inv x := by
    have hcard : Fintype.card (ZMod (2 * l) ⊕ ZMod (2 * l)) = 4 * l := by
      rw [Fintype.card_sum, ZMod.card (2 * l)]
      omega
    have hx : x.val < 4 * l := hcard ▸ x.isLt
    by_cases hmod : x.val % 2 = 0
    · by_cases hx2 : x.val < 2 * l
      · simp only [hmod, ↓reduceIte, hx2]
        apply Fin.ext
        dsimp only
        rw [ZMod.val_natCast_of_lt (by omega)]
        have hnot : ¬ (x.val / 2 + l < l) := by omega
        simp only [hnot, ↓reduceIte]
        omega
      · simp only [hmod, ↓reduceIte, hx2]
        apply Fin.ext
        dsimp only
        rw [ZMod.val_natCast_of_lt (by omega)]
        have hnot : ¬ (x.val / 2 < l) := by omega
        simp only [hnot, ↓reduceIte]
        omega
    · by_cases hx2 : x.val < 2 * l
      · simp only [hmod, ↓reduceIte, hx2]
        apply Fin.ext
        dsimp only
        rw [ZMod.val_natCast_of_lt (by omega)]
        have hlt_l : x.val / 2 < l := by omega
        simp only [hlt_l, ↓reduceIte]
        omega
      · simp only [hmod, ↓reduceIte, hx2]
        apply Fin.ext
        dsimp only
        rw [ZMod.val_natCast_of_lt (by omega)]
        have hlt_l : (x.val - 2 * l) / 2 < l := by omega
        simp only [hlt_l, ↓reduceIte]
        omega

/-- Evaluation of `gpEvenStepOneParityEquiv l` on outer vertices `.inl i`. -/
@[simp, grind =]
theorem gpEvenStepOneParityEquiv_inl_val (l : ℕ) [NeZero (2 * l)] (i : ZMod (2 * l)) :
    (gpEvenStepOneParityEquiv l (.inl i)).val =
      if i.val < l then 2 * i.val + 1 else 2 * (i.val - l) := rfl

/-- Evaluation of `gpEvenStepOneParityEquiv l` on inner vertices `.inr i`. -/
@[simp, grind =]
theorem gpEvenStepOneParityEquiv_inr_val (l : ℕ) [NeZero (2 * l)] (i : ZMod (2 * l)) :
    (gpEvenStepOneParityEquiv l (.inr i)).val =
      if i.val < l then 2 * i.val + 2 * l + 1 else 2 * i.val := rfl

private lemma mem_stepArc_one_half {l : ℕ} (hl : 1 ≤ l) (i : Fin (2 * l)) :
    i ∈ stepArc 1 ⟨l, by omega⟩ l ↔ l ≤ i.val := by
  rw [mem_stepArc_iff]
  constructor
  · rintro ⟨t, ht, rfl⟩
    simp only [stepAdvance_def, mul_one]
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  · intro hi
    refine ⟨i.val - l, by omega, ?_⟩
    apply Fin.ext
    simp only [stepAdvance_def, mul_one]
    rw [Nat.add_sub_cancel' hi, Nat.mod_eq_of_lt i.isLt]

private lemma gpOuterSet_oddParity_evenStepOne (l : ℕ) [NeZero (2 * l)] (hl : 2 ≤ l) :
    gpOuterSet (2 * l) (oddParitySet (gpEvenStepOneParityEquiv l)) =
      stepArc 1 ⟨l, by omega⟩ l := by
  ext i
  rw [mem_gpOuterSet_iff, mem_oddParitySet_iff, gpEvenStepOneParityEquiv_inl_val,
    mem_stepArc_one_half (by omega), zmod_finEquiv_val]
  split_ifs with hi <;> omega

private lemma gpInnerSet_oddParity_evenStepOne (l : ℕ) [NeZero (2 * l)] (hl : 2 ≤ l) :
    gpInnerSet (2 * l) (oddParitySet (gpEvenStepOneParityEquiv l)) =
      stepArc 1 ⟨l, by omega⟩ l := by
  ext i
  rw [mem_gpInnerSet_iff, mem_oddParitySet_iff, gpEvenStepOneParityEquiv_inr_val,
    mem_stepArc_one_half (by omega), zmod_finEquiv_val]
  split_ifs with hi <;> omega

private lemma gpSpokeCrossFinset_oddParity_evenStepOne (l : ℕ) [NeZero (2 * l)] :
    gpSpokeCrossFinset (2 * l) (oddParitySet (gpEvenStepOneParityEquiv l)) = ∅ := by
  ext i
  simp only [mem_gpSpokeCrossFinset_iff, mem_oddParitySet_iff, gpEvenStepOneParityEquiv_inl_val,
    gpEvenStepOneParityEquiv_inr_val, notMem_empty, iff_false]
  split_ifs <;> omega

/-- The explicit parity signature `gpEvenStepOneParityEquiv l` has `4` negative edges in
`GP(2 * l, 1)` for `l ≥ 2`. -/
theorem negEdgeCount_paritySignature_gpEvenStepOneParityEquiv {l : ℕ} [NeZero (2 * l)]
    (hl : 2 ≤ l) :
    negEdgeCount
        (paritySignature (G := generalizedPetersenGraph (2 * l) 1)
          (gpEvenStepOneParityEquiv l)) = 4 := by
  rw [paritySignature_eq_switchSet_evenParitySet, negEdgeCount_switchSet_allPositive,
    ← edgeBoundaryFinset_compl, compl_evenParitySet,
    card_edgeBoundaryFinset_generalizedPetersenGraph (by omega) (by omega) (by omega),
    gpOuterSet_oddParity_evenStepOne l hl, gpInnerSet_oddParity_evenStepOne l hl,
    gpSpokeCrossFinset_oddParity_evenStepOne l,
    card_edgeBoundaryFinset_stepGraph_stepArc (by omega) (by omega) (Nat.gcd_one_right (2 * l))
      (by omega) (by omega),
    Finset.card_empty]

/-- For `2 ≤ l`, `(generalizedPetersenGraph (2 * l) 1).rnaNumber = 4`. -/
theorem rnaNumber_generalizedPetersenGraph_even_step_one {l : ℕ} [NeZero (2 * l)] (hl : 2 ≤ l) :
    (generalizedPetersenGraph (2 * l) 1).rnaNumber = 4 := by
  refine le_antisymm ?_
    (four_le_rnaNumber_generalizedPetersenGraph (n := 2 * l) (k := 1)
      (by omega) (by omega) (by omega))
  let A := oddParitySet (gpEvenStepOneParityEquiv l)
  have hA : A.card = 2 * l := by
    rw [card_oddParitySet, Fintype.card_sum, ZMod.card (2 * l)]
    omega
  calc
    (generalizedPetersenGraph (2 * l) 1).rnaNumber ≤
        ((generalizedPetersenGraph (2 * l) 1).edgeBoundaryFinset A).card :=
      rnaNumber_generalizedPetersenGraph_le_of_set hA
    _ = 4 := by
      rw [card_edgeBoundaryFinset_generalizedPetersenGraph (by omega) (by omega) (by omega),
        gpOuterSet_oddParity_evenStepOne l hl, gpInnerSet_oddParity_evenStepOne l hl,
        gpSpokeCrossFinset_oddParity_evenStepOne l,
        card_edgeBoundaryFinset_stepGraph_stepArc (by omega) (by omega)
          (Nat.gcd_one_right (2 * l)) (by omega) (by omega),
        Finset.card_empty]

/-- Explicit `0`-based parity vertex labeling of `GP(2 * l + 1, 1)` attaining `5` negative
edges. -/
@[expose] def gpOddStepOneParityEquiv (l : ℕ) :
    (ZMod (2 * l + 1) ⊕ ZMod (2 * l + 1)) ≃
      Fin (Fintype.card (ZMod (2 * l + 1) ⊕ ZMod (2 * l + 1))) where
  toFun
    | .inl i =>
      ⟨if i.val ≤ l then 2 * i.val else 2 * (i.val - (l + 1)) + 1, by
        have hlt := ZMod.val_lt i
        rw [Fintype.card_sum, ZMod.card (2 * l + 1)]
        split_ifs <;> omega⟩
    | .inr i =>
      ⟨if i.val < l then 2 * i.val + (2 * l + 2) else 2 * i.val + 1, by
        have hlt := ZMod.val_lt i
        rw [Fintype.card_sum, ZMod.card (2 * l + 1)]
        split_ifs <;> omega⟩
  invFun x :=
    if x.val % 2 = 0 then
      if x.val ≤ 2 * l then .inl ((x.val / 2 : ℕ) : ZMod (2 * l + 1))
      else .inr (((x.val - (2 * l + 2)) / 2 : ℕ) : ZMod (2 * l + 1))
    else
      if x.val < 2 * l then .inl ((x.val / 2 + (l + 1) : ℕ) : ZMod (2 * l + 1))
      else .inr ((x.val / 2 : ℕ) : ZMod (2 * l + 1))
  left_inv x := by
    cases x with
    | inl i =>
      have hlt := ZMod.val_lt i
      by_cases hi : i.val ≤ l
      · have hmod : (2 * i.val) % 2 = 0 := by omega
        have hle2 : 2 * i.val ≤ 2 * l := by omega
        simp only [hi, ↓reduceIte, hmod, hle2,
          show 2 * i.val / 2 = i.val by omega, ZMod.natCast_zmod_val]
      · have hmod : (2 * (i.val - (l + 1)) + 1) % 2 = 1 := by omega
        have hlt2 : 2 * (i.val - (l + 1)) + 1 < 2 * l := by omega
        simp only [hi, ↓reduceIte, hmod, one_ne_zero, hlt2,
          show (2 * (i.val - (l + 1)) + 1) / 2 + (l + 1) = i.val by omega,
          ZMod.natCast_zmod_val]
    | inr i =>
      have hlt := ZMod.val_lt i
      by_cases hi : i.val < l
      · have hmod : (2 * i.val + (2 * l + 2)) % 2 = 0 := by omega
        have hnot : ¬ (2 * i.val + (2 * l + 2) ≤ 2 * l) := by omega
        simp only [hi, ↓reduceIte, hmod, hnot,
          show (2 * i.val + (2 * l + 2) - (2 * l + 2)) / 2 = i.val by omega,
          ZMod.natCast_zmod_val]
      · have hmod : (2 * i.val + 1) % 2 = 1 := by omega
        have hnot : ¬ (2 * i.val + 1 < 2 * l) := by omega
        simp only [hi, ↓reduceIte, hmod, one_ne_zero, hnot,
          show (2 * i.val + 1) / 2 = i.val by omega, ZMod.natCast_zmod_val]
  right_inv x := by
    have hcard : Fintype.card (ZMod (2 * l + 1) ⊕ ZMod (2 * l + 1)) = 4 * l + 2 := by
      rw [Fintype.card_sum, ZMod.card (2 * l + 1)]
      omega
    have hx : x.val < 4 * l + 2 := hcard ▸ x.isLt
    by_cases hmod : x.val % 2 = 0
    · by_cases hx2 : x.val ≤ 2 * l
      · simp only [hmod, ↓reduceIte, hx2]
        apply Fin.ext
        dsimp only
        rw [ZMod.val_natCast_of_lt (by omega)]
        have hle_l : x.val / 2 ≤ l := by omega
        simp only [hle_l, ↓reduceIte]
        omega
      · simp only [hmod, ↓reduceIte, hx2]
        apply Fin.ext
        dsimp only
        rw [ZMod.val_natCast_of_lt (by omega)]
        have hlt_l : (x.val - (2 * l + 2)) / 2 < l := by omega
        simp only [hlt_l, ↓reduceIte]
        omega
    · by_cases hx2 : x.val < 2 * l
      · simp only [hmod, ↓reduceIte, hx2]
        apply Fin.ext
        dsimp only
        rw [ZMod.val_natCast_of_lt (by omega)]
        have hnot : ¬ (x.val / 2 + (l + 1) ≤ l) := by omega
        simp only [hnot, ↓reduceIte]
        omega
      · simp only [hmod, ↓reduceIte, hx2]
        apply Fin.ext
        dsimp only
        rw [ZMod.val_natCast_of_lt (by omega)]
        have hnot : ¬ (x.val / 2 < l) := by omega
        simp only [hnot, ↓reduceIte]
        omega

/-- Evaluation of `gpOddStepOneParityEquiv l` on outer vertices `.inl i`. -/
@[simp, grind =]
theorem gpOddStepOneParityEquiv_inl_val (l : ℕ) (i : ZMod (2 * l + 1)) :
    (gpOddStepOneParityEquiv l (.inl i)).val =
      if i.val ≤ l then 2 * i.val else 2 * (i.val - (l + 1)) + 1 := rfl

/-- Evaluation of `gpOddStepOneParityEquiv l` on inner vertices `.inr i`. -/
@[simp, grind =]
theorem gpOddStepOneParityEquiv_inr_val (l : ℕ) (i : ZMod (2 * l + 1)) :
    (gpOddStepOneParityEquiv l (.inr i)).val =
      if i.val < l then 2 * i.val + (2 * l + 2) else 2 * i.val + 1 := rfl

private lemma gpOuterSet_oddParity_oddStepOne (l : ℕ) :
    gpOuterSet (2 * l + 1) (oddParitySet (gpOddStepOneParityEquiv l)) =
      stepArc 1 (0 : Fin (2 * l + 1)) (l + 1) := by
  ext i
  rw [mem_gpOuterSet_iff, mem_oddParitySet_iff, gpOddStepOneParityEquiv_inl_val,
    mem_stepArc_one_zero_iff (by omega), zmod_finEquiv_val]
  split_ifs with hi <;> omega

private lemma gpInnerSet_oddParity_oddStepOne (l : ℕ) :
    gpInnerSet (2 * l + 1) (oddParitySet (gpOddStepOneParityEquiv l)) =
      stepArc 1 (0 : Fin (2 * l + 1)) l := by
  ext i
  rw [mem_gpInnerSet_iff, mem_oddParitySet_iff, gpOddStepOneParityEquiv_inr_val,
    mem_stepArc_one_zero_iff (by omega), zmod_finEquiv_val]
  split_ifs with hi <;> omega

private lemma gpSpokeCrossFinset_oddParity_oddStepOne (l : ℕ) :
    gpSpokeCrossFinset (2 * l + 1) (oddParitySet (gpOddStepOneParityEquiv l)) =
      {(l : ZMod (2 * l + 1))} := by
  ext i
  rw [mem_gpSpokeCrossFinset_iff, mem_oddParitySet_iff, mem_oddParitySet_iff,
    gpOddStepOneParityEquiv_inl_val, gpOddStepOneParityEquiv_inr_val, Finset.mem_singleton]
  have hiff : ((if i.val ≤ l then 2 * i.val else 2 * (i.val - (l + 1)) + 1) % 2 = 0 ∧
        (if i.val < l then 2 * i.val + (2 * l + 2) else 2 * i.val + 1) % 2 ≠ 0) ∨
      ((if i.val < l then 2 * i.val + (2 * l + 2) else 2 * i.val + 1) % 2 = 0 ∧
        (if i.val ≤ l then 2 * i.val else 2 * (i.val - (l + 1)) + 1) % 2 ≠ 0) ↔
      i.val = l := by
    split_ifs <;> omega
  rw [hiff]
  constructor
  · intro hi
    rw [← ZMod.natCast_zmod_val i, hi]
  · intro hi
    subst hi
    exact ZMod.val_natCast_of_lt (by omega)

/-- The explicit parity signature `gpOddStepOneParityEquiv l` has `5` negative edges in
`GP(2 * l + 1, 1)` for `l ≥ 2`. -/
theorem negEdgeCount_paritySignature_gpOddStepOneParityEquiv {l : ℕ} (hl : 2 ≤ l) :
    negEdgeCount
        (paritySignature (G := generalizedPetersenGraph (2 * l + 1) 1)
          (gpOddStepOneParityEquiv l)) = 5 := by
  rw [paritySignature_eq_switchSet_evenParitySet, negEdgeCount_switchSet_allPositive,
    ← edgeBoundaryFinset_compl, compl_evenParitySet,
    card_edgeBoundaryFinset_generalizedPetersenGraph (by omega) (by omega) (by omega),
    gpOuterSet_oddParity_oddStepOne l, gpInnerSet_oddParity_oddStepOne l,
    gpSpokeCrossFinset_oddParity_oddStepOne l,
    card_edgeBoundaryFinset_stepGraph_stepArc (by omega) (by omega)
      (Nat.gcd_one_right (2 * l + 1)) (by omega) (by omega),
    card_edgeBoundaryFinset_stepGraph_stepArc (by omega) (by omega)
      (Nat.gcd_one_right (2 * l + 1)) (by omega) (by omega),
    Finset.card_singleton]

/-- For `2 ≤ l`, `(generalizedPetersenGraph (2 * l + 1) 1).rnaNumber = 5`. -/
theorem rnaNumber_generalizedPetersenGraph_odd_step_one {l : ℕ} (hl : 2 ≤ l) :
    (generalizedPetersenGraph (2 * l + 1) 1).rnaNumber = 5 := by
  refine le_antisymm ?_ ?_
  · let A := oddParitySet (gpOddStepOneParityEquiv l)
    have hA : A.card = 2 * l + 1 := by
      rw [card_oddParitySet, Fintype.card_sum, ZMod.card (2 * l + 1)]
      omega
    calc
      (generalizedPetersenGraph (2 * l + 1) 1).rnaNumber ≤
          ((generalizedPetersenGraph (2 * l + 1) 1).edgeBoundaryFinset A).card :=
        rnaNumber_generalizedPetersenGraph_le_of_set hA
      _ = 5 := by
        rw [card_edgeBoundaryFinset_generalizedPetersenGraph (by omega) (by omega) (by omega),
          gpOuterSet_oddParity_oddStepOne l, gpInnerSet_oddParity_oddStepOne l,
          gpSpokeCrossFinset_oddParity_oddStepOne l,
          card_edgeBoundaryFinset_stepGraph_stepArc (by omega) (by omega)
            (Nat.gcd_one_right (2 * l + 1)) (by omega) (by omega),
          card_edgeBoundaryFinset_stepGraph_stepArc (by omega) (by omega)
            (Nat.gcd_one_right (2 * l + 1)) (by omega) (by omega),
          Finset.card_singleton]
  · obtain ⟨S, hS_half, hS_cut⟩ :=
      exists_card_edgeBoundaryFinset_eq_rnaNumber (generalizedPetersenGraph (2 * l + 1) 1)
    have hcard_half :
        Fintype.card (ZMod (2 * l + 1) ⊕ ZMod (2 * l + 1)) / 2 = 2 * l + 1 := by
      rw [Fintype.card_sum, ZMod.card (2 * l + 1)]
      omega
    have hS : S.card = 2 * l + 1 := hS_half.trans hcard_half
    have h4 := four_le_rnaNumber_generalizedPetersenGraph (n := 2 * l + 1) (k := 1)
      (by omega) (by omega) (by omega)
    have hodd := gp_odd_equicut_of_odd (n := 2 * l + 1) (k := 1) (by omega) ⟨l, rfl⟩
      (by omega) (by omega) hS
    rw [hS_cut] at hodd
    obtain ⟨m, hm⟩ := hodd
    omega

/-- For `4 ≤ n`, `(generalizedPetersenGraph n 1).rnaNumber = if Even n then 4 else 5`. -/
theorem rnaNumber_generalizedPetersenGraph_step_one {n : ℕ} [NeZero n] (hn : 4 ≤ n) :
    (generalizedPetersenGraph n 1).rnaNumber = if Even n then 4 else 5 := by
  rcases Nat.even_or_odd n with heven | hodd
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd heven h]
    obtain ⟨l, hl_eq⟩ := heven
    have hmul : n = 2 * l := by omega
    subst hmul
    exact rnaNumber_generalizedPetersenGraph_even_step_one (l := l) (by omega)
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.not_even_iff_odd.mpr hodd)]
    obtain ⟨l, rfl⟩ := hodd
    exact rnaNumber_generalizedPetersenGraph_odd_step_one (by omega)

end StepOne

end Papers.arxiv_2110_03264
