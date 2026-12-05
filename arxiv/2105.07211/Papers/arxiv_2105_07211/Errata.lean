module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yucheng Liu, Lawrence Ong, Parastoo
   Sadeghi, Neda Aboutorab, Arman Sharififar, "On Converse Results for Secure Index Coding",
   arXiv:2105.07211 (v1), https://arxiv.org/abs/2105.07211. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_07211.Example1
public import Papers.arxiv_2105_07211.SecurityLowerBound

/-!
# Statement Discrepancies and Explicit Counterexamples (`arXiv:2105.07211v1`)

Explicit counterexamples on genuine `SecureIndexCodingProblem` and `SecureIndexCode` carriers
documenting five statement discrepancies in `arXiv:2105.07211v1` (`main_results.tex`, Sections
II-A, III, and IV; `appendices.tex`, Appendix A) under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- `cSBACMax`, `example1Problem_isSBACChain_52`, `example1Problem_hSecure_52_le_one`,
  `example1Problem_one_third_le_sbacChainBound_52`, `example1Problem_sbacChainBound_012_lt_52`,
  `example1Problem_not_sbacChainBound_52_le_symmetricCapacity`,
  `example1Problem_not_cSBACMax_le_symmetricCapacity`, `example1Problem_not_cSBACMax_lt_cSMAIS`.
- `IsLiteralSBACChain`, `errataUnrequestedNodeProblem`, `errataUnrequestedNodeCode`,
  `errataUnrequestedNodeCode_valid`, `errataUnrequestedNodeProblem_symmetricCapacity_eq_half`,
  `errataUnrequestedNodeProblem_isLiteralSBACChain`,
  `errataUnrequestedNodeProblem_not_symmetricCapacity_le_sbacChainBound`.
- `errataNoPairChainProblem`, `errataNoPairChainProblem_not_exists_isSBACChain`,
  `errataNoPairChainProblem_cSMAIS_eq_one`, `errataUnrequestedSMAISProblem`,
  `errataUnrequestedSMAISCode`, `errataUnrequestedSMAISCode_valid`,
  `errataUnrequestedSMAISProblem_cSMAIS_eq_half`, `errataUnrequestedSMAISProblem_cSBAC_eq_one`,
  `errataUnrequestedSMAISProblem_cSMAIS_lt_cSBAC`.
- `errataZeroRateProblem`, `errataZeroRateProblem_zero_rate_counterexample`,
  `toyExampleProblem_zero_rate_counterexample`.
- `errataUnrequestedPositiveTProblem`, `errataUnrequestedPositiveT_valid_M_eq_one`.

## Source correspondence

- `arXiv:2105.07211v1`, `main_results.tex`, Sections II-A, III, and IV, and `appendices.tex`,
  Appendix A: counterexamples accompanying Remark 1, Theorem 1, Proposition 4, and Theorem 2.
  See `README.md` (`## Formalization Notes`, Items 1–5) for full discussion.
-/

public section

namespace Papers.arxiv_2105_07211

open scoped BigOperators

section BoolHelpers

private lemma bne_cancel_right {a₁ a₂ b₁ b₂ : Bool} (h : bne a₁ b₁ = bne a₂ b₂) (hb : b₁ = b₂) :
    a₁ = a₂ := by subst hb; cases a₁ <;> cases a₂ <;> cases b₁ <;> simp_all
private lemma bne_cancel_left {a₁ a₂ b₁ b₂ : Bool} (h : bne a₁ b₁ = bne a₂ b₂) (ha : a₁ = a₂) :
    b₁ = b₂ := by subst ha; cases a₁ <;> cases b₁ <;> cases b₂ <;> simp_all
private lemma bne_cancel_toNat {a₁ a₂ b₁ b₂ : Bool}
    (h : (bne a₁ b₁).toNat = (bne a₂ b₂).toNat) (hb : b₁ = b₂) : a₁ = a₂ := by
  subst hb; cases a₁ <;> cases a₂ <;> cases b₁ <;> simp_all

end BoolHelpers

section Erratum1MaxVsMin

/-- Literal supremum formulation $\sup_{Ch} C_{\mathrm{S\text{-}BAC}}(Ch)$ over all S-BAC chains,
defaulting to `1` when no chain exists. -/
noncomputable def cSBACMax {n m : ℕ} (P : SecureIndexCodingProblem n m) : ℝ := by
  classical
  exact if ∃ chain : List (Fin n), IsSBACChain P chain then
    sSup { b : ℝ | ∃ chain : List (Fin n), IsSBACChain P chain ∧ b = sbacChainBound P chain }
  else 1
/-- Definitional unfolding of `cSBACMax`. -/
lemma cSBACMax_def {n m : ℕ} (P : SecureIndexCodingProblem n m) :
    cSBACMax P = (by
      classical
      exact if ∃ chain : List (Fin n), IsSBACChain P chain then
        sSup { b : ℝ | ∃ chain : List (Fin n), IsSBACChain P chain ∧ b = sbacChainBound P chain }
      else 1) := by rfl
/-- `sbacChainBound P chain ≤ cSBACMax P` for every valid S-BAC chain `chain`. -/
lemma sbacChainBound_le_cSBACMax {n m : ℕ} {P : SecureIndexCodingProblem n m}
    {chain : List (Fin n)} (hchain : IsSBACChain P chain) :
    sbacChainBound P chain ≤ cSBACMax P := by
  classical
  rw [cSBACMax_def, ite_eq_left_iff.mpr fun hne ↦ absurd ⟨chain, hchain⟩ hne]
  exact le_csSup ⟨1, fun _ ⟨c, _, hb⟩ ↦ hb ▸ sbacChainBound_le_one P c⟩ ⟨chain, hchain, rfl⟩

/-- The single-edge chain `[5, 2]` (1-indexed `6 ↔ 3`) is a valid S-BAC chain on
`example1Problem`. -/
theorem example1Problem_isSBACChain_52 : IsSBACChain example1Problem [5, 2] :=
  isSBACChain_pair_of_isAcyclic (by decide)
    (Finset.pair_comm (2 : Fin 10) 5 ▸ example1Problem_isAcyclic_pair)

private def ex1Inv52 (X : Finset (Fin 10)) : Prop :=
  (2 : Fin 10) ∈ X ∧ ((0 : Fin 10) ∈ X ∨ (5 : Fin 10) ∈ X)
private lemma ex1_nine_notMem_interf (i : Fin 10) :
    (9 : Fin 10) ∉ example1Problem.interf i := by rw [example1Problem_interf]; revert i; decide
private lemma ex1_prohib_nonempty (i : Fin 10) (h : (example1Problem.prohib i).Nonempty) :
    i = 6 ∨ i = 9 := by rw [example1Problem_prohib] at h; revert i h; decide
private lemma ex1_interf_inv52_eq_nine (w : Fin 10) (h2 : (2 : Fin 10) ∈ example1Problem.interf w)
    (h05 : (0 : Fin 10) ∈ example1Problem.interf w ∨ (5 : Fin 10) ∈ example1Problem.interf w) :
    w = 9 := by rw [example1Problem_interf] at h2 h05; revert w h2 h05; decide

private lemma ex1_step_preserves_inv52 {A B : Finset (Fin 10)}
    (h : gRel example1Problem A B ∨ A ⊆ B) (hA : ex1Inv52 A) :
    ex1Inv52 B ∧ ((9 : Fin 10) ∈ A → (9 : Fin 10) ∈ B) := by
  rcases h with hrel | hsub
  · rcases (gRel_def example1Problem A B).mp hrel with rfl | hgs
    · exact ⟨hA, id⟩
    · have hblk : ∀ {X Y : Finset (Fin 10)}, gBlockRel example1Problem X Y →
          (ex1Inv52 X → ex1Inv52 Y) ∧ ((9 : Fin 10) ∈ X → (9 : Fin 10) ∈ Y) := by
        intro X Y hb; obtain ⟨i, T, hP, hT, hX, hY⟩ := (gBlockRel_def example1Problem X Y).mp hb
        have hXsub : X ⊆ T ∪ example1Problem.interf i := by
          rcases (mem_gBlock_iff example1Problem i T X).mp hX with rfl | ⟨_, _, rfl⟩
          · exact Finset.Subset.rfl
          · exact Finset.erase_subset _ _
        have hmemT : ∀ {z : Fin 10}, z ∈ X → z ∉ example1Problem.interf i → z ∈ T :=
          fun hzX hzI ↦ (Finset.mem_union.mp (hXsub hzX)).resolve_right hzI
        have hTY : T ⊆ Y := by
          rcases (mem_gBlock_iff example1Problem i T Y).mp hY with rfl | ⟨j, hj, rfl⟩
          · exact Finset.subset_union_left
          · exact fun z hzT ↦ Finset.mem_erase.mpr ⟨fun heq ↦ Finset.mem_compl.mp (hT hzT)
              (heq ▸ example1Problem.prohib_subset_interf_set i hj), Finset.mem_union_left _ hzT⟩
        refine ⟨fun hXinv ↦ ?_, fun h9X ↦ hTY (hmemT h9X (ex1_nine_notMem_interf i))⟩
        rcases ex1_prohib_nonempty i hP with rfl | rfl
        · refine ⟨hTY (hmemT hXinv.1 (by rw [example1Problem_interf]; decide)), Or.inl ?_⟩
          rcases (mem_gBlock_iff example1Problem 6 T Y).mp hY with rfl | ⟨j, hj, rfl⟩
          · rw [example1Problem_interf]; exact Finset.mem_union_right T (by decide)
          · rw [example1Problem_prohib] at hj; rw [example1Problem_interf]
            exact Finset.mem_erase.mpr ⟨(by decide : ∀ k : Fin 10,
              k ∈ ({1, 5} : Finset (Fin 10)) → (0 : Fin 10) ≠ k) j hj,
              Finset.mem_union_right T (by decide)⟩
        · rcases (mem_gBlock_iff example1Problem 9 T Y).mp hY with rfl | ⟨j, hj, rfl⟩
          · rw [example1Problem_interf]
            exact ⟨Finset.mem_union_right T (by decide),
              Or.inl (Finset.mem_union_right T (by decide))⟩
          · rw [example1Problem_prohib] at hj; rw [example1Problem_interf]
            rcases (by decide : ∀ k : Fin 10, k ∈ ({0, 5} : Finset (Fin 10)) →
                k = 0 ∨ k = 5) j hj with rfl | rfl
            · exact ⟨Finset.mem_erase.mpr ⟨by decide, Finset.mem_union_right T (by decide)⟩,
                Or.inr (Finset.mem_erase.mpr ⟨by decide, Finset.mem_union_right T (by decide)⟩)⟩
            · exact ⟨Finset.mem_erase.mpr ⟨by decide, Finset.mem_union_right T (by decide)⟩,
                Or.inl (Finset.mem_erase.mpr ⟨by decide, Finset.mem_union_right T (by decide)⟩)⟩
      have htr := ((gSubsetRel_def example1Problem A B).mp hgs).2.2; clear hrel hgs
      induction htr with
      | single hab => exact ⟨(hblk hab).1 hA, (hblk hab).2⟩
      | tail _ hbc ih => exact ⟨(hblk hbc).1 ih.1, fun h9A ↦ (hblk hbc).2 (ih.2 h9A)⟩
  · exact ⟨⟨hsub hA.1, hA.2.imp (fun h0 ↦ hsub h0) (fun h5 ↦ hsub h5)⟩, fun h9 ↦ hsub h9⟩

private lemma ex1_hStep_inv52 {A B : Finset (Fin 10)}
    (h : gRel example1Problem A B ∨ A ⊆ B) (hA : ex1Inv52 A) :
    hStep example1Problem A B + (if (9 : Fin 10) ∈ A then 1 else 0) ≤
      (if (9 : Fin 10) ∈ B then 1 else 0) := by
  have hpres := ex1_step_preserves_inv52 h hA
  by_cases hsub : A ⊆ B
  · rw [hStep_of_subset example1Problem hsub]
    obtain ⟨K, hKsub, hKacyc, hKcard⟩ := exists_isAcyclicWrt_card_eq_hMAIS example1Problem A B
    have hK9 : K ⊆ ({9} : Finset (Fin 10)) := fun z hzK ↦ by
      obtain ⟨seq, himg, hseq⟩ := (isAcyclicWrt_iff example1Problem K A).mp hKacyc
      obtain ⟨_, _, hreq⟩ := (isAcyclicSeqWrt_iff example1Problem A seq).mp hseq
      obtain ⟨ℓ, _, rfl⟩ := Finset.mem_image.mp (himg ▸ hzK)
      obtain ⟨j, hj_req, hj_disj, _⟩ := hreq ℓ
      have hjz : seq ℓ = j := Finset.mem_singleton.mp (by simpa using hj_req); subst hjz
      have hz_nA : seq ℓ ∉ A := (Finset.mem_sdiff.mp (hKsub hzK)).2
      have hA_interf : A ⊆ example1Problem.interf (seq ℓ) := fun a ha ↦
        (example1Problem.mem_interf_iff (seq ℓ) a).mpr ⟨Finset.disjoint_left.mp hj_disj ha, by
          simp only [example1Problem_req, Finset.mem_singleton]; exact fun heq ↦ hz_nA (heq ▸ ha)⟩
      exact Finset.mem_singleton.mpr (ex1_interf_inv52_eq_nine (seq ℓ) (hA_interf hA.1)
        (hA.2.imp (fun h0 ↦ hA_interf h0) (fun h5 ↦ hA_interf h5)))
    by_cases h9A : (9 : Fin 10) ∈ A
    · have hKempty : K = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun z hzK ↦
        (Finset.mem_sdiff.mp (hKsub hzK)).2 ((Finset.mem_singleton.mp (hK9 hzK)) ▸ h9A)
      simp [show hMAIS example1Problem A B = 0 by rw [← hKcard, hKempty]; rfl, h9A, hpres.2 h9A]
    · by_cases hK_ne : K.Nonempty
      · obtain ⟨z, hzK⟩ := hK_ne
        have h9B : (9 : Fin 10) ∈ B :=
          (Finset.mem_singleton.mp (hK9 hzK)) ▸ (Finset.mem_sdiff.mp (hKsub hzK)).1
        have hle1 : hMAIS example1Problem A B ≤ 1 := by
          rw [← hKcard]; exact (Finset.card_le_card hK9).trans_eq (by decide)
        simp only [h9A, h9B, ↓reduceIte, add_zero]; exact hle1
      · rw [Finset.not_nonempty_iff_eq_empty] at hK_ne
        simp [show hMAIS example1Problem A B = 0 by rw [← hKcard, hK_ne]; rfl, h9A]
  · rw [hStep_of_not_subset example1Problem hsub, zero_add]
    by_cases h9A : (9 : Fin 10) ∈ A <;> simp [h9A, hpres.2]

private lemma ex1_chainHeight_inv52 :
    ∀ (L : List (Finset (Fin 10))), IsGChain example1Problem L →
      ∀ A, L.head? = some A → ex1Inv52 A →
        chainHeight example1Problem L + (if (9 : Fin 10) ∈ A then 1 else 0) ≤ 1
  | [], _, _, hhead, _ => by simp at hhead
  | [_], _, A, hhead, _ => by
      simp only [List.head?_cons, Option.some.injEq] at hhead; subst hhead; split_ifs <;> simp
  | X :: Y :: rest, hgc, A, hhead, hA => by
      simp only [List.head?_cons, Option.some.injEq] at hhead; subst hhead
      obtain ⟨hXY, hYrest⟩ := (isGChain_cons_cons example1Problem X Y rest).mp hgc
      have ih := ex1_chainHeight_inv52 (Y :: rest) hYrest Y rfl
        (ex1_step_preserves_inv52 hXY hA).1
      have hstep := ex1_hStep_inv52 hXY hA; rw [chainHeight_cons_cons]; omega

/-- Edge height bound `hSecure example1Problem {5, 2} ≤ 1`. -/
theorem example1Problem_hSecure_52_le_one : hSecure example1Problem {5, 2} ≤ 1 := by
  rw [hSecure_def]
  refine csSup_le ⟨0, [{5, 2}], List.nodup_singleton _, rfl,
    isGChain_singleton example1Problem _, chainHeight_singleton example1Problem _⟩ ?_
  rintro k ⟨L, _, hhead, hgc, rfl⟩
  simpa [show (9 : Fin 10) ∉ ({5, 2} : Finset (Fin 10)) by decide] using
    ex1_chainHeight_inv52 L hgc {5, 2} hhead ⟨by decide, Or.inr (by decide)⟩

/-- The chain `[5, 2]` induces S-BAC bound at least `1 / 3` on `example1Problem`. -/
theorem example1Problem_one_third_le_sbacChainBound_52 :
    (1 : ℝ) / 3 ≤ sbacChainBound example1Problem [5, 2] := by
  have hle : (hSecure example1Problem {5, 2} : ℝ) ≤ 1 :=
    by exact_mod_cast example1Problem_hSecure_52_le_one
  rw [sbacChainBound_def, show (([5, 2] : List (Fin 10)).length - 1 : ℕ) = 1 from rfl,
    Nat.cast_one, sbacEdgeHeightSum_cons_cons, sbacEdgeHeightSum_singleton, add_zero,
    div_le_div_iff₀ (by norm_num) (by positivity)]; linarith

/-- Strict inequality between the two S-BAC chain bounds `[0, 1, 2]` and `[5, 2]` on
`example1Problem`. -/
theorem example1Problem_sbacChainBound_012_lt_52 :
    sbacChainBound example1Problem [0, 1, 2] < sbacChainBound example1Problem [5, 2] := by
  have h01 : (2 : ℝ) ≤ (hSecure example1Problem {0, 1} : ℝ) :=
    by exact_mod_cast example1Problem_two_le_hSecure_01
  have h12 : (2 : ℝ) ≤ (hSecure example1Problem {1, 2} : ℝ) :=
    by exact_mod_cast example1Problem_two_le_hSecure_12
  have hcb : sbacChainBound example1Problem [0, 1, 2] ≤ 2 / 7 := by
    rw [sbacChainBound_def, show (([0, 1, 2] : List (Fin 10)).length - 1 : ℕ) = 2 from rfl,
      Nat.cast_ofNat, sbacEdgeHeightSum_cons_cons, sbacEdgeHeightSum_cons_cons,
      sbacEdgeHeightSum_singleton, add_zero, Nat.cast_add,
      div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  linarith [example1Problem_one_third_le_sbacChainBound_52]

/-- On `example1Problem`, `sbacChainBound example1Problem [5, 2]` (`≥ 1 / 3`) strictly exceeds
`symmetricCapacity example1Problem` (`= 2 / 7`). -/
theorem example1Problem_not_sbacChainBound_52_le_symmetricCapacity :
    ¬ (sbacChainBound example1Problem [5, 2] ≤ symmetricCapacity example1Problem) := by
  linarith [example1Problem_one_third_le_sbacChainBound_52, example1Problem_symmetricCapacity_le]

/-- Under the literal supremum `cSBACMax`, `cSBACMax example1Problem` (`≥ 1 / 3`) strictly exceeds
`symmetricCapacity example1Problem` (`= 2 / 7`). -/
theorem example1Problem_not_cSBACMax_le_symmetricCapacity :
    ¬ (cSBACMax example1Problem ≤ symmetricCapacity example1Problem) := by
  linarith [example1Problem_one_third_le_sbacChainBound_52,
    sbacChainBound_le_cSBACMax example1Problem_isSBACChain_52,
    example1Problem_symmetricCapacity_le]

/-- Under the literal supremum `cSBACMax`, Example 1's compiled conclusion `C_S-BAC = 2 / 7 <
C_S-MAIS` fails (`cSBACMax example1Problem ≠ 2 / 7` and `¬ (cSBACMax < cSMAIS)`). -/
theorem example1Problem_not_cSBACMax_lt_cSMAIS :
    cSBACMax example1Problem ≠ 2 / 7 ∧
      ¬ (cSBACMax example1Problem < cSMAIS example1Problem) := by
  rw [example1Problem_cSMAIS_eq]
  have h := example1Problem_one_third_le_sbacChainBound_52.trans
    (sbacChainBound_le_cSBACMax example1Problem_isSBACChain_52)
  exact ⟨by linarith, by linarith⟩

end Erratum1MaxVsMin

section Erratum2UnrequestedChainNode

/-- Literal S-BAC chain predicate omitting the requirement that intermediate vertices in `chain`
are requested by at least one party. -/
def IsLiteralSBACChain {n m : ℕ} (P : SecureIndexCodingProblem n m)
    (chain : List (Fin n)) : Prop :=
  chain.Nodup ∧ 2 ≤ chain.length ∧ ∃ S : Finset (Fin n), ∃ a b : Fin n,
    chain.head? = some a ∧ chain.getLast? = some b ∧ gRel P S {a, b} ∧ hMAIS P ∅ S = 2
/-- Definitional unfolding of `IsLiteralSBACChain`. -/
lemma isLiteralSBACChain_def {n m : ℕ} (P : SecureIndexCodingProblem n m) (chain : List (Fin n)) :
    IsLiteralSBACChain P chain = (chain.Nodup ∧ 2 ≤ chain.length ∧ ∃ S : Finset (Fin n),
      ∃ a b : Fin n, chain.head? = some a ∧ chain.getLast? = some b ∧ gRel P S {a, b} ∧
        hMAIS P ∅ S = 2) := by rfl
/-- Equivalence characterization of `IsLiteralSBACChain`. -/
@[simp, grind =] lemma isLiteralSBACChain_iff {n m : ℕ} (P : SecureIndexCodingProblem n m)
    (chain : List (Fin n)) :
    IsLiteralSBACChain P chain ↔ chain.Nodup ∧ 2 ≤ chain.length ∧ ∃ S : Finset (Fin n),
      ∃ a b : Fin n, chain.head? = some a ∧ chain.getLast? = some b ∧ gRel P S {a, b} ∧
        hMAIS P ∅ S = 2 := by rfl

/-- Three-message, three-party secure index coding problem in which message `1` is requested by
no party: `({0}|∅, ∅), ({2}|∅, ∅), (∅|∅, {1})`. -/
def errataUnrequestedNodeProblem : SecureIndexCodingProblem 3 3 :=
  { side := ![∅, ∅, ∅], req := ![{0}, {2}, ∅], prohib := ![∅, ∅, {1}]
    disjoint_req_side := fun i ↦ by fin_cases i <;> decide
    prohib_subset_interf := fun i ↦ by fin_cases i <;> decide }
/-- Definitional unfolding of `errataUnrequestedNodeProblem`. -/
lemma errataUnrequestedNodeProblem_def : errataUnrequestedNodeProblem =
    { side := ![∅, ∅, ∅], req := ![{0}, {2}, ∅], prohib := ![∅, ∅, {1}]
      disjoint_req_side := fun i ↦ by fin_cases i <;> decide
      prohib_subset_interf := fun i ↦ by fin_cases i <;> decide } := by rfl
/-- Side-information sets of `errataUnrequestedNodeProblem`. -/
@[simp] lemma errataUnrequestedNodeProblem_side (i : Fin 3) :
    errataUnrequestedNodeProblem.side i = ![∅, ∅, ∅] i := by rfl
/-- Requested message sets of `errataUnrequestedNodeProblem`. -/
@[simp] lemma errataUnrequestedNodeProblem_req (i : Fin 3) :
    errataUnrequestedNodeProblem.req i = ![{0}, {2}, ∅] i := by rfl
/-- Prohibited message sets of `errataUnrequestedNodeProblem`. -/
@[simp] lemma errataUnrequestedNodeProblem_prohib (i : Fin 3) :
    errataUnrequestedNodeProblem.prohib i = ![∅, ∅, {1}] i := by rfl

/-- `errataUnrequestedNodeProblem` has legitimate receivers, while message `1` is unrequested. -/
theorem errataUnrequestedNodeProblem_hasLegitReceiver :
    errataUnrequestedNodeProblem.HasLegitReceiver ∧
      ∀ r : Fin 3, (1 : Fin 3) ∉ errataUnrequestedNodeProblem.req r :=
  ⟨(errataUnrequestedNodeProblem.hasLegitReceiver_iff).mpr ⟨0, 0, by simp⟩,
    fun r ↦ by fin_cases r <;> simp⟩

/-- Explicit two-bit code `Y = (X_0, X_2)` of symmetric rate `1 / 2` for
`errataUnrequestedNodeProblem`, ignoring the unrequested message `X_1`. -/
def errataUnrequestedNodeCode : SecureIndexCode errataUnrequestedNodeProblem :=
  unitBitCode errataUnrequestedNodeProblem (by decide) (fun b ↦ encodeBoolPair (b 0) (b 2))
    fun y ↦ let ⟨b₀, b₁, hy⟩ := encodeBoolPair_surj y
      ⟨fun i ↦ if i = 0 then b₀ else b₁, by simpa using hy⟩
/-- Definitional unfolding of `errataUnrequestedNodeCode`. -/
lemma errataUnrequestedNodeCode_def : errataUnrequestedNodeCode =
    unitBitCode errataUnrequestedNodeProblem (by decide) (fun b ↦ encodeBoolPair (b 0) (b 2))
      fun y ↦ let ⟨b₀, b₁, hy⟩ := encodeBoolPair_surj y
        ⟨fun i ↦ if i = 0 then b₀ else b₁, by simpa using hy⟩ := by rfl

/-- `errataUnrequestedNodeCode` is valid and achieves uniform code rate `1 / 2`. -/
theorem errataUnrequestedNodeCode_valid :
    IsValidSecureCode errataUnrequestedNodeCode ∧
      ∀ i : Fin 3, errataUnrequestedNodeCode.codeRate i = 1 / 2 := by
  refine ⟨?_, fun i ↦ ?_⟩
  · rw [errataUnrequestedNodeCode_def]
    refine isValidSecureCode_unitBitCode (by decide) _ _ (fun i b₁ b₂ henc _ k hk ↦ ?_)
      fun i j hj ↦ ?_
    · have hinj := encodeBoolPair_inj henc; fin_cases i
      · obtain rfl : k = 0 := by simpa using hk
        exact hinj.1
      · obtain rfl : k = 2 := by simpa using hk
        exact hinj.2
      · simp at hk
    · fin_cases i <;> [simp at hj; simp at hj; skip]
      obtain rfl : j = 1 := by simpa using hj
      exact ⟨{1}, by decide, by simp, fun _ ↦ rfl⟩
  · rw [errataUnrequestedNodeCode_def]; exact unitBitCode_codeRate_four _ _ _ _ i

/-- `errataUnrequestedNodeProblem` is feasible with exact symmetric secure capacity `1 / 2`. -/
theorem errataUnrequestedNodeProblem_symmetricCapacity_eq_half :
    IsFeasible errataUnrequestedNodeProblem ∧
      symmetricCapacity errataUnrequestedNodeProblem = 1 / 2 := by
  have hleg := errataUnrequestedNodeProblem_hasLegitReceiver.1
  have hsymm : IsSymmAchievable errataUnrequestedNodeProblem (1 / 2) :=
    (isSymmAchievable_iff _ _).mpr ((isAchievableRateTuple_iff _ _).mpr
      ⟨errataUnrequestedNodeCode, errataUnrequestedNodeCode_valid.1,
        fun i ↦ (errataUnrequestedNodeCode_valid.2 i).symm⟩)
  have hge : (1 : ℝ) / 2 ≤ symmetricCapacity errataUnrequestedNodeProblem := by
    rw [symmetricCapacity_def]; exact le_csSup (bddAbove_isSymmAchievable _ hleg) hsymm
  have hacyc : IsAcyclic errataUnrequestedNodeProblem {0, 2} :=
    isAcyclic_pair_of (by decide) ⟨0, by simp⟩ ⟨1, by simp, by simp⟩
  have h2 : 2 ≤ hMAIS errataUnrequestedNodeProblem ∅ Finset.univ := by
    calc 2 = ({0, 2} : Finset (Fin 3)).card := by decide
      _ ≤ hMAIS errataUnrequestedNodeProblem ∅ Finset.univ :=
        le_hMAIS_of_isAcyclicWrt (Finset.subset_univ _) ((isAcyclic_iff _ {0, 2}).mp hacyc)
  have hle : symmetricCapacity errataUnrequestedNodeProblem ≤ 1 / 2 :=
    (symmetricCapacity_le_cMAIS hleg).trans
      (cMAIS_def _ ▸ one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast h2))
  exact ⟨(isFeasible_iff_exists_pos _ hleg).mpr ⟨1 / 2, by norm_num, hsymm⟩, le_antisymm hle hge⟩

/-- Without the internal-vertex requested condition, the duplicate-free chain `[0, 1, 2]`
(whose internal vertex `1` is unrequested) satisfies `IsLiteralSBACChain` with chain bound at
most `2 / 5`. -/
theorem errataUnrequestedNodeProblem_isLiteralSBACChain :
    [0, 1, 2].Nodup ∧ IsLiteralSBACChain errataUnrequestedNodeProblem [0, 1, 2] ∧
      sbacChainBound errataUnrequestedNodeProblem [0, 1, 2] ≤ 2 / 5 := by
  have hacyc : IsAcyclic errataUnrequestedNodeProblem {0, 2} :=
    isAcyclic_pair_of (by decide) ⟨0, by simp⟩ ⟨1, by simp, by simp⟩
  have hge : 2 ≤ hMAIS errataUnrequestedNodeProblem ∅ {0, 2} := by
    calc 2 = ({0, 2} : Finset (Fin 3)).card := by decide
      _ ≤ hMAIS errataUnrequestedNodeProblem ∅ {0, 2} :=
        le_hMAIS_of_isAcyclicWrt (by simp) ((isAcyclic_iff _ {0, 2}).mp hacyc)
  have hle : hMAIS errataUnrequestedNodeProblem ∅ {0, 2} ≤ 2 := by
    simpa [show ({0, 2} : Finset (Fin 3)).card = 2 by decide] using
      hMAIS_le_card_sdiff errataUnrequestedNodeProblem ∅ {0, 2}
  have h01 : 1 ≤ hSecure errataUnrequestedNodeProblem {0, 1} := by
    have hl := le_hSecure_of_isGChain_nodup (P := errataUnrequestedNodeProblem)
      (L := [{0, 1}, {0, 1, 2}]) (by decide) rfl
      ((isGChain_cons_cons _ _ _ []).mpr ⟨Or.inr (by decide), isGChain_singleton _ _⟩)
    have hs : 1 ≤ hStep errataUnrequestedNodeProblem {0, 1} {0, 1, 2} := by
      rw [hStep_of_subset _ (by decide)]; simpa using le_hMAIS_of_isAcyclicWrt (by decide)
        ((isAcyclicWrt_singleton_iff _ 2 {0, 1}).mpr ⟨by decide, 1, by simp, by simp⟩)
    simp only [chainHeight_cons_cons, chainHeight_singleton, add_zero] at hl; omega
  have h12 : 1 ≤ hSecure errataUnrequestedNodeProblem {1, 2} := by
    have hl := le_hSecure_of_isGChain_nodup (P := errataUnrequestedNodeProblem)
      (L := [{1, 2}, {0, 1, 2}]) (by decide) rfl
      ((isGChain_cons_cons _ _ _ []).mpr ⟨Or.inr (by decide), isGChain_singleton _ _⟩)
    have hs : 1 ≤ hStep errataUnrequestedNodeProblem {1, 2} {0, 1, 2} := by
      rw [hStep_of_subset _ (by decide)]; simpa using le_hMAIS_of_isAcyclicWrt (by decide)
        ((isAcyclicWrt_singleton_iff _ 0 {1, 2}).mpr ⟨by decide, 0, by simp, by simp⟩)
    simp only [chainHeight_cons_cons, chainHeight_singleton, add_zero] at hl; omega
  have h01r : (1 : ℝ) ≤ (hSecure errataUnrequestedNodeProblem {0, 1} : ℝ) := by exact_mod_cast h01
  have h12r : (1 : ℝ) ≤ (hSecure errataUnrequestedNodeProblem {1, 2} : ℝ) := by exact_mod_cast h12
  refine ⟨by decide, (isLiteralSBACChain_iff _ _).mpr
    ⟨by decide, by decide, {0, 2}, 0, 2, rfl, rfl, gRel_refl _ _, le_antisymm hle hge⟩, ?_⟩
  rw [sbacChainBound_def, show (([0, 1, 2] : List (Fin 3)).length - 1 : ℕ) = 2 from rfl,
    Nat.cast_ofNat, sbacEdgeHeightSum_cons_cons, sbacEdgeHeightSum_cons_cons,
    sbacEdgeHeightSum_singleton, add_zero, Nat.cast_add,
    div_le_div_iff₀ (by positivity) (by norm_num)]; linarith

/-- Omitting the internal-vertex requested condition makes `sbacChainBound` strictly smaller
(`≤ 2 / 5`) than the true symmetric secure capacity (`= 1 / 2`) on
`errataUnrequestedNodeProblem`. -/
theorem errataUnrequestedNodeProblem_not_symmetricCapacity_le_sbacChainBound :
    ¬ (symmetricCapacity errataUnrequestedNodeProblem ≤
        sbacChainBound errataUnrequestedNodeProblem [0, 1, 2]) := by
  rw [errataUnrequestedNodeProblem_symmetricCapacity_eq_half.2]
  linarith [errataUnrequestedNodeProblem_isLiteralSBACChain.2.2]

end Erratum2UnrequestedChainNode

section Erratum3SBACVsSMAIS

/-- Two-message, two-party problem with a directed two-cycle `({0}|{1}, ∅), ({1}|{0}, ∅)` and
no acyclic subset of cardinality `2`. -/
def errataNoPairChainProblem : SecureIndexCodingProblem 2 2 :=
  { side := ![{1}, {0}], req := ![{0}, {1}], prohib := ![∅, ∅]
    disjoint_req_side := fun i ↦ by fin_cases i <;> decide
    prohib_subset_interf := fun i ↦ by fin_cases i <;> decide }
/-- Definitional unfolding of `errataNoPairChainProblem`. -/
lemma errataNoPairChainProblem_def : errataNoPairChainProblem =
    { side := ![{1}, {0}], req := ![{0}, {1}], prohib := ![∅, ∅]
      disjoint_req_side := fun i ↦ by fin_cases i <;> decide
      prohib_subset_interf := fun i ↦ by fin_cases i <;> decide } := by rfl
/-- Side-information sets of `errataNoPairChainProblem`. -/
@[simp] lemma errataNoPairChainProblem_side (i : Fin 2) :
    errataNoPairChainProblem.side i = ![{1}, {0}] i := by rfl
/-- Requested message sets of `errataNoPairChainProblem`. -/
@[simp] lemma errataNoPairChainProblem_req (i : Fin 2) :
    errataNoPairChainProblem.req i = ![{0}, {1}] i := by rfl
/-- Prohibited message sets of `errataNoPairChainProblem`. -/
@[simp] lemma errataNoPairChainProblem_prohib (i : Fin 2) :
    errataNoPairChainProblem.prohib i = ![∅, ∅] i := by rfl

private lemma noPair_conflict (x0 x1 j : Fin 2) (hne : x0 ≠ x1)
    (hreq : x1 ∈ errataNoPairChainProblem.req j)
    (hns : x0 ∉ errataNoPairChainProblem.side j) : False := by
  rw [errataNoPairChainProblem_req] at hreq; rw [errataNoPairChainProblem_side] at hns
  revert x0 x1 j hne hreq hns; decide

private lemma errataNoPairChainProblem_hMAIS_le_one (S : Finset (Fin 2)) :
    hMAIS errataNoPairChainProblem ∅ S ≤ 1 := by
  obtain ⟨K, _, hKacyc, hKcard⟩ := exists_isAcyclicWrt_card_eq_hMAIS errataNoPairChainProblem ∅ S
  by_contra hlt; have h2 : 2 ≤ K.card := by omega
  obtain ⟨seq, _, hseq⟩ := (isAcyclicWrt_iff errataNoPairChainProblem K ∅).mp hKacyc
  obtain ⟨hinj, _, hreq⟩ := (isAcyclicSeqWrt_iff errataNoPairChainProblem ∅ seq).mp hseq
  obtain ⟨j, hj_req, _, hj_prev⟩ := hreq ⟨1, h2⟩
  have hne : seq ⟨0, by omega⟩ ≠ seq ⟨1, h2⟩ := fun h ↦ by
    have hv := congrArg Fin.val (hinj h); dsimp at hv; omega
  exact noPair_conflict _ _ j hne hj_req (hj_prev ⟨0, by omega⟩ (Fin.mk_le_mk.mpr (by decide)))

/-- Neither `IsSBACChain` nor `IsLiteralSBACChain` has any witness on
`errataNoPairChainProblem`, so the unguarded chain infimum is taken over the empty set. -/
theorem errataNoPairChainProblem_not_exists_isSBACChain :
    (¬ ∃ chain : List (Fin 2), IsSBACChain errataNoPairChainProblem chain) ∧
      (¬ ∃ chain : List (Fin 2), IsLiteralSBACChain errataNoPairChainProblem chain) := by
  have hno_lit : ¬ ∃ chain : List (Fin 2), IsLiteralSBACChain errataNoPairChainProblem chain := by
    rintro ⟨chain, hc⟩; obtain ⟨_, _, S, _, _, _, _, _, _⟩ := (isLiteralSBACChain_iff _ chain).mp hc
    have := errataNoPairChainProblem_hMAIS_le_one S; omega
  exact ⟨fun ⟨c, hc⟩ ↦ hno_lit ⟨c, (isLiteralSBACChain_iff _ c).mpr
    ⟨((isSBACChain_iff _ c).mp hc).1, ((isSBACChain_iff _ c).mp hc).2.1,
      ((isSBACChain_iff _ c).mp hc).2.2.1⟩⟩, hno_lit⟩

/-- On `errataNoPairChainProblem`, `cSMAIS` and the guarded `cSBAC` both equal `1`. -/
theorem errataNoPairChainProblem_cSMAIS_eq_one :
    cSMAIS errataNoPairChainProblem = 1 ∧ cSBAC errataNoPairChainProblem = 1 := by
  have hleg : errataNoPairChainProblem.HasLegitReceiver :=
    (errataNoPairChainProblem.hasLegitReceiver_iff).mpr ⟨0, 0, by simp⟩
  have hsub_empty : gSubsets errataNoPairChainProblem = ∅ := by
    rw [gSubsets_def, show gCovered errataNoPairChainProblem = ∅ by
      ext S; simp [errataNoPairChainProblem_prohib]]; simp
  have hsmais1 : smaisMax errataNoPairChainProblem = 1 := by
    refine le_antisymm ?_ (one_le_smaisMax_of_hasLegitReceiver hleg)
    rw [smaisMax_def, hsub_empty, Finset.sup_empty]
    exact max_le (Finset.sup_le fun S _ ↦ errataNoPairChainProblem_hMAIS_le_one S) (Nat.zero_le 1)
  exact ⟨by rw [cSMAIS_def, hsmais1, Nat.cast_one, div_one],
    cSBAC_of_not_exists _ errataNoPairChainProblem_not_exists_isSBACChain.1⟩

/-- Four-message, four-party problem with unrequested message `0`:
`({1}|{2,3}, ∅), ({2}|{0,1,3}, ∅), (∅|{1,3}, {2}), ({3}|{1,2}, ∅)`. -/
def errataUnrequestedSMAISProblem : SecureIndexCodingProblem 4 4 :=
  { side := ![{2, 3}, {0, 1, 3}, {1, 3}, {1, 2}], req := ![{1}, {2}, ∅, {3}]
    prohib := ![∅, ∅, {2}, ∅]
    disjoint_req_side := fun i ↦ by fin_cases i <;> decide
    prohib_subset_interf := fun i ↦ by fin_cases i <;> decide }
/-- Definitional unfolding of `errataUnrequestedSMAISProblem`. -/
lemma errataUnrequestedSMAISProblem_def : errataUnrequestedSMAISProblem =
    { side := ![{2, 3}, {0, 1, 3}, {1, 3}, {1, 2}], req := ![{1}, {2}, ∅, {3}]
      prohib := ![∅, ∅, {2}, ∅]
      disjoint_req_side := fun i ↦ by fin_cases i <;> decide
      prohib_subset_interf := fun i ↦ by fin_cases i <;> decide } := by rfl
/-- Side-information sets of `errataUnrequestedSMAISProblem`. -/
@[simp] lemma errataUnrequestedSMAISProblem_side (i : Fin 4) :
    errataUnrequestedSMAISProblem.side i = ![{2, 3}, {0, 1, 3}, {1, 3}, {1, 2}] i := by rfl
/-- Requested message sets of `errataUnrequestedSMAISProblem`. -/
@[simp] lemma errataUnrequestedSMAISProblem_req (i : Fin 4) :
    errataUnrequestedSMAISProblem.req i = ![{1}, {2}, ∅, {3}] i := by rfl
/-- Prohibited message sets of `errataUnrequestedSMAISProblem`. -/
@[simp] lemma errataUnrequestedSMAISProblem_prohib (i : Fin 4) :
    errataUnrequestedSMAISProblem.prohib i = ![∅, ∅, {2}, ∅] i := by rfl

/-- `errataUnrequestedSMAISProblem` has legitimate receivers, while message `0` is unrequested. -/
theorem errataUnrequestedSMAISProblem_hasLegitReceiver :
    errataUnrequestedSMAISProblem.HasLegitReceiver ∧
      ∀ r : Fin 4, (0 : Fin 4) ∉ errataUnrequestedSMAISProblem.req r :=
  ⟨(errataUnrequestedSMAISProblem.hasLegitReceiver_iff).mpr ⟨0, 1, by simp⟩,
    fun r ↦ by fin_cases r <;> simp⟩

/-- Explicit two-bit linear code `Y = (X_0 ⊕ X_2, X_1 ⊕ X_3)` of symmetric rate `1 / 2` for
`errataUnrequestedSMAISProblem`, using `X_0` as a one-time pad to protect `X_2` at party `2`. -/
def errataUnrequestedSMAISCode : SecureIndexCode errataUnrequestedSMAISProblem :=
  unitBitCode errataUnrequestedSMAISProblem (by decide)
    (fun b ↦ encodeBoolPair (bne (b 0) (b 2)) (bne (b 1) (b 3))) fun y ↦
      let ⟨b₀, b₁, hy⟩ := encodeBoolPair_surj y
      ⟨fun i ↦ if i = 0 then b₀ else if i = 1 then b₁ else false, by simpa using hy⟩
/-- Definitional unfolding of `errataUnrequestedSMAISCode`. -/
lemma errataUnrequestedSMAISCode_def : errataUnrequestedSMAISCode =
    unitBitCode errataUnrequestedSMAISProblem (by decide)
      (fun b ↦ encodeBoolPair (bne (b 0) (b 2)) (bne (b 1) (b 3))) fun y ↦
        let ⟨b₀, b₁, hy⟩ := encodeBoolPair_surj y
        ⟨fun i ↦ if i = 0 then b₀ else if i = 1 then b₁ else false, by simpa using hy⟩ := by rfl

/-- `errataUnrequestedSMAISCode` is valid and achieves uniform code rate `1 / 2`. -/
theorem errataUnrequestedSMAISCode_valid :
    IsValidSecureCode errataUnrequestedSMAISCode ∧
      ∀ i : Fin 4, errataUnrequestedSMAISCode.codeRate i = 1 / 2 := by
  refine ⟨?_, fun i ↦ ?_⟩
  · rw [errataUnrequestedSMAISCode_def]
    refine isValidSecureCode_unitBitCode (by decide) _ _ (fun i b₁ b₂ henc hside k hk ↦ ?_)
      fun i j hj ↦ ?_
    · obtain ⟨h02, h13⟩ := encodeBoolPair_inj henc; fin_cases i
      · obtain rfl : k = 1 := by simpa using hk
        exact bne_cancel_right h13 (hside 3 (by simp))
      · obtain rfl : k = 2 := by simpa using hk
        exact bne_cancel_left h02 (hside 0 (by simp))
      · simp at hk
      · obtain rfl : k = 3 := by simpa using hk
        exact bne_cancel_left h13 (hside 1 (by simp))
    · fin_cases i <;> [simp at hj; simp at hj; skip; simp at hj]
      obtain rfl : j = 2 := by simpa using hj
      exact ⟨{0, 2}, by decide, by simp, fun _ ↦ by simp⟩
  · rw [errataUnrequestedSMAISCode_def]; exact unitBitCode_codeRate_four _ _ _ _ i

/-- Exact S-MAIS bound and symmetric capacity `1 / 2` on `errataUnrequestedSMAISProblem`. -/
theorem errataUnrequestedSMAISProblem_cSMAIS_eq_half :
    IsFeasible errataUnrequestedSMAISProblem ∧ cSMAIS errataUnrequestedSMAISProblem = 1 / 2 ∧
      symmetricCapacity errataUnrequestedSMAISProblem = 1 / 2 := by
  have hleg := errataUnrequestedSMAISProblem_hasLegitReceiver.1
  have hsymm : IsSymmAchievable errataUnrequestedSMAISProblem (1 / 2) :=
    (isSymmAchievable_iff _ _).mpr ((isAchievableRateTuple_iff _ _).mpr
      ⟨errataUnrequestedSMAISCode, errataUnrequestedSMAISCode_valid.1,
        fun i ↦ (errataUnrequestedSMAISCode_valid.2 i).symm⟩)
  have hfeas : IsFeasible errataUnrequestedSMAISProblem :=
    (isFeasible_iff_exists_pos _ hleg).mpr ⟨1 / 2, by norm_num, hsymm⟩
  have hI2 : errataUnrequestedSMAISProblem.interf 2 = {0, 2} := by
    rw [SecureIndexCodingProblem.interf_eq, errataUnrequestedSMAISProblem_side,
      errataUnrequestedSMAISProblem_req]; decide
  have hP2 : (errataUnrequestedSMAISProblem.prohib 2).Nonempty := ⟨2, by simp⟩
  obtain ⟨N₀, hN₀, hblk0⟩ := gBlock_subset_mem_gSubsets errataUnrequestedSMAISProblem hP2
    (Finset.empty_subset (errataUnrequestedSMAISProblem.interf 2)ᶜ)
  obtain ⟨N₁, hN₁, hblk1⟩ := gBlock_subset_mem_gSubsets errataUnrequestedSMAISProblem hP2
    (show ({1, 3} : Finset (Fin 4)) ⊆ (errataUnrequestedSMAISProblem.interf 2)ᶜ by
      rw [hI2]; decide)
  have h0_N₀ : ({0} : Finset (Fin 4)) ∈ N₀ := hblk0 ((mem_gBlock_iff _ 2 ∅ _).mpr
    (Or.inr ⟨2, by simp, by rw [Finset.empty_union, hI2]; decide⟩))
  have h02_N₀ : ({0, 2} : Finset (Fin 4)) ∈ N₀ := hblk0 ((mem_gBlock_iff _ 2 ∅ _).mpr
    (Or.inl (by rw [Finset.empty_union, hI2])))
  have huniv_N₁ : ({0, 1, 2, 3} : Finset (Fin 4)) ∈ N₁ :=
    hblk1 ((mem_gBlock_iff _ 2 {1, 3} _).mpr (Or.inl (by rw [hI2]; decide)))
  have h1_step : 1 ≤ hMAIS errataUnrequestedSMAISProblem {0} {0, 1, 2, 3} := by
    simpa using le_hMAIS_of_isAcyclicWrt (by decide)
      ((isAcyclicWrt_singleton_iff _ 1 {0}).mpr ⟨by decide, 0, by simp, by simp⟩)
  have h2_base : 1 ≤ hMAIS errataUnrequestedSMAISProblem ∅ {0, 2} := by
    simpa using le_hMAIS_of_isAcyclicWrt (by decide)
      ((isAcyclicWrt_singleton_iff _ 2 ∅).mpr ⟨by decide, 1, by simp, by simp⟩)
  have hne : N₀ ≠ N₁ := fun heq ↦ by
    have h0 := hMAIS_eq_zero_of_gRel hfeas (by decide : ({0} : Finset (Fin 4)) ⊆ {0, 1, 2, 3})
      (gRel_of_gSubsetRel ((gSubsetRel_iff_exists_mem_gSubsets _ {0} {0, 1, 2, 3}).mpr
        ⟨N₁, hN₁, heq ▸ h0_N₀, huniv_N₁⟩))
    omega
  have hstep_mono : ∀ t : ℕ, smaisStep errataUnrequestedSMAISProblem
      (smaisInit errataUnrequestedSMAISProblem) N₁ ≤
      (smaisStep errataUnrequestedSMAISProblem)^[t + 1]
        (smaisInit errataUnrequestedSMAISProblem) N₁ := fun t ↦ by
    induction t with
    | zero => exact le_rfl
    | succ t ih =>
        refine ih.trans ?_
        rw [Function.iterate_succ_apply' (smaisStep errataUnrequestedSMAISProblem) (t + 1),
          smaisStep_apply]; exact le_max_left _ _
  have hinit0 : 1 ≤ smaisInit errataUnrequestedSMAISProblem N₀ := by
    rw [smaisInit_apply]; exact h2_base.trans (Finset.le_sup h02_N₀)
  have hstep1 : 2 ≤ smaisStep errataUnrequestedSMAISProblem
      (smaisInit errataUnrequestedSMAISProblem) N₁ := by
    rw [smaisStep_apply]
    let fpair : Finset (Fin 4) × Finset (Fin 4) → ℕ := fun p ↦
      hMAIS errataUnrequestedSMAISProblem p.2 p.1 + smaisInit errataUnrequestedSMAISProblem N₀
    have hmem : (({0, 1, 2, 3} : Finset (Fin 4)), ({0} : Finset (Fin 4))) ∈
        (N₁ ×ˢ N₀).filter fun p ↦ p.2 ⊆ p.1 :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨huniv_N₁, h0_N₀⟩, by decide⟩
    have hp : 2 ≤ ((N₁ ×ˢ N₀).filter fun p ↦ p.2 ⊆ p.1).sup fpair :=
      (show 2 ≤ fpair ({0, 1, 2, 3}, {0}) by dsimp [fpair]; omega).trans (Finset.le_sup hmem)
    let G : Finset (Finset (Fin 4)) → ℕ := fun M ↦ if M = N₁ then 0 else
      ((N₁ ×ˢ M).filter fun p ↦ p.2 ⊆ p.1).sup fun p ↦
        hMAIS errataUnrequestedSMAISProblem p.2 p.1 + smaisInit errataUnrequestedSMAISProblem M
    have hle : G N₀ ≤ (gSubsets errataUnrequestedSMAISProblem).sup G := Finset.le_sup hN₀
    dsimp [G] at hle; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne] at hle
    exact (hp.trans hle).trans (le_max_right _ _)
  have hge2 : 2 ≤ smaisMax errataUnrequestedSMAISProblem := by
    have hpos : 1 ≤ (gSubsets errataUnrequestedSMAISProblem).card := Finset.card_pos.mpr ⟨N₁, hN₁⟩
    have hv : 2 ≤ smaisVal errataUnrequestedSMAISProblem N₁ := by
      rw [smaisVal_apply, show (gSubsets errataUnrequestedSMAISProblem).card =
        ((gSubsets errataUnrequestedSMAISProblem).card - 1) + 1 by omega]
      exact hstep1.trans (hstep_mono _)
    rw [smaisMax_def]; exact (hv.trans (Finset.le_sup hN₁)).trans (le_max_right _ _)
  have hle_rate : (1 : ℝ) / 2 ≤ cSMAIS errataUnrequestedSMAISProblem := rate_le_cSMAIS hleg hsymm
  have hle2 : smaisMax errataUnrequestedSMAISProblem ≤ 2 := by
    rw [cSMAIS_def, div_le_div_iff₀ (by norm_num) (by positivity)] at hle_rate
    exact_mod_cast (show (smaisMax errataUnrequestedSMAISProblem : ℝ) ≤ 2 by linarith)
  have hcSMAIS : cSMAIS errataUnrequestedSMAISProblem = 1 / 2 := by
    rw [cSMAIS_def, le_antisymm hle2 hge2, Nat.cast_ofNat]
  have hge_cap : (1 : ℝ) / 2 ≤ symmetricCapacity errataUnrequestedSMAISProblem := by
    rw [symmetricCapacity_def]; exact le_csSup (bddAbove_isSymmAchievable _ hleg) hsymm
  exact ⟨hfeas, hcSMAIS,
    le_antisymm ((symmetricCapacity_le_cSMAIS hleg).trans_eq hcSMAIS) hge_cap⟩

private lemma unreqSMAIS_conflict (x0 x1 j₀ j₁ : Fin 4) (hne : x0 ≠ x1)
    (hr0 : x0 ∈ errataUnrequestedSMAISProblem.req j₀)
    (hr1 : x1 ∈ errataUnrequestedSMAISProblem.req j₁)
    (hns : x0 ∉ errataUnrequestedSMAISProblem.side j₁) : False := by
  rw [errataUnrequestedSMAISProblem_req] at hr0 hr1
  rw [errataUnrequestedSMAISProblem_side] at hns; revert x0 x1 j₀ j₁ hne hr0 hr1 hns; decide

/-- Every acyclic subset of `errataUnrequestedSMAISProblem` has size at most `1`, so neither
`IsSBACChain` nor `IsLiteralSBACChain` admits any chain and `cSBAC = 1`. -/
theorem errataUnrequestedSMAISProblem_cSBAC_eq_one :
    (¬ ∃ chain : List (Fin 4), IsSBACChain errataUnrequestedSMAISProblem chain) ∧
      (¬ ∃ chain : List (Fin 4), IsLiteralSBACChain errataUnrequestedSMAISProblem chain) ∧
      cSBAC errataUnrequestedSMAISProblem = 1 := by
  have hle1 : ∀ S : Finset (Fin 4), hMAIS errataUnrequestedSMAISProblem ∅ S ≤ 1 := fun S ↦ by
    obtain ⟨K, _, hKacyc, hKcard⟩ :=
      exists_isAcyclicWrt_card_eq_hMAIS errataUnrequestedSMAISProblem ∅ S
    by_contra hlt; have h2 : 2 ≤ K.card := by omega
    obtain ⟨seq, _, hseq⟩ := (isAcyclicWrt_iff errataUnrequestedSMAISProblem K ∅).mp hKacyc
    obtain ⟨hinj, _, hreq⟩ := (isAcyclicSeqWrt_iff errataUnrequestedSMAISProblem ∅ seq).mp hseq
    obtain ⟨j₀, hj₀_req, _, _⟩ := hreq ⟨0, by omega⟩
    obtain ⟨j₁, hj₁_req, _, hj₁_prev⟩ := hreq ⟨1, h2⟩
    have hne : seq ⟨0, by omega⟩ ≠ seq ⟨1, h2⟩ := fun h ↦ by
      have hv := congrArg Fin.val (hinj h); dsimp at hv; omega
    exact unreqSMAIS_conflict _ _ j₀ j₁ hne hj₀_req hj₁_req
      (hj₁_prev ⟨0, by omega⟩ (Fin.mk_le_mk.mpr (by decide)))
  have hno_lit : ¬ ∃ chain, IsLiteralSBACChain errataUnrequestedSMAISProblem chain := by
    rintro ⟨chain, hc⟩; obtain ⟨_, _, S, _, _, _, _, _, _⟩ := (isLiteralSBACChain_iff _ chain).mp hc
    have := hle1 S; omega
  have hno : ¬ ∃ chain, IsSBACChain errataUnrequestedSMAISProblem chain :=
    fun ⟨c, hc⟩ ↦ hno_lit ⟨c, (isLiteralSBACChain_iff _ c).mpr
      ⟨((isSBACChain_iff _ c).mp hc).1, ((isSBACChain_iff _ c).mp hc).2.1,
        ((isSBACChain_iff _ c).mp hc).2.2.1⟩⟩
  exact ⟨hno, hno_lit, cSBAC_of_not_exists _ hno⟩

/-- Without the requested-message hypothesis, `cSMAIS < cSBAC` (`1 / 2 < 1`) holds on a feasible
secure index coding problem with legitimate receivers. -/
theorem errataUnrequestedSMAISProblem_cSMAIS_lt_cSBAC :
    cSMAIS errataUnrequestedSMAISProblem < cSBAC errataUnrequestedSMAISProblem := by
  rw [errataUnrequestedSMAISProblem_cSMAIS_eq_half.2.1,
    errataUnrequestedSMAISProblem_cSBAC_eq_one.2.2]; norm_num

end Erratum3SBACVsSMAIS

section Erratum4ZeroRateSecurityLowerBound

/-- Minimal two-message, two-party feasible instance `({0}|{1}, ∅), (∅|∅, {0})` illustrating the
necessity of `0 < R` on a single-element security chain `![0]`. -/
def errataZeroRateProblem : SecureIndexCodingProblem 2 2 :=
  { side := ![{1}, ∅], req := ![{0}, ∅], prohib := ![∅, {0}]
    disjoint_req_side := fun i ↦ by fin_cases i <;> decide
    prohib_subset_interf := fun i ↦ by fin_cases i <;> decide }
/-- Definitional unfolding of `errataZeroRateProblem`. -/
lemma errataZeroRateProblem_def : errataZeroRateProblem =
    { side := ![{1}, ∅], req := ![{0}, ∅], prohib := ![∅, {0}]
      disjoint_req_side := fun i ↦ by fin_cases i <;> decide
      prohib_subset_interf := fun i ↦ by fin_cases i <;> decide } := by rfl
/-- Side-information sets of `errataZeroRateProblem`. -/
@[simp] lemma errataZeroRateProblem_side (i : Fin 2) :
    errataZeroRateProblem.side i = ![{1}, ∅] i := by rfl
/-- Requested message sets of `errataZeroRateProblem`. -/
@[simp] lemma errataZeroRateProblem_req (i : Fin 2) :
    errataZeroRateProblem.req i = ![{0}, ∅] i := by rfl
/-- Prohibited message sets of `errataZeroRateProblem`. -/
@[simp] lemma errataZeroRateProblem_prohib (i : Fin 2) :
    errataZeroRateProblem.prohib i = ![∅, {0}] i := by rfl

/-- On the feasible two-message problem `errataZeroRateProblem`, `seq = ![0]` (`k = 1 < 2 = n`)
is a valid security chain, `IsSymmAchievable errataZeroRateProblem 0` holds, and
`1 / (2 - 1) ≤ 0` fails, showing that `0 < R` is essential. -/
theorem errataZeroRateProblem_zero_rate_counterexample :
    let seq : Fin 1 → Fin 2 := ![0]
    IsFeasible errataZeroRateProblem ∧ Function.Injective seq ∧
      (∀ ℓ : Fin 1, ∃ j : Fin 2, seq ℓ ∈ errataZeroRateProblem.prohib j ∧
        ∀ r : Fin 1, r < ℓ → seq r ∈ enlargedSide errataZeroRateProblem j) ∧
      IsSymmAchievable errataZeroRateProblem 0 ∧ ¬ ((1 : ℝ) / ((2 - 1 : ℕ) : ℝ) ≤ (0 : ℝ)) := by
  let f : (Fin 2 → Bool) → Fin 2 := fun b ↦ ⟨(bne (b 0) (b 1)).toNat, by
    cases b 0 <;> cases b 1 <;> decide⟩
  have hf : Function.Surjective f := fun y ↦ by
    fin_cases y <;> [exact ⟨fun _ ↦ false, rfl⟩; exact ⟨fun i ↦ i == 0, rfl⟩]
  let c := unitBitCode errataZeroRateProblem (by decide) f hf
  have hc : IsValidSecureCode c := by
    refine isValidSecureCode_unitBitCode (by decide) f hf (fun i b₁ b₂ henc hside k hk ↦ ?_)
      fun i j hj ↦ ?_
    · fin_cases i
      · obtain rfl : k = 0 := by simpa using hk
        exact bne_cancel_toNat (congrArg Fin.val henc) (hside 1 (by simp))
      · simp at hk
    · fin_cases i
      · simp at hj
      · obtain rfl : j = 0 := by simpa using hj
        exact ⟨{0, 1}, by decide, by simp, fun _ ↦ Fin.ext (by simp [f])⟩
  have hsymm : IsSymmAchievable errataZeroRateProblem 1 :=
    (isSymmAchievable_iff _ _).mpr ((isAchievableRateTuple_iff _ _).mpr
      ⟨c, hc, fun i ↦ (unitBitCode_codeRate_two _ _ f hf i).symm⟩)
  have hleg : errataZeroRateProblem.HasLegitReceiver :=
    (errataZeroRateProblem.hasLegitReceiver_iff).mpr ⟨0, 0, by simp⟩
  refine ⟨(isFeasible_iff_exists_pos _ hleg).mpr ⟨1, zero_lt_one, hsymm⟩,
    fun a b _ ↦ Subsingleton.elim a b, fun ℓ ↦ ?_,
    isSymmAchievable_zero errataZeroRateProblem, by norm_num⟩
  fin_cases ℓ; exact ⟨1, by simp, fun r hr ↦ False.elim (Fin.not_lt_zero r hr)⟩

/-- On `toyExampleProblem` (which is feasible and where every message is requested by a legitimate
receiver), the security chain `![0, 1]` satisfies all chain hypotheses while `R = 0` is securely
achievable and violates `1 / (4 - 2) ≤ R`. -/
theorem toyExampleProblem_zero_rate_counterexample :
    let seq : Fin 2 → Fin 4 := ![0, 1]
    IsFeasible toyExampleProblem ∧ Function.Injective seq ∧
      (∀ ℓ : Fin 2, ∃ j : Fin 4, seq ℓ ∈ toyExampleProblem.prohib j ∧
        ∀ r : Fin 2, r < ℓ → seq r ∈ enlargedSide toyExampleProblem j) ∧
      IsSymmAchievable toyExampleProblem 0 ∧ ¬ ((1 : ℝ) / ((4 - 2 : ℕ) : ℝ) ≤ (0 : ℝ)) := by
  refine ⟨toyExampleProblem_isFeasible, fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp_all,
    fun ℓ ↦ ?_, isSymmAchievable_zero toyExampleProblem, by norm_num⟩
  fin_cases ℓ
  · exact ⟨1, by simp, fun r hr ↦ False.elim (Fin.not_lt_zero r hr)⟩
  · exact ⟨3, by simp, fun r hr ↦ by
      obtain rfl : r = 0 := by omega
      exact side_subset_enlargedSide toyExampleProblem 3 (by simp)⟩

end Erratum4ZeroRateSecurityLowerBound

section Erratum5UnrequestedPositiveT

/-- Two-message, one-receiver problem `({0}|∅, ∅)` where party `0` requests message `0` and
message `1` is requested by no party. -/
def errataUnrequestedPositiveTProblem : SecureIndexCodingProblem 2 1 :=
  { side := ![∅], req := ![{0}], prohib := ![∅]
    disjoint_req_side := fun i ↦ by fin_cases i; decide
    prohib_subset_interf := fun i ↦ by fin_cases i; decide }
/-- Definitional unfolding of `errataUnrequestedPositiveTProblem`. -/
lemma errataUnrequestedPositiveTProblem_def : errataUnrequestedPositiveTProblem =
    { side := ![∅], req := ![{0}], prohib := ![∅]
      disjoint_req_side := fun i ↦ by fin_cases i; decide
      prohib_subset_interf := fun i ↦ by fin_cases i; decide } := by rfl
/-- Side-information sets of `errataUnrequestedPositiveTProblem`. -/
@[simp] lemma errataUnrequestedPositiveTProblem_side (i : Fin 1) :
    errataUnrequestedPositiveTProblem.side i = ![∅] i := by rfl
/-- Requested message sets of `errataUnrequestedPositiveTProblem`. -/
@[simp] lemma errataUnrequestedPositiveTProblem_req (i : Fin 1) :
    errataUnrequestedPositiveTProblem.req i = ![{0}] i := by rfl
/-- Prohibited message sets of `errataUnrequestedPositiveTProblem`. -/
@[simp] lemma errataUnrequestedPositiveTProblem_prohib (i : Fin 1) :
    errataUnrequestedPositiveTProblem.prohib i = ![∅] i := by rfl

/-- Counterexample to Remark 1's `M ≥ 2` claim without requestedness: on the feasible problem
`errataUnrequestedPositiveTProblem` (`IsFeasible` and `HasLegitReceiver`), the constant code `c`
with `t = ![0, 1]` (`0 < c.t 1`) and `M = 1` satisfies `IsValidSecureCode c` with `c.M = 1`. -/
theorem errataUnrequestedPositiveT_valid_M_eq_one :
    IsFeasible errataUnrequestedPositiveTProblem ∧
      errataUnrequestedPositiveTProblem.HasLegitReceiver ∧
      ∃ c : SecureIndexCode errataUnrequestedPositiveTProblem,
        IsValidSecureCode c ∧ 0 < c.t 1 ∧ c.M = 1 := by
  have hleg : errataUnrequestedPositiveTProblem.HasLegitReceiver :=
    errataUnrequestedPositiveTProblem.hasLegitReceiver_iff.mpr ⟨0, 0, by simp⟩
  have hsymm1 : IsSymmAchievable errataUnrequestedPositiveTProblem 1 := by
    let f : (Fin 2 → Bool) → Fin 2 := fun b ↦ ⟨(b 0).toNat, by cases b 0 <;> decide⟩
    have hf : Function.Surjective f := fun y ↦ by
      fin_cases y <;> [exact ⟨fun _ ↦ false, rfl⟩; exact ⟨fun _ ↦ true, rfl⟩]
    let c₁ := unitBitCode errataUnrequestedPositiveTProblem (by decide) f hf
    refine (isSymmAchievable_iff _ _).mpr ((isAchievableRateTuple_iff _ _).mpr ⟨c₁, ?_, fun i ↦
      (unitBitCode_codeRate_two _ _ f hf i).symm⟩)
    refine isValidSecureCode_unitBitCode (by decide) f hf (fun i b₁ b₂ henc _ k hk ↦ ?_)
      fun i j hj ↦ ?_
    · fin_cases i
      obtain rfl : k = 0 := by simpa using hk
      have hv := congrArg Fin.val henc
      cases hb1 : b₁ 0 <;> cases hb2 : b₂ 0 <;> simp [f, hb1, hb2] at hv ⊢
    · fin_cases i; simp at hj
  let c : SecureIndexCode errataUnrequestedPositiveTProblem :=
    { t := ![0, 1], M := 1, hM_pos := Nat.one_pos, enc := fun _ ↦ 0
      enc_surjective := fun y ↦ ⟨fun _ _ ↦ false, Subsingleton.elim _ y⟩ }
  refine ⟨(isFeasible_iff_exists_pos _ hleg).mpr ⟨1, zero_lt_one, hsymm1⟩, hleg,
    c, (isValidSecureCode_iff c).mpr ⟨fun i ↦ ?_, fun i j hj ↦ ?_⟩, by simp [c], rfl⟩
  · fin_cases i; dsimp
    have hconst : msgSubset c.t (errataUnrequestedPositiveTProblem.req 0) =
        fun _ (k : errataUnrequestedPositiveTProblem.req 0) r ↦
          False.elim (by
            have hk : k.1 = 0 := Finset.mem_singleton.mp (by simpa using k.2)
            have hr := r.2; simp [c, hk] at hr) := by
      funext x k r
      have hk : k.1 = 0 := Finset.mem_singleton.mp (by simpa using k.2)
      have hr := r.2; simp [c, hk] at hr
    rw [hconst]
    exact InformationTheory.condEntropyRVReal_const_left _
      (Measurable.of_discrete.aemeasurable)
  · fin_cases i; simp at hj

end Erratum5UnrequestedPositiveT

end Papers.arxiv_2105_07211

end
