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

public import Papers.arxiv_2105_07211.Model

/-!
# Secure Polymatroidal Bound, `g`-Partition, and Equivalence Lemma (`arXiv:2105.07211v1`)

Extension of the secure polymatroidal (S-PM) converse bound to the multiple-groupcast setting,
the `g`-partition of the message power set, and invariance of S-PM set functions across
`g`-subsets (`main_results.tex`, Section II-B, Proposition 1, Definition 1, Lemma 1) under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `IsSPMFunction`, `isSPMFunction_def`, `isSPMFunction_iff`, and projection/polymatroid API.
- `spmSetFun`, `spmSetFun_def`, `spmSetFun_apply`, `isSPMFunction_spmSetFun`,
  `exists_isSPMFunction_of_isAchievableRateTuple`.
- `gBlock`, `gCovered`, `gPartitionRemainder`, `gBlockRel`, `gSubsetRel`, `gRel`, `gSubsets`,
  `gSubsets_elem_nonempty`, `gSubsets_pairwiseDisjoint`, `biUnion_gSubsets`,
  `mem_gSubsets_iff_gSubsetRel`, `gPartition`, `notMem_gSubsets_gPartitionRemainder`,
  `gPartition_pairwiseDisjoint`, `biUnion_gPartition`.
- `g_eq_on_gBlock`, `g_eq_of_gSubsetRel`, `g_eq_of_gRel`, `g_eq_on_gSubsets`.

## Source correspondence

- `arXiv:2105.07211v1`, `main_results.tex`, Section II-B:
  - Proposition 1 (`\label{thm:spm}`, equations `\label{eq:Ri}`–`\label{eq:g:def}`):
    `IsSPMFunction`, `spmSetFun`, `isSPMFunction_spmSetFun`,
    `exists_isSPMFunction_of_isAchievableRateTuple`.
  - Definition 1: `gBlock`, `gCovered`, `gPartitionRemainder`,
    `gBlockRel`, `gSubsetRel`, `gRel`, `gSubsets`, `mem_gSubsets_iff_gSubsetRel`,
    `gSubsets_pairwiseDisjoint`, `biUnion_gSubsets`, `gPartition`, `gPartition_pairwiseDisjoint`,
    `biUnion_gPartition`.
  - Lemma 1: `g_eq_on_gBlock`, `g_eq_of_gSubsetRel`, `g_eq_of_gRel`,
    `g_eq_on_gSubsets`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2105_07211

open scoped BigOperators
open MeasureTheory ProbabilityTheory InformationTheory

section SecurePolymatroidFunction

variable {n m : ℕ}

/-- A set function `g : Finset (Fin n) → ℝ` is a secure polymatroidal (S-PM) function for
rate tuple `R` on problem `P` if it satisfies the normalized polymatroid axioms, the
decoding-rate identity on requested subsets, and security invariance at every party. -/
def IsSPMFunction (P : SecureIndexCodingProblem n m) (R : Fin n → ℝ)
    (g : Finset (Fin n) → ℝ) : Prop :=
  (∀ i : Fin m, ∀ W ⊆ P.req i, ∀ B ⊆ (P.interf i ∪ P.req i) \ W,
    (∑ j ∈ W, R j = g (B ∪ W) - g B) ∧ (g (B ∪ W) - g B = g W)) ∧
  g ∅ = 0 ∧ g Finset.univ ≤ 1 ∧ Monotone g ∧
  (∀ S S' : Finset (Fin n), g (S ∩ S') + g (S ∪ S') ≤ g S + g S') ∧
  (∀ i : Fin m, ∀ j ∈ P.prohib i, g (P.interf i) = g ((P.interf i).erase j))
/-- Definitional unfolding of `IsSPMFunction`. -/
lemma isSPMFunction_def (P : SecureIndexCodingProblem n m) (R : Fin n → ℝ)
    (g : Finset (Fin n) → ℝ) :
    IsSPMFunction P R g =
      ((∀ i : Fin m, ∀ W ⊆ P.req i, ∀ B ⊆ (P.interf i ∪ P.req i) \ W,
        (∑ j ∈ W, R j = g (B ∪ W) - g B) ∧ (g (B ∪ W) - g B = g W)) ∧
      g ∅ = 0 ∧ g Finset.univ ≤ 1 ∧ Monotone g ∧
      (∀ S S' : Finset (Fin n), g (S ∩ S') + g (S ∪ S') ≤ g S + g S') ∧
      (∀ i : Fin m, ∀ j ∈ P.prohib i, g (P.interf i) = g ((P.interf i).erase j))) := by rfl
/-- Equivalence characterization of `IsSPMFunction`. -/
@[simp] lemma isSPMFunction_iff (P : SecureIndexCodingProblem n m) (R : Fin n → ℝ)
    (g : Finset (Fin n) → ℝ) :
    IsSPMFunction P R g ↔
      (∀ i : Fin m, ∀ W ⊆ P.req i, ∀ B ⊆ (P.interf i ∪ P.req i) \ W,
        (∑ j ∈ W, R j = g (B ∪ W) - g B) ∧ (g (B ∪ W) - g B = g W)) ∧
      g ∅ = 0 ∧ g Finset.univ ≤ 1 ∧ Monotone g ∧
      (∀ S S' : Finset (Fin n), g (S ∩ S') + g (S ∪ S') ≤ g S + g S') ∧
      (∀ i : Fin m, ∀ j ∈ P.prohib i, g (P.interf i) = g ((P.interf i).erase j)) := by rfl

namespace IsSPMFunction

/-- Marginal increment of an S-PM function across `W ⊆ P.req i` equals `∑ j ∈ W, R j`. -/
lemma rate_eq {P : SecureIndexCodingProblem n m} {R : Fin n → ℝ} {g : Finset (Fin n) → ℝ}
    (hg : IsSPMFunction P R g) {i : Fin m} {W : Finset (Fin n)} (hW : W ⊆ P.req i)
    {B : Finset (Fin n)} (hB : B ⊆ (P.interf i ∪ P.req i) \ W) :
    ∑ j ∈ W, R j = g (B ∪ W) - g B :=
  (((isSPMFunction_iff P R g).mp hg).1 i W hW B hB).1
/-- Marginal increment of an S-PM function across `W ⊆ P.req i` equals `g W`. -/
lemma diff_eq {P : SecureIndexCodingProblem n m} {R : Fin n → ℝ} {g : Finset (Fin n) → ℝ}
    (hg : IsSPMFunction P R g) {i : Fin m} {W : Finset (Fin n)} (hW : W ⊆ P.req i)
    {B : Finset (Fin n)} (hB : B ⊆ (P.interf i ∪ P.req i) \ W) :
    g (B ∪ W) - g B = g W :=
  (((isSPMFunction_iff P R g).mp hg).1 i W hW B hB).2
/-- Value of an S-PM function on `W ⊆ P.req i` equals `∑ j ∈ W, R j`. -/
lemma rate_eq_val {P : SecureIndexCodingProblem n m} {R : Fin n → ℝ} {g : Finset (Fin n) → ℝ}
    (hg : IsSPMFunction P R g) {i : Fin m} {W : Finset (Fin n)} (hW : W ⊆ P.req i) :
    ∑ j ∈ W, R j = g W :=
  (hg.rate_eq hW (Finset.empty_subset _)).trans (hg.diff_eq hW (Finset.empty_subset _))
/-- Value of an S-PM function on the empty set is zero. -/
lemma map_empty {P : SecureIndexCodingProblem n m} {R : Fin n → ℝ} {g : Finset (Fin n) → ℝ}
    (hg : IsSPMFunction P R g) : g ∅ = 0 := ((isSPMFunction_iff P R g).mp hg).2.1
/-- Value of an S-PM function on the full message set is at most `1`. -/
lemma map_univ_le {P : SecureIndexCodingProblem n m} {R : Fin n → ℝ} {g : Finset (Fin n) → ℝ}
    (hg : IsSPMFunction P R g) : g Finset.univ ≤ 1 := ((isSPMFunction_iff P R g).mp hg).2.2.1
/-- An S-PM function is monotone with respect to set inclusion. -/
lemma mono {P : SecureIndexCodingProblem n m} {R : Fin n → ℝ} {g : Finset (Fin n) → ℝ}
    (hg : IsSPMFunction P R g) : Monotone g := ((isSPMFunction_iff P R g).mp hg).2.2.2.1
/-- An S-PM function is submodular. -/
lemma submodular {P : SecureIndexCodingProblem n m} {R : Fin n → ℝ} {g : Finset (Fin n) → ℝ}
    (hg : IsSPMFunction P R g) (S S' : Finset (Fin n)) :
    g (S ∩ S') + g (S ∪ S') ≤ g S + g S' :=
  ((isSPMFunction_iff P R g).mp hg).2.2.2.2.1 S S'
/-- An S-PM function is invariant when erasing any prohibited message from `P.interf i`. -/
lemma security {P : SecureIndexCodingProblem n m} {R : Fin n → ℝ} {g : Finset (Fin n) → ℝ}
    (hg : IsSPMFunction P R g) {i : Fin m} {j : Fin n} (hj : j ∈ P.prohib i) :
    g (P.interf i) = g ((P.interf i).erase j) :=
  ((isSPMFunction_iff P R g).mp hg).2.2.2.2.2 i j hj
/-- Every S-PM function is a polymatroid rank function. -/
theorem isPolymatroidRank {P : SecureIndexCodingProblem n m} {R : Fin n → ℝ}
    {g : Finset (Fin n) → ℝ} (hg : IsSPMFunction P R g) : IsPolymatroidRank g :=
  ⟨hg.map_empty, hg.mono, fun S S' ↦ by
    simpa only [add_comm (g (S ∪ S')) (g (S ∩ S'))] using hg.submodular S S'⟩
/-- Every value of an S-PM function is nonnegative. -/
theorem nonneg {P : SecureIndexCodingProblem n m} {R : Fin n → ℝ} {g : Finset (Fin n) → ℝ}
    (hg : IsSPMFunction P R g) (S : Finset (Fin n)) : 0 ≤ g S :=
  hg.isPolymatroidRank.nonneg S
/-- Every value of an S-PM function is at most `1`. -/
theorem le_one {P : SecureIndexCodingProblem n m} {R : Fin n → ℝ} {g : Finset (Fin n) → ℝ}
    (hg : IsSPMFunction P R g) (S : Finset (Fin n)) : g S ≤ 1 :=
  (hg.mono (Finset.subset_univ S)).trans hg.map_univ_le

end IsSPMFunction

end SecurePolymatroidFunction

section Proposition1

variable {n m : ℕ}

/-- Normalized conditional codeword entropy set function `g(S) = H(Y | X_{S^c}) / log M`
associated with a secure index code `c` (returning `0` when `c.M = 1`). -/
noncomputable def spmSetFun {P : SecureIndexCodingProblem n m} (c : SecureIndexCode P)
    (S : Finset (Fin n)) : ℝ :=
  condEntropyRVReal c.enc (msgSubset c.t Sᶜ) (unifMsgMeasure c.t) / Real.log (c.M : ℝ)
/-- Definitional unfolding of `spmSetFun`. -/
lemma spmSetFun_def {P : SecureIndexCodingProblem n m} (c : SecureIndexCode P) :
    spmSetFun c = fun S ↦
      condEntropyRVReal c.enc (msgSubset c.t Sᶜ) (unifMsgMeasure c.t) /
        Real.log (c.M : ℝ) := by rfl
/-- Pointwise evaluation of `spmSetFun`. -/
@[simp] lemma spmSetFun_apply {P : SecureIndexCodingProblem n m} (c : SecureIndexCode P)
    (S : Finset (Fin n)) :
    spmSetFun c S =
      condEntropyRVReal c.enc (msgSubset c.t Sᶜ) (unifMsgMeasure c.t) /
        Real.log (c.M : ℝ) := by rfl

private lemma measurableSet_of_finite {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (s : Set α) : MeasurableSet s := by
  classical
  rw [show s = ⋃ a ∈ s.toFinite.toFinset, ({a} : Set α) by ext a; simp]
  exact Finset.measurableSet_biUnion _ fun a _ ↦ measurableSet_singleton a

private lemma measurable_of_finite {α β : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [MeasurableSpace β] (f : α → β) : Measurable f :=
  fun s _ ↦ measurableSet_of_finite (f ⁻¹' s)

private def unionMsgEquiv (t : Fin n → ℕ) {S₁ S₂ : Finset (Fin n)} (hdisj : Disjoint S₁ S₂) :
    (∀ i : ↥(S₁ ∪ S₂), Fin (t i) → Bool) ≃ᵐ
      (∀ i : S₁, Fin (t i) → Bool) × (∀ i : S₂, Fin (t i) → Bool) where
  toFun f := (fun i ↦ f ⟨i.1, Finset.mem_union_left S₂ i.2⟩,
    fun i ↦ f ⟨i.1, Finset.mem_union_right S₁ i.2⟩)
  invFun p i := if hi : i.1 ∈ S₁ then p.1 ⟨i.1, hi⟩
    else p.2 ⟨i.1, (Finset.mem_union.mp i.2).resolve_left hi⟩
  left_inv f := by ext ⟨i, hi⟩ k; by_cases hi1 : i ∈ S₁ <;> simp [hi1]
  right_inv p := by
    ext ⟨i, hi⟩ k
    · simp [hi]
    · simp [Finset.disjoint_right.mp hdisj hi]
  measurable_toFun := measurable_of_finite _
  measurable_invFun := measurable_of_finite _

private def insertMsgEquiv (t : Fin n → ℕ) {j : Fin n} {S : Finset (Fin n)} (hj : j ∉ S) :
    (∀ i : ↥(insert j S), Fin (t i) → Bool) ≃ᵐ
      (Fin (t j) → Bool) × (∀ i : S, Fin (t i) → Bool) where
  toFun f := (f ⟨j, Finset.mem_insert_self j S⟩, fun i ↦ f ⟨i.1, Finset.mem_insert_of_mem i.2⟩)
  invFun p i := if hi : i.1 = j then fun r ↦ p.1 (r.cast (congrArg t hi))
    else p.2 ⟨i.1, (Finset.mem_insert.mp i.2).resolve_left hi⟩
  left_inv f := by
    ext ⟨i, hi⟩ k; by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  right_inv p := by
    ext
    · simp
    · rename_i i k; have hne : i.1 ≠ j := fun h ↦ hj (h ▸ i.2); simp [hne]
  measurable_toFun := measurable_of_finite _
  measurable_invFun := measurable_of_finite _

private def spmSpace {P : SecureIndexCodingProblem n m} (c : SecureIndexCode P) :
    Option (Fin n) → Type
  | none => Fin c.M
  | some i => Fin (c.t i) → Bool

private instance instFintypeSpmSpace {P : SecureIndexCodingProblem n m}
    (c : SecureIndexCode P) (k : Option (Fin n)) : Fintype (spmSpace c k) := by
  cases k with
  | none => exact inferInstanceAs (Fintype (Fin c.M))
  | some i => exact inferInstanceAs (Fintype (Fin (c.t i) → Bool))

private instance instMeasurableSpaceSpmSpace {P : SecureIndexCodingProblem n m}
    (c : SecureIndexCode P) (k : Option (Fin n)) : MeasurableSpace (spmSpace c k) := by
  cases k with
  | none => exact inferInstanceAs (MeasurableSpace (Fin c.M))
  | some i => exact inferInstanceAs (MeasurableSpace (Fin (c.t i) → Bool))

private instance instMeasurableSingletonClassSpmSpace {P : SecureIndexCodingProblem n m}
    (c : SecureIndexCode P) (k : Option (Fin n)) : MeasurableSingletonClass (spmSpace c k) := by
  cases k with
  | none => exact inferInstanceAs (MeasurableSingletonClass (Fin c.M))
  | some i => exact inferInstanceAs (MeasurableSingletonClass (Fin (c.t i) → Bool))

private def spmRV {P : SecureIndexCodingProblem n m} (c : SecureIndexCode P) :
    ∀ k : Option (Fin n), MsgSpace c.t → spmSpace c k
  | none => c.enc
  | some i => fun x ↦ x i

private def prodEncSubsetEquiv {P : SecureIndexCodingProblem n m} (c : SecureIndexCode P)
    (S : Finset (Fin n)) :
    (∀ k : ↥(insert (none : Option (Fin n)) (S.image some)), spmSpace c k.1) ≃ᵐ
      Fin c.M × (∀ i : S, Fin (c.t i) → Bool) where
  toFun z := (z ⟨none, Finset.mem_insert_self _ _⟩,
    fun i ↦ z ⟨some i.1, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ i.2)⟩)
  invFun p k := match hk : k.1 with
    | none => p.1
    | some i => p.2 ⟨i, by
        rcases Finset.mem_insert.mp (hk ▸ k.2) with h | h
        · exact absurd h (by simp)
        · obtain ⟨j, hj, hji⟩ := Finset.mem_image.mp h; exact Option.some.inj hji ▸ hj⟩
  left_inv z := by ext ⟨k, hk⟩; cases k <;> rfl
  right_inv p := by ext <;> rfl
  measurable_toFun := measurable_of_finite _
  measurable_invFun := measurable_of_finite _

private lemma condEntropyRVReal_enc_compl_mono {P : SecureIndexCodingProblem n m}
    (c : SecureIndexCode P) {S S' : Finset (Fin n)} (hSS' : S ⊆ S') :
    condEntropyRVReal c.enc (msgSubset c.t Sᶜ) (unifMsgMeasure c.t) ≤
      condEntropyRVReal c.enc (msgSubset c.t S'ᶜ) (unifMsgMeasure c.t) := by
  have hcomp : Finset.restrict₂ (π := fun i ↦ Fin (c.t i) → Bool)
      (Finset.compl_subset_compl.mpr hSS') ∘ msgSubset c.t Sᶜ = msgSubset c.t S'ᶜ := by
    funext x; ext i k; simp
  rw [← hcomp]
  exact condEntropyRVReal_le_comp_right (measurable_of_finite c.enc).aemeasurable
    (aemeasurable_msgSubset c.t Sᶜ) (measurable_of_finite _)

private lemma subsetEntropyRVReal_spmRV_eq_add {P : SecureIndexCodingProblem n m}
    (c : SecureIndexCode P) (S : Finset (Fin n)) :
    subsetEntropyRVReal (spmRV c) (unifMsgMeasure c.t) (insert none (Sᶜ.image some)) =
      (∑ j ∈ Sᶜ, (c.t j : ℝ)) * Real.log 2 +
        condEntropyRVReal c.enc (msgSubset c.t Sᶜ) (unifMsgMeasure c.t) := by
  rw [subsetEntropyRVReal_eq_shannonEntropyRVReal]
  have hcomp : (fun x ↦ (c.enc x, msgSubset c.t Sᶜ x)) = prodEncSubsetEquiv c Sᶜ ∘
      fun x ↦ (insert none (Sᶜ.image some)).restrict (fun k ↦ spmRV c k x) := by
    funext x; ext <;> simp [prodEncSubsetEquiv, spmRV]
  rw [← shannonEntropyRVReal_msgSubset c.t Sᶜ, ← shannonEntropyRVReal_prod_eq_right
    (measurable_of_finite c.enc).aemeasurable (aemeasurable_msgSubset c.t Sᶜ), hcomp]
  exact (shannonEntropyRVReal_comp_equiv (prodEncSubsetEquiv c Sᶜ)
    (measurable_of_finite _).aemeasurable).symm

private lemma condEntropyRVReal_enc_compl_submodular {P : SecureIndexCodingProblem n m}
    (c : SecureIndexCode P) (S S' : Finset (Fin n)) :
    condEntropyRVReal c.enc (msgSubset c.t (S ∩ S')ᶜ) (unifMsgMeasure c.t) +
        condEntropyRVReal c.enc (msgSubset c.t (S ∪ S')ᶜ) (unifMsgMeasure c.t) ≤
      condEntropyRVReal c.enc (msgSubset c.t Sᶜ) (unifMsgMeasure c.t) +
        condEntropyRVReal c.enc (msgSubset c.t S'ᶜ) (unifMsgMeasure c.t) := by
  have hpoly : IsPolymatroidRank (subsetEntropyRVReal (spmRV c) (unifMsgMeasure c.t)) :=
    isPolymatroidRank_subsetEntropyRVReal fun k ↦ (measurable_of_finite (spmRV c k)).aemeasurable
  have hsub := hpoly.submodular (insert none (Sᶜ.image some)) (insert none (S'ᶜ.image some))
  have hunion : insert (none : Option (Fin n)) (Sᶜ.image some) ∪ insert none (S'ᶜ.image some) =
      insert none ((S ∩ S')ᶜ.image some) := by ext k; cases k <;> simp
  have hinter : insert (none : Option (Fin n)) (Sᶜ.image some) ∩ insert none (S'ᶜ.image some) =
      insert none ((S ∪ S')ᶜ.image some) := by ext k; cases k <;> simp
  rw [hunion, hinter, subsetEntropyRVReal_spmRV_eq_add, subsetEntropyRVReal_spmRV_eq_add,
    subsetEntropyRVReal_spmRV_eq_add, subsetEntropyRVReal_spmRV_eq_add] at hsub
  have hsum : (∑ j ∈ (S ∩ S')ᶜ, (c.t j : ℝ)) + (∑ j ∈ (S ∪ S')ᶜ, (c.t j : ℝ)) =
      (∑ j ∈ Sᶜ, (c.t j : ℝ)) + (∑ j ∈ S'ᶜ, (c.t j : ℝ)) := by
    rw [Finset.compl_inter, Finset.compl_union, Finset.sum_union_inter]
  linarith [congrArg (· * Real.log 2) hsum]

private lemma condEntropyRVReal_enc_union_eq {P : SecureIndexCodingProblem n m}
    (c : SecureIndexCode P) (hc : IsValidSecureCode c) {i : Fin m}
    {W D : Finset (Fin n)} (hW : W ⊆ P.req i) (hdisj : Disjoint W D) (hside : P.side i ⊆ D) :
    condEntropyRVReal c.enc (msgSubset c.t D) (unifMsgMeasure c.t) -
        condEntropyRVReal c.enc (msgSubset c.t (W ∪ D)) (unifMsgMeasure c.t) =
      (∑ j ∈ W, (c.t j : ℝ)) * Real.log 2 := by
  let μ := unifMsgMeasure c.t
  have hY : AEMeasurable c.enc μ := (measurable_of_finite c.enc).aemeasurable
  have hW_ae : AEMeasurable (msgSubset c.t W) μ := aemeasurable_msgSubset c.t W
  have hD_ae : AEMeasurable (msgSubset c.t D) μ := aemeasurable_msgSubset c.t D
  have hcond_eq : condEntropyRVReal c.enc (fun x ↦ (msgSubset c.t W x, msgSubset c.t D x)) μ =
      condEntropyRVReal c.enc (msgSubset c.t (W ∪ D)) μ := by
    have hcomp : (fun x ↦ (msgSubset c.t W x, msgSubset c.t D x)) =
        unionMsgEquiv c.t hdisj ∘ msgSubset c.t (W ∪ D) := by
      funext x; ext ⟨k, hk⟩ r <;> simp [unionMsgEquiv]
    rw [hcomp, condEntropyRVReal_comp_equiv_right (unionMsgEquiv c.t hdisj) hY
      (aemeasurable_msgSubset c.t (W ∪ D))]
  have hswap : condEntropyRVReal (fun x ↦ (c.enc x, msgSubset c.t W x)) (msgSubset c.t D) μ =
      condEntropyRVReal (fun x ↦ (msgSubset c.t W x, c.enc x)) (msgSubset c.t D) μ := by
    change condEntropyRVReal (MeasurableEquiv.prodComm ∘
      fun x ↦ (msgSubset c.t W x, c.enc x)) _ _ = _
    exact condEntropyRVReal_comp_equiv_left MeasurableEquiv.prodComm (hW_ae.prodMk hY) hD_ae
  have hchain1 := condEntropyRVReal_prod_left hY hW_ae hD_ae
  have hchain2 := condEntropyRVReal_prod_left hW_ae hY hD_ae
  have hdec0 : condEntropyRVReal (msgSubset c.t W)
      (fun x ↦ (c.enc x, msgSubset c.t D x)) μ = 0 := by
    let hR : Fin c.M × (∀ k : D, Fin (c.t k) → Bool) →
        Fin c.M × (∀ k : P.side i, Fin (c.t k) → Bool) :=
      fun p ↦ (p.1, Finset.restrict₂ (π := fun k ↦ Fin (c.t k) → Bool) hside p.2)
    let fL : (∀ k : P.req i, Fin (c.t k) → Bool) → (∀ k : W, Fin (c.t k) → Bool) :=
      Finset.restrict₂ (π := fun k ↦ Fin (c.t k) → Bool) hW
    have hRcomp : hR ∘ (fun x ↦ (c.enc x, msgSubset c.t D x)) =
        fun x ↦ (c.enc x, msgSubset c.t (P.side i) x) := by funext x; ext <;> simp [hR]
    have hfcomp : fL ∘ msgSubset c.t (P.req i) = msgSubset c.t W := by funext x; ext; simp [fL]
    have hle1 := condEntropyRVReal_le_comp_right hW_ae (hY.prodMk hD_ae) (measurable_of_finite hR)
    rw [hRcomp] at hle1
    have hle2 := condEntropyRVReal_comp_left_le (aemeasurable_msgSubset c.t (P.req i))
      (measurable_of_finite (fun x ↦ (c.enc x, msgSubset c.t (P.side i) x))).aemeasurable
      (measurable_of_finite fL)
    rw [hfcomp, ((isValidSecureCode_iff c).mp hc).1 i] at hle2
    exact le_antisymm (hle1.trans hle2) (condEntropyRVReal_nonneg _ _ _)
  have hmsg := condEntropyRVReal_msgSubset_of_disjoint c.t hdisj
  linarith

private lemma condEntropyRVReal_enc_compl_diff_eq {P : SecureIndexCodingProblem n m}
    (c : SecureIndexCode P) (hc : IsValidSecureCode c) {i : Fin m}
    {W : Finset (Fin n)} (hW : W ⊆ P.req i) {B : Finset (Fin n)}
    (hB : B ⊆ (P.interf i ∪ P.req i) \ W) :
    condEntropyRVReal c.enc (msgSubset c.t (B ∪ W)ᶜ) (unifMsgMeasure c.t) -
        condEntropyRVReal c.enc (msgSubset c.t Bᶜ) (unifMsgMeasure c.t) =
      (∑ j ∈ W, (c.t j : ℝ)) * Real.log 2 := by
  have hdisjBW : Disjoint B W :=
    Finset.disjoint_right.mpr fun _ hx hb ↦ (Finset.mem_sdiff.mp (hB hb)).2 hx
  have hdisjW : Disjoint W (B ∪ W)ᶜ := Finset.disjoint_left.mpr fun _ hx hxc ↦
    (Finset.mem_compl.mp hxc) (Finset.mem_union_right B hx)
  have hunion : W ∪ (B ∪ W)ᶜ = Bᶜ := by
    ext x; simp only [Finset.mem_union, Finset.mem_compl, not_or]
    exact ⟨fun hx ↦ hx.elim (fun hw ↦ Finset.disjoint_right.mp hdisjBW hw) And.left,
      fun hnb ↦ by by_cases hxw : x ∈ W <;> [exact Or.inl hxw; exact Or.inr ⟨hnb, hxw⟩]⟩
  have hside : P.side i ⊆ (B ∪ W)ᶜ := by
    intro x hx; rw [Finset.mem_compl, Finset.mem_union, not_or]
    refine ⟨fun hb ↦ ?_, fun hw ↦ Finset.disjoint_left.mp (P.disjoint_req_side i) (hW hw) hx⟩
    have hb' := (Finset.mem_sdiff.mp (hB hb)).1
    rw [P.interf_union_req_eq_side_compl i, Finset.mem_compl] at hb'; exact hb' hx
  have heq := condEntropyRVReal_enc_union_eq c hc hW hdisjW hside
  rwa [hunion] at heq

private lemma condEntropyRVReal_enc_interf_eq_erase {P : SecureIndexCodingProblem n m}
    (c : SecureIndexCode P) (hc : IsValidSecureCode c) {i : Fin m} {j : Fin n}
    (hj : j ∈ P.prohib i) :
    condEntropyRVReal c.enc (msgSubset c.t (P.interf i)ᶜ) (unifMsgMeasure c.t) =
      condEntropyRVReal c.enc (msgSubset c.t ((P.interf i).erase j)ᶜ) (unifMsgMeasure c.t) := by
  let μ := unifMsgMeasure c.t
  have hY : AEMeasurable c.enc μ := (measurable_of_finite c.enc).aemeasurable
  have hJ : AEMeasurable (fun x : MsgSpace c.t ↦ x j) μ := (measurable_of_finite _).aemeasurable
  have hA : AEMeasurable (msgSubset c.t (P.side i)) μ := aemeasurable_msgSubset c.t (P.side i)
  have hAj : AEMeasurable (msgSubset c.t (insert j (P.side i))) μ :=
    aemeasurable_msgSubset c.t (insert j (P.side i))
  have hjI : j ∈ P.interf i := P.prohib_subset_interf_set i hj
  have hjA : j ∉ P.side i := ((P.mem_interf_iff i j).mp hjI).1
  have hjW : j ∉ P.req i := ((P.mem_interf_iff i j).mp hjI).2
  have hcomplB : P.req i ∪ P.side i = (P.interf i)ᶜ := by
    rw [P.interf_eq i, compl_compl, Finset.union_comm]
  have hcomplBj : P.req i ∪ insert j (P.side i) = ((P.interf i).erase j)ᶜ := by
    ext k; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_compl, Finset.mem_erase,
      P.mem_interf_iff, not_and, not_not]; tauto
  have h1 := condEntropyRVReal_enc_union_eq c hc (W := P.req i) (D := P.side i)
    Finset.Subset.rfl (P.disjoint_req_side i) Finset.Subset.rfl
  have h2 := condEntropyRVReal_enc_union_eq c hc (W := P.req i) (D := insert j (P.side i))
    Finset.Subset.rfl (Finset.disjoint_insert_right.mpr ⟨hjW, P.disjoint_req_side i⟩)
    (Finset.subset_insert j _)
  rw [hcomplB] at h1; rw [hcomplBj] at h2
  have hsec : condEntropyRVReal c.enc (msgSubset c.t (P.side i)) μ =
      condEntropyRVReal c.enc (msgSubset c.t (insert j (P.side i))) μ := by
    have hmi := ((isValidSecureCode_iff c).mp hc).2 i j hj
    rw [condMutualInfoRVReal_comm hJ hY hA, condMutualInfoRVReal_eq_cond_sub hY hJ hA] at hmi
    have hcomp : (fun x ↦ (x j, msgSubset c.t (P.side i) x)) =
        insertMsgEquiv c.t hjA ∘ msgSubset c.t (insert j (P.side i)) := by
      funext x; ext <;> simp [insertMsgEquiv]
    rw [hcomp, condEntropyRVReal_comp_equiv_right (insertMsgEquiv c.t hjA) hY hAj] at hmi
    linarith
  linarith

/-- Secure polymatroidal (S-PM) bound: for any valid secure index code `c`, `spmSetFun c` is
an S-PM function for the achieved code rate tuple `c.codeRate`. -/
theorem isSPMFunction_spmSetFun {P : SecureIndexCodingProblem n m} (c : SecureIndexCode P)
    (hc : IsValidSecureCode c) : IsSPMFunction P c.codeRate (spmSetFun c) := by
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt c.hM_pos) with hM1 | hM1
  · have hM : c.M = 1 := hM1.symm
    rw [isSPMFunction_iff]
    refine ⟨fun i W hW B hB ↦ ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [spmSetFun_apply, hM]
    · simp [spmSetFun_apply, hM]
    · simp [spmSetFun_apply, hM]
    · intro S S' _; simp [spmSetFun_apply, hM]
    · intro S S'; simp [spmSetFun_apply, hM]
    · intro i j _; simp [spmSetFun_apply, hM]
  · have hlog_pos : 0 < Real.log (c.M : ℝ) := Real.log_pos (by exact_mod_cast hM1)
    rw [isSPMFunction_iff]
    refine ⟨fun i W hW B hB ↦ ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have hdiff1 := condEntropyRVReal_enc_compl_diff_eq c hc hW hB
      have hdiff2 := condEntropyRVReal_enc_compl_diff_eq c hc hW (Finset.empty_subset _)
      have h0 : condEntropyRVReal c.enc (msgSubset c.t (∅ : Finset (Fin n))ᶜ)
          (unifMsgMeasure c.t) = 0 := by
        rw [Finset.compl_empty]; exact condEntropyRVReal_enc_univ_eq_zero c
      rw [Finset.empty_union, h0, sub_zero] at hdiff2
      have hrate : ∑ j ∈ W, c.codeRate j =
          ((∑ j ∈ W, (c.t j : ℝ)) * Real.log 2) / Real.log (c.M : ℝ) := by
        simp only [c.codeRate_apply, Finset.sum_div, Finset.sum_mul]
      rw [spmSetFun_apply, spmSetFun_apply, spmSetFun_apply, ← sub_div, hrate, hdiff1, hdiff2]
      exact ⟨rfl, rfl⟩
    · rw [spmSetFun_apply, Finset.compl_empty, condEntropyRVReal_enc_univ_eq_zero c, zero_div]
    · rw [spmSetFun_apply, Finset.compl_univ, div_le_one hlog_pos]
      exact (condEntropyRVReal_le_shannonEntropyRVReal (measurable_of_finite c.enc).aemeasurable
        (aemeasurable_msgSubset c.t ∅)).trans (shannonEntropyRVReal_enc_le c)
    · intro S S' hSS'; rw [spmSetFun_apply, spmSetFun_apply]
      exact div_le_div_of_nonneg_right (condEntropyRVReal_enc_compl_mono c hSS') hlog_pos.le
    · intro S S'; simp only [spmSetFun_apply]; rw [← add_div, ← add_div]
      exact div_le_div_of_nonneg_right (condEntropyRVReal_enc_compl_submodular c S S') hlog_pos.le
    · intro i j hj
      rw [spmSetFun_apply, spmSetFun_apply, condEntropyRVReal_enc_interf_eq_erase c hc hj]

/-- If rate tuple `R` is securely achievable for `P`, there exists an S-PM function for `P`
and `R`. -/
theorem exists_isSPMFunction_of_isAchievableRateTuple {P : SecureIndexCodingProblem n m}
    {R : Fin n → ℝ} (hR : IsAchievableRateTuple P R) :
    ∃ g : Finset (Fin n) → ℝ, IsSPMFunction P R g := by
  obtain ⟨c, hc, hrate⟩ := (isAchievableRateTuple_iff P R).mp hR
  rw [show R = c.codeRate from funext hrate]
  exact ⟨spmSetFun c, isSPMFunction_spmSetFun c hc⟩

end Proposition1

section GPartition

variable {n m : ℕ}

/-- Generating `g`-block `N(i, T) = {T ∪ B_i} ∪ {T ∪ B_i \ {j} : j ∈ P_i}` for party `i` and
`T ⊆ (P.interf i)ᶜ`. -/
def gBlock (P : SecureIndexCodingProblem n m) (i : Fin m) (T : Finset (Fin n)) :
    Finset (Finset (Fin n)) :=
  insert (T ∪ P.interf i) ((P.prohib i).image fun j ↦ (T ∪ P.interf i).erase j)
/-- Definitional unfolding of `gBlock`. -/
lemma gBlock_def (P : SecureIndexCodingProblem n m) (i : Fin m) (T : Finset (Fin n)) :
    gBlock P i T =
      insert (T ∪ P.interf i) ((P.prohib i).image fun j ↦ (T ∪ P.interf i).erase j) := by rfl
/-- Membership characterization for `gBlock P i T`. -/
@[simp] lemma mem_gBlock_iff (P : SecureIndexCodingProblem n m) (i : Fin m)
    (T S : Finset (Fin n)) :
    S ∈ gBlock P i T ↔
      S = T ∪ P.interf i ∨ ∃ j ∈ P.prohib i, S = (T ∪ P.interf i).erase j := by
  simp only [gBlock_def, Finset.mem_insert, Finset.mem_image]
  constructor
  · rintro (rfl | ⟨j, hj, rfl⟩) <;> [exact Or.inl rfl; exact Or.inr ⟨j, hj, rfl⟩]
  · rintro (rfl | ⟨j, hj, rfl⟩) <;> [exact Or.inl rfl; exact Or.inr ⟨j, hj, rfl⟩]

/-- Union of all generating `g`-blocks `N(i, T)` across parties with nonempty `P.prohib i` and
subsets `T ⊆ (P.interf i)ᶜ`. -/
def gCovered (P : SecureIndexCodingProblem n m) : Finset (Finset (Fin n)) :=
  (Finset.univ : Finset (Fin m)).biUnion fun i ↦
    if (P.prohib i).Nonempty then ((P.interf i)ᶜ.powerset).biUnion fun T ↦ gBlock P i T else ∅
/-- Definitional unfolding of `gCovered`. -/
lemma gCovered_def (P : SecureIndexCodingProblem n m) :
    gCovered P = (Finset.univ : Finset (Fin m)).biUnion fun i ↦
      if (P.prohib i).Nonempty then ((P.interf i)ᶜ.powerset).biUnion fun T ↦ gBlock P i T
      else ∅ := by rfl
/-- Membership characterization for `gCovered P`. -/
@[simp] lemma mem_gCovered_iff (P : SecureIndexCodingProblem n m) (S : Finset (Fin n)) :
    S ∈ gCovered P ↔ ∃ i : Fin m, ∃ T : Finset (Fin n),
      (P.prohib i).Nonempty ∧ T ⊆ (P.interf i)ᶜ ∧ S ∈ gBlock P i T := by
  rw [gCovered_def, Finset.mem_biUnion]
  constructor
  · rintro ⟨i, _, hi⟩
    split_ifs at hi with hP
    · obtain ⟨T, hT, hS⟩ := Finset.mem_biUnion.mp hi
      exact ⟨i, T, hP, Finset.mem_powerset.mp hT, hS⟩
    · exact False.elim (Finset.notMem_empty S hi)
  · rintro ⟨i, T, hP, hT, hS⟩; refine ⟨i, Finset.mem_univ i, ?_⟩
    split_ifs; exact Finset.mem_biUnion.mpr ⟨T, Finset.mem_powerset.mpr hT, hS⟩

/-- Remainder component `N_0` of the `g`-partition, containing all subsets outside every
generating `g`-block. -/
def gPartitionRemainder (P : SecureIndexCodingProblem n m) : Finset (Finset (Fin n)) :=
  Finset.univ \ gCovered P
/-- Definitional unfolding of `gPartitionRemainder`. -/
lemma gPartitionRemainder_def (P : SecureIndexCodingProblem n m) :
    gPartitionRemainder P = Finset.univ \ gCovered P := by rfl
/-- Membership characterization for `gPartitionRemainder P`. -/
@[simp] lemma mem_gPartitionRemainder_iff (P : SecureIndexCodingProblem n m)
    (S : Finset (Fin n)) : S ∈ gPartitionRemainder P ↔ S ∉ gCovered P := by
  simp [gPartitionRemainder_def]
/-- `gCovered P` and `gPartitionRemainder P` are disjoint. -/
lemma disjoint_gCovered_gPartitionRemainder (P : SecureIndexCodingProblem n m) :
    Disjoint (gCovered P) (gPartitionRemainder P) := by
  rw [gPartitionRemainder_def]; exact disjoint_sdiff_self_right
/-- `gCovered P` and `gPartitionRemainder P` partition all subsets of `Fin n`. -/
lemma gCovered_union_gPartitionRemainder (P : SecureIndexCodingProblem n m) :
    gCovered P ∪ gPartitionRemainder P = Finset.univ := by
  rw [gPartitionRemainder_def]; exact Finset.union_sdiff_of_subset (Finset.subset_univ _)

/-- Direct co-membership relation: `S₁` and `S₂` lie in a common generating `g`-block
`N(i, T)`. -/
def gBlockRel (P : SecureIndexCodingProblem n m) (S₁ S₂ : Finset (Fin n)) : Prop :=
  ∃ i : Fin m, ∃ T : Finset (Fin n),
    (P.prohib i).Nonempty ∧ T ⊆ (P.interf i)ᶜ ∧ S₁ ∈ gBlock P i T ∧ S₂ ∈ gBlock P i T
/-- Definitional unfolding of `gBlockRel`. -/
lemma gBlockRel_def (P : SecureIndexCodingProblem n m) (S₁ S₂ : Finset (Fin n)) :
    gBlockRel P S₁ S₂ = (∃ i : Fin m, ∃ T : Finset (Fin n),
      (P.prohib i).Nonempty ∧ T ⊆ (P.interf i)ᶜ ∧ S₁ ∈ gBlock P i T ∧ S₂ ∈ gBlock P i T) := by
  rfl
/-- Symmetry of `gBlockRel`. -/
lemma gBlockRel_symm {P : SecureIndexCodingProblem n m} {S₁ S₂ : Finset (Fin n)}
    (h : gBlockRel P S₁ S₂) : gBlockRel P S₂ S₁ := by
  obtain ⟨i, T, hP, hT, h₁, h₂⟩ := h; exact ⟨i, T, hP, hT, h₂, h₁⟩

/-- Equivalence relation of belonging to the same `g`-subset `N_k` (`k ∈ [γ - 1]`) in the
`g`-partition. -/
def gSubsetRel (P : SecureIndexCodingProblem n m) (S₁ S₂ : Finset (Fin n)) : Prop :=
  S₁ ∈ gCovered P ∧ S₂ ∈ gCovered P ∧ Relation.TransGen (gBlockRel P) S₁ S₂
/-- Definitional unfolding of `gSubsetRel`. -/
lemma gSubsetRel_def (P : SecureIndexCodingProblem n m) (S₁ S₂ : Finset (Fin n)) :
    gSubsetRel P S₁ S₂ =
      (S₁ ∈ gCovered P ∧ S₂ ∈ gCovered P ∧ Relation.TransGen (gBlockRel P) S₁ S₂) := by rfl
/-- Symmetry of `gSubsetRel`. -/
lemma gSubsetRel_symm {P : SecureIndexCodingProblem n m} {S₁ S₂ : Finset (Fin n)}
    (h : gSubsetRel P S₁ S₂) : gSubsetRel P S₂ S₁ := by
  obtain ⟨h₁, h₂, ht⟩ := h
  have hsymm : ∀ {A B}, Relation.TransGen (gBlockRel P) A B →
      Relation.TransGen (gBlockRel P) B A := fun htr ↦ by
    induction htr with
    | single hab => exact Relation.TransGen.single (gBlockRel_symm hab)
    | tail _ hbc ih => exact (Relation.TransGen.single (gBlockRel_symm hbc)).trans ih
  exact ⟨h₂, h₁, hsymm ht⟩
/-- Transitivity of `gSubsetRel`. -/
lemma gSubsetRel_trans {P : SecureIndexCodingProblem n m} {S₁ S₂ S₃ : Finset (Fin n)}
    (h₁₂ : gSubsetRel P S₁ S₂) (h₂₃ : gSubsetRel P S₂ S₃) : gSubsetRel P S₁ S₃ :=
  ⟨h₁₂.1, h₂₃.2.1, h₁₂.2.2.trans h₂₃.2.2⟩
/-- Reflexivity of `gSubsetRel` on subsets in `gCovered P`. -/
lemma gSubsetRel_refl_of_mem {P : SecureIndexCodingProblem n m} {S : Finset (Fin n)}
    (hS : S ∈ gCovered P) : gSubsetRel P S S := by
  obtain ⟨i, T, hP, hT, hmem⟩ := (mem_gCovered_iff P S).mp hS
  exact ⟨hS, hS, Relation.TransGen.single ⟨i, T, hP, hT, hmem, hmem⟩⟩

/-- Reflexive relation `S - S'` coinciding with `gSubsetRel` on `gCovered P` and reflexive on
all message subsets. -/
def gRel (P : SecureIndexCodingProblem n m) (S₁ S₂ : Finset (Fin n)) : Prop :=
  S₁ = S₂ ∨ gSubsetRel P S₁ S₂
/-- Definitional unfolding of `gRel`. -/
lemma gRel_def (P : SecureIndexCodingProblem n m) (S₁ S₂ : Finset (Fin n)) :
    gRel P S₁ S₂ = (S₁ = S₂ ∨ gSubsetRel P S₁ S₂) := by rfl
/-- Reflexivity of `gRel`. -/
@[simp] lemma gRel_refl (P : SecureIndexCodingProblem n m) (S : Finset (Fin n)) :
    gRel P S S := Or.inl rfl
/-- Symmetry of `gRel`. -/
lemma gRel_symm {P : SecureIndexCodingProblem n m} {S₁ S₂ : Finset (Fin n)}
    (h : gRel P S₁ S₂) : gRel P S₂ S₁ :=
  h.elim (fun heq ↦ Or.inl heq.symm) (fun hsub ↦ Or.inr (gSubsetRel_symm hsub))
/-- Transitivity of `gRel`. -/
lemma gRel_trans {P : SecureIndexCodingProblem n m} {S₁ S₂ S₃ : Finset (Fin n)}
    (h₁₂ : gRel P S₁ S₂) (h₂₃ : gRel P S₂ S₃) : gRel P S₁ S₃ := by
  rcases h₁₂ with rfl | h₁₂
  · exact h₂₃
  · rcases h₂₃ with rfl | h₂₃
    · exact Or.inr h₁₂
    · exact Or.inr (gSubsetRel_trans h₁₂ h₂₃)
/-- `gSubsetRel P S₁ S₂` implies `gRel P S₁ S₂`. -/
lemma gRel_of_gSubsetRel {P : SecureIndexCodingProblem n m} {S₁ S₂ : Finset (Fin n)}
    (h : gSubsetRel P S₁ S₂) : gRel P S₁ S₂ := Or.inr h
/-- On subsets in `gCovered P`, `gRel` and `gSubsetRel` coincide. -/
lemma gRel_iff_gSubsetRel_of_mem {P : SecureIndexCodingProblem n m} {S₁ S₂ : Finset (Fin n)}
    (h₁ : S₁ ∈ gCovered P) : gRel P S₁ S₂ ↔ gSubsetRel P S₁ S₂ :=
  ⟨fun h ↦ h.elim (fun heq ↦ heq ▸ gSubsetRel_refl_of_mem h₁) id, gRel_of_gSubsetRel⟩

/-- Collection `{N_1, ..., N_{γ - 1}}` of all `g`-subsets in the `g`-partition of `P`,
constructed canonically as the equivalence classes of `gSubsetRel P` on `gCovered P`. -/
noncomputable def gSubsets (P : SecureIndexCodingProblem n m) :
    Finset (Finset (Finset (Fin n))) :=
  by classical exact (gCovered P).image fun S ↦ (gCovered P).filter (gSubsetRel P S)
/-- Definitional unfolding of `gSubsets`. -/
lemma gSubsets_def (P : SecureIndexCodingProblem n m) :
    gSubsets P =
      by classical exact (gCovered P).image fun S ↦ (gCovered P).filter (gSubsetRel P S) := by rfl

/-- Uniqueness characterization of `gSubsets`: a collection `N` belongs to `gSubsets P` iff it
is the `gSubsetRel`-equivalence class of some `S ∈ gCovered P`. -/
theorem mem_gSubsets_iff_gSubsetRel (P : SecureIndexCodingProblem n m)
    (N : Finset (Finset (Fin n))) :
    N ∈ gSubsets P ↔
      ∃ S ∈ gCovered P, ∀ S' : Finset (Fin n), S' ∈ N ↔ gSubsetRel P S S' := by
  classical
  rw [gSubsets_def, Finset.mem_image]
  constructor
  · rintro ⟨S, hS, rfl⟩
    refine ⟨S, hS, fun S' ↦ ?_⟩
    simp only [Finset.mem_filter]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.2.1, h⟩⟩
  · rintro ⟨S, hS, hN⟩
    refine ⟨S, hS, Finset.ext fun S' ↦ ?_⟩
    rw [Finset.mem_filter, hN S']; exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.2.1, h⟩⟩

private lemma exists_gSubset_mem_of_mem_gCovered (P : SecureIndexCodingProblem n m)
    {S : Finset (Fin n)} (hS : S ∈ gCovered P) :
    ∃ N ∈ gSubsets P, ∀ T, T ∈ N ↔ gSubsetRel P S T :=
  ⟨by classical exact (gCovered P).filter (gSubsetRel P S),
    (mem_gSubsets_iff_gSubsetRel P _).mpr ⟨S, hS, by
      classical intro T; simp only [Finset.mem_filter]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.2.1, h⟩⟩⟩,
    by classical intro T; simp only [Finset.mem_filter]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.2.1, h⟩⟩⟩

/-- Every `g`-subset in `gSubsets P` is nonempty. -/
theorem gSubsets_elem_nonempty (P : SecureIndexCodingProblem n m) :
    ∀ N ∈ gSubsets P, N.Nonempty := by
  intro N hN
  obtain ⟨S, hS, hmem⟩ := (mem_gSubsets_iff_gSubsetRel P N).mp hN
  exact ⟨S, (hmem S).mpr (gSubsetRel_refl_of_mem hS)⟩

/-- Distinct `g`-subsets in `gSubsets P` are pairwise disjoint. -/
theorem gSubsets_pairwiseDisjoint (P : SecureIndexCodingProblem n m) :
    (gSubsets P : Set (Finset (Finset (Fin n)))).PairwiseDisjoint id := by
  intro N₁ hN₁ N₂ hN₂ hne
  obtain ⟨S₁, _, hmem₁⟩ := (mem_gSubsets_iff_gSubsetRel P N₁).mp hN₁
  obtain ⟨S₂, _, hmem₂⟩ := (mem_gSubsets_iff_gSubsetRel P N₂).mp hN₂
  rw [Function.onFun, Finset.disjoint_left]
  intro S hS₁ hS₂
  have hr₁ := (hmem₁ S).mp hS₁; have hr₂ := (hmem₂ S).mp hS₂
  apply hne; ext T; rw [hmem₁ T, hmem₂ T]
  exact ⟨fun hT ↦ gSubsetRel_trans hr₂ (gSubsetRel_trans (gSubsetRel_symm hr₁) hT),
    fun hT ↦ gSubsetRel_trans hr₁ (gSubsetRel_trans (gSubsetRel_symm hr₂) hT)⟩

/-- The union of all `g`-subsets in `gSubsets P` equals `gCovered P`. -/
theorem biUnion_gSubsets (P : SecureIndexCodingProblem n m) :
    (gSubsets P).biUnion id = gCovered P := by
  ext S'; rw [Finset.mem_biUnion]; constructor
  · rintro ⟨N, hN, hS'⟩
    obtain ⟨S, _, hmem⟩ := (mem_gSubsets_iff_gSubsetRel P N).mp hN
    exact ((hmem S').mp hS').2.1
  · intro hS'
    obtain ⟨N, hN, hmem⟩ := exists_gSubset_mem_of_mem_gCovered P hS'
    exact ⟨N, hN, (hmem S').mpr (gSubsetRel_refl_of_mem hS')⟩

/-- Two subsets satisfy `gSubsetRel P S₁ S₂` iff they belong to a common `g`-subset in
`gSubsets P`. -/
theorem gSubsetRel_iff_exists_mem_gSubsets (P : SecureIndexCodingProblem n m)
    (S₁ S₂ : Finset (Fin n)) :
    gSubsetRel P S₁ S₂ ↔ ∃ N ∈ gSubsets P, S₁ ∈ N ∧ S₂ ∈ N := by
  constructor
  · intro h
    obtain ⟨N, hN, hmem⟩ := exists_gSubset_mem_of_mem_gCovered P h.1
    exact ⟨N, hN, (hmem S₁).mpr (gSubsetRel_refl_of_mem h.1), (hmem S₂).mpr h⟩
  · rintro ⟨N, hN, h₁, h₂⟩
    obtain ⟨S, _, hmem⟩ := (mem_gSubsets_iff_gSubsetRel P N).mp hN
    exact gSubsetRel_trans (gSubsetRel_symm ((hmem S₁).mp h₁)) ((hmem S₂).mp h₂)

/-- Every valid generating `g`-block `gBlock P i T` is contained in a single `g`-subset in
`gSubsets P`. -/
theorem gBlock_subset_mem_gSubsets (P : SecureIndexCodingProblem n m) {i : Fin m}
    (hP : (P.prohib i).Nonempty) {T : Finset (Fin n)} (hT : T ⊆ (P.interf i)ᶜ) :
    ∃ N ∈ gSubsets P, gBlock P i T ⊆ N := by
  have hcov : T ∪ P.interf i ∈ gCovered P :=
    (mem_gCovered_iff P _).mpr ⟨i, T, hP, hT, (mem_gBlock_iff P i T _).mpr (Or.inl rfl)⟩
  obtain ⟨N, hN, hmem⟩ := exists_gSubset_mem_of_mem_gCovered P hcov
  refine ⟨N, hN, fun S hS ↦ ?_⟩
  exact (hmem S).mpr ⟨hcov, (mem_gCovered_iff P S).mpr ⟨i, T, hP, hT, hS⟩,
    Relation.TransGen.single ⟨i, T, hP, hT, (mem_gBlock_iff P i T _).mpr (Or.inl rfl), hS⟩⟩

/-- The remainder component `gPartitionRemainder P` is distinct from every `g`-subset in
`gSubsets P`. -/
theorem notMem_gSubsets_gPartitionRemainder (P : SecureIndexCodingProblem n m) :
    gPartitionRemainder P ∉ gSubsets P := by
  intro hmem
  obtain ⟨S, hS⟩ := gSubsets_elem_nonempty P _ hmem
  have hcov : S ∈ gCovered P := by
    rw [← biUnion_gSubsets P, Finset.mem_biUnion]; exact ⟨gPartitionRemainder P, hmem, hS⟩
  exact ((mem_gPartitionRemainder_iff P S).mp hS) hcov

/-- Full `g`-partition `{N_0, N_1, ..., N_{γ - 1}}` of `Finset (Fin n)`, uniting the remainder
component `gPartitionRemainder P` with `gSubsets P`. -/
noncomputable def gPartition (P : SecureIndexCodingProblem n m) :
    Finset (Finset (Finset (Fin n))) :=
  insert (gPartitionRemainder P) (gSubsets P)
/-- Definitional unfolding of `gPartition`. -/
lemma gPartition_def (P : SecureIndexCodingProblem n m) :
    gPartition P = insert (gPartitionRemainder P) (gSubsets P) := by rfl
/-- Cardinality `γ` of `gPartition P` equals `(gSubsets P).card + 1`. -/
theorem card_gPartition (P : SecureIndexCodingProblem n m) :
    (gPartition P).card = (gSubsets P).card + 1 := by
  rw [gPartition_def, Finset.card_insert_of_notMem (notMem_gSubsets_gPartitionRemainder P)]

/-- Distinct components in `gPartition P` are pairwise disjoint. -/
theorem gPartition_pairwiseDisjoint (P : SecureIndexCodingProblem n m) :
    (gPartition P : Set (Finset (Finset (Fin n)))).PairwiseDisjoint id := by
  intro N₁ hN₁ N₂ hN₂ hne
  rw [gPartition_def, Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hN₁ hN₂
  have hdisj_rem : ∀ N ∈ gSubsets P, Disjoint (gPartitionRemainder P) N := by
    intro N hN
    refine Finset.disjoint_of_subset_right ?_ (disjoint_gCovered_gPartitionRemainder P).symm
    intro S hS; rw [← biUnion_gSubsets P, Finset.mem_biUnion]; exact ⟨N, hN, hS⟩
  rcases hN₁ with rfl | hN₁ <;> rcases hN₂ with rfl | hN₂
  · exact absurd rfl hne
  · exact hdisj_rem N₂ hN₂
  · exact (hdisj_rem N₁ hN₁).symm
  · exact gSubsets_pairwiseDisjoint P hN₁ hN₂ hne

/-- The union of all components in `gPartition P` is the full power set of messages. -/
theorem biUnion_gPartition (P : SecureIndexCodingProblem n m) :
    (gPartition P).biUnion id = Finset.univ := by
  rw [gPartition_def, Finset.biUnion_insert, id_eq, biUnion_gSubsets, Finset.union_comm,
    gCovered_union_gPartitionRemainder]

end GPartition

section Lemma1

variable {n m : ℕ}

/-- Block invariance: any S-PM function `g` takes the same value on every member of a valid
generating `g`-block `gBlock P i T`. -/
theorem g_eq_on_gBlock {P : SecureIndexCodingProblem n m} {R : Fin n → ℝ}
    {g : Finset (Fin n) → ℝ} (hg : IsSPMFunction P R g) {i : Fin m}
    {T : Finset (Fin n)} (hT : T ⊆ (P.interf i)ᶜ)
    {S₁ S₂ : Finset (Fin n)} (h₁ : S₁ ∈ gBlock P i T) (h₂ : S₂ ∈ gBlock P i T) :
    g S₁ = g S₂ := by
  have hbase : ∀ S ∈ gBlock P i T, g S = g (T ∪ P.interf i) := by
    intro S hS
    rcases (mem_gBlock_iff P i T S).mp hS with rfl | ⟨j, hj, rfl⟩
    · rfl
    · have hjB : j ∈ P.interf i := P.prohib_subset_interf_set i hj
      have hjT : j ∉ T := fun h ↦ Finset.mem_compl.mp (hT h) hjB
      have hdisj : Disjoint T (P.interf i) := Finset.subset_compl_iff_disjoint_right.mp hT
      have herase : (T ∪ P.interf i).erase j = T ∪ (P.interf i).erase j := by
        rw [Finset.erase_union_distrib, Finset.erase_eq_of_notMem hjT]
      have hunion : (T ∪ (P.interf i).erase j) ∪ P.interf i = T ∪ P.interf i := by
        rw [Finset.union_assoc, Finset.union_eq_right.mpr (Finset.erase_subset j _)]
      have hinter : (T ∪ (P.interf i).erase j) ∩ P.interf i = (P.interf i).erase j := by
        rw [Finset.union_inter_distrib_right, Finset.disjoint_iff_inter_eq_empty.mp hdisj,
          Finset.empty_union, Finset.inter_eq_left.mpr (Finset.erase_subset j _)]
      have hsub := hg.submodular (T ∪ (P.interf i).erase j) (P.interf i)
      rw [hinter, hunion, ← herase, ← hg.security hj] at hsub
      exact le_antisymm (hg.mono (Finset.erase_subset j (T ∪ P.interf i))) (by linarith)
  exact (hbase S₁ h₁).trans (hbase S₂ h₂).symm

/-- Any S-PM function takes equal values on pairs related by `gBlockRel`. -/
lemma g_eq_of_gBlockRel {P : SecureIndexCodingProblem n m} {R : Fin n → ℝ}
    {g : Finset (Fin n) → ℝ} (hg : IsSPMFunction P R g) {S₁ S₂ : Finset (Fin n)}
    (h : gBlockRel P S₁ S₂) : g S₁ = g S₂ := by
  obtain ⟨_, _, _, hT, h₁, h₂⟩ := h; exact g_eq_on_gBlock hg hT h₁ h₂

/-- Invariance across `g`-subsets: any S-PM function takes equal values on any two subsets
related by `gSubsetRel P S₁ S₂`. -/
theorem g_eq_of_gSubsetRel {P : SecureIndexCodingProblem n m} {R : Fin n → ℝ}
    {g : Finset (Fin n) → ℝ} (hg : IsSPMFunction P R g) {S₁ S₂ : Finset (Fin n)}
    (h : gSubsetRel P S₁ S₂) : g S₁ = g S₂ := by
  have htr : Relation.TransGen (gBlockRel P) S₁ S₂ := h.2.2; clear h
  induction htr with
  | single hab => exact g_eq_of_gBlockRel hg hab
  | tail _ hbc ih => exact ih.trans (g_eq_of_gBlockRel hg hbc)

/-- Invariance across the reflexive `g`-relation: for any S-PM function `g` and any subsets
`S₁, S₂` with `gRel P S₁ S₂` (`S₁ - S₂`), we have `g S₁ = g S₂`. -/
theorem g_eq_of_gRel {P : SecureIndexCodingProblem n m} {R : Fin n → ℝ}
    {g : Finset (Fin n) → ℝ} (hg : IsSPMFunction P R g) {S₁ S₂ : Finset (Fin n)}
    (h : gRel P S₁ S₂) : g S₁ = g S₂ :=
  h.elim (congrArg g) (g_eq_of_gSubsetRel hg)

/-- Any S-PM function is constant on every `g`-subset `N ∈ gSubsets P`. -/
theorem g_eq_on_gSubsets {P : SecureIndexCodingProblem n m} {R : Fin n → ℝ}
    {g : Finset (Fin n) → ℝ} (hg : IsSPMFunction P R g) {N : Finset (Finset (Fin n))}
    (hN : N ∈ gSubsets P) {S₁ S₂ : Finset (Fin n)} (h₁ : S₁ ∈ N) (h₂ : S₂ ∈ N) :
    g S₁ = g S₂ :=
  g_eq_of_gSubsetRel hg ((gSubsetRel_iff_exists_mem_gSubsets P S₁ S₂).mpr ⟨N, hN, h₁, h₂⟩)

end Lemma1

end Papers.arxiv_2105_07211

end
