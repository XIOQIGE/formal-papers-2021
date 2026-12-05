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

public import PaperLib.InformationTheory.Entropy.Conditional
public import PaperLib.InformationTheory.Entropy.Polymatroid

/-!
# System Model, Secure Index Codes, and Symmetric Capacity (`arXiv:2105.07211v1`)

System model and problem setup (`main_results.tex`, Section II-A) under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `SecureIndexCodingProblem`, `interf`, `HasLegitReceiver`, `IsNonSecure`.
- `MsgSpace`, `unifMsgMeasure`, `msgSubset`, `shannonEntropyRVReal_msgSubset`,
  `condEntropyRVReal_msgSubset_of_disjoint`, `msgSubset_indepFun`.
- `SecureIndexCode`, `codeRate`, `IsValidSecureCode`, `shannonEntropyRVReal_enc_le`,
  `condEntropyRVReal_enc_univ_eq_zero`, `isValidSecureCode_iff_decoders`.
- `IsAchievableRateTuple`, `IsSymmAchievable`, `symmetricCapacity`, `IsFeasible`,
  `M_eq_one_of_t_eq_zero`, `two_le_M_of_valid`, `codeRate_le_one_of_req`,
  `isSymmAchievable_le_one_of_hasLegitReceiver`, `bddAbove_isSymmAchievable`,
  `isFeasible_iff_exists_pos`, `bddAbove_of_isFeasible`,
  `exists_pos_isSymmAchievable_of_isFeasible`, `pos_of_isFeasible`.

## Source correspondence

- `arXiv:2105.07211v1`, `main_results.tex`, Section II-A:
  - Equations `\label{con:model:rate}`–`\label{con:model:security}`: `SecureIndexCode.codeRate`,
    `shannonEntropyRVReal_msgSubset`, `condEntropyRVReal_msgSubset_of_disjoint`,
    `shannonEntropyRVReal_enc_le`, `condEntropyRVReal_enc_univ_eq_zero`, `IsValidSecureCode`,
    `isValidSecureCode_iff_decoders`.
  - Remark 1: `M_eq_one_of_t_eq_zero`,
    `isSymmAchievable_zero`, `two_le_M_of_valid` (with exact toy capacity and downward
    non-monotonicity of positive achievable symmetric rates proved in `SecurityLowerBound.lean`).
  - Symmetric secure capacity and feasibility: `IsAchievableRateTuple`,
    `IsSymmAchievable`, `symmetricCapacity`, `IsFeasible`, `isFeasible_iff_exists_pos`.

## Formalization Notes

- In Remark 1, concluding `2 ≤ M` from `t_i > 0` for
  some `i` requires `i` to be requested by at least one party (`∃ j, i ∈ P.req j`), since an
  unrequested message does not enter the decoding constraints. See `README.md#formalization-notes`
  and `Errata.lean`
  for a compiling counterexample.
-/

public section

namespace Papers.arxiv_2105_07211

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory InformationTheory

section ProblemSetup

/-- A multiple-groupcast weak-security index coding problem with `n` messages and `m` parties. -/
@[ext]
structure SecureIndexCodingProblem (n m : ℕ) where
  /-- Messages known as side information at party `i`. -/
  side : Fin m → Finset (Fin n)
  /-- Messages legitimately requested by party `i` (empty for an eavesdropper). -/
  req : Fin m → Finset (Fin n)
  /-- Messages that party `i` is prohibited from learning individually. -/
  prohib : Fin m → Finset (Fin n)
  /-- Every party's requested messages are disjoint from its side information. -/
  disjoint_req_side : ∀ i, Disjoint (req i) (side i)
  /-- Prohibited messages lie among interfering messages `(side i ∪ req i)ᶜ`. -/
  prohib_subset_interf : ∀ i, prohib i ⊆ (side i ∪ req i)ᶜ

variable {n m : ℕ}

namespace SecureIndexCodingProblem

/-- Set of interfering messages `(P.side i ∪ P.req i)ᶜ` at party `i`. -/
def interf (P : SecureIndexCodingProblem n m) (i : Fin m) : Finset (Fin n) :=
  (P.side i ∪ P.req i)ᶜ
/-- Definitional unfolding of `SecureIndexCodingProblem.interf`. -/
lemma interf_def (P : SecureIndexCodingProblem n m) :
    P.interf = fun i ↦ (P.side i ∪ P.req i)ᶜ := by rfl
/-- Pointwise definitional unfolding of `SecureIndexCodingProblem.interf`. -/
lemma interf_eq (P : SecureIndexCodingProblem n m) (i : Fin m) :
    P.interf i = (P.side i ∪ P.req i)ᶜ := by rfl
/-- Membership characterization for `P.interf i`. -/
@[simp] lemma mem_interf_iff (P : SecureIndexCodingProblem n m) (i : Fin m) (j : Fin n) :
    j ∈ P.interf i ↔ j ∉ P.side i ∧ j ∉ P.req i := by
  rw [interf_eq, Finset.mem_compl, Finset.mem_union, not_or]
/-- Interfering messages are disjoint from side information. -/
lemma disjoint_interf_side (P : SecureIndexCodingProblem n m) (i : Fin m) :
    Disjoint (P.interf i) (P.side i) :=
  Finset.disjoint_left.mpr fun _ hj ↦ ((P.mem_interf_iff i _).mp hj).1
/-- Interfering messages are disjoint from requested messages. -/
lemma disjoint_interf_req (P : SecureIndexCodingProblem n m) (i : Fin m) :
    Disjoint (P.interf i) (P.req i) :=
  Finset.disjoint_left.mpr fun _ hj ↦ ((P.mem_interf_iff i _).mp hj).2
/-- Prohibited messages at party `i` form a subset of `P.interf i`. -/
lemma prohib_subset_interf_set (P : SecureIndexCodingProblem n m) (i : Fin m) :
    P.prohib i ⊆ P.interf i := (P.prohib_subset_interf i).trans_eq (P.interf_eq i).symm
/-- Interfering and requested messages together equal the complement of side information. -/
lemma interf_union_req_eq_side_compl (P : SecureIndexCodingProblem n m) (i : Fin m) :
    P.interf i ∪ P.req i = (P.side i)ᶜ := by
  ext j; simp only [Finset.mem_union, mem_interf_iff, Finset.mem_compl]
  refine ⟨?_, fun hns ↦ by by_cases hr : j ∈ P.req i <;> tauto⟩
  rintro (⟨hns, _⟩ | hr) <;> [exact hns; exact Finset.disjoint_left.mp (P.disjoint_req_side i) hr]
/-- Party `i`'s side, requested, and interfering messages partition all messages. -/
lemma side_union_req_union_interf (P : SecureIndexCodingProblem n m) (i : Fin m) :
    P.side i ∪ P.req i ∪ P.interf i = Finset.univ := by rw [interf_eq, Finset.union_compl]
/-- Whether `P` has at least one legitimate receiver with a nonempty request set. -/
def HasLegitReceiver (P : SecureIndexCodingProblem n m) : Prop := ∃ i : Fin m, (P.req i).Nonempty
/-- Definitional unfolding of `HasLegitReceiver`. -/
lemma hasLegitReceiver_def (P : SecureIndexCodingProblem n m) :
    P.HasLegitReceiver = ∃ i : Fin m, (P.req i).Nonempty := by rfl
/-- Equivalence characterization of `HasLegitReceiver`. -/
@[simp] lemma hasLegitReceiver_iff (P : SecureIndexCodingProblem n m) :
    P.HasLegitReceiver ↔ ∃ i : Fin m, (P.req i).Nonempty := by rfl
/-- Whether `P` has no security constraints (`P.prohib i = ∅` for all `i`). -/
def IsNonSecure (P : SecureIndexCodingProblem n m) : Prop := ∀ i : Fin m, P.prohib i = ∅
/-- Definitional unfolding of `IsNonSecure`. -/
lemma isNonSecure_def (P : SecureIndexCodingProblem n m) :
    P.IsNonSecure = ∀ i : Fin m, P.prohib i = ∅ := by rfl
/-- Equivalence characterization of `IsNonSecure`. -/
@[simp] lemma isNonSecure_iff (P : SecureIndexCodingProblem n m) :
    P.IsNonSecure ↔ ∀ i : Fin m, P.prohib i = ∅ := by rfl

end SecureIndexCodingProblem
end ProblemSetup

section MessageModel

variable {n : ℕ}

/-- Space of binary message tuples `(x_i)_{i ∈ Fin n}` with `x_i ∈ {0, 1}^{t_i}`. -/
abbrev MsgSpace (t : Fin n → ℕ) : Type := ∀ i : Fin n, Fin (t i) → Bool
/-- Uniform probability measure on `MsgSpace t` modeling independent uniform binary messages. -/
noncomputable def unifMsgMeasure (t : Fin n → ℕ) : Measure (MsgSpace t) :=
  (PMF.uniformFintype (MsgSpace t)).toMeasure
/-- Definitional unfolding of `unifMsgMeasure`. -/
lemma unifMsgMeasure_def (t : Fin n → ℕ) :
    unifMsgMeasure t = (PMF.uniformFintype (MsgSpace t)).toMeasure := by rfl
/-- `unifMsgMeasure t` is a probability measure. -/
instance instIsProbabilityMeasureUnifMsgMeasure (t : Fin n → ℕ) :
    IsProbabilityMeasure (unifMsgMeasure t) := by rw [unifMsgMeasure_def]; infer_instance
/-- Every singleton in `MsgSpace t` has mass `(Fintype.card (MsgSpace t))⁻¹`. -/
@[simp] lemma unifMsgMeasure_singleton (t : Fin n → ℕ) (x : MsgSpace t) :
    unifMsgMeasure t {x} = (Fintype.card (MsgSpace t) : ℝ≥0∞)⁻¹ := by
  rw [unifMsgMeasure_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.uniformFintype_apply]
/-- Every singleton in `MsgSpace t` has strictly positive probability under `unifMsgMeasure t`. -/
lemma unifMsgMeasure_singleton_ne_zero (t : Fin n → ℕ) (x : MsgSpace t) :
    unifMsgMeasure t {x} ≠ 0 := by
  rw [unifMsgMeasure_singleton, ne_eq, ENNReal.inv_eq_zero]; exact ENNReal.natCast_ne_top _
/-- Projection of the message tuple onto coordinates in `S : Finset (Fin n)`. -/
def msgSubset (t : Fin n → ℕ) (S : Finset (Fin n)) :
    MsgSpace t → (∀ i : S, Fin (t i) → Bool) := S.restrict
/-- Definitional unfolding of `msgSubset`. -/
lemma msgSubset_def (t : Fin n → ℕ) (S : Finset (Fin n)) : msgSubset t S = S.restrict := by rfl
/-- Coordinate evaluation of `msgSubset`. -/
@[simp] lemma msgSubset_apply (t : Fin n → ℕ) (S : Finset (Fin n))
    (x : MsgSpace t) (i : S) : msgSubset t S x i = x i.1 := by rfl
/-- `msgSubset t S` is measurable. -/
lemma measurable_msgSubset (t : Fin n → ℕ) (S : Finset (Fin n)) : Measurable (msgSubset t S) := by
  rw [msgSubset_def]; exact measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1
/-- `msgSubset t S` is a.e.-measurable with respect to `unifMsgMeasure t`. -/
lemma aemeasurable_msgSubset (t : Fin n → ℕ) (S : Finset (Fin n)) :
    AEMeasurable (msgSubset t S) (unifMsgMeasure t) := (measurable_msgSubset t S).aemeasurable

private lemma measurableSet_of_finite {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (s : Set α) : MeasurableSet s := by
  classical
  rw [show s = ⋃ a ∈ s.toFinite.toFinset, ({a} : Set α) by ext a; simp]
  exact Finset.measurableSet_biUnion _ fun a _ ↦ measurableSet_singleton a

private lemma measurable_of_finite {α β : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [MeasurableSpace β] (f : α → β) : Measurable f :=
  fun s _ ↦ measurableSet_of_finite (f ⁻¹' s)

private lemma measure_eq_of_singleton_eq {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {μ ν : Measure α} (h : ∀ x : α, μ {x} = ν {x}) : μ = ν := by
  classical
  ext s _; rw [show s = ((s.toFinite.toFinset : Finset α) : Set α) by simp,
    ← sum_measure_singleton, ← sum_measure_singleton]
  exact Finset.sum_congr rfl fun x _ ↦ h x

private lemma uniformFintype_map_prod_equiv {α β γ : Type*}
    [Fintype α] [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α]
    [Fintype β] [Nonempty β] [MeasurableSpace β] [MeasurableSingletonClass β]
    [Fintype γ] [Nonempty γ] [MeasurableSpace γ] [MeasurableSingletonClass γ]
    (e : α ≃ β × γ) :
    (PMF.uniformFintype α).toMeasure.map e =
      (PMF.uniformFintype β).toMeasure.prod (PMF.uniformFintype γ).toMeasure := by
  refine measure_eq_of_singleton_eq fun ⟨b, c⟩ ↦ ?_
  rw [Measure.map_apply (measurable_of_finite e) (measurableSet_singleton (b, c)),
    show e ⁻¹' ({(b, c)} : Set (β × γ)) = {e.symm (b, c)} by ext a; simp [e.eq_symm_apply],
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), PMF.uniformFintype_apply,
    ← Set.singleton_prod_singleton, Measure.prod_prod,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton b), PMF.uniformFintype_apply,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton c), PMF.uniformFintype_apply,
    show Fintype.card α = Fintype.card β * Fintype.card γ by
      rw [Fintype.card_congr e, Fintype.card_prod],
    Nat.cast_mul, ENNReal.mul_inv (Or.inr (ENNReal.natCast_ne_top _))
      (Or.inl (ENNReal.natCast_ne_top _))]

private def splitMsgEquiv (t : Fin n → ℕ) (S : Finset (Fin n)) :
    MsgSpace t ≃ (∀ i : S, Fin (t i) → Bool) × (∀ i : ↥Sᶜ, Fin (t i) → Bool) where
  toFun x := (S.restrict x, Sᶜ.restrict x)
  invFun p i := if hi : i ∈ S then p.1 ⟨i, hi⟩ else p.2 ⟨i, Finset.mem_compl.mpr hi⟩
  left_inv x := by ext i k; by_cases hi : i ∈ S <;> simp [hi]
  right_inv p := by ext ⟨i, hi⟩ k <;> [simp [hi]; simp [Finset.mem_compl.mp hi]]

private lemma map_msgSubset_eq_uniform (t : Fin n → ℕ) (S : Finset (Fin n)) :
    (unifMsgMeasure t).map (msgSubset t S) =
      (PMF.uniformFintype (∀ i : S, Fin (t i) → Bool)).toMeasure := by
  have hprod := uniformFintype_map_prod_equiv (splitMsgEquiv t S)
  rw [← unifMsgMeasure_def] at hprod
  have hfst : (unifMsgMeasure t).map (msgSubset t S) =
      ((unifMsgMeasure t).map (splitMsgEquiv t S)).fst := by
    rw [Measure.fst, Measure.map_map measurable_fst (measurable_of_finite _)]; rfl
  rw [hfst, hprod, Measure.fst_prod]

/-- Shannon entropy of the coordinate subset `msgSubset t S` equals `(∑ i ∈ S, t i) * log 2`. -/
theorem shannonEntropyRVReal_msgSubset (t : Fin n → ℕ) (S : Finset (Fin n)) :
    shannonEntropyRVReal (msgSubset t S) (unifMsgMeasure t) =
      (∑ i ∈ S, (t i : ℝ)) * Real.log 2 := by
  have hcard : Fintype.card (∀ i : S, Fin (t i) → Bool) = 2 ^ (∑ i ∈ S, t i) := by
    rw [Fintype.card_pi]; simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
    rw [Finset.prod_pow_eq_pow_sum, Finset.sum_coe_sort S t]
  rw [shannonEntropyRVReal_def, map_msgSubset_eq_uniform, shannonEntropyReal_toMeasure,
    (pmfShannonEntropyReal_eq_log_card_iff _).mpr rfl, hcard]
  push_cast; rw [Real.log_pow, Nat.cast_sum]

/-- Disjoint message subsets are independent under `unifMsgMeasure t`. -/
theorem msgSubset_indepFun (t : Fin n → ℕ) {S S' : Finset (Fin n)} (hdisj : Disjoint S S') :
    msgSubset t S ⟂ᵢ[unifMsgMeasure t] msgSubset t S' := by
  have hprod := uniformFintype_map_prod_equiv (splitMsgEquiv t S)
  rw [← unifMsgMeasure_def] at hprod
  have hindepCompl : msgSubset t S ⟂ᵢ[unifMsgMeasure t] msgSubset t Sᶜ := by
    rw [indepFun_iff_map_prod_eq_prod_map_map (aemeasurable_msgSubset t S)
      (aemeasurable_msgSubset t Sᶜ)]
    have hmap : (unifMsgMeasure t).map (fun x ↦ (msgSubset t S x, msgSubset t Sᶜ x)) =
        (unifMsgMeasure t).map (splitMsgEquiv t S) := by rfl
    have hsnd : (unifMsgMeasure t).map (msgSubset t Sᶜ) =
        ((unifMsgMeasure t).map (splitMsgEquiv t S)).snd := by
      rw [Measure.snd, Measure.map_map measurable_snd (measurable_of_finite _)]; rfl
    rw [hmap, hprod, map_msgSubset_eq_uniform, hsnd, hprod, Measure.snd_prod]
  have hsub : S' ⊆ Sᶜ := Finset.subset_compl_iff_disjoint_left.mpr hdisj
  have hcomp : msgSubset t S' =
      Finset.restrict₂ (π := fun i ↦ Fin (t i) → Bool) hsub ∘ msgSubset t Sᶜ := by
    funext x i; simp
  rw [hcomp]; exact hindepCompl.comp measurable_id (measurable_of_finite _)

/-- Conditional entropy of `msgSubset t S` given a disjoint subset `msgSubset t S'` equals
`(∑ i ∈ S, t i) * log 2`. -/
theorem condEntropyRVReal_msgSubset_of_disjoint (t : Fin n → ℕ) {S S' : Finset (Fin n)}
    (hdisj : Disjoint S S') :
    condEntropyRVReal (msgSubset t S) (msgSubset t S') (unifMsgMeasure t) =
      (∑ i ∈ S, (t i : ℝ)) * Real.log 2 := by
  rw [(condEntropyRVReal_eq_shannonEntropyRVReal_iff (aemeasurable_msgSubset t S)
      (aemeasurable_msgSubset t S')).mpr (msgSubset_indepFun t hdisj),
    shannonEntropyRVReal_msgSubset]

private def singleMsgEquiv (t : Fin n → ℕ) (j : Fin n) :
    (∀ k : ({j} : Finset (Fin n)), Fin (t k) → Bool) ≃ᵐ (Fin (t j) → Bool) where
  toEquiv :=
    { toFun := fun f ↦ f ⟨j, Finset.mem_singleton_self j⟩
      invFun := fun v k ↦ (Finset.mem_singleton.mp k.2).symm ▸ v
      left_inv := fun f ↦ by ext ⟨k, hk⟩ r; obtain rfl := Finset.mem_singleton.mp hk; rfl
      right_inv := fun _ ↦ rfl }
  measurable_toFun := measurable_of_finite _
  measurable_invFun := measurable_of_finite _

/-- Shannon entropy of a single message coordinate `X_j` equals `(t j : ℝ) * log 2`. -/
lemma shannonEntropyRVReal_coord (t : Fin n → ℕ) (j : Fin n) :
    shannonEntropyRVReal (fun x : MsgSpace t ↦ x j) (unifMsgMeasure t) =
      (t j : ℝ) * Real.log 2 := by
  have heq : (fun x : MsgSpace t ↦ x j) = singleMsgEquiv t j ∘ msgSubset t {j} := by rfl
  rw [heq, shannonEntropyRVReal_comp_equiv (singleMsgEquiv t j) (aemeasurable_msgSubset t {j}),
    shannonEntropyRVReal_msgSubset, Finset.sum_singleton]

/-- Conditional entropy of a single message `X_j` given `msgSubset t S` when `j ∉ S`. -/
lemma condEntropyRVReal_coord_msgSubset (t : Fin n → ℕ) {S : Finset (Fin n)} {j : Fin n}
    (hj : j ∉ S) :
    condEntropyRVReal (fun x : MsgSpace t ↦ x j) (msgSubset t S) (unifMsgMeasure t) =
      (t j : ℝ) * Real.log 2 := by
  have heq : (fun x : MsgSpace t ↦ x j) = singleMsgEquiv t j ∘ msgSubset t {j} := by rfl
  rw [heq, condEntropyRVReal_comp_equiv_left (singleMsgEquiv t j)
      (aemeasurable_msgSubset t {j}) (aemeasurable_msgSubset t S),
    condEntropyRVReal_msgSubset_of_disjoint t (Finset.disjoint_singleton_left.mpr hj),
    Finset.sum_singleton]

end MessageModel

section CodeAndValidity

variable {n m : ℕ}

/-- A `(t, M)` deterministic surjective secure index code for `P`. -/
@[ext]
structure SecureIndexCode (P : SecureIndexCodingProblem n m) where
  /-- Binary lengths `(t_i)_{i ∈ Fin n}` of the `n` messages. -/
  t : Fin n → ℕ
  /-- Size `M` of the broadcast codeword alphabet. -/
  M : ℕ
  /-- The codeword alphabet is nonempty (`0 < M`). -/
  hM_pos : 0 < M
  /-- Deterministic surjective encoder mapping all messages to a codeword in `Fin M`. -/
  enc : MsgSpace t → Fin M
  /-- Surjectivity of the encoder (no unused dummy codewords). -/
  enc_surjective : Function.Surjective enc

namespace SecureIndexCode

/-- Normalized transmission rate `t_i / log_2 M = t_i * log 2 / log M` for message `i`. -/
noncomputable def codeRate {P : SecureIndexCodingProblem n m} (c : SecureIndexCode P)
    (i : Fin n) : ℝ :=
  (c.t i : ℝ) * Real.log 2 / Real.log (c.M : ℝ)
/-- Definitional unfolding of `SecureIndexCode.codeRate`. -/
lemma codeRate_def {P : SecureIndexCodingProblem n m} (c : SecureIndexCode P) :
    c.codeRate = fun i ↦ (c.t i : ℝ) * Real.log 2 / Real.log (c.M : ℝ) := by rfl
/-- Pointwise evaluation of `SecureIndexCode.codeRate`. -/
@[simp] lemma codeRate_apply {P : SecureIndexCodingProblem n m} (c : SecureIndexCode P)
    (i : Fin n) : c.codeRate i = (c.t i : ℝ) * Real.log 2 / Real.log (c.M : ℝ) := by rfl
/-- Code rate is always nonnegative. -/
lemma codeRate_nonneg {P : SecureIndexCodingProblem n m} (c : SecureIndexCode P) (i : Fin n) :
    0 ≤ c.codeRate i := by
  rw [codeRate_apply]
  exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num)))
    (Real.log_nonneg (Nat.one_le_cast.mpr c.hM_pos))
/-- When `M = 1`, the code rate vanishes. -/
lemma codeRate_eq_zero_of_M_eq_one {P : SecureIndexCodingProblem n m} (c : SecureIndexCode P)
    (hM : c.M = 1) (i : Fin n) : c.codeRate i = 0 := by simp [hM]
/-- When `t i = 0`, the code rate for message `i` vanishes. -/
lemma codeRate_eq_zero_of_t_eq_zero {P : SecureIndexCodingProblem n m} (c : SecureIndexCode P)
    {i : Fin n} (ht : c.t i = 0) : c.codeRate i = 0 := by simp [ht]

end SecureIndexCode

/-- Left data-processing inequality for conditional Shannon entropy: `H(f(U) | V) ≤ H(U | V)`. -/
lemma condEntropyRVReal_comp_left_le {Ω X Y Z : Type*} [MeasurableSpace Ω]
    [Fintype X] [Fintype Y] [Fintype Z] [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] [MeasurableSpace Z]
    [MeasurableSingletonClass Z] {U : Ω → X} {V : Ω → Y} {P : Measure Ω}
    [IsProbabilityMeasure P] (hU : AEMeasurable U P) (hV : AEMeasurable V P)
    {f : X → Z} (hf : Measurable f) :
    condEntropyRVReal (f ∘ U) V P ≤ condEntropyRVReal U V P := by
  have hfU : AEMeasurable (f ∘ U) P := hf.comp_aemeasurable hU
  have hswap : condEntropyRVReal (fun ω ↦ (U ω, (f ∘ U) ω)) V P =
      condEntropyRVReal (fun ω ↦ ((f ∘ U) ω, U ω)) V P := by
    change condEntropyRVReal (MeasurableEquiv.prodComm ∘ fun ω ↦ ((f ∘ U) ω, U ω)) V P = _
    exact condEntropyRVReal_comp_equiv_left MeasurableEquiv.prodComm (hfU.prodMk hU) hV
  have hle : condEntropyRVReal (f ∘ U) (fun ω ↦ (U ω, V ω)) P ≤ 0 := by
    have hcomm : condEntropyRVReal (f ∘ U) (fun ω ↦ (U ω, V ω)) P =
        condEntropyRVReal (f ∘ U) (fun ω ↦ (V ω, U ω)) P := by
      change condEntropyRVReal (f ∘ U) (MeasurableEquiv.prodComm ∘ fun ω ↦ (V ω, U ω)) P = _
      exact condEntropyRVReal_comp_equiv_right MeasurableEquiv.prodComm hfU (hV.prodMk hU)
    rw [hcomm]
    exact (condEntropyRVReal_prod_right_le hfU hV hU).trans_eq (condEntropyRVReal_comp_self hf hU)
  linarith [condEntropyRVReal_prod_left hfU hU hV, condEntropyRVReal_prod_left hU hfU hV,
    condEntropyRVReal_nonneg U (fun ω ↦ ((f ∘ U) ω, V ω)) P]

/-- Validity of a secure index code: zero-error decoding at every party and zero conditional
mutual information leakage for every prohibited message. -/
def IsValidSecureCode {P : SecureIndexCodingProblem n m} (c : SecureIndexCode P) : Prop :=
  (∀ i : Fin m, condEntropyRVReal (msgSubset c.t (P.req i))
    (fun x ↦ (c.enc x, msgSubset c.t (P.side i) x)) (unifMsgMeasure c.t) = 0) ∧
  (∀ i : Fin m, ∀ j ∈ P.prohib i,
    condMutualInfoRVReal (fun x ↦ x j) c.enc (msgSubset c.t (P.side i))
      (unifMsgMeasure c.t) = 0)
/-- Definitional unfolding of `IsValidSecureCode`. -/
lemma isValidSecureCode_def {P : SecureIndexCodingProblem n m} (c : SecureIndexCode P) :
    IsValidSecureCode c =
      ((∀ i : Fin m, condEntropyRVReal (msgSubset c.t (P.req i))
        (fun x ↦ (c.enc x, msgSubset c.t (P.side i) x)) (unifMsgMeasure c.t) = 0) ∧
      (∀ i : Fin m, ∀ j ∈ P.prohib i,
        condMutualInfoRVReal (fun x ↦ x j) c.enc (msgSubset c.t (P.side i))
          (unifMsgMeasure c.t) = 0)) := by rfl
/-- Equivalence characterization of `IsValidSecureCode`. -/
@[simp] lemma isValidSecureCode_iff {P : SecureIndexCodingProblem n m} (c : SecureIndexCode P) :
    IsValidSecureCode c ↔
      (∀ i : Fin m, condEntropyRVReal (msgSubset c.t (P.req i))
        (fun x ↦ (c.enc x, msgSubset c.t (P.side i) x)) (unifMsgMeasure c.t) = 0) ∧
      (∀ i : Fin m, ∀ j ∈ P.prohib i,
        condMutualInfoRVReal (fun x ↦ x j) c.enc (msgSubset c.t (P.side i))
          (unifMsgMeasure c.t) = 0) := by rfl

/-- Codeword entropy bound: `H(Y) ≤ log M`. -/
theorem shannonEntropyRVReal_enc_le {P : SecureIndexCodingProblem n m} (c : SecureIndexCode P) :
    shannonEntropyRVReal c.enc (unifMsgMeasure c.t) ≤ Real.log (c.M : ℝ) := by
  have henc : AEMeasurable c.enc (unifMsgMeasure c.t) := (measurable_of_finite c.enc).aemeasurable
  have : IsProbabilityMeasure ((unifMsgMeasure c.t).map c.enc) :=
    (Measure.isProbabilityMeasure_map_iff henc).mpr inferInstance
  rw [shannonEntropyRVReal_def]
  simpa [Fintype.card_fin] using shannonEntropyReal_le_log_card ((unifMsgMeasure c.t).map c.enc)

/-- Deterministic encoding condition: `H(Y | X_{[n]}) = 0`. -/
theorem condEntropyRVReal_enc_univ_eq_zero {P : SecureIndexCodingProblem n m}
    (c : SecureIndexCode P) :
    condEntropyRVReal c.enc (msgSubset c.t Finset.univ) (unifMsgMeasure c.t) = 0 := by
  let g : (∀ k : (Finset.univ : Finset (Fin n)), Fin (c.t k) → Bool) → Fin c.M :=
    fun y ↦ c.enc fun k ↦ y ⟨k, Finset.mem_univ k⟩
  have heq : c.enc = g ∘ msgSubset c.t Finset.univ := by rfl
  rw [heq]; exact condEntropyRVReal_comp_self (measurable_of_finite g)
    (aemeasurable_msgSubset c.t Finset.univ)

/-- Zero-conditional-entropy decoding at party `i` is equivalent to existence of a deterministic
decoder `ψ` recovering `X_{W_i}` from `(Y, X_{A_i})`. -/
theorem condEntropyRVReal_decoding_eq_zero_iff_decoder {P : SecureIndexCodingProblem n m}
    (c : SecureIndexCode P) (i : Fin m) :
    condEntropyRVReal (msgSubset c.t (P.req i))
        (fun x ↦ (c.enc x, msgSubset c.t (P.side i) x)) (unifMsgMeasure c.t) = 0 ↔
      ∃ ψ : Fin c.M × (∀ k : P.side i, Fin (c.t k) → Bool) →
          (∀ k : P.req i, Fin (c.t k) → Bool),
        ∀ x : MsgSpace c.t,
          ψ (c.enc x, msgSubset c.t (P.side i) x) = msgSubset c.t (P.req i) x := by
  let U := msgSubset c.t (P.req i)
  let V : MsgSpace c.t → Fin c.M × (∀ k : P.side i, Fin (c.t k) → Bool) :=
    fun x ↦ (c.enc x, msgSubset c.t (P.side i) x)
  have hU : AEMeasurable U (unifMsgMeasure c.t) := aemeasurable_msgSubset c.t (P.req i)
  have hV : AEMeasurable V (unifMsgMeasure c.t) := (measurable_of_finite V).aemeasurable
  constructor
  · intro hzero; rw [condEntropyRVReal_eq_zero_iff hU hV] at hzero
    have hfun : ∀ x₁ x₂ : MsgSpace c.t, V x₁ = V x₂ → U x₁ = U x₂ := fun x₁ x₂ hVeq ↦ by
      have hV_ne : (unifMsgMeasure c.t).map V {V x₁} ≠ 0 := by
        rw [Measure.map_apply (measurable_of_finite V) (measurableSet_singleton _)]
        exact fun h0 ↦ unifMsgMeasure_singleton_ne_zero c.t x₁
          (le_antisymm (h0 ▸ measure_mono (Set.singleton_subset_iff.mpr rfl)) bot_le)
      obtain ⟨u₀, hu₀⟩ := hzero (V x₁) hV_ne
      rw [Measure.map_apply (measurable_of_finite _) (measurableSet_singleton _),
        Measure.map_apply (measurable_of_finite V) (measurableSet_singleton _),
        show (fun x ↦ (U x, V x)) ⁻¹' {(u₀, V x₁)} = U ⁻¹' {u₀} ∩ V ⁻¹' {V x₁} by
          ext x; simp [Prod.ext_iff]] at hu₀
      have hdiff : unifMsgMeasure c.t (V ⁻¹' {V x₁} \ (U ⁻¹' {u₀} ∩ V ⁻¹' {V x₁})) = 0 := by
        rw [measure_sdiff Set.inter_subset_right (measurableSet_of_finite _).nullMeasurableSet
          (measure_ne_top _ _), hu₀, tsub_self]
      have hmem : ∀ x, V x = V x₁ → U x = u₀ := fun x hx ↦ by
        by_contra hne
        exact unifMsgMeasure_singleton_ne_zero c.t x (le_antisymm ((measure_mono fun z hz ↦ by
          rw [Set.mem_singleton_iff] at hz; subst hz; exact ⟨hx, fun h ↦ hne h.1⟩).trans_eq
            hdiff) bot_le)
      exact (hmem x₁ rfl).trans (hmem x₂ hVeq.symm).symm
    classical
    refine ⟨fun v ↦ if h : ∃ x, V x = v then U h.choose else fun _ _ ↦ false, fun x ↦ ?_⟩
    dsimp only; split_ifs with h <;> [exact hfun _ x h.choose_spec; exact absurd ⟨x, rfl⟩ h]
  · rintro ⟨ψ, hψ⟩; have hUeq : U = ψ ∘ V := funext fun x ↦ (hψ x).symm
    change condEntropyRVReal U V (unifMsgMeasure c.t) = 0
    rw [hUeq]; exact condEntropyRVReal_comp_self (measurable_of_finite ψ) hV

/-- Equivalence between `IsValidSecureCode c` and the deterministic-decoder formulation together
with the zero-leakage security conditions. -/
theorem isValidSecureCode_iff_decoders {P : SecureIndexCodingProblem n m}
    (c : SecureIndexCode P) :
    IsValidSecureCode c ↔
      (∀ i : Fin m, ∃ ψ : Fin c.M × (∀ k : P.side i, Fin (c.t k) → Bool) →
          (∀ k : P.req i, Fin (c.t k) → Bool),
        ∀ x : MsgSpace c.t,
          ψ (c.enc x, msgSubset c.t (P.side i) x) = msgSubset c.t (P.req i) x) ∧
      (∀ i : Fin m, ∀ j ∈ P.prohib i,
        condMutualInfoRVReal (fun x ↦ x j) c.enc (msgSubset c.t (P.side i))
          (unifMsgMeasure c.t) = 0) := by
  rw [isValidSecureCode_iff]
  exact and_congr (forall_congr' fun i ↦ condEntropyRVReal_decoding_eq_zero_iff_decoder c i)
    Iff.rfl

end CodeAndValidity

section CapacityAndRemark1

variable {n m : ℕ}

/-- A rate tuple `R : Fin n → ℝ` is securely achievable for `P`. -/
def IsAchievableRateTuple (P : SecureIndexCodingProblem n m) (R : Fin n → ℝ) : Prop :=
  ∃ c : SecureIndexCode P, IsValidSecureCode c ∧ ∀ i, R i = c.codeRate i
/-- Definitional unfolding of `IsAchievableRateTuple`. -/
lemma isAchievableRateTuple_def (P : SecureIndexCodingProblem n m) (R : Fin n → ℝ) :
    IsAchievableRateTuple P R =
      ∃ c : SecureIndexCode P, IsValidSecureCode c ∧ ∀ i, R i = c.codeRate i := by rfl
/-- Equivalence characterization of `IsAchievableRateTuple`. -/
@[simp] lemma isAchievableRateTuple_iff (P : SecureIndexCodingProblem n m) (R : Fin n → ℝ) :
    IsAchievableRateTuple P R ↔
      ∃ c : SecureIndexCode P, IsValidSecureCode c ∧ ∀ i, R i = c.codeRate i := by rfl
/-- A symmetric rate `R : ℝ` is securely achievable if `(R, ..., R)` is achievable. -/
def IsSymmAchievable (P : SecureIndexCodingProblem n m) (R : ℝ) : Prop :=
  IsAchievableRateTuple P (fun _ ↦ R)
/-- Definitional unfolding of `IsSymmAchievable`. -/
lemma isSymmAchievable_def (P : SecureIndexCodingProblem n m) (R : ℝ) :
    IsSymmAchievable P R = IsAchievableRateTuple P (fun _ ↦ R) := by rfl
/-- Equivalence characterization of `IsSymmAchievable`. -/
@[simp] lemma isSymmAchievable_iff (P : SecureIndexCodingProblem n m) (R : ℝ) :
    IsSymmAchievable P R ↔ IsAchievableRateTuple P (fun _ ↦ R) := by rfl
/-- Symmetric secure capacity `C(P) = sup { R | IsSymmAchievable P R }`. -/
noncomputable def symmetricCapacity (P : SecureIndexCodingProblem n m) : ℝ :=
  sSup { R : ℝ | IsSymmAchievable P R }
/-- Definitional unfolding of `symmetricCapacity`. -/
lemma symmetricCapacity_def (P : SecureIndexCodingProblem n m) :
    symmetricCapacity P = sSup { R : ℝ | IsSymmAchievable P R } := by rfl
/-- Feasibility of `P`: strictly positive symmetric secure capacity `0 < C(P)`. -/
def IsFeasible (P : SecureIndexCodingProblem n m) : Prop := 0 < symmetricCapacity P
/-- Definitional unfolding of `IsFeasible`. -/
lemma isFeasible_def (P : SecureIndexCodingProblem n m) :
    IsFeasible P = (0 < symmetricCapacity P) := by rfl
/-- Equivalence characterization of `IsFeasible`. -/
@[simp] lemma isFeasible_iff (P : SecureIndexCodingProblem n m) :
    IsFeasible P ↔ 0 < symmetricCapacity P := by rfl

/-- When `∀ i, c.t i = 0`, surjectivity of `c.enc` forces `c.M = 1`. -/
theorem M_eq_one_of_t_eq_zero {P : SecureIndexCodingProblem n m} (c : SecureIndexCode P)
    (ht : ∀ i, c.t i = 0) : c.M = 1 := by
  have hsubMsg : Subsingleton (MsgSpace c.t) := ⟨fun x y ↦ funext fun i ↦ funext fun k ↦
    False.elim (Nat.not_lt_zero k.1 (ht i ▸ k.2))⟩
  have hsubFin : Subsingleton (Fin c.M) := ⟨fun a b ↦ by
    obtain ⟨xa, rfl⟩ := c.enc_surjective a; obtain ⟨xb, rfl⟩ := c.enc_surjective b
    rw [Subsingleton.elim xa xb]⟩
  exact Nat.le_antisymm (Nat.le_of_not_lt fun h ↦
    absurd (Subsingleton.elim (⟨0, c.hM_pos⟩ : Fin c.M) ⟨1, h⟩) (by simp)) c.hM_pos

/-- Zero symmetric rate is always securely achievable via the trivial zero-length code. -/
theorem isSymmAchievable_zero (P : SecureIndexCodingProblem n m) : IsSymmAchievable P 0 := by
  let c : SecureIndexCode P :=
    { t := fun _ ↦ 0, M := 1, hM_pos := Nat.one_pos, enc := fun _ ↦ 0
      enc_surjective := fun _ ↦ ⟨fun _ k ↦ Fin.elim0 k, Subsingleton.elim _ _⟩ }
  refine ⟨c, ⟨fun i ↦ ?_, fun i j _ ↦ ?_⟩, fun i ↦ (c.codeRate_eq_zero_of_t_eq_zero rfl).symm⟩
  · have hconst : msgSubset c.t (P.req i) = fun _ _ r ↦ Fin.elim0 r := by
      funext _ _ r; exact Fin.elim0 r
    rw [hconst]; exact condEntropyRVReal_const_left _ (measurable_of_finite _).aemeasurable
  · have hconstU : (fun x : MsgSpace c.t ↦ x j) = fun _ r ↦ Fin.elim0 r := by
      funext _ r; exact Fin.elim0 r
    have hconstUV : (fun x : MsgSpace c.t ↦ (x j, c.enc x)) = fun _ ↦ (Fin.elim0, 0) := by
      funext _; exact Prod.ext (by funext r; exact Fin.elim0 r) rfl
    have hconstY : c.enc = fun _ ↦ (0 : Fin c.M) := rfl
    rw [condMutualInfoRVReal_def, hconstUV]
    rw [show condEntropyRVReal (fun x : MsgSpace c.t ↦ x j) (msgSubset c.t (P.side i))
        (unifMsgMeasure c.t) = 0 by
      rw [hconstU]; exact condEntropyRVReal_const_left _ (aemeasurable_msgSubset _ _)]
    rw [hconstY]
    simp [condEntropyRVReal_const_left _ (aemeasurable_msgSubset _ _)]

/-- Symmetric secure capacity is always nonnegative. -/
theorem symmetricCapacity_nonneg (P : SecureIndexCodingProblem n m) :
    0 ≤ symmetricCapacity P := by
  rw [symmetricCapacity_def]
  by_cases hbdd : BddAbove { R : ℝ | IsSymmAchievable P R }
  · exact le_csSup hbdd (isSymmAchievable_zero P)
  · rw [Real.sSup_of_not_bddAbove hbdd]

private lemma msg_entropy_le_log_M {P : SecureIndexCodingProblem n m} (c : SecureIndexCode P)
    (hc : IsValidSecureCode c) {i₀ : Fin n} {j : Fin m} (hi₀ : i₀ ∈ P.req j) :
    (c.t i₀ : ℝ) * Real.log 2 ≤ Real.log (c.M : ℝ) := by
  have hns := Finset.disjoint_left.mp (P.disjoint_req_side j) hi₀
  have heq : (c.t i₀ : ℝ) * Real.log 2 =
      condEntropyRVReal (fun x ↦ x i₀) (msgSubset c.t (P.side j)) (unifMsgMeasure c.t) :=
    (condEntropyRVReal_coord_msgSubset c.t hns).symm
  have hdec0 : condEntropyRVReal (fun x ↦ x i₀)
      (fun x ↦ (c.enc x, msgSubset c.t (P.side j) x)) (unifMsgMeasure c.t) = 0 := by
    let f : (∀ k : P.req j, Fin (c.t k) → Bool) → (Fin (c.t i₀) → Bool) := fun v ↦ v ⟨i₀, hi₀⟩
    have hle := condEntropyRVReal_comp_left_le (aemeasurable_msgSubset c.t (P.req j))
      (measurable_of_finite (fun x ↦ (c.enc x, msgSubset c.t (P.side j) x))).aemeasurable
      (measurable_of_finite f)
    exact le_antisymm (hle.trans_eq (((isValidSecureCode_iff c).mp hc).1 j))
      (condEntropyRVReal_nonneg _ _ _)
  have hU : AEMeasurable (fun x : MsgSpace c.t ↦ x i₀) (unifMsgMeasure c.t) :=
    (measurable_of_finite _).aemeasurable
  have hY : AEMeasurable c.enc (unifMsgMeasure c.t) := (measurable_of_finite c.enc).aemeasurable
  have hA : AEMeasurable (msgSubset c.t (P.side j)) (unifMsgMeasure c.t) :=
    aemeasurable_msgSubset c.t (P.side j)
  have hswap : condEntropyRVReal (fun x ↦ (c.enc x, x i₀)) (msgSubset c.t (P.side j))
      (unifMsgMeasure c.t) =
      condEntropyRVReal (fun x ↦ (x i₀, c.enc x)) (msgSubset c.t (P.side j))
        (unifMsgMeasure c.t) := by
    change condEntropyRVReal (MeasurableEquiv.prodComm ∘ fun x ↦ (x i₀, c.enc x)) _ _ = _
    exact condEntropyRVReal_comp_equiv_left MeasurableEquiv.prodComm (hU.prodMk hY) hA
  linarith [condEntropyRVReal_prod_left hY hU hA, condEntropyRVReal_prod_left hU hY hA,
    condEntropyRVReal_le_shannonEntropyRVReal hY hA, shannonEntropyRVReal_enc_le c,
    condEntropyRVReal_nonneg c.enc (fun x ↦ (x i₀, msgSubset c.t (P.side j) x))
      (unifMsgMeasure c.t)]

/-- If a valid code has at least one requested message of strictly positive length `0 < c.t i₀`,
then `2 ≤ c.M`. -/
theorem two_le_M_of_valid {P : SecureIndexCodingProblem n m} (c : SecureIndexCode P)
    (hc : IsValidSecureCode c) (hpos : ∃ i₀ j, i₀ ∈ P.req j ∧ 0 < c.t i₀) : 2 ≤ c.M := by
  obtain ⟨i₀, j, hi₀, ht⟩ := hpos
  have hpos_ent : 0 < (c.t i₀ : ℝ) * Real.log 2 :=
    mul_pos (Nat.cast_pos.mpr ht) (Real.log_pos (by norm_num))
  have h1lt : (1 : ℝ) < c.M := (Real.log_pos_iff (Nat.cast_nonneg c.M)).mp
    (lt_of_lt_of_le hpos_ent (msg_entropy_le_log_M c hc hi₀))
  have hnat : 1 < c.M := by exact_mod_cast h1lt
  omega

/-- Every requested message `i` in a valid secure index code has code rate at most `1`. -/
theorem codeRate_le_one_of_req {P : SecureIndexCodingProblem n m} (c : SecureIndexCode P)
    (hc : IsValidSecureCode c) {i : Fin n} (hreq : ∃ j, i ∈ P.req j) : c.codeRate i ≤ 1 := by
  obtain ⟨j, hj⟩ := hreq; rw [c.codeRate_apply]
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt c.hM_pos) with hM1 | hM1
  · simp [hM1.symm]
  · rw [div_le_one (Real.log_pos (by exact_mod_cast hM1))]; exact msg_entropy_le_log_M c hc hj

/-- If `P` has a legitimate receiver, any securely achievable symmetric rate satisfies `R ≤ 1`. -/
theorem isSymmAchievable_le_one_of_hasLegitReceiver (P : SecureIndexCodingProblem n m)
    (hleg : P.HasLegitReceiver) {R : ℝ} (hR : IsSymmAchievable P R) : R ≤ 1 := by
  obtain ⟨j, i, hi⟩ := hleg; obtain ⟨c, hc, hrate⟩ := hR
  rw [show R = c.codeRate i from hrate i]; exact codeRate_le_one_of_req c hc ⟨j, hi⟩

/-- If `P` has a legitimate receiver, the set of achievable symmetric rates is bounded above. -/
theorem bddAbove_isSymmAchievable (P : SecureIndexCodingProblem n m)
    (hleg : P.HasLegitReceiver) : BddAbove { R : ℝ | IsSymmAchievable P R } :=
  ⟨1, fun _ hR ↦ isSymmAchievable_le_one_of_hasLegitReceiver P hleg hR⟩

/-- If `P` has a legitimate receiver, `symmetricCapacity P ≤ 1`. -/
theorem symmetricCapacity_le_one_of_hasLegitReceiver (P : SecureIndexCodingProblem n m)
    (hleg : P.HasLegitReceiver) : symmetricCapacity P ≤ 1 := by
  rw [symmetricCapacity_def]
  exact csSup_le ⟨0, isSymmAchievable_zero P⟩ fun R hR ↦
    isSymmAchievable_le_one_of_hasLegitReceiver P hleg hR

/-- For any problem with a legitimate receiver, feasibility `0 < C(P)` holds if and only if
some strictly positive symmetric rate is securely achievable. -/
theorem isFeasible_iff_exists_pos (P : SecureIndexCodingProblem n m)
    (hleg : P.HasLegitReceiver) :
    IsFeasible P ↔ ∃ R : ℝ, 0 < R ∧ IsSymmAchievable P R := by
  rw [isFeasible_iff, symmetricCapacity_def,
    lt_csSup_iff (bddAbove_isSymmAchievable P hleg) ⟨0, isSymmAchievable_zero P⟩]
  exact exists_congr fun R ↦ and_comm

/-- If `P` is feasible (`0 < symmetricCapacity P`), achievable symmetric rates are bounded. -/
lemma bddAbove_of_isFeasible {P : SecureIndexCodingProblem n m} (hfeas : IsFeasible P) :
    BddAbove { R : ℝ | IsSymmAchievable P R } := by
  by_contra hnbdd
  rw [isFeasible_iff, symmetricCapacity_def, Real.sSup_of_not_bddAbove hnbdd] at hfeas
  exact lt_irrefl 0 hfeas

/-- Feasibility of `P` implies existence of a strictly positive securely achievable symmetric
rate. -/
lemma exists_pos_isSymmAchievable_of_isFeasible {P : SecureIndexCodingProblem n m}
    (hfeas : IsFeasible P) : ∃ R : ℝ, 0 < R ∧ IsSymmAchievable P R := by
  have hbdd := bddAbove_of_isFeasible hfeas
  rw [isFeasible_iff, symmetricCapacity_def, lt_csSup_iff hbdd ⟨0, isSymmAchievable_zero P⟩]
    at hfeas
  exact (exists_congr fun _ ↦ and_comm).mp hfeas

/-- Feasibility of `P` implies `0 < n`. -/
lemma pos_of_isFeasible {P : SecureIndexCodingProblem n m} (hfeas : IsFeasible P) : 0 < n := by
  by_contra hn0; have h0 : n = 0 := Nat.eq_zero_of_not_pos hn0; subst h0
  obtain ⟨b, hb⟩ := bddAbove_of_isFeasible hfeas
  have hz := isSymmAchievable_zero P; rw [isSymmAchievable_iff, isAchievableRateTuple_iff] at hz
  obtain ⟨c, hc, _⟩ := hz
  linarith [hb ((isSymmAchievable_iff P (b + 1)).mpr ((isAchievableRateTuple_iff P _).mpr
    ⟨c, hc, fun i ↦ Fin.elim0 i⟩))]

end CapacityAndRemark1

end Papers.arxiv_2105_07211

end

