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

public import Papers.arxiv_2105_07211.PolymatroidBound
public import Papers.arxiv_2105_07211.UniformCodes

/-!
# Information-Theoretic Security Lower Bound on Code Rate and Capacity (`arXiv:2105.07211v1`)

Decoding closure, enlarged side information sets, the information-theoretic security-chain lower
bound on positive achievable symmetric rates and symmetric secure capacity, exact symmetric
capacity `1 / 2` of the Figure 1 toy example, and downward non-monotonicity of positive achievable
symmetric rates (`main_results.tex`, Section II-A Remark 1 and Section IV Theorem 2) under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `decodingSet`, `enlargedSide`, `decodingClosureStep`, `decodingClosure`,
  `decodingClosure_subset_enlargedSide`, `notMem_decodingSet_of_prohib_of_pos_t`,
  `disjoint_decodingSet_prohib`.
- `condMutualInfoRVReal_prohib_enlargedSide_eq_zero`, `prefixSet`,
  `condMutualInfoRVReal_prefix_eq_zero`, `condEntropyRVReal_subset_enc_eq_full`,
  `M_le_two_pow_sub_mul_of_chain`.
- `codeRate_ge_inv_sub_of_security_chain`, `symmetricCapacity_ge_inv_sub_of_security_chain`,
  `codeRate_ge_inv_sub_of_decodingClosure_chain`,
  `symmetricCapacity_ge_inv_sub_of_decodingClosure_chain`.
- `toyExampleProblem_codeRate_ge_half`, `toyExampleProblem_symmetricCapacity_eq_half`,
  `toyExampleProblem_not_isSymmAchievable_of_pos_lt_half`, `not_forall_isSymmAchievable_of_lt`.

## Source correspondence

- `arXiv:2105.07211v1`, `main_results.tex`:
  - Section II-A, Figure 1 and Remark 1: `toyExampleProblem_symmetricCapacity_eq_half`,
    `toyExampleProblem_not_isSymmAchievable_of_pos_lt_half`, `not_forall_isSymmAchievable_of_lt`.
  - Section IV, Theorem 2:
    `decodingSet`, `enlargedSide`, `decodingClosure`,
    `condMutualInfoRVReal_prohib_enlargedSide_eq_zero`, `M_le_two_pow_sub_mul_of_chain`,
    `codeRate_ge_inv_sub_of_security_chain`, `symmetricCapacity_ge_inv_sub_of_security_chain`,
    `codeRate_ge_inv_sub_of_decodingClosure_chain`,
    `symmetricCapacity_ge_inv_sub_of_decodingClosure_chain`, `toyExampleProblem_codeRate_ge_half`.

## Formalization Notes

- In Theorem 2, the code-rate inequality `1 / (n - k) ≤ R` requires `0 < R` (since `R = 0` is
  trivially achievable via zero-length messages and `M = 1`, as noted in Remark 1); see
  `README.md#formalization-notes` and `Errata.lean`
  (`errataZeroRateProblem_zero_rate_counterexample`,
  `toyExampleProblem_zero_rate_counterexample`).
-/

public section

namespace Papers.arxiv_2105_07211

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory InformationTheory

private lemma measurable_of_finite {α β : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [MeasurableSpace β] (f : α → β) : Measurable f := fun s _ ↦ by
  classical
  rw [show f ⁻¹' s = ⋃ a ∈ (f ⁻¹' s).toFinite.toFinset, ({a} : Set α) by ext a; simp]
  exact Finset.measurableSet_biUnion _ fun a _ ↦ measurableSet_singleton a

private abbrev MsgSubSpace {n : ℕ} (t : Fin n → ℕ) (S : Finset (Fin n)) : Type :=
  ∀ k : S, Fin (t k) → Bool

private def msgCongr {n : ℕ} {t : Fin n → ℕ} {a b : Fin n} (h : a = b)
    (v : Fin (t a) → Bool) : Fin (t b) → Bool := h ▸ v

private lemma msgCongr_eq_of_eq {n : ℕ} {t : Fin n → ℕ} {a b : Fin n} {h₁ h₂ : a = b}
    (v : Fin (t a) → Bool) : msgCongr h₁ v = msgCongr h₂ v := rfl

private def subsetEquivPi {n : ℕ} (t : Fin n → ℕ) {S : Finset (Fin n)} {α : Type*} [Finite α]
    (e : α ≃ ↥S) : MsgSubSpace t S ≃ᵐ (∀ a : α, Fin (t (e a).1) → Bool) where
  toFun f a := f (e a)
  invFun g s := msgCongr (congrArg Subtype.val (e.apply_symm_apply s)) (g (e.symm s))
  left_inv f := by
    ext s r; dsimp only; have h1 := e.apply_symm_apply s
    have h2 : (e (e.symm s)).1 = s.1 := congrArg Subtype.val h1
    rw [msgCongr_eq_of_eq (h₂ := h2)]; generalize e.symm s = a at h1 h2; subst h1; rfl
  right_inv g := by
    ext a r; dsimp only; have h1 := e.symm_apply_apply a
    have h2 : (e (e.symm (e a))).1 = (e a).1 := congrArg (fun x ↦ (e x).1) h1
    rw [msgCongr_eq_of_eq (h₂ := h2)]; generalize e.symm (e a) = b at h1 h2; subst h1; rfl
  measurable_toFun := measurable_of_finite _; measurable_invFun := measurable_of_finite _

private def unionEquivProd {n : ℕ} (t : Fin n → ℕ) {S T : Finset (Fin n)} (hdisj : Disjoint S T) :
    MsgSubSpace t (S ∪ T) ≃ᵐ MsgSubSpace t S × MsgSubSpace t T where
  toFun f := (fun k ↦ f ⟨k.1, Finset.mem_union_left T k.2⟩,
    fun k ↦ f ⟨k.1, Finset.mem_union_right S k.2⟩)
  invFun p k := if hk : k.1 ∈ S then p.1 ⟨k.1, hk⟩
    else p.2 ⟨k.1, (Finset.mem_union.mp k.2).resolve_left hk⟩
  left_inv f := by ext ⟨k, hk⟩ r; by_cases hkS : k ∈ S <;> simp [hkS]
  right_inv p := by ext ⟨k, hk⟩ r <;> [simp [hk]; simp [Finset.disjoint_right.mp hdisj hk]]
  measurable_toFun := measurable_of_finite _; measurable_invFun := measurable_of_finite _

private lemma condEntropyRVReal_coord_le_subset {n : ℕ} (t : Fin n → ℕ) {S : Finset (Fin n)}
    {j : Fin n} (hj : j ∈ S) {Y : Type*} [Fintype Y] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] {V : MsgSpace t → Y} (hV : AEMeasurable V (unifMsgMeasure t)) :
    condEntropyRVReal (fun x ↦ x j) V (unifMsgMeasure t) ≤
      condEntropyRVReal (msgSubset t S) V (unifMsgMeasure t) := by
  let f : MsgSubSpace t S → (Fin (t j) → Bool) := fun v ↦ v ⟨j, hj⟩
  rw [show (fun x ↦ x j) = f ∘ msgSubset t S by funext x; simp [f]]
  exact condEntropyRVReal_comp_left_le (aemeasurable_msgSubset t S) hV (measurable_of_finite f)

private lemma condEntropyRVReal_eq_cond_pair_of_zero {Ω X Y Z : Type*} [MeasurableSpace Ω]
    [Fintype X] [Fintype Y] [Fintype Z] [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] [MeasurableSpace Z]
    [MeasurableSingletonClass Z] {U : Ω → X} {W : Ω → Y} {V : Ω → Z} {P : Measure Ω}
    [IsProbabilityMeasure P] (hU : AEMeasurable U P) (hW : AEMeasurable W P)
    (hV : AEMeasurable V P) (hW0 : condEntropyRVReal W V P = 0) :
    condEntropyRVReal U (fun ω ↦ (W ω, V ω)) P = condEntropyRVReal U V P := by
  have hswap : condEntropyRVReal (fun ω ↦ (W ω, U ω)) V P =
      condEntropyRVReal (fun ω ↦ (U ω, W ω)) V P := by
    change condEntropyRVReal (MeasurableEquiv.prodComm ∘ fun ω ↦ (U ω, W ω)) V P = _
    exact condEntropyRVReal_comp_equiv_left MeasurableEquiv.prodComm (hU.prodMk hW) hV
  linarith [condEntropyRVReal_prod_left hW hU hV, condEntropyRVReal_prod_left hU hW hV,
    condEntropyRVReal_prod_right_le hU hW hV, condEntropyRVReal_nonneg W (fun ω ↦ (U ω, V ω)) P]

variable {n m : ℕ}

/-- Operational decoding set `D_i`: messages outside `P.side i` whose conditional entropy given
`(Y, X_{A_i})` vanishes for every valid secure index code. -/
noncomputable def decodingSet (P : SecureIndexCodingProblem n m) (i : Fin m) :
    Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun j ↦ j ∉ P.side i ∧ ∀ (c : SecureIndexCode P),
    IsValidSecureCode c → condEntropyRVReal (fun x ↦ x j)
      (fun x ↦ (c.enc x, msgSubset c.t (P.side i) x)) (unifMsgMeasure c.t) = 0
/-- Definitional unfolding of `decodingSet`. -/
lemma decodingSet_def (P : SecureIndexCodingProblem n m) (i : Fin m) :
    decodingSet P i = (by
      classical
      exact Finset.univ.filter fun j ↦ j ∉ P.side i ∧ ∀ (c : SecureIndexCode P),
        IsValidSecureCode c → condEntropyRVReal (fun x ↦ x j)
          (fun x ↦ (c.enc x, msgSubset c.t (P.side i) x)) (unifMsgMeasure c.t) = 0) := by rfl
/-- Membership characterization for `decodingSet P i`. -/
@[simp] lemma mem_decodingSet_iff (P : SecureIndexCodingProblem n m) (i : Fin m) (j : Fin n) :
    j ∈ decodingSet P i ↔ j ∉ P.side i ∧ ∀ (c : SecureIndexCode P), IsValidSecureCode c →
      condEntropyRVReal (fun x ↦ x j)
        (fun x ↦ (c.enc x, msgSubset c.t (P.side i) x)) (unifMsgMeasure c.t) = 0 := by
  rw [decodingSet_def]; simp
/-- `decodingSet P i` is disjoint from party `i`'s side information `P.side i`. -/
lemma disjoint_decodingSet_side (P : SecureIndexCodingProblem n m) (i : Fin m) :
    Disjoint (decodingSet P i) (P.side i) :=
  Finset.disjoint_left.mpr fun j hj ↦ ((mem_decodingSet_iff P i j).mp hj).1
/-- Every message legitimately requested by party `i` belongs to `decodingSet P i`. -/
theorem req_subset_decodingSet (P : SecureIndexCodingProblem n m) (i : Fin m) :
    P.req i ⊆ decodingSet P i := fun j hj ↦ (mem_decodingSet_iff P i j).mpr
  ⟨Finset.disjoint_left.mp (P.disjoint_req_side i) hj, fun c hc ↦ le_antisymm
    ((condEntropyRVReal_coord_le_subset c.t hj
      (measurable_of_finite (fun x ↦ (c.enc x, msgSubset c.t (P.side i) x))).aemeasurable
      ).trans_eq (((isValidSecureCode_iff c).mp hc).1 i)) (condEntropyRVReal_nonneg _ _ _)⟩

/-- Enlarged side information set `\overline{A_i} = A_i ∪ D_i` after decoding. -/
noncomputable def enlargedSide (P : SecureIndexCodingProblem n m) (i : Fin m) :
    Finset (Fin n) := P.side i ∪ decodingSet P i
/-- Definitional unfolding of `enlargedSide`. -/
lemma enlargedSide_def (P : SecureIndexCodingProblem n m) (i : Fin m) :
    enlargedSide P i = P.side i ∪ decodingSet P i := by rfl
/-- Membership characterization for `enlargedSide P i`. -/
@[simp] lemma mem_enlargedSide_iff (P : SecureIndexCodingProblem n m) (i : Fin m) (j : Fin n) :
    j ∈ enlargedSide P i ↔ j ∈ P.side i ∨ j ∈ decodingSet P i := by
  rw [enlargedSide_def, Finset.mem_union]
/-- Party `i`'s original side information is contained in `enlargedSide P i`. -/
lemma side_subset_enlargedSide (P : SecureIndexCodingProblem n m) (i : Fin m) :
    P.side i ⊆ enlargedSide P i := by rw [enlargedSide_def]; exact Finset.subset_union_left
/-- `decodingSet P i` is contained in `enlargedSide P i`. -/
lemma decodingSet_subset_enlargedSide (P : SecureIndexCodingProblem n m) (i : Fin m) :
    decodingSet P i ⊆ enlargedSide P i := by
  rw [enlargedSide_def]; exact Finset.subset_union_right
/-- Every message requested by party `i` lies in `enlargedSide P i`. -/
theorem req_subset_enlargedSide (P : SecureIndexCodingProblem n m) (i : Fin m) :
    P.req i ⊆ enlargedSide P i :=
  (req_subset_decodingSet P i).trans (decodingSet_subset_enlargedSide P i)

/-- One combinatorial decoding-chain step: adjoin `P.req r` whenever `P.side r ⊆ S`. -/
def decodingClosureStep (P : SecureIndexCodingProblem n m) (S : Finset (Fin n)) :
    Finset (Fin n) := S ∪ (Finset.univ.filter fun r : Fin m ↦ P.side r ⊆ S).biUnion P.req
/-- Definitional unfolding of `decodingClosureStep`. -/
lemma decodingClosureStep_def (P : SecureIndexCodingProblem n m) (S : Finset (Fin n)) :
    decodingClosureStep P S =
      S ∪ (Finset.univ.filter fun r : Fin m ↦ P.side r ⊆ S).biUnion P.req := by rfl
/-- Membership characterization for `decodingClosureStep P S`. -/
@[simp] lemma mem_decodingClosureStep_iff (P : SecureIndexCodingProblem n m)
    (S : Finset (Fin n)) (j : Fin n) :
    j ∈ decodingClosureStep P S ↔ j ∈ S ∨ ∃ r : Fin m, P.side r ⊆ S ∧ j ∈ P.req r := by
  rw [decodingClosureStep_def, Finset.mem_union, Finset.mem_biUnion]; simp
/-- `S` is contained in `decodingClosureStep P S`. -/
lemma subset_decodingClosureStep (P : SecureIndexCodingProblem n m) (S : Finset (Fin n)) :
    S ⊆ decodingClosureStep P S := by
  rw [decodingClosureStep_def]; exact Finset.subset_union_left
/-- If `P.side r ⊆ S`, then `P.req r ⊆ decodingClosureStep P S`. -/
lemma req_subset_decodingClosureStep {P : SecureIndexCodingProblem n m} {S : Finset (Fin n)}
    {r : Fin m} (hr : P.side r ⊆ S) : P.req r ⊆ decodingClosureStep P S :=
  fun _ hj ↦ (mem_decodingClosureStep_iff P S _).mpr (Or.inr ⟨r, hr, hj⟩)

/-- Combinatorial decoding closure of `P.side i` via `n` steps of `decodingClosureStep P`. -/
def decodingClosure (P : SecureIndexCodingProblem n m) (i : Fin m) : Finset (Fin n) :=
  (decodingClosureStep P)^[n] (P.side i)
/-- Definitional unfolding of `decodingClosure`. -/
lemma decodingClosure_def (P : SecureIndexCodingProblem n m) (i : Fin m) :
    decodingClosure P i = (decodingClosureStep P)^[n] (P.side i) := by rfl
/-- Party `i`'s original side information is contained in `decodingClosure P i`. -/
lemma side_subset_decodingClosure (P : SecureIndexCodingProblem n m) (i : Fin m) :
    P.side i ⊆ decodingClosure P i := by
  have hiter : ∀ k : ℕ, P.side i ⊆ (decodingClosureStep P)^[k] (P.side i) := fun k ↦ by
    induction k with
    | zero => exact Finset.Subset.rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply']; exact ih.trans (subset_decodingClosureStep P _)
  rw [decodingClosure_def]; exact hiter n

/-- `decodingClosure P i` is a fixed point of `decodingClosureStep P`. -/
theorem decodingClosureStep_decodingClosure (P : SecureIndexCodingProblem n m) (i : Fin m) :
    decodingClosureStep P (decodingClosure P i) = decodingClosure P i := by
  rw [decodingClosure_def]; set f := decodingClosureStep P; by_contra hne
  have hstep : ∀ k ≤ n, f^[k + 1] (P.side i) ≠ f^[k] (P.side i) := fun k _ heq ↦ hne (by
    have h := congrArg (f^[n - k]) heq
    rwa [← Function.iterate_add_apply, ← Function.iterate_add_apply, show n - k + (k + 1) =
      n + 1 by omega, show n - k + k = n by omega, Function.iterate_succ_apply'] at h)
  have hcard : ∀ k ≤ n + 1, k ≤ (f^[k] (P.side i)).card := fun k hk ↦ by
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      have hsub : f^[k] (P.side i) ⊆ f^[k + 1] (P.side i) := by
        rw [Function.iterate_succ_apply']; exact subset_decodingClosureStep P _
      exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih (by omega))
        (Finset.card_lt_card (ssubset_iff_subset_ne.mpr ⟨hsub, (hstep k (by omega)).symm⟩)))
  linarith [hcard (n + 1) le_rfl, show (f^[n + 1] (P.side i)).card ≤ n from by
    simpa [Fintype.card_fin] using Finset.card_le_univ (f^[n + 1] (P.side i))]

/-- If `P.side r ⊆ decodingClosure P i`, then `P.req r ⊆ decodingClosure P i`. -/
theorem req_subset_decodingClosure_of_side_subset {P : SecureIndexCodingProblem n m}
    {i r : Fin m} (hr : P.side r ⊆ decodingClosure P i) : P.req r ⊆ decodingClosure P i := by
  rw [← decodingClosureStep_decodingClosure P i]; exact req_subset_decodingClosureStep hr

private lemma condEntropyRVReal_msgSubset_eq_zero_of_forall {Y : Type*}
    [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (t : Fin n → ℕ) (V : MsgSpace t → Y) (D : Finset (Fin n))
    (hD : ∀ j ∈ D, condEntropyRVReal (fun x ↦ x j) V (unifMsgMeasure t) = 0) :
    condEntropyRVReal (msgSubset t D) V (unifMsgMeasure t) = 0 := by
  classical
  induction D using Finset.induction_on with
  | empty =>
    rw [show msgSubset t ∅ = fun _ r ↦ False.elim (Finset.notMem_empty _ r.2) by
      funext _ r; exact False.elim (Finset.notMem_empty _ r.2)]
    exact condEntropyRVReal_const_left _ (measurable_of_finite V).aemeasurable
  | @insert j D hj ih =>
    let e : MsgSubSpace t (insert j D) ≃ᵐ (Fin (t j) → Bool) × MsgSubSpace t D :=
      { toFun := fun f ↦ (f ⟨j, Finset.mem_insert_self j D⟩,
          fun k ↦ f ⟨k.1, Finset.mem_insert_of_mem k.2⟩)
        invFun := fun p k ↦ if hk : k.1 = j then msgCongr hk.symm p.1
          else p.2 ⟨k.1, (Finset.mem_insert.mp k.2).resolve_left hk⟩
        left_inv := fun f ↦ by
          ext ⟨k, hk⟩ r; dsimp only; split_ifs with h <;> [subst h; skip] <;> rfl
        right_inv := fun p ↦ by
          ext <;> [simp [msgCongr]; next k _ => simp [show k.1 ≠ j from fun h ↦ hj (h ▸ k.2)]]
        measurable_toFun := measurable_of_finite _, measurable_invFun := measurable_of_finite _ }
    have hV : AEMeasurable V (unifMsgMeasure t) := (measurable_of_finite V).aemeasurable
    have hXj : AEMeasurable (fun x : MsgSpace t ↦ x j) (unifMsgMeasure t) :=
      (measurable_of_finite _).aemeasurable
    have heq := condEntropyRVReal_comp_equiv_left e (aemeasurable_msgSubset t (insert j D)) hV
    rw [show e ∘ msgSubset t (insert j D) = fun x ↦ (x j, msgSubset t D x) by
      funext x; ext1 <;> [simp [e]; (funext k; simp [e])]] at heq
    have hD0 := ih fun k hk ↦ hD k (Finset.mem_insert_of_mem hk)
    linarith [hD j (Finset.mem_insert_self j D),
      condEntropyRVReal_prod_left hXj (aemeasurable_msgSubset t D) hV,
      condEntropyRVReal_eq_cond_pair_of_zero hXj (aemeasurable_msgSubset t D) hV hD0]

/-- All coordinates in `decodingSet P i` have zero conditional entropy given `(Y, X_{A_i})`. -/
theorem condEntropyRVReal_decodingSet_eq_zero {P : SecureIndexCodingProblem n m}
    (c : SecureIndexCode P) (hc : IsValidSecureCode c) (i : Fin m) :
    condEntropyRVReal (msgSubset c.t (decodingSet P i))
      (fun x ↦ (c.enc x, msgSubset c.t (P.side i) x)) (unifMsgMeasure c.t) = 0 :=
  condEntropyRVReal_msgSubset_eq_zero_of_forall c.t _ (decodingSet P i) fun j hj ↦
    ((mem_decodingSet_iff P i j).mp hj).2 c hc

/-- If `P.side r ⊆ enlargedSide P i`, then `P.req r ⊆ enlargedSide P i`. -/
theorem enlargedSide_closed_of_side_subset {P : SecureIndexCodingProblem n m} {i r : Fin m}
    (hr : P.side r ⊆ enlargedSide P i) : P.req r ⊆ enlargedSide P i := by
  intro j hj; by_cases hjs : j ∈ P.side i
  · exact (mem_enlargedSide_iff P i j).mpr (Or.inl hjs)
  · refine (mem_enlargedSide_iff P i j).mpr (Or.inr ((mem_decodingSet_iff P i j).mpr ⟨hjs, ?_⟩))
    intro c hc; let D := decodingSet P i; let μ := unifMsgMeasure c.t
    let V : MsgSpace c.t → Fin c.M × MsgSubSpace c.t (P.side i) :=
      fun x ↦ (c.enc x, msgSubset c.t (P.side i) x)
    let W : MsgSpace c.t → Fin c.M × MsgSubSpace c.t (P.side r) :=
      fun x ↦ (c.enc x, msgSubset c.t (P.side r) x)
    let g : MsgSubSpace c.t D × (Fin c.M × MsgSubSpace c.t (P.side i)) →
        Fin c.M × MsgSubSpace c.t (P.side r) :=
      fun p ↦ (p.2.1, fun k ↦ if hk : k.1 ∈ P.side i then p.2.2 ⟨k.1, hk⟩
        else p.1 ⟨k.1, ((mem_enlargedSide_iff P i k.1).mp (hr k.2)).resolve_left hk⟩)
    have hXj : AEMeasurable (fun x : MsgSpace c.t ↦ x j) μ :=
      (measurable_of_finite _).aemeasurable
    have hdp : condEntropyRVReal (fun x ↦ x j) (fun x ↦ (msgSubset c.t D x, V x)) μ ≤
        condEntropyRVReal (fun x ↦ x j) W μ := by
      rw [show W = g ∘ fun x ↦ (msgSubset c.t D x, V x) by
        funext x; ext1 <;> [rfl; (funext k; dsimp [g, V, W]; split_ifs <;> simp)]]
      exact condEntropyRVReal_le_comp_right hXj
        ((aemeasurable_msgSubset c.t D).prodMk (measurable_of_finite V).aemeasurable)
        (measurable_of_finite g)
    have hpair := condEntropyRVReal_eq_cond_pair_of_zero hXj (aemeasurable_msgSubset c.t D)
      (measurable_of_finite V).aemeasurable (condEntropyRVReal_decodingSet_eq_zero c hc i)
    linarith [condEntropyRVReal_coord_le_subset c.t hj (measurable_of_finite W).aemeasurable,
      condEntropyRVReal_nonneg (fun x ↦ x j) V μ, ((isValidSecureCode_iff c).mp hc).1 r]

/-- Combinatorial decoding closure `decodingClosure P i` is contained in `enlargedSide P i`. -/
theorem decodingClosure_subset_enlargedSide (P : SecureIndexCodingProblem n m) (i : Fin m) :
    decodingClosure P i ⊆ enlargedSide P i := by
  rw [decodingClosure_def]
  have hiter : ∀ k : ℕ, (decodingClosureStep P)^[k] (P.side i) ⊆ enlargedSide P i := fun k ↦ by
    induction k with
    | zero => exact side_subset_enlargedSide P i
    | succ k ih =>
      rw [Function.iterate_succ_apply']; intro j hj
      rcases (mem_decodingClosureStep_iff P _ j).mp hj with hjS | ⟨r, hr, hjr⟩
      · exact ih hjS
      · exact enlargedSide_closed_of_side_subset (hr.trans ih) hjr
  exact hiter n

/-- If `c` is a valid code with `0 < c.t j` and `j ∈ P.prohib i`, then `j ∉ decodingSet P i`. -/
theorem notMem_decodingSet_of_prohib_of_pos_t {P : SecureIndexCodingProblem n m}
    (c : SecureIndexCode P) (hc : IsValidSecureCode c) {i : Fin m} {j : Fin n}
    (hj : j ∈ P.prohib i) (ht : 0 < c.t j) : j ∉ decodingSet P i := fun hdec ↦ by
  have hdec0 := ((mem_decodingSet_iff P i j).mp hdec).2 c hc
  have hsec0 := ((isValidSecureCode_iff c).mp hc).2 i j hj
  have hsub := condMutualInfoRVReal_eq_cond_sub
    (measurable_of_finite (fun x : MsgSpace c.t ↦ x j)).aemeasurable
    (measurable_of_finite c.enc).aemeasurable (aemeasurable_msgSubset c.t (P.side i))
  have hfull := condEntropyRVReal_coord_msgSubset c.t ((mem_decodingSet_iff P i j).mp hdec).1
  linarith [mul_pos (Nat.cast_pos.mpr ht) (Real.log_pos (by norm_num : (1 : ℝ) < 2))]

/-- If `c` is a valid code with `0 < c.t j` and `j ∈ P.prohib i`, then `j ∉ enlargedSide P i`. -/
theorem notMem_enlargedSide_of_prohib_of_pos_t {P : SecureIndexCodingProblem n m}
    (c : SecureIndexCode P) (hc : IsValidSecureCode c) {i : Fin m} {j : Fin n}
    (hj : j ∈ P.prohib i) (ht : 0 < c.t j) : j ∉ enlargedSide P i := by
  rw [mem_enlargedSide_iff, not_or]
  exact ⟨fun hjs ↦ Finset.disjoint_left.mp (P.disjoint_interf_side i)
      (P.prohib_subset_interf_set i hj) hjs, notMem_decodingSet_of_prohib_of_pos_t c hc hj ht⟩

/-- Under feasibility `IsFeasible P`, `decodingSet P i` is disjoint from `P.prohib i`. -/
theorem disjoint_decodingSet_prohib {P : SecureIndexCodingProblem n m} (hfeas : IsFeasible P)
    (i : Fin m) : Disjoint (decodingSet P i) (P.prohib i) := by
  obtain ⟨R, hRpos, hR⟩ := exists_pos_isSymmAchievable_of_isFeasible hfeas
  rw [isSymmAchievable_iff, isAchievableRateTuple_iff] at hR; obtain ⟨c, hc, hrate⟩ := hR
  refine Finset.disjoint_right.mpr fun j hj ↦ notMem_decodingSet_of_prohib_of_pos_t c hc hj ?_
  by_contra ht0; have hRj := hrate j
  rw [c.codeRate_eq_zero_of_t_eq_zero (Nat.eq_zero_of_not_pos ht0)] at hRj; linarith

/-- Under feasibility `IsFeasible P`, `enlargedSide P i` is disjoint from `P.prohib i`. -/
theorem disjoint_enlargedSide_prohib {P : SecureIndexCodingProblem n m} (hfeas : IsFeasible P)
    (i : Fin m) : Disjoint (enlargedSide P i) (P.prohib i) := by
  rw [enlargedSide_def, Finset.disjoint_union_left]
  exact ⟨(P.disjoint_interf_side i).symm.mono_right (P.prohib_subset_interf_set i),
    disjoint_decodingSet_prohib hfeas i⟩

/-- For any valid code `c`, party `i`, and prohibited message `j ∈ P.prohib i`, conditional
mutual information `I(X_j; Y | X_{\overline{A_i}})` vanishes. -/
theorem condMutualInfoRVReal_prohib_enlargedSide_eq_zero {P : SecureIndexCodingProblem n m}
    (c : SecureIndexCode P) (hc : IsValidSecureCode c) {i : Fin m} {j : Fin n}
    (hj : j ∈ P.prohib i) :
    condMutualInfoRVReal (fun x ↦ x j) c.enc (msgSubset c.t (enlargedSide P i))
      (unifMsgMeasure c.t) = 0 := by
  rw [enlargedSide_def]
  let Xj := fun x : MsgSpace c.t ↦ x j; let Y := c.enc; let μ := unifMsgMeasure c.t
  let XA := msgSubset c.t (P.side i); let XD := msgSubset c.t (decodingSet P i)
  let XAbar := msgSubset c.t (P.side i ∪ decodingSet P i)
  have hXj : AEMeasurable Xj μ := (measurable_of_finite Xj).aemeasurable
  have hY : AEMeasurable Y μ := (measurable_of_finite Y).aemeasurable
  have hXA := aemeasurable_msgSubset c.t (P.side i)
  have hXD := aemeasurable_msgSubset c.t (decodingSet P i)
  have hXAbar := aemeasurable_msgSubset c.t (P.side i ∪ decodingSet P i)
  have hXD0 := condEntropyRVReal_decodingSet_eq_zero c hc i
  have hcmi1 : condMutualInfoRVReal Xj XD (fun x ↦ (Y x, XA x)) μ = 0 := by
    have hXD1 : condEntropyRVReal XD (fun x ↦ (Xj x, (Y x, XA x))) μ = 0 :=
      le_antisymm ((condEntropyRVReal_prod_right_le hXD hXj (hY.prodMk hXA)).trans_eq hXD0)
        (condEntropyRVReal_nonneg _ _ _)
    rw [condMutualInfoRVReal_comm hXj hXD (hY.prodMk hXA),
      condMutualInfoRVReal_eq_cond_sub hXD hXj (hY.prodMk hXA), hXD0, hXD1, sub_zero]
  rw [condMutualInfoRVReal_eq_cond_sub hXj hXD (hY.prodMk hXA)] at hcmi1
  have hsec := ((isValidSecureCode_iff c).mp hc).2 i j hj
  rw [condMutualInfoRVReal_eq_cond_sub hXj hY hXA] at hsec
  let eAD := unionEquivProd c.t (disjoint_decodingSet_side P i).symm
  let eAbar := eAD.trans MeasurableEquiv.prodComm
  have heqAbar : eAbar ∘ XAbar = fun x ↦ (XD x, XA x) := by
    funext x; ext1
    · change (eAD (msgSubset c.t (P.side i ∪ decodingSet P i) x)).2 = XD x; funext k
      dsimp [eAD, unionEquivProd, XD]; rw [msgSubset_apply, msgSubset_apply]
    · change (eAD (msgSubset c.t (P.side i ∪ decodingSet P i) x)).1 = XA x; funext k
      dsimp [eAD, unionEquivProd, XA]; rw [msgSubset_apply, msgSubset_apply]
  have hcond1 : condEntropyRVReal Xj XAbar μ = condEntropyRVReal Xj (fun x ↦ (XD x, XA x)) μ := by
    rw [← heqAbar]; exact (condEntropyRVReal_comp_equiv_right eAbar hXj hXAbar).symm
  let eYAbar : Fin c.M × MsgSubSpace c.t (P.side i ∪ decodingSet P i) ≃ᵐ
      MsgSubSpace c.t (decodingSet P i) × (Fin c.M × MsgSubSpace c.t (P.side i)) :=
    { toFun := fun p ↦ ((eAbar p.2).1, (p.1, (eAbar p.2).2))
      invFun := fun q ↦ (q.2.1, eAbar.symm (q.1, q.2.2))
      left_inv := fun ⟨_, _⟩ ↦ by dsimp; rw [eAbar.symm_apply_apply]
      right_inv := fun ⟨_, _, _⟩ ↦ by dsimp; rw [eAbar.apply_symm_apply]
      measurable_toFun := measurable_of_finite _, measurable_invFun := measurable_of_finite _ }
  have hcond2 : condEntropyRVReal Xj (fun x ↦ (Y x, XAbar x)) μ =
      condEntropyRVReal Xj (fun x ↦ (XD x, (Y x, XA x))) μ := by
    rw [← show eYAbar ∘ (fun x ↦ (Y x, XAbar x)) = fun x ↦ (XD x, (Y x, XA x)) by
      funext x; have h := congrFun heqAbar x; dsimp only [Function.comp_apply] at h
      change ((eAbar (XAbar x)).1, (Y x, (eAbar (XAbar x)).2)) = (XD x, (Y x, XA x)); rw [h]]
    exact (condEntropyRVReal_comp_equiv_right eYAbar hXj (hY.prodMk hXAbar)).symm
  linarith [condMutualInfoRVReal_nonneg hXj hXD hXA, condMutualInfoRVReal_nonneg hXj hY hXAbar,
    condMutualInfoRVReal_eq_cond_sub hXj hXD hXA, condMutualInfoRVReal_eq_cond_sub hXj hY hXAbar]

/-- Prefix message subset `{seq r | r < ℓ}` along a sequence `seq : Fin k → Fin n`. -/
def prefixSet {k : ℕ} (seq : Fin k → Fin n) (ℓ : Fin k) : Finset (Fin n) :=
  (Finset.univ.filter (· < ℓ)).image seq
/-- Definitional unfolding of `prefixSet`. -/
lemma prefixSet_def {k : ℕ} (seq : Fin k → Fin n) (ℓ : Fin k) :
    prefixSet seq ℓ = (Finset.univ.filter (· < ℓ)).image seq := by rfl
/-- Membership characterization for `prefixSet seq ℓ`. -/
@[simp] lemma mem_prefixSet_iff {k : ℕ} (seq : Fin k → Fin n) (ℓ : Fin k) (a : Fin n) :
    a ∈ prefixSet seq ℓ ↔ ∃ r : Fin k, r < ℓ ∧ seq r = a := by
  rw [prefixSet_def, Finset.mem_image]; simp

/-- Along a security chain, conditional mutual information `I(X_{seq ℓ}; Y | X_{prefixSet ℓ})`
vanishes for every `ℓ : Fin k`. -/
theorem condMutualInfoRVReal_prefix_eq_zero {P : SecureIndexCodingProblem n m}
    (c : SecureIndexCode P) (hc : IsValidSecureCode c) {k : ℕ} {seq : Fin k → Fin n}
    (hchain : ∀ ℓ : Fin k, ∃ j : Fin m, seq ℓ ∈ P.prohib j ∧
      ∀ r : Fin k, r < ℓ → seq r ∈ enlargedSide P j) (ℓ : Fin k) :
    condMutualInfoRVReal (fun x ↦ x (seq ℓ)) c.enc (msgSubset c.t (prefixSet seq ℓ))
      (unifMsgMeasure c.t) = 0 := by
  let μ := unifMsgMeasure c.t; have hP := aemeasurable_msgSubset c.t (prefixSet seq ℓ)
  have hX : AEMeasurable (fun x : MsgSpace c.t ↦ x (seq ℓ)) μ :=
    (measurable_of_finite _).aemeasurable
  have hY : AEMeasurable c.enc μ := (measurable_of_finite c.enc).aemeasurable
  rcases Nat.eq_zero_or_pos (c.t (seq ℓ)) with ht0 | htpos
  · rw [condMutualInfoRVReal_eq_cond_sub hX hY hP, show (fun x : MsgSpace c.t ↦ x (seq ℓ)) =
      fun _ r ↦ False.elim (Nat.not_lt_zero r.1 (ht0 ▸ r.2)) by
        funext _ r; exact False.elim (Nat.not_lt_zero r.1 (ht0 ▸ r.2)),
      condEntropyRVReal_const_left _ hP, condEntropyRVReal_const_left _ (hY.prodMk hP), sub_zero]
  · obtain ⟨j, hjproh, hjpre⟩ := hchain ℓ
    have hnotmem := notMem_enlargedSide_of_prohib_of_pos_t c hc hjproh htpos
    have hsub : prefixSet seq ℓ ⊆ enlargedSide P j := fun a ha ↦ by
      obtain ⟨r, hrlt, rfl⟩ := (mem_prefixSet_iff seq ℓ a).mp ha; exact hjpre r hrlt
    have hcmi := condMutualInfoRVReal_prohib_enlargedSide_eq_zero c hc hjproh
    rw [condMutualInfoRVReal_eq_cond_sub hX hY (aemeasurable_msgSubset c.t (enlargedSide P j))]
      at hcmi
    let hmap : Fin c.M × MsgSubSpace c.t (enlargedSide P j) →
        Fin c.M × MsgSubSpace c.t (prefixSet seq ℓ) :=
      Prod.map id (Finset.restrict₂ (π := fun s ↦ Fin (c.t s) → Bool) hsub)
    have hdp := condEntropyRVReal_le_comp_right hX
      (hY.prodMk (aemeasurable_msgSubset c.t (enlargedSide P j))) (measurable_of_finite hmap)
    rw [show hmap ∘ (fun x ↦ (c.enc x, msgSubset c.t (enlargedSide P j) x)) =
      fun x ↦ (c.enc x, msgSubset c.t (prefixSet seq ℓ) x) by
        funext x; ext1 <;> [rfl; (funext s; simp [hmap])]] at hdp
    have hnn := condMutualInfoRVReal_nonneg hX hY hP
    rw [condMutualInfoRVReal_eq_cond_sub hX hY hP] at hnn ⊢
    linarith [condEntropyRVReal_coord_msgSubset c.t hnotmem,
      condEntropyRVReal_coord_msgSubset c.t (fun h ↦ hnotmem (hsub h))]

private lemma condEntropyRVReal_pi_fin {Ω Y : Type*} [MeasurableSpace Ω] [Fintype Y]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] {P : Measure Ω} [IsProbabilityMeasure P]
    {V : Ω → Y} (hV : AEMeasurable V P) {k : ℕ} {α : Fin k → Type*}
    [∀ ℓ, Fintype (α ℓ)] [∀ ℓ, MeasurableSpace (α ℓ)] [∀ ℓ, MeasurableSingletonClass (α ℓ)]
    {U : ∀ ℓ : Fin k, Ω → α ℓ} (hU : ∀ ℓ, AEMeasurable (U ℓ) P) :
    condEntropyRVReal (fun ω (ℓ : Fin k) ↦ U ℓ ω) V P = ∑ ℓ : Fin k,
      condEntropyRVReal (U ℓ)
        (fun ω ↦ (V ω, fun j : Fin ℓ.val ↦ U ⟨j.val, j.isLt.trans ℓ.isLt⟩ ω)) P := by
  induction k with
  | zero =>
    rw [Finset.univ_eq_empty, Finset.sum_empty,
      show (fun ω (ℓ : Fin 0) ↦ U ℓ ω) = fun _ ℓ ↦ Fin.elim0 ℓ by
        funext _ ℓ; exact Fin.elim0 ℓ]
    exact condEntropyRVReal_const_left _ hV
  | succ k ih =>
    let e : (∀ ℓ : Fin (k + 1), α ℓ) ≃ᵐ α (Fin.last k) × (∀ j : Fin k, α j.castSucc) :=
      ⟨(Fin.snocEquiv α).symm, measurable_of_finite _, measurable_of_finite _⟩
    have hU' : ∀ j : Fin k, AEMeasurable (fun ω ↦ U j.castSucc ω) P := fun j ↦ hU j.castSucc
    have heq := condEntropyRVReal_comp_equiv_left e (AEMeasurable.of_eval hU) hV
    rw [show e ∘ (fun ω (ℓ : Fin (k + 1)) ↦ U ℓ ω) =
      fun ω ↦ (U (Fin.last k) ω, fun j : Fin k ↦ U j.castSucc ω) by
        funext ω; ext1 <;> [rfl; (funext j; rfl)]] at heq
    rw [← heq, condEntropyRVReal_prod_left (hU (Fin.last k)) (AEMeasurable.of_eval hU') hV,
      ih hU', Fin.sum_univ_castSucc]
    refine congrArg₂ (· + ·) rfl ?_
    exact (condEntropyRVReal_comp_equiv_right (MeasurableEquiv.prodComm :
      (∀ j : Fin k, α j.castSucc) × Y ≃ᵐ
        Y × (∀ j : Fin (Fin.last k).val, α ⟨j.val, j.isLt.trans (Fin.last k).isLt⟩))
      (hU (Fin.last k)) ((AEMeasurable.of_eval hU').prodMk hV)).symm

/-- Summing conditional mutual information along a security chain yields `H(X_S | Y) = H(X_S)`
for `S = Finset.univ.image seq`. -/
theorem condEntropyRVReal_subset_enc_eq_full {P : SecureIndexCodingProblem n m}
    (c : SecureIndexCode P) (hc : IsValidSecureCode c) {k : ℕ} {seq : Fin k → Fin n}
    (hinj : Function.Injective seq)
    (hchain : ∀ ℓ : Fin k, ∃ j : Fin m, seq ℓ ∈ P.prohib j ∧
      ∀ r : Fin k, r < ℓ → seq r ∈ enlargedSide P j) :
    condEntropyRVReal (msgSubset c.t (Finset.univ.image seq)) c.enc (unifMsgMeasure c.t) =
      shannonEntropyRVReal (msgSubset c.t (Finset.univ.image seq)) (unifMsgMeasure c.t) := by
  let S := Finset.univ.image seq; let μ := unifMsgMeasure c.t
  let U : ∀ ℓ : Fin k, MsgSpace c.t → (Fin (c.t (seq ℓ)) → Bool) := fun ℓ x ↦ x (seq ℓ)
  have hU : ∀ ℓ, AEMeasurable (U ℓ) μ := fun ℓ ↦ (measurable_of_finite (U ℓ)).aemeasurable
  have hY : AEMeasurable c.enc μ := (measurable_of_finite c.enc).aemeasurable
  let eS : Fin k ≃ ↥S :=
    { toFun := fun ℓ ↦ ⟨seq ℓ, Finset.mem_image_of_mem seq (Finset.mem_univ ℓ)⟩
      invFun := fun s ↦ (Finset.mem_image.mp s.2).choose
      left_inv := fun ℓ ↦ hinj (Finset.mem_image.mp
        (Finset.mem_image_of_mem seq (Finset.mem_univ ℓ))).choose_spec.2
      right_inv := fun s ↦ Subtype.ext (Finset.mem_image.mp s.2).choose_spec.2 }
  let eMsg := subsetEquivPi c.t eS
  have hcompS : eMsg ∘ msgSubset c.t S = fun x ℓ ↦ U ℓ x := by
    funext x ℓ; simp [eMsg, subsetEquivPi, eS, U]
  rw [← shannonEntropyRVReal_comp_equiv eMsg (aemeasurable_msgSubset c.t S),
    ← condEntropyRVReal_comp_equiv_left eMsg (aemeasurable_msgSubset c.t S) hY, hcompS,
    shannonEntropyRVReal_pi_fin hU, condEntropyRVReal_pi_fin hY hU]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  let ePre : Fin ℓ.val ≃ ↥(prefixSet seq ℓ) :=
    { toFun := fun r ↦ ⟨seq ⟨r.1, r.2.trans ℓ.isLt⟩,
        (mem_prefixSet_iff seq ℓ _).mpr ⟨⟨r.1, r.2.trans ℓ.isLt⟩, r.2, rfl⟩⟩
      invFun := fun s ↦ ⟨((mem_prefixSet_iff seq ℓ s.1).mp s.2).choose.1,
        ((mem_prefixSet_iff seq ℓ s.1).mp s.2).choose_spec.1⟩
      left_inv := fun r ↦ by dsimp only; exact Fin.ext (congrArg (Fin.val : Fin k → ℕ)
        (hinj ((mem_prefixSet_iff seq ℓ _).mp ((mem_prefixSet_iff seq ℓ _).mpr
          ⟨⟨r.1, r.2.trans ℓ.isLt⟩, r.2, rfl⟩)).choose_spec.2))
      right_inv := fun s ↦ Subtype.ext ((mem_prefixSet_iff seq ℓ s.1).mp s.2).choose_spec.2 }
  let ePreMsg := subsetEquivPi c.t ePre
  have hcompPre : ePreMsg ∘ msgSubset c.t (prefixSet seq ℓ) =
      fun x (r : Fin ℓ.val) ↦ U ⟨r.1, r.2.trans ℓ.isLt⟩ x := by
    funext x r; simp [ePreMsg, subsetEquivPi, ePre, U]
  let eYPre := (MeasurableEquiv.refl (Fin c.M)).prodCongr ePreMsg
  have h1 := condEntropyRVReal_comp_equiv_right eYPre (hU ℓ)
    (hY.prodMk (aemeasurable_msgSubset c.t (prefixSet seq ℓ)))
  have h2 := condEntropyRVReal_comp_equiv_right ePreMsg (hU ℓ)
    (aemeasurable_msgSubset c.t (prefixSet seq ℓ))
  rw [show eYPre ∘ (fun x ↦ (c.enc x, msgSubset c.t (prefixSet seq ℓ) x)) = fun x ↦
    (c.enc x, fun r : Fin ℓ.val ↦ U ⟨r.1, r.2.trans ℓ.isLt⟩ x) by
      funext x; exact Prod.ext rfl (congrFun hcompPre x)] at h1
  rw [hcompPre] at h2
  have hcmi0 := condMutualInfoRVReal_prefix_eq_zero c hc hchain ℓ
  rw [condMutualInfoRVReal_eq_cond_sub (hU ℓ) hY (aemeasurable_msgSubset c.t (prefixSet seq ℓ))]
    at hcmi0
  rw [h1, h2]; linarith

/-- Pigeonhole cardinality bound from a security chain (`main_results.tex`, lines 1089–1101):
for any valid symmetric code `c` with `∀ i, c.t i = t`, `c.M ≤ 2 ^ ((n - k) * t)`. -/
theorem M_le_two_pow_sub_mul_of_chain {P : SecureIndexCodingProblem n m}
    (c : SecureIndexCode P) (hc : IsValidSecureCode c) {t : ℕ} (ht : ∀ i, c.t i = t)
    {k : ℕ} {seq : Fin k → Fin n} (hinj : Function.Injective seq)
    (hchain : ∀ ℓ : Fin k, ∃ j : Fin m, seq ℓ ∈ P.prohib j ∧
      ∀ r : Fin k, r < ℓ → seq r ∈ enlargedSide P j) : c.M ≤ 2 ^ ((n - k) * t) := by
  let S := Finset.univ.image seq; let XS := MsgSubSpace c.t S
  have hS_card : S.card = k := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have hXS_card : Fintype.card XS = 2 ^ (k * t) := by
    rw [Fintype.card_pi]; simp [ht, hS_card, ← pow_mul, mul_comm]
  have hMsg_card : Fintype.card (MsgSpace c.t) = 2 ^ (n * t) := by
    rw [Fintype.card_pi]; simp [ht, ← pow_mul, mul_comm]
  let f : MsgSpace c.t → XS × Fin c.M := fun x ↦ (msgSubset c.t S x, c.enc x)
  let p := (PMF.uniformFintype (MsgSpace c.t)).map f
  have hsurj : Function.Surjective f := by
    have hy_ne : ∀ y : Fin c.M, p.map Prod.snd y ≠ 0 := fun y ↦ by
      obtain ⟨x₀, hx₀⟩ := c.enc_surjective y
      rw [← (p.map Prod.snd).mem_support_iff, PMF.mem_support_map_iff]
      refine ⟨f x₀, ?_, hx₀⟩
      rw [PMF.mem_support_map_iff]; exact ⟨x₀, by simp [PMF.support_uniformFintype], rfl⟩
    have hcond_eq : condEntropyReal p.toMeasure = Real.log (Fintype.card XS) := by
      have hp_meas : p.toMeasure = (unifMsgMeasure c.t).map f := by
        rw [unifMsgMeasure_def, PMF.toMeasure_map _ _ (measurable_of_finite f)]
      rw [hp_meas, ← condEntropyRVReal_def, condEntropyRVReal_subset_enc_eq_full c hc hinj hchain,
        shannonEntropyRVReal_msgSubset, show (∑ i ∈ S, (c.t i : ℝ)) = (k : ℝ) * (t : ℝ) by
          simp [ht, hS_card], hXS_card]
      push_cast; rw [Real.log_pow, Nat.cast_mul]
    have hchain_ent := shannonEntropyReal_eq_snd_add_condEntropyReal p.toMeasure
    rw [shannonEntropyReal_toMeasure p, show p.toMeasure.snd = (p.map Prod.snd).toMeasure by
      rw [Measure.snd, PMF.toMeasure_map _ _ measurable_snd], shannonEntropyReal_toMeasure,
      hcond_eq, pmfShannonEntropyReal_grouping p Prod.snd] at hchain_ent
    have hprob : ∑ y : Fin c.M, (p.map Prod.snd y).toReal = 1 := by
      rw [← ENNReal.toReal_sum fun y _ ↦ (p.map Prod.snd).apply_ne_top y,
        show ∑ y : Fin c.M, p.map Prod.snd y = 1 by
          simpa [tsum_fintype] using (p.map Prod.snd).tsum_coe, ENNReal.toReal_one]
    have hsum_eq : ∑ y : Fin c.M, (p.map Prod.snd y).toReal * (Real.log (Fintype.card XS) -
        pmfShannonEntropyReal ((p.fiberCond Prod.snd y (hy_ne y)).map Prod.fst)) = 0 := by
      have hterm : ∀ y : Fin c.M, pmfShannonEntropyReal ((p.fiberCond Prod.snd y
          (hy_ne y)).map Prod.fst) = pmfShannonEntropyReal (p.fiberCond Prod.snd y (hy_ne y)) :=
        fun y ↦ by
          rw [pmfShannonEntropyReal_map_eq_iff, PMF.support_fiberCond]
          exact fun a ha b hb hab ↦ Prod.ext hab (ha.1.trans hb.1.symm)
      have h1 : ∑ y : Fin c.M, (if hy : p.map Prod.snd y ≠ 0 then (p.map Prod.snd y).toReal *
          pmfShannonEntropyReal (p.fiberCond Prod.snd y hy) else 0) =
          ∑ y : Fin c.M, (p.map Prod.snd y).toReal *
            pmfShannonEntropyReal (p.fiberCond Prod.snd y (hy_ne y)) :=
        Finset.sum_congr rfl fun y _ ↦ dite_eq_left (hy_ne y)
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hprob, one_mul, hterm]; linarith
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun y _ ↦ mul_nonneg ENNReal.toReal_nonneg
      (sub_nonneg.mpr (pmfShannonEntropyReal_le_log_card _))).mp hsum_eq
    intro ⟨u, y⟩
    have hypos := ENNReal.toReal_pos (hy_ne y) ((p.map Prod.snd).apply_ne_top y)
    have hent : pmfShannonEntropyReal ((p.fiberCond Prod.snd y (hy_ne y)).map Prod.fst) =
        Real.log (Fintype.card XS) := by
      rcases mul_eq_zero.mp (hzero y (Finset.mem_univ y)) with hp0 | hsub0 <;> linarith
    have : Nonempty XS := ⟨fun _ _ ↦ false⟩
    have husupp : u ∈ ((p.fiberCond Prod.snd y (hy_ne y)).map Prod.fst).support := by
      rw [(pmfShannonEntropyReal_eq_log_card_iff _).mp hent, PMF.support_uniformFintype]
      exact Set.mem_univ u
    rw [PMF.mem_support_map_iff] at husupp; obtain ⟨z, hzsupp, hzfst⟩ := husupp
    rw [PMF.support_fiberCond] at hzsupp
    have hp_supp : (u, y) ∈ p.support :=
      (Prod.ext hzfst (by simpa using hzsupp.1) : z = (u, y)) ▸ hzsupp.2
    rw [PMF.mem_support_map_iff] at hp_supp; obtain ⟨x, _, hfx⟩ := hp_supp; exact ⟨x, hfx⟩
  have hcard_le := Fintype.card_le_of_surjective f hsurj
  rw [Fintype.card_prod, Fintype.card_fin, hXS_card, hMsg_card, show 2 ^ (n * t) =
    2 ^ (k * t) * 2 ^ ((n - k) * t) by rw [← pow_add, ← add_mul, Nat.add_sub_of_le (by
      simpa [Fintype.card_fin] using Fintype.card_le_of_injective seq hinj)]] at hcard_le
  exact Nat.le_of_mul_le_mul_left hcard_le (by positivity)

/-- **Theorem 2 (`thm:converse:upper`), code-rate form**: along any security chain of length `k`,
any positive securely achievable symmetric rate `R` satisfies `k < n` and `1 / (n - k) ≤ R`. -/
theorem codeRate_ge_inv_sub_of_security_chain {P : SecureIndexCodingProblem n m} (hn : 0 < n)
    {k : ℕ} {seq : Fin k → Fin n} (hinj : Function.Injective seq)
    (hchain : ∀ ℓ : Fin k, ∃ j : Fin m, seq ℓ ∈ P.prohib j ∧
      ∀ r : Fin k, r < ℓ → seq r ∈ enlargedSide P j)
    {R : ℝ} (hRpos : 0 < R) (hR : IsSymmAchievable P R) :
    k < n ∧ (1 : ℝ) / ((n - k : ℕ) : ℝ) ≤ R := by
  rw [isSymmAchievable_iff, isAchievableRateTuple_iff] at hR; obtain ⟨c, hc, hrate⟩ := hR
  let i₀ : Fin n := ⟨0, hn⟩; let t : ℕ := c.t i₀
  have hM_ne : c.M ≠ 1 := fun hM ↦ by
    have h0 := hrate i₀; rw [c.codeRate_eq_zero_of_M_eq_one hM] at h0; linarith
  have hlogM_pos : 0 < Real.log (c.M : ℝ) :=
    Real.log_pos (by exact_mod_cast (by have := c.hM_pos; omega : 1 < c.M))
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ht_eq : ∀ i : Fin n, c.t i = t := fun i ↦ by
    have hi := hrate i; have hi0 := hrate i₀; rw [c.codeRate_apply] at hi hi0
    exact Nat.cast_injective ((mul_left_inj' hlog2_pos.ne').mp
      ((div_left_inj₀ hlogM_pos.ne').mp (hi.symm.trans hi0)))
  have ht_pos : 0 < t := by
    by_contra ht0; have h0 := hrate i₀
    rw [c.codeRate_eq_zero_of_t_eq_zero (Nat.eq_zero_of_not_pos ht0)] at h0; linarith
  have hM_bound := M_le_two_pow_sub_mul_of_chain c hc ht_eq hinj hchain
  have hkn : k ≤ n := by simpa [Fintype.card_fin] using Fintype.card_le_of_injective seq hinj
  have hk_lt : k < n := by
    by_contra hnk; rw [show n - k = 0 by omega, zero_mul, pow_zero] at hM_bound
    have := c.hM_pos; omega
  refine ⟨hk_lt, ?_⟩
  have hlog_le : Real.log (c.M : ℝ) ≤ ((n - k : ℕ) : ℝ) * (t : ℝ) * Real.log 2 := by
    calc Real.log (c.M : ℝ) ≤ Real.log ((2 ^ ((n - k) * t) : ℕ) : ℝ) :=
          Real.log_le_log (Nat.cast_pos.mpr c.hM_pos) (by exact_mod_cast hM_bound)
      _ = ((n - k : ℕ) : ℝ) * (t : ℝ) * Real.log 2 := by
          push_cast; rw [Real.log_pow, Nat.cast_mul]
  have hnk_pos : (0 : ℝ) < ((n - k : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hk_lt)
  have ht_rpos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht_pos
  rw [show R = (t : ℝ) * Real.log 2 / Real.log (c.M : ℝ) by
    simpa [t] using (hrate i₀).trans (c.codeRate_apply i₀)]
  calc (1 : ℝ) / ((n - k : ℕ) : ℝ)
      = ((t : ℝ) * Real.log 2) / (((n - k : ℕ) : ℝ) * (t : ℝ) * Real.log 2) := by
        have := hnk_pos.ne'; have := ht_rpos.ne'; have := hlog2_pos.ne'; field_simp
    _ ≤ ((t : ℝ) * Real.log 2) / Real.log (c.M : ℝ) :=
        div_le_div_of_nonneg_left (mul_pos ht_rpos hlog2_pos).le hlogM_pos hlog_le

/-- **Theorem 2 (`thm:converse:upper`), symmetric-capacity form**: for any feasible problem `P`
and any security chain of length `k`, `k < n` and `1 / (n - k) ≤ symmetricCapacity P`. -/
theorem symmetricCapacity_ge_inv_sub_of_security_chain {P : SecureIndexCodingProblem n m}
    (hfeas : IsFeasible P) {k : ℕ} {seq : Fin k → Fin n} (hinj : Function.Injective seq)
    (hchain : ∀ ℓ : Fin k, ∃ j : Fin m, seq ℓ ∈ P.prohib j ∧
      ∀ r : Fin k, r < ℓ → seq r ∈ enlargedSide P j) :
    k < n ∧ (1 : ℝ) / ((n - k : ℕ) : ℝ) ≤ symmetricCapacity P := by
  obtain ⟨R, hRpos, hR⟩ := exists_pos_isSymmAchievable_of_isFeasible hfeas
  obtain ⟨hk_lt, hR_le⟩ :=
    codeRate_ge_inv_sub_of_security_chain (pos_of_isFeasible hfeas) hinj hchain hRpos hR
  exact ⟨hk_lt, hR_le.trans (by
    rw [symmetricCapacity_def]; exact le_csSup (bddAbove_of_isFeasible hfeas) hR)⟩

/-- A nonempty security chain implies `0 < n`. -/
lemma pos_of_security_chain {k : ℕ} (hk : 0 < k) (seq : Fin k → Fin n) : 0 < n :=
  (seq ⟨0, hk⟩).isLt.trans_le' (Nat.zero_le _)

/-- Corollary of Theorem 2 (`codeRate_ge_inv_sub_of_security_chain`) stated directly in terms of
the combinatorial `decodingClosure`. -/
theorem codeRate_ge_inv_sub_of_decodingClosure_chain {P : SecureIndexCodingProblem n m}
    (hn : 0 < n) {k : ℕ} {seq : Fin k → Fin n} (hinj : Function.Injective seq)
    (hchain : ∀ ℓ : Fin k, ∃ j : Fin m, seq ℓ ∈ P.prohib j ∧
      ∀ r : Fin k, r < ℓ → seq r ∈ decodingClosure P j)
    {R : ℝ} (hRpos : 0 < R) (hR : IsSymmAchievable P R) :
    k < n ∧ (1 : ℝ) / ((n - k : ℕ) : ℝ) ≤ R :=
  codeRate_ge_inv_sub_of_security_chain hn hinj (fun ℓ ↦ let ⟨j, hproh, hpre⟩ := hchain ℓ
    ⟨j, hproh, fun r hr ↦ decodingClosure_subset_enlargedSide P j (hpre r hr)⟩) hRpos hR

/-- Corollary of Theorem 2 (`symmetricCapacity_ge_inv_sub_of_security_chain`) stated directly in
terms of the combinatorial `decodingClosure`. -/
theorem symmetricCapacity_ge_inv_sub_of_decodingClosure_chain {P : SecureIndexCodingProblem n m}
    (hfeas : IsFeasible P) {k : ℕ} {seq : Fin k → Fin n} (hinj : Function.Injective seq)
    (hchain : ∀ ℓ : Fin k, ∃ j : Fin m, seq ℓ ∈ P.prohib j ∧
      ∀ r : Fin k, r < ℓ → seq r ∈ decodingClosure P j) :
    k < n ∧ (1 : ℝ) / ((n - k : ℕ) : ℝ) ≤ symmetricCapacity P :=
  symmetricCapacity_ge_inv_sub_of_security_chain hfeas hinj
    (fun ℓ ↦ let ⟨j, hproh, hpre⟩ := hchain ℓ
      ⟨j, hproh, fun r hr ↦ decodingClosure_subset_enlargedSide P j (hpre r hr)⟩)

/-- Application of Theorem 2 to `toyExampleProblem`: the chain `![0, 1]` yields `1 / 2 ≤ R` for
any positive securely achievable symmetric rate `R`. -/
theorem toyExampleProblem_codeRate_ge_half {R : ℝ} (hRpos : 0 < R)
    (hR : IsSymmAchievable toyExampleProblem R) : (1 : ℝ) / 2 ≤ R := by
  have hinj : Function.Injective (![0, 1] : Fin 2 → Fin 4) := by
    intro a b hab; fin_cases a <;> fin_cases b <;> simp_all
  have hchain : ∀ ℓ : Fin 2, ∃ j : Fin 4, (![0, 1] : Fin 2 → Fin 4) ℓ ∈
      toyExampleProblem.prohib j ∧ ∀ r : Fin 2, r < ℓ →
      (![0, 1] : Fin 2 → Fin 4) r ∈ decodingClosure toyExampleProblem j := fun ℓ ↦ by
    fin_cases ℓ
    · exact ⟨1, by simp, fun r hr ↦ False.elim (Fin.not_lt_zero r hr)⟩
    · exact ⟨3, by simp, fun r hr ↦ by
        obtain rfl : r = 0 := by omega
        exact side_subset_decodingClosure toyExampleProblem 3 (by simp)⟩
  simpa using (codeRate_ge_inv_sub_of_decodingClosure_chain (by decide) hinj hchain hRpos hR).2

/-- Exact symmetric secure capacity of Figure 1's `toyExampleProblem`:
`symmetricCapacity toyExampleProblem = 1 / 2`. -/
theorem toyExampleProblem_symmetricCapacity_eq_half :
    symmetricCapacity toyExampleProblem = 1 / 2 := by
  have hle : symmetricCapacity toyExampleProblem ≤ 1 / 2 := by
    rw [symmetricCapacity_def]
    refine csSup_le ⟨0, isSymmAchievable_zero toyExampleProblem⟩ fun R hR ↦ ?_
    obtain ⟨g, hg⟩ :=
      exists_isSPMFunction_of_isAchievableRateTuple ((isSymmAchievable_iff _ R).mp hR)
    have h0 := hg.rate_eq (i := 0) (W := {0}) (B := ∅) (by simp)
      (by rw [toyExampleProblem.interf_eq]; simp)
    have h1 := hg.rate_eq (i := 1) (W := {1}) (B := {0}) (by simp)
      (by rw [toyExampleProblem.interf_eq]; simp [Finset.subset_iff])
    have hsub : ({0, 1} : Finset (Fin 4)) ⊆ Finset.univ := Finset.subset_univ _
    have hmon := hg.mono hsub
    have htop := hg.map_univ_le
    simp only [Finset.sum_singleton, Finset.empty_union] at h0 h1
    have h01 : ({0} ∪ {1} : Finset (Fin 4)) = {0, 1} := by ext x; simp
    rw [h01] at h1
    rw [hg.map_empty, sub_zero] at h0
    linarith
  have hge : (1 : ℝ) / 2 ≤ symmetricCapacity toyExampleProblem := by
    rw [symmetricCapacity_def]
    exact le_csSup (bddAbove_isSymmAchievable _ toyExampleProblem_hasLegitReceiver)
      toyExampleProblem_isSymmAchievable_half
  exact le_antisymm hle hge

/-- On `toyExampleProblem`, rate `1 / 2` is achievable while no strictly positive rate `R' < 1 / 2`
is securely achievable. -/
theorem toyExampleProblem_not_isSymmAchievable_of_pos_lt_half {R' : ℝ} (hpos : 0 < R')
    (hlt : R' < 1 / 2) : ¬ IsSymmAchievable toyExampleProblem R' := fun hR' ↦ by
  linarith [toyExampleProblem_codeRate_ge_half hpos hR']

/-- For any two rates `R > R' > 0`, `IsSymmAchievable P R` does not imply `IsSymmAchievable P R'`
in general (`R = 1 / 2`, `R' = 1 / 3` on `toyExampleProblem`). -/
theorem not_forall_isSymmAchievable_of_lt :
    ¬ (∀ (n m : ℕ) (P : SecureIndexCodingProblem n m) (R R' : ℝ),
        0 < R' → R' < R → IsSymmAchievable P R → IsSymmAchievable P R') := fun hall ↦
  toyExampleProblem_not_isSymmAchievable_of_pos_lt_half (by norm_num : (0 : ℝ) < 1 / 3)
    (by norm_num : (1 : ℝ) / 3 < 1 / 2)
    (hall 4 4 toyExampleProblem (1 / 2) (1 / 3) (by norm_num) (by norm_num)
      toyExampleProblem_isSymmAchievable_half)

end Papers.arxiv_2105_07211

end
