module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Steve Alpern and Li Zeng, "Social Distancing, Gathering, Search Games: Mobile Agents on Simple
Networks", arXiv:2111.05958 (v1), https://arxiv.org/abs/2111.05958. Original paper copyright
(c) 2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/
public import Papers.arxiv_2111_05958.Model.Absorbing
public import Papers.arxiv_2111_05958.Model.Basic
import TauCeti.Probability.MarkovChain.FiniteEntrance
/-!
# Social Distancing and Sticky Gathering for Three Agents on `C_3`
Formalizes Sections 4.1 and 4.2 (Propositions 1 and 2) of Steve Alpern and Li Zeng, *Social
Distancing, Gathering, Search Games: Mobile Agents on Simple Networks* (`arXiv:2111.05958v1`),
under standard Lean axioms:
- **Section 4 (`name.tex` lines 513–524)**: `c3OccupiedCount`, `isGathered_c3_iff`,
  `isSociallyDistanced_c3_one_iff`, and fiber cardinalities `card_c3OccupiedCount_{zero,one,two}`.
- **Section 4.1, Proposition 1 (`name.tex` lines 525–602)**: `c3DistancingMatrix`,
  `commonLRWKernel_c3_lumpable`, `c3DistancingTime1`, `c3DistancingTime2`,
  `c3Distancing_meanSetHittingTime_eq`, and `c3_distancing_unique_min_one_third` (`p = 1 / 3`
  uniquely minimizes social-distancing time at `9 / 2`).
- **Section 4.2, Proposition 2 & remarks (`name.tex` lines 604–719)**: `c3GatheringMatrix`,
  `stickyLRWKernel_c3_lumpable`, `c3GatheringFundamental`, `c3GatheringTime2`, `c3GatheringTime3`,
  `c3Gathering_meanSetHittingTime_eq`, `c3_gathering_unique_min_one_third` (Rendezvous Values `3`
  and `27 / 7` at `p = 1 / 3`), `c3Gathering_recursive_eqs`, `c3GatheringInterventionTime`, and
  `c3GatheringIntervention_unique_min`.
## Formalization Notes
- In Section 4.2 (`name.tex` lines 692–694), the recursive equations omit the 1-step absorption
  terms `(1 - b_{2,2}) * 1` and `(1 - b_{3,2} - b_{3,3}) * 1`; formalized via the corrected
  equations `c3Gathering_recursive_eqs` together with
  `c3Gathering_recursive_eqs_source_counterexample`.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory SimpleGraph TauCeti.Probability
open scoped ENNReal NNReal BigOperators
namespace Papers.arxiv_2111_05958
/-! ### 1. Occupied-vertex classification and `C_3` transition probabilities -/
section CycleC3States
/-- Reduced state of three agents `x : Fin 3 → Fin 3` on `cycleGraph 3` (`0`: 1 vertex, `1`: 2
vertices, `2`: 3 distinct vertices). -/
def c3OccupiedCount (x : Fin 3 → Fin 3) : Fin 3 :=
  if (Finset.univ.image x).card = 1 then 0
  else if (Finset.univ.image x).card = 2 then 1
  else 2
/-- Definitional expansion of `c3OccupiedCount`. -/
theorem c3OccupiedCount_def (x : Fin 3 → Fin 3) :
    c3OccupiedCount x =
      if (Finset.univ.image x).card = 1 then 0
      else if (Finset.univ.image x).card = 2 then 1
      else 2 := rfl
/-- Three agents on `C_3` are gathered iff `c3OccupiedCount x = 0`. -/
theorem isGathered_c3_iff (x : Fin 3 → Fin 3) : IsGathered x ↔ c3OccupiedCount x = 0 := by
  rw [isGathered_def, c3OccupiedCount_def]; revert x; decide
/-- Three agents on `C_3` are socially distanced at `D = 1` iff `c3OccupiedCount x = 2`. -/
theorem isSociallyDistanced_c3_one_iff (x : Fin 3 → Fin 3) :
    IsSociallyDistanced (cycleGraph 3) 1 x ↔ c3OccupiedCount x = 2 := by
  rw [isSociallyDistanced_one_iff_injective connected_cycleGraph_add_one, c3OccupiedCount_def]
  revert x; decide
/-- Fiber cardinalities on `C_3` (`3`, `18`, and `6` configurations out of `27`). -/
theorem card_c3OccupiedCount_zero :
    (Finset.univ.filter fun x : Fin 3 → Fin 3 ↦ c3OccupiedCount x = 0).card = 3 := by decide
theorem card_c3OccupiedCount_one :
    (Finset.univ.filter fun x : Fin 3 → Fin 3 ↦ c3OccupiedCount x = 1).card = 18 := by decide
theorem card_c3OccupiedCount_two :
    (Finset.univ.filter fun x : Fin 3 → Fin 3 ↦ c3OccupiedCount x = 2).card = 6 := by decide
/-- Embed a non-absorbing `Fin 3` state (`q ≠ 2`) into `Fin 2`. -/
def c3Fin3NeTwo (q : Fin 3) (h : q ≠ 2) : Fin 2 :=
  ⟨q.val, by have := q.isLt; have : q.val ≠ 2 := fun hv ↦ h (Fin.ext hv); omega⟩
/-- Definitional expansion of `c3Fin3NeTwo`. -/
theorem c3Fin3NeTwo_def (q : Fin 3) (h : q ≠ 2) :
    c3Fin3NeTwo q h =
      ⟨q.val, by have := q.isLt; have : q.val ≠ 2 := fun hv ↦ h (Fin.ext hv); omega⟩ := rfl
/-- Embed a non-zero `Fin 3` state (`q ≠ 0`) into `Fin 2`. -/
def c3Fin3NeZero (q : Fin 3) (h : q ≠ 0) : Fin 2 :=
  ⟨q.val - 1, by have := q.isLt; have : q.val ≠ 0 := fun hv ↦ h (Fin.ext hv); omega⟩
/-- Definitional expansion of `c3Fin3NeZero`. -/
theorem c3Fin3NeZero_def (q : Fin 3) (h : q ≠ 0) :
    c3Fin3NeZero q h =
      ⟨q.val - 1, by have := q.isLt; have : q.val ≠ 0 := fun hv ↦ h (Fin.ext hv); omega⟩ := rfl
private lemma c3OccupiedCount_vec (a b c : Fin 3) :
    c3OccupiedCount ![a, b, c] =
      if a = b ∧ b = c then 0 else if a = b ∨ b = c ∨ a = c then 1 else 2 := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> decide
private lemma c3_lrwStepProb_eq (p : ℝ) (u v : Fin 3) :
    lrwStepProb (cycleGraph 3) p u v = if v = u then p else (1 - p) / 2 := by
  have hdeg : (cycleGraph 3).degree u = 2 := cycleGraph_degree_three_le (n := 0)
  rw [lrwStepProb_of_degree_pos (by omega), hdeg]; norm_num only
  by_cases hvu : v = u
  · simp [hvu]
  · have hadj : (cycleGraph 3).Adj u v := by rw [cycleGraph_three_eq_top]; exact Ne.symm hvu
    simp [hvu, hadj]
private lemma sum_fin3_fin3 (f : (Fin 3 → Fin 3) → ℝ) :
    ∑ y : Fin 3 → Fin 3, f y = ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, f ![a, b, c] := by
  let e : (Fin 3 → Fin 3) ≃ Fin 3 × Fin 3 × Fin 3 :=
    { toFun := fun y ↦ (y 0, y 1, y 2), invFun := fun t ↦ ![t.1, t.2.1, t.2.2],
      left_inv := fun y ↦ by ext i; fin_cases i <;> rfl, right_inv := fun ⟨_, _, _⟩ ↦ rfl }
  rw [Fintype.sum_equiv e f (fun t ↦ f ![t.1, t.2.1, t.2.2])
    (fun y ↦ by dsimp [e]; congr 1; ext i; fin_cases i <;> rfl), Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
private theorem c3_lumped2x2_meanSetHittingTime_eq
    (K : Kernel (Fin 3 → Fin 3) (Fin 3 → Fin 3)) [IsMarkovKernel K]
    (target : Set (Fin 3 → Fin 3)) (q₀ : Fin 3)
    (hset : target = c3OccupiedCount ⁻¹' ({q₀} : Set (Fin 3)))
    (idx : {q : Fin 3 // q ∉ ({q₀} : Set (Fin 3))} ≃ Fin 2)
    (M : Matrix (Fin 2) (Fin 2) ℝ) (t0 t1 : ℝ)
    (hlump : ∀ x (hx : c3OccupiedCount x ∉ ({q₀} : Set (Fin 3)))
      (q' : {q : Fin 3 // q ∉ ({q₀} : Set (Fin 3))}),
      ∑ y ∈ Finset.univ.filter (fun y ↦ c3OccupiedCount y = q'.1), (K x {y}).toReal =
        M (idx ⟨c3OccupiedCount x, hx⟩) (idx q'))
    (hexit : ∀ i : Fin 2, CanExit M i) (ht0 : 0 ≤ t0) (ht1 : 0 ≤ t1)
    (hrow : (1 - M).mulVec ![t0, t1] = fun _ ↦ 1) (x : Fin 3 → Fin 3) :
    K.meanSetHittingTime target x =
      if h : c3OccupiedCount x = q₀ then 0
      else if idx ⟨c3OccupiedCount x, h⟩ = 0 then ENNReal.ofReal t0 else ENNReal.ofReal t1 := by
  rw [hset]
  let B_Q : Matrix {q : Fin 3 // q ∉ ({q₀} : Set (Fin 3))}
      {q : Fin 3 // q ∉ ({q₀} : Set (Fin 3))} ℝ := fun a b ↦ M (idx a) (idx b)
  let t_Q : {q : Fin 3 // q ∉ ({q₀} : Set (Fin 3))} → ℝ :=
    fun a ↦ if idx a = 0 then t0 else t1
  have hexitQ : ∀ q, CanExit B_Q q := by
    suffices ∀ (i : Fin 2) (hi : CanExit M i) (q), idx q = i → CanExit B_Q q from
      fun q ↦ this (idx q) (hexit (idx q)) q rfl
    intro i hi
    induction hi with
    | @direct i hsum =>
      intro q hqi; refine CanExit.direct ?_
      simpa [B_Q, hqi, Equiv.sum_comp idx (fun j ↦ M i j)] using hsum
    | @step i j hpos _ ih =>
      intro q hqi
      refine CanExit.step (q' := idx.symm j) ?_ (ih (idx.symm j) (idx.apply_symm_apply j))
      simpa [B_Q, hqi, idx.apply_symm_apply] using hpos
  have ht_nonneg : ∀ q, 0 ≤ t_Q q := fun q ↦ by dsimp [t_Q]; split_ifs <;> assumption
  have heq : (1 - B_Q).mulVec t_Q = fun _ ↦ 1 := by
    ext q
    have hcomp : ∑ q', B_Q q q' * t_Q q' = ∑ j : Fin 2, M (idx q) j * ![t0, t1] j := by
      refine Eq.trans (Finset.sum_congr rfl fun q' _ ↦ ?_)
        (Equiv.sum_comp idx (fun j ↦ M (idx q) j * ![t0, t1] j))
      dsimp [B_Q, t_Q]; rcases idx q' with ⟨_ | _ | v, hv⟩ <;> simp
    have hr := congr_fun hrow (idx q)
    simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.one_apply] at hr ⊢
    have h1 : (∑ q', ((if q = q' then (1 : ℝ) else 0) - B_Q q q') * t_Q q') =
        t_Q q - ∑ q', B_Q q q' * t_Q q' := by simp [sub_mul, Finset.sum_sub_distrib]
    have h2 : (∑ j : Fin 2, ((if idx q = j then (1 : ℝ) else 0) - M (idx q) j) * ![t0, t1] j) =
        ![t0, t1] (idx q) - ∑ j : Fin 2, M (idx q) j * ![t0, t1] j := by
      simp [sub_mul, Finset.sum_sub_distrib]
    have hq : t_Q q = ![t0, t1] (idx q) := by
      dsimp [t_Q]; rcases idx q with ⟨_ | _ | v, hv⟩ <;> simp
    rw [h1, hcomp, hq, ← h2]; exact hr
  rw [meanSetHittingTime_eq_of_lumped K c3OccupiedCount {q₀} B_Q hlump hexitQ ht_nonneg heq x]
  by_cases hx : c3OccupiedCount x = q₀
  · simp [hx]
  · simp only [Set.mem_singleton_iff, hx, ↓reduceDIte, t_Q]; split_ifs <;> rfl
end CycleC3States
/-! ### 2. Section 4.1: Social distancing on `C_3` (`Proposition 1`) -/
section CycleC3Distancing
/-- Reduced `2 × 2` non-absorbing transition matrix `B` for social distancing (`D = 1`) on `C_3`. -/
noncomputable def c3DistancingMatrix (p : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![p ^ 3 + (1 - p) ^ 3 / 4,
     3 * p ^ 2 * (1 - p) + 3 * p * (1 - p) ^ 2 / 2 + 3 * (1 - p) ^ 3 / 4;
     p ^ 2 * (1 - p) / 2 + p * (1 - p) ^ 2 / 4 + (1 - p) ^ 3 / 8,
     p ^ 3 + 3 * p ^ 2 * (1 - p) / 2 + 9 * p * (1 - p) ^ 2 / 4 + 5 * (1 - p) ^ 3 / 8]
/-- Definitional expansion of `c3DistancingMatrix`. -/
theorem c3DistancingMatrix_def (p : ℝ) :
    c3DistancingMatrix p =
      !![p ^ 3 + (1 - p) ^ 3 / 4,
         3 * p ^ 2 * (1 - p) + 3 * p * (1 - p) ^ 2 / 2 + 3 * (1 - p) ^ 3 / 4;
         p ^ 2 * (1 - p) / 2 + p * (1 - p) ^ 2 / 4 + (1 - p) ^ 3 / 8,
         p ^ 3 + 3 * p ^ 2 * (1 - p) / 2 + 9 * p * (1 - p) ^ 2 / 4 + 5 * (1 - p) ^ 3 / 8] := rfl

private lemma c3Distancing_lump_formula (p : ℝ) (a b c : Fin 3) (qval : Fin 2)
    (hne : c3OccupiedCount ![a, b, c] ≠ 2) :
    (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
      if c3OccupiedCount ![i, j, k] = ⟨qval.val, by omega⟩ then
        (if i = a then p else (1 - p) / 2) * (if j = b then p else (1 - p) / 2) *
        (if k = c then p else (1 - p) / 2)
      else 0) =
      c3DistancingMatrix p (c3Fin3NeTwo (c3OccupiedCount ![a, b, c]) hne) qval := by
  simp only [Fin.sum_univ_three, c3OccupiedCount_vec, c3DistancingMatrix_def,
    c3Fin3NeTwo] at hne ⊢
  fin_cases qval <;> fin_cases a <;> fin_cases b <;> fin_cases c <;>
    first
    | exact absurd rfl hne
    | (simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        ↓reduceIte, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.val_zero, Fin.val_one,
        Fin.reduceEq, and_self, and_false, and_true, or_self, or_false, or_true]; ring)
/-- Strong lumpability of `commonLRWKernel (cycleGraph 3) 3 p` onto `c3DistancingMatrix p`. -/
theorem commonLRWKernel_c3_lumpable {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (x : Fin 3 → Fin 3) (hx : c3OccupiedCount x ∉ ({2} : Set (Fin 3)))
    (q' : {q : Fin 3 // q ∉ ({2} : Set (Fin 3))}) :
    ∑ y ∈ Finset.univ.filter (fun y : Fin 3 → Fin 3 ↦ c3OccupiedCount y = q'.1),
      (commonLRWKernel (cycleGraph 3) 3 p x {y}).toReal =
      c3DistancingMatrix p (c3Fin3NeTwo (c3OccupiedCount x) hx) (c3Fin3NeTwo q'.1 q'.2) := by
  have hterm : ∀ y : Fin 3 → Fin 3, (commonLRWKernel (cycleGraph 3) 3 p x {y}).toReal =
      (if y 0 = x 0 then p else (1 - p) / 2) * (if y 1 = x 1 then p else (1 - p) / 2) *
        (if y 2 = x 2 then p else (1 - p) / 2) := fun y ↦ by
    rw [commonLRWKernel_toReal_singleton (cycleGraph 3) 3 hp.1 hp.2, Fin.prod_univ_three]
    simp only [c3_lrwStepProb_eq]
  rw [Finset.sum_filter]; simp_rw [hterm]; rw [sum_fin3_fin3]
  have hxvec : ![x 0, x 1, x 2] = x := by ext i; fin_cases i <;> rfl
  have hqeq : (⟨(c3Fin3NeTwo q'.1 q'.2).val, by omega⟩ : Fin 3) = q'.1 := by
    ext; rfl
  have hres := c3Distancing_lump_formula p (x 0) (x 1) (x 2) (c3Fin3NeTwo q'.1 q'.2)
    (by rw [hxvec]; exact hx)
  rw [hqeq] at hres
  have hidx : c3Fin3NeTwo (c3OccupiedCount ![x 0, x 1, x 2]) (by rw [hxvec]; exact hx) =
      c3Fin3NeTwo (c3OccupiedCount x) hx := by
    ext; simp [c3Fin3NeTwo, hxvec]
  rw [hidx] at hres
  refine Eq.trans (Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
    Finset.sum_congr rfl fun c _ ↦ ?_) hres
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]; rfl
/-- Expected absorption time to social distancing (`D = 1`) on `C_3` starting from State 1. -/
noncomputable def c3DistancingTime1 (p : ℝ) : ℝ := 6 / (1 + 2 * p - 3 * p ^ 2)
/-- Definitional expansion of `c3DistancingTime1`. -/
theorem c3DistancingTime1_def (p : ℝ) : c3DistancingTime1 p = 6 / (1 + 2 * p - 3 * p ^ 2) := rfl
/-- Expected absorption time to social distancing (`D = 1`) on `C_3` starting from State 2. -/
noncomputable def c3DistancingTime2 (p : ℝ) : ℝ :=
  2 * (7 + 12 * p + 9 * p ^ 2) / (3 + 6 * p + 18 * p ^ 3 - 27 * p ^ 4)
/-- Definitional expansion of `c3DistancingTime2`. -/
theorem c3DistancingTime2_def (p : ℝ) :
    c3DistancingTime2 p =
      2 * (7 + 12 * p + 9 * p ^ 2) / (3 + 6 * p + 18 * p ^ 3 - 27 * p ^ 4) := rfl
private lemma c3Distancing_den1_pos {p : ℝ} (hp : p ∈ Set.Ico (0 : ℝ) 1) :
    0 < 1 + 2 * p - 3 * p ^ 2 := by
  have : 1 + 2 * p - 3 * p ^ 2 = (1 - p) * (1 + 3 * p) := by ring
  rw [this]; exact mul_pos (sub_pos.mpr hp.2) (by linarith [hp.1])
private lemma c3Distancing_den2_pos {p : ℝ} (hp : p ∈ Set.Ico (0 : ℝ) 1) :
    0 < 3 + 6 * p + 18 * p ^ 3 - 27 * p ^ 4 := by
  rw [show 3 + 6 * p + 18 * p ^ 3 - 27 * p ^ 4 =
    3 * (1 - p) * (1 + 3 * p) * (1 + 3 * p ^ 2) by ring]
  exact mul_pos (mul_pos (mul_pos (by norm_num) (sub_pos.mpr hp.2)) (by linarith [hp.1]))
    (by nlinarith [sq_nonneg p])
private lemma one_sub_c3DistancingMatrix_mulVec {p : ℝ} (hp : p ∈ Set.Ico (0 : ℝ) 1) :
    (1 - c3DistancingMatrix p).mulVec ![c3DistancingTime1 p, c3DistancingTime2 p] = fun _ ↦ 1 := by
  have hd1 : 1 + 2 * p - 3 * p ^ 2 ≠ 0 := (c3Distancing_den1_pos hp).ne'
  have hd2 : 3 + 6 * p + 18 * p ^ 3 - 27 * p ^ 4 ≠ 0 := (c3Distancing_den2_pos hp).ne'
  ring_nf at hd1 hd2; ext i
  fin_cases i <;>
    simp only [c3DistancingMatrix_def, c3DistancingTime1_def, c3DistancingTime2_def,
      Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.one_apply, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Fin.sum_univ_two,
      Fin.zero_eta, Fin.mk_one, ↓reduceIte, zero_ne_one, one_ne_zero] <;> field_simp <;> ring
private def c3DistancingIdx : {q : Fin 3 // q ∉ ({2} : Set (Fin 3))} ≃ Fin 2 where
  toFun a := c3Fin3NeTwo a.1 a.2
  invFun i := ⟨⟨i.val, by omega⟩, by fin_cases i <;> decide⟩
  left_inv a := by ext; rfl
  right_inv i := by ext; rfl
/-- Exact mean absorption time to social distancing (`D = 1`) on `cycleGraph 3` for `p ∈ [0, 1)`. -/
theorem c3Distancing_meanSetHittingTime_eq {p : ℝ} (hp : p ∈ Set.Ico (0 : ℝ) 1)
    (x : Fin 3 → Fin 3) :
    @Kernel.meanSetHittingTime _ _ (commonLRWKernel (cycleGraph 3) 3 p)
        (isMarkovKernel_commonLRWKernel (cycleGraph 3) 3 hp.1 hp.2.le)
        {y | IsSociallyDistanced (cycleGraph 3) 1 y} x =
      if c3OccupiedCount x = 2 then 0
      else if c3OccupiedCount x = 0 then ENNReal.ofReal (c3DistancingTime1 p)
      else ENNReal.ofReal (c3DistancingTime2 p) := by
  have hmk := isMarkovKernel_commonLRWKernel (cycleGraph 3) 3 hp.1 hp.2.le
  have h1p : 0 < 1 - p := sub_pos.mpr hp.2
  have hq1 : CanExit (c3DistancingMatrix p) 1 := CanExit.direct (by
    simp only [Fin.sum_univ_two, c3DistancingMatrix_def, Matrix.of_apply, Matrix.vecCons,
      Fin.cons_zero, Fin.cons_one]; nlinarith [hp.1, sq_nonneg (1 - p)])
  rw [@c3_lumped2x2_meanSetHittingTime_eq (commonLRWKernel (cycleGraph 3) 3 p) hmk
    {y | IsSociallyDistanced (cycleGraph 3) 1 y} 2
    (by ext y; simp [isSociallyDistanced_c3_one_iff]) c3DistancingIdx
    (c3DistancingMatrix p) (c3DistancingTime1 p) (c3DistancingTime2 p)
    (fun z hz q' ↦ commonLRWKernel_c3_lumpable ⟨hp.1, hp.2.le⟩ z hz q')
    (fun i ↦ by
      fin_cases i
      · refine CanExit.step (q' := 1) ?_ hq1
        simp only [c3DistancingMatrix_def, Matrix.of_apply, Matrix.cons_val',
          Matrix.cons_val_zero, Matrix.cons_val_one, Fin.zero_eta]
        nlinarith [hp.1, sq_nonneg p, sq_nonneg (1 - p)]
      · exact hq1)
    (div_nonneg (by norm_num) (c3Distancing_den1_pos hp).le)
    (div_nonneg (by nlinarith [hp.1, sq_nonneg p]) (c3Distancing_den2_pos hp).le)
    (one_sub_c3DistancingMatrix_mulVec hp) x]
  by_cases hx2 : c3OccupiedCount x = 2
  · simp [hx2]
  · simp only [hx2, ↓reduceDIte, ↓reduceIte, c3DistancingIdx, c3Fin3NeTwo]
    by_cases hx0 : c3OccupiedCount x = 0 <;> simp [hx0]
/-- Loop-random walk (`p = 1 / 3`) absorption times on `C_3` equal `9 / 2`. -/
theorem c3DistancingTime1_one_third : c3DistancingTime1 (1 / 3) = 9 / 2 := by
  norm_num [c3DistancingTime1_def]
theorem c3DistancingTime2_one_third : c3DistancingTime2 (1 / 3) = 9 / 2 := by
  norm_num [c3DistancingTime2_def]
/-- `p = 1 / 3` uniquely minimizes `c3DistancingTime1` on `[0, 1)`. -/
theorem c3DistancingTime1_unique_min {p : ℝ} (hp : p ∈ Set.Ico (0 : ℝ) 1) :
    9 / 2 ≤ c3DistancingTime1 p ∧ (c3DistancingTime1 p = 9 / 2 ↔ p = 1 / 3) := by
  have hd : 0 < 1 + 2 * p - 3 * p ^ 2 := c3Distancing_den1_pos hp
  rw [c3DistancingTime1_def, le_div_iff₀ hd, div_eq_iff hd.ne']
  have hdiff : 2 * 6 - 9 * (1 + 2 * p - 3 * p ^ 2) = 3 * (3 * p - 1) ^ 2 := by ring
  refine ⟨by nlinarith [sq_nonneg (3 * p - 1)], ⟨fun heq ↦ ?_, fun hp3 ↦ by rw [hp3]; norm_num⟩⟩
  linarith [sq_eq_zero_iff.mp (by linarith : (3 * p - 1) ^ 2 = 0)]
/-- `p = 1 / 3` uniquely minimizes `c3DistancingTime2` on `[0, 1)`. -/
theorem c3DistancingTime2_unique_min {p : ℝ} (hp : p ∈ Set.Ico (0 : ℝ) 1) :
    9 / 2 ≤ c3DistancingTime2 p ∧ (c3DistancingTime2 p = 9 / 2 ↔ p = 1 / 3) := by
  have hd : 0 < 3 + 6 * p + 18 * p ^ 3 - 27 * p ^ 4 := c3Distancing_den2_pos hp
  rw [c3DistancingTime2_def, le_div_iff₀ hd, div_eq_iff hd.ne']
  have hdiff : 2 * (2 * (7 + 12 * p + 9 * p ^ 2)) -
      9 * (3 + 6 * p + 18 * p ^ 3 - 27 * p ^ 4) = (3 * p - 1) ^ 2 * (27 * p ^ 2 + 1) := by ring
  have hpos : 0 < 27 * p ^ 2 + 1 := by nlinarith [sq_nonneg p]
  refine ⟨by nlinarith [sq_nonneg (3 * p - 1)], ⟨fun heq ↦ ?_, fun hp3 ↦ by rw [hp3]; norm_num⟩⟩
  rcases mul_eq_zero.mp (by linarith : (3 * p - 1) ^ 2 * (27 * p ^ 2 + 1) = 0) with h | h
  · linarith [sq_eq_zero_iff.mp h]
  · linarith
private lemma ofReal_min_iff {a b : ℝ} {p : ℝ} (hb : 0 ≤ b)
    (h : b ≤ a ∧ (a = b ↔ p = 1 / 3)) :
    ENNReal.ofReal b ≤ ENNReal.ofReal a ∧ (ENNReal.ofReal a = ENNReal.ofReal b ↔ p = 1 / 3) :=
  ⟨ENNReal.ofReal_le_ofReal h.1,
    by rw [ENNReal.ofReal_eq_ofReal_iff (hb.trans h.1) hb]; exact h.2⟩
/-- **Proposition 1 (`name.tex` lines 534–539)**: On `cycleGraph 3` from any non-distanced
configuration, `p = 1 / 3` uniquely minimizes expected social-distancing time (value `9 / 2`). -/
theorem c3_distancing_unique_min_one_third {x : Fin 3 → Fin 3}
    (hx : ¬ IsSociallyDistanced (cycleGraph 3) 1 x) {p : ℝ} (hp : p ∈ Set.Ico (0 : ℝ) 1) :
    @Kernel.meanSetHittingTime _ _ (commonLRWKernel (cycleGraph 3) 3 (1 / 3))
        (isMarkovKernel_commonLRWKernel (cycleGraph 3) 3 (by norm_num) (by norm_num))
        {y | IsSociallyDistanced (cycleGraph 3) 1 y} x ≤
      @Kernel.meanSetHittingTime _ _ (commonLRWKernel (cycleGraph 3) 3 p)
        (isMarkovKernel_commonLRWKernel (cycleGraph 3) 3 hp.1 hp.2.le)
        {y | IsSociallyDistanced (cycleGraph 3) 1 y} x ∧
    (@Kernel.meanSetHittingTime _ _ (commonLRWKernel (cycleGraph 3) 3 p)
        (isMarkovKernel_commonLRWKernel (cycleGraph 3) 3 hp.1 hp.2.le)
        {y | IsSociallyDistanced (cycleGraph 3) 1 y} x =
      @Kernel.meanSetHittingTime _ _ (commonLRWKernel (cycleGraph 3) 3 (1 / 3))
        (isMarkovKernel_commonLRWKernel (cycleGraph 3) 3 (by norm_num) (by norm_num))
        {y | IsSociallyDistanced (cycleGraph 3) 1 y} x ↔ p = 1 / 3) := by
  have hne2 : c3OccupiedCount x ≠ 2 := mt (isSociallyDistanced_c3_one_iff x).mpr hx
  rw [c3Distancing_meanSetHittingTime_eq ⟨by norm_num, by norm_num⟩ x,
    c3Distancing_meanSetHittingTime_eq hp x]
  simp only [hne2, ↓reduceIte]
  by_cases hx0 : c3OccupiedCount x = 0
  · simp only [hx0, ↓reduceIte, c3DistancingTime1_one_third]
    exact ofReal_min_iff (by norm_num) (c3DistancingTime1_unique_min hp)
  · simp only [hx0, ↓reduceIte, c3DistancingTime2_one_third]
    exact ofReal_min_iff (by norm_num) (c3DistancingTime2_unique_min hp)
end CycleC3Distancing
/-! ### 3. Section 4.2: Sticky gathering (multi-rendezvous) on `C_3` (`Proposition 2`) -/
section CycleC3Gathering
/-- Reduced `2 × 2` non-absorbing transition matrix `B` for sticky gathering on `C_3`. -/
noncomputable def c3GatheringMatrix (p : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![p ^ 2 + p * (1 - p) + 3 * (1 - p) ^ 2 / 4, 0;
     3 * p ^ 2 * (1 - p) + 3 * p * (1 - p) ^ 2 / 2 + 3 * (1 - p) ^ 3 / 4,
     p ^ 3 + 3 * p * (1 - p) ^ 2 / 4 + (1 - p) ^ 3 / 4]
/-- Definitional expansion of `c3GatheringMatrix`. -/
theorem c3GatheringMatrix_def (p : ℝ) :
    c3GatheringMatrix p =
      !![p ^ 2 + p * (1 - p) + 3 * (1 - p) ^ 2 / 4, 0;
         3 * p ^ 2 * (1 - p) + 3 * p * (1 - p) ^ 2 / 2 + 3 * (1 - p) ^ 3 / 4,
         p ^ 3 + 3 * p * (1 - p) ^ 2 / 4 + (1 - p) ^ 3 / 4] := rfl
private def c3NoSplit (a b c i j k : Fin 3) : Prop :=
  (a = b → i = j) ∧ (b = c → j = k) ∧ (a = c → i = k)
private instance (a b c i j k : Fin 3) : Decidable (c3NoSplit a b c i j k) :=
  inferInstanceAs (Decidable ((a = b → i = j) ∧ (b = c → j = k) ∧ (a = c → i = k)))
private lemma c3NoSplit_iff (a b c i j k : Fin 3) :
    (¬ ∃ u v : Fin 3, (![a, b, c] : Fin 3 → Fin 3) u = (![a, b, c] : Fin 3 → Fin 3) v ∧
      (![i, j, k] : Fin 3 → Fin 3) u ≠ (![i, j, k] : Fin 3 → Fin 3) v) ↔
      c3NoSplit a b c i j k := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    fin_cases i <;> fin_cases j <;> fin_cases k <;> decide
private lemma stickyLRWProb_c3_row0_entry (p : ℝ) {x y : Fin 3 → Fin 3}
    (hx : c3OccupiedCount x = 1) :
    stickyLRWProb (cycleGraph 3) 3 p x y =
      if c3NoSplit (x 0) (x 1) (x 2) (y 0) (y 1) (y 2) then
        lrwStepProb (cycleGraph 3) p (x 0) (y 0) *
          (if x 1 = x 0 then lrwStepProb (cycleGraph 3) p (x 2) (y 2)
           else lrwStepProb (cycleGraph 3) p (x 1) (y 1))
      else 0 := by
  have hxvec : ![x 0, x 1, x 2] = x := by ext i; fin_cases i <;> rfl
  have hyvec : ![y 0, y 1, y 2] = y := by ext i; fin_cases i <;> rfl
  by_cases hsplit : ∃ i j, x i = x j ∧ y i ≠ y j
  · rcases hsplit with ⟨i, j, hij, hyij⟩
    have hns : ¬ c3NoSplit (x 0) (x 1) (x 2) (y 0) (y 1) (y 2) := by
      rw [← c3NoSplit_iff, hxvec, hyvec]; exact fun hn ↦ hn ⟨i, j, hij, hyij⟩
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hns]
    exact stickyLRWProb_eq_zero_of_not_coalesced (cycleGraph 3) p hij hyij
  · have hns : c3NoSplit (x 0) (x 1) (x 2) (y 0) (y 1) (y 2) := by
      rw [← c3NoSplit_iff, hxvec, hyvec]; exact hsplit
    rw [ite_eq_left_iff.mpr fun hn ↦ absurd hns hn]; push Not at hsplit
    by_cases h01 : x 0 = x 1
    · have h02 : x 0 ≠ x 2 := fun h02 ↦ by
        have hg : c3OccupiedCount x = 0 :=
          (isGathered_c3_iff x).mp fun i j ↦ by fin_cases i <;> fin_cases j <;> simp_all
        rw [hx] at hg; exact absurd hg (by decide)
      rw [ite_eq_left_iff.mpr fun hn ↦ absurd h01.symm hn]
      refine stickyLRWProb_of_two_nodes (cycleGraph 3) p (i₀ := 0) (i₁ := 2) h02
        (fun k ↦ by fin_cases k <;> simp [h01]) ?_
      intro k; fin_cases k
      · exact ⟨fun _ ↦ rfl, fun h ↦ absurd h h02⟩
      · exact ⟨fun _ ↦ hsplit 1 0 h01.symm, fun h ↦ absurd h fun heq ↦ h02 (h01.trans heq)⟩
      · exact ⟨fun h ↦ absurd h h02.symm, fun _ ↦ rfl⟩
    · have h12_or_02 : x 1 = x 2 ∨ x 0 = x 2 := by
        have haux : ∀ a b c : Fin 3, c3OccupiedCount ![a, b, c] = 1 → a ≠ b → b = c ∨ a = c := by
          decide
        exact haux (x 0) (x 1) (x 2) (by rw [hxvec]; exact hx) h01
      rw [ite_eq_right_iff.mpr fun hy ↦ absurd hy (fun h ↦ h01 h.symm)]
      refine stickyLRWProb_of_two_nodes (cycleGraph 3) p (i₀ := 0) (i₁ := 1) h01 ?_ ?_
      · intro k; fin_cases k
        · exact Or.inl rfl
        · exact Or.inr rfl
        · rcases h12_or_02 with h12 | h02
          · exact Or.inr h12.symm
          · exact Or.inl h02.symm
      · intro k; fin_cases k
        · exact ⟨fun _ ↦ rfl, fun h ↦ absurd h h01⟩
        · exact ⟨fun h ↦ absurd h (fun heq ↦ h01 heq.symm), fun _ ↦ rfl⟩
        · exact ⟨fun h ↦ hsplit 2 0 h, fun h ↦ hsplit 2 1 h⟩
private lemma c3Gathering_lump_row0_col0 (p : ℝ) (a b c : Fin 3)
    (hx1 : c3OccupiedCount ![a, b, c] = 1) :
    (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
      if c3OccupiedCount ![i, j, k] = 1 then
        (if c3NoSplit a b c i j k then
          (if i = a then p else (1 - p) / 2) *
            (if b = a then (if k = c then p else (1 - p) / 2)
             else (if j = b then p else (1 - p) / 2))
         else 0)
      else 0) = c3GatheringMatrix p 0 0 := by
  simp only [Fin.sum_univ_three, c3OccupiedCount_vec, c3GatheringMatrix_def] at hx1 ⊢
  fin_cases a <;> fin_cases b <;> fin_cases c <;> (try exact absurd hx1 (by decide)) <;>
    simp only [c3NoSplit, true_implies, false_implies, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, ↓reduceIte, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.ext_iff,
      Fin.val_zero, Fin.val_one, Fin.val_two, zero_ne_one, one_ne_zero,
      show (0 : ℕ) ≠ 2 by decide, show (2 : ℕ) ≠ 0 by decide,
      show (1 : ℕ) ≠ 2 by decide, show (2 : ℕ) ≠ 1 by decide,
      and_self, and_false, and_true, or_self, or_false, or_true] <;> ring
private lemma c3Gathering_lump_row0_col1 (p : ℝ) (a b c : Fin 3)
    (hx1 : c3OccupiedCount ![a, b, c] = 1) :
    (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
      if c3OccupiedCount ![i, j, k] = 2 then
        (if c3NoSplit a b c i j k then
          (if i = a then p else (1 - p) / 2) *
            (if b = a then (if k = c then p else (1 - p) / 2)
             else (if j = b then p else (1 - p) / 2))
         else 0)
      else 0) = c3GatheringMatrix p 0 1 := by
  simp only [Fin.sum_univ_three, c3OccupiedCount_vec, c3GatheringMatrix_def] at hx1 ⊢
  fin_cases a <;> fin_cases b <;> fin_cases c <;> (try exact absurd hx1 (by decide)) <;>
    simp only [c3NoSplit, true_implies, false_implies, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, ↓reduceIte, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, Fin.ext_iff, Fin.val_zero, Fin.val_one, Fin.val_two, zero_ne_one,
      one_ne_zero, show (0 : ℕ) ≠ 2 by decide, show (2 : ℕ) ≠ 0 by decide,
      show (1 : ℕ) ≠ 2 by decide, show (2 : ℕ) ≠ 1 by decide,
      and_self, and_false, and_true, or_self, or_false, or_true] <;> ring

private lemma c3Gathering_lump_row1 (p : ℝ) (a b c : Fin 3) (qval : Fin 2)
    (hx2 : c3OccupiedCount ![a, b, c] = 2) :
    (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
      if c3OccupiedCount ![i, j, k] = ⟨qval.val + 1, by omega⟩ then
        (if i = a then p else (1 - p) / 2) * (if j = b then p else (1 - p) / 2) *
        (if k = c then p else (1 - p) / 2)
      else 0) = c3GatheringMatrix p 1 qval := by
  simp only [Fin.sum_univ_three, c3OccupiedCount_vec, c3GatheringMatrix_def] at hx2 ⊢
  fin_cases qval
  · fin_cases a <;> fin_cases b <;> fin_cases c <;> (try exact absurd hx2 (by decide)) <;>
      simp only [Matrix.of_apply, Matrix.vecCons, Fin.cons_zero, Fin.cons_one,
        ↓reduceIte, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.val_zero,
        Fin.ext_iff, Fin.val_one, Fin.val_two, zero_ne_one, one_ne_zero,
        show (0 : ℕ) ≠ 1 by decide,
        show (0 : ℕ) ≠ 2 by decide, show (2 : ℕ) ≠ 0 by decide,
        show (1 : ℕ) ≠ 2 by decide, show (2 : ℕ) ≠ 1 by decide,
        and_self, and_false, and_true, or_self, or_false, or_true] <;> ring
  · fin_cases a <;> fin_cases b <;> fin_cases c <;> (try exact absurd hx2 (by decide)) <;>
      simp only [Matrix.of_apply, Matrix.vecCons, Fin.cons_zero, Fin.cons_one,
        ↓reduceIte, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.val_one,
        Fin.ext_iff, Fin.val_zero, Fin.val_two, zero_ne_one, one_ne_zero,
        show (0 : ℕ) ≠ 2 by decide, show (2 : ℕ) ≠ 0 by decide,
        show (1 : ℕ) ≠ 2 by decide, show (2 : ℕ) ≠ 1 by decide,
        and_self, and_false, and_true, or_self, or_false, or_true] <;> ring
/-- Strong lumpability of `stickyLRWKernel (cycleGraph 3) 3 p` onto `c3GatheringMatrix p`. -/
theorem stickyLRWKernel_c3_lumpable {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (x : Fin 3 → Fin 3) (hx : c3OccupiedCount x ∉ ({0} : Set (Fin 3)))
    (q' : {q : Fin 3 // q ∉ ({0} : Set (Fin 3))}) :
    ∑ y ∈ Finset.univ.filter (fun y : Fin 3 → Fin 3 ↦ c3OccupiedCount y = q'.1),
      (stickyLRWKernel (cycleGraph 3) 3 p x {y}).toReal =
      c3GatheringMatrix p (c3Fin3NeZero (c3OccupiedCount x) hx) (c3Fin3NeZero q'.1 q'.2) := by
  have htoReal : ∀ y : Fin 3 → Fin 3,
      (stickyLRWKernel (cycleGraph 3) 3 p x {y}).toReal = stickyLRWProb (cycleGraph 3) 3 p x y :=
    fun y ↦ stickyLRWKernel_toReal_singleton (cycleGraph 3) 3 hp.1 hp.2 x y
  rw [Finset.sum_filter]; simp_rw [htoReal]
  have hxvec : ![x 0, x 1, x 2] = x := by ext i; fin_cases i <;> rfl
  have hqeq : (⟨(c3Fin3NeZero q'.1 q'.2).val + 1, by omega⟩ : Fin 3) = q'.1 := by
    ext; have := q'.2; simp at this; dsimp [c3Fin3NeZero]; omega
  obtain ⟨qval, hq1, hq2⟩ : ∃ qval : Fin 2, q'.1 = ⟨qval.val + 1, by omega⟩ ∧
      c3Fin3NeZero q'.1 q'.2 = qval := ⟨c3Fin3NeZero q'.1 q'.2, hqeq.symm, rfl⟩
  rw [hq2]; conv_lhs => rw [hq1]
  by_cases hx1 : c3OccupiedCount x = 1
  · simp_rw [stickyLRWProb_c3_row0_entry p hx1, c3_lrwStepProb_eq]; rw [sum_fin3_fin3]
    rw [show c3Fin3NeZero (c3OccupiedCount x) hx = 0 by ext; simp [c3Fin3NeZero, hx1]]
    fin_cases qval
    · refine Eq.trans (Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
          Finset.sum_congr rfl fun c _ ↦ ?_)
          (c3Gathering_lump_row0_col0 p (x 0) (x 1) (x 2) (by rw [hxvec]; exact hx1))
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]; rfl
    · refine Eq.trans (Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
          Finset.sum_congr rfl fun c _ ↦ ?_)
          (c3Gathering_lump_row0_col1 p (x 0) (x 1) (x 2) (by rw [hxvec]; exact hx1))
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]; rfl
  · have hx2 : c3OccupiedCount x = 2 := by
      have := (c3OccupiedCount x).isLt; have : (c3OccupiedCount x).val ≠ 0 := fun h ↦ hx (Fin.ext h)
      have : (c3OccupiedCount x).val ≠ 1 := fun h ↦ hx1 (Fin.ext h); ext; omega
    have hinj : Function.Injective x :=
      (isSociallyDistanced_one_iff_injective connected_cycleGraph_add_one x).mp
        ((isSociallyDistanced_c3_one_iff x).mpr hx2)
    have hprod : ∀ y : Fin 3 → Fin 3, stickyLRWProb (cycleGraph 3) 3 p x y =
        (if y 0 = x 0 then p else (1 - p) / 2) * (if y 1 = x 1 then p else (1 - p) / 2) *
          (if y 2 = x 2 then p else (1 - p) / 2) := fun y ↦ by
      rw [stickyLRWProb_of_injective (cycleGraph 3) p hinj, Fin.prod_univ_three]
      simp only [c3_lrwStepProb_eq]
    simp_rw [hprod]; rw [sum_fin3_fin3]
    rw [show c3Fin3NeZero (c3OccupiedCount x) hx = 1 by ext; simp [c3Fin3NeZero, hx2]]
    exact c3Gathering_lump_row1 p (x 0) (x 1) (x 2) qval (by rw [hxvec]; exact hx2)
/-- Fundamental matrix `F = (I_2 - B)⁻¹` for sticky gathering on `C_3`. -/
noncomputable def c3GatheringFundamental (p : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![4 / (1 + 2 * p - 3 * p ^ 2), 0;
     (4 + 12 * p ^ 2) / (1 + 3 * p + p ^ 2 + p ^ 3 - 6 * p ^ 4),
     4 / (3 + 3 * p ^ 2 - 6 * p ^ 3)]
/-- Definitional expansion of `c3GatheringFundamental`. -/
theorem c3GatheringFundamental_def (p : ℝ) :
    c3GatheringFundamental p =
      !![4 / (1 + 2 * p - 3 * p ^ 2), 0;
         (4 + 12 * p ^ 2) / (1 + 3 * p + p ^ 2 + p ^ 3 - 6 * p ^ 4),
         4 / (3 + 3 * p ^ 2 - 6 * p ^ 3)] := rfl
private lemma c3Gathering_den2_pos {p : ℝ} (hp : p ∈ Set.Ico (0 : ℝ) 1) :
    0 < -3 * p ^ 2 + 2 * p + 1 := by
  have : -3 * p ^ 2 + 2 * p + 1 = (1 - p) * (1 + 3 * p) := by ring
  rw [this]; exact mul_pos (sub_pos.mpr hp.2) (by linarith [hp.1])
private lemma c3Gathering_den3_pos {p : ℝ} (hp : p ∈ Set.Ico (0 : ℝ) 1) :
    0 < 1 + 3 * p + p ^ 2 + p ^ 3 - 6 * p ^ 4 := by
  have : 1 + 3 * p + p ^ 2 + p ^ 3 - 6 * p ^ 4 =
      (1 - p) * (1 + 3 * p) * (1 + p + 2 * p ^ 2) := by ring
  rw [this]
  exact mul_pos (mul_pos (sub_pos.mpr hp.2) (by linarith [hp.1])) (by nlinarith [hp.1, sq_nonneg p])
private lemma c3Gathering_denDiag_pos {p : ℝ} (hp : p ∈ Set.Ico (0 : ℝ) 1) :
    0 < 3 + 3 * p ^ 2 - 6 * p ^ 3 := by
  have : 3 + 3 * p ^ 2 - 6 * p ^ 3 = 3 * (1 - p) * (1 + p + 2 * p ^ 2) := by ring
  rw [this]
  exact mul_pos (mul_pos (by norm_num) (sub_pos.mpr hp.2)) (by nlinarith [hp.1, sq_nonneg p])
/-- Matrix inverse identity `(1 - c3GatheringMatrix p) * c3GatheringFundamental p = 1`. -/
theorem one_sub_c3GatheringMatrix_mul_fundamental {p : ℝ} (hp : p ∈ Set.Ico (0 : ℝ) 1) :
    (1 - c3GatheringMatrix p) * c3GatheringFundamental p = 1 := by
  have hd1 : 1 + 2 * p - 3 * p ^ 2 ≠ 0 := by linarith [c3Gathering_den2_pos hp]
  have hd2 : 1 + 3 * p + p ^ 2 + p ^ 3 - 6 * p ^ 4 ≠ 0 := (c3Gathering_den3_pos hp).ne'
  have hd3 : 3 + 3 * p ^ 2 - 6 * p ^ 3 ≠ 0 := (c3Gathering_denDiag_pos hp).ne'
  ext i j; fin_cases i <;> fin_cases j <;>
    (simp only [c3GatheringMatrix_def, c3GatheringFundamental_def, Matrix.mul_apply,
      Matrix.sub_apply, Matrix.one_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one, ↓reduceIte, zero_ne_one,
      one_ne_zero]; generalize hD1 : 1 + 2 * p - 3 * p ^ 2 = D1 at hd1 ⊢
     generalize hD2 : 1 + 3 * p + p ^ 2 + p ^ 3 - 6 * p ^ 4 = D2 at hd2 ⊢
     generalize hD3 : 3 + 3 * p ^ 2 - 6 * p ^ 3 = D3 at hd3 ⊢
     field_simp [hd1, hd2, hd3]; subst D1 D2 D3; ring)
/-- Expected gathering time on `C_3` starting from State 2 (two occupied vertices). -/
noncomputable def c3GatheringTime2 (p : ℝ) : ℝ := 4 / (-3 * p ^ 2 + 2 * p + 1)
/-- Definitional expansion of `c3GatheringTime2`. -/
theorem c3GatheringTime2_def (p : ℝ) : c3GatheringTime2 p = 4 / (-3 * p ^ 2 + 2 * p + 1) := rfl
/-- Expected gathering time on `C_3` starting from State 3 (three distinct occupied vertices). -/
noncomputable def c3GatheringTime3 (p : ℝ) : ℝ :=
  4 * (4 + 3 * p + 9 * p ^ 2) / (3 * (1 + 3 * p + p ^ 2 + p ^ 3 - 6 * p ^ 4))
/-- Definitional expansion of `c3GatheringTime3`. -/
theorem c3GatheringTime3_def (p : ℝ) :
    c3GatheringTime3 p =
      4 * (4 + 3 * p + 9 * p ^ 2) / (3 * (1 + 3 * p + p ^ 2 + p ^ 3 - 6 * p ^ 4)) := rfl
private lemma one_sub_c3GatheringMatrix_mulVec {p : ℝ} (hp : p ∈ Set.Ico (0 : ℝ) 1) :
    (1 - c3GatheringMatrix p).mulVec ![c3GatheringTime2 p, c3GatheringTime3 p] = fun _ ↦ 1 := by
  have hd2 : -3 * p ^ 2 + 2 * p + 1 ≠ 0 := (c3Gathering_den2_pos hp).ne'
  have hd3 : 1 + 3 * p + p ^ 2 + p ^ 3 - 6 * p ^ 4 ≠ 0 := (c3Gathering_den3_pos hp).ne'
  ext i; fin_cases i <;>
    (simp only [c3GatheringMatrix_def, c3GatheringTime2_def, c3GatheringTime3_def,
      Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.one_apply, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Fin.sum_univ_two,
      Fin.zero_eta, Fin.mk_one, ↓reduceIte, zero_ne_one, one_ne_zero]
     generalize hD2 : -3 * p ^ 2 + 2 * p + 1 = D2 at hd2 ⊢
     generalize hD3 : 1 + 3 * p + p ^ 2 + p ^ 3 - 6 * p ^ 4 = D3 at hd3 ⊢
     field_simp [hd2, hd3]; subst D2 D3; ring)
/-- Corrected recursive simultaneous equations for `c3GatheringTime2` and `c3GatheringTime3`
(accounting for the 1-step absorption terms omitted in `name.tex` lines 692–694). -/
theorem c3Gathering_recursive_eqs {p : ℝ} (hp : p ∈ Set.Ico (0 : ℝ) 1) :
    c3GatheringTime2 p = 1 + c3GatheringMatrix p 0 0 * c3GatheringTime2 p ∧
      c3GatheringTime3 p =
        1 + c3GatheringMatrix p 1 0 * c3GatheringTime2 p +
          c3GatheringMatrix p 1 1 * c3GatheringTime3 p := by
  have hmat := one_sub_c3GatheringMatrix_mulVec hp
  refine ⟨?_, ?_⟩
  · have h0 := congr_fun hmat 0
    simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.one_apply, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, ↓reduceIte, zero_ne_one] at h0
    have h01 : c3GatheringMatrix p 0 1 = 0 := rfl
    linear_combination h0 + c3GatheringTime3 p * h01
  · have h1 := congr_fun hmat 1
    simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.one_apply, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, ↓reduceIte, one_ne_zero] at h1
    linear_combination h1
/-- Counterexample at `p = 0` to `name.tex` lines 692–694 (`4 ≠ 15 / 4`). -/
theorem c3Gathering_recursive_eqs_source_counterexample :
    c3GatheringTime2 0 ≠ c3GatheringMatrix 0 0 0 * (1 + c3GatheringTime2 0) := by
  simp only [c3GatheringTime2_def, c3GatheringMatrix_def, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero]; norm_num
private def c3GatheringIdx : {q : Fin 3 // q ∉ ({0} : Set (Fin 3))} ≃ Fin 2 where
  toFun a := c3Fin3NeZero a.1 a.2
  invFun i := ⟨⟨i.val + 1, by omega⟩, by fin_cases i <;> decide⟩
  left_inv a := by ext; have := a.2; simp at this; dsimp [c3Fin3NeZero]; omega
  right_inv i := by ext; dsimp [c3Fin3NeZero]
/-- Exact mean absorption time to reach gathering on `cycleGraph 3` for `p ∈ [0, 1)`. -/
theorem c3Gathering_meanSetHittingTime_eq {p : ℝ} (hp : p ∈ Set.Ico (0 : ℝ) 1)
    (x : Fin 3 → Fin 3) :
    @Kernel.meanSetHittingTime _ _ (stickyLRWKernel (cycleGraph 3) 3 p)
        (isMarkovKernel_stickyLRWKernel (cycleGraph 3) 3 hp.1 hp.2.le)
        {y | IsGathered y} x =
      if c3OccupiedCount x = 0 then 0
      else if c3OccupiedCount x = 1 then ENNReal.ofReal (c3GatheringTime2 p)
      else ENNReal.ofReal (c3GatheringTime3 p) := by
  have hmk := isMarkovKernel_stickyLRWKernel (cycleGraph 3) 3 hp.1 hp.2.le
  have hp0 : 0 ≤ p := hp.1; have h1p : 0 < 1 - p := sub_pos.mpr hp.2
  have hq0 : CanExit (c3GatheringMatrix p) 0 := CanExit.direct (by
    simp only [Fin.sum_univ_two, c3GatheringMatrix_def, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one]
    have : 0 < (1 - p) * (1 + 3 * p) := mul_pos h1p (by linarith); linarith)
  rw [@c3_lumped2x2_meanSetHittingTime_eq (stickyLRWKernel (cycleGraph 3) 3 p) hmk
    {y | IsGathered y} 0 (by ext y; simp [isGathered_c3_iff]) c3GatheringIdx
    (c3GatheringMatrix p) (c3GatheringTime2 p) (c3GatheringTime3 p)
    (fun z hz q' ↦ stickyLRWKernel_c3_lumpable ⟨hp0, hp.2.le⟩ z hz q')
    (fun i ↦ by
      fin_cases i
      · exact hq0
      · refine CanExit.step (q' := 0) ?_ hq0
        simp only [c3GatheringMatrix_def, Matrix.of_apply, Matrix.cons_val',
          Matrix.cons_val_zero, Matrix.cons_val_one, Fin.mk_one]; positivity)
    (div_nonneg (by norm_num) (c3Gathering_den2_pos hp).le)
    (div_nonneg (by nlinarith [sq_nonneg p])
      (mul_nonneg (by norm_num) (c3Gathering_den3_pos hp).le))
    (one_sub_c3GatheringMatrix_mulVec hp) x]
  by_cases hx0 : c3OccupiedCount x = 0
  · simp [hx0]
  · simp only [hx0, ↓reduceDIte]
    by_cases hx1 : c3OccupiedCount x = 1
    · have hidx1 : c3GatheringIdx ⟨1, by decide⟩ = 0 := by ext; simp [c3GatheringIdx, c3Fin3NeZero]
      simp [hx1, hidx1]
    · have hx2 : c3OccupiedCount x = 2 := by
        have := (c3OccupiedCount x).isLt
        have : (c3OccupiedCount x).val ≠ 0 := fun h ↦ hx0 (Fin.ext h)
        have : (c3OccupiedCount x).val ≠ 1 := fun h ↦ hx1 (Fin.ext h); ext; omega
      have hidx2 : c3GatheringIdx ⟨2, by decide⟩ = 1 := by ext; simp [c3GatheringIdx, c3Fin3NeZero]
      simp [hx2, hidx2]
/-- Rendezvous Values on `C_3`: `3` (from State 2) and `27 / 7` (from State 3) at `p = 1 / 3`. -/
theorem c3GatheringTime2_one_third : c3GatheringTime2 (1 / 3) = 3 := by
  norm_num [c3GatheringTime2_def]
theorem c3GatheringTime3_one_third : c3GatheringTime3 (1 / 3) = 27 / 7 := by
  norm_num [c3GatheringTime3_def]
/-- `p = 1 / 3` uniquely minimizes `c3GatheringTime2` on `[0, 1)`. -/
theorem c3GatheringTime2_unique_min {p : ℝ} (hp : p ∈ Set.Ico (0 : ℝ) 1) :
    3 ≤ c3GatheringTime2 p ∧ (c3GatheringTime2 p = 3 ↔ p = 1 / 3) := by
  have hd : 0 < -3 * p ^ 2 + 2 * p + 1 := c3Gathering_den2_pos hp
  rw [c3GatheringTime2_def, le_div_iff₀ hd, div_eq_iff hd.ne']
  have hdiff : 4 - 3 * (-3 * p ^ 2 + 2 * p + 1) = (3 * p - 1) ^ 2 := by ring
  refine ⟨by nlinarith [sq_nonneg (3 * p - 1)], ⟨fun heq ↦ ?_, fun hp3 ↦ by rw [hp3]; norm_num⟩⟩
  linarith [sq_eq_zero_iff.mp (by linarith : (3 * p - 1) ^ 2 = 0)]
/-- `p = 1 / 3` uniquely minimizes `c3GatheringTime3` on `[0, 1)`. -/
theorem c3GatheringTime3_unique_min {p : ℝ} (hp : p ∈ Set.Ico (0 : ℝ) 1) :
    27 / 7 ≤ c3GatheringTime3 p ∧ (c3GatheringTime3 p = 27 / 7 ↔ p = 1 / 3) := by
  have hd : 0 < 1 + 3 * p + p ^ 2 + p ^ 3 - 6 * p ^ 4 := c3Gathering_den3_pos hp
  rw [c3GatheringTime3_def, le_div_iff₀ (mul_pos (by norm_num) hd),
    div_eq_iff (mul_pos (by norm_num) hd).ne']
  have hdiff : 7 * (4 * (4 + 3 * p + 9 * p ^ 2)) -
      27 * (3 * (1 + 3 * p + p ^ 2 + p ^ 3 - 6 * p ^ 4)) =
      (3 * p - 1) ^ 2 * (54 * p ^ 2 + 27 * p + 31) := by ring
  have hpos : 0 < 54 * p ^ 2 + 27 * p + 31 := by nlinarith [hp.1, sq_nonneg p]
  refine ⟨by nlinarith [sq_nonneg (3 * p - 1)], ⟨fun heq ↦ ?_, fun hp3 ↦ by rw [hp3]; norm_num⟩⟩
  rcases mul_eq_zero.mp (by linarith : (3 * p - 1) ^ 2 * (54 * p ^ 2 + 27 * p + 31) = 0) with h | h
  · linarith [sq_eq_zero_iff.mp h]
  · linarith
/-- **Proposition 2 (`name.tex` lines 620–625)**: On `cycleGraph 3` from any non-gathered
configuration, `p = 1 / 3` uniquely minimizes sticky gathering time (values `3` and `27 / 7`). -/
theorem c3_gathering_unique_min_one_third {x : Fin 3 → Fin 3} (hx : ¬ IsGathered x)
    {p : ℝ} (hp : p ∈ Set.Ico (0 : ℝ) 1) :
    @Kernel.meanSetHittingTime _ _ (stickyLRWKernel (cycleGraph 3) 3 (1 / 3))
        (isMarkovKernel_stickyLRWKernel (cycleGraph 3) 3 (by norm_num) (by norm_num))
        {y | IsGathered y} x ≤
      @Kernel.meanSetHittingTime _ _ (stickyLRWKernel (cycleGraph 3) 3 p)
        (isMarkovKernel_stickyLRWKernel (cycleGraph 3) 3 hp.1 hp.2.le)
        {y | IsGathered y} x ∧
    (@Kernel.meanSetHittingTime _ _ (stickyLRWKernel (cycleGraph 3) 3 p)
        (isMarkovKernel_stickyLRWKernel (cycleGraph 3) 3 hp.1 hp.2.le)
        {y | IsGathered y} x =
      @Kernel.meanSetHittingTime _ _ (stickyLRWKernel (cycleGraph 3) 3 (1 / 3))
        (isMarkovKernel_stickyLRWKernel (cycleGraph 3) 3 (by norm_num) (by norm_num))
        {y | IsGathered y} x ↔ p = 1 / 3) := by
  have hne0 : c3OccupiedCount x ≠ 0 := mt (isGathered_c3_iff x).mpr hx
  rw [c3Gathering_meanSetHittingTime_eq ⟨by norm_num, by norm_num⟩ x,
    c3Gathering_meanSetHittingTime_eq hp x]
  simp only [hne0, ↓reduceIte]
  by_cases hx1 : c3OccupiedCount x = 1
  · simp only [hx1, ↓reduceIte, c3GatheringTime2_one_third]
    exact ofReal_min_iff (by norm_num) (c3GatheringTime2_unique_min hp)
  · simp only [hx1, ↓reduceIte, c3GatheringTime3_one_third]
    exact ofReal_min_iff (by norm_num) (c3GatheringTime3_unique_min hp)
/-- Expected sticky gathering time from State 3 under count-dependent laziness `(p₂, p₃)`
(`name.tex` lines 701–718). -/
noncomputable def c3GatheringInterventionTime (p₂ p₃ : ℝ) : ℝ :=
  (1 + c3GatheringMatrix p₃ 1 0 * c3GatheringTime2 p₂) / (1 - c3GatheringMatrix p₃ 1 1)
/-- Definitional expansion of `c3GatheringInterventionTime`. -/
theorem c3GatheringInterventionTime_def (p₂ p₃ : ℝ) :
    c3GatheringInterventionTime p₂ p₃ =
      (1 + c3GatheringMatrix p₃ 1 0 * c3GatheringTime2 p₂) / (1 - c3GatheringMatrix p₃ 1 1) := rfl
private lemma c3GatheringIntervention_diag {p : ℝ} (hp : p ∈ Set.Ico (0 : ℝ) 1) :
    c3GatheringInterventionTime p p = c3GatheringTime3 p := by
  have hd2 : -3 * p ^ 2 + 2 * p + 1 ≠ 0 := (c3Gathering_den2_pos hp).ne'
  have hd3 : 1 + 3 * p + p ^ 2 + p ^ 3 - 6 * p ^ 4 ≠ 0 := (c3Gathering_den3_pos hp).ne'
  have hdDiag : 3 + 3 * p ^ 2 - 6 * p ^ 3 ≠ 0 := (c3Gathering_denDiag_pos hp).ne'
  have h1b : 1 - c3GatheringMatrix p 1 1 = (3 + 3 * p ^ 2 - 6 * p ^ 3) / 4 := by
    simp only [c3GatheringMatrix_def, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one]; ring
  rw [c3GatheringInterventionTime_def, h1b, c3GatheringTime2_def, c3GatheringTime3_def]
  simp only [c3GatheringMatrix_def, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one]
  generalize hD2 : -3 * p ^ 2 + 2 * p + 1 = D2 at hd2 ⊢
  generalize hD3 : 1 + 3 * p + p ^ 2 + p ^ 3 - 6 * p ^ 4 = D3 at hd3 ⊢
  generalize hD4 : 3 + 3 * p ^ 2 - 6 * p ^ 3 = D4 at hdDiag ⊢
  field_simp [hd2, hd3, hdDiag]; subst D2 D3 D4; ring
private lemma c3GatheringIntervention_one_third_ge {p₃ : ℝ} (hp₃ : p₃ ∈ Set.Ico (0 : ℝ) 1) :
    27 / 7 ≤ c3GatheringInterventionTime (1 / 3) p₃ ∧
      (c3GatheringInterventionTime (1 / 3) p₃ = 27 / 7 ↔ p₃ = 1 / 3) := by
  have h1p₃ : 0 < 1 - p₃ := sub_pos.mpr hp₃.2
  have hden : 0 < 3 * (1 - p₃) * (1 + p₃ + 2 * p₃ ^ 2) :=
    mul_pos (mul_pos (by norm_num) h1p₃) (by nlinarith [hp₃.1, sq_nonneg p₃])
  have h1b : 1 - c3GatheringMatrix p₃ 1 1 = 3 * (1 - p₃) * (1 + p₃ + 2 * p₃ ^ 2) / 4 := by
    simp only [c3GatheringMatrix_def, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one]; ring
  have hval : c3GatheringInterventionTime (1 / 3) p₃ =
      (4 + 9 * (1 - p₃) * (3 * p₃ ^ 2 + 1)) / (3 * (1 - p₃) * (1 + p₃ + 2 * p₃ ^ 2)) := by
    rw [c3GatheringInterventionTime_def, h1b, c3GatheringTime2_one_third]
    simp only [c3GatheringMatrix_def, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one]
    have hden' : 3 * (1 - p₃) * (1 + p₃ + 2 * p₃ ^ 2) ≠ 0 := hden.ne'
    generalize hD : 3 * (1 - p₃) * (1 + p₃ + 2 * p₃ ^ 2) = D at hden' ⊢
    field_simp [hden']; subst D; ring
  rw [hval, le_div_iff₀ hden, div_eq_iff hden.ne']
  have hdiff : 7 * (4 + 9 * (1 - p₃) * (3 * p₃ ^ 2 + 1)) -
      27 * (3 * (1 - p₃) * (1 + p₃ + 2 * p₃ ^ 2)) = (3 * p₃ - 1) ^ 2 * (10 - 3 * p₃) := by ring
  have hpos : 0 < 10 - 3 * p₃ := by linarith [hp₃.2]
  refine ⟨by nlinarith [sq_nonneg (3 * p₃ - 1)], ⟨fun heq ↦ ?_, fun hp3 ↦ by rw [hp3]; norm_num⟩⟩
  rcases mul_eq_zero.mp (by linarith : (3 * p₃ - 1) ^ 2 * (10 - 3 * p₃) = 0) with h | h
  · linarith [sq_eq_zero_iff.mp h]
  · linarith
/-- Under count-dependent intervention `(p₂, p₃) ∈ [0, 1)²` on `C_3`, `(1 / 3, 1 / 3)` still
uniquely minimizes expected gathering time from three distinct vertices (value `27 / 7`). -/
theorem c3GatheringIntervention_unique_min {p₂ p₃ : ℝ} (hp₂ : p₂ ∈ Set.Ico (0 : ℝ) 1)
    (hp₃ : p₃ ∈ Set.Ico (0 : ℝ) 1) :
    27 / 7 ≤ c3GatheringInterventionTime p₂ p₃ ∧
      (c3GatheringInterventionTime p₂ p₃ = 27 / 7 ↔ p₂ = 1 / 3 ∧ p₃ = 1 / 3) := by
  have hb32 : 0 < c3GatheringMatrix p₃ 1 0 := by
    have hp₃₀ : 0 ≤ p₃ := hp₃.1; have h1p₃ : 0 < 1 - p₃ := sub_pos.mpr hp₃.2
    simp only [c3GatheringMatrix_def, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one]; positivity
  have h1b33 : 1 - c3GatheringMatrix p₃ 1 1 = (3 / 4) * (1 - p₃) * (1 + p₃ + 2 * p₃ ^ 2) := by
    simp only [c3GatheringMatrix_def, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one]; ring
  have hden33 : 0 < 1 - c3GatheringMatrix p₃ 1 1 := by
    rw [h1b33]
    exact mul_pos (mul_pos (by norm_num) (sub_pos.mpr hp₃.2)) (by nlinarith [hp₃.1, sq_nonneg p₃])
  obtain ⟨ht2_le, ht2_eq⟩ := c3GatheringTime2_unique_min hp₂
  obtain ⟨h13_le, h13_eq⟩ := c3GatheringIntervention_one_third_ge hp₃
  have hstep : c3GatheringInterventionTime (1 / 3) p₃ ≤ c3GatheringInterventionTime p₂ p₃ := by
    rw [c3GatheringInterventionTime_def, c3GatheringInterventionTime_def,
      c3GatheringTime2_one_third, div_le_div_iff_of_pos_right hden33]; nlinarith
  refine ⟨le_trans h13_le hstep, ⟨fun heq ↦ ?_, fun ⟨h2, h3⟩ ↦ by
    rw [h2, h3, c3GatheringIntervention_diag ⟨by norm_num, by norm_num⟩]
    exact c3GatheringTime3_one_third⟩⟩
  have h13_is : c3GatheringInterventionTime (1 / 3) p₃ = 27 / 7 := le_antisymm (heq ▸ hstep) h13_le
  have hp₃_is : p₃ = 1 / 3 := h13_eq.mp h13_is
  subst hp₃_is
  rw [c3GatheringInterventionTime_def, ← h13_is, c3GatheringInterventionTime_def,
    c3GatheringTime2_one_third, div_eq_div_iff hden33.ne' hden33.ne'] at heq
  have hmul : c3GatheringMatrix (1 / 3) 1 0 * c3GatheringTime2 p₂ =
      c3GatheringMatrix (1 / 3) 1 0 * 3 := add_left_cancel (mul_right_cancel₀ hden33.ne' heq)
  exact ⟨ht2_eq.mp (mul_left_cancel₀ hb32.ne' hmul), rfl⟩
end CycleC3Gathering
end Papers.arxiv_2111_05958
