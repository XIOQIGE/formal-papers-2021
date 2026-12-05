module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuyang Wu, He Wang, Jie Lu, "Distributed
   Optimization with Coupling Constraints", arXiv:2102.12989, https://arxiv.org/abs/2102.12989.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_12989.Problem

/-!
# Lifted Problem Formulation `(11)` (`ssec:probtrans`) and Equivalence with `(2)`

Formalizes Section 2.3 (`ssec:probtrans`, `eq:originalprobleminy`) of Wu, Wang, and Lu
(`arXiv:2102.12989`), introducing the lifted decision vector `y = (x, t)`, composite objective
`Φ(y) = f(y) + h(y)`, stacked inequality map `G(y)`, dense equality operator `B` and `c`,
sparse equality operator `B^s` and `c^s`, and proving exact feasibility and optimality equivalence
between `(11)` and `(2)`.

## Main declarations

- `Papers.«arxiv-2102.12989».SeparatedProblem.liftF`,
  `Papers.«arxiv-2102.12989».SeparatedProblem.liftH`,
  `Papers.«arxiv-2102.12989».SeparatedProblem.liftPhi`,
  `Papers.«arxiv-2102.12989».SeparatedProblem.liftObjReal`,
  `Papers.«arxiv-2102.12989».SeparatedProblem.liftDom`.
- `Papers.«arxiv-2102.12989».SeparatedProblem.liftGi`,
  `Papers.«arxiv-2102.12989».SeparatedProblem.liftG`.
- `Papers.«arxiv-2102.12989».SeparatedProblem.denseBi`,
  `Papers.«arxiv-2102.12989».SeparatedProblem.denseB`,
  `Papers.«arxiv-2102.12989».SeparatedProblem.denseC`,
  `Papers.«arxiv-2102.12989».SeparatedProblem.sparseB`,
  `Papers.«arxiv-2102.12989».SeparatedProblem.sparseC`.
- `Papers.«arxiv-2102.12989».SeparatedProblem.IsLiftedFeasible`,
  `Papers.«arxiv-2102.12989».SeparatedProblem.liftState`,
  `Papers.«arxiv-2102.12989».SeparatedProblem.liftState_isMinOn`,
  `Papers.«arxiv-2102.12989».SeparatedProblem.yToX_isMinOn`.

## Source correspondence

- `ssec:probtrans` / `eq:originalprobleminy` (`nonseparable_JL08_arxiv.tex:218-289`):
  `liftF`, `liftH`, `liftPhi`, `liftObjReal`, `liftDom`, `liftG`, `denseB`, `denseC`, `sparseB`,
  `sparseC`, `IsLiftedFeasible`, `liftState`, `liftState_isMinOn`, `yToX_isMinOn`.

## Formalization notes

None.
-/

public section

open Filter Set
open scoped BigOperators InnerProductSpace Matrix

namespace Papers.arxiv_2102_12989

section LiftedFormulation

variable {V : Type*} [Fintype V] [DecidableEq V] {d : V → ℕ} {pTilde mTilde : ℕ}
  {pS mS : V → ℕ} (P : SeparatedProblem V d pTilde mTilde pS mS)

/-! ### 1. Lifted Objective and Effective Domain -/

/-- Smooth lifted objective `f(y) = ∑_{i ∈ V} f_i(x_i)` (`ssec:probtrans`). -/
noncomputable def SeparatedProblem.liftF (y : YSpace V d pTilde) : ℝ :=
  ∑ i : V, P.f i (yToX y i)

/-- Nonsmooth lifted term `h(y) = ∑_{i ∈ V} h_i(x_i)` in `EReal`. -/
noncomputable def SeparatedProblem.liftH (y : YSpace V d pTilde) : EReal :=
  ∑ i : V, P.h i (yToX y i)

/-- Composite lifted objective `Φ(y) = f(y) + h(y)` in `EReal`. -/
noncomputable def SeparatedProblem.liftPhi (y : YSpace V d pTilde) : EReal :=
  (P.liftF y : EReal) + P.liftH y

/-- Real lifted objective `Φ(y) = f(y) + (h(y)).toReal` on `dom(h)`. -/
noncomputable def SeparatedProblem.liftObjReal (y : YSpace V d pTilde) : ℝ :=
  P.liftF y + (P.liftH y).toReal

/-- Effective domain `dom(h) = {y | ∀ i, h_i(x_i) ≠ ⊤}`. -/
def SeparatedProblem.liftDom : Set (YSpace V d pTilde) :=
  {y | ∀ i : V, P.h i (yToX y i) ≠ ⊤}

theorem SeparatedProblem.liftF_def (y : YSpace V d pTilde) :
    P.liftF y = ∑ i : V, P.f i (yToX y i) := by
  rw [SeparatedProblem.liftF]

theorem SeparatedProblem.liftH_def (y : YSpace V d pTilde) :
    P.liftH y = ∑ i : V, P.h i (yToX y i) := by
  rw [SeparatedProblem.liftH]

theorem SeparatedProblem.liftPhi_def (y : YSpace V d pTilde) :
    P.liftPhi y = (P.liftF y : EReal) + P.liftH y := by
  rw [SeparatedProblem.liftPhi]

theorem SeparatedProblem.liftObjReal_def (y : YSpace V d pTilde) :
    P.liftObjReal y = P.liftF y + (P.liftH y).toReal := by
  rw [SeparatedProblem.liftObjReal]

omit [Fintype V] in
theorem SeparatedProblem.liftDom_def :
    P.liftDom = {y | ∀ i : V, P.h i (yToX y i) ≠ ⊤} := by
  rw [SeparatedProblem.liftDom]

omit [Fintype V] in
@[simp, grind =]
theorem SeparatedProblem.mem_liftDom_iff {y : YSpace V d pTilde} :
    y ∈ P.liftDom ↔ ∀ i : V, P.h i (yToX y i) ≠ ⊤ := by
  rw [SeparatedProblem.liftDom]; rfl

omit [Fintype V] in
@[grind =]
theorem SeparatedProblem.mem_liftDom_mkY_iff {x : XSpace V d} {t : TSpace V pTilde} :
    mkY (x, t) ∈ P.liftDom ↔ P.InDom x := by
  simp [SeparatedProblem.mem_liftDom_iff, SeparatedProblem.inDom_iff]

private lemma ereal_add_ne_bot {a b : EReal} (ha : a ≠ ⊥) (hb : b ≠ ⊥) : a + b ≠ ⊥ := by
  intro h
  rcases EReal.add_eq_bot_iff.1 h with rfl | rfl <;> contradiction

theorem SeparatedProblem.liftH_ne_bot (hbot : ∀ i x, P.h i x ≠ ⊥) (y : YSpace V d pTilde) :
    P.liftH y ≠ ⊥ := by
  rw [liftH_def]
  have hsum : ∀ S : Finset V, (∑ i ∈ S, P.h i (yToX y i)) ≠ ⊥ := fun S ↦ by
    induction S using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact ereal_add_ne_bot (hbot a _) ih
  exact hsum Finset.univ

theorem SeparatedProblem.liftH_ne_top_iff (hbot : ∀ i x, P.h i x ≠ ⊥) (y : YSpace V d pTilde) :
    P.liftH y ≠ ⊤ ↔ y ∈ P.liftDom := by
  have hsum : ∀ S : Finset V, (∑ i ∈ S, P.h i (yToX y i)) ≠ ⊤ ↔ ∀ i ∈ S, P.h i (yToX y i) ≠ ⊤ :=
    fun S ↦ by
    induction S using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      have hsbot : (∑ i ∈ s, P.h i (yToX y i)) ≠ ⊥ := by
        clear ha ih
        induction s using Finset.induction_on with
        | empty => simp
        | insert b s' hb ih' =>
          rw [Finset.sum_insert hb]
          exact ereal_add_ne_bot (hbot b _) ih'
      constructor
      · intro htop i hi
        simp only [Finset.mem_insert] at hi
        rcases hi with rfl | his
        · intro ha_top
          apply htop
          rw [ha_top, EReal.top_add_of_ne_bot hsbot]
        · refine ih.1 (fun hstop ↦ htop ?_) i his
          rw [hstop, EReal.add_top_of_ne_bot (hbot a _)]
      · intro hall
        exact EReal.add_ne_top (hall a (Finset.mem_insert_self a s))
          (ih.2 fun i hi ↦ hall i (Finset.mem_insert_of_mem hi))
  simpa only [liftH_def, mem_liftDom_iff, Finset.mem_univ, forall_true_left] using hsum Finset.univ

private lemma coe_finset_sum_ereal {ι : Type*} (S : Finset ι) (f : ι → ℝ) :
    ((∑ i ∈ S, f i : ℝ) : EReal) = ∑ i ∈ S, (f i : EReal) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, EReal.coe_add, ih, Finset.sum_insert ha]

theorem SeparatedProblem.liftH_toReal_eq_sum (hbot : ∀ i x, P.h i x ≠ ⊥)
    {y : YSpace V d pTilde} (hy : y ∈ P.liftDom) :
    (P.liftH y).toReal = ∑ i : V, (P.h i (yToX y i)).toReal := by
  have hy' := P.mem_liftDom_iff.1 hy
  have hcoe : ((∑ i : V, (P.h i (yToX y i)).toReal : ℝ) : EReal) = P.liftH y := by
    rw [liftH_def, coe_finset_sum_ereal]
    exact Finset.sum_congr rfl fun i _ ↦ EReal.coe_toReal (hy' i) (hbot i _)
  rw [← hcoe, EReal.toReal_coe]

theorem SeparatedProblem.liftObjReal_eq_objReal (hbot : ∀ i x, P.h i x ≠ ⊥)
    {y : YSpace V d pTilde} (hy : y ∈ P.liftDom) :
    P.liftObjReal y = P.objReal (yToX y) := by
  rw [liftObjReal_def, liftF_def, P.liftH_toReal_eq_sum hbot hy, objReal_def,
    ← Finset.sum_add_distrib]

theorem SeparatedProblem.liftPhi_eq_coe_liftObjReal (hbot : ∀ i x, P.h i x ≠ ⊥)
    {y : YSpace V d pTilde} (hy : y ∈ P.liftDom) :
    P.liftPhi y = (P.liftObjReal y : EReal) := by
  have hne : P.liftH y ≠ ⊤ := (P.liftH_ne_top_iff hbot y).2 hy
  rw [liftPhi_def, liftObjReal_def, EReal.coe_add, EReal.coe_toReal hne (P.liftH_ne_bot hbot y)]

theorem SeparatedProblem.liftPhi_eq_top_of_notMem_liftDom (hbot : ∀ i x, P.h i x ≠ ⊥)
    {y : YSpace V d pTilde} (hy : y ∉ P.liftDom) :
    P.liftPhi y = ⊤ := by
  have htop : P.liftH y = ⊤ := not_not.1 (mt (P.liftH_ne_top_iff hbot y).1 hy)
  rw [liftPhi_def, htop, EReal.coe_add_top]

theorem SeparatedProblem.isMinOn_liftPhi_iff_isMinOn_liftObjReal
    (hbot : ∀ i x, P.h i x ≠ ⊥) {S : Set (YSpace V d pTilde)}
    (hS : S ⊆ P.liftDom) {y₀ : YSpace V d pTilde} (hy₀ : y₀ ∈ S) :
    IsMinOn P.liftPhi S y₀ ↔ IsMinOn P.liftObjReal S y₀ := by
  constructor
  · intro h y hy
    have hle : P.liftPhi y₀ ≤ P.liftPhi y := h hy
    change P.liftObjReal y₀ ≤ P.liftObjReal y
    rw [P.liftPhi_eq_coe_liftObjReal hbot (hS hy₀),
      P.liftPhi_eq_coe_liftObjReal hbot (hS hy)] at hle
    exact EReal.coe_le_coe_iff.1 hle
  · intro h y hy
    have hle : P.liftObjReal y₀ ≤ P.liftObjReal y := h hy
    change P.liftPhi y₀ ≤ P.liftPhi y
    rw [P.liftPhi_eq_coe_liftObjReal hbot (hS hy₀),
      P.liftPhi_eq_coe_liftObjReal hbot (hS hy)]
    exact EReal.coe_le_coe_iff.2 hle

/-! ### 2. Stacked Inequality Map `G(y)` -/

/-- Coordinate component `G_i(y) ∈ LocalQ i` of the inequality constraint map `(ssec:probtrans)`.
-/
noncomputable def SeparatedProblem.liftGi (i : V) (y : YSpace V d pTilde) :
    LocalQ P.V_in pTilde pS i :=
  WithLp.toLp 2
    (P.g i (yToX y i) - yToT y i,
      if hi : i ∈ P.V_in then
        WithLp.toLp 2 fun ℓ : Fin (qExtraDim P.V_in pS i) ↦
          (∑ j ∈ P.S_in i, P.gS i j (yToX y j)).ofLp
            (Fin.cast (qExtraDim_of_mem hi) ℓ)
      else 0)

/-- Stacked inequality constraint vector `G(y) ∈ QSpace` (`ssec:probtrans`). -/
noncomputable def SeparatedProblem.liftG (y : YSpace V d pTilde) :
    QSpace V P.V_in pTilde pS :=
  WithLp.toLp 2 (fun i : V ↦ P.liftGi i y)

omit [Fintype V] in
@[simp, grind =]
theorem SeparatedProblem.liftG_apply (y : YSpace V d pTilde) (i : V) :
    P.liftG y i = P.liftGi i y := by
  rw [SeparatedProblem.liftG]

omit [Fintype V] in
@[simp, grind =]
theorem SeparatedProblem.liftGi_fst (i : V) (y : YSpace V d pTilde) :
    (P.liftGi i y).fst = P.g i (yToX y i) - yToT y i := by
  rw [SeparatedProblem.liftGi]; rfl

omit [Fintype V] in
theorem SeparatedProblem.liftGi_snd_of_mem {i : V} (hi : i ∈ P.V_in) (y : YSpace V d pTilde)
    (ℓ : Fin (qExtraDim P.V_in pS i)) :
    (P.liftGi i y).snd.ofLp ℓ =
      (∑ j ∈ P.S_in i, P.gS i j (yToX y j)).ofLp (Fin.cast (qExtraDim_of_mem hi) ℓ) := by
  rw [SeparatedProblem.liftGi]
  simp [hi]

omit [Fintype V] in
theorem SeparatedProblem.liftGi_snd_of_notMem {i : V} (hi : i ∉ P.V_in) (y : YSpace V d pTilde) :
    (P.liftGi i y).snd = 0 := by
  rw [SeparatedProblem.liftGi]
  simp [hi]

omit [Fintype V] in
theorem SeparatedProblem.liftG_le_zero_iff (y : YSpace V d pTilde) :
    QSpace.le (P.liftG y) 0 ↔
      (∀ i : V, coordLE (P.g i (yToX y i)) (yToT y i)) ∧
      (∀ i ∈ P.V_in, coordLE (∑ j ∈ P.S_in i, P.gS i j (yToX y j)) 0) := by
  simp only [QSpace.le_iff, liftG_apply, liftGi_fst, coordLE_iff]
  constructor
  · intro h
    refine ⟨fun i ℓ ↦ ?_, fun i hi ℓ ↦ ?_⟩
    · have h1 : (P.g i (yToX y i) - yToT y i).ofLp ℓ ≤ 0 := by simpa using (h i).1 ℓ
      simpa [sub_nonpos] using h1
    · have h2 := (h i).2 (Fin.cast (qExtraDim_of_mem hi).symm ℓ)
      simpa [P.liftGi_snd_of_mem hi y] using h2
  · rintro ⟨hg, hgs⟩ i
    refine ⟨fun ℓ ↦ by simpa [sub_nonpos] using hg i ℓ, fun ℓ ↦ ?_⟩
    by_cases hi : i ∈ P.V_in
    · simpa [P.liftGi_snd_of_mem hi y] using hgs i hi (Fin.cast (qExtraDim_of_mem hi) ℓ)
    · simp [P.liftGi_snd_of_notMem hi y]

omit [Fintype V] in
theorem SeparatedProblem.liftG_lt_zero_iff (y : YSpace V d pTilde) :
    QSpace.lt (P.liftG y) 0 ↔
      (∀ i : V, coordLT (P.g i (yToX y i)) (yToT y i)) ∧
      (∀ i ∈ P.V_in, coordLT (∑ j ∈ P.S_in i, P.gS i j (yToX y j)) 0) := by
  simp only [QSpace.lt_iff, liftG_apply, liftGi_fst, coordLT_iff]
  constructor
  · intro h
    refine ⟨fun i ℓ ↦ ?_, fun i hi ℓ ↦ ?_⟩
    · have h1 : (P.g i (yToX y i) - yToT y i).ofLp ℓ < 0 := by simpa using (h i).1 ℓ
      simpa [sub_neg] using h1
    · have h2 := (h i).2 (Fin.cast (qExtraDim_of_mem hi).symm ℓ)
      simpa [P.liftGi_snd_of_mem hi y] using h2
  · rintro ⟨hg, hgs⟩ i
    refine ⟨fun ℓ ↦ by simpa [sub_neg] using hg i ℓ, fun ℓ ↦ ?_⟩
    by_cases hi : i ∈ P.V_in
    · simpa [P.liftGi_snd_of_mem hi y] using hgs i hi (Fin.cast (qExtraDim_of_mem hi) ℓ)
    · exact (Nat.not_lt_zero _ (lt_of_lt_of_eq ℓ.isLt (qExtraDim_of_notMem hi))).elim

/-! ### 3. Dense and Sparse Linear Equality Operators `B, c, B^s, c^s` -/

/-- Local block linear operator `B_i = diag(A_i, I_{\tilde{p}}) : LocalY →L[ℝ] LocalU`. -/
noncomputable def SeparatedProblem.denseBi (i : V) :
    LocalY (d i) pTilde →L[ℝ] LocalU mTilde pTilde where
  toFun yi := WithLp.toLp 2 (Matrix.toEuclideanLin (P.A i) yi.fst, yi.snd)
  map_add' _ _ := by
    apply WithLp.ofLp_injective 2
    apply Prod.ext <;> simp [map_add]
  map_smul' _ _ := by
    apply WithLp.ofLp_injective 2
    apply Prod.ext <;> simp [map_smul]
  cont := by fun_prop

omit [Fintype V] in
@[simp, grind =]
theorem SeparatedProblem.denseBi_apply (i : V) (yi : LocalY (d i) pTilde) :
    P.denseBi i yi = WithLp.toLp 2 (Matrix.toEuclideanLin (P.A i) yi.fst, yi.snd) := by
  rw [SeparatedProblem.denseBi]; rfl

/-- Global block-diagonal matrix operator `B = diag(B_1, ..., B_n) : YSpace →L[ℝ] USpace`. -/
noncomputable def SeparatedProblem.denseB :
    YSpace V d pTilde →L[ℝ] USpace V mTilde pTilde where
  toFun y := WithLp.toLp 2 (fun i : V ↦ P.denseBi i (y i))
  map_add' x y := by ext i; simp [map_add]
  map_smul' c y := by ext i; simp [map_smul]
  cont := by fun_prop

omit [Fintype V] in
@[simp, grind =]
theorem SeparatedProblem.denseB_apply (y : YSpace V d pTilde) (i : V) :
    P.denseB y i = WithLp.toLp 2 (Matrix.toEuclideanLin (P.A i) (yToX y i), yToT y i) := by
  rw [SeparatedProblem.denseB]; simp [yToX_apply, yToT_apply]

/-- Stacked constant vector `c = [c_1, ..., c_n] ∈ USpace` with `c_i = (b_i, 0)`. -/
noncomputable def SeparatedProblem.denseC : USpace V mTilde pTilde :=
  WithLp.toLp 2 (fun i : V ↦ WithLp.toLp 2 (P.b i, (0 : EuclideanSpace ℝ (Fin pTilde))))

omit [Fintype V] in
@[simp, grind =]
theorem SeparatedProblem.denseC_apply (i : V) :
    P.denseC i = WithLp.toLp 2 (P.b i, (0 : EuclideanSpace ℝ (Fin pTilde))) := by
  rw [SeparatedProblem.denseC]

theorem SeparatedProblem.kronOnesT_denseB_sub_denseC (y : YSpace V d pTilde) :
    kronOnesT V mTilde pTilde (P.denseB y - P.denseC) =
      WithLp.toLp 2
        (∑ i : V, (Matrix.toEuclideanLin (P.A i) (yToX y i) - P.b i),
          ∑ i : V, yToT y i) := by
  rw [kronOnesT_apply]
  apply WithLp.ofLp_injective 2
  apply Prod.ext
  · ext k
    simp [WithLp.ofLp_sum, Prod.fst_sum, Finset.sum_apply, Finset.sum_sub_distrib]
  · ext k
    simp [WithLp.ofLp_sum, Prod.snd_sum, Finset.sum_apply]

/-- Sparse linear equality operator `B^s : YSpace →L[ℝ] VSeqSpace` (`(2d)` in `(11)`). -/
noncomputable def SeparatedProblem.sparseB :
    YSpace V d pTilde →L[ℝ] VSeqSpace V P.V_eq mS where
  toFun y := WithLp.toLp 2 fun i : V ↦
    if hi : i ∈ P.V_eq then
      WithLp.toLp 2 fun ℓ : Fin (sparseEqDim P.V_eq mS i) ↦
        (∑ j ∈ P.S_eq i, Matrix.toEuclideanLin (P.AS i j) (yToX y j)).ofLp
          (Fin.cast (sparseEqDim_of_mem hi) ℓ)
    else 0
  map_add' y₁ y₂ := by
    ext i ℓ
    by_cases hi : i ∈ P.V_eq
    · simp [hi, map_add, Finset.sum_add_distrib]
    · simp [hi]
  map_smul' c y := by
    ext i ℓ
    by_cases hi : i ∈ P.V_eq
    · simp [hi, map_smul, Finset.mul_sum]
    · simp [hi]
  cont := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
    by_cases hi : i ∈ P.V_eq
    · have hfn : (fun y : YSpace V d pTilde ↦
          if hi' : i ∈ P.V_eq then
            WithLp.toLp 2 fun ℓ : Fin (sparseEqDim P.V_eq mS i) ↦
              (∑ j ∈ P.S_eq i, Matrix.toEuclideanLin (P.AS i j) (yToX y j)).ofLp
                (Fin.cast (sparseEqDim_of_mem hi') ℓ)
          else 0) =
          fun y : YSpace V d pTilde ↦
            WithLp.toLp 2 fun ℓ : Fin (sparseEqDim P.V_eq mS i) ↦
              (∑ j ∈ P.S_eq i, Matrix.toEuclideanLin (P.AS i j) (yToX y j)).ofLp
                (Fin.cast (sparseEqDim_of_mem hi) ℓ) := funext fun _ ↦ by simp [hi]
      rw [hfn]
      fun_prop
    · have hfn : (fun y : YSpace V d pTilde ↦
          if hi' : i ∈ P.V_eq then
            WithLp.toLp 2 fun ℓ : Fin (sparseEqDim P.V_eq mS i) ↦
              (∑ j ∈ P.S_eq i, Matrix.toEuclideanLin (P.AS i j) (yToX y j)).ofLp
                (Fin.cast (sparseEqDim_of_mem hi') ℓ)
          else 0) = fun _ ↦ 0 := funext fun _ ↦ by simp [hi]
      rw [hfn]
      exact continuous_const

/-- Sparse equality right-hand vector `c^s ∈ VSeqSpace`. -/
noncomputable def SeparatedProblem.sparseC : VSeqSpace V P.V_eq mS :=
  WithLp.toLp 2 fun i : V ↦
    if hi : i ∈ P.V_eq then
      WithLp.toLp 2 fun ℓ : Fin (sparseEqDim P.V_eq mS i) ↦
        (P.bS i).ofLp (Fin.cast (sparseEqDim_of_mem hi) ℓ)
    else 0

omit [Fintype V] in
theorem SeparatedProblem.sparseB_apply_of_mem (y : YSpace V d pTilde) {i : V} (hi : i ∈ P.V_eq)
    (ℓ : Fin (sparseEqDim P.V_eq mS i)) :
    (P.sparseB y i).ofLp ℓ =
      (∑ j ∈ P.S_eq i, Matrix.toEuclideanLin (P.AS i j) (yToX y j)).ofLp
        (Fin.cast (sparseEqDim_of_mem hi) ℓ) := by
  rw [SeparatedProblem.sparseB]; simp [hi]

omit [Fintype V] in
theorem SeparatedProblem.sparseB_apply_of_notMem (y : YSpace V d pTilde) {i : V}
    (hi : i ∉ P.V_eq) : P.sparseB y i = 0 := by
  rw [SeparatedProblem.sparseB]; simp [hi]

omit [Fintype V] in
theorem SeparatedProblem.sparseC_apply_of_mem {i : V} (hi : i ∈ P.V_eq)
    (ℓ : Fin (sparseEqDim P.V_eq mS i)) :
    (P.sparseC i).ofLp ℓ = (P.bS i).ofLp (Fin.cast (sparseEqDim_of_mem hi) ℓ) := by
  rw [SeparatedProblem.sparseC]; simp [hi]

omit [Fintype V] in
theorem SeparatedProblem.sparseC_apply_of_notMem {i : V} (hi : i ∉ P.V_eq) :
    P.sparseC i = 0 := by
  rw [SeparatedProblem.sparseC]; simp [hi]

omit [Fintype V] in
theorem SeparatedProblem.sparseB_sub_sparseC_eq_zero_iff (y : YSpace V d pTilde) :
    P.sparseB y - P.sparseC = 0 ↔
      ∀ i ∈ P.V_eq, (∑ j ∈ P.S_eq i, Matrix.toEuclideanLin (P.AS i j) (yToX y j)) = P.bS i := by
  rw [sub_eq_zero, PiLp.ext_iff]
  constructor
  · intro h i hi
    ext ℓ
    have h1 := congrArg (fun z : EuclideanSpace ℝ (Fin (sparseEqDim P.V_eq mS i)) ↦
      z.ofLp (Fin.cast (sparseEqDim_of_mem hi).symm ℓ)) (h i)
    simpa [P.sparseB_apply_of_mem y hi, P.sparseC_apply_of_mem hi] using h1
  · intro h i
    by_cases hi : i ∈ P.V_eq
    · ext ℓ
      rw [P.sparseB_apply_of_mem y hi, P.sparseC_apply_of_mem hi, h i hi]
    · rw [P.sparseB_apply_of_notMem y hi, P.sparseC_apply_of_notMem hi]

theorem SeparatedProblem.sparseB_sub_sparseC_norm_sq (y : YSpace V d pTilde) :
    ‖P.sparseB y - P.sparseC‖ ^ 2 =
      ∑ i ∈ P.V_eq,
        ‖(∑ j ∈ P.S_eq i, Matrix.toEuclideanLin (P.AS i j) (yToX y j)) - P.bS i‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2 (x := P.sparseB y - P.sparseC)]
  have hterm : ∀ i : V, ‖(P.sparseB y - P.sparseC) i‖ ^ 2 =
      if i ∈ P.V_eq then
        ‖(∑ j ∈ P.S_eq i, Matrix.toEuclideanLin (P.AS i j) (yToX y j)) - P.bS i‖ ^ 2
      else 0 := fun i ↦ by
    by_cases hi : i ∈ P.V_eq
    · simp only [hi, ↓reduceIte, PiLp.sub_apply, PiLp.norm_sq_eq_of_L2]
      let e : Fin (sparseEqDim P.V_eq mS i) ≃ Fin (mS i) :=
        (Fin.castOrderIso (sparseEqDim_of_mem hi)).toEquiv
      refine Fintype.sum_equiv e _ _ fun ℓ ↦ ?_
      simp [e, P.sparseB_apply_of_mem y hi, P.sparseC_apply_of_mem hi]
    · simp [hi, P.sparseB_apply_of_notMem y hi, P.sparseC_apply_of_notMem hi]
  simp_rw [hterm, Finset.sum_ite_mem, Finset.univ_inter]

/-! ### 4. Lifted Feasibility and Equivalence with `(2)` -/

/-- Feasibility predicate for the lifted problem `(11)` (`eq:originalprobleminy`). -/
def SeparatedProblem.IsLiftedFeasible (y : YSpace V d pTilde) : Prop :=
  y ∈ P.liftDom ∧
    QSpace.le (P.liftG y) 0 ∧
    kronOnesT V mTilde pTilde (P.denseB y - P.denseC) = 0 ∧
    P.sparseB y - P.sparseC = 0

theorem SeparatedProblem.isLiftedFeasible_def (y : YSpace V d pTilde) :
    P.IsLiftedFeasible y =
      (y ∈ P.liftDom ∧ QSpace.le (P.liftG y) 0 ∧
        kronOnesT V mTilde pTilde (P.denseB y - P.denseC) = 0 ∧
        P.sparseB y - P.sparseC = 0) := by
  rw [SeparatedProblem.IsLiftedFeasible]

@[simp, grind =]
theorem SeparatedProblem.isLiftedFeasible_iff {y : YSpace V d pTilde} :
    P.IsLiftedFeasible y ↔
      y ∈ P.liftDom ∧ QSpace.le (P.liftG y) 0 ∧
      kronOnesT V mTilde pTilde (P.denseB y - P.denseC) = 0 ∧
      P.sparseB y - P.sparseC = 0 := by
  rw [SeparatedProblem.IsLiftedFeasible]

/-- Canonical lift `x ↦ (x, i ↦ g_i(x_i) - (1/n) ∑_j g_j(x_j))` (proof of Prop 1(d), line 845). -/
noncomputable def SeparatedProblem.liftState (x : XSpace V d) :
    YSpace V d pTilde :=
  mkY (x, WithLp.toLp 2 fun i : V ↦
    P.g i (x i) - ((Fintype.card V : ℝ)⁻¹) • ∑ j : V, P.g j (x j))

@[simp, grind =]
theorem SeparatedProblem.yToX_liftState (x : XSpace V d) :
    yToX (P.liftState x) = x := by
  rw [liftState, yToX_mkY]

@[grind =]
theorem SeparatedProblem.yToT_liftState (x : XSpace V d) (i : V) :
    yToT (P.liftState x) i = P.g i (x i) - ((Fintype.card V : ℝ)⁻¹) • ∑ j : V, P.g j (x j) := by
  rw [liftState, yToT_mkY]

theorem SeparatedProblem.isLiftedFeasible_liftState [Nonempty V] {x : XSpace V d}
    (hx : P.IsFeasible x) : P.IsLiftedFeasible (P.liftState x) := by
  rw [P.isFeasible_iff] at hx
  rcases hx with ⟨hdom, hg, hA, hgs, hAs⟩
  refine ⟨?_, (P.liftG_le_zero_iff (P.liftState x)).2
    ⟨fun i ↦ coordLE_iff.2 fun ℓ ↦ ?_, ?_⟩, ?_, ?_⟩
  · simpa using hdom
  · simp only [yToX_liftState, yToT_liftState, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      le_sub_iff_add_le]
    have hgℓ : (∑ j : V, P.g j (x j)).ofLp ℓ ≤ 0 := by simpa using coordLE_iff.1 hg ℓ
    have hmean : ((Fintype.card V : ℝ)⁻¹) * (∑ j : V, P.g j (x j)).ofLp ℓ ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 (Nat.cast_nonneg _)) hgℓ
    linarith
  · simpa using hgs
  · rw [P.kronOnesT_denseB_sub_denseC]
    have hcard : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
    have h1 : (∑ i : V, (Matrix.toEuclideanLin (P.A i) (x i) - P.b i)) = 0 := by
      rw [Finset.sum_sub_distrib, hA, sub_self]
    have h2 : (∑ i : V, (P.g i (x i) - ((Fintype.card V : ℝ)⁻¹) • ∑ j : V, P.g j (x j))) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ hcard, one_smul, sub_self]
    apply WithLp.ofLp_injective 2
    apply Prod.ext
    · simpa [yToX_liftState] using h1
    · simpa [← yToT_apply, yToT_liftState] using h2
  · rw [P.sparseB_sub_sparseC_eq_zero_iff]
    simpa using hAs

theorem SeparatedProblem.isFeasible_yToX_of_isLiftedFeasible {y : YSpace V d pTilde}
    (hy : P.IsLiftedFeasible y) : P.IsFeasible (yToX y) := by
  rcases hy with ⟨hdom, hg, hB, hBs⟩
  rw [P.liftG_le_zero_iff] at hg
  rw [P.kronOnesT_denseB_sub_denseC] at hB
  rw [P.sparseB_sub_sparseC_eq_zero_iff] at hBs
  have hsumA : ∑ i : V, (Matrix.toEuclideanLin (P.A i) (yToX y i) - P.b i) = 0 := by
    simpa [WithLp.ofLp_fst] using congrArg (fun z : LocalU mTilde pTilde ↦ z.fst) hB
  have hsumT : ∑ i : V, yToT y i = 0 := by
    simpa [WithLp.ofLp_snd] using congrArg (fun z : LocalU mTilde pTilde ↦ z.snd) hB
  have hAg : coordLE (∑ i : V, P.g i (yToX y i)) 0 := coordLE_iff.2 fun ℓ ↦ by
    have hsum_le : ∑ i : V, (P.g i (yToX y i)).ofLp ℓ ≤ ∑ i : V, (yToT y i).ofLp ℓ :=
      Finset.sum_le_sum fun i _ ↦ coordLE_iff.1 (hg.1 i) ℓ
    have hT0 : ∑ i : V, (yToT y i).ofLp ℓ = 0 := by
      have hT0' := congrArg (fun z : EuclideanSpace ℝ (Fin pTilde) ↦ z.ofLp ℓ) hsumT
      simpa [WithLp.ofLp_sum, Finset.sum_apply] using hT0'
    rw [hT0] at hsum_le
    simpa [WithLp.ofLp_sum, Finset.sum_apply] using hsum_le
  have hAe : (∑ i : V, Matrix.toEuclideanLin (P.A i) (yToX y i)) = ∑ i : V, P.b i := by
    rw [Finset.sum_sub_distrib, sub_eq_zero] at hsumA
    exact hsumA
  exact P.isFeasible_iff.2 ⟨P.inDom_iff.2 (P.mem_liftDom_iff.1 hdom), hAg, hAe, hg.2, hBs⟩

theorem SeparatedProblem.liftState_isMinOn [Nonempty V] (hbot : ∀ i x, P.h i x ≠ ⊥)
    {xStar : XSpace V d} (hfeas : P.IsFeasible xStar)
    (hmin : IsMinOn P.objReal {x | P.IsFeasible x} xStar) :
    P.IsLiftedFeasible (P.liftState xStar) ∧
      IsMinOn P.liftObjReal {y | P.IsLiftedFeasible y} (P.liftState xStar) := by
  refine ⟨P.isLiftedFeasible_liftState hfeas, fun y hy ↦ ?_⟩
  have hyx : P.IsFeasible (yToX y) := P.isFeasible_yToX_of_isLiftedFeasible hy
  change P.liftObjReal (P.liftState xStar) ≤ P.liftObjReal y
  rw [P.liftObjReal_eq_objReal hbot (P.isLiftedFeasible_liftState hfeas).1,
    P.liftObjReal_eq_objReal hbot hy.1, yToX_liftState]
  exact hmin hyx

theorem SeparatedProblem.yToX_isMinOn [Nonempty V] (hbot : ∀ i x, P.h i x ≠ ⊥)
    {yStar : YSpace V d pTilde} (hfeas : P.IsLiftedFeasible yStar)
    (hmin : IsMinOn P.liftObjReal {y | P.IsLiftedFeasible y} yStar) :
    P.IsFeasible (yToX yStar) ∧ IsMinOn P.objReal {x | P.IsFeasible x} (yToX yStar) := by
  refine ⟨P.isFeasible_yToX_of_isLiftedFeasible hfeas, fun x hx ↦ ?_⟩
  have hxl : P.IsLiftedFeasible (P.liftState x) := P.isLiftedFeasible_liftState hx
  have hle := hmin hxl
  change P.objReal (yToX yStar) ≤ P.objReal x
  rw [← P.liftObjReal_eq_objReal hbot hfeas.1,
    show x = yToX (P.liftState x) by simp,
    ← P.liftObjReal_eq_objReal hbot hxl.1]
  exact hle

end LiftedFormulation

end Papers.arxiv_2102_12989
