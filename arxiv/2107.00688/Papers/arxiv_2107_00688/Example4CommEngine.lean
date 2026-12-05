module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: F. Alberto Grünbaum, "Commuting integral and
   differential operators and the master symmetries of the Korteweg–de Vries equation",
   arXiv:2107.00688, https://arxiv.org/abs/2107.00688, DOI:
   https://doi.org/10.1088/1361-6420/ac11c6. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_00688.BivOperatorAlgebra
public import Papers.arxiv_2107_00688.Example4Algebra
public import Papers.arxiv_2107_00688.OperatorAlgebra
public import Papers.arxiv_2107_00688.SlepianPolyComm

/-!
# Section 5.4 (Example 4): Fast `BivMod` Commutator Engine and `[4 𝔸₁, K₄]`

Fast structural `BivMod` arithmetic, stepped telescoping state `CommState`, equivalence proofs
connecting them to `slepianPolyCommTerm`, and exact symbolic evaluation `ex4_a1_comm_eq` of
`[4 𝔸₁, K₄]` for Section 5.4 (`main.tex` L1389–1495) of `arXiv:2107.00688`.

## Main declarations

* `Papers.arxiv_2107_00688.CommState`, `commStateStepF`, `st0`, `commStateStepN`,
  `unitOfState`, `commStateStepN_spec`, `slepianPolyCommTerm_eq_stepN`, `foldl_bmAddF_eq`.
* `Papers.arxiv_2107_00688.bmEq`, `bmEq_spec`, `commStateEq`, `commStateEq_spec`.
* `Papers.arxiv_2107_00688.ex4_a1_comm_eq`.

## Source correspondence

* Symbolic commutator reduction engine supporting Section 5.4 (`main.tex` lines 1389–1495) of
  `main.tex` (`arXiv:2107.00688`).
-/

public section

namespace Papers.arxiv_2107_00688

/-- Tail-recursive helper merging `(k₁, c₁) :: t₁` into a sorted association list. -/
@[expose] def mergeAddConsB {K : Type} (cmpK : K → K → Ordering) (k₁ : K) (c₁ : ℤ)
    (t₁ : List (K × ℤ)) (recXs : List (K × ℤ) → List (K × ℤ)) : List (K × ℤ) → List (K × ℤ)
  | [] => (k₁, c₁) :: t₁
  | (k₂, c₂) :: t₂ => match cmpK k₁ k₂ with
    | .lt => (k₁, c₁) :: recXs ((k₂, c₂) :: t₂)
    | .gt => (k₂, c₂) :: mergeAddConsB cmpK k₁ c₁ t₁ recXs t₂
    | .eq => let c := c₁ + c₂; if c = 0 then recXs t₂ else (k₁, c) :: recXs t₂

/-- Structural sorted-list merge-add matching `mergeAddGen`. -/
@[expose] def mergeAddB {K : Type} (cmpK : K → K → Ordering) :
    List (K × ℤ) → List (K × ℤ) → List (K × ℤ)
  | [], b => b
  | (k₁, c₁) :: t₁, b => mergeAddConsB cmpK k₁ c₁ t₁ (mergeAddB cmpK t₁) b

private theorem mergeAddB_eq {K : Type} (cmpK : K → K → Ordering) :
    ∀ l₁ l₂ : List (K × ℤ), mergeAddGen cmpK l₁ l₂ = mergeAddB cmpK l₁ l₂
  | [], _ => by rw [mergeAddGen.eq_1]; rfl
  | (k₁, c₁) :: t₁, l₂ => by
    induction l₂ with
    | nil => rw [mergeAddGen.eq_2 _ _ (by simp)]; rfl
    | cons x t₂ ih₂ =>
      rcases x with ⟨k₂, c₂⟩; rw [mergeAddGen.eq_3]
      change (match cmpK k₁ k₂ with
        | .lt => (k₁, c₁) :: mergeAddGen cmpK t₁ ((k₂, c₂) :: t₂)
        | .gt => (k₂, c₂) :: mergeAddGen cmpK ((k₁, c₁) :: t₁) t₂
        | .eq => let c := c₁ + c₂
          if c = 0 then mergeAddGen cmpK t₁ t₂ else (k₁, c) :: mergeAddGen cmpK t₁ t₂) =
        mergeAddConsB cmpK k₁ c₁ t₁ (mergeAddB cmpK t₁) ((k₂, c₂) :: t₂)
      dsimp only [mergeAddConsB]; cases cmpK k₁ k₂
      · simp [mergeAddB_eq cmpK t₁ ((k₂, c₂) :: t₂)]
      · dsimp only; split_ifs
        · exact mergeAddB_eq cmpK t₁ t₂
        · simp [mergeAddB_eq cmpK t₁ t₂]
      · simp only [ih₂]; rfl

/-- Fast `LPoly` addition matching `LPoly.add`. -/
@[expose] def lpAddB : LPoly → LPoly → LPoly := mergeAddB LKey.cmp
private theorem lpAddB_eq (a b : LPoly) : LPoly.add a b = lpAddB a b := mergeAddB_eq LKey.cmp a b

/-- Fast `4 𝔸_ν` operator normal form matching `LOp.slepian4`. -/
@[expose] def lopSlepian4B (ν : ℕ) : LOp :=
  [lpAddB (LPoly.ofSPoly 2 (SPoly.mono ⟨0, 2, 0, 0⟩ 4))
     (LPoly.ofSPoly (-2) (SPoly.mono ⟨2, 0, 0, 0⟩ (4 * (ν : ℤ) ^ 2 - 1))),
   LPoly.term 1 4,
   lpAddB (LPoly.term 2 1) (LPoly.ofSPoly 0 (SPoly.mono ⟨2, 0, 0, 0⟩ (-1)))]

private theorem lopSlepian4B_eq (ν : ℕ) : LOp.slepian4 ν = lopSlepian4B ν := by
  change [LPoly.add _ _, LPoly.term 1 4, LPoly.add _ _] = _; rw [lpAddB_eq, lpAddB_eq]; rfl

/-- Fast `BivLPoly` addition matching `BivLPoly.add`. -/
@[expose] def blpAddF : BivLPoly → BivLPoly → BivLPoly := mergeAddB BivKey.cmp
/-- Fast `BivLPoly` subtraction matching `BivLPoly.sub`. -/
@[expose] def blpSubF (a b : BivLPoly) : BivLPoly := blpAddF a (BivLPoly.neg b)
/-- Fast `z₁`-variable `LPoly`-multiplication matching `BivLPoly.mul₁`. -/
@[expose] def blpMul₁F (a : LPoly) (b : BivLPoly) : BivLPoly :=
  if b.isEmpty then [] else a.foldl (fun acc (k, c) ↦ blpAddF acc (BivLPoly.mul₁Term k c b)) []
/-- Fast `z₂`-variable `LPoly`-multiplication matching `BivLPoly.mul₂`. -/
@[expose] def blpMul₂F (a : LPoly) (b : BivLPoly) : BivLPoly :=
  if b.isEmpty then [] else a.foldl (fun acc (k, c) ↦ blpAddF acc (BivLPoly.mul₂Term k c b)) []

private theorem blpAddF_eq (a b : BivLPoly) : BivLPoly.add a b = blpAddF a b :=
  mergeAddB_eq BivKey.cmp a b
private theorem blpSubF_eq (a b : BivLPoly) : BivLPoly.sub a b = blpSubF a b :=
  blpAddF_eq a (BivLPoly.neg b)
private theorem blpMul₁F_eq (a : LPoly) (b : BivLPoly) : BivLPoly.mul₁ a b = blpMul₁F a b := by
  dsimp only [blpMul₁F]
  rcases b with _ | ⟨x, xs⟩
  · simp only [List.isEmpty_nil, ↓reduceIte]
    have h0 : ∀ (l : LPoly) (acc : BivLPoly), acc = [] →
        l.foldl (fun acc (k, c) ↦ BivLPoly.add acc (BivLPoly.mul₁Term k c [])) acc = [] := by
      intro l; induction l with
      | nil => intro acc h; exact h
      | cons y ys ih =>
        intro acc h; subst h; rw [List.foldl_cons]
        refine ih _ ?_
        change BivLPoly.add [] (if y.2 = 0 then [] else []) = []
        rw [blpAddF_eq]
        split_ifs <;> rfl
    exact h0 a [] rfl
  · simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
    suffices h : ∀ acc,
        a.foldl (fun acc (k, c) ↦ BivLPoly.add acc (BivLPoly.mul₁Term k c (x :: xs))) acc =
          a.foldl (fun acc (k, c) ↦ blpAddF acc (BivLPoly.mul₁Term k c (x :: xs))) acc from h []
    induction a with
    | nil => intro _; rfl
    | cons y _ _ => intro _; rcases y with ⟨k, c⟩; simp only [List.foldl_cons, blpAddF_eq]

private theorem blpMul₂F_eq (a : LPoly) (b : BivLPoly) : BivLPoly.mul₂ a b = blpMul₂F a b := by
  dsimp only [blpMul₂F]
  rcases b with _ | ⟨x, xs⟩
  · simp only [List.isEmpty_nil, ↓reduceIte]
    have h0 : ∀ (l : LPoly) (acc : BivLPoly), acc = [] →
        l.foldl (fun acc (k, c) ↦ BivLPoly.add acc (BivLPoly.mul₂Term k c [])) acc = [] := by
      intro l; induction l with
      | nil => intro acc h; exact h
      | cons y ys ih =>
        intro acc h; subst h; rw [List.foldl_cons]
        refine ih _ ?_
        change BivLPoly.add [] (if y.2 = 0 then [] else []) = []
        rw [blpAddF_eq]
        split_ifs <;> rfl
    exact h0 a [] rfl
  · simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
    suffices h : ∀ acc,
        a.foldl (fun acc (k, c) ↦ BivLPoly.add acc (BivLPoly.mul₂Term k c (x :: xs))) acc =
          a.foldl (fun acc (k, c) ↦ blpAddF acc (BivLPoly.mul₂Term k c (x :: xs))) acc from h []
    induction a with
    | nil => intro _; rfl
    | cons y _ _ => intro _; rcases y with ⟨k, c⟩; simp only [List.foldl_cons, blpAddF_eq]

/-- Fast `BivMod` addition matching `BivMod.add`. -/
@[expose] def bmAddF (a b : BivMod) : BivMod :=
  (blpAddF a.1 b.1, blpAddF a.2.1 b.2.1, blpAddF a.2.2.1 b.2.2.1, blpAddF a.2.2.2 b.2.2.2)
/-- Fast `BivMod` subtraction matching `BivMod.sub`. -/
@[expose] def bmSubF (a b : BivMod) : BivMod := bmAddF a (BivMod.neg b)
/-- Fast left `z₁`-variable scaling on `BivMod` matching `BivMod.smul₁`. -/
@[expose] def bmSmul₁F (a : LPoly) (b : BivMod) : BivMod :=
  (blpMul₁F a b.1, blpMul₁F a b.2.1, blpMul₁F a b.2.2.1, blpMul₁F a b.2.2.2)
/-- Fast left `z₂`-variable scaling on `BivMod` matching `BivMod.smul₂`. -/
@[expose] def bmSmul₂F (a : LPoly) (b : BivMod) : BivMod :=
  (blpMul₂F a b.1, blpMul₂F a b.2.1, blpMul₂F a b.2.2.1, blpMul₂F a b.2.2.2)
/-- Fast `z₁`-variable differential step on `BivMod` matching `BivMod.step₁`. -/
@[expose] def bmStep₁F (n : ℕ) (b : BivMod) : BivMod :=
  let zP := LPoly.term (-1) (2 * (n : ℤ) + 1); let zM := LPoly.term (-1) (-(2 * (n : ℤ) + 1))
  let tP := LPoly.ofSPoly 0 (SPoly.mono ⟨0, 1, 0, 0⟩ 2)
  let tM := LPoly.ofSPoly 0 (SPoly.mono ⟨0, 1, 0, 0⟩ (-2))
  (blpAddF (blpAddF (BivLPoly.deriv₁ b.1) (blpMul₁F zP b.1)) (blpMul₁F tP b.2.2.1),
   blpAddF (blpAddF (BivLPoly.deriv₁ b.2.1) (blpMul₁F zP b.2.1)) (blpMul₁F tP b.2.2.2),
   blpAddF (blpAddF (BivLPoly.deriv₁ b.2.2.1) (blpMul₁F zM b.2.2.1)) (blpMul₁F tM b.1),
   blpAddF (blpAddF (BivLPoly.deriv₁ b.2.2.2) (blpMul₁F zM b.2.2.2)) (blpMul₁F tM b.2.1))
/-- Fast `z₂`-variable differential step on `BivMod` matching `BivMod.step₂`. -/
@[expose] def bmStep₂F (n : ℕ) (b : BivMod) : BivMod :=
  let zP := LPoly.term (-1) (2 * (n : ℤ) + 1); let zM := LPoly.term (-1) (-(2 * (n : ℤ) + 1))
  let tP := LPoly.ofSPoly 0 (SPoly.mono ⟨0, 1, 0, 0⟩ 2)
  let tM := LPoly.ofSPoly 0 (SPoly.mono ⟨0, 1, 0, 0⟩ (-2))
  (blpAddF (blpAddF (BivLPoly.deriv₂ b.1) (blpMul₂F zP b.1)) (blpMul₂F tP b.2.1),
   blpAddF (blpAddF (BivLPoly.deriv₂ b.2.1) (blpMul₂F zM b.2.1)) (blpMul₂F tM b.1),
   blpAddF (blpAddF (BivLPoly.deriv₂ b.2.2.1) (blpMul₂F zP b.2.2.1)) (blpMul₂F tP b.2.2.2),
   blpAddF (blpAddF (BivLPoly.deriv₂ b.2.2.2) (blpMul₂F zM b.2.2.2)) (blpMul₂F tM b.2.2.1))
/-- Fast `z₁`-variable `LOp` action on `BivMod` matching `BivMod.applyOp₁`. -/
@[expose] def bmApplyOp₁F (n : ℕ) : LOp → BivMod → BivMod
  | [], _ => BivMod.zero | a :: t, b => bmAddF (bmSmul₁F a b) (bmApplyOp₁F n t (bmStep₁F n b))
/-- Fast `z₂`-variable `LOp` action on `BivMod` matching `BivMod.applyOp₂`. -/
@[expose] def bmApplyOp₂F (n : ℕ) : LOp → BivMod → BivMod
  | [], _ => BivMod.zero | a :: t, b => bmAddF (bmSmul₂F a b) (bmApplyOp₂F n t (bmStep₂F n b))

private theorem bmAddF_eq (a b : BivMod) : BivMod.add a b = bmAddF a b := by
  change (BivLPoly.add _ _, BivLPoly.add _ _, BivLPoly.add _ _, BivLPoly.add _ _) = _
  rw [blpAddF_eq, blpAddF_eq, blpAddF_eq, blpAddF_eq]; rfl
private theorem bmSubF_eq (a b : BivMod) : BivMod.sub a b = bmSubF a b := bmAddF_eq a (BivMod.neg b)
private theorem bmSmul₁F_eq (a : LPoly) (b : BivMod) : BivMod.smul₁ a b = bmSmul₁F a b := by
  change (BivLPoly.mul₁ _ _, BivLPoly.mul₁ _ _, BivLPoly.mul₁ _ _, BivLPoly.mul₁ _ _) = _
  rw [blpMul₁F_eq, blpMul₁F_eq, blpMul₁F_eq, blpMul₁F_eq]; rfl
private theorem bmSmul₂F_eq (a : LPoly) (b : BivMod) : BivMod.smul₂ a b = bmSmul₂F a b := by
  change (BivLPoly.mul₂ _ _, BivLPoly.mul₂ _ _, BivLPoly.mul₂ _ _, BivLPoly.mul₂ _ _) = _
  rw [blpMul₂F_eq, blpMul₂F_eq, blpMul₂F_eq, blpMul₂F_eq]; rfl
private theorem bmStep₁F_eq (n : ℕ) (b : BivMod) : BivMod.step₁ n b = bmStep₁F n b := by
  change (BivLPoly.add (BivLPoly.add _ (BivLPoly.mul₁ _ _)) (BivLPoly.mul₁ _ _),
      BivLPoly.add (BivLPoly.add _ (BivLPoly.mul₁ _ _)) (BivLPoly.mul₁ _ _),
      BivLPoly.add (BivLPoly.add _ (BivLPoly.mul₁ _ _)) (BivLPoly.mul₁ _ _),
      BivLPoly.add (BivLPoly.add _ (BivLPoly.mul₁ _ _)) (BivLPoly.mul₁ _ _)) = _
  simp only [blpAddF_eq, blpMul₁F_eq]; rfl
private theorem bmStep₂F_eq (n : ℕ) (b : BivMod) : BivMod.step₂ n b = bmStep₂F n b := by
  change (BivLPoly.add (BivLPoly.add _ (BivLPoly.mul₂ _ _)) (BivLPoly.mul₂ _ _),
      BivLPoly.add (BivLPoly.add _ (BivLPoly.mul₂ _ _)) (BivLPoly.mul₂ _ _),
      BivLPoly.add (BivLPoly.add _ (BivLPoly.mul₂ _ _)) (BivLPoly.mul₂ _ _),
      BivLPoly.add (BivLPoly.add _ (BivLPoly.mul₂ _ _)) (BivLPoly.mul₂ _ _)) = _
  simp only [blpAddF_eq, blpMul₂F_eq]; rfl
private theorem bmApplyOp₁F_eq (n : ℕ) : ∀ op b, BivMod.applyOp₁ n op b = bmApplyOp₁F n op b
  | [], _ => rfl
  | a :: t, b => by
    change BivMod.add (BivMod.smul₁ a b) (BivMod.applyOp₁ n t (BivMod.step₁ n b)) = _
    rw [bmAddF_eq, bmSmul₁F_eq, bmStep₁F_eq, bmApplyOp₁F_eq n t]; rfl
private theorem bmApplyOp₂F_eq (n : ℕ) : ∀ op b, BivMod.applyOp₂ n op b = bmApplyOp₂F n op b
  | [], _ => rfl
  | a :: t, b => by
    change BivMod.add (BivMod.smul₂ a b) (BivMod.applyOp₂ n t (BivMod.step₂ n b)) = _
    rw [bmAddF_eq, bmSmul₂F_eq, bmStep₂F_eq, bmApplyOp₂F_eq n t]; rfl

/-- Telescoping state tracking `(comm, base, p1, p2)` across iterated applications of `4 𝔸_μ`. -/
structure CommState where
  /-- Accumulated commutator part `commPow4`. -/
  comm : BivMod
  /-- Iterated `𝔸_μ(z₂)` action on `slepianCommBase`. -/
  base : BivMod
  /-- Iterated `𝔸_μ(z₁)` action on `P`. -/
  p1 : BivMod
  /-- Iterated `𝔸_μ(z₂)` action on `P`. -/
  p2 : BivMod

/-- Single `4 𝔸_μ` telescoping step advancing a `CommState`. -/
@[expose] def commStateStepF (n μ : ℕ) (st : CommState) : CommState :=
  let Aμ := lopSlepian4B μ
  ⟨bmAddF (bmApplyOp₁F n Aμ st.comm) st.base,
   bmApplyOp₂F n Aμ st.base,
   bmApplyOp₁F n Aμ st.p1,
   bmApplyOp₂F n Aμ st.p2⟩

/-- Initial `CommState` for iterating `4 𝔸_μ` on bivariate operator `P`. -/
@[expose] def st0 (ν₀ μ : ℕ) (useNext : Bool) (P : BivMod) : CommState :=
  ⟨BivMod.zero, BivMod.slepianCommBase ν₀ μ useNext, P, P⟩

/-- Iterated `k`-fold application of `commStateStepF`. -/
@[expose] def commStateStepN (n μ : ℕ) : ℕ → CommState → CommState
  | 0, st => st | k + 1, st => commStateStepF n μ (commStateStepN n μ k st)

/-- Extracts the commutator unit `s * dLP * st.comm + (st.p1 - st.p2)` from a `CommState`. -/
@[expose] def unitOfState (s : ℤ) (dLP : LPoly) (st : CommState) : BivMod :=
  bmAddF (BivMod.scale s (bmSmul₁F dLP st.comm)) (bmSubF st.p1 st.p2)

theorem commStateStepN_spec (n ν₀ μ : ℕ) (useNext : Bool) (P : BivMod) :
    ∀ j : ℕ,
      let st := commStateStepN n μ j (st0 ν₀ μ useNext P)
      st.comm = BivMod.commPow4 n ν₀ μ useNext j ∧
        st.base = BivMod.applyOp₂Pow n (LOp.slepian4 μ) j (BivMod.slepianCommBase ν₀ μ useNext) ∧
        st.p1 = BivMod.applyOp₁Pow n (LOp.slepian4 μ) j P ∧
        st.p2 = BivMod.applyOp₂Pow n (LOp.slepian4 μ) j P
  | 0 => ⟨rfl, rfl, rfl, rfl⟩
  | j + 1 => by
    have ih := commStateStepN_spec n ν₀ μ useNext P j
    dsimp only [commStateStepN, commStateStepF]
    refine ⟨?_, ?_, ?_, ?_⟩
    · change bmAddF (bmApplyOp₁F n (lopSlepian4B μ) _) _ =
          BivMod.add (BivMod.applyOp₁ n (LOp.slepian4 μ) _) _
      rw [← bmAddF_eq, ← bmApplyOp₁F_eq, ← lopSlepian4B_eq, ih.1, ih.2.1]
    · change bmApplyOp₂F n (lopSlepian4B μ) _ = BivMod.applyOp₂ n (LOp.slepian4 μ) _
      rw [← bmApplyOp₂F_eq, ← lopSlepian4B_eq, ih.2.1]
    · change bmApplyOp₁F n (lopSlepian4B μ) _ = BivMod.applyOp₁ n (LOp.slepian4 μ) _
      rw [← bmApplyOp₁F_eq, ← lopSlepian4B_eq, ih.2.2.1]
    · change bmApplyOp₂F n (lopSlepian4B μ) _ = BivMod.applyOp₂ n (LOp.slepian4 μ) _
      rw [← bmApplyOp₂F_eq, ← lopSlepian4B_eq, ih.2.2.2]

theorem slepianPolyCommTerm_eq_stepN (n ν₀ : ℕ) (useNext : Bool) (s : ℤ)
    (dDenom : SPoly) (P : BivMod) (c : SPoly) (μ j : ℕ) :
    slepianPolyCommTerm n ν₀ useNext s dDenom P (c, μ, j) =
      bmSmul₁F (LPoly.ofSPoly 0 c)
        (unitOfState s (LPoly.ofSPoly 0 dDenom)
          (commStateStepN n μ j (st0 ν₀ μ useNext P))) := by
  have hst := commStateStepN_spec n ν₀ μ useNext P j
  dsimp only at hst
  change BivMod.smul₁ (LPoly.ofSPoly 0 c) (BivMod.add (BivMod.scale s
      (BivMod.smul₁ (LPoly.ofSPoly 0 dDenom) (BivMod.commPow4 n ν₀ μ useNext j)))
      (BivMod.sub (BivMod.applyOp₁Pow n (LOp.slepian4 μ) j P)
        (BivMod.applyOp₂Pow n (LOp.slepian4 μ) j P))) = _
  rw [bmSmul₁F_eq, bmAddF_eq, bmSmul₁F_eq, bmSubF_eq, ← hst.1, ← hst.2.2.1, ← hst.2.2.2]
  rfl

theorem foldl_bmAddF_eq (l : List BivMod) :
    ∀ acc : BivMod, l.foldl BivMod.add acc = l.foldl bmAddF acc := by
  induction l with
  | nil => intro _; rfl
  | cons _ _ ih => intro _; simp only [List.foldl_cons, bmAddF_eq]; exact ih _

/-- Boolean equality test on `Mono4`. -/
@[expose] def m4Eq (a b : Mono4) : Bool :=
  a.g == b.g && a.t == b.t && a.p₁ == b.p₁ && a.p₂ == b.p₂

private theorem m4Eq_spec {a b : Mono4} (h : m4Eq a b = true) : a = b := by
  rcases a with ⟨g₁, t₁, p₁₁, p₂₁⟩
  rcases b with ⟨g₂, t₂, p₁₂, p₂₂⟩
  simp only [m4Eq, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩
  rfl

/-- Boolean equality test on `BivKey`. -/
@[expose] def bkEq (a b : BivKey) : Bool :=
  a.z₁Exp == b.z₁Exp && a.z₂Exp == b.z₂Exp && m4Eq a.m b.m

private theorem bkEq_spec {a b : BivKey} (h : bkEq a b = true) : a = b := by
  rcases a with ⟨z₁₁, z₂₁, m₁⟩
  rcases b with ⟨z₁₂, z₂₂, m₂⟩
  simp only [bkEq, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨rfl, rfl⟩, hm⟩
  obtain rfl := m4Eq_spec hm
  rfl

/-- Boolean equality test on `BivLPoly`. -/
@[expose] def blpEq : BivLPoly → BivLPoly → Bool
  | [], [] => true
  | (k₁, c₁) :: xs, (k₂, c₂) :: ys =>
    if bkEq k₁ k₂ && c₁ == c₂ then blpEq xs ys else false
  | _, _ => false

private theorem blpEq_spec : ∀ {a b : BivLPoly}, blpEq a b = true → a = b
  | [], [], _ => rfl
  | _ :: _, [], h => by simp [blpEq] at h
  | [], _ :: _, h => by simp [blpEq] at h
  | (k₁, c₁) :: xs, (k₂, c₂) :: ys, h => by
    simp only [blpEq, Bool.and_eq_true, beq_iff_eq] at h
    split_ifs at h with hk
    rcases hk with ⟨hk, rfl⟩
    obtain rfl := bkEq_spec hk
    rw [blpEq_spec h]

/-- Boolean equality test on `BivMod`. -/
@[expose] def bmEq (a b : BivMod) : Bool :=
  blpEq a.1 b.1 && blpEq a.2.1 b.2.1 && blpEq a.2.2.1 b.2.2.1 && blpEq a.2.2.2 b.2.2.2

theorem bmEq_spec (a b : BivMod) (h : bmEq a b = true) : a = b := by
  rcases a with ⟨a₁, a₂, a₃, a₄⟩
  rcases b with ⟨b₁, b₂, b₃, b₄⟩
  simp only [bmEq, Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩
  rw [blpEq_spec h₁, blpEq_spec h₂, blpEq_spec h₃, blpEq_spec h₄]

/-- Boolean equality test on `CommState`. -/
@[expose] def commStateEq (a b : CommState) : Bool :=
  bmEq a.comm b.comm && bmEq a.base b.base && bmEq a.p1 b.p1 && bmEq a.p2 b.p2

theorem commStateEq_spec (a b : CommState) (h : commStateEq a b = true) : a = b := by
  rcases a with ⟨c₁, b₁, p₁₁, p₂₁⟩
  rcases b with ⟨c₂, b₂, p₁₂, p₂₂⟩
  simp only [commStateEq, Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨hc, hb⟩, hp₁⟩, hp₂⟩
  rw [bmEq_spec _ _ hc, bmEq_spec _ _ hb, bmEq_spec _ _ hp₁, bmEq_spec _ _ hp₂]

/-- Exact symbolic commutator `[4 𝔸₁, K₄]` in `BivMod` for the Section 5.4 discrepancy disproof. -/
theorem ex4_a1_comm_eq :
    slepianPolyComm 2 3 true 1 dDenom₄ ex4PertBiv [(SPoly.const 1, 1, 1)] =
      ([(⟨-3,-1,⟨2,6,1,0⟩⟩,-2580480), (⟨-3,-1,⟨2,12,0,0⟩⟩,-1209600), (⟨-1,-3,⟨2,6,1,0⟩⟩,2580480),
       (⟨-1,-3,⟨2,12,0,0⟩⟩,1209600)], [(⟨-3,-2,⟨2,11,0,0⟩⟩,7257600), (⟨-1,-4,⟨2,5,1,0⟩⟩,-15482880),
       (⟨-1,-4,⟨2,11,0,0⟩⟩,-7257600), (⟨-1,-2,⟨0,5,1,0⟩⟩,7741440), (⟨-1,-2,⟨2,5,0,1⟩⟩,147456),
       (⟨-1,-2,⟨2,7,1,0⟩⟩,1290240), (⟨-1,-2,⟨2,13,0,0⟩⟩,151200)], [(⟨-4,-1,⟨2,5,1,0⟩⟩,15482880),
       (⟨-4,-1,⟨2,11,0,0⟩⟩,7257600), (⟨-2,-3,⟨2,11,0,0⟩⟩,-7257600), (⟨-2,-1,⟨0,5,1,0⟩⟩,-7741440),
       (⟨-2,-1,⟨2,5,0,1⟩⟩,-147456), (⟨-2,-1,⟨2,7,1,0⟩⟩,-1290240), (⟨-2,-1,⟨2,13,0,0⟩⟩,-151200)],
       [(⟨-4,-2,⟨2,10,0,0⟩⟩,-43545600), (⟨-2,-4,⟨2,10,0,0⟩⟩,43545600)]) := by
  change BivMod.add BivMod.zero (slepianPolyCommTerm 2 3 true 1 dDenom₄ ex4PertBiv
    (SPoly.const 1, 1, 1)) = _
  rw [bmAddF_eq, slepianPolyCommTerm_eq_stepN, dDenom₄_def, ex4PertBiv_def]
  rfl

end Papers.arxiv_2107_00688
