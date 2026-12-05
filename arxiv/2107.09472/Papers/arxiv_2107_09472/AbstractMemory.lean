module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Franceschino, David Pichardie,
   Jean-Pierre Talpin, "Verified Functional Programming of an Abstract Interpreter",
   arXiv:2107.09472, https://arxiv.org/abs/2107.09472, DOI:
   https://doi.org/10.1007/978-3-030-88806-0_6. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Order.WithBot
public import Papers.arxiv_2107_09472.AbstractDomain

/-!
# Weakly-Relational Abstract Memory, Forward and Backward Expression Analysis

Formalizes Section 7 of Lucas Franceschino, David Pichardie, and Jean-Pierre Talpin,
*Verified Functional Programming of an Abstract Interpreter* (`arXiv:2107.09472`,
`main.tex:1225-1478`).

## Main definitions

* `Papers.arxiv_2107_09472.AMem`: Bottom-lifted abstract memory `WithBot (Mem α)`
  (`amem`, `main.tex:1243`), reusing Mathlib's `WithBot`.
* `Papers.arxiv_2107_09472.amemUpdate`, `amemGet`, `memFold`, `memMapI`, `memMap1`, `memMap2`:
  Abstract memory map operations (`main.tex:1244-1260, 1316`).
* `Papers.arxiv_2107_09472.instAbsLatticeAMem` and `instAdomAMem`: Weakly-relational lattice
  (smashing any map with a bottom entry to `⊥`) and abstract domain instances
  (`amem_lat`, `amem_adom`, `main.tex:1261-1278`).
* `Papers.arxiv_2107_09472.asemExpr`: Forward abstract expression semantics
  (`asem_expr`, `main.tex:1317-1321`).
* `Papers.arxiv_2107_09472.backwardAsem` and `backwardAsemFp`: Single-step and iterated
  backward expression analysis (`backward_asem`, `backward_asem_fp`,
  `main.tex:1377-1391, 1453-1458`).
* `Papers.arxiv_2107_09472.instMemAdomAMem`: `MemAdom` instance for `AMem α`
  (`amemory_mem_adom`, `main.tex:1472-1477`).

## Main results

* `Papers.arxiv_2107_09472.asemExpr_sound`: Soundness of forward expression analysis
  (`main.tex:1318`).
* `Papers.arxiv_2107_09472.backwardAsem_le` and `backwardAsem_sound`: Decreasingness and
  soundness of single-step backward expression analysis (`main.tex:1378-1380`).
* `Papers.arxiv_2107_09472.backwardAsemFp_le`, `backwardAsemFp_fix`, `backwardAsemFp_sound`:
  Decreasingness, fixpoint property, and soundness of iterated backward expression analysis
  (`main.tex:1454-1455`).
-/

public section

namespace Papers.arxiv_2107_09472

universe u v w

/-- Abstract memory: either unreachable (`⊥`) or a map from `VarName` to abstract values
(`amem 'a`, `main.tex:1243`), reusing Mathlib's `WithBot`. -/
abbrev AMem (α : Type u) : Type u :=
  WithBot (Mem α)

/-- Decidable pointwise order on `Mem α`. -/
instance instDecidableLEMem {α : Type u} [LE α] [DecidableLE α] : DecidableLE (Mem α) :=
  fun m0 m1 ↦ instDecidableForallVarName (P := fun v ↦ m0 v ≤ m1 v)

/-- Decidable order on `AMem α`. -/
instance instDecidableLEAMem {α : Type u} [LE α] [DecidableLE α] : DecidableLE (AMem α) :=
  fun x y ↦
    match x, y with
    | ⊥, _ => isTrue _root_.bot_le
    | some mx, ⊥ => isFalse (WithBot.not_coe_le_bot mx)
    | some mx, some my =>
        decidable_of_iff (mx ≤ my) WithBot.coe_le_coe.symm

/-- Decidable equality on `Mem α`. -/
instance instDecidableEqMem {α : Type u} [DecidableEq α] : DecidableEq (Mem α) :=
  fun m0 m1 ↦
    decidable_of_iff (∀ v : VarName, m0 v = m1 v)
      ⟨fun h ↦ funext h, fun h v ↦ congrFun h v⟩

/-- Decidable equality on `AMem α`. -/
instance instDecidableEqAMem {α : Type u} [DecidableEq α] : DecidableEq (AMem α) :=
  inferInstanceAs (DecidableEq (Option (Mem α)))

/-- Lookup in a memory map (`get'`, `main.tex:1244`). -/
def memGet {α : Type u} (m : Mem α) (v : VarName) : α :=
  m v

/-- Fold a binary function over the 4 IMP variables (`fold`, `main.tex:1244`). -/
def memFold {α : Type u} (f : α → α → α) (m : Mem α) : α :=
  f (f (f (m .VA) (m .VB)) (m .VC)) (m .VD)

/-- Indexed map over a memory (`mapi`, `main.tex:1245`). -/
def memMapI {α : Type u} {β : Type v} (f : VarName → α → β) (m : Mem α) : Mem β :=
  fun v ↦ f v (m v)

/-- Unary map over a memory (`map1`, `main.tex:1246`). -/
def memMap1 {α : Type u} {β : Type v} (f : α → β) (m : Mem α) : Mem β :=
  memMapI (fun _ ↦ f) m

/-- Binary pointwise map over two memories (`map2`, `main.tex:1247`). -/
def memMap2 {α : Type u} {β : Type v} {γ : Type w}
    (f : α → β → γ) (m0 : Mem α) (m1 : Mem β) : Mem γ :=
  fun v ↦ f (m0 v) (m1 v)

@[simp]
theorem memMapI_apply {α : Type u} {β : Type v} (f : VarName → α → β) (m : Mem α)
    (v : VarName) : memMapI f m v = f v (m v) := by
  rfl

@[simp]
theorem memMap1_apply {α : Type u} {β : Type v} (f : α → β) (m : Mem α) (v : VarName) :
    memMap1 f m v = f (m v) := by
  rfl

@[simp]
theorem memMap2_apply {α : Type u} {β : Type v} {γ : Type w}
    (f : α → β → γ) (m0 : Mem α) (m1 : Mem β) (v : VarName) :
    memMap2 f m0 m1 v = f (m0 v) (m1 v) := by
  rfl

/-- Update a single variable in an abstract memory (`amem_update`, `main.tex:1258-1260`). -/
def amemUpdate {α : Type u} (k : VarName) (v : α) : AMem α → AMem α
  | ⊥ => ⊥
  | (mp : Mem α) => (memMapI (fun k' v' ↦ if k' = k then v else v') mp : AMem α)

@[simp]
theorem amemUpdate_bot {α : Type u} (k : VarName) (v : α) :
    amemUpdate k v (⊥ : AMem α) = ⊥ := by
  rfl

@[simp]
theorem amemUpdate_coe {α : Type u} (k : VarName) (v : α) (mp : Mem α) :
    amemUpdate k v (mp : AMem α) =
      (memMapI (fun k' v' ↦ if k' = k then v else v') mp : AMem α) := by
  rfl

/-- Lookup in a non-bottom abstract memory (`get`, `main.tex:1316`). -/
def amemGet {α : Type u} : (m : AMem α) → m ≠ ⊥ → VarName → α
  | ⊥, h, _ => absurd rfl h
  | (mp : Mem α), _, v => memGet mp v

@[simp]
theorem amemGet_coe {α : Type u} (mp : Mem α) (h : (mp : AMem α) ≠ ⊥) (v : VarName) :
    amemGet (mp : AMem α) h v = mp v := by
  rfl

theorem memFold_or_eq_true_iff (m : Mem Bool) :
    memFold (· || ·) m = true ↔ ∃ v : VarName, m v = true := by
  unfold memFold
  simp only [Bool.or_eq_true]
  constructor
  · rintro (((h | h) | h) | h)
    · exact ⟨.VA, h⟩
    · exact ⟨.VB, h⟩
    · exact ⟨.VC, h⟩
    · exact ⟨.VD, h⟩
  · rintro ⟨v, hv⟩
    cases v <;> simp [hv]

/-- Weakly-relational join on `AMem α`. -/
def amemJoin {α : Type u} [PartialOrder α] [AbsLattice α] : AMem α → AMem α → AMem α
  | ⊥, y => y
  | x, ⊥ => x
  | (mx : Mem α), (my : Mem α) => (memMap2 AbsLattice.join mx my : AMem α)

/-- Weakly-relational smashing meet on `AMem α`: returns `⊥` if any variable entry is `≤ bot`. -/
def amemMeet {α : Type u} [PartialOrder α] [DecidableLE α] [AbsLattice α] :
    AMem α → AMem α → AMem α
  | (mx : Mem α), (my : Mem α) =>
      let m := memMap2 AbsLattice.meet mx my
      if memFold (· || ·) (memMapI (fun _ v ↦ decide (v ≤ AbsLattice.bot)) m) then ⊥
      else (m : AMem α)
  | _, _ => ⊥

/-- Weakly-relational lattice instance on `AMem α` (`amem_lat`, `main.tex:1261-1270`). -/
instance instAbsLatticeAMem {α : Type u} [PartialOrder α] [DecidableLE α] [AbsLattice α] :
    AbsLattice (AMem α) where
  join := amemJoin
  meet := amemMeet
  bot := ⊥
  top := ((fun _ ↦ AbsLattice.top) : Mem α)
  le_join_left x y := by
    cases x using WithBot.recBotCoe with
    | bot => exact _root_.bot_le
    | coe mx =>
      cases y using WithBot.recBotCoe with
      | bot => exact le_rfl
      | coe my =>
        exact WithBot.coe_le_coe.mpr (fun v ↦ AbsLattice.le_join_left (mx v) (my v))
  le_join_right x y := by
    cases x using WithBot.recBotCoe with
    | bot => exact le_rfl
    | coe mx =>
      cases y using WithBot.recBotCoe with
      | bot => exact _root_.bot_le
      | coe my =>
        exact WithBot.coe_le_coe.mpr (fun v ↦ AbsLattice.le_join_right (mx v) (my v))
  meet_le_left x y := by
    cases x using WithBot.recBotCoe with
    | bot => exact _root_.bot_le
    | coe mx =>
      cases y using WithBot.recBotCoe with
      | bot => exact _root_.bot_le
      | coe my =>
        unfold amemMeet
        dsimp only
        split_ifs
        · exact _root_.bot_le
        · exact WithBot.coe_le_coe.mpr (fun v ↦ AbsLattice.meet_le_left (mx v) (my v))
  meet_le_right x y := by
    cases x using WithBot.recBotCoe with
    | bot => exact _root_.bot_le
    | coe mx =>
      cases y using WithBot.recBotCoe with
      | bot => exact _root_.bot_le
      | coe my =>
        unfold amemMeet
        dsimp only
        split_ifs
        · exact _root_.bot_le
        · exact WithBot.coe_le_coe.mpr (fun v ↦ AbsLattice.meet_le_right (mx v) (my v))
  bot_le _ := _root_.bot_le
  le_top x := by
    cases x using WithBot.recBotCoe with
    | bot => exact _root_.bot_le
    | coe mx =>
      exact WithBot.coe_le_coe.mpr (fun v ↦ AbsLattice.le_top (mx v))

@[simp]
theorem absLattice_bot_amem {α : Type u} [PartialOrder α] [DecidableLE α] [AbsLattice α] :
    (AbsLattice.bot : AMem α) = ⊥ := by
  rfl

@[simp]
theorem absLattice_top_amem {α : Type u} [PartialOrder α] [DecidableLE α] [AbsLattice α] :
    (AbsLattice.top : AMem α) = ((fun _ ↦ AbsLattice.top) : Mem α) := by
  rfl

@[simp]
theorem absLattice_join_amem_coe {α : Type u} [PartialOrder α] [DecidableLE α] [AbsLattice α]
    (mx my : Mem α) :
    AbsLattice.join (mx : AMem α) (my : AMem α) = (memMap2 AbsLattice.join mx my : AMem α) := by
  rfl

/-- Concretization of an abstract memory (`amem_adom.gamma`, `main.tex:1273`). -/
def amemGamma {α : Type u} {C : Type v} [PartialOrder α] [AbsLattice α] [Adom α C] :
    AMem α → Set (Mem C)
  | ⊥ => ∅
  | some mAbs => { m | ∀ v : VarName, m v ∈ Adom.gamma (mAbs v) }

@[simp]
theorem amemGamma_bot {α : Type u} {C : Type v} [PartialOrder α] [AbsLattice α] [Adom α C] :
    amemGamma (α := α) (C := C) ⊥ = ∅ := by
  rfl

theorem mem_amemGamma_coe {α : Type u} {C : Type v} [PartialOrder α] [AbsLattice α] [Adom α C]
    {mAbs : Mem α} {m : Mem C} :
    m ∈ amemGamma (mAbs : AMem α) ↔ ∀ v : VarName, m v ∈ Adom.gamma (mAbs v) := by
  rfl

/-- Pointwise widening on abstract memories (`amem_adom.widen`, `main.tex:1274-1275`). -/
def amemWiden {α : Type u} {C : Type v} [PartialOrder α] [AbsLattice α] [Adom α C] :
    AMem α → AMem α → AMem α
  | ⊥, y => y
  | x, ⊥ => x
  | (mx : Mem α), (my : Mem α) => (memMap2 Adom.widen mx my : AMem α)

/-- Order measure on abstract memories summing component ranks (`amem_adom.order_measure`,
`main.tex:1276-1278`). -/
def amemMeasure {α : Type u} {C : Type v} [PartialOrder α] [AbsLattice α] [Adom α C] :
    OrderMeasure (AMem α) where
  rank x :=
    match x with
    | ⊥ => 0
    | (mAbs : Mem α) => 1 + memFold (· + ·) (memMap1 (Adom.orderMeasure (α := α)).rank mAbs)
  maxRank := 1 + (Adom.orderMeasure (α := α)).maxRank * 4
  rank_strictMono x y hle hne := by
    cases x using WithBot.recBotCoe with
    | bot =>
      cases y using WithBot.recBotCoe with
      | bot => exact absurd rfl hne
      | coe my =>
        change 0 < 1 + memFold (· + ·) (memMap1 (Adom.orderMeasure (α := α)).rank my)
        omega
    | coe mx =>
      cases y using WithBot.recBotCoe with
      | bot => exact absurd hle (WithBot.not_coe_le_bot mx)
      | coe my =>
        have hpw : ∀ v : VarName, mx v ≤ my v := WithBot.coe_le_coe.mp hle
        have hle_rank : ∀ v : VarName,
            Adom.orderMeasure.rank (mx v) ≤ Adom.orderMeasure.rank (my v) := by
          intro v
          by_cases heq : mx v = my v
          · rw [heq]
          · exact le_of_lt (Adom.orderMeasure.rank_strictMono (hpw v) heq)
        have hex_ne : ∃ v : VarName, mx v ≠ my v := by
          by_contra h
          push Not at h
          exact hne (congrArg WithBot.some (funext h))
        rcases hex_ne with ⟨v0, hv0⟩
        have hlt0 : Adom.orderMeasure.rank (mx v0) < Adom.orderMeasure.rank (my v0) :=
          Adom.orderMeasure.rank_strictMono (hpw v0) hv0
        have hA := hle_rank .VA
        have hB := hle_rank .VB
        have hC := hle_rank .VC
        have hD := hle_rank .VD
        change 1 + (((Adom.orderMeasure.rank (mx .VA) + Adom.orderMeasure.rank (mx .VB)) +
            Adom.orderMeasure.rank (mx .VC)) + Adom.orderMeasure.rank (mx .VD)) <
          1 + (((Adom.orderMeasure.rank (my .VA) + Adom.orderMeasure.rank (my .VB)) +
            Adom.orderMeasure.rank (my .VC)) + Adom.orderMeasure.rank (my .VD))
        cases v0 <;> omega
  rank_lt_max x := by
    cases x using WithBot.recBotCoe with
    | bot =>
      change 0 < 1 + (Adom.orderMeasure (α := α)).maxRank * 4
      omega
    | coe mx =>
      have hA := (Adom.orderMeasure (α := α)).rank_lt_max (mx .VA)
      have hB := (Adom.orderMeasure (α := α)).rank_lt_max (mx .VB)
      have hC := (Adom.orderMeasure (α := α)).rank_lt_max (mx .VC)
      have hD := (Adom.orderMeasure (α := α)).rank_lt_max (mx .VD)
      change 1 + (((Adom.orderMeasure.rank (mx .VA) + Adom.orderMeasure.rank (mx .VB)) +
          Adom.orderMeasure.rank (mx .VC)) + Adom.orderMeasure.rank (mx .VD)) <
        1 + (Adom.orderMeasure (α := α)).maxRank * 4
      omega

/-- Abstract domain instance for weakly-relational abstract memories
(`amem_adom`, `main.tex:1271-1278`). -/
instance instAdomAMem {α : Type u} {C : Type v} [PartialOrder α] [DecidableLE α]
    [AbsLattice α] [Adom α C] : Adom (AMem α) (Mem C) where
  gamma := amemGamma
  gamma_mono x y hle m hm := by
    cases x using WithBot.recBotCoe with
    | bot => cases hm
    | coe mx =>
      cases y using WithBot.recBotCoe with
      | bot => exact absurd hle (WithBot.not_coe_le_bot mx)
      | coe my =>
        have hpw : ∀ v : VarName, mx v ≤ my v := WithBot.coe_le_coe.mp hle
        rw [mem_amemGamma_coe] at hm ⊢
        intro v
        exact Adom.gamma_mono (hpw v) (hm v)
  widen := amemWiden
  le_widen_left x y := by
    cases x using WithBot.recBotCoe with
    | bot => exact _root_.bot_le
    | coe mx =>
      cases y using WithBot.recBotCoe with
      | bot => exact le_rfl
      | coe my =>
        exact WithBot.coe_le_coe.mpr (fun v ↦ Adom.le_widen_left (mx v) (my v))
  le_widen_right x y := by
    cases x using WithBot.recBotCoe with
    | bot => exact le_rfl
    | coe mx =>
      cases y using WithBot.recBotCoe with
      | bot => exact _root_.bot_le
      | coe my =>
        exact WithBot.coe_le_coe.mpr (fun v ↦ Adom.le_widen_right (mx v) (my v))
  orderMeasure := amemMeasure
  meet_law x y m hm := by
    rcases hm with ⟨hmx, hmy⟩
    cases x using WithBot.recBotCoe with
    | bot => cases hmx
    | coe mx =>
      cases y using WithBot.recBotCoe with
      | bot => cases hmy
      | coe my =>
        rw [mem_amemGamma_coe] at hmx hmy
        have hmeet : ∀ v : VarName, m v ∈ Adom.gamma (AbsLattice.meet (mx v) (my v)) :=
          fun v ↦ Adom.meet_law (mx v) (my v) ⟨hmx v, hmy v⟩
        change m ∈ amemGamma (amemMeet (mx : AMem α) (my : AMem α))
        unfold amemMeet
        dsimp only
        split_ifs with hbot
        · exfalso
          rw [memFold_or_eq_true_iff] at hbot
          rcases hbot with ⟨v, hv⟩
          have hle : AbsLattice.meet (mx v) (my v) ≤ AbsLattice.bot := by
            simpa using of_decide_eq_true hv
          exact Adom.not_mem_gamma_of_le_bot hle (hmeet v)
        · rw [mem_amemGamma_coe]
          exact hmeet
  bot_law m hm := by
    cases hm
  top_law m := by
    change ∀ v : VarName, m v ∈ Adom.gamma (AbsLattice.top : α)
    intro v
    exact Adom.top_law (m v)

@[simp]
theorem adom_gamma_amem {α : Type u} {C : Type v} [PartialOrder α] [DecidableLE α]
    [AbsLattice α] [Adom α C] (m : AMem α) : Adom.gamma m = amemGamma m := by
  rfl

/-- Forward abstract expression semantics (`asem_expr`, `main.tex:1317-1321`). -/
def asemExpr {M : ℕ} [NeZero M] {α : Type u} [PartialOrder α] [DecidableLE α]
    [AbsLattice α] [Adom α (IntM M)] [NumAdom M α] (m0 : AMem α) (e : Expr M) : α :=
  if h : m0 ≤ AbsLattice.bot then
    AbsLattice.bot
  else
    match e with
    | .const x => NumAdom.beta x
    | .unknown => AbsLattice.top
    | .var v => amemGet m0 (fun hbot ↦ h (by rw [hbot, absLattice_bot_amem])) v
    | .binOp op x y => NumAdom.abstractBinOp M op (asemExpr m0 x) (asemExpr m0 y)

theorem asemExpr_const_of_not_le_bot {M : ℕ} [NeZero M] {α : Type u} [PartialOrder α]
    [DecidableLE α] [AbsLattice α] [Adom α (IntM M)] [NumAdom M α] {m0 : AMem α}
    (h : ¬ m0 ≤ AbsLattice.bot) (x : IntM M) :
    asemExpr m0 (.const x) = NumAdom.beta x := by
  unfold asemExpr
  simp only [h, ↓reduceDIte]

/-- Soundness of forward expression analysis (`asem_expr` refinement, `main.tex:1318`). -/
theorem asemExpr_sound {M : ℕ} [NeZero M] {α : Type u} [PartialOrder α] [DecidableLE α]
    [AbsLattice α] [Adom α (IntM M)] [NumAdom M α] (m0 : AMem α) (e : Expr M) :
    ∀ {m : Mem (IntM M)}, m ∈ Adom.gamma m0 → osemExpr m e ⊆ Adom.gamma (asemExpr m0 e) := by
  induction e with
  | const x =>
    intro m hm v hv
    unfold asemExpr
    split_ifs with hbot
    · exact absurd hm (Adom.not_mem_gamma_of_le_bot hbot)
    · rw [osemExpr_const, Set.mem_singleton_iff] at hv
      subst hv
      exact NumAdom.beta_sound v
  | var w =>
    intro m hm v hv
    unfold asemExpr
    split_ifs with hbot
    · exact absurd hm (Adom.not_mem_gamma_of_le_bot hbot)
    · rw [osemExpr_var, Set.mem_singleton_iff] at hv
      subst hv
      cases m0 using WithBot.recBotCoe with
      | bot => exact absurd le_rfl hbot
      | coe mp =>
        rw [adom_gamma_amem, mem_amemGamma_coe] at hm
        simpa using hm w
  | unknown =>
    intro m hm v _
    unfold asemExpr
    split_ifs with hbot
    · exact absurd hm (Adom.not_mem_gamma_of_le_bot hbot)
    · exact Adom.top_law v
  | binOp op ex ey ihx ihy =>
    intro m hm v hv
    unfold asemExpr
    split_ifs with hbot
    · exact absurd hm (Adom.not_mem_gamma_of_le_bot hbot)
    · rw [osemExpr_binOp] at hv
      rcases hv with ⟨vx, hvx, vy, hvy, rfl⟩
      exact NumAdom.abstractBinOp_sound op (asemExpr m0 ex) (asemExpr m0 ey)
        ⟨vx, ihx hm hvx, vy, ihy hm hvy, rfl⟩

/-- Single-step backward expression analysis (`backward_asem`, `main.tex:1377-1391`). -/
def backwardAsem {M : ℕ} [NeZero M] {α : Type u} [PartialOrder α] [DecidableLE α]
    [AbsLattice α] [Adom α (IntM M)] [NumAdom M α]
    (e : Expr M) (rAbs : α) (m0 : AMem α) : AMem α :=
  if h : m0 ≤ AbsLattice.bot then
    AbsLattice.bot
  else
    match e with
    | .const x => if NumAdom.cgamma rAbs x then m0 else AbsLattice.bot
    | .unknown => m0
    | .var v =>
        let xAbs := AbsLattice.meet rAbs
          (amemGet m0 (fun hbot ↦ h (by rw [hbot, absLattice_bot_amem])) v)
        if xAbs ≤ AbsLattice.bot then ⊥ else amemUpdate v xAbs m0
    | .binOp op ex ey =>
        let (xAbs, yAbs) :=
          NumAdom.backwardAbstractBinOp M op (asemExpr m0 ex) (asemExpr m0 ey) rAbs
        AbsLattice.meet (backwardAsem ex xAbs m0) (backwardAsem ey yAbs m0)

/-- `backwardAsem` is decreasing in the abstract memory order (`main.tex:1378`). -/
theorem backwardAsem_le {M : ℕ} [NeZero M] {α : Type u} [PartialOrder α] [DecidableLE α]
    [AbsLattice α] [Adom α (IntM M)] [NumAdom M α]
    (e : Expr M) (rAbs : α) (m0 : AMem α) :
    backwardAsem e rAbs m0 ≤ m0 := by
  induction e generalizing rAbs with
  | const x =>
    unfold backwardAsem
    dsimp only
    split_ifs
    · exact AbsLattice.bot_le m0
    · exact le_rfl
    · exact AbsLattice.bot_le m0
  | unknown =>
    unfold backwardAsem
    dsimp only
    split_ifs
    · exact AbsLattice.bot_le m0
    · exact le_rfl
  | var v =>
    unfold backwardAsem
    dsimp only
    split_ifs with hbot hxbot
    · exact AbsLattice.bot_le m0
    · exact _root_.bot_le
    · cases m0 using WithBot.recBotCoe with
      | bot => exact absurd le_rfl hbot
      | coe mp =>
        rw [amemUpdate_coe, WithBot.coe_le_coe]
        intro w
        dsimp only [memMapI]
        split_ifs with hwk
        · subst hwk
          simpa using AbsLattice.meet_le_right rAbs (mp w)
        · exact le_rfl
  | binOp op ex ey ihx _ =>
    unfold backwardAsem
    dsimp only
    split_ifs with hbot
    · exact AbsLattice.bot_le m0
    · exact (AbsLattice.meet_le_left _ _).trans (ihx _)

/-- Soundness of single-step backward expression analysis (`main.tex:1379-1380`). -/
theorem backwardAsem_sound {M : ℕ} [NeZero M] {α : Type u} [PartialOrder α] [DecidableLE α]
    [AbsLattice α] [Adom α (IntM M)] [NumAdom M α]
    (e : Expr M) (rAbs : α) (m0 : AMem α) :
    ∀ {m : Mem (IntM M)} {v : IntM M},
      v ∈ Adom.gamma rAbs → m ∈ Adom.gamma m0 → v ∈ osemExpr m e →
      m ∈ Adom.gamma (backwardAsem e rAbs m0) := by
  induction e generalizing rAbs with
  | const x =>
    intro m v hr hm hv
    rw [osemExpr_const, Set.mem_singleton_iff] at hv
    subst hv
    unfold backwardAsem
    dsimp only
    split_ifs with hbot hcg
    · exact absurd hm (Adom.not_mem_gamma_of_le_bot hbot)
    · exact hm
    · exact absurd ((NumAdom.cgamma_iff rAbs v).mpr hr) hcg
  | unknown =>
    intro m v _ hm _
    unfold backwardAsem
    dsimp only
    split_ifs with hbot
    · exact absurd hm (Adom.not_mem_gamma_of_le_bot hbot)
    · exact hm
  | var w =>
    intro m v hr hm hv
    rw [osemExpr_var, Set.mem_singleton_iff] at hv
    subst hv
    unfold backwardAsem
    dsimp only
    split_ifs with hbot hxbot
    · exact absurd hm (Adom.not_mem_gamma_of_le_bot hbot)
    · cases m0 using WithBot.recBotCoe with
      | bot => exact absurd le_rfl hbot
      | coe mp =>
        rw [adom_gamma_amem, mem_amemGamma_coe] at hm
        have hmw : m w ∈ Adom.gamma (AbsLattice.meet rAbs (mp w)) :=
          Adom.meet_law rAbs (mp w) ⟨hr, hm w⟩
        have hxbot' : AbsLattice.meet rAbs (mp w) ≤ AbsLattice.bot := by
          simpa using hxbot
        exact absurd hmw (Adom.not_mem_gamma_of_le_bot hxbot')
    · cases m0 using WithBot.recBotCoe with
      | bot => exact absurd le_rfl hbot
      | coe mp =>
        rw [amemUpdate_coe, adom_gamma_amem, mem_amemGamma_coe]
        rw [adom_gamma_amem, mem_amemGamma_coe] at hm
        intro u
        dsimp only [memMapI]
        split_ifs with huw
        · subst huw
          simpa using Adom.meet_law rAbs (mp u) ⟨hr, hm u⟩
        · exact hm u
  | binOp op ex ey ihx ihy =>
    intro m v hr hm hv
    unfold backwardAsem
    dsimp only
    split_ifs with hbot
    · exact absurd hm (Adom.not_mem_gamma_of_le_bot hbot)
    · rw [osemExpr_binOp] at hv
      rcases hv with ⟨vx, hvx, vy, hvy, rfl⟩
      have hvx' : vx ∈ Adom.gamma (asemExpr m0 ex) := asemExpr_sound m0 ex hm hvx
      have hvy' : vy ∈ Adom.gamma (asemExpr m0 ey) := asemExpr_sound m0 ey hm hvy
      have hback :=
        (isSoundBackwardOp_iff.mp (NumAdom.backwardAbstractBinOp_sound op))
          (asemExpr m0 ex) (asemExpr m0 ey) rAbs vx vy hvx' hvy' hr
      exact Adom.meet_law _ _ ⟨ihx _ hback.1 hm hvx, ihy _ hback.2 hm hvy⟩

/-- Iterated backward expression analysis via `prefixpoint` (`backward_asem_fp`,
`main.tex:1453-1458`). -/
def backwardAsemFp {M : ℕ} [NeZero M] {α : Type u} [PartialOrder α] [DecidableLE α]
    [AbsLattice α] [Adom α (IntM M)] [NumAdom M α]
    (e : Expr M) (rAbs : α) (m0 : AMem α) : AMem α :=
  prefixpoint Adom.orderMeasure (backwardAsem e rAbs) (backwardAsem_le e rAbs) m0

theorem backwardAsemFp_le {M : ℕ} [NeZero M] {α : Type u} [PartialOrder α] [DecidableLE α]
    [AbsLattice α] [Adom α (IntM M)] [NumAdom M α]
    (e : Expr M) (rAbs : α) (m0 : AMem α) :
    backwardAsemFp e rAbs m0 ≤ m0 :=
  prefixpoint_le Adom.orderMeasure (backwardAsem e rAbs) (backwardAsem_le e rAbs) m0

theorem backwardAsemFp_fix {M : ℕ} [NeZero M] {α : Type u} [PartialOrder α] [DecidableLE α]
    [AbsLattice α] [Adom α (IntM M)] [NumAdom M α]
    (e : Expr M) (rAbs : α) (m0 : AMem α) :
    backwardAsem e rAbs (backwardAsemFp e rAbs m0) = backwardAsemFp e rAbs m0 :=
  prefixpoint_fix Adom.orderMeasure (backwardAsem e rAbs) (backwardAsem_le e rAbs) m0

/-- Soundness of iterated backward expression analysis (`main.tex:1454-1455`). -/
theorem backwardAsemFp_sound {M : ℕ} [NeZero M] {α : Type u} [PartialOrder α] [DecidableLE α]
    [AbsLattice α] [Adom α (IntM M)] [NumAdom M α]
    (e : Expr M) (rAbs : α) (m0 : AMem α) :
    ∀ {m : Mem (IntM M)} {v : IntM M},
      v ∈ Adom.gamma rAbs → m ∈ Adom.gamma m0 → v ∈ osemExpr m e →
      m ∈ Adom.gamma (backwardAsemFp e rAbs m0) := by
  let t (a b : AMem α) : Prop :=
    ∀ (m : Mem (IntM M)) (v : IntM M),
      v ∈ Adom.gamma rAbs → m ∈ Adom.gamma a → v ∈ osemExpr m e → m ∈ Adom.gamma b
  have htrans : ∀ ⦃a b c : AMem α⦄, t a b → t b c → t a c :=
    fun _ _ _ hab hbc m v hr ha hv ↦ hbc m v hr (hab m v hr ha hv) hv
  have hstep : ∀ a : AMem α, t a (backwardAsem e rAbs a) :=
    fun a _ _ hr ha hv ↦ backwardAsem_sound e rAbs a hr ha hv
  have hrel : t m0 (backwardAsemFp e rAbs m0) :=
    prefixpoint_rel Adom.orderMeasure t htrans (backwardAsem e rAbs)
      (backwardAsem_le e rAbs) hstep m0
  intro m v hr hm hv
  exact hrel m v hr hm hv

/-- Memory abstract domain instance for `AMem α` over any numerical abstract domain `NumAdom M α`
(`amemory_mem_adom`, `main.tex:1472-1477`). -/
instance instMemAdomAMem {M : ℕ} [NeZero M] {α : Type u} [PartialOrder α] [DecidableLE α]
    [AbsLattice α] [Adom α (IntM M)] [NumAdom M α] : MemAdom M (AMem α) where
  assumeOp mAbs e :=
    AbsLattice.join (backwardAsemFp e (NumAdom.gt0 M) mAbs)
      (backwardAsemFp e (NumAdom.lt0 M) mAbs)
  assumeOp_sound mAbs e m0 hm0 mf hmf := by
    rw [mem_osemStmt_assume] at hmf
    rcases hmf with ⟨rfl, x, hx0, hxe⟩
    have hxval : x.val ≠ 0 := fun h ↦ hx0 (IntM.ext (by rw [h, IntM.val_zero]))
    have hcases : 0 < x ∨ x < 0 := by
      rw [IntM.lt_iff, IntM.lt_iff, IntM.val_zero]
      omega
    rcases hcases with hpos | hneg
    · exact Adom.join_lemma _ _
        (Or.inl (backwardAsemFp_sound e (NumAdom.gt0 M) mAbs (NumAdom.gt0_sound x hpos) hm0 hxe))
    · exact Adom.join_lemma _ _
        (Or.inr (backwardAsemFp_sound e (NumAdom.lt0 M) mAbs (NumAdom.lt0_sound x hneg) hm0 hxe))
  assignOp mAbs v e :=
    let vAbs := asemExpr mAbs e
    if vAbs ≤ AbsLattice.bot then ⊥ else amemUpdate v vAbs mAbs
  assignOp_sound mAbs v e m0 hm0 mf hmf := by
    rw [mem_osemStmt_assign] at hmf
    rcases hmf with ⟨hmfv, hother⟩
    have hv : mf v ∈ Adom.gamma (asemExpr mAbs e) := asemExpr_sound mAbs e hm0 hmfv
    dsimp only
    split_ifs with hbot
    · exact absurd hv (Adom.not_mem_gamma_of_le_bot hbot)
    · cases mAbs using WithBot.recBotCoe with
      | bot =>
        rw [adom_gamma_amem, amemGamma_bot] at hm0
        cases hm0
      | coe mp =>
        rw [amemUpdate_coe, adom_gamma_amem, mem_amemGamma_coe]
        rw [adom_gamma_amem, mem_amemGamma_coe] at hm0
        intro w
        dsimp only [memMapI]
        split_ifs with hwv
        · subst hwv
          exact hv
        · rw [hother w hwv]
          exact hm0 w

theorem memAdom_assignOp_amem {M : ℕ} [NeZero M] {α : Type u} [PartialOrder α] [DecidableLE α]
    [AbsLattice α] [Adom α (IntM M)] [NumAdom M α] (mAbs : AMem α) (v : VarName) (e : Expr M) :
    MemAdom.assignOp mAbs v e =
      if asemExpr mAbs e ≤ AbsLattice.bot then ⊥ else amemUpdate v (asemExpr mAbs e) mAbs := by
  rfl

end Papers.arxiv_2107_09472
