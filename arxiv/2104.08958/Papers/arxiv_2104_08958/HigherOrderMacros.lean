module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David McAllester, "Dependent Type Theory as
   Related to the Bourbaki Notions of Structure and Isomorphism", arXiv:2104.08958,
   https://arxiv.org/abs/2104.08958. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Relation.Termination
public import Papers.arxiv_2104_08958.SignatureAxiom

/-!
# Section 3.3: Higher-Order Macros, Strong Normalization, and Isomorphism Invariance

Formalizes Section 3.3 of McAllester (2021) (`main.tex:545-580`):
- Higher-order macro shapes (`MacroShape`: base expressions, higher-order macro arrows, and
  macro Π-type expressions) and two-sorted De Bruijn macro expressions (`MacroExpr`) embedding
  all 14 base BTT constructs (`ofExpr`, `toExpr?`) together with macro variables, macro
  abstractions `λ (x : M₁), G`, macro applications `F[G]`, and dependent macro types `Π_{x:M₁} M₂`.
- Dependent macro typing rules (`HasMacroType`, `main.tex:557-568`) and macro shape typing
  (`HasMacroShape`).
- Strong normalization (`macro_strong_normalization`, `main.tex:571-574`) proved via Kripke Tait
  reducibility candidates using `Cslib.Foundations.Relation.Termination` (`Relation.SN`,
  `Relation.SN.normalizable`, `Relation.Normal`, `Relation.ReflTransGen`).
- Subject reduction (`macro_subject_reduction`) and base-language normal form theorem
  (`macro_normalizes_to_base`: every closed `.base`-shaped macro expression strongly normalizes
  to `ofExpr N'` in the base BTT language).
- Isomorphism invariance of macro predicates (`macro_pred_respects_iso`, `main.tex:576-580`):
  if `P[x]` β-reduces to a well-formed Boolean base expression `φ` over `σ`, then isomorphic
  structures `N =_σ N'` satisfy `P[N] ↔ P[N']`.
-/

namespace Papers.arxiv_2104_08958

public section

universe u

section MacroSyntax

/-- Higher-order macro shapes (`main.tex:552-554`): base BTT expressions (`.base`), higher-order
macro functions (`.arrow`), and dependent macro Π-type expressions (`.mtype`). -/
inductive MacroShape : Type where
  | base : MacroShape
  | arrow : MacroShape → MacroShape → MacroShape
  | mtype : MacroShape
  deriving DecidableEq, Repr

/-- Nullary base BTT constructors (base object variable, `Set`, `Bool`, Boolean literals). -/
inductive BaseOp0 : Type where
  | bvar : ℕ → BaseOp0
  | setType : BaseOp0
  | boolType : BaseOp0
  | boolLit : Bool → BaseOp0
  deriving DecidableEq, Repr

/-- Unary base BTT constructors (`fst`, `snd`, `¬`). -/
inductive BaseOp1 : Type where
  | fst : BaseOp1
  | snd : BaseOp1
  | notE : BaseOp1
  deriving DecidableEq, Repr

/-- Non-binding binary base BTT constructors. -/
inductive BaseOp2 : Type where
  | pair : BaseOp2
  | app : BaseOp2
  | eq : BaseOp2
  | orE : BaseOp2
  | andE : BaseOp2
  | impE : BaseOp2
  | iffE : BaseOp2
  deriving DecidableEq, Repr

/-- Base BTT constructors that bind one base object variable in their second argument. -/
inductive BaseBind2 : Type where
  | sigma : BaseBind2
  | pi : BaseBind2
  | lam : BaseBind2
  | sub : BaseBind2
  | forallE : BaseBind2
  | existsE : BaseBind2
  | theE : BaseBind2
  deriving DecidableEq, Repr

/-- Ternary base BTT constructor (`=_{σ}`). -/
inductive BaseOp3 : Type where
  | isoEq : BaseOp3
  deriving DecidableEq, Repr

/-- Higher-order BTT macro expressions extending the base BTT language with macro variables,
macro λ-abstractions, macro applications `F[G]`, and macro Π-types (`main.tex:545-568`). -/
inductive MacroExpr : Type where
  | op0 : BaseOp0 → MacroExpr
  | op1 : BaseOp1 → MacroExpr → MacroExpr
  | op2 : BaseOp2 → MacroExpr → MacroExpr → MacroExpr
  | bind2 : BaseBind2 → MacroExpr → MacroExpr → MacroExpr
  | op3 : BaseOp3 → MacroExpr → MacroExpr → MacroExpr → MacroExpr
  | mvar : ℕ → MacroExpr
  | mlam : MacroExpr → MacroExpr → MacroExpr
  | mapp : MacroExpr → MacroExpr → MacroExpr
  | mpi : MacroExpr → MacroExpr → MacroExpr
  deriving DecidableEq, Repr

/-- Embed a base BTT expression into `MacroExpr`. -/
@[expose] def ofExpr : Expr → MacroExpr
  | .var n => .op0 (.bvar n)
  | .setType => .op0 .setType
  | .boolType => .op0 .boolType
  | .boolLit b => .op0 (.boolLit b)
  | .pair a b => .op2 .pair (ofExpr a) (ofExpr b)
  | .fst e => .op1 .fst (ofExpr e)
  | .snd e => .op1 .snd (ofExpr e)
  | .sigma a b => .bind2 .sigma (ofExpr a) (ofExpr b)
  | .pi a b => .bind2 .pi (ofExpr a) (ofExpr b)
  | .lam a b => .bind2 .lam (ofExpr a) (ofExpr b)
  | .app f a => .op2 .app (ofExpr f) (ofExpr a)
  | .eq a b => .op2 .eq (ofExpr a) (ofExpr b)
  | .isoEq σ a b => .op3 .isoEq (ofExpr σ) (ofExpr a) (ofExpr b)
  | .sub a b => .bind2 .sub (ofExpr a) (ofExpr b)
  | .forallE a b => .bind2 .forallE (ofExpr a) (ofExpr b)
  | .existsE a b => .bind2 .existsE (ofExpr a) (ofExpr b)
  | .notE a => .op1 .notE (ofExpr a)
  | .orE a b => .op2 .orE (ofExpr a) (ofExpr b)
  | .andE a b => .op2 .andE (ofExpr a) (ofExpr b)
  | .impE a b => .op2 .impE (ofExpr a) (ofExpr b)
  | .iffE a b => .op2 .iffE (ofExpr a) (ofExpr b)
  | .theE a b => .bind2 .theE (ofExpr a) (ofExpr b)

/-- Extract a base BTT expression when no macro constructs (`mvar`, `mlam`, `mapp`, `mpi`) occur. -/
@[expose] def toExpr? : MacroExpr → Option Expr
  | .op0 (.bvar n) => some (.var n)
  | .op0 .setType => some .setType
  | .op0 .boolType => some .boolType
  | .op0 (.boolLit b) => some (.boolLit b)
  | .op1 .fst e => Expr.fst <$> toExpr? e
  | .op1 .snd e => Expr.snd <$> toExpr? e
  | .op1 .notE e => Expr.notE <$> toExpr? e
  | .op2 .pair a b => Expr.pair <$> toExpr? a <*> toExpr? b
  | .op2 .app a b => Expr.app <$> toExpr? a <*> toExpr? b
  | .op2 .eq a b => Expr.eq <$> toExpr? a <*> toExpr? b
  | .op2 .orE a b => Expr.orE <$> toExpr? a <*> toExpr? b
  | .op2 .andE a b => Expr.andE <$> toExpr? a <*> toExpr? b
  | .op2 .impE a b => Expr.impE <$> toExpr? a <*> toExpr? b
  | .op2 .iffE a b => Expr.iffE <$> toExpr? a <*> toExpr? b
  | .bind2 .sigma a b => Expr.sigma <$> toExpr? a <*> toExpr? b
  | .bind2 .pi a b => Expr.pi <$> toExpr? a <*> toExpr? b
  | .bind2 .lam a b => Expr.lam <$> toExpr? a <*> toExpr? b
  | .bind2 .sub a b => Expr.sub <$> toExpr? a <*> toExpr? b
  | .bind2 .forallE a b => Expr.forallE <$> toExpr? a <*> toExpr? b
  | .bind2 .existsE a b => Expr.existsE <$> toExpr? a <*> toExpr? b
  | .bind2 .theE a b => Expr.theE <$> toExpr? a <*> toExpr? b
  | .op3 .isoEq σ a b => Expr.isoEq <$> toExpr? σ <*> toExpr? a <*> toExpr? b
  | .mvar _ | .mlam _ _ | .mapp _ _ | .mpi _ _ => none

theorem toExpr?_ofExpr (e : Expr) : toExpr? (ofExpr e) = some e := by
  induction e with
  | var _ | setType | boolType | boolLit _ => rfl
  | fst _ ih | snd _ ih | notE _ ih => simp [ofExpr, toExpr?, ih]
  | pair _ _ ih1 ih2 | sigma _ _ ih1 ih2 | pi _ _ ih1 ih2 | lam _ _ ih1 ih2
  | app _ _ ih1 ih2 | eq _ _ ih1 ih2 | sub _ _ ih1 ih2 | forallE _ _ ih1 ih2
  | existsE _ _ ih1 ih2 | orE _ _ ih1 ih2 | andE _ _ ih1 ih2 | impE _ _ ih1 ih2
  | iffE _ _ ih1 ih2 | theE _ _ ih1 ih2 => simp [ofExpr, toExpr?, ih1, ih2]
  | isoEq _ _ _ ih1 ih2 ih3 => simp [ofExpr, toExpr?, ih1, ih2, ih3]

theorem eq_ofExpr_of_toExpr? {m : MacroExpr} {e : Expr} (h : toExpr? m = some e) :
    m = ofExpr e := by
  induction m generalizing e with
  | op0 o => cases o <;> cases h <;> rfl
  | op1 o a ih =>
    cases ha : toExpr? a with
    | none => cases o <;> simp [toExpr?, ha, Functor.map, Option.map] at h
    | some ea =>
      cases o <;> simp only [toExpr?, ha, Functor.map, Option.map] at h <;>
        cases h <;> simp [ofExpr, ih ha]
  | op2 o a b ih1 ih2 =>
    cases ha : toExpr? a with
    | none => cases o <;> simp [toExpr?, ha, Functor.map, Seq.seq, Option.map] at h
    | some ea =>
      cases hb : toExpr? b with
      | none => cases o <;> simp [toExpr?, ha, hb, Functor.map, Seq.seq, Option.map] at h
      | some eb =>
        cases o <;> simp only [toExpr?, ha, hb, Functor.map, Seq.seq, Option.map] at h <;>
          cases h <;> simp [ofExpr, ih1 ha, ih2 hb]
  | bind2 o a b ih1 ih2 =>
    cases ha : toExpr? a with
    | none => cases o <;> simp [toExpr?, ha, Functor.map, Seq.seq, Option.map] at h
    | some ea =>
      cases hb : toExpr? b with
      | none => cases o <;> simp [toExpr?, ha, hb, Functor.map, Seq.seq, Option.map] at h
      | some eb =>
        cases o <;> simp only [toExpr?, ha, hb, Functor.map, Seq.seq, Option.map] at h <;>
          cases h <;> simp [ofExpr, ih1 ha, ih2 hb]
  | op3 o a b c ih1 ih2 ih3 =>
    cases o
    cases ha : toExpr? a with
    | none => simp [toExpr?, ha, Functor.map, Seq.seq, Option.map] at h
    | some ea =>
      cases hb : toExpr? b with
      | none => simp [toExpr?, ha, hb, Functor.map, Seq.seq, Option.map] at h
      | some eb =>
        cases hc : toExpr? c with
        | none => simp [toExpr?, ha, hb, hc, Functor.map, Seq.seq, Option.map] at h
        | some ec =>
          simp only [toExpr?, ha, hb, hc, Functor.map, Seq.seq, Option.map] at h
          cases h; simp [ofExpr, ih1 ha, ih2 hb, ih3 hc]
  | mvar _ | mlam _ _ | mapp _ _ | mpi _ _ => simp [toExpr?] at h

/-- Lift a variable renaming across one binder. -/
@[expose] def liftRen (ρ : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => ρ n + 1

/-- Parallel renaming of base object variables inside a `MacroExpr`. -/
@[expose] def bRen (ρ : ℕ → ℕ) : MacroExpr → MacroExpr
  | .op0 (.bvar n) => .op0 (.bvar (ρ n))
  | .op0 o => .op0 o
  | .op1 o a => .op1 o (bRen ρ a)
  | .op2 o a b => .op2 o (bRen ρ a) (bRen ρ b)
  | .bind2 o a b => .bind2 o (bRen ρ a) (bRen (liftRen ρ) b)
  | .op3 o a b c => .op3 o (bRen ρ a) (bRen ρ b) (bRen ρ c)
  | .mvar k => .mvar k
  | .mlam ty body => .mlam (bRen ρ ty) (bRen ρ body)
  | .mapp f a => .mapp (bRen ρ f) (bRen ρ a)
  | .mpi dom cod => .mpi (bRen ρ dom) (bRen ρ cod)

theorem liftRen_id : liftRen id = id := by
  funext n; cases n <;> rfl

theorem liftRen_comp (ρ₁ ρ₂ : ℕ → ℕ) : liftRen (ρ₁ ∘ ρ₂) = liftRen ρ₁ ∘ liftRen ρ₂ := by
  funext n; cases n <;> rfl

theorem bRen_id (e : MacroExpr) : bRen id e = e := by
  induction e with
  | op0 o => cases o <;> rfl
  | op1 _ _ ih => simp [bRen, ih]
  | op2 _ _ _ ih1 ih2 | mlam _ _ ih1 ih2 | mapp _ _ ih1 ih2 | mpi _ _ ih1 ih2 =>
    simp [bRen, ih1, ih2]
  | bind2 _ _ _ ih1 ih2 => simp [bRen, liftRen_id, ih1, ih2]
  | op3 _ _ _ _ ih1 ih2 ih3 => simp [bRen, ih1, ih2, ih3]
  | mvar _ => rfl

theorem bRen_comp (ρ₁ ρ₂ : ℕ → ℕ) (e : MacroExpr) :
    bRen ρ₁ (bRen ρ₂ e) = bRen (ρ₁ ∘ ρ₂) e := by
  induction e generalizing ρ₁ ρ₂ with
  | op0 o => cases o <;> rfl
  | op1 _ _ ih => simp [bRen, ih]
  | op2 _ _ _ ih1 ih2 | mlam _ _ ih1 ih2 | mapp _ _ ih1 ih2 | mpi _ _ ih1 ih2 =>
    simp [bRen, ih1, ih2]
  | bind2 _ _ _ ih1 ih2 => simp [bRen, liftRen_comp, ih1, ih2]
  | op3 _ _ _ _ ih1 ih2 ih3 => simp [bRen, ih1, ih2, ih3]
  | mvar _ => rfl

/-- Parallel renaming of macro variables inside a `MacroExpr`. -/
@[expose] def mRen (r : ℕ → ℕ) : MacroExpr → MacroExpr
  | .op0 o => .op0 o
  | .op1 o a => .op1 o (mRen r a)
  | .op2 o a b => .op2 o (mRen r a) (mRen r b)
  | .bind2 o a b => .bind2 o (mRen r a) (mRen r b)
  | .op3 o a b c => .op3 o (mRen r a) (mRen r b) (mRen r c)
  | .mvar k => .mvar (r k)
  | .mlam ty body => .mlam (mRen r ty) (mRen (liftRen r) body)
  | .mapp f a => .mapp (mRen r f) (mRen r a)
  | .mpi dom cod => .mpi (mRen r dom) (mRen (liftRen r) cod)

theorem mRen_id (e : MacroExpr) : mRen id e = e := by
  induction e with
  | op0 _ | mvar _ => rfl
  | op1 _ _ ih => simp [mRen, ih]
  | op2 _ _ _ ih1 ih2 | bind2 _ _ _ ih1 ih2 | mapp _ _ ih1 ih2 => simp [mRen, ih1, ih2]
  | mlam _ _ ih1 ih2 | mpi _ _ ih1 ih2 => simp [mRen, liftRen_id, ih1, ih2]
  | op3 _ _ _ _ ih1 ih2 ih3 => simp [mRen, ih1, ih2, ih3]

theorem mRen_comp (r₁ r₂ : ℕ → ℕ) (e : MacroExpr) :
    mRen r₁ (mRen r₂ e) = mRen (r₁ ∘ r₂) e := by
  induction e generalizing r₁ r₂ with
  | op0 _ | mvar _ => rfl
  | op1 _ _ ih => simp [mRen, ih]
  | op2 _ _ _ ih1 ih2 | bind2 _ _ _ ih1 ih2 | mapp _ _ ih1 ih2 => simp [mRen, ih1, ih2]
  | mlam _ _ ih1 ih2 | mpi _ _ ih1 ih2 => simp [mRen, liftRen_comp, ih1, ih2]
  | op3 _ _ _ _ ih1 ih2 ih3 => simp [mRen, ih1, ih2, ih3]

theorem bRen_mRen (ρ r : ℕ → ℕ) (e : MacroExpr) :
    bRen ρ (mRen r e) = mRen r (bRen ρ e) := by
  induction e generalizing ρ r with
  | op0 o => cases o <;> rfl
  | op1 _ _ ih => simp [bRen, mRen, ih]
  | op2 _ _ _ ih1 ih2 | bind2 _ _ _ ih1 ih2 | mlam _ _ ih1 ih2
  | mapp _ _ ih1 ih2 | mpi _ _ ih1 ih2 => simp [bRen, mRen, ih1, ih2]
  | op3 _ _ _ _ ih1 ih2 ih3 => simp [bRen, mRen, ih1, ih2, ih3]
  | mvar _ => rfl

/-- Lift a parallel macro substitution across one macro binder. -/
@[expose] def mLift (σ : ℕ → MacroExpr) : ℕ → MacroExpr
  | 0 => .mvar 0
  | k + 1 => mRen Nat.succ (σ k)

/-- Capture-avoiding parallel macro substitution (`main.tex:547-550`). Going under a base binder
shifts free base variables in the substituted macro expressions via `bRen Nat.succ`. -/
@[expose] def mPSubst (σ : ℕ → MacroExpr) : MacroExpr → MacroExpr
  | .op0 o => .op0 o
  | .op1 o a => .op1 o (mPSubst σ a)
  | .op2 o a b => .op2 o (mPSubst σ a) (mPSubst σ b)
  | .bind2 o a b => .bind2 o (mPSubst σ a) (mPSubst (fun k ↦ bRen Nat.succ (σ k)) b)
  | .op3 o a b c => .op3 o (mPSubst σ a) (mPSubst σ b) (mPSubst σ c)
  | .mvar k => σ k
  | .mlam ty body => .mlam (mPSubst σ ty) (mPSubst (mLift σ) body)
  | .mapp f a => .mapp (mPSubst σ f) (mPSubst σ a)
  | .mpi dom cod => .mpi (mPSubst σ dom) (mPSubst (mLift σ) cod)

/-- Single-variable macro substitution `body[arg/0]`. -/
@[expose] def mSubst0 (arg body : MacroExpr) : MacroExpr :=
  mPSubst (fun | 0 => arg | k + 1 => .mvar k) body

theorem mLift_mvar : mLift MacroExpr.mvar = MacroExpr.mvar := by
  funext k; cases k <;> rfl

theorem mPSubst_mvar (e : MacroExpr) : mPSubst MacroExpr.mvar e = e := by
  induction e with
  | op0 _ | mvar _ => rfl
  | op1 _ _ ih => simp [mPSubst, ih]
  | op2 _ _ _ ih1 ih2 | mapp _ _ ih1 ih2 => simp [mPSubst, ih1, ih2]
  | bind2 _ _ _ ih1 ih2 =>
    have h : (fun k ↦ bRen Nat.succ (MacroExpr.mvar k)) = MacroExpr.mvar := by
      funext k; rfl
    simp [mPSubst, h, ih1, ih2]
  | mlam _ _ ih1 ih2 | mpi _ _ ih1 ih2 => simp [mPSubst, mLift_mvar, ih1, ih2]
  | op3 _ _ _ _ ih1 ih2 ih3 => simp [mPSubst, ih1, ih2, ih3]

theorem bRen_mPSubst (ρ : ℕ → ℕ) (σ : ℕ → MacroExpr) (e : MacroExpr) :
    bRen ρ (mPSubst σ e) = mPSubst (fun k ↦ bRen ρ (σ k)) (bRen ρ e) := by
  induction e generalizing ρ σ with
  | op0 o => cases o <;> rfl
  | op1 _ _ ih => simp [bRen, mPSubst, ih]
  | op2 _ _ _ ih1 ih2 | mapp _ _ ih1 ih2 => simp [bRen, mPSubst, ih1, ih2]
  | bind2 _ _ _ ih1 ih2 =>
    simp only [bRen, mPSubst, ih1, ih2]
    congr 2; funext k; rw [bRen_comp, bRen_comp]; congr 1
  | mvar _ => rfl
  | mlam _ _ ih1 ih2 | mpi _ _ ih1 ih2 =>
    simp only [bRen, mPSubst, ih1, ih2]
    congr 2; funext k; cases k with
    | zero => rfl
    | succ k => simp [mLift, bRen_mRen]
  | op3 _ _ _ _ ih1 ih2 ih3 => simp [bRen, mPSubst, ih1, ih2, ih3]

theorem mPSubst_mRen (σ : ℕ → MacroExpr) (r : ℕ → ℕ) (e : MacroExpr) :
    mPSubst σ (mRen r e) = mPSubst (fun k ↦ σ (r k)) e := by
  induction e generalizing σ r with
  | op0 _ | mvar _ => rfl
  | op1 _ _ ih => simp [mPSubst, mRen, ih]
  | op2 _ _ _ ih1 ih2 | bind2 _ _ _ ih1 ih2 | mapp _ _ ih1 ih2 => simp [mPSubst, mRen, ih1, ih2]
  | mlam _ _ ih1 ih2 | mpi _ _ ih1 ih2 =>
    simp only [mPSubst, mRen, ih1, ih2]
    congr 2; funext k; cases k <;> rfl
  | op3 _ _ _ _ ih1 ih2 ih3 => simp [mPSubst, mRen, ih1, ih2, ih3]

theorem mRen_mPSubst (r : ℕ → ℕ) (σ : ℕ → MacroExpr) (e : MacroExpr) :
    mRen r (mPSubst σ e) = mPSubst (fun k ↦ mRen r (σ k)) e := by
  induction e generalizing r σ with
  | op0 _ | mvar _ => rfl
  | op1 _ _ ih => simp [mPSubst, mRen, ih]
  | op2 _ _ _ ih1 ih2 | mapp _ _ ih1 ih2 => simp [mPSubst, mRen, ih1, ih2]
  | bind2 _ _ _ ih1 ih2 =>
    simp only [mPSubst, mRen, ih1, ih2]
    congr 2; funext k; rw [bRen_mRen]
  | mlam _ _ ih1 ih2 | mpi _ _ ih1 ih2 =>
    simp only [mPSubst, mRen, ih1, ih2]
    congr 2; funext k; cases k with
    | zero => rfl
    | succ k => simp [mLift, mRen_comp]; congr 1
  | op3 _ _ _ _ ih1 ih2 ih3 => simp [mPSubst, mRen, ih1, ih2, ih3]

theorem mPSubst_comp (σ₁ σ₂ : ℕ → MacroExpr) (e : MacroExpr) :
    mPSubst σ₁ (mPSubst σ₂ e) = mPSubst (fun k ↦ mPSubst σ₁ (σ₂ k)) e := by
  induction e generalizing σ₁ σ₂ with
  | op0 _ | mvar _ => rfl
  | op1 _ _ ih => simp [mPSubst, ih]
  | op2 _ _ _ ih1 ih2 | mapp _ _ ih1 ih2 => simp [mPSubst, ih1, ih2]
  | bind2 _ _ _ ih1 ih2 =>
    simp only [mPSubst, ih1, ih2]
    congr 2; funext k; rw [bRen_mPSubst]
  | mlam _ _ ih1 ih2 | mpi _ _ ih1 ih2 =>
    simp only [mPSubst, ih1, ih2]
    congr 2; funext k; cases k with
    | zero => rfl
    | succ k => simp [mLift, mPSubst_mRen, mRen_mPSubst]
  | op3 _ _ _ _ ih1 ih2 ih3 => simp [mPSubst, ih1, ih2, ih3]

theorem mSubst0_mPSubst_mLift (u : MacroExpr) (σ : ℕ → MacroExpr) (body : MacroExpr) :
    mSubst0 u (mPSubst (mLift σ) body) = mPSubst (fun | 0 => u | k + 1 => σ k) body := by
  unfold mSubst0
  rw [mPSubst_comp]
  congr 1; funext k; cases k with
  | zero => rfl
  | succ k => simp [mLift, mPSubst_mRen, mPSubst_mvar]

theorem bRen_mSubst0 (ρ : ℕ → ℕ) (arg body : MacroExpr) :
    bRen ρ (mSubst0 arg body) = mSubst0 (bRen ρ arg) (bRen ρ body) := by
  unfold mSubst0
  rw [bRen_mPSubst]
  congr 1; funext k; cases k <;> rfl

theorem mRen_mSubst0 (r : ℕ → ℕ) (arg body : MacroExpr) :
    mRen r (mSubst0 arg body) = mSubst0 (mRen r arg) (mRen (liftRen r) body) := by
  unfold mSubst0
  rw [mRen_mPSubst, mPSubst_mRen]
  congr 1; funext k; cases k <;> rfl

theorem mPSubst_ofExpr (σ : ℕ → MacroExpr) (e : Expr) : mPSubst σ (ofExpr e) = ofExpr e := by
  induction e generalizing σ with
  | var _ | setType | boolType | boolLit _ => rfl
  | fst _ ih | snd _ ih | notE _ ih => simp [ofExpr, mPSubst, ih]
  | pair _ _ ih1 ih2 | sigma _ _ ih1 ih2 | pi _ _ ih1 ih2 | lam _ _ ih1 ih2
  | app _ _ ih1 ih2 | eq _ _ ih1 ih2 | sub _ _ ih1 ih2 | forallE _ _ ih1 ih2
  | existsE _ _ ih1 ih2 | orE _ _ ih1 ih2 | andE _ _ ih1 ih2 | impE _ _ ih1 ih2
  | iffE _ _ ih1 ih2 | theE _ _ ih1 ih2 => simp [ofExpr, mPSubst, ih1, ih2]
  | isoEq _ _ _ ih1 ih2 ih3 => simp [ofExpr, mPSubst, ih1, ih2, ih3]

end MacroSyntax

section MacroReductionAndTyping

/-- One-step β-reduction for higher-order BTT macros (`main.tex:547-574`). -/
inductive MacroBetaStep : MacroExpr → MacroExpr → Prop where
  | beta (ty body arg : MacroExpr) :
      MacroBetaStep (.mapp (.mlam ty body) arg) (mSubst0 arg body)
  | op1 {o : BaseOp1} {a a' : MacroExpr} :
      MacroBetaStep a a' → MacroBetaStep (.op1 o a) (.op1 o a')
  | op2L {o : BaseOp2} {a a' b : MacroExpr} :
      MacroBetaStep a a' → MacroBetaStep (.op2 o a b) (.op2 o a' b)
  | op2R {o : BaseOp2} {a b b' : MacroExpr} :
      MacroBetaStep b b' → MacroBetaStep (.op2 o a b) (.op2 o a b')
  | bind2L {o : BaseBind2} {a a' b : MacroExpr} :
      MacroBetaStep a a' → MacroBetaStep (.bind2 o a b) (.bind2 o a' b)
  | bind2R {o : BaseBind2} {a b b' : MacroExpr} :
      MacroBetaStep b b' → MacroBetaStep (.bind2 o a b) (.bind2 o a b')
  | op3_1 {o : BaseOp3} {a a' b c : MacroExpr} :
      MacroBetaStep a a' → MacroBetaStep (.op3 o a b c) (.op3 o a' b c)
  | op3_2 {o : BaseOp3} {a b b' c : MacroExpr} :
      MacroBetaStep b b' → MacroBetaStep (.op3 o a b c) (.op3 o a b' c)
  | op3_3 {o : BaseOp3} {a b c c' : MacroExpr} :
      MacroBetaStep c c' → MacroBetaStep (.op3 o a b c) (.op3 o a b c')
  | mlamTy {ty ty' body : MacroExpr} :
      MacroBetaStep ty ty' → MacroBetaStep (.mlam ty body) (.mlam ty' body)
  | mlamBody {ty body body' : MacroExpr} :
      MacroBetaStep body body' → MacroBetaStep (.mlam ty body) (.mlam ty body')
  | mappL {f f' a : MacroExpr} :
      MacroBetaStep f f' → MacroBetaStep (.mapp f a) (.mapp f' a)
  | mappR {f a a' : MacroExpr} :
      MacroBetaStep a a' → MacroBetaStep (.mapp f a) (.mapp f a')
  | mpiL {d d' c : MacroExpr} :
      MacroBetaStep d d' → MacroBetaStep (.mpi d c) (.mpi d' c)
  | mpiR {d c c' : MacroExpr} :
      MacroBetaStep c c' → MacroBetaStep (.mpi d c) (.mpi d c')

/-- Simple higher-order macro shape typing judgment `Δ ⊢ t : A` (`main.tex:552-574`):
base BTT constructors have shape `.base`, macro λ-abstractions have shape `.arrow A B`
(allowing their type annotation `ty` to be either a base type or a higher-order macro Π-type
`.mtype`), and macro Π-types have shape `.mtype`. -/
inductive HasMacroShape : List MacroShape → MacroExpr → MacroShape → Prop where
  | op0 {Δ : List MacroShape} (o : BaseOp0) : HasMacroShape Δ (.op0 o) .base
  | op1 {Δ : List MacroShape} (o : BaseOp1) {a : MacroExpr} :
      HasMacroShape Δ a .base → HasMacroShape Δ (.op1 o a) .base
  | op2 {Δ : List MacroShape} (o : BaseOp2) {a b : MacroExpr} :
      HasMacroShape Δ a .base → HasMacroShape Δ b .base → HasMacroShape Δ (.op2 o a b) .base
  | bind2 {Δ : List MacroShape} (o : BaseBind2) {a b : MacroExpr} :
      HasMacroShape Δ a .base → HasMacroShape Δ b .base → HasMacroShape Δ (.bind2 o a b) .base
  | op3 {Δ : List MacroShape} (o : BaseOp3) {a b c : MacroExpr} :
      HasMacroShape Δ a .base → HasMacroShape Δ b .base → HasMacroShape Δ c .base →
      HasMacroShape Δ (.op3 o a b c) .base
  | mvar {Δ : List MacroShape} {k : ℕ} {A : MacroShape} :
      Δ[k]? = some A → HasMacroShape Δ (.mvar k) A
  | mlam {Δ : List MacroShape} {ty body : MacroExpr} {C A B : MacroShape} :
      HasMacroShape Δ ty C → HasMacroShape (A :: Δ) body B →
      HasMacroShape Δ (.mlam ty body) (.arrow A B)
  | mapp {Δ : List MacroShape} {f a : MacroExpr} {A B : MacroShape} :
      HasMacroShape Δ f (.arrow A B) → HasMacroShape Δ a A →
      HasMacroShape Δ (.mapp f a) B
  | mpi {Δ : List MacroShape} {dom cod : MacroExpr} {C₁ C₂ A : MacroShape} :
      HasMacroShape Δ dom C₁ → HasMacroShape (A :: Δ) cod C₂ →
      HasMacroShape Δ (.mpi dom cod) .mtype

/-- Dependent macro typing rules (`main.tex:557-568`): `Γm` pairs each macro variable with its
macro type expression and shape, implementing the λ-abstraction (`Γ; x:M₁ ⊨ G : M₂[x] ⟹
Γ ⊨ (λ x:M₁, G) : Π_{x:M₁} M₂[x]`) and macro application (`Γ ⊨ F : Π_{x:M₁} M₂[x]`,
`Γ ⊨ G : M₁ ⟹ Γ ⊨ F[G] : M₂[G]`) rules. -/
inductive HasMacroType : List (MacroExpr × MacroShape) → MacroExpr → MacroExpr → MacroShape → Prop
  where
  | base {Γm : List (MacroExpr × MacroShape)} {e τ : MacroExpr} :
      HasMacroShape (Γm.map Prod.snd) e .base →
      HasMacroShape (Γm.map Prod.snd) τ .base →
      HasMacroType Γm e τ .base
  | mvar {Γm : List (MacroExpr × MacroShape)} {k : ℕ} {M : MacroExpr} {A : MacroShape} :
      Γm[k]? = some (M, A) →
      HasMacroType Γm (.mvar k) (mRen (· + (k + 1)) M) A
  | mlam {Γm : List (MacroExpr × MacroShape)} {M₁ G M₂ : MacroExpr} {C A B : MacroShape} :
      HasMacroShape (Γm.map Prod.snd) M₁ C →
      HasMacroType ((M₁, A) :: Γm) G M₂ B →
      HasMacroType Γm (.mlam M₁ G) (.mpi M₁ M₂) (.arrow A B)
  | mapp {Γm : List (MacroExpr × MacroShape)} {F G M₁ M₂ : MacroExpr} {A B : MacroShape} :
      HasMacroType Γm F (.mpi M₁ M₂) (.arrow A B) →
      HasMacroType Γm G M₁ A →
      HasMacroType Γm (.mapp F G) (mSubst0 G M₂) B

theorem hasMacroType_shape {Γm : List (MacroExpr × MacroShape)} {e M : MacroExpr} {A : MacroShape}
    (h : HasMacroType Γm e M A) : HasMacroShape (Γm.map Prod.snd) e A := by
  induction h with
  | base he _ => exact he
  | mvar hk => exact .mvar (by simp [hk])
  | mlam hM _ ih => exact .mlam hM ih
  | mapp _ _ ih1 ih2 => exact .mapp ih1 ih2

theorem hasMacroShape_ofExpr (Δ : List MacroShape) (e : Expr) :
    HasMacroShape Δ (ofExpr e) .base := by
  induction e with
  | var _ | setType | boolType | boolLit _ => exact .op0 _
  | fst _ ih | snd _ ih | notE _ ih => exact .op1 _ ih
  | pair _ _ ih1 ih2 | app _ _ ih1 ih2 | eq _ _ ih1 ih2 | orE _ _ ih1 ih2
  | andE _ _ ih1 ih2 | impE _ _ ih1 ih2 | iffE _ _ ih1 ih2 => exact .op2 _ ih1 ih2
  | sigma _ _ ih1 ih2 | pi _ _ ih1 ih2 | lam _ _ ih1 ih2 | sub _ _ ih1 ih2
  | forallE _ _ ih1 ih2 | existsE _ _ ih1 ih2 | theE _ _ ih1 ih2 => exact .bind2 _ ih1 ih2
  | isoEq _ _ _ ih1 ih2 ih3 => exact .op3 _ ih1 ih2 ih3

theorem hasMacroShape_bRen {Δ : List MacroShape} {e : MacroExpr} {A : MacroShape}
    (h : HasMacroShape Δ e A) (ρ : ℕ → ℕ) : HasMacroShape Δ (bRen ρ e) A := by
  induction h generalizing ρ with
  | op0 o => cases o <;> exact .op0 _
  | op1 o _ ih => exact .op1 o (ih ρ)
  | op2 o _ _ ih1 ih2 => exact .op2 o (ih1 ρ) (ih2 ρ)
  | bind2 o _ _ ih1 ih2 => exact .bind2 o (ih1 ρ) (ih2 (liftRen ρ))
  | op3 o _ _ _ ih1 ih2 ih3 => exact .op3 o (ih1 ρ) (ih2 ρ) (ih3 ρ)
  | mvar hk => exact .mvar hk
  | mlam _ _ ih1 ih2 => exact .mlam (ih1 ρ) (ih2 ρ)
  | mapp _ _ ih1 ih2 => exact .mapp (ih1 ρ) (ih2 ρ)
  | mpi _ _ ih1 ih2 => exact .mpi (ih1 ρ) (ih2 ρ)

theorem hasMacroShape_mRen {Δ Δ' : List MacroShape} {e : MacroExpr} {A : MacroShape}
    (h : HasMacroShape Δ e A) {r : ℕ → ℕ}
    (hr : ∀ k B, Δ[k]? = some B → Δ'[r k]? = some B) :
    HasMacroShape Δ' (mRen r e) A := by
  induction h generalizing Δ' r with
  | op0 o => exact .op0 o
  | op1 o _ ih => exact .op1 o (ih hr)
  | op2 o _ _ ih1 ih2 => exact .op2 o (ih1 hr) (ih2 hr)
  | bind2 o _ _ ih1 ih2 => exact .bind2 o (ih1 hr) (ih2 hr)
  | op3 o _ _ _ ih1 ih2 ih3 => exact .op3 o (ih1 hr) (ih2 hr) (ih3 hr)
  | mvar hk => exact .mvar (hr _ _ hk)
  | mlam _ _ ih1 ih2 =>
    refine .mlam (ih1 hr) (ih2 fun k B hk ↦ ?_)
    cases k with
    | zero => simpa [liftRen] using hk
    | succ k => simpa [liftRen] using hr k B hk
  | mapp _ _ ih1 ih2 => exact .mapp (ih1 hr) (ih2 hr)
  | @mpi Δ dom cod C₁ C₂ A _ _ ih1 ih2 =>
    refine .mpi (A := A) (ih1 hr) (ih2 (Δ' := A :: Δ') fun k B hk ↦ ?_)
    cases k with
    | zero => simpa [liftRen] using hk
    | succ k => simpa [liftRen] using hr k B hk

theorem hasMacroShape_mPSubst {Δ Δ' : List MacroShape} {e : MacroExpr} {A : MacroShape}
    (h : HasMacroShape Δ e A) {σ : ℕ → MacroExpr}
    (hσ : ∀ k B, Δ[k]? = some B → HasMacroShape Δ' (σ k) B) :
    HasMacroShape Δ' (mPSubst σ e) A := by
  induction h generalizing Δ' σ with
  | op0 o => exact .op0 o
  | op1 o _ ih => exact .op1 o (ih hσ)
  | op2 o _ _ ih1 ih2 => exact .op2 o (ih1 hσ) (ih2 hσ)
  | bind2 o _ _ ih1 ih2 =>
    exact .bind2 o (ih1 hσ) (ih2 fun k B hk ↦ hasMacroShape_bRen (hσ k B hk) Nat.succ)
  | op3 o _ _ _ ih1 ih2 ih3 => exact .op3 o (ih1 hσ) (ih2 hσ) (ih3 hσ)
  | mvar hk => exact hσ _ _ hk
  | mlam _ _ ih1 ih2 =>
    refine .mlam (ih1 hσ) (ih2 fun k B hk ↦ ?_)
    cases k with
    | zero => exact .mvar hk
    | succ k => exact hasMacroShape_mRen (hσ k B hk) (fun j C hj ↦ hj)
  | mapp _ _ ih1 ih2 => exact .mapp (ih1 hσ) (ih2 hσ)
  | @mpi Δ dom cod C₁ C₂ A _ _ ih1 ih2 =>
    refine .mpi (A := A) (ih1 hσ) (ih2 (Δ' := A :: Δ') fun k B hk ↦ ?_)
    cases k with
    | zero => exact .mvar hk
    | succ k => exact hasMacroShape_mRen (hσ k B hk) (fun j C hj ↦ hj)

theorem hasMacroShape_mSubst0 {Δ : List MacroShape} {body arg : MacroExpr} {A B : MacroShape}
    (hb : HasMacroShape (A :: Δ) body B) (ha : HasMacroShape Δ arg A) :
    HasMacroShape Δ (mSubst0 arg body) B :=
  hasMacroShape_mPSubst hb fun k C hk ↦ by
    cases k with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
      subst hk; exact ha
    | succ k => exact .mvar hk

/-- **Subject reduction** for higher-order macros (`main.tex:571-574`). -/
theorem macro_subject_reduction {Δ : List MacroShape} {e e' : MacroExpr} {A : MacroShape}
    (ht : HasMacroShape Δ e A) (hs : MacroBetaStep e e') : HasMacroShape Δ e' A := by
  induction hs generalizing Δ A with
  | beta _ _ _ =>
    cases ht with
    | mapp hf ha =>
      cases hf with
      | mlam _ hb => exact hasMacroShape_mSubst0 hb ha
  | op1 _ ih => cases ht with | op1 _ h => exact .op1 _ (ih h)
  | op2L _ ih => cases ht with | op2 _ h1 h2 => exact .op2 _ (ih h1) h2
  | op2R _ ih => cases ht with | op2 _ h1 h2 => exact .op2 _ h1 (ih h2)
  | bind2L _ ih => cases ht with | bind2 _ h1 h2 => exact .bind2 _ (ih h1) h2
  | bind2R _ ih => cases ht with | bind2 _ h1 h2 => exact .bind2 _ h1 (ih h2)
  | op3_1 _ ih => cases ht with | op3 _ h1 h2 h3 => exact .op3 _ (ih h1) h2 h3
  | op3_2 _ ih => cases ht with | op3 _ h1 h2 h3 => exact .op3 _ h1 (ih h2) h3
  | op3_3 _ ih => cases ht with | op3 _ h1 h2 h3 => exact .op3 _ h1 h2 (ih h3)
  | mlamTy _ ih => cases ht with | mlam h1 h2 => exact .mlam (ih h1) h2
  | mlamBody _ ih => cases ht with | mlam h1 h2 => exact .mlam h1 (ih h2)
  | mappL _ ih => cases ht with | mapp h1 h2 => exact .mapp (ih h1) h2
  | mappR _ ih => cases ht with | mapp h1 h2 => exact .mapp h1 (ih h2)
  | mpiL _ ih => cases ht with | mpi h1 h2 => exact .mpi (ih h1) h2
  | mpiR _ ih => cases ht with | mpi h1 h2 => exact .mpi h1 (ih h2)

theorem macro_subject_reduction_rtc {Δ : List MacroShape} {e e' : MacroExpr} {A : MacroShape}
    (ht : HasMacroShape Δ e A) (hs : Relation.ReflTransGen MacroBetaStep e e') :
    HasMacroShape Δ e' A := by
  induction hs with
  | refl => exact ht
  | tail _ hstep ih => exact macro_subject_reduction ih hstep

end MacroReductionAndTyping

section StrongNormalization

private theorem step_bRen {ρ : ℕ → ℕ} {a b : MacroExpr} (h : MacroBetaStep a b) :
    MacroBetaStep (bRen ρ a) (bRen ρ b) := by
  induction h generalizing ρ with
  | beta ty body arg =>
    rw [bRen, bRen, bRen_mSubst0]; exact .beta _ _ _
  | op1 _ ih => exact .op1 (ih (ρ := ρ))
  | op2L _ ih => exact .op2L (ih (ρ := ρ))
  | op2R _ ih => exact .op2R (ih (ρ := ρ))
  | bind2L _ ih => exact .bind2L (ih (ρ := ρ))
  | bind2R _ ih => exact .bind2R (ih (ρ := liftRen ρ))
  | op3_1 _ ih => exact .op3_1 (ih (ρ := ρ))
  | op3_2 _ ih => exact .op3_2 (ih (ρ := ρ))
  | op3_3 _ ih => exact .op3_3 (ih (ρ := ρ))
  | mlamTy _ ih => exact .mlamTy (ih (ρ := ρ))
  | mlamBody _ ih => exact .mlamBody (ih (ρ := ρ))
  | mappL _ ih => exact .mappL (ih (ρ := ρ))
  | mappR _ ih => exact .mappR (ih (ρ := ρ))
  | mpiL _ ih => exact .mpiL (ih (ρ := ρ))
  | mpiR _ ih => exact .mpiR (ih (ρ := ρ))

private theorem step_mRen {r : ℕ → ℕ} {a b : MacroExpr} (h : MacroBetaStep a b) :
    MacroBetaStep (mRen r a) (mRen r b) := by
  induction h generalizing r with
  | beta ty body arg =>
    rw [mRen, mRen, mRen_mSubst0]; exact .beta _ _ _
  | op1 _ ih => exact .op1 (ih (r := r))
  | op2L _ ih => exact .op2L (ih (r := r))
  | op2R _ ih => exact .op2R (ih (r := r))
  | bind2L _ ih => exact .bind2L (ih (r := r))
  | bind2R _ ih => exact .bind2R (ih (r := r))
  | op3_1 _ ih => exact .op3_1 (ih (r := r))
  | op3_2 _ ih => exact .op3_2 (ih (r := r))
  | op3_3 _ ih => exact .op3_3 (ih (r := r))
  | mlamTy _ ih => exact .mlamTy (ih (r := r))
  | mlamBody _ ih => exact .mlamBody (ih (r := liftRen r))
  | mappL _ ih => exact .mappL (ih (r := r))
  | mappR _ ih => exact .mappR (ih (r := r))
  | mpiL _ ih => exact .mpiL (ih (r := r))
  | mpiR _ ih => exact .mpiR (ih (r := liftRen r))

private theorem step_mPSubst {σ : ℕ → MacroExpr} {a b : MacroExpr} (h : MacroBetaStep a b) :
    MacroBetaStep (mPSubst σ a) (mPSubst σ b) := by
  induction h generalizing σ with
  | beta ty body arg =>
    simp only [mPSubst]
    have hsub : mPSubst σ (mSubst0 arg body) =
        mSubst0 (mPSubst σ arg) (mPSubst (mLift σ) body) := by
      unfold mSubst0; rw [mPSubst_comp, mPSubst_comp]
      congr 1; funext k; cases k with
      | zero => rfl
      | succ k => simp [mLift, mPSubst_mRen, mPSubst_mvar, mPSubst]
    rw [hsub]; exact .beta _ _ _
  | op1 _ ih => exact .op1 (ih (σ := σ))
  | op2L _ ih => exact .op2L (ih (σ := σ))
  | op2R _ ih => exact .op2R (ih (σ := σ))
  | bind2L _ ih => exact .bind2L (ih (σ := σ))
  | bind2R _ ih => exact .bind2R (ih (σ := fun k ↦ bRen Nat.succ (σ k)))
  | op3_1 _ ih => exact .op3_1 (ih (σ := σ))
  | op3_2 _ ih => exact .op3_2 (ih (σ := σ))
  | op3_3 _ ih => exact .op3_3 (ih (σ := σ))
  | mlamTy _ ih => exact .mlamTy (ih (σ := σ))
  | mlamBody _ ih => exact .mlamBody (ih (σ := mLift σ))
  | mappL _ ih => exact .mappL (ih (σ := σ))
  | mappR _ ih => exact .mappR (ih (σ := σ))
  | mpiL _ ih => exact .mpiL (ih (σ := σ))
  | mpiR _ ih => exact .mpiR (ih (σ := mLift σ))

private theorem bRen_reflects_step {ρ : ℕ → ℕ} {a b : MacroExpr}
    (h : MacroBetaStep (bRen ρ a) b) : ∃ a', MacroBetaStep a a' ∧ b = bRen ρ a' := by
  induction a generalizing ρ b with
  | op0 o => cases o <;> cases h
  | op1 o a ih =>
    cases h with
    | op1 hs => obtain ⟨a', ha, rfl⟩ := ih hs; exact ⟨.op1 o a', .op1 ha, rfl⟩
  | op2 o a c ih1 ih2 =>
    cases h with
    | op2L hs => obtain ⟨a', ha, rfl⟩ := ih1 hs; exact ⟨.op2 o a' c, .op2L ha, rfl⟩
    | op2R hs => obtain ⟨c', hc, rfl⟩ := ih2 hs; exact ⟨.op2 o a c', .op2R hc, rfl⟩
  | bind2 o a c ih1 ih2 =>
    cases h with
    | bind2L hs => obtain ⟨a', ha, rfl⟩ := ih1 hs; exact ⟨.bind2 o a' c, .bind2L ha, rfl⟩
    | bind2R hs => obtain ⟨c', hc, rfl⟩ := ih2 hs; exact ⟨.bind2 o a c', .bind2R hc, rfl⟩
  | op3 o a c d ih1 ih2 ih3 =>
    cases h with
    | op3_1 hs => obtain ⟨a', ha, rfl⟩ := ih1 hs; exact ⟨.op3 o a' c d, .op3_1 ha, rfl⟩
    | op3_2 hs => obtain ⟨c', hc, rfl⟩ := ih2 hs; exact ⟨.op3 o a c' d, .op3_2 hc, rfl⟩
    | op3_3 hs => obtain ⟨d', hd, rfl⟩ := ih3 hs; exact ⟨.op3 o a c d', .op3_3 hd, rfl⟩
  | mvar _ => cases h
  | mlam ty body ih1 ih2 =>
    cases h with
    | mlamTy hs => obtain ⟨t', ht, rfl⟩ := ih1 hs; exact ⟨.mlam t' body, .mlamTy ht, rfl⟩
    | mlamBody hs => obtain ⟨b', hb, rfl⟩ := ih2 hs; exact ⟨.mlam ty b', .mlamBody hb, rfl⟩
  | mapp f a ih1 ih2 =>
    generalize he : bRen ρ (.mapp f a) = e0 at h
    cases h with
    | beta ty body arg =>
      simp only [bRen, MacroExpr.mapp.injEq] at he
      obtain ⟨hf, rfl⟩ := he
      cases f with
      | mlam ty0 body0 =>
        cases hf
        exact ⟨mSubst0 a body0, .beta ty0 body0 a, (bRen_mSubst0 ρ a body0).symm⟩
      | op0 o => cases o <;> cases hf
      | op1 _ _ | op2 _ _ _ | bind2 _ _ _ | op3 _ _ _ _ | mvar _ | mapp _ _ | mpi _ _ =>
        cases hf
    | mappL hs =>
      simp only [bRen, MacroExpr.mapp.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      obtain ⟨f', hf', rfl⟩ := ih1 hs; exact ⟨.mapp f' a, .mappL hf', rfl⟩
    | mappR hs =>
      simp only [bRen, MacroExpr.mapp.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      obtain ⟨a', ha, rfl⟩ := ih2 hs; exact ⟨.mapp f a', .mappR ha, rfl⟩
    | op1 _ | op2L _ | op2R _ | bind2L _ | bind2R _ | op3_1 _ | op3_2 _ | op3_3 _
    | mlamTy _ | mlamBody _ | mpiL _ | mpiR _ => cases he
  | mpi d c ih1 ih2 =>
    cases h with
    | mpiL hs => obtain ⟨d', hd, rfl⟩ := ih1 hs; exact ⟨.mpi d' c, .mpiL hd, rfl⟩
    | mpiR hs => obtain ⟨c', hc, rfl⟩ := ih2 hs; exact ⟨.mpi d c', .mpiR hc, rfl⟩

private theorem mRen_reflects_step {r : ℕ → ℕ} {a b : MacroExpr}
    (h : MacroBetaStep (mRen r a) b) : ∃ a', MacroBetaStep a a' ∧ b = mRen r a' := by
  induction a generalizing r b with
  | op0 _ | mvar _ => cases h
  | op1 o a ih =>
    cases h with
    | op1 hs => obtain ⟨a', ha, rfl⟩ := ih hs; exact ⟨.op1 o a', .op1 ha, rfl⟩
  | op2 o a c ih1 ih2 =>
    cases h with
    | op2L hs => obtain ⟨a', ha, rfl⟩ := ih1 hs; exact ⟨.op2 o a' c, .op2L ha, rfl⟩
    | op2R hs => obtain ⟨c', hc, rfl⟩ := ih2 hs; exact ⟨.op2 o a c', .op2R hc, rfl⟩
  | bind2 o a c ih1 ih2 =>
    cases h with
    | bind2L hs => obtain ⟨a', ha, rfl⟩ := ih1 hs; exact ⟨.bind2 o a' c, .bind2L ha, rfl⟩
    | bind2R hs => obtain ⟨c', hc, rfl⟩ := ih2 hs; exact ⟨.bind2 o a c', .bind2R hc, rfl⟩
  | op3 o a c d ih1 ih2 ih3 =>
    cases h with
    | op3_1 hs => obtain ⟨a', ha, rfl⟩ := ih1 hs; exact ⟨.op3 o a' c d, .op3_1 ha, rfl⟩
    | op3_2 hs => obtain ⟨c', hc, rfl⟩ := ih2 hs; exact ⟨.op3 o a c' d, .op3_2 hc, rfl⟩
    | op3_3 hs => obtain ⟨d', hd, rfl⟩ := ih3 hs; exact ⟨.op3 o a c d', .op3_3 hd, rfl⟩
  | mlam ty body ih1 ih2 =>
    cases h with
    | mlamTy hs => obtain ⟨t', ht, rfl⟩ := ih1 hs; exact ⟨.mlam t' body, .mlamTy ht, rfl⟩
    | mlamBody hs => obtain ⟨b', hb, rfl⟩ := ih2 hs; exact ⟨.mlam ty b', .mlamBody hb, rfl⟩
  | mapp f a ih1 ih2 =>
    generalize he : mRen r (.mapp f a) = e0 at h
    cases h with
    | beta ty body arg =>
      simp only [mRen, MacroExpr.mapp.injEq] at he
      obtain ⟨hf, rfl⟩ := he
      cases f with
      | mlam ty0 body0 =>
        cases hf
        exact ⟨mSubst0 a body0, .beta ty0 body0 a, (mRen_mSubst0 r a body0).symm⟩
      | op0 _ | op1 _ _ | op2 _ _ _ | bind2 _ _ _ | op3 _ _ _ _ | mvar _ | mapp _ _ | mpi _ _ =>
        cases hf
    | mappL hs =>
      simp only [mRen, MacroExpr.mapp.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      obtain ⟨f', hf', rfl⟩ := ih1 hs; exact ⟨.mapp f' a, .mappL hf', rfl⟩
    | mappR hs =>
      simp only [mRen, MacroExpr.mapp.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      obtain ⟨a', ha, rfl⟩ := ih2 hs; exact ⟨.mapp f a', .mappR ha, rfl⟩
    | op1 _ | op2L _ | op2R _ | bind2L _ | bind2R _ | op3_1 _ | op3_2 _ | op3_3 _
    | mlamTy _ | mlamBody _ | mpiL _ | mpiR _ => cases he
  | mpi d c ih1 ih2 =>
    cases h with
    | mpiL hs => obtain ⟨d', hd, rfl⟩ := ih1 hs; exact ⟨.mpi d' c, .mpiL hd, rfl⟩
    | mpiR hs => obtain ⟨c', hc, rfl⟩ := ih2 hs; exact ⟨.mpi d c', .mpiR hc, rfl⟩

private theorem sn_bRen {ρ : ℕ → ℕ} {a : MacroExpr} (h : Relation.SN MacroBetaStep a) :
    Relation.SN MacroBetaStep (bRen ρ a) := by
  induction h with
  | intro x _ ih =>
    refine Relation.SN.intro fun y hy ↦ ?_
    obtain ⟨x', hx', rfl⟩ := bRen_reflects_step hy
    exact ih x' hx'

private theorem sn_mRen {r : ℕ → ℕ} {a : MacroExpr} (h : Relation.SN MacroBetaStep a) :
    Relation.SN MacroBetaStep (mRen r a) := by
  induction h with
  | intro x _ ih =>
    refine Relation.SN.intro fun y hy ↦ ?_
    obtain ⟨x', hx', rfl⟩ := mRen_reflects_step hy
    exact ih x' hx'

private theorem sn_of_mapp_left {f a : MacroExpr}
    (h : Relation.SN MacroBetaStep (.mapp f a)) : Relation.SN MacroBetaStep f := by
  generalize heq : MacroExpr.mapp f a = t at h
  induction h generalizing f a with
  | intro t _ ih =>
    subst heq
    exact Relation.SN.intro fun f' hf' ↦ ih (.mapp f' a) (.mappL hf') rfl

/-- Neutral macro expressions (all expressions except macro λ-abstractions). -/
private def IsNeutral : MacroExpr → Prop
  | .mlam _ _ => False
  | _ => True

private theorem isNeutral_bRen {ρ : ℕ → ℕ} {e : MacroExpr} (h : IsNeutral e) :
    IsNeutral (bRen ρ e) := by
  cases e with
  | op0 o => cases o <;> trivial
  | mlam _ _ => exact h
  | op1 _ _ | op2 _ _ _ | bind2 _ _ _ | op3 _ _ _ _ | mvar _ | mapp _ _ | mpi _ _ => trivial

private theorem isNeutral_mRen {r : ℕ → ℕ} {e : MacroExpr} (h : IsNeutral e) :
    IsNeutral (mRen r e) := by
  cases e with
  | mlam _ _ => exact h
  | op0 _ | op1 _ _ | op2 _ _ _ | bind2 _ _ _ | op3 _ _ _ _ | mvar _ | mapp _ _ | mpi _ _ =>
    trivial

/-- Kripke Tait reducibility candidates indexed by `MacroShape`, built over `Cslib`'s
`Relation.SN MacroBetaStep`. -/
private def Red : MacroShape → MacroExpr → Prop
  | .base, t => Relation.SN MacroBetaStep t
  | .mtype, t => Relation.SN MacroBetaStep t
  | .arrow A B, t =>
      ∀ (ρ r : ℕ → ℕ) (u : MacroExpr), Red A u → Red B (.mapp (bRen ρ (mRen r t)) u)

private theorem red_bRen {A : MacroShape} {t : MacroExpr} (ht : Red A t) (ρ : ℕ → ℕ) :
    Red A (bRen ρ t) := by
  cases A with
  | base => exact sn_bRen ht
  | mtype => exact sn_bRen ht
  | arrow A B =>
    intro ρ' r' u hu
    rw [← bRen_mRen, bRen_comp]
    exact ht (ρ' ∘ ρ) r' u hu

private theorem red_mRen {A : MacroShape} {t : MacroExpr} (ht : Red A t) (r : ℕ → ℕ) :
    Red A (mRen r t) := by
  cases A with
  | base => exact sn_mRen ht
  | mtype => exact sn_mRen ht
  | arrow A B =>
    intro ρ' r' u hu
    rw [mRen_comp]
    exact ht ρ' (r' ∘ r) u hu

private theorem red_cr2 {A : MacroShape} {t t' : MacroExpr}
    (ht : Red A t) (hs : MacroBetaStep t t') : Red A t' := by
  induction A generalizing t t' with
  | base => exact Relation.SN.of_rel ht hs
  | mtype => exact Relation.SN.of_rel ht hs
  | arrow A B _ ihB =>
    intro ρ r u hu
    exact ihB (ht ρ r u hu) (.mappL (step_bRen (step_mRen hs)))

private theorem red_cr1_cr3 (A : MacroShape) :
    (∀ t, Red A t → Relation.SN MacroBetaStep t) ∧
    (∀ t, IsNeutral t → (∀ t', MacroBetaStep t t' → Red A t') → Red A t) := by
  induction A with
  | base => exact ⟨fun _ h ↦ h, fun _ _ h ↦ Relation.SN.intro h⟩
  | mtype => exact ⟨fun _ h ↦ h, fun _ _ h ↦ Relation.SN.intro h⟩
  | arrow A B ihA ihB =>
    constructor
    · intro t ht
      have hvar : Red A (.mvar 0) := ihA.2 (.mvar 0) trivial (fun _ hs ↦ by cases hs)
      have happ := ihB.1 _ (ht id id (.mvar 0) hvar)
      rw [mRen_id, bRen_id] at happ
      exact sn_of_mapp_left happ
    · intro t hnt hstep ρ r u hu
      have hsn_u : Relation.SN MacroBetaStep u := ihA.1 u hu
      induction hsn_u with
      | intro u _ ihu =>
        refine ihB.2 (.mapp (bRen ρ (mRen r t)) u) trivial fun w hw ↦ ?_
        generalize hf : bRen ρ (mRen r t) = f0 at hw
        cases hw with
        | beta _ _ _ =>
          have hnb := isNeutral_bRen (ρ := ρ) (isNeutral_mRen (r := r) hnt)
          rw [hf] at hnb
          exact hnb.elim
        | mappL hs =>
          subst hf
          obtain ⟨t1, ht1, rfl⟩ := bRen_reflects_step hs
          obtain ⟨t', ht', rfl⟩ := mRen_reflects_step ht1
          exact hstep t' ht' ρ r u hu
        | mappR hs =>
          subst hf
          exact ihu _ hs (red_cr2 hu hs)

private theorem sn_op1 {o : BaseOp1} {a : MacroExpr}
    (ha : Relation.SN MacroBetaStep a) : Relation.SN MacroBetaStep (.op1 o a) := by
  induction ha with
  | intro a _ ih =>
    refine Relation.SN.intro fun w hw ↦ ?_
    cases hw with | op1 hs => exact ih _ hs

private theorem sn_pair_step {P : MacroExpr → MacroExpr → MacroExpr}
    (hstep : ∀ {a b w}, MacroBetaStep (P a b) w →
      (∃ a', MacroBetaStep a a' ∧ w = P a' b) ∨ (∃ b', MacroBetaStep b b' ∧ w = P a b'))
    {a b : MacroExpr} (ha : Relation.SN MacroBetaStep a) (hb : Relation.SN MacroBetaStep b) :
    Relation.SN MacroBetaStep (P a b) := by
  induction ha generalizing b with
  | intro a _ iha =>
    induction hb with
    | intro b hba ihb =>
      refine Relation.SN.intro fun w hw ↦ ?_
      rcases hstep hw with ⟨a', ha', rfl⟩ | ⟨b', hb', rfl⟩
      · exact iha a' ha' (Acc.intro b hba)
      · exact ihb b' hb'

private theorem sn_triple_step {P : MacroExpr → MacroExpr → MacroExpr → MacroExpr}
    (hstep : ∀ {a b c w}, MacroBetaStep (P a b c) w →
      (∃ a', MacroBetaStep a a' ∧ w = P a' b c) ∨
      (∃ b', MacroBetaStep b b' ∧ w = P a b' c) ∨
      (∃ c', MacroBetaStep c c' ∧ w = P a b c'))
    {a b c : MacroExpr} (ha : Relation.SN MacroBetaStep a)
    (hb : Relation.SN MacroBetaStep b) (hc : Relation.SN MacroBetaStep c) :
    Relation.SN MacroBetaStep (P a b c) := by
  induction ha generalizing b c with
  | intro a _ iha =>
    induction hb generalizing c with
    | intro b hba ihb =>
      induction hc with
      | intro c hca ihc =>
        refine Relation.SN.intro fun w hw ↦ ?_
        rcases hstep hw with ⟨a', ha', rfl⟩ | ⟨b', hb', rfl⟩ | ⟨c', hc', rfl⟩
        · exact iha a' ha' (Acc.intro b hba) (Acc.intro c hca)
        · exact ihb b' hb' (Acc.intro c hca)
        · exact ihc c' hc'

private theorem red_mlam {A B : MacroShape} {ty body : MacroExpr}
    (hty : Relation.SN MacroBetaStep ty) (hbody : Relation.SN MacroBetaStep body)
    (hsub : ∀ (ρ r : ℕ → ℕ) (u : MacroExpr),
      Red A u → Red B (mSubst0 u (bRen ρ (mRen (liftRen r) body)))) :
    Red (.arrow A B) (.mlam ty body) := by
  intro ρ r u hu
  have hty' : Relation.SN MacroBetaStep (bRen ρ (mRen r ty)) := sn_bRen (sn_mRen hty)
  have hbody' : Relation.SN MacroBetaStep (bRen ρ (mRen (liftRen r) body)) :=
    sn_bRen (sn_mRen hbody)
  have hu' : Relation.SN MacroBetaStep u := (red_cr1_cr3 A).1 u hu
  have hstep : ∀ {t0 b0 u0 : MacroExpr},
      Relation.SN MacroBetaStep t0 → Relation.SN MacroBetaStep b0 →
      Relation.SN MacroBetaStep u0 → Red A u0 →
      (∀ u1, Red A u1 → Red B (mSubst0 u1 b0)) →
      Red B (.mapp (.mlam t0 b0) u0) := by
    intro t0 b0 u0 ht0 hb0 hu0
    induction ht0 generalizing b0 u0 with
    | intro t0 _ iht =>
      induction hb0 generalizing u0 with
      | intro b0 hba ihb =>
        induction hu0 with
        | intro u0 hua ihu =>
          intro hru hsub0
          refine (red_cr1_cr3 B).2 (.mapp (.mlam t0 b0) u0) trivial fun w hw ↦ ?_
          cases hw with
          | beta _ _ _ => exact hsub0 u0 hru
          | mappL hf =>
            cases hf with
            | mlamTy ht' => exact iht _ ht' (Acc.intro b0 hba) (Acc.intro u0 hua) hru hsub0
            | mlamBody hb' =>
              exact ihb _ hb' (Acc.intro u0 hua) hru fun u1 hu1 ↦
                red_cr2 (hsub0 u1 hu1) (step_mPSubst hb')
          | mappR ha =>
            exact ihu _ ha (red_cr2 hru ha) hsub0
  exact hstep hty' hbody' hu' hu (fun u1 hu1 ↦ hsub ρ r u1 hu1)

private theorem mRen_liftRen_mPSubst_mLift (r : ℕ → ℕ) (σ : ℕ → MacroExpr) (e : MacroExpr) :
    mRen (liftRen r) (mPSubst (mLift σ) e) = mPSubst (mLift (fun k ↦ mRen r (σ k))) e := by
  rw [mRen_mPSubst]
  congr 1; funext k; cases k with
  | zero => rfl
  | succ k => simp [mLift, mRen_comp]; congr 1

/-- Fundamental lemma of Tait reducibility for higher-order BTT macros. -/
private theorem fundamental_red {Δ : List MacroShape} {e : MacroExpr} {A : MacroShape}
    (ht : HasMacroShape Δ e A) {ρ : ℕ → ℕ} {σ : ℕ → MacroExpr}
    (hσ : ∀ k B, Δ[k]? = some B → Red B (σ k)) : Red A (mPSubst σ (bRen ρ e)) := by
  induction ht generalizing ρ σ with
  | op0 o =>
    cases o <;> exact Relation.SN.intro fun _ hs ↦ by cases hs
  | op1 o _ ih => exact sn_op1 (ih hσ)
  | op2 o _ _ ih1 ih2 =>
    exact sn_pair_step (fun hs ↦ by
      cases hs with
      | op2L h => exact Or.inl ⟨_, h, rfl⟩
      | op2R h => exact Or.inr ⟨_, h, rfl⟩) (ih1 hσ) (ih2 hσ)
  | bind2 o _ _ ih1 ih2 =>
    exact sn_pair_step (fun hs ↦ by
      cases hs with
      | bind2L h => exact Or.inl ⟨_, h, rfl⟩
      | bind2R h => exact Or.inr ⟨_, h, rfl⟩)
      (ih1 hσ) (ih2 fun k B hk ↦ red_bRen (hσ k B hk) Nat.succ)
  | op3 o _ _ _ ih1 ih2 ih3 =>
    exact sn_triple_step (fun hs ↦ by
      cases hs with
      | op3_1 h => exact Or.inl ⟨_, h, rfl⟩
      | op3_2 h => exact Or.inr (Or.inl ⟨_, h, rfl⟩)
      | op3_3 h => exact Or.inr (Or.inr ⟨_, h, rfl⟩)) (ih1 hσ) (ih2 hσ) (ih3 hσ)
  | mvar hk => exact hσ _ _ hk
  | @mlam Δ ty body C A B _ _ ih1 ih2 =>
    have hty : Relation.SN MacroBetaStep (mPSubst σ (bRen ρ ty)) :=
      (red_cr1_cr3 C).1 _ (ih1 hσ)
    have hbody : Relation.SN MacroBetaStep (mPSubst (mLift σ) (bRen ρ body)) := by
      refine (red_cr1_cr3 B).1 _ (ih2 (ρ := ρ) (σ := mLift σ) fun k D hk ↦ ?_)
      cases k with
      | zero => exact (red_cr1_cr3 D).2 (.mvar 0) trivial (fun _ hs ↦ by cases hs)
      | succ k => exact red_mRen (hσ k D hk) Nat.succ
    refine red_mlam hty hbody fun ρ' r' u hu ↦ ?_
    rw [mRen_liftRen_mPSubst_mLift, bRen_mPSubst, bRen_comp]
    have hl : (fun k ↦ bRen ρ' (mLift (fun j ↦ mRen r' (σ j)) k)) =
        mLift (fun j ↦ bRen ρ' (mRen r' (σ j))) := by
      funext k; cases k with
      | zero => rfl
      | succ k => simp [mLift, bRen_mRen]
    rw [hl, mSubst0_mPSubst_mLift]
    refine ih2 (ρ := ρ' ∘ ρ) fun k D hk ↦ ?_
    cases k with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
      subst hk; exact hu
    | succ k => exact red_bRen (red_mRen (hσ k D hk) r') ρ'
  | mapp _ _ ih1 ih2 =>
    have hf := ih1 (ρ := ρ) hσ id id _ (ih2 (ρ := ρ) hσ)
    rwa [mRen_id, bRen_id] at hf
  | @mpi Δ dom cod C₁ C₂ A _ _ ih1 ih2 =>
    refine sn_pair_step (fun hs ↦ by
      cases hs with
      | mpiL h => exact Or.inl ⟨_, h, rfl⟩
      | mpiR h => exact Or.inr ⟨_, h, rfl⟩)
      ((red_cr1_cr3 C₁).1 _ (ih1 hσ)) ((red_cr1_cr3 C₂).1 _ (ih2 (ρ := ρ) (σ := mLift σ)
        fun k D hk ↦ ?_))
    cases k with
    | zero => exact (red_cr1_cr3 D).2 (.mvar 0) trivial (fun _ hs ↦ by cases hs)
    | succ k => exact red_mRen (hσ k D hk) Nat.succ

/-- **Strong normalization of higher-order BTT macros (`main.tex:571-574`)**: every well-typed
higher-order macro expression is strongly normalizing under `MacroBetaStep` (`Cslib`'s
`Relation.SN`). -/
theorem macro_strong_normalization {Δ : List MacroShape} {e : MacroExpr} {A : MacroShape}
    (ht : HasMacroShape Δ e A) : Relation.SN MacroBetaStep e := by
  have h := (red_cr1_cr3 A).1 _ (fundamental_red ht (ρ := id) (σ := MacroExpr.mvar)
    fun k B _ ↦ (red_cr1_cr3 B).2 (.mvar k) trivial (fun _ hs ↦ by cases hs))
  rwa [bRen_id, mPSubst_mvar] at h

/-- Every dependently well-typed macro expression (`HasMacroType`, `main.tex:557-568`) is strongly
normalizing under `MacroBetaStep`. -/
theorem macro_strong_normalization_dep {Γm : List (MacroExpr × MacroShape)} {e M : MacroExpr}
    {A : MacroShape} (ht : HasMacroType Γm e M A) : Relation.SN MacroBetaStep e :=
  macro_strong_normalization (hasMacroType_shape ht)

/-- Every well-typed higher-order macro expression is normalizable (via `Cslib`'s
`Relation.SN.normalizable`). -/
theorem macro_normalizable {Δ : List MacroShape} {e : MacroExpr} {A : MacroShape}
    (ht : HasMacroShape Δ e A) : Relation.Normalizable MacroBetaStep e :=
  (macro_strong_normalization ht).normalizable

end StrongNormalization

section BaseNormalFormAndIsoInvariance

private theorem normal_closed_not_mapp {t : MacroExpr} {A : MacroShape}
    (ht : HasMacroShape [] t A) (hn : Relation.Normal MacroBetaStep t) :
    (∀ A₁ A₂, A = .arrow A₁ A₂ → ∃ ty body, t = .mlam ty body) ∧
    (A = .base → ∃ e : Expr, t = ofExpr e) := by
  generalize hΔ : ([] : List MacroShape) = Δ at ht
  induction ht with
  | op0 o =>
    refine ⟨fun _ _ h ↦ (by cases h), fun _ ↦ ?_⟩
    cases o with
    | bvar n => exact ⟨.var n, rfl⟩
    | setType => exact ⟨.setType, rfl⟩
    | boolType => exact ⟨.boolType, rfl⟩
    | boolLit b => exact ⟨.boolLit b, rfl⟩
  | op1 o _ ih =>
    refine ⟨fun _ _ h ↦ (by cases h), fun _ ↦ ?_⟩
    have hna : Relation.Normal MacroBetaStep _ :=
      (Relation.normal_iff _ _).mpr fun a' ha' ↦ (Relation.normal_iff _ _).mp hn _ (.op1 ha')
    obtain ⟨e, rfl⟩ := (ih hna hΔ).2 rfl
    cases o with
    | fst => exact ⟨.fst e, rfl⟩
    | snd => exact ⟨.snd e, rfl⟩
    | notE => exact ⟨.notE e, rfl⟩
  | op2 o _ _ ih1 ih2 =>
    refine ⟨fun _ _ h ↦ (by cases h), fun _ ↦ ?_⟩
    have hn1 : Relation.Normal MacroBetaStep _ :=
      (Relation.normal_iff _ _).mpr fun a' ha' ↦ (Relation.normal_iff _ _).mp hn _ (.op2L ha')
    have hn2 : Relation.Normal MacroBetaStep _ :=
      (Relation.normal_iff _ _).mpr fun b' hb' ↦ (Relation.normal_iff _ _).mp hn _ (.op2R hb')
    obtain ⟨e1, rfl⟩ := (ih1 hn1 hΔ).2 rfl
    obtain ⟨e2, rfl⟩ := (ih2 hn2 hΔ).2 rfl
    cases o with
    | pair => exact ⟨.pair e1 e2, rfl⟩
    | app => exact ⟨.app e1 e2, rfl⟩
    | eq => exact ⟨.eq e1 e2, rfl⟩
    | orE => exact ⟨.orE e1 e2, rfl⟩
    | andE => exact ⟨.andE e1 e2, rfl⟩
    | impE => exact ⟨.impE e1 e2, rfl⟩
    | iffE => exact ⟨.iffE e1 e2, rfl⟩
  | bind2 o _ _ ih1 ih2 =>
    refine ⟨fun _ _ h ↦ (by cases h), fun _ ↦ ?_⟩
    have hn1 : Relation.Normal MacroBetaStep _ :=
      (Relation.normal_iff _ _).mpr fun a' ha' ↦ (Relation.normal_iff _ _).mp hn _ (.bind2L ha')
    have hn2 : Relation.Normal MacroBetaStep _ :=
      (Relation.normal_iff _ _).mpr fun b' hb' ↦ (Relation.normal_iff _ _).mp hn _ (.bind2R hb')
    obtain ⟨e1, rfl⟩ := (ih1 hn1 hΔ).2 rfl
    obtain ⟨e2, rfl⟩ := (ih2 hn2 hΔ).2 rfl
    cases o with
    | sigma => exact ⟨.sigma e1 e2, rfl⟩
    | pi => exact ⟨.pi e1 e2, rfl⟩
    | lam => exact ⟨.lam e1 e2, rfl⟩
    | sub => exact ⟨.sub e1 e2, rfl⟩
    | forallE => exact ⟨.forallE e1 e2, rfl⟩
    | existsE => exact ⟨.existsE e1 e2, rfl⟩
    | theE => exact ⟨.theE e1 e2, rfl⟩
  | op3 o _ _ _ ih1 ih2 ih3 =>
    refine ⟨fun _ _ h ↦ (by cases h), fun _ ↦ ?_⟩
    have hn1 : Relation.Normal MacroBetaStep _ :=
      (Relation.normal_iff _ _).mpr fun a' ha' ↦ (Relation.normal_iff _ _).mp hn _ (.op3_1 ha')
    have hn2 : Relation.Normal MacroBetaStep _ :=
      (Relation.normal_iff _ _).mpr fun b' hb' ↦ (Relation.normal_iff _ _).mp hn _ (.op3_2 hb')
    have hn3 : Relation.Normal MacroBetaStep _ :=
      (Relation.normal_iff _ _).mpr fun c' hc' ↦ (Relation.normal_iff _ _).mp hn _ (.op3_3 hc')
    obtain ⟨e1, rfl⟩ := (ih1 hn1 hΔ).2 rfl
    obtain ⟨e2, rfl⟩ := (ih2 hn2 hΔ).2 rfl
    obtain ⟨e3, rfl⟩ := (ih3 hn3 hΔ).2 rfl
    cases o with
    | isoEq => exact ⟨.isoEq e1 e2 e3, rfl⟩
  | mvar hk => subst hΔ; simp at hk
  | mlam _ _ =>
    exact ⟨fun _ _ _ ↦ ⟨_, _, rfl⟩, fun h ↦ (by cases h)⟩
  | mapp _ _ ih1 _ =>
    have hnf : Relation.Normal MacroBetaStep _ :=
      (Relation.normal_iff _ _).mpr fun f' hf' ↦ (Relation.normal_iff _ _).mp hn _ (.mappL hf')
    obtain ⟨ty, body, rfl⟩ := (ih1 hnf hΔ).1 _ _ rfl
    exact ((Relation.normal_iff _ _).mp hn _ (.beta ty body _)).elim
  | mpi _ _ =>
    exact ⟨fun _ _ h ↦ (by cases h), fun h ↦ (by cases h)⟩

/-- Every base BTT expression embedded via `ofExpr` is already in `MacroBetaStep`-normal form. -/
theorem normal_ofExpr (e : Expr) : Relation.Normal MacroBetaStep (ofExpr e) := by
  rw [Relation.normal_iff]
  induction e with
  | var _ | setType | boolType | boolLit _ => intro y hy; cases hy
  | fst _ ih | snd _ ih | notE _ ih =>
    intro y hy; cases hy with | op1 hs => exact ih _ hs
  | pair _ _ ih1 ih2 | app _ _ ih1 ih2 | eq _ _ ih1 ih2 | orE _ _ ih1 ih2
  | andE _ _ ih1 ih2 | impE _ _ ih1 ih2 | iffE _ _ ih1 ih2 =>
    intro y hy; cases hy with
    | op2L hs => exact ih1 _ hs
    | op2R hs => exact ih2 _ hs
  | sigma _ _ ih1 ih2 | pi _ _ ih1 ih2 | lam _ _ ih1 ih2 | sub _ _ ih1 ih2
  | forallE _ _ ih1 ih2 | existsE _ _ ih1 ih2 | theE _ _ ih1 ih2 =>
    intro y hy; cases hy with
    | bind2L hs => exact ih1 _ hs
    | bind2R hs => exact ih2 _ hs
  | isoEq _ _ _ ih1 ih2 ih3 =>
    intro y hy; cases hy with
    | op3_1 hs => exact ih1 _ hs
    | op3_2 hs => exact ih2 _ hs
    | op3_3 hs => exact ih3 _ hs

/-- **Base-language normal form theorem (`main.tex:571-574`)**: every closed `.base`-shaped
higher-order macro expression `t` (with no free macro variables) strongly normalizes under
β-reduction to a base BTT expression `ofExpr e`. -/
theorem macro_normalizes_to_base {t : MacroExpr} (ht : HasMacroShape [] t .base) :
    Relation.SN MacroBetaStep t ∧
    ∃ e : Expr, Relation.ReflTransGen MacroBetaStep t (ofExpr e) ∧
      Relation.Normal MacroBetaStep (ofExpr e) := by
  have hsn := macro_strong_normalization ht
  obtain ⟨nf, hred, hnorm⟩ := hsn.normalizable
  have hnf_ty := macro_subject_reduction_rtc ht hred
  obtain ⟨e, rfl⟩ := (normal_closed_not_mapp hnf_ty hnorm).2 rfl
  exact ⟨hsn, e, hred, hnorm⟩

/-- **Macro predicates respect isomorphism (`main.tex:576-580`)**: given any closed macro predicate
`P : MacroExpr` of shape `.arrow .base .base`, `P[var 0]` strongly normalizes to a base BTT
expression `ofExpr φ`, and whenever that base expression `φ` is a well-formed Boolean formula in
context `Γ; x : σ` (for a well-formed class `σ`), any isomorphic structures `N =_σ N'` satisfy
`φ[N] ↔ φ[N']`. -/
theorem macro_pred_respects_iso {Γ : Ctx} {σ N N' : Expr} {P : MacroExpr}
    (hP : HasMacroShape [] P (.arrow .base .base))
    (hσ : IsClass.{u} Γ σ)
    (hN : HasType.{u} Γ N σ) (hN' : HasType.{u} Γ N' σ)
    (hiso : Valid.{u} Γ (.isoEq σ N N')) :
    ∃ φ : Expr,
      Relation.ReflTransGen MacroBetaStep (.mapp P (ofExpr (.var 0))) (ofExpr φ) ∧
      Relation.Normal MacroBetaStep (ofExpr φ) ∧
      (HasType.{u} (.decl σ :: Γ) φ .boolType →
        Valid.{u} Γ (.iffE (subst0 N φ) (subst0 N' φ))) := by
  have ⟨_, φ, hred, hnorm⟩ :=
    macro_normalizes_to_base (.mapp hP (hasMacroShape_ofExpr [] (.var 0)))
  refine ⟨φ, hred, hnorm, fun hφ ↦ ?_⟩
  have hφN : HasType.{u} Γ (subst0 N φ) .boolType := by
    simpa [subst0_eq_psubst] using hasType_subst0 (Or.inr hσ) hN hφ
  have hφN' : HasType.{u} Γ (subst0 N' φ) .boolType := by
    simpa [subst0_eq_psubst] using hasType_subst0 (Or.inr hσ) hN' hφ
  refine ⟨hasType_iffE hφN hφN', fun ρ hρ ↦ ?_⟩
  rw [eval_iffE, eval_subst0_of_wf (Or.inr hσ) hN hφ.2.1 hρ,
    eval_subst0_of_wf (Or.inr hσ) hN' hφ.2.1 hρ]
  have hisoρ := hiso.2 ρ hρ
  obtain ⟨t, ht, hv1, hv2⟩ := (eval_isoEq_eq_true_iff_exists_typeIso hσ.2.2
    (hN.2.2.2 ρ hρ) (hN'.2.2.2 ρ hρ)).mp hisoρ
  obtain ⟨θ_id, hθ_id, h1, h2, hid⟩ := (wfCtx_ctxParam hσ.1).idIso ρ hρ
  have hrep : ∀ k, IsoEnv.ofEnv ρ k = θ_id k ∨
      (IsIdTree (θ_id k) ∧ IsoEnv.ofEnv ρ k = .fixed (θ_id k).val₁ (θ_id k).val₁) := fun k ↦
    Or.inr ⟨hid k, by simp [IsoEnv.ofEnv_at, ← congrFun h1 k, IsoEnv.env₁_at]⟩
  have ht' : TypeIso θ_id σ t :=
    (typeIso_eq_of_replace_idTrees (wfCtx_ctxParam hσ.1) (isType_goodType (Or.inr hσ))
      hθ_id hrep).mp ht
  have heq := parametricity_bool hφ (ctxIso_cons hθ_id ht')
  have he1 : (IsoEnv.cons t θ_id).env₁ = Env.cons (evalElem ρ N) ρ := by
    funext k; cases k with
    | zero => simpa [IsoEnv.env₁_at] using hv1
    | succ k => simpa [IsoEnv.env₁_at] using congrFun h1 k
  have he2 : (IsoEnv.cons t θ_id).env₂ = Env.cons (evalElem ρ N') ρ := by
    funext k; cases k with
    | zero => simpa [IsoEnv.env₂_at] using hv2
    | succ k => simpa [IsoEnv.env₂_at] using congrFun h2 k
  rw [he1, he2] at heq
  rw [heq]
  simp [valProp_eq_true]

/-- Non-degenerate higher-order macro witness: the second-order combinator
`twice = λ F : (Base → Base), λ x : Base, F[F[x]]` applied to `dup = λ y : Base, pair(y, y)`
and `var 0` is well-typed and β-normalizes in 4 steps to the nested base pair `((x, x), (x, x))`. -/
theorem macro_higher_order_witness :
    let baseTy : MacroExpr := ofExpr .setType
    let arrTy : MacroExpr := .mpi baseTy baseTy
    let twice : MacroExpr :=
      .mlam arrTy (.mlam baseTy (.mapp (.mvar 1) (.mapp (.mvar 1) (.mvar 0))))
    let dup : MacroExpr := .mlam baseTy (.op2 .pair (.mvar 0) (.mvar 0))
    let term : MacroExpr := .mapp (.mapp twice dup) (ofExpr (.var 0))
    let expected : Expr := .pair (.pair (.var 0) (.var 0)) (.pair (.var 0) (.var 0))
    HasMacroShape [] term .base ∧
    Relation.SN MacroBetaStep term ∧
    Relation.ReflTransGen MacroBetaStep term (ofExpr expected) ∧
    Relation.Normal MacroBetaStep (ofExpr expected) := by
  intro baseTy arrTy twice dup term expected
  have hbase : HasMacroShape [] baseTy .base := hasMacroShape_ofExpr [] .setType
  have harr : HasMacroShape [] arrTy .mtype :=
    .mpi hbase (hasMacroShape_ofExpr [.base] .setType)
  have htwice : HasMacroShape [] twice (.arrow (.arrow .base .base) (.arrow .base .base)) :=
    .mlam harr (.mlam (hasMacroShape_ofExpr [.arrow .base .base] .setType)
      (.mapp (.mvar rfl) (.mapp (.mvar rfl) (.mvar rfl))))
  have hdup : HasMacroShape [] dup (.arrow .base .base) :=
    .mlam hbase (.op2 .pair (.mvar rfl) (.mvar rfl))
  have hterm : HasMacroShape [] term .base :=
    .mapp (.mapp htwice hdup) (hasMacroShape_ofExpr [] (.var 0))
  refine ⟨hterm, macro_strong_normalization hterm, ?_, normal_ofExpr expected⟩
  have s1 : MacroBetaStep term (.mapp (.mlam baseTy (.mapp dup (.mapp dup (.mvar 0))))
      (ofExpr (.var 0))) :=
    .mappL (.beta arrTy _ dup)
  have s2 : MacroBetaStep (.mapp (.mlam baseTy (.mapp dup (.mapp dup (.mvar 0)))) (ofExpr (.var 0)))
      (.mapp dup (.mapp dup (ofExpr (.var 0)))) :=
    .beta baseTy _ (ofExpr (.var 0))
  have s3 : MacroBetaStep (.mapp dup (.mapp dup (ofExpr (.var 0))))
      (.mapp dup (.op2 .pair (ofExpr (.var 0)) (ofExpr (.var 0)))) :=
    .mappR (.beta baseTy _ (ofExpr (.var 0)))
  have s4 : MacroBetaStep (.mapp dup (.op2 .pair (ofExpr (.var 0)) (ofExpr (.var 0))))
      (ofExpr expected) :=
    .beta baseTy _ (.op2 .pair (ofExpr (.var 0)) (ofExpr (.var 0)))
  exact .head s1 (.head s2 (.head s3 (.single s4)))

end BaseNormalFormAndIsoInvariance

end

end Papers.arxiv_2104_08958
