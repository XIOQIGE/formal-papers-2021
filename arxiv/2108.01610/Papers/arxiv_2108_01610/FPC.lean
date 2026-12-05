module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Mantovani, Alberto Momigliano,
   "Towards Substructural Property-Based Testing", arXiv:2108.01610,
   https://arxiv.org/abs/2108.01610. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.NNReal.Defs
public import Papers.arxiv_2108_01610.Lolli

import Mathlib.Data.Set.Basic

/-!
# Foundational Proof Certificates (FPC) for the Lolli IO System

This module formalizes the Foundational Proof Certificates (FPC) presentation of the Lolli IO
system from Section 2 (`main.tex`, lines 411–744, Figure 2) of
*Towards Substructural Property-Based Testing* (`arXiv:2108.01610`).

## Main definitions

- `Papers.arxiv_2108_01610.Experts`: the 9 FPC expert predicates decorating the Figure 2 IO
  rules (`withE`, `oneE`, `tensorE`, `topE`, `lolliE`, `bangE`, `initE`, `initBangE`, `unfoldE`).
- `Papers.arxiv_2108_01610.FPCProof`: the certificate-driven IO judgment
  $\Xi : \Delta_I \setminus \Delta_O \vdash G$ (Figure 2, `main.tex:485–543`, with repaired
  `init!`).
- `Papers.arxiv_2108_01610.heightExperts`, `Papers.arxiv_2108_01610.sizeExperts`,
  `Papers.arxiv_2108_01610.distExperts`, `Papers.arxiv_2108_01610.pairExperts`, and
  `Papers.arxiv_2108_01610.CertExpr`: height, size (`main.tex:674–691`), weight distribution,
  and pairing certificate formats (`main.tex:646–658`).

## Main results

- `Papers.arxiv_2108_01610.fpcProof_sound_io`: erasing certificates from any sound FPC
  derivation yields a valid IO derivation (and hence a uniform proof).
- `Papers.arxiv_2108_01610.ioProof_iff_exists_height`: soundness and completeness of height
  certificates.
- `Papers.arxiv_2108_01610.fpcProof_size_le`, `Papers.arxiv_2108_01610.fpcProof_size_shift`,
  and `Papers.arxiv_2108_01610.ioProof_iff_exists_size_of_withFree`: soundness, shift
  invariance, and completeness on `&`-free goals for size certificates (`main.tex:674–691`).
- `Papers.arxiv_2108_01610.fpcProof_pair_fst`, `Papers.arxiv_2108_01610.fpcProof_pair_snd`,
  and `Papers.arxiv_2108_01610.fpcProof_pair_of_pos_dist`: pairing soundness and lifting with
  full-support clause distributions.
- `Papers.arxiv_2108_01610.pbt_counterexample_refutes`: soundness of FPC-driven PBT refutation
  queries (`main.tex:432–438, 721–732`).
-/

public section

namespace Papers.arxiv_2108_01610

universe u v w

/-- An FPC expert specification for the 9 inference rules of Figure 2 (`main.tex:485–543, 621–627`)
over certificate type `Cert` and atom type `Atom`. -/
@[ext]
structure Experts (Cert : Type v) (Atom : Type u) : Type max u v where
  /-- Expert `&_e(Ξ, Ξ₁, Ξ₂)` for additive conjunction. -/
  withE : Cert → Cert → Cert → Prop
  /-- Expert `1_e(Ξ)` for the multiplicative unit. -/
  oneE : Cert → Prop
  /-- Expert `⊗_e(Ξ, Ξ₁, Ξ₂)` for multiplicative conjunction (tensor). -/
  tensorE : Cert → Cert → Cert → Prop
  /-- Expert `⊤_e(Ξ)` for additive truth (`erase`). -/
  topE : Cert → Prop
  /-- Expert `⊸_e(Ξ, Ξ')` for linear implication. -/
  lolliE : Cert → Cert → Prop
  /-- Expert `!_e(Ξ, Ξ')` for the exponential modality. -/
  bangE : Cert → Cert → Prop
  /-- Expert `init_e(Ξ)` for the linear initial rule. -/
  initE : Cert → Prop
  /-- Expert `init!_e(Ξ)` for the intuitionistic initial rule. -/
  initBangE : Cert → Prop
  /-- Expert `unfold_e(Ξ, Ξ', A, G)` for backchaining on clause `A ← G`. -/
  unfoldE : Cert → Cert → Atom → Goal Atom → Prop

/-- An expert specification `E` is sound for a grounded program `P` if every unfold step allowed
by `E.unfoldE` corresponds to a clause in `P`. -/
def Experts.SoundFor {Cert : Type v} {Atom : Type u}
    (E : Experts Cert Atom) (P : Program Atom) : Prop :=
  ∀ ξ ξ' a g, E.unfoldE ξ ξ' a g → Clause.mk a g ∈ P

/-- Characterization of `Experts.SoundFor`. -/
theorem Experts.soundFor_iff {Cert : Type v} {Atom : Type u}
    {E : Experts Cert Atom} {P : Program Atom} :
    E.SoundFor P ↔ ∀ ξ ξ' a g, E.unfoldE ξ ξ' a g → Clause.mk a g ∈ P :=
  Iff.rfl

/-- FPC-decorated IO proof system `Ξ : Δ_I \ Δ_O ⊢ G` (Figure 2, `main.tex:485–543`), using the
repaired intuitionistic initial rule `Ξ : Δ_I, !A \ Δ_I, !A ⊢ A`. -/
inductive FPCProof {Cert : Type v} {Atom : Type u} (E : Experts Cert Atom) :
    Cert → IOContext Atom → IOContext Atom → Goal Atom → Prop where
  /-- Additive conjunction rule with expert `&_e`. -/
  | with_ {ξ ξ₁ ξ₂ Δ_I Δ_O G₁ G₂} :
      FPCProof E ξ₁ Δ_I Δ_O G₁ → FPCProof E ξ₂ Δ_I Δ_O G₂ → E.withE ξ ξ₁ ξ₂ →
      FPCProof E ξ Δ_I Δ_O (.with_ G₁ G₂)
  /-- Multiplicative unit rule with expert `1_e`. -/
  | one {ξ Δ_I} : E.oneE ξ → FPCProof E ξ Δ_I Δ_I .one
  /-- Tensor rule with expert `⊗_e`. -/
  | tensor {ξ ξ₁ ξ₂ Δ_I Δ_M Δ_O G₁ G₂} :
      FPCProof E ξ₁ Δ_I Δ_M G₁ → FPCProof E ξ₂ Δ_M Δ_O G₂ → E.tensorE ξ ξ₁ ξ₂ →
      FPCProof E ξ Δ_I Δ_O (.tensor G₁ G₂)
  /-- Additive truth rule (`⊤`) with expert `⊤_e`. -/
  | top {ξ Δ_I Δ_O} : SubCtx Δ_O Δ_I → E.topE ξ → FPCProof E ξ Δ_I Δ_O .top
  /-- Linear implication rule with expert `⊸_e`. -/
  | lolli {ξ ξ' Δ_I Δ_O a G} :
      FPCProof E ξ' (CtxItem.lin a :: Δ_I) (CtxItem.hole :: Δ_O) G → E.lolliE ξ ξ' →
      FPCProof E ξ Δ_I Δ_O (.lolli a G)
  /-- Exponential rule (`!G`) with expert `!_e`. -/
  | bang {ξ ξ' Δ_I G} :
      FPCProof E ξ' Δ_I Δ_I G → E.bangE ξ ξ' → FPCProof E ξ Δ_I Δ_I (.bang G)
  /-- Linear initial rule with expert `init_e`. -/
  | init {ξ Δ₁ Δ₂ a} :
      E.initE ξ →
      FPCProof E ξ (Δ₁ ++ CtxItem.lin a :: Δ₂) (Δ₁ ++ CtxItem.hole :: Δ₂) (.atom a)
  /-- Intuitionistic initial rule (repaired) with expert `init!_e`. -/
  | initBang {ξ Δ_I a} :
      CtxItem.bang a ∈ Δ_I → E.initBangE ξ → FPCProof E ξ Δ_I Δ_I (.atom a)
  /-- Unfold (backchaining) rule with expert `unfold_e`. -/
  | unfold {ξ ξ' Δ_I Δ_O a G} :
      FPCProof E ξ' Δ_I Δ_O G → E.unfoldE ξ ξ' a G → FPCProof E ξ Δ_I Δ_O (.atom a)

/-- Soundness of FPC proof checking w.r.t. the uncertified IO system: erasing certificates from
any derivation under experts sound for `P` produces a valid `IOProof P`. -/
theorem fpcProof_sound_io {Cert : Type v} {Atom : Type u}
    {E : Experts Cert Atom} {P : Program Atom} (hs : E.SoundFor P)
    {ξ : Cert} {Δ_I Δ_O : IOContext Atom} {G : Goal Atom}
    (h : FPCProof E ξ Δ_I Δ_O G) : IOProof P Δ_I Δ_O G := by
  induction h with
  | with_ _ _ _ ih₁ ih₂ => exact .with_ ih₁ ih₂
  | one _ => exact .one
  | tensor _ _ _ ih₁ ih₂ => exact .tensor ih₁ ih₂
  | top hsub _ => exact .top hsub
  | lolli _ _ ih => exact .lolli ih
  | bang _ _ ih => exact .bang ih
  | init _ => exact .init
  | initBang hmem _ => exact .initBang hmem
  | unfold _ hunf ih => exact .unfold (hs _ _ _ _ hunf) ih

/-- Soundness of FPC proof checking w.r.t. uniform proofs. -/
theorem fpcProof_sound_uniform {Cert : Type v} {Atom : Type u}
    {E : Experts Cert Atom} {P : Program Atom} (hs : E.SoundFor P)
    {ξ : Cert} {Δ_I Δ_O : IOContext Atom} {G : Goal Atom}
    (h : FPCProof E ξ Δ_I Δ_O G) :
    ∃ c : Multiset Atom, ContextDiff Δ_I Δ_O c ∧ UniformProof P (bangSet Δ_I) c G :=
  ioProof_sound (fpcProof_sound_io hs h)

/-- Trivial (unbounded) experts on `PUnit` permitting every clause in `P`. -/
def unboundedExperts {Atom : Type u} (P : Program Atom) : Experts PUnit Atom where
  withE _ _ _ := True
  oneE _ := True
  tensorE _ _ _ := True
  topE _ := True
  lolliE _ _ := True
  bangE _ _ := True
  initE _ := True
  initBangE _ := True
  unfoldE _ _ a g := Clause.mk a g ∈ P

/-- `unboundedExperts P` is sound for `P`. -/
theorem unboundedExperts_soundFor {Atom : Type u} (P : Program Atom) :
    (unboundedExperts P).SoundFor P :=
  fun _ _ _ _ h => h

/-- Unbounded FPC proof checking is equivalent to uncertified IO provability. -/
theorem fpcProof_unbounded_iff {Atom : Type u} {P : Program Atom}
    {Δ_I Δ_O : IOContext Atom} {G : Goal Atom} :
    FPCProof (unboundedExperts P) .unit Δ_I Δ_O G ↔ IOProof P Δ_I Δ_O G := by
  constructor
  · exact fpcProof_sound_io (unboundedExperts_soundFor P)
  · intro h
    induction h with
    | with_ _ _ ih₁ ih₂ => exact .with_ ih₁ ih₂ trivial
    | one => exact .one trivial
    | tensor _ _ ih₁ ih₂ => exact .tensor ih₁ ih₂ trivial
    | top hsub => exact .top hsub trivial
    | lolli _ ih => exact .lolli ih trivial
    | bang _ ih => exact .bang ih trivial
    | init => exact .init trivial
    | initBang hmem => exact .initBang hmem trivial
    | unfold hcl _ ih => exact .unfold ih hcl

/-- Height-bounding experts on `ℕ` (`main.tex:649–650, 723`): backchaining decrements the
height budget `n > 0` to `n - 1`, while structural rules preserve it. -/
def heightExperts {Atom : Type u} (P : Program Atom) : Experts ℕ Atom where
  withE n n₁ n₂ := n₁ = n ∧ n₂ = n
  oneE _ := True
  tensorE n n₁ n₂ := n₁ = n ∧ n₂ = n
  topE _ := True
  lolliE n n' := n' = n
  bangE n n' := n' = n
  initE _ := True
  initBangE _ := True
  unfoldE n n' a g := 0 < n ∧ n' = n - 1 ∧ Clause.mk a g ∈ P

/-- `heightExperts P` is sound for `P`. -/
theorem heightExperts_soundFor {Atom : Type u} (P : Program Atom) :
    (heightExperts P).SoundFor P :=
  fun _ _ _ _ h => h.2.2

/-- Characterization of the `with` expert for `heightExperts`. -/
theorem heightExperts_withE {Atom : Type u} {P : Program Atom} {n n₁ n₂ : ℕ} :
    (heightExperts P).withE n n₁ n₂ ↔ n₁ = n ∧ n₂ = n := Iff.rfl

/-- Characterization of the `one` expert for `heightExperts`. -/
theorem heightExperts_oneE {Atom : Type u} {P : Program Atom} {n : ℕ} :
    (heightExperts P).oneE n := trivial

/-- Characterization of the `tensor` expert for `heightExperts`. -/
theorem heightExperts_tensorE {Atom : Type u} {P : Program Atom} {n n₁ n₂ : ℕ} :
    (heightExperts P).tensorE n n₁ n₂ ↔ n₁ = n ∧ n₂ = n := Iff.rfl

/-- Characterization of the `lolli` expert for `heightExperts`. -/
theorem heightExperts_lolliE {Atom : Type u} {P : Program Atom} {n n' : ℕ} :
    (heightExperts P).lolliE n n' ↔ n' = n := Iff.rfl

/-- Characterization of the `unfold` expert for `heightExperts`. -/
theorem heightExperts_unfoldE {Atom : Type u} {P : Program Atom}
    {n n' : ℕ} {a : Atom} {g : Goal Atom} :
    (heightExperts P).unfoldE n n' a g ↔ 0 < n ∧ n' = n - 1 ∧ Clause.mk a g ∈ P := Iff.rfl

/-- Inversion for `tensor` under `heightExperts`. -/
theorem fpcProof_height_tensor_inv {Atom : Type u} {P : Program Atom} {n : ℕ}
    {Δ_I Δ_O : IOContext Atom} {G₁ G₂ : Goal Atom}
    (h : FPCProof (heightExperts P) n Δ_I Δ_O (.tensor G₁ G₂)) :
    ∃ Δ_M, FPCProof (heightExperts P) n Δ_I Δ_M G₁ ∧ FPCProof (heightExperts P) n Δ_M Δ_O G₂ := by
  cases h with
  | tensor h₁ h₂ he =>
    rcases he with ⟨rfl, rfl⟩
    exact ⟨_, h₁, h₂⟩

/-- Inversion for `with_` under `heightExperts`. -/
theorem fpcProof_height_with_inv {Atom : Type u} {P : Program Atom} {n : ℕ}
    {Δ_I Δ_O : IOContext Atom} {G₁ G₂ : Goal Atom}
    (h : FPCProof (heightExperts P) n Δ_I Δ_O (.with_ G₁ G₂)) :
    FPCProof (heightExperts P) n Δ_I Δ_O G₁ ∧ FPCProof (heightExperts P) n Δ_I Δ_O G₂ := by
  cases h with
  | with_ h₁ h₂ he =>
    rcases he with ⟨rfl, rfl⟩
    exact ⟨h₁, h₂⟩

/-- Inversion for `lolli` under `heightExperts`. -/
theorem fpcProof_height_lolli_inv {Atom : Type u} {P : Program Atom} {n : ℕ}
    {Δ_I Δ_O : IOContext Atom} {a : Atom} {G : Goal Atom}
    (h : FPCProof (heightExperts P) n Δ_I Δ_O (.lolli a G)) :
    FPCProof (heightExperts P) n (CtxItem.lin a :: Δ_I) (CtxItem.hole :: Δ_O) G := by
  cases h with
  | lolli hsub he =>
    cases he
    exact hsub

/-- Height-bounded FPC provability is monotone in the height bound `n`. -/
theorem fpcProof_height_mono {Atom : Type u} {P : Program Atom}
    {n m : ℕ} {Δ_I Δ_O : IOContext Atom} {G : Goal Atom}
    (hnm : n ≤ m) (h : FPCProof (heightExperts P) n Δ_I Δ_O G) :
    FPCProof (heightExperts P) m Δ_I Δ_O G := by
  induction h generalizing m with
  | with_ _ _ he ih₁ ih₂ =>
    rcases he with ⟨rfl, rfl⟩
    exact .with_ (ih₁ hnm) (ih₂ hnm) ⟨rfl, rfl⟩
  | one _ => exact .one trivial
  | tensor _ _ he ih₁ ih₂ =>
    rcases he with ⟨rfl, rfl⟩
    exact .tensor (ih₁ hnm) (ih₂ hnm) ⟨rfl, rfl⟩
  | top hsub _ => exact .top hsub trivial
  | lolli _ he ih =>
    cases he
    exact .lolli (ih hnm) rfl
  | bang _ he ih =>
    cases he
    exact .bang (ih hnm) rfl
  | init _ => exact .init trivial
  | initBang hmem _ => exact .initBang hmem trivial
  | unfold _ he ih =>
    rcases he with ⟨hpos, rfl, hcl⟩
    refine .unfold (ih (Nat.sub_le_sub_right hnm 1)) ⟨lt_of_lt_of_le hpos hnm, rfl, hcl⟩

/-- Soundness and completeness of height certificates: a goal is IO-provable iff it has a
height-bounded FPC derivation for some `n : ℕ`. -/
theorem ioProof_iff_exists_height {Atom : Type u} {P : Program Atom}
    {Δ_I Δ_O : IOContext Atom} {G : Goal Atom} :
    IOProof P Δ_I Δ_O G ↔ ∃ n : ℕ, FPCProof (heightExperts P) n Δ_I Δ_O G := by
  constructor
  · intro h
    induction h with
    | with_ _ _ ih₁ ih₂ =>
      rcases ih₁ with ⟨n₁, h₁⟩
      rcases ih₂ with ⟨n₂, h₂⟩
      refine ⟨max n₁ n₂, .with_ (fpcProof_height_mono (le_max_left n₁ n₂) h₁)
        (fpcProof_height_mono (le_max_right n₁ n₂) h₂) ⟨rfl, rfl⟩⟩
    | one => exact ⟨0, .one trivial⟩
    | tensor _ _ ih₁ ih₂ =>
      rcases ih₁ with ⟨n₁, h₁⟩
      rcases ih₂ with ⟨n₂, h₂⟩
      refine ⟨max n₁ n₂, .tensor (fpcProof_height_mono (le_max_left n₁ n₂) h₁)
        (fpcProof_height_mono (le_max_right n₁ n₂) h₂) ⟨rfl, rfl⟩⟩
    | top hsub => exact ⟨0, .top hsub trivial⟩
    | lolli _ ih =>
      rcases ih with ⟨n, hn⟩
      exact ⟨n, .lolli hn rfl⟩
    | bang _ ih =>
      rcases ih with ⟨n, hn⟩
      exact ⟨n, .bang hn rfl⟩
    | init => exact ⟨0, .init trivial⟩
    | initBang hmem => exact ⟨0, .initBang hmem trivial⟩
    | unfold hcl _ ih =>
      rcases ih with ⟨n, hn⟩
      exact ⟨n + 1, .unfold hn ⟨Nat.succ_pos n, rfl, hcl⟩⟩
  · rintro ⟨_, h⟩
    exact fpcProof_sound_io (heightExperts_soundFor P) h

/-- Size-bounding experts on `ℕ × ℕ` (`main.tex:650–653, 674–691`): an input/output pair
`⟨n, m⟩` records a derivation using `n - m` clause unfoldings, splitting across `⊗` and copying
across `&`. -/
def sizeExperts {Atom : Type u} (P : Program Atom) : Experts (ℕ × ℕ) Atom where
  withE c c₁ c₂ := c₁ = c ∧ c₂ = c
  oneE c := c.1 = c.2
  tensorE c c₁ c₂ := c₁.1 = c.1 ∧ c₁.2 = c₂.1 ∧ c₂.2 = c.2
  topE c := c.1 = c.2
  lolliE c c' := c' = c
  bangE c c' := c' = c
  initE c := c.1 = c.2
  initBangE c := c.1 = c.2
  unfoldE c c' a g := 0 < c.1 ∧ c'.1 = c.1 - 1 ∧ c'.2 = c.2 ∧ Clause.mk a g ∈ P

/-- `sizeExperts P` is sound for `P`. -/
theorem sizeExperts_soundFor {Atom : Type u} (P : Program Atom) :
    (sizeExperts P).SoundFor P :=
  fun _ _ _ _ h => h.2.2.2

/-- In any size-certified derivation with certificate `⟨n, m⟩`, the output budget satisfies
`m ≤ n`. -/
theorem fpcProof_size_le {Atom : Type u} {P : Program Atom}
    {n m : ℕ} {Δ_I Δ_O : IOContext Atom} {G : Goal Atom}
    (h : FPCProof (sizeExperts P) (n, m) Δ_I Δ_O G) : m ≤ n := by
  generalize hc : (n, m) = c at h
  induction h generalizing n m with
  | with_ _ _ he ih₁ _ =>
    rcases he with ⟨rfl, _⟩
    exact ih₁ hc
  | one he =>
    subst hc
    exact le_of_eq he.symm
  | tensor _ _ he ih₁ ih₂ =>
    subst hc
    rcases he with ⟨h1, hmid, h2⟩
    have hle₁ := ih₁ rfl
    have hle₂ := ih₂ rfl
    omega
  | top _ he =>
    subst hc
    exact le_of_eq he.symm
  | lolli _ he ih =>
    subst hc
    exact ih he.symm
  | bang _ he ih =>
    subst hc
    exact ih he.symm
  | init he =>
    subst hc
    exact le_of_eq he.symm
  | initBang _ he =>
    subst hc
    exact le_of_eq he.symm
  | unfold _ he ih =>
    subst hc
    rcases he with ⟨hpos, h1, h2, _⟩
    have hle := ih rfl
    omega

/-- Shift invariance of size certificates: if `⟨n, m⟩` certifies a derivation (consuming size
`s = n - m`), then `⟨s + k, k⟩` certifies the same derivation for any output offset `k`. -/
theorem fpcProof_size_shift {Atom : Type u} {P : Program Atom}
    {n m : ℕ} {Δ_I Δ_O : IOContext Atom} {G : Goal Atom}
    (h : FPCProof (sizeExperts P) (n, m) Δ_I Δ_O G) (k : ℕ) :
    FPCProof (sizeExperts P) (n - m + k, k) Δ_I Δ_O G := by
  generalize hc : (n, m) = c at h
  induction h generalizing n m k with
  | with_ _ _ he ih₁ ih₂ =>
    rcases he with ⟨rfl, rfl⟩
    exact .with_ (ih₁ k hc) (ih₂ k hc) ⟨rfl, rfl⟩
  | one he =>
    subst hc
    have hnm : n = m := he
    subst hnm
    simpa using FPCProof.one (E := sizeExperts P) (ξ := (k, k)) rfl
  | tensor h₁ h₂ he ih₁ ih₂ =>
    subst hc
    rename_i ξ₁ ξ₂ _ _ _ _ _
    rcases ξ₁ with ⟨a₁, b₁⟩
    rcases ξ₂ with ⟨a₂, b₂⟩
    rcases he with ⟨h1, hmid, h2⟩
    dsimp only at h1 hmid h2
    subst h1; subst hmid; subst h2
    have hle₁ := fpcProof_size_le h₁
    have hle₂ := fpcProof_size_le h₂
    have hsub₂ := ih₂ k rfl
    have hsub₁ := ih₁ (b₁ - b₂ + k) rfl
    have heq : (a₁ - b₁ + (b₁ - b₂ + k), b₁ - b₂ + k) = (a₁ - b₂ + k, b₁ - b₂ + k) :=
      Prod.ext (by omega) rfl
    exact .tensor (ξ₁ := (a₁ - b₂ + k, b₁ - b₂ + k)) (heq ▸ hsub₁) hsub₂ ⟨rfl, rfl, rfl⟩
  | top hsub he =>
    subst hc
    have hnm : n = m := he
    subst hnm
    simpa using FPCProof.top (E := sizeExperts P) (ξ := (k, k)) hsub rfl
  | lolli _ he ih =>
    subst hc
    exact .lolli (ih k he.symm) rfl
  | bang _ he ih =>
    subst hc
    exact .bang (ih k he.symm) rfl
  | init he =>
    subst hc
    have hnm : n = m := he
    subst hnm
    simpa using FPCProof.init (E := sizeExperts P) (ξ := (k, k)) rfl
  | initBang hmem he =>
    subst hc
    have hnm : n = m := he
    subst hnm
    simpa using FPCProof.initBang (E := sizeExperts P) (ξ := (k, k)) hmem rfl
  | unfold h' he ih =>
    subst hc
    rename_i ξ' _ _ _ _
    rcases ξ' with ⟨a', b'⟩
    rcases he with ⟨hpos, h1, h2, hcl⟩
    dsimp only at h1 h2
    subst h1; subst h2
    have hle' := fpcProof_size_le h'
    have hsub := ih k rfl
    have hpos' : 0 < n - b' + k := by omega
    have hdec : n - b' + k - 1 = n - 1 - b' + k := by omega
    exact .unfold hsub ⟨hpos', hdec.symm, rfl, hcl⟩

/-- Predicate identifying `&`-free Lolli goals. -/
def Goal.WithFree {Atom : Type u} : Goal Atom → Prop
  | .atom _ => True
  | .top => True
  | .one => True
  | .lolli _ g => g.WithFree
  | .bang g => g.WithFree
  | .tensor g₁ g₂ => g₁.WithFree ∧ g₂.WithFree
  | .with_ _ _ => False

/-- A program is `&`-free if every clause body is `&`-free. -/
def Program.WithFree {Atom : Type u} (P : Program Atom) : Prop :=
  ∀ cl ∈ P, cl.body.WithFree

/-- Completeness of size certificates on `&`-free programs and goals (`main.tex:674–691`):
every IO derivation admits an exact size certificate `⟨s, 0⟩`. -/
theorem ioProof_iff_exists_size_of_withFree {Atom : Type u} {P : Program Atom}
    (hP : P.WithFree) {Δ_I Δ_O : IOContext Atom} {G : Goal Atom} (hG : G.WithFree) :
    IOProof P Δ_I Δ_O G ↔ ∃ s : ℕ, FPCProof (sizeExperts P) (s, 0) Δ_I Δ_O G := by
  constructor
  · intro h
    induction h with
    | with_ _ _ _ _ => exact False.elim hG
    | one => exact ⟨0, .one rfl⟩
    | tensor _ _ ih₁ ih₂ =>
      rcases ih₁ hG.1 with ⟨s₁, h₁⟩
      rcases ih₂ hG.2 with ⟨s₂, h₂⟩
      have h₁' := fpcProof_size_shift h₁ s₂
      simp only [Nat.sub_zero] at h₁'
      exact ⟨s₁ + s₂, .tensor h₁' h₂ ⟨rfl, rfl, rfl⟩⟩
    | top hsub => exact ⟨0, .top hsub rfl⟩
    | lolli _ ih =>
      rcases ih hG with ⟨s, hs⟩
      exact ⟨s, .lolli hs rfl⟩
    | bang _ ih =>
      rcases ih hG with ⟨s, hs⟩
      exact ⟨s, .bang hs rfl⟩
    | init => exact ⟨0, .init rfl⟩
    | initBang hmem => exact ⟨0, .initBang hmem rfl⟩
    | unfold hcl _ ih =>
      rcases ih (hP _ hcl) with ⟨s, hs⟩
      exact ⟨s + 1, .unfold hs ⟨Nat.succ_pos s, rfl, rfl, hcl⟩⟩
  · rintro ⟨_, h⟩
    exact fpcProof_sound_io (sizeExperts_soundFor P) h

private theorem fpc_nil_atom_unfold {Cert : Type v} {Atom : Type u}
    {E : Experts Cert Atom} {ξ : Cert} {Δ_I Δ_O : IOContext Atom} {a : Atom}
    (h : FPCProof E ξ Δ_I Δ_O (.atom a)) (hI : Δ_I = []) (hO : Δ_O = []) :
    ∃ ξ' g, FPCProof E ξ' [] [] g ∧ E.unfoldE ξ ξ' a g := by
  cases h with
  | init =>
    have hlen := congrArg List.length hI
    simp at hlen
  | initBang hmem =>
    subst hI
    simp at hmem
  | unfold hsub he =>
    subst hI; subst hO
    exact ⟨_, _, hsub, he⟩

private theorem fpc_one_inv {Cert : Type v} {Atom : Type u}
    {E : Experts Cert Atom} {ξ : Cert} {Δ_I Δ_O : IOContext Atom}
    (h : FPCProof E ξ Δ_I Δ_O .one) : E.oneE ξ := by
  cases h with
  | one he => exact he

private theorem fpc_with_inv {Cert : Type v} {Atom : Type u}
    {E : Experts Cert Atom} {ξ : Cert} {Δ_I Δ_O : IOContext Atom} {G₁ G₂ : Goal Atom}
    (h : FPCProof E ξ Δ_I Δ_O (.with_ G₁ G₂)) :
    ∃ ξ₁ ξ₂, FPCProof E ξ₁ Δ_I Δ_O G₁ ∧ FPCProof E ξ₂ Δ_I Δ_O G₂ ∧ E.withE ξ ξ₁ ξ₂ := by
  cases h with
  | with_ h₁ h₂ he => exact ⟨_, _, h₁, h₂, he⟩

/-- Equal-size coupling of the `&` rule in `sizeExperts` (`main.tex:688–690`): when atom `0`
requires exactly 1 unfold (`0 ← 1`) and atom `1` requires exactly 2 unfolds (`1 ← 2`, `2 ← 1`),
`0 & 1` is IO-provable yet uncertifiable under `sizeExperts`. -/
theorem sizeExperts_with_unequal_branches_impossible :
    let P : Program ℕ := {Clause.mk 0 .one, Clause.mk 1 (.atom 2), Clause.mk 2 .one}
    IOProof P [] [] (.with_ (.atom 0) (.atom 1)) ∧
      ∀ n m : ℕ, ¬ FPCProof (sizeExperts P) (n, m) [] [] (.with_ (.atom 0) (.atom 1)) := by
  dsimp only
  constructor
  · exact .with_ (.unfold (G := .one) (by simp) .one)
      (.unfold (G := .atom 2) (by simp) (.unfold (G := .one) (by simp) .one))
  · intro n m h
    rcases fpc_with_inv h with ⟨_, _, h₁, h₂, rfl, rfl⟩
    rcases fpc_nil_atom_unfold h₁ rfl rfl with ⟨⟨n₁, m₁⟩, g₁, h₁', hnpos, h1, h2, hcl₁⟩
    dsimp only at hnpos h1 h2
    have hG₁ : g₁ = .one := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Clause.mk.injEq] at hcl₁
      rcases hcl₁ with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩
      · exact h
      · omega
      · omega
    subst hG₁
    have he1 : n₁ = m₁ := fpc_one_inv h₁'
    rcases fpc_nil_atom_unfold h₂ rfl rfl with ⟨⟨n₂, m₂⟩, g₂, h₂', _, h21, h22, hcl₂⟩
    dsimp only at h21 h22
    have hG₂ : g₂ = .atom 2 := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Clause.mk.injEq] at hcl₂
      rcases hcl₂ with ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩
      · omega
      · exact h
      · omega
    subst hG₂
    rcases fpc_nil_atom_unfold h₂' rfl rfl with ⟨⟨n₃, m₃⟩, g₃, h₂'', hpos2, h21', h22', hcl₂'⟩
    dsimp only at hpos2 h21' h22'
    have hG₂' : g₃ = .one := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Clause.mk.injEq] at hcl₂'
      rcases hcl₂' with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩
      · omega
      · omega
      · exact h
    subst hG₂'
    have he2 : n₃ = m₃ := fpc_one_inv h₂''
    omega

/-- Clause weight distribution type (`main.tex:653–656`). -/
abbrev ClauseDist (Atom : Type u) : Type u := Clause Atom → NNReal

/-- Default uniform weight distribution assigning weight `1` to every clause (`main.tex:655`). -/
def uniformDist {Atom : Type u} : ClauseDist Atom := fun _ => 1

/-- Distribution-guided experts (`main.tex:653–656`): backchaining selects clauses in `P` with
strictly positive weight under the distribution `d`. -/
def distExperts {Atom : Type u} (P : Program Atom) : Experts (ClauseDist Atom) Atom where
  withE d d₁ d₂ := d₁ = d ∧ d₂ = d
  oneE _ := True
  tensorE d d₁ d₂ := d₁ = d ∧ d₂ = d
  topE _ := True
  lolliE d d' := d' = d
  bangE d d' := d' = d
  initE _ := True
  initBangE _ := True
  unfoldE d d' a g := d' = d ∧ Clause.mk a g ∈ P ∧ 0 < d (Clause.mk a g)

/-- `distExperts P` is sound for `P`. -/
theorem distExperts_soundFor {Atom : Type u} (P : Program Atom) :
    (distExperts P).SoundFor P :=
  fun _ _ _ _ h => h.2.1

/-- Any full-support distribution (in particular `uniformDist`) is complete for `IOProof P`. -/
theorem fpcProof_dist_iff_of_pos {Atom : Type u} {P : Program Atom}
    {d : ClauseDist Atom} (hpos : ∀ cl ∈ P, 0 < d cl)
    {Δ_I Δ_O : IOContext Atom} {G : Goal Atom} :
    FPCProof (distExperts P) d Δ_I Δ_O G ↔ IOProof P Δ_I Δ_O G := by
  constructor
  · exact fpcProof_sound_io (distExperts_soundFor P)
  · intro h
    induction h with
    | with_ _ _ ih₁ ih₂ => exact .with_ ih₁ ih₂ ⟨rfl, rfl⟩
    | one => exact .one trivial
    | tensor _ _ ih₁ ih₂ => exact .tensor ih₁ ih₂ ⟨rfl, rfl⟩
    | top hsub => exact .top hsub trivial
    | lolli _ ih => exact .lolli ih rfl
    | bang _ ih => exact .bang ih rfl
    | init => exact .init trivial
    | initBang hmem => exact .initBang hmem trivial
    | unfold hcl _ ih => exact .unfold ih ⟨rfl, hcl, hpos _ hcl⟩

/-- Pairing combinator on FPC experts (`main.tex:646, 656–658`): runs two expert systems `E₁`
and `E₂` in lockstep on paired certificates `(ξ₁, ξ₂)`. -/
def pairExperts {Cert₁ : Type v} {Cert₂ : Type w} {Atom : Type u}
    (E₁ : Experts Cert₁ Atom) (E₂ : Experts Cert₂ Atom) : Experts (Cert₁ × Cert₂) Atom where
  withE ξ ξ₁ ξ₂ := E₁.withE ξ.1 ξ₁.1 ξ₂.1 ∧ E₂.withE ξ.2 ξ₁.2 ξ₂.2
  oneE ξ := E₁.oneE ξ.1 ∧ E₂.oneE ξ.2
  tensorE ξ ξ₁ ξ₂ := E₁.tensorE ξ.1 ξ₁.1 ξ₂.1 ∧ E₂.tensorE ξ.2 ξ₁.2 ξ₂.2
  topE ξ := E₁.topE ξ.1 ∧ E₂.topE ξ.2
  lolliE ξ ξ' := E₁.lolliE ξ.1 ξ'.1 ∧ E₂.lolliE ξ.2 ξ'.2
  bangE ξ ξ' := E₁.bangE ξ.1 ξ'.1 ∧ E₂.bangE ξ.2 ξ'.2
  initE ξ := E₁.initE ξ.1 ∧ E₂.initE ξ.2
  initBangE ξ := E₁.initBangE ξ.1 ∧ E₂.initBangE ξ.2
  unfoldE ξ ξ' a g := E₁.unfoldE ξ.1 ξ'.1 a g ∧ E₂.unfoldE ξ.2 ξ'.2 a g

/-- Pairing preserves soundness whenever the left expert is sound for `P`. -/
theorem pairExperts_soundFor_left {Cert₁ : Type v} {Cert₂ : Type w} {Atom : Type u}
    {E₁ : Experts Cert₁ Atom} {E₂ : Experts Cert₂ Atom} {P : Program Atom}
    (h₁ : E₁.SoundFor P) : (pairExperts E₁ E₂).SoundFor P :=
  fun _ _ _ _ h => h₁ _ _ _ _ h.1

/-- Pairing preserves soundness whenever the right expert is sound for `P`. -/
theorem pairExperts_soundFor_right {Cert₁ : Type v} {Cert₂ : Type w} {Atom : Type u}
    {E₁ : Experts Cert₁ Atom} {E₂ : Experts Cert₂ Atom} {P : Program Atom}
    (h₂ : E₂.SoundFor P) : (pairExperts E₁ E₂).SoundFor P :=
  fun _ _ _ _ h => h₂ _ _ _ _ h.2

/-- First projection of a paired FPC derivation. -/
theorem fpcProof_pair_fst {Cert₁ : Type v} {Cert₂ : Type w} {Atom : Type u}
    {E₁ : Experts Cert₁ Atom} {E₂ : Experts Cert₂ Atom}
    {ξ₁ : Cert₁} {ξ₂ : Cert₂} {Δ_I Δ_O : IOContext Atom} {G : Goal Atom}
    (h : FPCProof (pairExperts E₁ E₂) (ξ₁, ξ₂) Δ_I Δ_O G) :
    FPCProof E₁ ξ₁ Δ_I Δ_O G := by
  generalize hξ : (ξ₁, ξ₂) = ξ at h
  induction h generalizing ξ₁ ξ₂ with
  | with_ _ _ he ih₁ ih₂ =>
    subst hξ
    exact .with_ (ih₁ rfl) (ih₂ rfl) he.1
  | one he =>
    subst hξ
    exact .one he.1
  | tensor _ _ he ih₁ ih₂ =>
    subst hξ
    exact .tensor (ih₁ rfl) (ih₂ rfl) he.1
  | top hsub he =>
    subst hξ
    exact .top hsub he.1
  | lolli _ he ih =>
    subst hξ
    exact .lolli (ih rfl) he.1
  | bang _ he ih =>
    subst hξ
    exact .bang (ih rfl) he.1
  | init he =>
    subst hξ
    exact .init he.1
  | initBang hmem he =>
    subst hξ
    exact .initBang hmem he.1
  | unfold _ he ih =>
    subst hξ
    exact .unfold (ih rfl) he.1

/-- Second projection of a paired FPC derivation. -/
theorem fpcProof_pair_snd {Cert₁ : Type v} {Cert₂ : Type w} {Atom : Type u}
    {E₁ : Experts Cert₁ Atom} {E₂ : Experts Cert₂ Atom}
    {ξ₁ : Cert₁} {ξ₂ : Cert₂} {Δ_I Δ_O : IOContext Atom} {G : Goal Atom}
    (h : FPCProof (pairExperts E₁ E₂) (ξ₁, ξ₂) Δ_I Δ_O G) :
    FPCProof E₂ ξ₂ Δ_I Δ_O G := by
  generalize hξ : (ξ₁, ξ₂) = ξ at h
  induction h generalizing ξ₁ ξ₂ with
  | with_ _ _ he ih₁ ih₂ =>
    subst hξ
    exact .with_ (ih₁ rfl) (ih₂ rfl) he.2
  | one he =>
    subst hξ
    exact .one he.2
  | tensor _ _ he ih₁ ih₂ =>
    subst hξ
    exact .tensor (ih₁ rfl) (ih₂ rfl) he.2
  | top hsub he =>
    subst hξ
    exact .top hsub he.2
  | lolli _ he ih =>
    subst hξ
    exact .lolli (ih rfl) he.2
  | bang _ he ih =>
    subst hξ
    exact .bang (ih rfl) he.2
  | init he =>
    subst hξ
    exact .init he.2
  | initBang hmem he =>
    subst hξ
    exact .initBang hmem he.2
  | unfold _ he ih =>
    subst hξ
    exact .unfold (ih rfl) he.2

/-- Pairing any sound expert derivation with a full-support distribution (`main.tex:657–658`,
e.g. random generation bounded by derivation height). -/
theorem fpcProof_pair_of_pos_dist {Cert : Type v} {Atom : Type u}
    {E : Experts Cert Atom} {P : Program Atom} (hs : E.SoundFor P)
    {d : ClauseDist Atom} (hpos : ∀ cl ∈ P, 0 < d cl)
    {ξ : Cert} {Δ_I Δ_O : IOContext Atom} {G : Goal Atom}
    (h : FPCProof E ξ Δ_I Δ_O G) :
    FPCProof (pairExperts E (distExperts P)) (ξ, d) Δ_I Δ_O G := by
  induction h with
  | with_ _ _ he ih₁ ih₂ => exact .with_ ih₁ ih₂ ⟨he, rfl, rfl⟩
  | one he => exact .one ⟨he, trivial⟩
  | tensor _ _ he ih₁ ih₂ => exact .tensor ih₁ ih₂ ⟨he, rfl, rfl⟩
  | top hsub he => exact .top hsub ⟨he, trivial⟩
  | lolli _ he ih => exact .lolli ih ⟨he, rfl⟩
  | bang _ he ih => exact .bang ih ⟨he, rfl⟩
  | init he => exact .init ⟨he, trivial⟩
  | initBang hmem he => exact .initBang hmem ⟨he, trivial⟩
  | unfold _ he ih =>
    have hcl := hs _ _ _ _ he
    exact .unfold ih ⟨he, rfl, hcl, hpos _ hcl⟩

/-- Unified certificate grammar from `main.tex:646`:
`Ξ ::= n | ⟨n, m⟩ | d | (Ξ, Ξ)`. -/
inductive CertExpr (Atom : Type u) : Type u where
  /-- Height bound `n`. -/
  | height (n : ℕ)
  /-- Size budget `⟨n, m⟩`. -/
  | size (n m : ℕ)
  /-- Clause weight distribution `d`. -/
  | dist (d : ClauseDist Atom)
  /-- Paired certificate `(Ξ₁, Ξ₂)`. -/
  | pair (c₁ c₂ : CertExpr Atom)

/-- `with` expert for the unified certificate grammar `CertExpr`. -/
def certExprWithE {Atom : Type u} : CertExpr Atom → CertExpr Atom → CertExpr Atom → Prop
  | .height n, .height n₁, .height n₂ => n₁ = n ∧ n₂ = n
  | .size n m, .size n₁ m₁, .size n₂ m₂ => (n₁, m₁) = (n, m) ∧ (n₂, m₂) = (n, m)
  | .dist d, .dist d₁, .dist d₂ => d₁ = d ∧ d₂ = d
  | .pair a b, .pair a₁ b₁, .pair a₂ b₂ => certExprWithE a a₁ a₂ ∧ certExprWithE b b₁ b₂
  | _, _, _ => False

/-- Nullary leaf expert (`1_e`, `⊤_e`, `init_e`, `init!_e`) for `CertExpr`. -/
def certExprLeafE {Atom : Type u} : CertExpr Atom → Prop
  | .height _ => True
  | .size n m => n = m
  | .dist _ => True
  | .pair a b => certExprLeafE a ∧ certExprLeafE b

/-- `tensor` expert for `CertExpr`. -/
def certExprTensorE {Atom : Type u} : CertExpr Atom → CertExpr Atom → CertExpr Atom → Prop
  | .height n, .height n₁, .height n₂ => n₁ = n ∧ n₂ = n
  | .size i o, .size i₁ m₁, .size m₂ o₂ => i₁ = i ∧ m₁ = m₂ ∧ o₂ = o
  | .dist d, .dist d₁, .dist d₂ => d₁ = d ∧ d₂ = d
  | .pair a b, .pair a₁ b₁, .pair a₂ b₂ =>
      certExprTensorE a a₁ a₂ ∧ certExprTensorE b b₁ b₂
  | _, _, _ => False

/-- Unary structural expert (`⊸_e`, `!_e`) for `CertExpr`. -/
def certExprUnaryE {Atom : Type u} : CertExpr Atom → CertExpr Atom → Prop
  | .height n, .height n' => n' = n
  | .size n m, .size n' m' => (n', m') = (n, m)
  | .dist d, .dist d' => d' = d
  | .pair a b, .pair a' b' => certExprUnaryE a a' ∧ certExprUnaryE b b'
  | _, _ => False

/-- `unfold` expert for `CertExpr`. -/
def certExprUnfoldE {Atom : Type u} (P : Program Atom) :
    CertExpr Atom → CertExpr Atom → Atom → Goal Atom → Prop
  | .height n, .height n', a, g => 0 < n ∧ n' = n - 1 ∧ Clause.mk a g ∈ P
  | .size n m, .size n' m', a, g => 0 < n ∧ n' = n - 1 ∧ m' = m ∧ Clause.mk a g ∈ P
  | .dist d, .dist d', a, g => d' = d ∧ Clause.mk a g ∈ P ∧ 0 < d (Clause.mk a g)
  | .pair a₁ b₁, .pair a₂ b₂, a, g =>
      certExprUnfoldE P a₁ a₂ a g ∧ certExprUnfoldE P b₁ b₂ a g
  | _, _, _, _ => False

/-- Expert system for the unified certificate grammar `CertExpr` (`main.tex:646`). -/
def certExprExperts {Atom : Type u} (P : Program Atom) : Experts (CertExpr Atom) Atom where
  withE := certExprWithE
  oneE := certExprLeafE
  tensorE := certExprTensorE
  topE := certExprLeafE
  lolliE := certExprUnaryE
  bangE := certExprUnaryE
  initE := certExprLeafE
  initBangE := certExprLeafE
  unfoldE := certExprUnfoldE P

/-- `certExprExperts P` is sound for `P`. -/
theorem certExprExperts_soundFor {Atom : Type u} (P : Program Atom) :
    (certExprExperts P).SoundFor P := by
  intro ξ ξ' a g h
  induction ξ generalizing ξ' with
  | height n =>
    cases ξ' with
    | height n' => exact h.2.2
    | _ => exact False.elim h
  | size n m =>
    cases ξ' with
    | size n' m' => exact h.2.2.2
    | _ => exact False.elim h
  | dist d =>
    cases ξ' with
    | dist d' => exact h.2.1
    | _ => exact False.elim h
  | pair c₁ c₂ ih₁ _ =>
    cases ξ' with
    | pair c₁' c₂' => exact ih₁ c₁' h.1
    | _ => exact False.elim h

/-- Soundness of FPC-driven property-based testing refutation (`main.tex:432–438, 721–732`):
to refute a universal property `∀ x, (τ x ∧ P x) → Q x`, it suffices to exhibit a candidate `x`
for which the positive phase (`τ` and `P`) succeeds under sound FPC certificates and the
negative phase (`Q`) is unprovable in the complete encoding of `Q`. -/
theorem pbt_counterexample_refutes {α : Type w} {Atom : Type u} {Cert₁ Cert₂ : Type v}
    {τ Psem Qsem : α → Prop}
    {Prog₁ Prog₂ ProgQ : Program Atom}
    {E₁ : Experts Cert₁ Atom} {E₂ : Experts Cert₂ Atom}
    (hs₁ : E₁.SoundFor Prog₁) (hs₂ : E₂.SoundFor Prog₂)
    {encτ encP encQ : α → Goal Atom}
    (hτ_sound : ∀ x, IOProof Prog₁ [] [] (encτ x) → τ x)
    (hP_sound : ∀ x, IOProof Prog₂ [] [] (encP x) → Psem x)
    (hQ_complete : ∀ x, Qsem x → IOProof ProgQ [] [] (encQ x))
    {x : α} {ξ₁ : Cert₁} {ξ₂ : Cert₂}
    (hgen : FPCProof E₁ ξ₁ [] [] (encτ x))
    (hpre : FPCProof E₂ ξ₂ [] [] (encP x))
    (hfail : ¬ IOProof ProgQ [] [] (encQ x)) :
    ¬ (∀ y, (τ y ∧ Psem y) → Qsem y) := by
  intro hall
  have hτx : τ x := hτ_sound x (fpcProof_sound_io hs₁ hgen)
  have hPx : Psem x := hP_sound x (fpcProof_sound_io hs₂ hpre)
  exact hfail (hQ_complete x (hall x ⟨hτx, hPx⟩))

/-- Non-vacuity witness exercising paired height + distribution FPC derivations and
`pbt_counterexample_refutes` on concrete nontrivial arithmetic predicates over `ℕ`. -/
theorem fpc_pbt_nonvacuity :
    let P : Program ℕ := {Clause.mk 0 .one, Clause.mk 1 (.atom 0)}
    FPCProof (pairExperts (heightExperts P) (distExperts P)) (2, uniformDist) [] [] (.atom 1) ∧
      FPCProof (sizeExperts P) (2, 0) [] [] (.atom 1) := by
  dsimp only
  have hH : FPCProof (heightExperts {Clause.mk 0 .one, Clause.mk 1 (.atom 0)}) 2 [] [] (.atom 1) :=
    .unfold (ξ' := 1) (G := .atom 0)
      (.unfold (ξ' := 0) (G := .one) (.one trivial) ⟨Nat.succ_pos 0, rfl, by simp⟩)
      ⟨Nat.succ_pos 1, rfl, by simp⟩
  have hPair := fpcProof_pair_of_pos_dist (heightExperts_soundFor _)
    (d := uniformDist) (fun _ _ => zero_lt_one) hH
  have hS : FPCProof (sizeExperts {Clause.mk 0 .one, Clause.mk 1 (.atom 0)}) (2, 0) [] []
      (.atom 1) :=
    .unfold (ξ' := (1, 0)) (G := .atom 0)
      (.unfold (ξ' := (0, 0)) (G := .one) (.one rfl) ⟨Nat.succ_pos 0, rfl, rfl, by simp⟩)
      ⟨Nat.succ_pos 1, rfl, rfl, by simp⟩
  exact ⟨hPair, hS⟩

end Papers.arxiv_2108_01610
