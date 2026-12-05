module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George Barmpalias, Lu Liu, "Irreducibility
   of enumerable betting strategies", arXiv:2112.14416, https://arxiv.org/abs/2112.14416.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_14416.BottomUpEnvelopes

import PaperLib.Computability.ComputableAnalysis.EffectiveEncoding
import TauCeti.Computability.Enumeration.Domain
import TauCeti.Computability.Primrec.Bitwise
import TauCeti.Computability.RE

/-!
# Kastergale Stage Approximations and Universal Kastergale Enumeration

Building on `Papers.arxiv_2112_14416.BottomUpEnvelopes`, this module formalizes constructive
rational stage approximations and the universal enumeration of kastergales:

1. **Stage-`s` finite partial-Boolean approximations (`partBoolApprox`, `partBoolCode`)**:
   monotonic `OptExtends` growth, uniform computability, and eventual agreement with the Kleene
   partial Boolean function `partBoolCode e_p`.
2. **Constructive kastergale stage approximations (`kasterStageRat`)**: nonnegativity, horizon
   vanishing, supermartingale property, `partBoolApprox`-sidedness, stage monotonicity,
   domination by `superEnvelope (trimmedBetList e_d s)`, and uniform computability
   (`computable_kasterStageRat`).
3. **Universal enumeration (`enumCEKastergale`)**: stage convergence, left-c.e. supermartingale
   property, and partially-computably-sidedness (`isKastergale_enumCEKastergale`).

## Main declarations

- `Papers.arxiv_2112_14416.partBoolApprox`, `Papers.arxiv_2112_14416.partBoolCode`,
  `Papers.arxiv_2112_14416.computable_partBoolApprox`,
  `Papers.arxiv_2112_14416.optExtends_partBoolApprox`.
- `Papers.arxiv_2112_14416.kasterStageRat`,
  `Papers.arxiv_2112_14416.isSupermartingale_kasterStageRat`,
  `Papers.arxiv_2112_14416.isOptSided_partBoolApprox_kasterStageRat`,
  `Papers.arxiv_2112_14416.monotone_kasterStageRat`,
  `Papers.arxiv_2112_14416.kasterStageRat_le_superEnvelope`,
  `Papers.arxiv_2112_14416.computable_kasterStageRat`.
- `Papers.arxiv_2112_14416.enumCEKastergale`,
  `Papers.arxiv_2112_14416.isPSided_partBoolCode_enumCEKastergale`,
  `Papers.arxiv_2112_14416.isKastergale_enumCEKastergale`.

## Source correspondence

Corresponds to `arXiv:2112.14416`:
- `partialsided5.tex` (Section 3, lines 21–48, constructive stage approximations of kastergales and
  the universal enumeration `enumCEKastergale`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2112_14416

open Computability
open scoped Topology

/-! ### 1. Internal computability helpers -/

private lemma symm_binaryWordEquiv_succ_lt (w : List Bool) :
    binaryWordEquiv.symm w + 1 < 2 ^ (w.length + 1) := by
  induction w with
  | nil => simp
  | cons b _ _ => cases b <;> simp [Nat.pow_succ'] <;> omega

private lemma computable_map_listRange {α β : Type*} [Primcodable α] [Primcodable β]
    {n : α → ℕ} {g : α → ℕ → β} (hn : Computable n) (hg : Computable₂ g) :
    Computable (fun a ↦ (List.range (n a)).map (g a)) :=
  Computable.list_map (Primrec.list_range.to_comp.comp hn) hg

private lemma computable_eq_bool {σ β : Type*} [Primcodable σ] [Primcodable β] [DecidableEq β]
    {f g : σ → β} (hf : Computable f) (hg : Computable g) :
    Computable (fun s ↦ decide (f s = g s)) := by
  refine (Primrec.eq.decide.to_comp.comp
    (Primrec.encode.to_comp.comp hf) (Primrec.encode.to_comp.comp hg)).of_eq fun s ↦ ?_
  simp [Encodable.encode_inj]

private lemma primrec_list_all_id : Primrec (fun l : List Bool ↦ l.all id) := by
  refine (Primrec.list_foldr Primrec.id (Primrec.const true)
    (Primrec.and.comp (Primrec.fst.comp Primrec.snd)
      (Primrec.snd.comp Primrec.snd)).to₂).of_eq fun l ↦ ?_
  dsimp only [id]
  induction l with
  | nil => rfl
  | cons b bs ih => simp [ih]

private lemma computable_list_all {σ β : Type*} [Primcodable σ] [Primcodable β]
    {f : σ → List β} {p : σ × β → Bool} (hf : Computable f) (hp : Computable p) :
    Computable (fun s ↦ (f s).all (fun b ↦ p (s, b))) :=
  (primrec_list_all_id.to_comp.comp (Computable.list_map hf hp.to₂)).of_eq fun s ↦ by
    simp [List.all_map]

/-! ### 2. Stage-`s` partial-Boolean approximations and `partBoolCode` -/

/-- Stage-`s` finite approximation of the `e_p`-th partial Boolean function on `σ.length < s`. -/
def partBoolApprox (e_p s : ℕ) (σ : List Bool) : Option Bool :=
  if σ.length < s then
    ((Denumerable.ofNat Nat.Partrec.Code e_p).evaln s (binaryWordEquiv.symm σ)).bind
      (Encodable.decode : ℕ → Option Bool)
  else none

/-- Definitional unfolding of `partBoolApprox`. -/
lemma partBoolApprox_def (e_p s : ℕ) (σ : List Bool) :
    partBoolApprox e_p s σ =
      if σ.length < s then
        ((Denumerable.ofNat Nat.Partrec.Code e_p).evaln s (binaryWordEquiv.symm σ)).bind
          (Encodable.decode : ℕ → Option Bool)
      else none := by rfl

@[simp, grind =]
lemma partBoolApprox_zero (e_p : ℕ) (σ : List Bool) : partBoolApprox e_p 0 σ = none := by
  simp [partBoolApprox_def]

/-- `partBoolApprox e_p` grows monotonically by `OptExtends` along stage indices. -/
theorem optExtends_partBoolApprox_succ (e_p s : ℕ) :
    OptExtends (partBoolApprox e_p s) (partBoolApprox e_p (s + 1)) := by
  rw [optExtends_iff]
  intro σ b h
  rw [partBoolApprox_def] at h ⊢
  split_ifs at h with hlt
  have hlt' : σ.length < s + 1 := Nat.lt_succ_of_lt hlt
  simp only [hlt', ↓reduceIte]
  obtain ⟨k, hk, hdec⟩ := Option.bind_eq_some_iff.mp h
  have hk' : k ∈ (Denumerable.ofNat Nat.Partrec.Code e_p).evaln (s + 1)
      (binaryWordEquiv.symm σ) :=
    Nat.Partrec.Code.evaln_mono (Nat.le_succ s) hk
  rw [Option.mem_def.mp hk', Option.bind_some, hdec]

/-- Transitive `OptExtends` along `s₁ ≤ s₂` for `partBoolApprox`. -/
theorem optExtends_partBoolApprox {e_p s₁ s₂ : ℕ} (h : s₁ ≤ s₂) :
    OptExtends (partBoolApprox e_p s₁) (partBoolApprox e_p s₂) := by
  induction h with
  | refl => exact OptExtends.refl _
  | @step _ _ ih => exact ih.trans (optExtends_partBoolApprox_succ e_p _)

/-- Uniform computability of `partBoolApprox` in `((e_p, s), σ)`. -/
theorem computable_partBoolApprox :
    Computable (fun q : (ℕ × ℕ) × List Bool ↦ partBoolApprox q.1.1 q.1.2 q.2) := by
  let Q := (ℕ × ℕ) × List Bool
  have he : Primrec (fun q : Q ↦ Denumerable.ofNat Nat.Partrec.Code q.1.1) :=
    (Primrec.ofNat Nat.Partrec.Code).comp (Primrec.fst.comp Primrec.fst)
  have hs : Primrec (fun q : Q ↦ q.1.2) := Primrec.snd.comp Primrec.fst
  have hσ : Computable (fun q : Q ↦ q.2) := Computable.snd
  have hcond : Computable (fun q : Q ↦ decide (q.2.length < q.1.2)) :=
    Primrec.nat_lt.decide.to_comp.comp (Computable.list_length.comp hσ) hs.to_comp
  have heval : Computable (fun q : Q ↦
      (Denumerable.ofNat Nat.Partrec.Code q.1.1).evaln q.1.2 (binaryWordEquiv.symm q.2)) :=
    Nat.Partrec.Code.primrec_evaln.to_comp.comp
      ((hs.to_comp.pair he.to_comp).pair (computable_binaryWordEquiv_symm.comp hσ))
  have hbind : Computable (fun q : Q ↦
      ((Denumerable.ofNat Nat.Partrec.Code q.1.1).evaln q.1.2
        (binaryWordEquiv.symm q.2)).bind (Encodable.decode : ℕ → Option Bool)) :=
    Computable.option_bind heval (Primrec.decode.to_comp.comp Computable.snd).to₂
  refine (Computable.cond hcond hbind (Computable.const (none : Option Bool))).of_eq fun q ↦ ?_
  dsimp only [partBoolApprox]
  by_cases h : q.2.length < q.1.2 <;> simp [h]

/-- Partial recursive Boolean function computed by Kleene code `e_p` on `List Bool`. -/
def partBoolCode (e_p : ℕ) (σ : List Bool) : Part Bool :=
  ((Denumerable.ofNat Nat.Partrec.Code e_p).eval (binaryWordEquiv.symm σ)).bind
    fun k ↦ Part.ofOption (Encodable.decode k)

/-- Definitional unfolding of `partBoolCode`. -/
lemma partBoolCode_def (e_p : ℕ) (σ : List Bool) :
    partBoolCode e_p σ =
      ((Denumerable.ofNat Nat.Partrec.Code e_p).eval (binaryWordEquiv.symm σ)).bind
        fun k ↦ Part.ofOption (Encodable.decode k) := by rfl

/-- `partBoolCode e_p` is partial recursive. -/
theorem partBoolCode_partrec (e_p : ℕ) : Partrec (partBoolCode e_p) := by
  have he : Partrec (fun σ : List Bool ↦
      (Denumerable.ofNat Nat.Partrec.Code e_p).eval (binaryWordEquiv.symm σ)) :=
    (Nat.Partrec.Code.eval_part.comp (Computable.const _) computable_binaryWordEquiv_symm)
  have hdec : Partrec₂ (fun (_ : List Bool) (k : ℕ) ↦
      Part.ofOption (Encodable.decode k : Option Bool)) :=
    (Computable.ofOption (Primrec.decode.to_comp.comp Computable.snd)).to₂
  exact Partrec.bind he hdec

/-- If `b ∈ partBoolCode e_p σ`, then `partBoolApprox e_p s σ = some b` for all large `s`. -/
theorem eventually_partBoolApprox_eq_some_of_mem {e_p : ℕ} {σ : List Bool} {b : Bool}
    (hb : b ∈ partBoolCode e_p σ) :
    ∀ᶠ s in Filter.atTop, partBoolApprox e_p s σ = some b := by
  obtain ⟨k, hk, hdec⟩ := Part.mem_bind_iff.mp hb
  have hdec' : (Encodable.decode k : Option Bool) = some b := by
    simpa [Part.mem_ofOption] using hdec
  obtain ⟨s₀, hs₀⟩ := Nat.Partrec.Code.evaln_complete.mp hk
  refine Filter.eventually_atTop.mpr ⟨max s₀ (σ.length + 1), fun s hs ↦ ?_⟩
  have hlen : σ.length < s := by omega
  have hs0 : s₀ ≤ s := by omega
  have hks : k ∈ (Denumerable.ofNat Nat.Partrec.Code e_p).evaln s (binaryWordEquiv.symm σ) :=
    Nat.Partrec.Code.evaln_mono hs0 hs₀
  simp [partBoolApprox_def, hlen, Option.mem_def.mp hks, hdec']

/-- Outside the domain of `partBoolCode e_p`, `partBoolApprox e_p s σ` is identically `none`. -/
theorem partBoolApprox_eq_none_of_not_dom {e_p : ℕ} {σ : List Bool}
    (hnd : ¬ (partBoolCode e_p σ).Dom) (s : ℕ) :
    partBoolApprox e_p s σ = none := by
  rw [partBoolApprox_def]
  split_ifs with hlen
  · by_contra hne
    obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp hne
    obtain ⟨k, hk, hdec⟩ := Option.bind_eq_some_iff.mp hb
    have hdom : (partBoolCode e_p σ).Dom := Part.dom_iff_mem.mpr ⟨b, Part.mem_bind_iff.mpr
      ⟨k, Nat.Partrec.Code.evaln_sound hk, by simp [hdec]⟩⟩
    exact hnd hdom
  · rfl

/-! ### 3. Constructive rational stage approximation `kasterStageRat` -/

private def kasterCand (e_p s : ℕ) (prev : List Bool → ℚ) (σ : List Bool) : ℚ :=
  optEnvelope (partBoolApprox e_p (s + 1))
    (fun ρ ↦ max (prev ρ)
      (if ρ = (stageBetPair s.unpair.2).1 then (stageBetPair s.unpair.2).2 else 0))
    (s + 1) σ

private def kasterAcceptCond (e_d e_p s : ℕ) (prev : List Bool → ℚ) : Prop :=
  (stageBetPair s.unpair.2).1.length ≤ s + 1 ∧
    kasterCand e_p s prev [] ≤ 1 ∧
    ((wordsUpTo (s + 1)).all fun τ ↦
      decide (kasterCand e_p s prev τ ≤ superEnvelope (trimmedBetList e_d s) τ)) = true

private instance instDecidableKasterAcceptCond (e_d e_p s : ℕ) (prev : List Bool → ℚ) :
    Decidable (kasterAcceptCond e_d e_p s prev) :=
  inferInstanceAs (Decidable ((stageBetPair s.unpair.2).1.length ≤ s + 1 ∧
    kasterCand e_p s prev [] ≤ 1 ∧
    ((wordsUpTo (s + 1)).all fun τ ↦
      decide (kasterCand e_p s prev τ ≤ superEnvelope (trimmedBetList e_d s) τ)) = true))

/-- Stage-`s` constructive rational approximation of the `(e_d, e_p)`-kastergale: uses bottom-up
envelope horizon `s + 1` with acceptance guard `τ.length ≤ s + 1`, `E [] ≤ 1`, and pointwise
domination by `superEnvelope (trimmedBetList e_d s)` on `wordsUpTo (s + 1)`. -/
def kasterStageRat (e_d e_p : ℕ) : ℕ → List Bool → ℚ
  | 0, _ => 0
  | s + 1, σ =>
    let prev := kasterStageRat e_d e_p s
    if kasterAcceptCond e_d e_p s prev then kasterCand e_p s prev σ else prev σ

/-- Base case of `kasterStageRat` at stage `0`. -/
@[simp, grind =]
lemma kasterStageRat_zero (e_d e_p : ℕ) (σ : List Bool) :
    kasterStageRat e_d e_p 0 σ = 0 := by rfl

/-- Recursive stage update of `kasterStageRat`. -/
lemma kasterStageRat_succ (e_d e_p s : ℕ) (σ : List Bool) :
    kasterStageRat e_d e_p (s + 1) σ =
      let prev := kasterStageRat e_d e_p s
      let p' := partBoolApprox e_p (s + 1)
      let tq := stageBetPair s.unpair.2
      let cand := optEnvelope p' (fun ρ ↦ max (prev ρ) (if ρ = tq.1 then tq.2 else 0)) (s + 1)
      if tq.1.length ≤ s + 1 ∧ cand [] ≤ 1 ∧
          ((wordsUpTo (s + 1)).all fun τ ↦
            decide (cand τ ≤ superEnvelope (trimmedBetList e_d s) τ)) = true then
        cand σ
      else prev σ := by
  dsimp only [kasterStageRat, kasterAcceptCond, kasterCand]
  rfl

private lemma kasterStageRat_succ_eq (e_d e_p s : ℕ) (σ : List Bool) :
    kasterStageRat e_d e_p (s + 1) σ =
      if kasterAcceptCond e_d e_p s (kasterStageRat e_d e_p s) then
        kasterCand e_p s (kasterStageRat e_d e_p s) σ
      else kasterStageRat e_d e_p s σ := by rfl

/-- Every value `kasterStageRat e_d e_p s σ` is nonnegative. -/
theorem kasterStageRat_nonneg (e_d e_p s : ℕ) (σ : List Bool) :
    0 ≤ kasterStageRat e_d e_p s σ := by
  induction s generalizing σ with
  | zero => simp
  | succ s ih =>
    rw [kasterStageRat_succ_eq]
    split_ifs
    · exact optEnvelope_nonneg _ _ _ _
    · exact ih σ

/-- `kasterStageRat e_d e_p s σ` vanishes strictly beyond length `s`. -/
theorem kasterStageRat_eq_zero_of_lt (e_d e_p : ℕ) :
    ∀ (s : ℕ) {σ : List Bool}, s < σ.length → kasterStageRat e_d e_p s σ = 0
  | 0, _, _ => rfl
  | s + 1, σ, h => by
    rw [kasterStageRat_succ_eq]
    split_ifs
    · exact optEnvelope_of_lt _ _ h
    · exact kasterStageRat_eq_zero_of_lt e_d e_p s (Nat.lt_of_succ_lt h)

/-- Every stage `kasterStageRat e_d e_p s` is a tree supermartingale. -/
theorem isSupermartingale_kasterStageRat (e_d e_p s : ℕ) :
    IsSupermartingale (fun σ ↦ (kasterStageRat e_d e_p s σ : ℝ)) := by
  induction s with
  | zero =>
    simp [kasterStageRat_zero]
  | succ s ih =>
    by_cases hc : kasterAcceptCond e_d e_p s (kasterStageRat e_d e_p s)
    · have heq : (fun σ ↦ (kasterStageRat e_d e_p (s + 1) σ : ℝ)) =
          fun σ ↦ (kasterCand e_p s (kasterStageRat e_d e_p s) σ : ℝ) :=
        funext fun σ ↦ by simp only [kasterStageRat_succ_eq, hc, ↓reduceIte]
      rw [heq]
      exact isSupermartingale_optEnvelope _ _ _
    · have heq : (fun σ ↦ (kasterStageRat e_d e_p (s + 1) σ : ℝ)) =
          fun σ ↦ (kasterStageRat e_d e_p s σ : ℝ) :=
        funext fun σ ↦ by simp only [kasterStageRat_succ_eq, hc, ↓reduceIte]
      rw [heq]
      exact ih

/-- Every stage `kasterStageRat e_d e_p s` is `IsOptSided (partBoolApprox e_p s)`. -/
theorem isOptSided_partBoolApprox_kasterStageRat (e_d e_p s : ℕ) :
    IsOptSided (partBoolApprox e_p s) (fun σ ↦ (kasterStageRat e_d e_p s σ : ℝ)) := by
  induction s with
  | zero =>
    rw [isOptSided_iff]; intro σ; simp
  | succ s ih =>
    by_cases hc : kasterAcceptCond e_d e_p s (kasterStageRat e_d e_p s)
    · have heq : (fun σ ↦ (kasterStageRat e_d e_p (s + 1) σ : ℝ)) =
          fun σ ↦ (kasterCand e_p s (kasterStageRat e_d e_p s) σ : ℝ) :=
        funext fun σ ↦ by simp only [kasterStageRat_succ_eq, hc, ↓reduceIte]
      rw [heq]
      exact isOptSided_optEnvelope _ _ _
    · have heq : (fun σ ↦ (kasterStageRat e_d e_p (s + 1) σ : ℝ)) =
          fun σ ↦ (kasterStageRat e_d e_p s σ : ℝ) :=
        funext fun σ ↦ by simp only [kasterStageRat_succ_eq, hc, ↓reduceIte]
      rw [heq]
      exact ih.of_optExtends (optExtends_partBoolApprox_succ e_p s)

/-- Unconditional monotonicity of `kasterStageRat e_d e_p` in stage `s`. -/
theorem monotone_kasterStageRat (e_d e_p : ℕ) (σ : List Bool) :
    Monotone (fun s : ℕ ↦ kasterStageRat e_d e_p s σ) := by
  refine monotone_nat_of_le_succ fun s ↦ ?_
  rw [kasterStageRat_succ_eq]
  split_ifs with hc
  · dsimp only [kasterCand]
    refine (le_max_left _ _).trans (le_optEnvelope (fun ρ hρ ↦ ?_) σ)
    have hprev : kasterStageRat e_d e_p s ρ = 0 :=
      kasterStageRat_eq_zero_of_lt e_d e_p s (Nat.lt_of_succ_lt hρ)
    have hne : ρ ≠ (stageBetPair s.unpair.2).1 := fun heq ↦ by
      have := hc.1; rw [← heq] at this; omega
    simp [hprev, hne]
  · exact le_rfl

/-- At every stage `s`, `kasterStageRat e_d e_p s [] ≤ 1`. -/
theorem kasterStageRat_nil_le_one (e_d e_p s : ℕ) : kasterStageRat e_d e_p s [] ≤ 1 := by
  induction s with
  | zero => simp
  | succ s ih => rw [kasterStageRat_succ_eq]; split_ifs with hc; exacts [hc.2.1, ih]

/-- At every stage `s`, `kasterStageRat e_d e_p s` is dominated by
`superEnvelope (trimmedBetList e_d s)`. -/
theorem kasterStageRat_le_superEnvelope (e_d e_p : ℕ) :
    ∀ (s : ℕ) (σ : List Bool), kasterStageRat e_d e_p s σ ≤ superEnvelope (trimmedBetList e_d s) σ
  | 0, σ => by simp
  | s + 1, σ => by
    rw [kasterStageRat_succ_eq]
    split_ifs with hc
    · by_cases hlen : σ.length ≤ s + 1
      · have hmem : kasterCand e_p s (kasterStageRat e_d e_p s) σ ≤
            superEnvelope (trimmedBetList e_d s) σ :=
          decide_eq_true_eq.mp ((List.all_eq_true.mp hc.2.2) σ (mem_wordsUpTo_iff.mpr hlen))
        exact hmem.trans (monotone_superEnvelope_trimmedBetList e_d σ (Nat.le_succ s))
      · dsimp only [kasterCand]
        rw [optEnvelope_of_lt _ _ (not_le.mp hlen)]
        exact superEnvelope_nonneg _ _
    · exact (kasterStageRat_le_superEnvelope e_d e_p s σ).trans
        (monotone_superEnvelope_trimmedBetList e_d σ (Nat.le_succ s))

/-- Pathwise exponential upper bound `(kasterStageRat e_d e_p s σ : ℝ) ≤ 2 ^ σ.length`. -/
theorem kasterStageRat_le_two_pow (e_d e_p s : ℕ) (σ : List Bool) :
    (kasterStageRat e_d e_p s σ : ℝ) ≤ (2 : ℝ) ^ σ.length := by
  refine ((isSupermartingale_kasterStageRat e_d e_p s).le_two_pow_mul_nil σ).trans ?_
  have hnil : (kasterStageRat e_d e_p s [] : ℝ) ≤ 1 := by
    exact_mod_cast kasterStageRat_nil_le_one e_d e_p s
  simpa using mul_le_mul_of_nonneg_left hnil (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ σ.length)

/-! ### 4. Uniform computability of `kasterStageRat` via factored row helpers -/

private def kasterStepCand (e_p s : ℕ) (prev : List ℚ) (σ : List Bool) : ℚ :=
  kasterCand e_p s (fun ρ ↦ prev.getD (binaryWordEquiv.symm ρ) 0) σ

private lemma computable_kasterStepCand :
    Computable (fun q : (ℕ × ℕ × List ℚ) × List Bool ↦
      kasterStepCand q.1.1 q.1.2.1 q.1.2.2 q.2) := by
  let α := ℕ × ℕ × List ℚ
  have hp : Computable₂ (fun (a : α) (ρ : List Bool) ↦ partBoolApprox a.1 (a.2.1 + 1) ρ) :=
    Computable₂.mk <| (computable_partBoolApprox.comp
      ((Computable.fst.comp Computable.fst |>.pair
        (Primrec.succ.to_comp.comp
          (Computable.fst.comp (Computable.snd.comp Computable.fst)))).pair
        Computable.snd)).of_eq fun _ ↦ rfl
  have hprev : Computable (fun q : α × List Bool ↦ q.1.2.2.getD (binaryWordEquiv.symm q.2) 0) :=
    (Primrec.list_getD (0 : ℚ)).to_comp.comp
      (Computable.snd.comp (Computable.snd.comp Computable.fst))
      (computable_binaryWordEquiv_symm.comp Computable.snd)
  have htq : Computable (fun q : α × List Bool ↦ stageBetPair q.1.2.1.unpair.2) :=
    computable_stageBetPair.comp
      (Computable.snd.comp (Computable.unpair.comp
        (Computable.fst.comp (Computable.snd.comp Computable.fst))))
  have heq : Computable (fun q : α × List Bool ↦
      decide (q.2 = (stageBetPair q.1.2.1.unpair.2).1)) :=
    computable_eq_bool Computable.snd (Computable.fst.comp htq)
  have hbet : Computable (fun q : α × List Bool ↦
      cond (decide (q.2 = (stageBetPair q.1.2.1.unpair.2).1))
        (stageBetPair q.1.2.1.unpair.2).2 (0 : ℚ)) :=
    Computable.cond heq (Computable.snd.comp htq) (Computable.const (0 : ℚ))
  have ht : Computable₂ (fun (a : α) (ρ : List Bool) ↦
      max (a.2.2.getD (binaryWordEquiv.symm ρ) 0)
        (if ρ = (stageBetPair a.2.1.unpair.2).1 then (stageBetPair a.2.1.unpair.2).2 else 0)) :=
    Computable₂.mk <| (computable_ratMax.comp hprev hbet).of_eq fun q ↦ by
      by_cases h : q.2 = (stageBetPair q.1.2.1.unpair.2).1 <;> simp [h]
  have hN : Computable (fun q : α × List Bool ↦ q.1.2.1 + 1) :=
    Primrec.succ.to_comp.comp (Computable.fst.comp (Computable.snd.comp Computable.fst))
  exact ((computable_optEnvelope_param hp ht).comp
    ((Computable.fst.pair hN).pair Computable.snd)).of_eq fun _ ↦ rfl

private def kasterAccept (e_d e_p s : ℕ) (prev : List ℚ) : Bool :=
  decide ((stageBetPair s.unpair.2).1.length ≤ s + 1) &&
    decide (kasterStepCand e_p s prev [] ≤ 1) &&
    (wordsUpTo (s + 1)).all (fun τ ↦
      decide (kasterStepCand e_p s prev τ ≤ superEnvelope (trimmedBetList e_d s) τ))

private def kasterNextRow (e_p B s : ℕ) (prev : List ℚ) : List ℚ :=
  (List.range B).map (fun i ↦ kasterStepCand e_p s prev (binaryWordEquiv i))

private def kasterStepRow (e_d e_p B s : ℕ) (prev : List ℚ) : List ℚ :=
  if kasterAccept e_d e_p s prev then kasterNextRow e_p B s prev else prev

private lemma computable_kasterAccept :
    Computable (fun q : (ℕ × ℕ) × (ℕ × List ℚ) ↦
      kasterAccept q.1.1 q.1.2 q.2.1 q.2.2) := by
  let Q := (ℕ × ℕ) × (ℕ × List ℚ)
  have he_d : Computable (fun q : Q ↦ q.1.1) := Computable.fst.comp Computable.fst
  have he_p : Computable (fun q : Q ↦ q.1.2) := Computable.snd.comp Computable.fst
  have hs : Computable (fun q : Q ↦ q.2.1) := Computable.fst.comp Computable.snd
  have hprev : Computable (fun q : Q ↦ q.2.2) := Computable.snd.comp Computable.snd
  have htq : Computable (fun q : Q ↦ stageBetPair q.2.1.unpair.2) :=
    computable_stageBetPair.comp (Computable.snd.comp (Computable.unpair.comp hs))
  have hlenOk : Computable (fun q : Q ↦
      decide ((stageBetPair q.2.1.unpair.2).1.length ≤ q.2.1 + 1)) :=
    Primrec.nat_le.decide.to_comp.comp
      (Computable.list_length.comp (Computable.fst.comp htq)) (Primrec.succ.to_comp.comp hs)
  have hnil0 := computable_ratLeDecide.comp
    ((computable_kasterStepCand.comp
      ((he_p.pair (hs.pair hprev)).pair (Computable.const []))).pair
      (Computable.const (1 : ℚ)))
  have hnilOk : Computable (fun q : Q ↦
      decide (kasterStepCand q.1.2 q.2.1 q.2.2 [] ≤ 1)) :=
    hnil0.of_eq fun _ ↦ rfl
  have hwords : Computable (fun q : Q ↦ wordsUpTo (q.2.1 + 1)) :=
    primrec_wordsUpTo.to_comp.comp (Primrec.succ.to_comp.comp hs)
  have hwordPred : Computable (fun p : Q × List Bool ↦
      decide (kasterStepCand p.1.1.2 p.1.2.1 p.1.2.2 p.2 ≤
        superEnvelope (trimmedBetList p.1.1.1 p.1.2.1) p.2)) := by
    have hL0 := computable_kasterStepCand.comp
      (((he_p.comp Computable.fst).pair
        ((hs.comp Computable.fst).pair (hprev.comp Computable.fst))).pair Computable.snd)
    have hL' : Computable (fun p : Q × List Bool ↦
        kasterStepCand p.1.1.2 p.1.2.1 p.1.2.2 p.2) :=
      hL0.of_eq fun _ ↦ rfl
    have hR0 := computable_superEnvelope_trimmedBetList.comp
      (((he_d.comp Computable.fst).pair (hs.comp Computable.fst)).pair Computable.snd)
    have hR' : Computable (fun p : Q × List Bool ↦
        superEnvelope (trimmedBetList p.1.1.1 p.1.2.1) p.2) :=
      hR0.of_eq fun _ ↦ rfl
    exact (computable_ratLeDecide.comp (hL'.pair hR')).of_eq fun _ ↦ rfl
  have hall0 := computable_list_all hwords hwordPred
  have hallOk : Computable (fun q : Q ↦
      (wordsUpTo (q.2.1 + 1)).all fun τ ↦
        decide (kasterStepCand q.1.2 q.2.1 q.2.2 τ ≤
          superEnvelope (trimmedBetList q.1.1 q.2.1) τ)) :=
    hall0.of_eq fun _ ↦ rfl
  exact (Primrec.and.to_comp.comp (Primrec.and.to_comp.comp hlenOk hnilOk) hallOk).of_eq
    fun _ ↦ rfl

private lemma computable_kasterNextRow :
    Computable (fun q : ((ℕ × ℕ) × ℕ) × (ℕ × List ℚ) ↦
      kasterNextRow q.1.1.2 q.1.2 q.2.1 q.2.2) := by
  let Q := ((ℕ × ℕ) × ℕ) × (ℕ × List ℚ)
  have hB : Computable (fun q : Q ↦ q.1.2) := Computable.snd.comp Computable.fst
  have he_p : Computable (fun q : Q ↦ q.1.1.2) :=
    Computable.snd.comp (Computable.fst.comp Computable.fst)
  have hs : Computable (fun q : Q ↦ q.2.1) := Computable.fst.comp Computable.snd
  have hprev : Computable (fun q : Q ↦ q.2.2) := Computable.snd.comp Computable.snd
  have hitem0 := computable_kasterStepCand.comp
    (((he_p.comp Computable.fst).pair
      ((hs.comp Computable.fst).pair (hprev.comp Computable.fst))).pair
      (computable_binaryWordEquiv.comp Computable.snd))
  have hitem : Computable₂ (fun (q : Q) (i : ℕ) ↦
      kasterStepCand q.1.1.2 q.2.1 q.2.2 (binaryWordEquiv i)) :=
    Computable₂.mk <| hitem0.of_eq fun _ ↦ rfl
  exact (computable_map_listRange hB hitem).of_eq fun _ ↦ rfl

private lemma computable_kasterStepRow :
    Computable₂ (fun (a : (ℕ × ℕ) × ℕ) (b : ℕ × List ℚ) ↦
      kasterStepRow a.1.1 a.1.2 a.2 b.1 b.2) := by
  let Q := ((ℕ × ℕ) × ℕ) × (ℕ × List ℚ)
  have harg : Computable (fun q : Q ↦ (q.1.1, q.2)) :=
    (Computable.fst.comp Computable.fst).pair Computable.snd
  have hacc : Computable (fun q : Q ↦ kasterAccept q.1.1.1 q.1.1.2 q.2.1 q.2.2) :=
    (computable_kasterAccept.comp harg).of_eq fun _ ↦ rfl
  have hprev : Computable (fun q : Q ↦ q.2.2) := Computable.snd.comp Computable.snd
  refine Computable₂.mk <| (Computable.cond hacc computable_kasterNextRow hprev).of_eq fun q ↦ ?_
  dsimp only [kasterStepRow]
  cases kasterAccept q.1.1.1 q.1.1.2 q.2.1 q.2.2 <;> rfl

private def kasterTable (e_d e_p B : ℕ) : ℕ → List ℚ
  | 0 => List.replicate B 0
  | s + 1 => kasterStepRow e_d e_p B s (kasterTable e_d e_p B s)

private lemma getD_kasterTable (e_d e_p S : ℕ) :
    ∀ (s : ℕ), s ≤ S → ∀ (σ : List Bool),
      (kasterTable e_d e_p (2 ^ (S + 2)) s).getD (binaryWordEquiv.symm σ) 0 =
        kasterStageRat e_d e_p s σ
  | 0, _, σ => by
    rw [kasterStageRat_zero, kasterTable, List.getD_eq_getElem?_getD]
    by_cases h : binaryWordEquiv.symm σ < 2 ^ (S + 2)
    · simp [h]
    · rw [List.getElem?_eq_none_iff.mpr (by simp; omega)]; rfl
  | s + 1, hsS, σ => by
    have ih := getD_kasterTable e_d e_p S s (Nat.le_of_succ_le hsS)
    have hcand_fn : ∀ τ : List Bool,
        kasterStepCand e_p s (kasterTable e_d e_p (2 ^ (S + 2)) s) τ =
          kasterCand e_p s (kasterStageRat e_d e_p s) τ := by
      intro τ; rw [kasterStepCand, kasterCand, kasterCand]; congr 1; funext ρ; rw [ih ρ]
    rw [kasterTable, kasterStepRow, kasterStageRat_succ_eq]
    have hacc_iff : kasterAccept e_d e_p s (kasterTable e_d e_p (2 ^ (S + 2)) s) = true ↔
        kasterAcceptCond e_d e_p s (kasterStageRat e_d e_p s) := by
      simp only [kasterAccept, kasterAcceptCond, Bool.and_eq_true, decide_eq_true_eq, hcand_fn,
        and_assoc]
    by_cases hacc : kasterAccept e_d e_p s (kasterTable e_d e_p (2 ^ (S + 2)) s) = true
    · have hc := hacc_iff.mp hacc
      simp only [hacc, ↓reduceIte, hc, kasterNextRow]
      by_cases hlen : σ.length ≤ s + 1
      · have hltB : binaryWordEquiv.symm σ < 2 ^ (S + 2) := by
          have h1 := symm_binaryWordEquiv_succ_lt σ
          have h2 : 2 ^ (σ.length + 1) ≤ 2 ^ (S + 2) :=
            Nat.pow_le_pow_right (by omega) (by omega)
          omega
        simp [List.getD_eq_getElem?_getD, hltB, hcand_fn]
      · have hgt : s + 1 < σ.length := not_le.mp hlen
        dsimp only [kasterCand]
        rw [optEnvelope_of_lt _ _ hgt, List.getD_eq_getElem?_getD]
        by_cases hltB : binaryWordEquiv.symm σ < 2 ^ (S + 2)
        · simp [hltB, hcand_fn, kasterCand, optEnvelope_of_lt _ _ hgt]
        · rw [List.getElem?_eq_none_iff.mpr (by simp; omega)]; rfl
    · have hnc : ¬ kasterAcceptCond e_d e_p s (kasterStageRat e_d e_p s) :=
        mt hacc_iff.mpr hacc
      have hfalse : kasterAccept e_d e_p s (kasterTable e_d e_p (2 ^ (S + 2)) s) = false :=
        Bool.eq_false_iff.mpr hacc
      simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
      rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hnc h)]
      exact ih σ

private lemma computable_kasterTable :
    Computable (fun q : ((ℕ × ℕ) × ℕ) × ℕ ↦
      kasterTable q.1.1.1 q.1.1.2 q.1.2 q.2) := by
  have hinit : Computable (fun q : ((ℕ × ℕ) × ℕ) × ℕ ↦ List.replicate q.1.2 (0 : ℚ)) :=
    (computable_map_listRange (Computable.snd.comp Computable.fst)
      (Computable.const (0 : ℚ)).to₂).of_eq fun q ↦ by simp [List.map_const']
  have hstep : Computable₂ (fun (q : ((ℕ × ℕ) × ℕ) × ℕ) (b : ℕ × List ℚ) ↦
      kasterStepRow q.1.1.1 q.1.1.2 q.1.2 b.1 b.2) :=
    Computable₂.mk <| (computable_kasterStepRow.comp
      (Computable.fst.comp Computable.fst) Computable.snd).of_eq fun _ ↦ rfl
  have hrec := Computable.nat_rec
    (Computable.snd : Computable fun q : ((ℕ × ℕ) × ℕ) × ℕ ↦ q.2) hinit hstep
  refine hrec.of_eq fun p ↦ ?_
  rcases p with ⟨⟨⟨e_d, e_p⟩, B⟩, s⟩
  dsimp only
  induction s with
  | zero => rfl
  | succ s ih => dsimp only [kasterTable]; rw [ih]

/-- Uniform computability of `kasterStageRat` in `((e_d, e_p), s, σ)`. -/
theorem computable_kasterStageRat :
    Computable (fun p : (ℕ × ℕ) × ℕ × List Bool ↦ kasterStageRat p.1.1 p.1.2 p.2.1 p.2.2) := by
  let P := (ℕ × ℕ) × ℕ × List Bool
  have hBval : Computable (fun p : P ↦ 2 ^ (p.2.1 + 2)) :=
    (Primrec.nat_pow.comp (Primrec.const 2)
      (Primrec.succ.comp (Primrec.succ.comp (Primrec.fst.comp Primrec.snd)))).to_comp
  have hget0 := (Primrec.list_getD (0 : ℚ)).to_comp.comp
    (computable_kasterTable.comp
      ((Computable.fst.pair hBval).pair (Computable.fst.comp Computable.snd)))
    (computable_binaryWordEquiv_symm.comp (Computable.snd.comp Computable.snd))
  exact hget0.of_eq fun p ↦ getD_kasterTable p.1.1 p.1.2 p.2.1 p.2.1 le_rfl p.2.2

/-! ### 5. Universal kastergale enumeration `enumCEKastergale` -/

private lemma bddAbove_range_kasterStageRat (e_d e_p : ℕ) (σ : List Bool) :
    BddAbove (Set.range fun s : ℕ ↦ (kasterStageRat e_d e_p s σ : ℝ)) :=
  ⟨(2 : ℝ) ^ σ.length, by rintro _ ⟨s, rfl⟩; exact kasterStageRat_le_two_pow e_d e_p s σ⟩

/-- Universal enumeration of kastergales (`enumCEKastergale e_d e_p`). -/
noncomputable def enumCEKastergale (e_d e_p : ℕ) (σ : List Bool) : ℝ :=
  ⨆ s : ℕ, (kasterStageRat e_d e_p s σ : ℝ)

/-- Definitional unfolding of `enumCEKastergale`. -/
lemma enumCEKastergale_def (e_d e_p : ℕ) (σ : List Bool) :
    enumCEKastergale e_d e_p σ = ⨆ s : ℕ, (kasterStageRat e_d e_p s σ : ℝ) := by rfl

/-- Stage bound `(kasterStageRat e_d e_p s σ : ℝ) ≤ enumCEKastergale e_d e_p σ`. -/
lemma le_enumCEKastergale (e_d e_p s : ℕ) (σ : List Bool) :
    (kasterStageRat e_d e_p s σ : ℝ) ≤ enumCEKastergale e_d e_p σ :=
  le_ciSup (bddAbove_range_kasterStageRat e_d e_p σ) s

/-- Every value `enumCEKastergale e_d e_p σ` is nonnegative. -/
theorem enumCEKastergale_nonneg (e_d e_p : ℕ) (σ : List Bool) :
    0 ≤ enumCEKastergale e_d e_p σ := by
  simpa [kasterStageRat_zero] using le_enumCEKastergale e_d e_p 0 σ

/-- Root bound `enumCEKastergale e_d e_p [] ≤ 1`. -/
theorem enumCEKastergale_nil_le_one (e_d e_p : ℕ) : enumCEKastergale e_d e_p [] ≤ 1 :=
  ciSup_le fun s ↦ by exact_mod_cast kasterStageRat_nil_le_one e_d e_p s

/-- `(kasterStageRat e_d e_p s σ : ℝ)` converges to `enumCEKastergale e_d e_p σ`. -/
theorem tendsto_kasterStageRat (e_d e_p : ℕ) (σ : List Bool) :
    Filter.Tendsto (fun s : ℕ ↦ (kasterStageRat e_d e_p s σ : ℝ))
      Filter.atTop (nhds (enumCEKastergale e_d e_p σ)) :=
  tendsto_atTop_ciSup
    (fun _ _ hle ↦ Rat.cast_le.mpr (monotone_kasterStageRat e_d e_p σ hle))
    (bddAbove_range_kasterStageRat e_d e_p σ)

/-- Every `enumCEKastergale e_d e_p` is a tree supermartingale. -/
theorem isSupermartingale_enumCEKastergale (e_d e_p : ℕ) :
    IsSupermartingale (enumCEKastergale e_d e_p) :=
  isSupermartingale_iff.mpr ⟨enumCEKastergale_nonneg e_d e_p, fun σ ↦
    le_of_tendsto_of_tendsto
      ((tendsto_kasterStageRat e_d e_p (σ ++ [false])).add
        (tendsto_kasterStageRat e_d e_p (σ ++ [true])))
      ((tendsto_kasterStageRat e_d e_p σ).const_mul 2)
      (Filter.Eventually.of_forall fun s ↦
        (isSupermartingale_kasterStageRat e_d e_p s).step_le σ)⟩

/-- Every `enumCEKastergale e_d e_p` is left-c.e. -/
theorem isLeftCE_enumCEKastergale (e_d e_p : ℕ) : IsLeftCE (enumCEKastergale e_d e_p) := by
  let g : ℕ → List Bool → ℚ := kasterStageRat e_d e_p
  have hg : Computable₂ g := Computable₂.mk <| (computable_kasterStageRat.comp
    ((Computable.const (e_d, e_p)).pair Computable.id)).of_eq fun _ ↦ rfl
  exact isLeftCE_of_tendsto_computable_rat g hg
    (monotone_kasterStageRat e_d e_p) (tendsto_kasterStageRat e_d e_p)

/-- Every `enumCEKastergale e_d e_p` is a left-c.e. supermartingale. -/
theorem isCESupermartingale_enumCEKastergale (e_d e_p : ℕ) :
    IsCESupermartingale (enumCEKastergale e_d e_p) :=
  isCESupermartingale_iff.mpr ⟨isSupermartingale_enumCEKastergale e_d e_p,
    isLeftCE_enumCEKastergale e_d e_p⟩

/-- Every `enumCEKastergale e_d e_p` is `IsPSided (partBoolCode e_p)`. -/
theorem isPSided_partBoolCode_enumCEKastergale (e_d e_p : ℕ) :
    IsPSided (partBoolCode e_p) (enumCEKastergale e_d e_p) := by
  rw [isPSided_iff]
  intro σ
  refine ⟨fun b hb ↦ ?_, fun hnd ↦ ?_⟩
  · exact le_of_tendsto_of_tendsto
      (tendsto_kasterStageRat e_d e_p (σ ++ [!b]))
      (tendsto_kasterStageRat e_d e_p (σ ++ [b]))
      ((eventually_partBoolApprox_eq_some_of_mem hb).mono fun s hps ↦ by
        have hs := isOptSided_iff.mp (isOptSided_partBoolApprox_kasterStageRat e_d e_p s) σ
        simpa [hps] using hs)
  · exact tendsto_nhds_unique (tendsto_kasterStageRat e_d e_p (σ ++ [false]))
      ((tendsto_kasterStageRat e_d e_p (σ ++ [true])).congr fun s ↦ by
        have hs := isOptSided_iff.mp (isOptSided_partBoolApprox_kasterStageRat e_d e_p s) σ
        simp only [partBoolApprox_eq_none_of_not_dom hnd s] at hs; exact hs.symm)

/-- Every `enumCEKastergale e_d e_p` is partially-computably-sided (by `partBoolCode e_p`). -/
theorem isPartiallyComputablySided_enumCEKastergale (e_d e_p : ℕ) :
    IsPartiallyComputablySided (enumCEKastergale e_d e_p) :=
  isPartiallyComputablySided_iff.mpr
    ⟨partBoolCode e_p, partBoolCode_partrec e_p, isPSided_partBoolCode_enumCEKastergale e_d e_p⟩

/-- Every `enumCEKastergale e_d e_p` is a kastergale. -/
theorem isKastergale_enumCEKastergale (e_d e_p : ℕ) :
    IsKastergale (enumCEKastergale e_d e_p) :=
  isKastergale_iff.mpr
    ⟨isCESupermartingale_enumCEKastergale e_d e_p,
      isPartiallyComputablySided_enumCEKastergale e_d e_p⟩

end Papers.arxiv_2112_14416
