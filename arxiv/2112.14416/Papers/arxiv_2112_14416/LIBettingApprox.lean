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

/-!
# Periodic `(l, i)`-Betting Envelopes and Universal Enumeration

Constructive bottom-up dynamic-programming envelopes and universal enumeration for periodic
`(l, i)`-betting left-c.e. supermartingales (muchgales):

1. **Horizon envelopes (`liBettingEnvelopeAux`, `liBettingEnvelope`)**: rational
   dynamic-programming envelope enforcing non-increasing capital at depths
   `σ.length ≡ i [MOD l]`, nonnegativity, supermartingale property, `IsLIBetting l i`, pointwise
   minimality below any dominating `(l, i)`-betting supermartingale, and uniform computability.
2. **Table envelopes (`liSuperEnvelope`)**: least rational `(l, i)`-betting supermartingale
   envelope above a finite bet table `xs`, with monotonicity under list inclusion and uniform
   computability.
3. **Universal enumeration (`trimmedLIBettingList`, `liStageRat`, `enumCELIBetting`)**:
   Kleene-trimmed rational stage approximations and universal left-c.e. enumeration
   `exists_enumCELIBetting_eq_of_nil_le_one` of all `(l, i)`-betting left-c.e. supermartingales
   with root at most `1`.

## Main declarations

- `Papers.arxiv_2112_14416.liBettingEnvelopeAux`,
  `Papers.arxiv_2112_14416.liBettingEnvelope`,
  `Papers.arxiv_2112_14416.liSuperEnvelope`,
  `Papers.arxiv_2112_14416.trimmedLIBettingList`,
  `Papers.arxiv_2112_14416.liStageRat`,
  `Papers.arxiv_2112_14416.enumCELIBetting`,
  `Papers.arxiv_2112_14416.isMuchgale_enumCELIBetting`,
  `Papers.arxiv_2112_14416.exists_enumCELIBetting_eq_of_nil_le_one`.

## Source correspondence

Corresponds to `arXiv:2112.14416`:
- `sidedcombine-main2.tex`: Definition `\label{singdefmuchgale}` (periodic `(l, i)`-betting
  left-c.e. supermartingales / muchgales).
- `generalizebetting3combine.tex`: Example 4.1 (`lines 25–30`, `(l, i)`-betting strategies and
  stage approximations).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2112_14416

open Computability
open scoped Topology

/-! ### 1. Horizon envelopes for `(l, i)`-betting strategies -/

/-- `r`-step bottom-up rational dynamic-programming operator for `(l, i)`-betting strategies:
at depths congruent to `i` modulo `l`, capital cannot increase on either child. -/
def liBettingEnvelopeAux (l i : ℕ) (t : List Bool → ℚ) : ℕ → List Bool → ℚ
  | 0, σ => max (t σ) 0
  | r + 1, σ =>
    let c0 := liBettingEnvelopeAux l i t r (σ ++ [false])
    let c1 := liBettingEnvelopeAux l i t r (σ ++ [true])
    if σ.length % l = i % l then max (t σ) (max c0 c1) else max (t σ) ((c0 + c1) / 2)

/-- Base case of `liBettingEnvelopeAux` at depth `0`. -/
@[simp, grind =]
lemma liBettingEnvelopeAux_zero (l i : ℕ) (t : List Bool → ℚ) (σ : List Bool) :
    liBettingEnvelopeAux l i t 0 σ = max (t σ) 0 := by rfl

/-- Recursive step of `liBettingEnvelopeAux` at depth `r + 1`. -/
@[simp, grind =]
lemma liBettingEnvelopeAux_succ (l i : ℕ) (t : List Bool → ℚ) (r : ℕ) (σ : List Bool) :
    liBettingEnvelopeAux l i t (r + 1) σ =
      let c0 := liBettingEnvelopeAux l i t r (σ ++ [false])
      let c1 := liBettingEnvelopeAux l i t r (σ ++ [true])
      if σ.length % l = i % l then max (t σ) (max c0 c1) else max (t σ) ((c0 + c1) / 2) := by
  rfl

/-- Every value `liBettingEnvelopeAux l i t r σ` is nonnegative. -/
theorem liBettingEnvelopeAux_nonneg (l i : ℕ) (t : List Bool → ℚ) (r : ℕ) (σ : List Bool) :
    0 ≤ liBettingEnvelopeAux l i t r σ := by
  induction r generalizing σ with
  | zero => exact le_max_right (t σ) 0
  | succ r ih =>
    rw [liBettingEnvelopeAux_succ]
    split_ifs
    · exact ((ih _).trans (le_max_left _ _)).trans (le_max_right _ _)
    · exact (div_nonneg (add_nonneg (ih _) (ih _)) zero_le_two).trans (le_max_right _ _)

/-- Every iterate `liBettingEnvelopeAux l i t r σ` dominates `t σ`. -/
theorem le_liBettingEnvelopeAux (l i : ℕ) (t : List Bool → ℚ) (r : ℕ) (σ : List Bool) :
    t σ ≤ liBettingEnvelopeAux l i t r σ := by
  cases r with
  | zero => exact le_max_left _ _
  | succ r => rw [liBettingEnvelopeAux_succ]; split_ifs <;> exact le_max_left _ _

/-- Uniform computability of `liBettingEnvelopeAux` in `((a, l, i), r, σ)`. -/
theorem computable_liBettingEnvelopeAux_param {α : Type*} [Primcodable α]
    {t : α → List Bool → ℚ} (ht : Computable₂ t) :
    Computable (fun q : ((α × ℕ × ℕ) × ℕ) × List Bool ↦
      liBettingEnvelopeAux q.1.1.2.1 q.1.1.2.2 (t q.1.1.1) q.1.2 q.2) := by
  let β := α × ℕ × ℕ
  let S := β × List Bool × ℚ × ℚ × ℚ
  let stepFn (b : β) (τ : List Bool) (tv c0 c1 : ℚ) : ℚ :=
    if τ.length % b.2.1 = b.2.2 % b.2.1 then max tv (max c0 c1) else max tv ((c0 + c1) / 2)
  have hl : Primrec (fun q : S ↦ q.1.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hi : Primrec (fun q : S ↦ q.1.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have hlen : Primrec (fun q : S ↦ q.2.1.length) :=
    Primrec.list_length.comp (Primrec.fst.comp Primrec.snd)
  have hcond : Computable (fun q : S ↦ decide (q.2.1.length % q.1.2.1 = q.1.2.2 % q.1.2.1)) :=
    (Primrec.eq.decide.comp (Primrec.nat_mod.comp hlen hl) (Primrec.nat_mod.comp hi hl)).to_comp
  have htv : Computable (fun q : S ↦ q.2.2.1) :=
    Computable.fst.comp (Computable.snd.comp Computable.snd)
  have hcf : Computable (fun q : S ↦ q.2.2.2.1) :=
    Computable.fst.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))
  have hct : Computable (fun q : S ↦ q.2.2.2.2) :=
    Computable.snd.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))
  have hthen : Computable (fun q : S ↦ max q.2.2.1 (max q.2.2.2.1 q.2.2.2.2)) :=
    computable_ratMax.comp htv (computable_ratMax.comp hcf hct)
  have helse : Computable (fun q : S ↦ max q.2.2.1 ((q.2.2.2.1 + q.2.2.2.2) / 2)) :=
    computable_ratMax.comp htv
      (computable_rat_div.comp (computable_rat_add.comp hcf hct) (Computable.const (2 : ℚ)))
  have hstep : Computable (fun q : S ↦ stepFn q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) :=
    (Computable.cond hcond hthen helse).of_eq fun q ↦ by
      dsimp only [stepFn]; by_cases h : q.2.1.length % q.1.2.1 = q.1.2.2 % q.1.2.1 <;> simp [h]
  have ht' : Computable₂ (fun (b : β) (σ : List Bool) ↦ t b.1 σ) :=
    Computable₂.mk <| (ht.comp (Computable.fst.comp Computable.fst) Computable.snd).of_eq
      fun _ ↦ rfl
  refine (computable_genEnvelopeAux_prod hstep ht').of_eq fun q ↦ ?_
  rcases q with ⟨⟨⟨a, l, i⟩, r⟩, σ⟩
  dsimp only
  induction r generalizing σ with
  | zero => rw [genEnvelopeAux_zero, liBettingEnvelopeAux_zero]
  | succ r ih =>
    rw [genEnvelopeAux_succ, liBettingEnvelopeAux_succ]
    dsimp only [stepFn]
    rw [ih (σ ++ [false]), ih (σ ++ [true])]

/-- Horizon-`N` bottom-up `(l, i)`-betting rational supermartingale envelope above `t`. -/
def liBettingEnvelope (l i : ℕ) (t : List Bool → ℚ) (N : ℕ) (σ : List Bool) : ℚ :=
  if σ.length ≤ N then liBettingEnvelopeAux l i t (N - σ.length) σ else 0

/-- Definitional unfolding of `liBettingEnvelope`. -/
lemma liBettingEnvelope_def (l i : ℕ) (t : List Bool → ℚ) (N : ℕ) (σ : List Bool) :
    liBettingEnvelope l i t N σ =
      if σ.length ≤ N then liBettingEnvelopeAux l i t (N - σ.length) σ else 0 := by rfl

/-- Within the horizon (`σ.length ≤ N`), `liBettingEnvelope` evaluates `liBettingEnvelopeAux`. -/
lemma liBettingEnvelope_of_le (l i : ℕ) (t : List Bool → ℚ) {N : ℕ} {σ : List Bool}
    (h : σ.length ≤ N) :
    liBettingEnvelope l i t N σ = liBettingEnvelopeAux l i t (N - σ.length) σ := by
  simp [liBettingEnvelope_def, h]

/-- Beyond the horizon (`N < σ.length`), `liBettingEnvelope` vanishes. -/
@[simp, grind =]
lemma liBettingEnvelope_of_lt (l i : ℕ) (t : List Bool → ℚ) {N : ℕ} {σ : List Bool}
    (h : N < σ.length) : liBettingEnvelope l i t N σ = 0 := by
  simp [liBettingEnvelope_def, not_le.mpr h]

/-- Every value `liBettingEnvelope l i t N σ` is nonnegative. -/
theorem liBettingEnvelope_nonneg (l i : ℕ) (t : List Bool → ℚ) (N : ℕ) (σ : List Bool) :
    0 ≤ liBettingEnvelope l i t N σ := by
  rw [liBettingEnvelope_def]; split_ifs
  exacts [liBettingEnvelopeAux_nonneg l i t _ σ, le_rfl]

/-- Whenever `t σ ≤ 0` beyond horizon `N`, `liBettingEnvelope l i t N` dominates `t`. -/
theorem le_liBettingEnvelope {l i : ℕ} {t : List Bool → ℚ} {N : ℕ}
    (ht : ∀ σ : List Bool, N < σ.length → t σ ≤ 0) (σ : List Bool) :
    t σ ≤ liBettingEnvelope l i t N σ := by
  by_cases h : σ.length ≤ N
  · rw [liBettingEnvelope_of_le l i t h]; exact le_liBettingEnvelopeAux l i t (N - σ.length) σ
  · rw [liBettingEnvelope_of_lt l i t (not_le.mp h)]; exact ht σ (not_le.mp h)

/-- Coercing `liBettingEnvelope l i t N` to `ℝ` yields a tree supermartingale. -/
theorem isSupermartingale_liBettingEnvelope (l i : ℕ) (t : List Bool → ℚ) (N : ℕ) :
    IsSupermartingale (fun σ ↦ (liBettingEnvelope l i t N σ : ℝ)) := by
  refine isSupermartingale_iff.mpr
    ⟨fun σ ↦ Rat.cast_nonneg.mpr (liBettingEnvelope_nonneg l i t N σ), fun σ ↦ ?_⟩
  by_cases hlt : σ.length < N
  · have hle_b (b : Bool) : (σ ++ [b]).length ≤ N := by
      rw [List.length_append, List.length_singleton]; omega
    have hrat : (liBettingEnvelope l i t N (σ ++ [false]) +
        liBettingEnvelope l i t N (σ ++ [true])) / 2 ≤ liBettingEnvelope l i t N σ := by
      rw [liBettingEnvelope_of_le l i t hlt.le, liBettingEnvelope_of_le l i t (hle_b false),
        liBettingEnvelope_of_le l i t (hle_b true),
        show N - σ.length = (N - (σ.length + 1)) + 1 by omega, liBettingEnvelopeAux_succ]
      simp only [List.length_append, List.length_singleton]
      split_ifs
      · set c0 := liBettingEnvelopeAux l i t (N - (σ.length + 1)) (σ ++ [false])
        set c1 := liBettingEnvelopeAux l i t (N - (σ.length + 1)) (σ ++ [true])
        have havg : (c0 + c1) / 2 ≤ max c0 c1 := by
          rcases le_total c0 c1 with h | h
          · rw [max_eq_right h]; linarith
          · rw [max_eq_left h]; linarith
        exact havg.trans (le_max_right _ _)
      · exact le_max_right _ _
    have hreal : ((liBettingEnvelope l i t N (σ ++ [false]) : ℝ) +
        (liBettingEnvelope l i t N (σ ++ [true]) : ℝ)) / 2 ≤
        (liBettingEnvelope l i t N σ : ℝ) := by exact_mod_cast hrat
    linarith
  · have hgt (b : Bool) : N < (σ ++ [b]).length := by
      rw [List.length_append, List.length_singleton]; omega
    rw [liBettingEnvelope_of_lt l i t (hgt false), liBettingEnvelope_of_lt l i t (hgt true)]
    have hnn : (0 : ℝ) ≤ (liBettingEnvelope l i t N σ : ℝ) :=
      Rat.cast_nonneg.mpr (liBettingEnvelope_nonneg l i t N σ)
    push_cast; linarith

/-- Coercing `liBettingEnvelope l i t N` to `ℝ` yields an `IsLIBetting l i` function. -/
theorem isLIBetting_liBettingEnvelope (l i : ℕ) (t : List Bool → ℚ) (N : ℕ) :
    IsLIBetting l i (fun σ ↦ (liBettingEnvelope l i t N σ : ℝ)) := by
  rw [isLIBetting_iff]
  intro σ hmod
  have hmeq : σ.length % l = i % l := hmod
  by_cases hlt : σ.length < N
  · have hle_b (b : Bool) : (σ ++ [b]).length ≤ N := by
      rw [List.length_append, List.length_singleton]; omega
    have hrat : max (liBettingEnvelope l i t N (σ ++ [false]))
        (liBettingEnvelope l i t N (σ ++ [true])) ≤ liBettingEnvelope l i t N σ := by
      rw [liBettingEnvelope_of_le l i t hlt.le, liBettingEnvelope_of_le l i t (hle_b false),
        liBettingEnvelope_of_le l i t (hle_b true),
        show N - σ.length = (N - (σ.length + 1)) + 1 by omega, liBettingEnvelopeAux_succ]
      simp only [List.length_append, List.length_singleton, hmeq, ↓reduceIte]
      exact le_max_right _ _
    exact_mod_cast hrat
  · have hgt (b : Bool) : N < (σ ++ [b]).length := by
      rw [List.length_append, List.length_singleton]; omega
    rw [liBettingEnvelope_of_lt l i t (hgt false), liBettingEnvelope_of_lt l i t (hgt true)]
    rw [Rat.cast_zero, max_self]
    exact Rat.cast_nonneg.mpr (liBettingEnvelope_nonneg l i t N σ)

private lemma liBettingEnvelopeAux_le_of_isLIBetting {l i : ℕ} {t : List Bool → ℚ}
    {d : List Bool → ℝ} (hd : IsSupermartingale d) (hli : IsLIBetting l i d)
    (hdom : ∀ σ : List Bool, (t σ : ℝ) ≤ d σ) :
    ∀ (r : ℕ) (σ : List Bool), (liBettingEnvelopeAux l i t r σ : ℝ) ≤ d σ
  | 0, σ => by
    rw [liBettingEnvelopeAux_zero, Rat.cast_max, Rat.cast_zero]
    exact max_le (hdom σ) (hd.nonneg σ)
  | r + 1, σ => by
    have ihf := liBettingEnvelopeAux_le_of_isLIBetting hd hli hdom r (σ ++ [false])
    have iht := liBettingEnvelopeAux_le_of_isLIBetting hd hli hdom r (σ ++ [true])
    rw [liBettingEnvelopeAux_succ]
    split_ifs with hmod
    · have hb := (isLIBetting_iff.mp hli) σ hmod
      rw [Rat.cast_max, Rat.cast_max]
      exact max_le (hdom σ)
        ((max_le (ihf.trans (le_max_left _ _)) (iht.trans (le_max_right _ _))).trans hb)
    · have hstep := hd.step_le σ
      rw [Rat.cast_max]; refine max_le (hdom σ) ?_
      push_cast; linarith

/-- Pointwise leastness of `liBettingEnvelope l i t N` below any `(l, i)`-betting
supermartingale dominating `t`. -/
theorem liBettingEnvelope_le_of_isLIBetting {l i : ℕ} {t : List Bool → ℚ} {N : ℕ}
    {d : List Bool → ℝ} (hd : IsSupermartingale d) (hli : IsLIBetting l i d)
    (hdom : ∀ σ : List Bool, (t σ : ℝ) ≤ d σ) (σ : List Bool) :
    (liBettingEnvelope l i t N σ : ℝ) ≤ d σ := by
  by_cases h : σ.length ≤ N
  · rw [liBettingEnvelope_of_le l i t h]
    exact liBettingEnvelopeAux_le_of_isLIBetting hd hli hdom (N - σ.length) σ
  · rw [liBettingEnvelope_of_lt l i t (not_le.mp h), Rat.cast_zero]; exact hd.nonneg σ

/-- Uniform computability of `liBettingEnvelope` in `((a, l, i), N, σ)`. -/
theorem computable_liBettingEnvelope_param {α : Type*} [Primcodable α]
    {t : α → List Bool → ℚ} (ht : Computable₂ t) :
    Computable (fun q : ((α × ℕ × ℕ) × ℕ) × List Bool ↦
      liBettingEnvelope q.1.1.2.1 q.1.1.2.2 (t q.1.1.1) q.1.2 q.2) := by
  let Q := ((α × ℕ × ℕ) × ℕ) × List Bool
  have hN : Computable (fun q : Q ↦ q.1.2) := Computable.snd.comp Computable.fst
  have hσ : Computable (fun q : Q ↦ q.2) := Computable.snd
  have hlen : Computable (fun q : Q ↦ q.2.length) := Computable.list_length.comp hσ
  have hcond : Computable (fun q : Q ↦ decide (q.2.length ≤ q.1.2)) :=
    Primrec.nat_le.decide.to_comp.comp hlen hN
  have hdepth : Computable (fun q : Q ↦ q.1.2 - q.2.length) :=
    Primrec.nat_sub.to_comp.comp hN hlen
  have haux : Computable (fun q : Q ↦
      liBettingEnvelopeAux q.1.1.2.1 q.1.1.2.2 (t q.1.1.1) (q.1.2 - q.2.length) q.2) :=
    ((computable_liBettingEnvelopeAux_param ht).comp
      (((Computable.fst.comp Computable.fst).pair hdepth).pair hσ)).of_eq fun _ ↦ rfl
  refine (Computable.cond hcond haux (Computable.const (0 : ℚ))).of_eq fun q ↦ ?_
  dsimp only [liBettingEnvelope]
  by_cases h : q.2.length ≤ q.1.2 <;> simp [h]

/-! ### 2. Table envelopes `liSuperEnvelope` -/

/-- Least rational `(l, i)`-betting supermartingale envelope of finite bet table `xs`. -/
def liSuperEnvelope (l i : ℕ) (xs : List (List Bool × ℚ)) (σ : List Bool) : ℚ :=
  liBettingEnvelope l i (baseLower xs) (maxLenList (xs.map Prod.fst)) σ

/-- Definitional unfolding of `liSuperEnvelope`. -/
lemma liSuperEnvelope_def (l i : ℕ) (xs : List (List Bool × ℚ)) (σ : List Bool) :
    liSuperEnvelope l i xs σ =
      liBettingEnvelope l i (baseLower xs) (maxLenList (xs.map Prod.fst)) σ := by rfl

/-- Every value `liSuperEnvelope l i xs σ` is nonnegative. -/
theorem liSuperEnvelope_nonneg (l i : ℕ) (xs : List (List Bool × ℚ)) (σ : List Bool) :
    0 ≤ liSuperEnvelope l i xs σ :=
  liBettingEnvelope_nonneg _ _ _ _ _

@[simp, grind =]
lemma liSuperEnvelope_nil (l i : ℕ) (σ : List Bool) : liSuperEnvelope l i [] σ = 0 := by
  rw [liSuperEnvelope_def, List.map_nil, maxLenList_nil]
  cases σ with
  | nil => simp [liBettingEnvelope_of_le]
  | cons _ _ => exact liBettingEnvelope_of_lt _ _ _ (Nat.zero_lt_succ _)

/-- `liSuperEnvelope l i xs` dominates `baseLower xs`. -/
theorem baseLower_le_liSuperEnvelope (l i : ℕ) (xs : List (List Bool × ℚ)) (σ : List Bool) :
    baseLower xs σ ≤ liSuperEnvelope l i xs σ :=
  le_liBettingEnvelope (fun _ h ↦ (baseLower_eq_zero_of_lt_length h).le) σ

/-- Every bet `(σ, q) ∈ xs` is dominated by `liSuperEnvelope l i xs σ`. -/
theorem le_liSuperEnvelope_of_mem {l i : ℕ} {xs : List (List Bool × ℚ)}
    {σ : List Bool} {q : ℚ} (h : (σ, q) ∈ xs) : q ≤ liSuperEnvelope l i xs σ :=
  (le_baseLower_of_mem h).trans (baseLower_le_liSuperEnvelope l i xs σ)

/-- Coercing `liSuperEnvelope l i xs` to `ℝ` yields a tree supermartingale. -/
theorem isSupermartingale_liSuperEnvelope (l i : ℕ) (xs : List (List Bool × ℚ)) :
    IsSupermartingale (fun σ ↦ (liSuperEnvelope l i xs σ : ℝ)) :=
  isSupermartingale_liBettingEnvelope _ _ _ _

/-- Coercing `liSuperEnvelope l i xs` to `ℝ` yields an `IsLIBetting l i` function. -/
theorem isLIBetting_liSuperEnvelope (l i : ℕ) (xs : List (List Bool × ℚ)) :
    IsLIBetting l i (fun σ ↦ (liSuperEnvelope l i xs σ : ℝ)) :=
  isLIBetting_liBettingEnvelope _ _ _ _

/-- Least `(l, i)`-betting supermartingale property over finite bet tables `xs`. -/
theorem liSuperEnvelope_le_of_isLIBetting {l i : ℕ} {xs : List (List Bool × ℚ)}
    {d : List Bool → ℝ} (hd : IsSupermartingale d) (hli : IsLIBetting l i d)
    (hdom : ∀ p ∈ xs, (p.2 : ℝ) ≤ d p.1) (σ : List Bool) :
    (liSuperEnvelope l i xs σ : ℝ) ≤ d σ := by
  refine liBettingEnvelope_le_of_isLIBetting hd hli (fun τ ↦ ?_) σ
  induction xs with
  | nil => simpa using hd.nonneg τ
  | cons p xs ih =>
    rcases p with ⟨ρ, r⟩; rw [baseLower_cons]; split_ifs with hp
    · subst hp; rw [Rat.cast_max]
      exact max_le (hdom (ρ, r) List.mem_cons_self)
        (ih fun q hq ↦ hdom q (List.mem_cons_of_mem _ hq))
    · exact ih fun q hq ↦ hdom q (List.mem_cons_of_mem _ hq)

/-- Monotonicity of `liSuperEnvelope l i` under list inclusion `xs ⊆ ys`. -/
theorem liSuperEnvelope_mono {l i : ℕ} {xs ys : List (List Bool × ℚ)} (hsub : xs ⊆ ys)
    (σ : List Bool) : liSuperEnvelope l i xs σ ≤ liSuperEnvelope l i ys σ :=
  (Rat.cast_le (K := ℝ)).mp <| liSuperEnvelope_le_of_isLIBetting
    (isSupermartingale_liSuperEnvelope l i ys) (isLIBetting_liSuperEnvelope l i ys)
    (fun _ hp ↦ Rat.cast_le.mpr (le_liSuperEnvelope_of_mem (hsub hp))) σ

/-- Uniform computability of `liSuperEnvelope` in `((l, i), xs, σ)`. -/
theorem computable_liSuperEnvelope_param :
    Computable (fun p : ((ℕ × ℕ) × List (List Bool × ℚ)) × List Bool ↦
      liSuperEnvelope p.1.1.1 p.1.1.2 p.1.2 p.2) := by
  let α := List (List Bool × ℚ)
  have ht : Computable₂ (fun (xs : α) (σ : List Bool) ↦ baseLower xs σ) :=
    computable_baseLower
  have hN : Computable (fun xs : α ↦ maxLenList (xs.map Prod.fst)) :=
    (primrec_maxLenList.comp (Primrec.list_map Primrec.id
      (Primrec.fst.comp Primrec.snd).to₂)).to_comp
  have harg : Computable (fun p : ((ℕ × ℕ) × α) × List Bool ↦
      (((p.1.2, p.1.1.1, p.1.1.2), maxLenList (p.1.2.map Prod.fst)), p.2)) :=
    (((Computable.snd.comp Computable.fst).pair (Computable.fst.comp Computable.fst)).pair
      (hN.comp (Computable.snd.comp Computable.fst))).pair Computable.snd
  exact ((computable_liBettingEnvelope_param ht).comp harg).of_eq fun _ ↦ rfl

/-! ### 3. Universal enumeration of `(l, i)`-betting left-c.e. supermartingales -/

/-- Stage-`s` trimmed bet table for `(l, i)`-betting code `e` with root capital at most `1`. -/
def trimmedLIBettingList (l i e : ℕ) : ℕ → List (List Bool × ℚ)
  | 0 => []
  | s + 1 =>
    let acc := trimmedLIBettingList l i e s
    let p := stageBetPair s.unpair.2
    if ((Denumerable.ofNat Nat.Partrec.Code e).evaln s.unpair.1 s.unpair.2).isSome = true ∧
        liSuperEnvelope l i (acc ++ [p]) [] ≤ 1 then acc ++ [p] else acc

/-- Base case of `trimmedLIBettingList` at stage `0`. -/
@[simp, grind =]
lemma trimmedLIBettingList_zero (l i e : ℕ) : trimmedLIBettingList l i e 0 = [] := by rfl

/-- Recursive stage update of `trimmedLIBettingList`. -/
lemma trimmedLIBettingList_succ (l i e s : ℕ) :
    trimmedLIBettingList l i e (s + 1) =
      if ((Denumerable.ofNat Nat.Partrec.Code e).evaln s.unpair.1 s.unpair.2).isSome = true ∧
          liSuperEnvelope l i (trimmedLIBettingList l i e s ++ [stageBetPair s.unpair.2]) [] ≤
            1 then
        trimmedLIBettingList l i e s ++ [stageBetPair s.unpair.2]
      else trimmedLIBettingList l i e s := by rfl

private lemma trimmedLIBettingList_eq_trimmedListWith (l i e s : ℕ) :
    trimmedLIBettingList l i e s =
      trimmedListWith (fun xs ↦ decide (liSuperEnvelope l i xs [] ≤ 1)) e s := by
  induction s with
  | zero => rw [trimmedLIBettingList_zero, trimmedListWith_zero]
  | succ s ih =>
    simp only [trimmedLIBettingList_succ, trimmedListWith_succ, ih, decide_eq_true_eq]

/-- Uniform computability of `trimmedLIBettingList` in `(((l, i), e), s)`. -/
theorem computable_trimmedLIBettingList :
    Computable (fun p : ((ℕ × ℕ) × ℕ) × ℕ ↦
      trimmedLIBettingList p.1.1.1 p.1.1.2 p.1.2 p.2) := by
  have hnil : Computable (fun p : (ℕ × ℕ) × List (List Bool × ℚ) ↦
      liSuperEnvelope p.1.1 p.1.2 p.2 []) :=
    (computable_liSuperEnvelope_param.comp
      ((Computable.id (α := (ℕ × ℕ) × List (List Bool × ℚ))).pair
        (Computable.const ([] : List Bool)))).of_eq fun _ ↦ rfl
  have hbound : Computable₂ (fun (li : ℕ × ℕ) (xs : List (List Bool × ℚ)) ↦
      decide (liSuperEnvelope li.1 li.2 xs [] ≤ 1)) :=
    Computable₂.mk <| (computable_ratLeDecide.comp
      (hnil.pair (Computable.const (1 : ℚ)))).of_eq fun _ ↦ rfl
  exact (computable_trimmedListWith_param hbound).of_eq fun p ↦
    (trimmedLIBettingList_eq_trimmedListWith p.1.1.1 p.1.1.2 p.1.2 p.2).symm

/-- Computable rational stage-`s` approximation of `(l, i)`-betting enumeration at index `e`. -/
def liStageRat (l i e s : ℕ) (σ : List Bool) : ℚ :=
  liSuperEnvelope l i (trimmedLIBettingList l i e s) σ

/-- Definitional unfolding of `liStageRat`. -/
lemma liStageRat_def (l i e s : ℕ) (σ : List Bool) :
    liStageRat l i e s σ = liSuperEnvelope l i (trimmedLIBettingList l i e s) σ := by rfl

@[simp, grind =]
lemma liStageRat_apply (l i e s : ℕ) (σ : List Bool) :
    liStageRat l i e s σ = liSuperEnvelope l i (trimmedLIBettingList l i e s) σ := by rfl

/-- Uniform computability of `liStageRat` in `(((l, i), e), s, σ)`. -/
theorem computable_liStageRat :
    Computable (fun p : ((ℕ × ℕ) × ℕ) × ℕ × List Bool ↦
      liStageRat p.1.1.1 p.1.1.2 p.1.2 p.2.1 p.2.2) := by
  have hli : Computable (fun p : ((ℕ × ℕ) × ℕ) × ℕ × List Bool ↦ p.1.1) :=
    Computable.fst.comp Computable.fst
  have hxs0 := computable_trimmedLIBettingList.comp
    (Computable.fst.pair (Computable.fst.comp Computable.snd) :
      Computable (fun p : ((ℕ × ℕ) × ℕ) × ℕ × List Bool ↦ ((p.1.1, p.1.2), p.2.1)))
  have hxs : Computable (fun p : ((ℕ × ℕ) × ℕ) × ℕ × List Bool ↦
      trimmedLIBettingList p.1.1.1 p.1.1.2 p.1.2 p.2.1) := hxs0.of_eq fun _ ↦ rfl
  have hσ : Computable (fun p : ((ℕ × ℕ) × ℕ) × ℕ × List Bool ↦ p.2.2) :=
    Computable.snd.comp Computable.snd
  have hres0 := computable_liSuperEnvelope_param.comp ((hli.pair hxs).pair hσ)
  exact hres0.of_eq fun _ ↦ rfl

/-- Monotonicity of `liStageRat l i e` in stage `s`. -/
theorem monotone_liStageRat (l i e : ℕ) (σ : List Bool) :
    Monotone (fun s : ℕ ↦ liStageRat l i e s σ) := by
  intro s₁ s₂ hle
  have hpre : trimmedLIBettingList l i e s₁ <+: trimmedLIBettingList l i e s₂ := by
    rw [trimmedLIBettingList_eq_trimmedListWith, trimmedLIBettingList_eq_trimmedListWith]
    exact isPrefix_trimmedListWith_of_le _ hle
  exact liSuperEnvelope_mono hpre.subset σ

/-- At every stage `s`, `liStageRat l i e s [] ≤ 1`. -/
theorem liStageRat_nil_le_one (l i e s : ℕ) : liStageRat l i e s [] ≤ 1 := by
  rw [liStageRat_apply]
  induction s with
  | zero => simp
  | succ s ih => rw [trimmedLIBettingList_succ]; split_ifs with hc; exacts [hc.2, ih]

/-- Pathwise exponential upper bound `(liStageRat l i e s σ : ℝ) ≤ 2 ^ σ.length`. -/
theorem liStageRat_le_two_pow (l i e s : ℕ) (σ : List Bool) :
    (liStageRat l i e s σ : ℝ) ≤ (2 : ℝ) ^ σ.length := by
  rw [liStageRat_apply]
  refine ((isSupermartingale_liSuperEnvelope l i _).le_two_pow_mul_nil σ).trans ?_
  have hnil : (liStageRat l i e s [] : ℝ) ≤ 1 := by exact_mod_cast liStageRat_nil_le_one l i e s
  rw [liStageRat_apply] at hnil
  simpa using mul_le_mul_of_nonneg_left hnil (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ σ.length)

private lemma bddAbove_range_liStageRat (l i e : ℕ) (σ : List Bool) :
    BddAbove (Set.range fun s : ℕ ↦ (liStageRat l i e s σ : ℝ)) :=
  ⟨(2 : ℝ) ^ σ.length, by rintro _ ⟨s, rfl⟩; exact liStageRat_le_two_pow l i e s σ⟩

/-- Universal enumeration of `(l, i)`-betting left-c.e. supermartingales with root at most
`1`. -/
noncomputable def enumCELIBetting (l i e : ℕ) (σ : List Bool) : ℝ :=
  ⨆ s : ℕ, (liStageRat l i e s σ : ℝ)

/-- Definitional unfolding of `enumCELIBetting`. -/
lemma enumCELIBetting_def (l i e : ℕ) (σ : List Bool) :
    enumCELIBetting l i e σ = ⨆ s : ℕ, (liStageRat l i e s σ : ℝ) := by rfl

/-- Stage bound `(liStageRat l i e s σ : ℝ) ≤ enumCELIBetting l i e σ`. -/
lemma le_enumCELIBetting (l i e s : ℕ) (σ : List Bool) :
    (liStageRat l i e s σ : ℝ) ≤ enumCELIBetting l i e σ :=
  le_ciSup (bddAbove_range_liStageRat l i e σ) s

/-- Every value `enumCELIBetting l i e σ` is nonnegative. -/
theorem enumCELIBetting_nonneg (l i e : ℕ) (σ : List Bool) : 0 ≤ enumCELIBetting l i e σ := by
  simpa [liStageRat_apply] using le_enumCELIBetting l i e 0 σ

/-- Root bound `enumCELIBetting l i e [] ≤ 1`. -/
theorem enumCELIBetting_nil_le_one (l i e : ℕ) : enumCELIBetting l i e [] ≤ 1 :=
  ciSup_le fun s ↦ by exact_mod_cast liStageRat_nil_le_one l i e s

/-- `(liStageRat l i e s σ : ℝ)` converges to `enumCELIBetting l i e σ`. -/
theorem tendsto_liStageRat (l i e : ℕ) (σ : List Bool) :
    Filter.Tendsto (fun s : ℕ ↦ (liStageRat l i e s σ : ℝ))
      Filter.atTop (nhds (enumCELIBetting l i e σ)) :=
  tendsto_atTop_ciSup
    (fun _ _ hle ↦ Rat.cast_le.mpr (monotone_liStageRat l i e σ hle))
    (bddAbove_range_liStageRat l i e σ)

/-- Every `enumCELIBetting l i e` is a tree supermartingale. -/
theorem isSupermartingale_enumCELIBetting (l i e : ℕ) :
    IsSupermartingale (enumCELIBetting l i e) :=
  isSupermartingale_iff.mpr ⟨enumCELIBetting_nonneg l i e, fun σ ↦
    le_of_tendsto_of_tendsto
      ((tendsto_liStageRat l i e (σ ++ [false])).add (tendsto_liStageRat l i e (σ ++ [true])))
      ((tendsto_liStageRat l i e σ).const_mul 2)
      (Filter.Eventually.of_forall fun s ↦
        (isSupermartingale_liSuperEnvelope l i (trimmedLIBettingList l i e s)).step_le σ)⟩

/-- Every `enumCELIBetting l i e` is `(l, i)`-betting. -/
theorem isLIBetting_enumCELIBetting (l i e : ℕ) : IsLIBetting l i (enumCELIBetting l i e) := by
  rw [isLIBetting_iff]
  intro σ hmod
  exact max_le
    (le_of_tendsto_of_tendsto (tendsto_liStageRat l i e (σ ++ [false]))
      (tendsto_liStageRat l i e σ)
      (Filter.Eventually.of_forall fun s ↦ (le_max_left _ _).trans
        ((isLIBetting_iff.mp (isLIBetting_liSuperEnvelope l i _)) σ hmod)))
    (le_of_tendsto_of_tendsto (tendsto_liStageRat l i e (σ ++ [true]))
      (tendsto_liStageRat l i e σ)
      (Filter.Eventually.of_forall fun s ↦ (le_max_right _ _).trans
        ((isLIBetting_iff.mp (isLIBetting_liSuperEnvelope l i _)) σ hmod)))

/-- Every `enumCELIBetting l i e` is left-c.e. -/
theorem isLeftCE_enumCELIBetting (l i e : ℕ) : IsLeftCE (enumCELIBetting l i e) := by
  let g : ℕ → List Bool → ℚ := liStageRat l i e
  have hg : Computable₂ g := Computable₂.mk <| (computable_liStageRat.comp
    ((Computable.const ((l, i), e)).pair Computable.id)).of_eq fun _ ↦ rfl
  exact isLeftCE_of_tendsto_computable_rat g hg
    (monotone_liStageRat l i e) (tendsto_liStageRat l i e)

/-- Every `enumCELIBetting l i e` is a left-c.e. supermartingale. -/
theorem isCESupermartingale_enumCELIBetting (l i e : ℕ) :
    IsCESupermartingale (enumCELIBetting l i e) :=
  isCESupermartingale_iff.mpr ⟨isSupermartingale_enumCELIBetting l i e,
    isLeftCE_enumCELIBetting l i e⟩

/-- When `i < l`, every `enumCELIBetting l i e` is a muchgale. -/
theorem isMuchgale_enumCELIBetting {l i : ℕ} (hil : i < l) (e : ℕ) :
    IsMuchgale (enumCELIBetting l i e) :=
  isMuchgale_iff.mpr
    ⟨isCESupermartingale_enumCELIBetting l i e, l, i, hil, isLIBetting_enumCELIBetting l i e⟩

/-- **Universal enumeration of `(l, i)`-betting left-c.e. supermartingales**: every
`(l, i)`-betting left-c.e. supermartingale `d` with `d [] ≤ 1` equals `enumCELIBetting l i e`
for some `e : ℕ`. -/
theorem exists_enumCELIBetting_eq_of_nil_le_one {l i : ℕ} {d : List Bool → ℝ}
    (hd : IsCESupermartingale d) (hli : IsLIBetting l i d) (hnil : d [] ≤ 1) :
    ∃ e : ℕ, ∀ σ : List Bool, enumCELIBetting l i e σ = d σ := by
  obtain ⟨e, he⟩ := exists_enum_trimmedListWith_eq (env := liSuperEnvelope l i) hd.isLeftCE hnil
    (fun _ _ _ hm ↦ le_liSuperEnvelope_of_mem hm)
    (fun _ hdom σ ↦ liSuperEnvelope_le_of_isLIBetting hd.isSupermartingale hli hdom σ)
  refine ⟨e, fun σ ↦ ?_⟩
  rw [enumCELIBetting_def]
  simpa only [liStageRat_apply, trimmedLIBettingList_eq_trimmedListWith] using he σ

end Papers.arxiv_2112_14416
