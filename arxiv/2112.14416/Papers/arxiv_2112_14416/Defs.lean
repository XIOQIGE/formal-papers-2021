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

public import PaperLib.Computability.AlgorithmicRandomness.TreeMartingale
public import Mathlib.Computability.Partrec

/-!
# Restricted Betting Strategies and Sided Supermartingales

Foundational definitions, closure properties, and separation witnesses for restricted tree
supermartingales on `List Bool`:

- **Sided betting predicates**: `IsSidedAt`, `IsISided`, `IsPSided`, `OptExtends`, `IsOptSided`,
  with nonnegative scaling, prefix-shifting, and supermartingale child bounds.
- **Kastergales, single-sided supermartingales, and muchgales**: `IsSingleSided`,
  `IsPartiallyComputablySided`, `IsSingleSidedCESupermartingale`, `IsKastergale`, `IsLIBetting`,
  and `IsMuchgale`, together with `IsLIBetting.shift` and
  `IsSingleSided.isPartiallyComputablySided`.
- **Non-vacuity and separation benchmarks**: `exists_isISided_isCEMartingale_not_neg`,
  `exists_isKastergale_not_isSingleSided`, and `exists_isMuchgale_two_zero_not_two_one`.

## Main declarations

- `Papers.arxiv_2112_14416.IsSidedAt`, `Papers.arxiv_2112_14416.IsISided`,
  `Papers.arxiv_2112_14416.IsPSided`, `Papers.arxiv_2112_14416.OptExtends`,
  `Papers.arxiv_2112_14416.IsOptSided`, `Papers.arxiv_2112_14416.IsSingleSided`,
  `Papers.arxiv_2112_14416.IsPartiallyComputablySided`,
  `Papers.arxiv_2112_14416.IsSingleSidedCESupermartingale`,
  `Papers.arxiv_2112_14416.IsKastergale`, `Papers.arxiv_2112_14416.IsLIBetting`,
  `Papers.arxiv_2112_14416.IsMuchgale`.
- `Papers.arxiv_2112_14416.exists_isISided_isCEMartingale_not_neg`,
  `Papers.arxiv_2112_14416.exists_isKastergale_not_isSingleSided`,
  `Papers.arxiv_2112_14416.exists_isMuchgale_two_zero_not_two_one`.

## Source correspondence

Corresponds to `arXiv:2112.14416`:
- `sidedcombine-main2.tex`:
  - Definition 1.1: `IsSidedAt`, `IsISided`, `IsPSided`, `IsOptSided`,
    `IsSingleSided`, `IsPartiallyComputablySided`, `IsSingleSidedCESupermartingale`, `IsKastergale`.
  - Definition 1.4: `IsLIBetting`, `IsMuchgale`.
- `partialsided5.tex` (Section 3, lines 22–26): `OptExtends`, `IsOptSided`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2112_14416

open Computability InformationTheory
open scoped ENNReal

/-! ### Part 1: Sided and Stage-Restricted Betting Strategies -/

/-- A function `M : List Bool → ℝ` is `b`-sided at `σ` if `M (σ ++ [!b]) ≤ M (σ ++ [b])`. -/
def IsSidedAt (b : Bool) (M : List Bool → ℝ) (σ : List Bool) : Prop :=
  M (σ ++ [!b]) ≤ M (σ ++ [b])

/-- Definitional unfolding of `IsSidedAt`. -/
lemma isSidedAt_def (b : Bool) (M : List Bool → ℝ) (σ : List Bool) :
    IsSidedAt b M σ = (M (σ ++ [!b]) ≤ M (σ ++ [b])) := by rfl

/-- Logical characterization of `IsSidedAt`. -/
@[simp, grind =] lemma isSidedAt_iff {b : Bool} {M : List Bool → ℝ} {σ : List Bool} :
    IsSidedAt b M σ ↔ M (σ ++ [!b]) ≤ M (σ ++ [b]) := Iff.rfl

/-- `false`-sidedness at `σ` means `M (σ ++ [true]) ≤ M (σ ++ [false])`. -/
lemma isSidedAt_false_iff {M : List Bool → ℝ} {σ : List Bool} :
    IsSidedAt false M σ ↔ M (σ ++ [true]) ≤ M (σ ++ [false]) := Iff.rfl

/-- `true`-sidedness at `σ` means `M (σ ++ [false]) ≤ M (σ ++ [true])`. -/
lemma isSidedAt_true_iff {M : List Bool → ℝ} {σ : List Bool} :
    IsSidedAt true M σ ↔ M (σ ++ [false]) ≤ M (σ ++ [true]) := Iff.rfl

/-- If a supermartingale `M` is `b`-sided at `σ`, then `M (σ ++ [!b]) ≤ M σ`. -/
lemma IsSidedAt.unfavored_le_of_isSupermartingale {b : Bool} {M : List Bool → ℝ} {σ : List Bool}
    (hM : IsSupermartingale M) (hs : IsSidedAt b M σ) :
    M (σ ++ [!b]) ≤ M σ := by
  have hstep := hM.step_le σ
  cases b
  · change M (σ ++ [true]) ≤ M (σ ++ [false]) at hs
    change M (σ ++ [true]) ≤ M σ
    linarith
  · change M (σ ++ [false]) ≤ M (σ ++ [true]) at hs
    change M (σ ++ [false]) ≤ M σ
    linarith

/-- Nonnegative scaling preserves `IsSidedAt`. -/
lemma IsSidedAt.const_mul {b : Bool} {M : List Bool → ℝ} {σ : List Bool}
    (h : IsSidedAt b M σ) {c : ℝ} (hc : 0 ≤ c) :
    IsSidedAt b (fun τ ↦ c * M τ) σ :=
  mul_le_mul_of_nonneg_left h hc

/-- Prefix-shifting `M` by `ρ` transports `IsSidedAt b M (ρ ++ σ)` to `σ`. -/
lemma IsSidedAt.shift {b : Bool} {M : List Bool → ℝ} {ρ σ : List Bool}
    (h : IsSidedAt b M (ρ ++ σ)) :
    IsSidedAt b (fun τ ↦ M (ρ ++ τ)) σ := by
  simpa only [IsSidedAt, List.append_assoc] using h

/-- A function `M : List Bool → ℝ` is everywhere `b`-sided if `IsSidedAt b M σ` holds for all `σ`.
-/
def IsISided (b : Bool) (M : List Bool → ℝ) : Prop :=
  ∀ σ : List Bool, IsSidedAt b M σ

/-- Definitional unfolding of `IsISided`. -/
lemma isISided_def (b : Bool) (M : List Bool → ℝ) :
    IsISided b M = ∀ σ : List Bool, IsSidedAt b M σ := by rfl

/-- Logical characterization of `IsISided`. -/
@[simp, grind =] lemma isISided_iff {b : Bool} {M : List Bool → ℝ} :
    IsISided b M ↔ ∀ σ : List Bool, M (σ ++ [!b]) ≤ M (σ ++ [b]) := Iff.rfl

/-- Pointwise sum of two `b`-sided functions is `b`-sided. -/
lemma IsISided.add {b : Bool} {M₁ M₂ : List Bool → ℝ}
    (h₁ : IsISided b M₁) (h₂ : IsISided b M₂) :
    IsISided b (fun σ ↦ M₁ σ + M₂ σ) :=
  fun σ ↦ add_le_add (h₁ σ) (h₂ σ)

/-- Nonnegative scaling preserves `IsISided`. -/
lemma IsISided.const_mul {b : Bool} {M : List Bool → ℝ} (h : IsISided b M) {c : ℝ} (hc : 0 ≤ c) :
    IsISided b (fun σ ↦ c * M σ) :=
  fun σ ↦ (h σ).const_mul hc

/-- Prefix-shifting preserves `IsISided`. -/
lemma IsISided.shift {b : Bool} {M : List Bool → ℝ} (h : IsISided b M) (ρ : List Bool) :
    IsISided b (fun σ ↦ M (ρ ++ σ)) :=
  fun σ ↦ (h (ρ ++ σ)).shift

/-- Every constant function on `List Bool` is `b`-sided for each `b : Bool`. -/
lemma isISided_const (b : Bool) (c : ℝ) : IsISided b (fun _ ↦ c) :=
  fun _ ↦ le_rfl

/-- Prefix-shifting preserves `Computability.IsSupermartingale`. -/
lemma isSupermartingale_shift {M : List Bool → ℝ} (hM : IsSupermartingale M) (ρ : List Bool) :
    IsSupermartingale (fun σ ↦ M (ρ ++ σ)) :=
  ⟨fun σ ↦ hM.nonneg (ρ ++ σ), fun σ ↦ by simpa only [List.append_assoc] using hM.step_le (ρ ++ σ)⟩

/-- Prefix-shifting preserves `Computability.IsMartingale`. -/
lemma isMartingale_shift {M : List Bool → ℝ} (hM : IsMartingale M) (ρ : List Bool) :
    IsMartingale (fun σ ↦ M (ρ ++ σ)) :=
  ⟨fun σ ↦ hM.nonneg (ρ ++ σ), fun σ ↦ by simpa only [List.append_assoc] using hM.step_eq (ρ ++ σ)⟩

/-- A function `M : List Bool → ℝ` is `p`-sided for a partial Boolean function
`p : List Bool → Part Bool` if `M` is `(p σ)`-sided whenever `p σ` is defined and satisfies
`M (σ ++ [false]) = M (σ ++ [true])` outside the domain of `p`. -/
def IsPSided (p : List Bool → Part Bool) (M : List Bool → ℝ) : Prop :=
  ∀ σ : List Bool,
    (∀ b ∈ p σ, IsSidedAt b M σ) ∧ (¬ (p σ).Dom → M (σ ++ [false]) = M (σ ++ [true]))

/-- Definitional unfolding of `IsPSided`. -/
lemma isPSided_def (p : List Bool → Part Bool) (M : List Bool → ℝ) :
    IsPSided p M = ∀ σ : List Bool,
      (∀ b ∈ p σ, IsSidedAt b M σ) ∧ (¬ (p σ).Dom → M (σ ++ [false]) = M (σ ++ [true])) := by rfl

/-- Logical characterization of `IsPSided`. -/
@[simp, grind =] lemma isPSided_iff {p : List Bool → Part Bool} {M : List Bool → ℝ} :
    IsPSided p M ↔ ∀ σ : List Bool,
      (∀ b ∈ p σ, M (σ ++ [!b]) ≤ M (σ ++ [b])) ∧
        (¬ (p σ).Dom → M (σ ++ [false]) = M (σ ++ [true])) := Iff.rfl

/-- Nonnegative scaling preserves `IsPSided`. -/
lemma IsPSided.const_mul {p : List Bool → Part Bool} {M : List Bool → ℝ}
    (h : IsPSided p M) {c : ℝ} (hc : 0 ≤ c) :
    IsPSided p (fun σ ↦ c * M σ) :=
  fun σ ↦ ⟨fun b hb ↦ ((h σ).1 b hb).const_mul hc, fun hnd ↦ by dsimp only; rw [(h σ).2 hnd]⟩

/-- Prefix-shifting transports `IsPSided p M` to `fun σ ↦ p (ρ ++ σ)` and `fun σ ↦ M (ρ ++ σ)`. -/
lemma IsPSided.shift {p : List Bool → Part Bool} {M : List Bool → ℝ}
    (h : IsPSided p M) (ρ : List Bool) :
    IsPSided (fun σ ↦ p (ρ ++ σ)) (fun σ ↦ M (ρ ++ σ)) :=
  fun σ ↦ ⟨fun b hb ↦ ((h (ρ ++ σ)).1 b hb).shift,
    fun hnd ↦ by simpa only [List.append_assoc] using (h (ρ ++ σ)).2 hnd⟩

/-- Extension relation on finite/total-option partial Boolean functions: `p₁` extends `p₀` if
every value assigned by `p₀` is preserved by `p₁`. -/
def OptExtends (p₀ p₁ : List Bool → Option Bool) : Prop :=
  ∀ (σ : List Bool) (b : Bool), p₀ σ = some b → p₁ σ = some b

/-- Definitional unfolding of `OptExtends`. -/
lemma optExtends_def (p₀ p₁ : List Bool → Option Bool) :
    OptExtends p₀ p₁ = ∀ (σ : List Bool) (b : Bool), p₀ σ = some b → p₁ σ = some b := by rfl

/-- Logical characterization of `OptExtends`. -/
@[simp, grind =] lemma optExtends_iff {p₀ p₁ : List Bool → Option Bool} :
    OptExtends p₀ p₁ ↔ ∀ (σ : List Bool) (b : Bool), p₀ σ = some b → p₁ σ = some b := Iff.rfl

/-- Reflexivity of `OptExtends`. -/
@[refl] lemma OptExtends.refl (p : List Bool → Option Bool) : OptExtends p p :=
  fun _ _ h ↦ h

/-- Transitivity of `OptExtends`. -/
lemma OptExtends.trans {p₀ p₁ p₂ : List Bool → Option Bool}
    (h₀₁ : OptExtends p₀ p₁) (h₁₂ : OptExtends p₁ p₂) : OptExtends p₀ p₂ :=
  fun σ b h ↦ h₁₂ σ b (h₀₁ σ b h)

/-- The nowhere-defined option function `fun _ ↦ none` is extended by every `p`. -/
lemma optExtends_none (p : List Bool → Option Bool) : OptExtends (fun _ ↦ none) p :=
  fun _ _ h ↦ by simp at h

/-- Prefix-shifting preserves `OptExtends`. -/
lemma OptExtends.shift {p₀ p₁ : List Bool → Option Bool}
    (h : OptExtends p₀ p₁) (ρ : List Bool) :
    OptExtends (fun σ ↦ p₀ (ρ ++ σ)) (fun σ ↦ p₁ (ρ ++ σ)) :=
  fun σ b hσ ↦ h (ρ ++ σ) b hσ

/-- Total-option specialization of `IsPSided` for finite stage games: `M` is `p`-sided with respect
to `p : List Bool → Option Bool`. -/
def IsOptSided (p : List Bool → Option Bool) (M : List Bool → ℝ) : Prop :=
  IsPSided (fun σ ↦ Part.ofOption (p σ)) M

/-- Definitional unfolding of `IsOptSided`. -/
lemma isOptSided_def (p : List Bool → Option Bool) (M : List Bool → ℝ) :
    IsOptSided p M = IsPSided (fun σ ↦ Part.ofOption (p σ)) M := by rfl

/-- Explicit match characterization of `IsOptSided`. -/
@[simp, grind =] theorem isOptSided_iff {p : List Bool → Option Bool} {M : List Bool → ℝ} :
    IsOptSided p M ↔ ∀ σ : List Bool,
      match p σ with
      | some b => M (σ ++ [!b]) ≤ M (σ ++ [b])
      | none => M (σ ++ [false]) = M (σ ++ [true]) := by
  rw [isOptSided_def, isPSided_iff]
  refine forall_congr' fun σ ↦ ?_
  cases h : p σ <;> simp

/-- Outside the support of `p` (`p σ = none`), an `IsOptSided p M` function makes zero wager at `σ`.
-/
lemma IsOptSided.eq_of_none {p : List Bool → Option Bool} {M : List Bool → ℝ}
    (h : IsOptSided p M) {σ : List Bool} (hσ : p σ = none) :
    M (σ ++ [false]) = M (σ ++ [true]) := by
  have h' := isOptSided_iff.mp h σ
  simpa [hσ] using h'

/-- When `p σ = some b`, an `IsOptSided p M` function is `b`-sided at `σ`. -/
lemma IsOptSided.sidedAt_of_some {p : List Bool → Option Bool} {M : List Bool → ℝ}
    (h : IsOptSided p M) {σ : List Bool} {b : Bool} (hσ : p σ = some b) :
    IsSidedAt b M σ := by
  have h' := isOptSided_iff.mp h σ
  simpa [hσ] using h'

/-- Nonnegative scaling preserves `IsOptSided`. -/
lemma IsOptSided.const_mul {p : List Bool → Option Bool} {M : List Bool → ℝ}
    (h : IsOptSided p M) {c : ℝ} (hc : 0 ≤ c) :
    IsOptSided p (fun σ ↦ c * M σ) :=
  IsPSided.const_mul h hc

/-- Prefix-shifting transports `IsOptSided p M` to `fun σ ↦ p (ρ ++ σ)` and `fun σ ↦ M (ρ ++ σ)`.
-/
lemma IsOptSided.shift {p : List Bool → Option Bool} {M : List Bool → ℝ}
    (h : IsOptSided p M) (ρ : List Bool) :
    IsOptSided (fun σ ↦ p (ρ ++ σ)) (fun σ ↦ M (ρ ++ σ)) :=
  IsPSided.shift h ρ

/-- A function is `(fun _ ↦ some b)`-sided iff it is `IsISided b`. -/
lemma isOptSided_const_some_iff {b : Bool} {M : List Bool → ℝ} :
    IsOptSided (fun _ ↦ some b) M ↔ IsISided b M := by
  simp [isOptSided_iff, isISided_iff]

/-- A function `M : List Bool → ℝ` is single-sided if it is `p`-sided for a constant Boolean
function `fun _ ↦ Part.some b`. -/
def IsSingleSided (M : List Bool → ℝ) : Prop :=
  ∃ b : Bool, IsPSided (fun _ ↦ Part.some b) M

/-- Definitional unfolding of `IsSingleSided`. -/
lemma isSingleSided_def (M : List Bool → ℝ) :
    IsSingleSided M = ∃ b : Bool, IsPSided (fun _ ↦ Part.some b) M := by rfl

/-- `IsSingleSided M` holds iff `M` is everywhere `b`-sided for some fixed `b : Bool`. -/
@[simp, grind =] theorem isSingleSided_iff {M : List Bool → ℝ} :
    IsSingleSided M ↔ ∃ b : Bool, IsISided b M := by
  simp [IsSingleSided, IsPSided, IsISided, IsSidedAt]

/-- A function `M : List Bool → ℝ` is partially-computably-sided if it is `p`-sided for some
partial recursive Boolean function `p : List Bool → Part Bool`. -/
def IsPartiallyComputablySided (M : List Bool → ℝ) : Prop :=
  ∃ p : List Bool → Part Bool, Partrec p ∧ IsPSided p M

/-- Definitional unfolding of `IsPartiallyComputablySided`. -/
lemma isPartiallyComputablySided_def (M : List Bool → ℝ) :
    IsPartiallyComputablySided M = ∃ p : List Bool → Part Bool, Partrec p ∧ IsPSided p M := by rfl

/-- Logical characterization of `IsPartiallyComputablySided`. -/
@[simp, grind =] lemma isPartiallyComputablySided_iff {M : List Bool → ℝ} :
    IsPartiallyComputablySided M ↔ ∃ p : List Bool → Part Bool, Partrec p ∧ IsPSided p M :=
  Iff.rfl

/-- Every single-sided function is partially-computably-sided. -/
theorem IsSingleSided.isPartiallyComputablySided {M : List Bool → ℝ} (h : IsSingleSided M) :
    IsPartiallyComputablySided M := by
  rcases h with ⟨b, hb⟩
  exact ⟨fun _ ↦ Part.some b, Computable.partrec (Computable.const b), hb⟩

/-- A single-sided left-c.e. supermartingale is a left-c.e. tree supermartingale that is
single-sided. -/
def IsSingleSidedCESupermartingale (M : List Bool → ℝ) : Prop :=
  IsCESupermartingale M ∧ IsSingleSided M

/-- Definitional unfolding of `IsSingleSidedCESupermartingale`. -/
lemma isSingleSidedCESupermartingale_def (M : List Bool → ℝ) :
    IsSingleSidedCESupermartingale M = (IsCESupermartingale M ∧ IsSingleSided M) := by rfl

/-- Logical characterization of `IsSingleSidedCESupermartingale`. -/
@[simp, grind =] lemma isSingleSidedCESupermartingale_iff {M : List Bool → ℝ} :
    IsSingleSidedCESupermartingale M ↔ IsCESupermartingale M ∧ IsSingleSided M := Iff.rfl

/-- A *kastergale* is a partially-computably-sided left-c.e. tree supermartingale. -/
def IsKastergale (M : List Bool → ℝ) : Prop :=
  IsCESupermartingale M ∧ IsPartiallyComputablySided M

/-- Definitional unfolding of `IsKastergale`. -/
lemma isKastergale_def (M : List Bool → ℝ) :
    IsKastergale M = (IsCESupermartingale M ∧ IsPartiallyComputablySided M) := by rfl

/-- Logical characterization of `IsKastergale`. -/
@[simp, grind =] lemma isKastergale_iff {M : List Bool → ℝ} :
    IsKastergale M ↔ IsCESupermartingale M ∧ IsPartiallyComputablySided M := Iff.rfl

/-- Every single-sided left-c.e. supermartingale is a kastergale. -/
theorem IsSingleSidedCESupermartingale.isKastergale {M : List Bool → ℝ}
    (h : IsSingleSidedCESupermartingale M) : IsKastergale M :=
  ⟨h.1, h.2.isPartiallyComputablySided⟩

/-- A function `M : List Bool → ℝ` is `(l, i)`-betting if at every stage `|σ| ≡ i [MOD l]` neither
outcome increases capital (`max (M (σ ++ [false])) (M (σ ++ [true])) ≤ M σ`). -/
def IsLIBetting (l i : ℕ) (M : List Bool → ℝ) : Prop :=
  ∀ σ : List Bool, σ.length ≡ i [MOD l] → max (M (σ ++ [false])) (M (σ ++ [true])) ≤ M σ

/-- Definitional unfolding of `IsLIBetting`. -/
lemma isLIBetting_def (l i : ℕ) (M : List Bool → ℝ) :
    IsLIBetting l i M = ∀ σ : List Bool,
      σ.length ≡ i [MOD l] → max (M (σ ++ [false])) (M (σ ++ [true])) ≤ M σ := by rfl

/-- Logical characterization of `IsLIBetting`. -/
@[simp, grind =] lemma isLIBetting_iff {l i : ℕ} {M : List Bool → ℝ} :
    IsLIBetting l i M ↔ ∀ σ : List Bool,
      σ.length ≡ i [MOD l] → max (M (σ ++ [false])) (M (σ ++ [true])) ≤ M σ := Iff.rfl

/-- Nonnegative scaling preserves `IsLIBetting`. -/
lemma IsLIBetting.const_mul {l i : ℕ} {M : List Bool → ℝ} (h : IsLIBetting l i M)
    {c : ℝ} (hc : 0 ≤ c) :
    IsLIBetting l i (fun σ ↦ c * M σ) := by
  intro σ hmod
  rw [← mul_max_of_nonneg _ _ hc]
  exact mul_le_mul_of_nonneg_left (h σ hmod) hc

/-- Shifted residue index `(i + l - ρ.length % l) % l` lies strictly below `l` when `0 < l`. -/
private lemma shiftedModIndex_lt {l : ℕ} (hl : 0 < l) (i : ℕ) (ρ : List Bool) :
    (i + l - ρ.length % l) % l < l :=
  Nat.mod_lt _ hl

/-- Prefix-shifting an `(l, i)`-betting function (`0 < l`) by `ρ` yields an
`(l, (i + l - ρ.length % l) % l)`-betting function. -/
theorem IsLIBetting.shift {l i : ℕ} (hl : 0 < l) {M : List Bool → ℝ}
    (h : IsLIBetting l i M) (ρ : List Bool) :
    IsLIBetting l ((i + l - ρ.length % l) % l) (fun σ ↦ M (ρ ++ σ)) := by
  intro σ hmod
  have hrmod : ρ.length % l < l := Nat.mod_lt _ hl
  have hcongr : (ρ ++ σ).length ≡ i [MOD l] := by
    rw [List.length_append]
    have h₁ : ρ.length + σ.length ≡ ρ.length % l + (i + l - ρ.length % l) [MOD l] :=
      (Nat.ModEq.symm (Nat.mod_modEq ρ.length l)).add
        (hmod.trans (Nat.mod_modEq (i + l - ρ.length % l) l))
    have h₂ : ρ.length % l + (i + l - ρ.length % l) = i + l := by omega
    rw [h₂] at h₁
    exact h₁.trans (by simp [Nat.ModEq])
  simpa only [List.append_assoc] using h (ρ ++ σ) hcongr

/-- A *muchgale* is a left-c.e. tree supermartingale that is `(l, i)`-betting for some `i < l`. -/
def IsMuchgale (M : List Bool → ℝ) : Prop :=
  IsCESupermartingale M ∧ ∃ l : ℕ, ∃ i < l, IsLIBetting l i M

/-- Definitional unfolding of `IsMuchgale`. -/
lemma isMuchgale_def (M : List Bool → ℝ) :
    IsMuchgale M = (IsCESupermartingale M ∧ ∃ l : ℕ, ∃ i < l, IsLIBetting l i M) := by rfl

/-- Logical characterization of `IsMuchgale`. -/
@[simp, grind =] lemma isMuchgale_iff {M : List Bool → ℝ} :
    IsMuchgale M ↔ IsCESupermartingale M ∧ ∃ l : ℕ, ∃ i < l, IsLIBetting l i M := by rfl

section Benchmarks

private def benchSidedRat (b : Bool) : List Bool → ℚ
  | [] => 1
  | c :: _ => if c = b then 2 else 0

private lemma primrec_benchSidedRat (b : Bool) : Primrec (benchSidedRat b) := by
  refine (Primrec.list_casesOn Primrec.id (Primrec.const (1 : ℚ))
    (Primrec.ite (Primrec.eq.comp (Primrec.fst.comp Primrec.snd) (Primrec.const b))
      (Primrec.const (2 : ℚ)) (Primrec.const (0 : ℚ))).to₂).of_eq fun σ ↦ ?_
  cases σ <;> simp [benchSidedRat]

/-- Non-vacuity and separation benchmark: for each `b : Bool`, there exists a left-c.e. martingale
that is everywhere `b`-sided (hence `IsSingleSidedCESupermartingale`) and not `(!b)`-sided. -/
theorem exists_isISided_isCEMartingale_not_neg (b : Bool) :
    ∃ M : List Bool → ℝ, IsCEMartingale M ∧ IsISided b M ∧ ¬ IsISided (!b) M := by
  refine ⟨fun σ ↦ (benchSidedRat b σ : ℝ), ⟨⟨fun σ ↦ ?_, fun σ ↦ ?_⟩,
    isLeftCE_ratCast.comp (primrec_benchSidedRat b).to_comp⟩, fun σ ↦ ?_, ?_⟩
  · cases σ with
    | nil => norm_num [benchSidedRat]
    | cons c _ => by_cases h : c = b <;> simp [benchSidedRat, h]
  · cases σ with
    | nil => cases b <;> norm_num [benchSidedRat]
    | cons c _ => by_cases h : c = b <;> simp [benchSidedRat, h]; ring
  · cases σ with
    | nil => cases b <;> norm_num [benchSidedRat]
    | cons c _ => by_cases h : c = b <;> simp [benchSidedRat, h]
  · intro hneg
    have h0 := hneg []
    cases b <;> norm_num [IsSidedAt, benchSidedRat] at h0

private def benchKasterChoice : List Bool → Option Bool
  | [false] => some false
  | [true] => some true
  | _ => none

private def benchKasterRat : List Bool → ℚ
  | [] => 1
  | [_] => 1
  | b₁ :: b₂ :: _ => if b₁ = b₂ then 2 else 0

private lemma primrec_benchKasterChoice : Primrec benchKasterChoice := by
  have h1 : Primrec (fun p : Bool × List Bool ↦
      if p.2 = [] then some p.1 else (none : Option Bool)) :=
    Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const ([] : List Bool)))
      (Primrec.option_some.comp Primrec.fst) (Primrec.const none)
  refine (Primrec.list_casesOn Primrec.id (Primrec.const none)
    (h1.comp Primrec.snd).to₂).of_eq fun σ ↦ ?_
  rcases σ with _ | ⟨b₁, _ | ⟨b₂, τ⟩⟩
  · rfl
  · cases b₁ <;> simp [benchKasterChoice]
  · simp [benchKasterChoice]

private lemma primrec_benchKasterRat : Primrec benchKasterRat := by
  have hinner : Primrec (fun p : Bool × List Bool ↦
      List.casesOn (motive := fun _ ↦ ℚ) p.2 (1 : ℚ) (fun b₂ _ ↦ if p.1 = b₂ then 2 else 0)) :=
    Primrec.list_casesOn Primrec.snd (Primrec.const (1 : ℚ))
      (Primrec.ite (Primrec.eq.comp (Primrec.fst.comp Primrec.fst)
        (Primrec.fst.comp Primrec.snd)) (Primrec.const (2 : ℚ)) (Primrec.const (0 : ℚ))).to₂
  refine (Primrec.list_casesOn Primrec.id (Primrec.const (1 : ℚ))
    (hinner.comp Primrec.snd).to₂).of_eq fun σ ↦ ?_
  rcases σ with _ | ⟨b₁, _ | ⟨b₂, τ⟩⟩ <;> simp [benchKasterRat]

/-- Strict separation between single-sided left-c.e. supermartingales and kastergales: there exists
a kastergale (in fact a computable martingale) that is not single-sided. -/
theorem exists_isKastergale_not_isSingleSided :
    ∃ M : List Bool → ℝ, IsKastergale M ∧ ¬ IsSingleSided M := by
  let M : List Bool → ℝ := fun σ ↦ (benchKasterRat σ : ℝ)
  have hmart : IsMartingale M := by
    refine ⟨fun σ ↦ ?_, fun σ ↦ ?_⟩
    · rcases σ with _ | ⟨b₁, _ | ⟨b₂, τ⟩⟩
      · norm_num [M, benchKasterRat]
      · norm_num [M, benchKasterRat]
      · by_cases h : b₁ = b₂ <;> simp [M, benchKasterRat, h]
    · rcases σ with _ | ⟨b₁, _ | ⟨b₂, τ⟩⟩
      · norm_num [M, benchKasterRat]
      · cases b₁ <;> norm_num [M, benchKasterRat]
      · by_cases h : b₁ = b₂ <;> simp [M, benchKasterRat, h]; ring
  have hce : IsLeftCE M := isLeftCE_ratCast.comp primrec_benchKasterRat.to_comp
  have hpart : Partrec (fun σ ↦ Part.ofOption (benchKasterChoice σ)) :=
    Computable.ofOption primrec_benchKasterChoice.to_comp
  have hopt : IsOptSided benchKasterChoice M := by
    rw [isOptSided_iff]
    intro σ
    rcases σ with _ | ⟨b₁, _ | ⟨b₂, τ⟩⟩
    · norm_num [benchKasterChoice, M, benchKasterRat]
    · cases b₁ <;> norm_num [benchKasterChoice, M, benchKasterRat]
    · simp [benchKasterChoice, M, benchKasterRat]
  refine ⟨M, ⟨⟨hmart.isSupermartingale, hce⟩,
    ⟨_, hpart, hopt⟩⟩, ?_⟩
  rw [isSingleSided_iff]
  rintro ⟨b, hb⟩
  cases b
  · have h := hb [true]
    norm_num [IsSidedAt, M, benchKasterRat] at h
  · have h := hb [false]
    norm_num [IsSidedAt, M, benchKasterRat] at h

private def benchMuchgaleRat : List Bool → ℚ
  | [] => 1
  | [_] => 1
  | _ :: b₂ :: _ => if b₂ = false then 2 else 0

private lemma primrec_benchMuchgaleRat : Primrec benchMuchgaleRat := by
  have hinner : Primrec (fun p : Bool × List Bool ↦
      List.casesOn (motive := fun _ ↦ ℚ) p.2 (1 : ℚ) (fun b₂ _ ↦ if b₂ = false then 2 else 0)) :=
    Primrec.list_casesOn Primrec.snd (Primrec.const (1 : ℚ))
      (Primrec.ite (Primrec.eq.comp (Primrec.fst.comp Primrec.snd) (Primrec.const false))
        (Primrec.const (2 : ℚ)) (Primrec.const (0 : ℚ))).to₂
  refine (Primrec.list_casesOn Primrec.id (Primrec.const (1 : ℚ))
    (hinner.comp Primrec.snd).to₂).of_eq fun σ ↦ ?_
  rcases σ with _ | ⟨b₁, _ | ⟨b₂, τ⟩⟩ <;> simp [benchMuchgaleRat]

/-- Non-vacuity and separation benchmark for muchgales: there exists a left-c.e. martingale that is
`(2, 0)`-betting (hence `IsMuchgale`) and not `(2, 1)`-betting. -/
theorem exists_isMuchgale_two_zero_not_two_one :
    ∃ M : List Bool → ℝ,
      IsCEMartingale M ∧ IsMuchgale M ∧ IsLIBetting 2 0 M ∧ ¬ IsLIBetting 2 1 M := by
  let M : List Bool → ℝ := fun σ ↦ (benchMuchgaleRat σ : ℝ)
  have hmart : IsMartingale M := by
    refine ⟨fun σ ↦ ?_, fun σ ↦ ?_⟩
    · rcases σ with _ | ⟨b₁, _ | ⟨b₂, τ⟩⟩
      · norm_num [M, benchMuchgaleRat]
      · norm_num [M, benchMuchgaleRat]
      · cases b₂ <;> norm_num [M, benchMuchgaleRat]
    · rcases σ with _ | ⟨b₁, _ | ⟨b₂, τ⟩⟩
      · norm_num [M, benchMuchgaleRat]
      · norm_num [M, benchMuchgaleRat]
      · cases b₂ <;> simp [M, benchMuchgaleRat]; norm_num
  have hce : IsLeftCE M := isLeftCE_ratCast.comp primrec_benchMuchgaleRat.to_comp
  have hli : IsLIBetting 2 0 M := by
    intro σ hmod
    rcases σ with _ | ⟨b₁, _ | ⟨b₂, τ⟩⟩
    · norm_num [M, benchMuchgaleRat]
    · exfalso; change 1 % 2 = 0 % 2 at hmod; omega
    · cases b₂ <;> simp [M, benchMuchgaleRat]
  have hnli : ¬ IsLIBetting 2 1 M := by
    intro h1
    have h := h1 [false] rfl
    norm_num [M, benchMuchgaleRat] at h
  exact ⟨M, ⟨hmart, hce⟩, ⟨⟨hmart.isSupermartingale, hce⟩, 2, 0, by omega, hli⟩, hli, hnli⟩

end Benchmarks

end Papers.arxiv_2112_14416
