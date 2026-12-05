module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vasyli A. Chupordia, Leonid A. Kurdachenko,
   Igor Ya. Subbotin, "On Leibniz algebras with maximal cyclic subalgebras", arXiv:2104.03371v1,
   https://arxiv.org/abs/2104.03371. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.NonAssociative.Leibniz.CentralSeries
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Cyclic Leibniz Algebras, Left Normed Commutators, Proposition 1, and Lemma 1

This module formalizes the introductory identities of Section 1 and the cyclic subalgebra theory
of Section 2 (through Lemma 1) of Vasyli A. Chupordia, Leonid A. Kurdachenko, and
Igor Ya. Subbotin, *"On Leibniz algebras with maximal cyclic subalgebras"* (`arXiv:2104.03371v1`).

## Main declarations

- `Papers.arxiv_2104_03371.left_leibniz_sub`, `Papers.arxiv_2104_03371.left_leibniz_add`:
  the two forms of the left Leibniz identity from Section 1 (`main.tex`, lines 68–72).
- `Papers.arxiv_2104_03371.leibnizKernel_le_iff_quotient_lie`: ideal criterion for a quotient
  `L ⧸ H` to be a Lie algebra (`main.tex`, lines 145–152).
- `Papers.arxiv_2104_03371.IsNilpotent`, `Papers.arxiv_2104_03371.IsNilpotentOfClass`,
  `Papers.arxiv_2104_03371.nilpotencyClass`: nilpotency and nilpotency class `\textbf{ncl}(L)`
  of a left Leibniz algebra (`main.tex`, lines 174–184).
- `Papers.arxiv_2104_03371.ln`, `Papers.arxiv_2104_03371.cyclicSubalgebra`,
  `Papers.arxiv_2104_03371.IsCyclicSubalgebra`, `Papers.arxiv_2104_03371.IsCyclicLeibniz`,
  `Papers.arxiv_2104_03371.BracketWord`: left normed commutators `\textbf{ln}_k(a)`, cyclic
  subalgebras `\langle a \rangle`, and formal non-associative bracketings (`main.tex`,
  lines 185–211).
- `Papers.arxiv_2104_03371.prop1_i` through `Papers.arxiv_2104_03371.prop1_vii`:
  Proposition 1 (i)–(vii) on properties of `\textbf{ln}_k(a)` and `\langle a \rangle`
  (`main.tex`, lines 194–211).
- `Papers.arxiv_2104_03371.lemma1_finrank_eq_one`: Lemma 1 (``, `main.tex`,
  lines 219–225) proving that a nontrivial left Leibniz algebra without proper nonzero subalgebras
  has dimension `1` and is a cyclic Lie algebra.
-/

@[expose] public section

namespace Papers.arxiv_2104_03371

open scoped BigOperators

universe u v

/-! ### Section 1 & Section 2: Basic Left Leibniz Identities, Kernel, and Centers -/

section BasicIdentities

variable {F : Type u} {L : Type v} [CommRing F] [LeftLeibnizRing L] [LeftLeibnizAlgebra F L]

/-- First form of the left Leibniz identity (`main.tex`, line 68):
`[[a, b], c] = [a, [b, c]] - [b, [a, c]]`. -/
theorem left_leibniz_sub (a b c : L) : ⁅⁅a, b⁆, c⁆ = ⁅a, ⁅b, c⁆⁆ - ⁅b, ⁅a, c⁆⁆ := by
  rw [leibniz_lie a b c, add_sub_cancel_right]

/-- Second form of the left Leibniz identity (`main.tex`, line 72):
`[a, [b, c]] = [[a, b], c] + [b, [a, c]]`. -/
theorem left_leibniz_add (a b c : L) : ⁅a, ⁅b, c⁆⁆ = ⁅⁅a, b⁆, c⁆ + ⁅b, ⁅a, c⁆⁆ :=
  leibniz_lie a b c

/-- Diagonal brackets annihilate all elements from the left (`main.tex`, line 151):
`[[a, a], x] = 0` for all `a, x ∈ L`. -/
theorem lie_self_lie_eq_zero (a x : L) : ⁅⁅a, a⁆, x⁆ = 0 :=
  LeftLeibnizRing.lie_self_lie a x

/-- Finite sum in the right argument of a left Leibniz bracket. -/
theorem lie_sum {ι : Type*} (s : Finset ι) (x : L) (f : ι → L) :
    ⁅x, ∑ i ∈ s, f i⁆ = ∑ i ∈ s, ⁅x, f i⁆ :=
  map_sum (LeftLeibnizAlgebra.leftMul ℤ L x) f s

/-- Finite sum in the left argument of a left Leibniz bracket. -/
theorem sum_lie {ι : Type*} (s : Finset ι) (f : ι → L) (y : L) :
    ⁅∑ i ∈ s, f i, y⁆ = ∑ i ∈ s, ⁅f i, y⁆ :=
  map_sum ((LeftLeibnizAlgebra.bracketBil ℤ L).flip y) f s

/-- If `H` is a two-sided ideal of `L`, then all diagonal brackets vanish in `L ⧸ H` (so `L ⧸ H`
is a Lie algebra) if and only if `\textbf{Leib}(L) ≤ H` (`main.tex`, line 145). -/
theorem leibnizKernel_le_iff_quotient_lie (H : LeftLeibnizIdeal F L) :
    LeftLeibnizAlgebra.leibnizKernel F L ≤ H.toSubmodule ↔ ∀ q : L ⧸ H, ⁅q, q⁆ = 0 := by
  rw [LeftLeibnizAlgebra.leibnizKernel_def, Submodule.span_le, Set.range_subset_iff]
  refine ⟨fun h q ↦ ?_, fun h a ↦ ?_⟩
  · obtain ⟨a, rfl⟩ := H.mkQ_surjective q
    rw [← H.mkQ.map_lie, H.mkQ_eq_zero_iff]
    exact h a
  · have hq := h (H.mkQ a)
    rwa [← H.mkQ.map_lie, H.mkQ_eq_zero_iff] at hq

/-- Since `\textbf{Leib}(L) ≤ \zeta^{left}(L)`, the quotient `L ⧸ \zeta^{left}(L)` is a Lie ring
(`main.tex`, line 165). -/
@[instance_reducible]
def lieRingQuotientLeftCenter : LieRing (L ⧸ LeftLeibnizAlgebra.leftCenter F L) :=
  LeftLeibnizIdeal.Quotient.toLieRingOfQuotient LeftLeibnizAlgebra.leibnizKernel_le_leftCenter

/-- The quotient `L ⧸ \zeta^{left}(L)` is a Lie algebra over `F` (`main.tex`, line 165). -/
@[instance_reducible]
def lieAlgebraQuotientLeftCenter :
    @LieAlgebra F (L ⧸ LeftLeibnizAlgebra.leftCenter F L) _ lieRingQuotientLeftCenter :=
  LeftLeibnizIdeal.Quotient.toLieAlgebraOfQuotient LeftLeibnizAlgebra.leibnizKernel_le_leftCenter

end BasicIdentities

/-! ### Lower Central Series, Nilpotency, and Nilpotency Class `\textbf{ncl}(L)` -/

section Nilpotency

variable (F : Type u) (L : Type v) [CommRing F] [LeftLeibnizRing L] [LeftLeibnizAlgebra F L]

/-- A left Leibniz algebra `L` is nilpotent if `\gamma_{k + 1}(L) = \langle 0 \rangle` (equivalently
`\zeta_k(L) = L`) for some `k : ℕ` (`main.tex`, line 183). -/
def IsNilpotent : Prop :=
  ∃ k : ℕ, LeftLeibnizAlgebra.lowerCentralSeries F L ((k + 1 : ℕ) : Ordinal.{v}) = ⊥

/-- Definitional expansion of `IsNilpotent F L`. -/
theorem isNilpotent_def :
    IsNilpotent F L =
      ∃ k : ℕ, LeftLeibnizAlgebra.lowerCentralSeries F L ((k + 1 : ℕ) : Ordinal.{v}) = ⊥ := rfl

/-- Characterization of `IsNilpotent F L` via the upper central series `\zeta_k(L) = L`
(`main.tex`, line 183). -/
theorem isNilpotent_iff_exists_upperCentralSeries_eq_top :
    IsNilpotent F L ↔ ∃ k : ℕ, LeftLeibnizAlgebra.upperCentralSeries F L (k : Ordinal.{v}) = ⊤ := by
  unfold IsNilpotent
  refine exists_congr fun k ↦ ?_
  exact LeftLeibnizAlgebra.lowerDCentralSeries_eq_bot_iff_upperDCentralSeries_eq_top L
    (LeftLeibnizAlgebra.adSubalgebra F L) le_rfl k

/-- A left Leibniz algebra `L` is nilpotent of nilpotency class `c` if `\gamma_{c + 1}(L) = ⊥` and
`\gamma_c(L) ≠ ⊥` (`main.tex`, lines 183–184). -/
def IsNilpotentOfClass (c : ℕ) : Prop :=
  LeftLeibnizAlgebra.lowerCentralSeries F L ((c + 1 : ℕ) : Ordinal.{v}) = ⊥ ∧
    LeftLeibnizAlgebra.lowerCentralSeries F L (c : Ordinal.{v}) ≠ ⊥

/-- Definitional expansion of `IsNilpotentOfClass F L c`. -/
theorem isNilpotentOfClass_def (c : ℕ) :
    IsNilpotentOfClass F L c =
      (LeftLeibnizAlgebra.lowerCentralSeries F L ((c + 1 : ℕ) : Ordinal.{v}) = ⊥ ∧
        LeftLeibnizAlgebra.lowerCentralSeries F L (c : Ordinal.{v}) ≠ ⊥) := rfl

/-- The nilpotency class `\textbf{ncl}(L)` of a left Leibniz algebra `L`, defined as the smallest
`c : ℕ` such that `\gamma_{c + 1}(L) = ⊥` (`main.tex`, line 184). -/
noncomputable def nilpotencyClass : ℕ :=
  sInf {c : ℕ | LeftLeibnizAlgebra.lowerCentralSeries F L ((c + 1 : ℕ) : Ordinal.{v}) = ⊥}

/-- Definitional formula for `nilpotencyClass F L`. -/
theorem nilpotencyClass_def :
    nilpotencyClass F L =
      sInf {c : ℕ | LeftLeibnizAlgebra.lowerCentralSeries F L ((c + 1 : ℕ) : Ordinal.{v}) = ⊥} :=
  rfl

variable {F L}

/-- If `L` is nilpotent of class `c`, then `L` is nilpotent. -/
theorem IsNilpotentOfClass.isNilpotent {c : ℕ} (h : IsNilpotentOfClass F L c) :
    IsNilpotent F L := ⟨c, h.1⟩

/-- If `L` is nilpotent, `\gamma_{\text{ncl}(L) + 1}(L) = ⊥`. -/
theorem lowerCentralSeries_nilpotencyClass_succ_eq_bot (h : IsNilpotent F L) :
    LeftLeibnizAlgebra.lowerCentralSeries F L
      ((nilpotencyClass F L + 1 : ℕ) : Ordinal.{v}) = ⊥ := by
  have hne : {c : ℕ |
      LeftLeibnizAlgebra.lowerCentralSeries F L ((c + 1 : ℕ) : Ordinal.{v}) = ⊥}.Nonempty := h
  exact Nat.sInf_mem hne

/-- If `\gamma_{k + 1}(L) = ⊥`, then `nilpotencyClass F L ≤ k`. -/
theorem nilpotencyClass_le_of_lowerCentralSeries_succ_eq_bot {k : ℕ}
    (hk : LeftLeibnizAlgebra.lowerCentralSeries F L ((k + 1 : ℕ) : Ordinal.{v}) = ⊥) :
    nilpotencyClass F L ≤ k :=
  Nat.sInf_le hk

/-- For any positive integer `c ≥ 1`, `IsNilpotentOfClass F L c` holds if and only if `L` is
nilpotent and `nilpotencyClass F L = c`. -/
theorem isNilpotentOfClass_iff_nilpotencyClass_eq {c : ℕ} (hc : 1 ≤ c) :
    IsNilpotentOfClass F L c ↔ IsNilpotent F L ∧ nilpotencyClass F L = c := by
  constructor
  · rintro ⟨hbot, hne⟩
    refine ⟨⟨c, hbot⟩, le_antisymm (Nat.sInf_le hbot) (le_of_not_gt fun hlt ↦ hne ?_)⟩
    have hmem : LeftLeibnizAlgebra.lowerCentralSeries F L
        ((nilpotencyClass F L + 1 : ℕ) : Ordinal.{v}) = ⊥ :=
      lowerCentralSeries_nilpotencyClass_succ_eq_bot ⟨c, hbot⟩
    have hle : ((nilpotencyClass F L + 1 : ℕ) : Ordinal.{v}) ≤ (c : Ordinal.{v}) := by
      exact_mod_cast Nat.succ_le_of_lt hlt
    exact eq_bot_iff.mpr ((LeftLeibnizAlgebra.lowerDCentralSeries_antitone L _ hle).trans hmem.le)
  · rintro ⟨hnil, heq⟩
    subst heq
    have hbot := lowerCentralSeries_nilpotencyClass_succ_eq_bot hnil
    refine ⟨hbot, fun hzero ↦ ?_⟩
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hc
    have hzero' : LeftLeibnizAlgebra.lowerCentralSeries F L ((m + 1 : ℕ) : Ordinal.{v}) = ⊥ := by
      rwa [← hm]
    have hle : nilpotencyClass F L ≤ m :=
      nilpotencyClass_le_of_lowerCentralSeries_succ_eq_bot hzero'
    omega

end Nilpotency

/-! ### Left Normed Commutators `\textbf{ln}_k(a)`, Cyclic Subalgebras, and Proposition 1 -/

section LeftNormedCommutators

variable {F : Type u} {L : Type v} [CommRing F] [LeftLeibnizRing L] [LeftLeibnizAlgebra F L]

/-- The `1`-indexed left normed commutator `\textbf{ln}_k(a)` of an element `a ∈ L` (`main.tex`,
line 187): `\textbf{ln}_1(a) = a`, `\textbf{ln}_2(a) = [a, a]`, and
`\textbf{ln}_{k + 1}(a) = [a, \textbf{ln}_k(a)]` for `k ≥ 1` (with `\textbf{ln}_0(a) = 0`). -/
def ln : ℕ → L → L
  | 0, _ => 0
  | 1, a => a
  | k + 2, a => ⁅a, ln (k + 1) a⁆

@[simp] theorem ln_zero (a : L) : ln 0 a = 0 := rfl

@[simp] theorem ln_one (a : L) : ln 1 a = a := rfl

@[simp] theorem ln_two (a : L) : ln 2 a = ⁅a, a⁆ := rfl

/-- Recursive step `\textbf{ln}_{k + 1}(a) = [a, \textbf{ln}_k(a)]` for `k ≥ 1` (`main.tex`,
line 187). -/
@[simp] theorem ln_succ_of_pos {k : ℕ} (hk : 1 ≤ k) (a : L) :
    ln (k + 1) a = ⁅a, ln k a⁆ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rfl

/-- Coercion from a left Leibniz subalgebra commutes with `ln k`. -/
@[simp] theorem coe_ln_subalgebra (K : LeftLeibnizSubalgebra F L) (a : ↥K) (k : ℕ) :
    ((ln k a : ↥K) : L) = ln k (a : L) := by
  rcases k with _ | k
  · rfl
  · induction k with
    | zero => rfl
    | succ k ih =>
      have hk1 : 1 ≤ k + 1 := Nat.succ_le_succ (Nat.zero_le k)
      rw [ln_succ_of_pos hk1, ln_succ_of_pos hk1, LeftLeibnizSubalgebra.coe_bracket, ih]

/-- For every `k ≥ 1`, `\textbf{ln}_k(a) ∈ \gamma_k(L)`. -/
theorem ln_mem_lowerCentralSeries {k : ℕ} (hk : 1 ≤ k) (a : L) :
    ln k a ∈ LeftLeibnizAlgebra.lowerCentralSeries F L (k : Ordinal.{v}) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hk; clear hk
  induction d with
  | zero =>
    rw [zero_add, Nat.cast_one, LeftLeibnizAlgebra.lowerCentralSeries_one]
    trivial
  | succ d ih =>
    have hd1 : 1 ≤ d + 1 := Nat.succ_le_succ (Nat.zero_le d)
    have hord : (1 : Ordinal.{v}) ≤ ((d + 1 : ℕ) : Ordinal.{v}) := by exact_mod_cast hd1
    rw [show d + 1 + 1 = (d + 1) + 1 from rfl, Nat.cast_add_one (d + 1),
      LeftLeibnizAlgebra.lowerCentralSeries_add_one hord, ln_succ_of_pos hd1]
    exact LeftLeibnizAlgebra.lie_mem_bracketSubmodule Submodule.mem_top ih

/-- If `\textbf{ln}_k(a) = 0` for some `k ≥ 1`, then `\textbf{ln}_m(a) = 0` for all `m ≥ k`. -/
theorem ln_eq_zero_of_ge {k m : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m) {a : L} (h0 : ln k a = 0) :
    ln m a = 0 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkm
  induction d with
  | zero => simpa using h0
  | succ d ih =>
    have hkd : 1 ≤ k + d := hk.trans (Nat.le_add_right k d)
    rw [← add_assoc, ln_succ_of_pos hkd, ih (Nat.le_add_right k d), LeftLeibnizRing.lie_zero]

/-- For every `k > 1`, `\textbf{ln}_k(a)` lies in the Leibniz kernel `\textbf{Leib}(L)`. -/
theorem ln_mem_leibnizKernel {k : ℕ} (hk : 1 < k) (a : L) :
    ln k a ∈ LeftLeibnizAlgebra.leibnizKernel F L := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  induction m with
  | zero => exact LeftLeibnizAlgebra.lie_self_mem_leibnizKernel a
  | succ m ih =>
    change ⁅a, ln (m + 2) a⁆ ∈ LeftLeibnizAlgebra.leibnizKernel F L
    exact LeftLeibnizAlgebra.lie_mem_leibnizKernel_right a (ih (by omega))

/-- For every `k > 1`, `\textbf{ln}_k(a)` lies in the left center `\zeta^{left}(L)`, so
`[\textbf{ln}_k(a), x] = 0` for all `x ∈ L`. -/
theorem lie_ln_left_eq_zero {k : ℕ} (hk : 1 < k) (a x : L) : ⁅ln k a, x⁆ = 0 :=
  LeftLeibnizAlgebra.lie_eq_zero_of_mem_leibnizKernel (ln_mem_leibnizKernel (F := ℤ) hk a) x

/-- **Proposition 1 (i)** (`main.tex`, line 197):
`[\textbf{ln}_k(a), \textbf{ln}_j(a)] = 0` whenever `k > 1` (for all `j : ℕ`, generalizing `j ≥ 1`);
in particular `[\textbf{ln}_k(a), a] = 0`. -/
theorem prop1_i (a : L) {k j : ℕ} (hk : 1 < k) :
    ⁅ln k a, ln j a⁆ = 0 ∧ ⁅ln k a, a⁆ = 0 :=
  ⟨lie_ln_left_eq_zero hk a (ln j a), lie_ln_left_eq_zero hk a a⟩

/-- Bracket of two left normed commutators `\textbf{ln}_k(a)` and `\textbf{ln}_j(a)` (`k, j ≥ 1`):
equals `\textbf{ln}_{j + 1}(a)` if `k = 1`, and `0` if `k > 1`. -/
theorem lie_ln_ln (a : L) {k j : ℕ} (hk : 1 ≤ k) (hj : 1 ≤ j) :
    ⁅ln k a, ln j a⁆ = if k = 1 then ln (j + 1) a else 0 := by
  split_ifs with h1
  · subst h1; rw [ln_one, ← ln_succ_of_pos hj]
  · exact (prop1_i a (lt_of_le_of_ne hk (Ne.symm h1))).1

/-- Formal non-associative bracket trees in a single generator, representing arbitrary bracketings
of `k` copies of an element `a` (`main.tex`, line 199). -/
inductive BracketWord : Type
  | leaf : BracketWord
  | node : BracketWord → BracketWord → BracketWord
  deriving DecidableEq

namespace BracketWord

/-- Number of copies of the generator in a `BracketWord`. -/
def weight : BracketWord → ℕ
  | leaf => 1
  | node t₁ t₂ => t₁.weight + t₂.weight

/-- Every `BracketWord` has weight at least `1`. -/
theorem one_le_weight (t : BracketWord) : 1 ≤ t.weight := by
  induction t with
  | leaf => exact le_rfl
  | node t₁ t₂ ih₁ _ => exact ih₁.trans (Nat.le_add_right _ _)

/-- A `BracketWord` has weight `1` if and only if it is `leaf`. -/
theorem weight_eq_one_iff {t : BracketWord} : t.weight = 1 ↔ t = leaf := by
  cases t with
  | leaf => simp [weight]
  | node t₁ t₂ =>
    simp only [weight, reduceCtorEq, iff_false]
    have h₁ := t₁.one_le_weight
    have h₂ := t₂.one_le_weight
    omega

/-- Evaluates a `BracketWord` on an element `a : L`. -/
def eval (a : L) : BracketWord → L
  | leaf => a
  | node t₁ t₂ => ⁅t₁.eval a, t₂.eval a⁆

/-- Evaluating any `BracketWord` `t` on `a` yields either `\textbf{ln}_{t.\text{weight}}(a)` or
`0`. -/
theorem eval_eq_ln_or_zero (a : L) (t : BracketWord) :
    t.eval a = ln t.weight a ∨ t.eval a = 0 := by
  induction t with
  | leaf => left; rfl
  | node t₁ t₂ ih₁ ih₂ =>
    rcases ih₁ with h₁ | h₁
    · rcases eq_or_lt_of_le t₁.one_le_weight with hw₁ | hw₁
      · have ht₁ : t₁ = leaf := weight_eq_one_iff.mp hw₁.symm
        subst ht₁
        rcases ih₂ with h₂ | h₂
        · left
          change ⁅a, t₂.eval a⁆ = ln (1 + t₂.weight) a
          rw [h₂, add_comm 1 t₂.weight, ln_succ_of_pos t₂.one_le_weight]
        · right
          change ⁅a, t₂.eval a⁆ = 0
          rw [h₂, LeftLeibnizRing.lie_zero]
      · right
        change ⁅t₁.eval a, t₂.eval a⁆ = 0
        rw [h₁, lie_ln_left_eq_zero hw₁]
    · right
      change ⁅t₁.eval a, t₂.eval a⁆ = 0
      rw [h₁, LeftLeibnizRing.zero_lie]

end BracketWord

/-- **Proposition 1 (ii)** (`main.tex`, line 199):
Every non-zero product of `k` copies of an element `a` with any bracketing coincides with
`\textbf{ln}_k(a)`. -/
theorem prop1_ii (a : L) (t : BracketWord) {k : ℕ} (hk : t.weight = k) (hne : t.eval a ≠ 0) :
    t.eval a = ln k a := by
  subst hk
  exact (t.eval_eq_ln_or_zero a).resolve_right hne

variable (F) in
/-- The cyclic left Leibniz subalgebra `\langle a \rangle` of `L` generated by `a ∈ L`
(`main.tex`, line 201). -/
def cyclicSubalgebra (a : L) : LeftLeibnizSubalgebra F L :=
  sInf {K : LeftLeibnizSubalgebra F L | a ∈ K}

/-- The generator `a` belongs to `cyclicSubalgebra F a`. -/
theorem self_mem_cyclicSubalgebra (a : L) : a ∈ cyclicSubalgebra F a := by
  rw [cyclicSubalgebra, ← SetLike.mem_coe, LeftLeibnizSubalgebra.coe_sInf, Set.mem_iInter₂]
  intro K hK
  exact hK

/-- `cyclicSubalgebra F a ≤ K` if and only if `a ∈ K`. -/
theorem cyclicSubalgebra_le_iff {a : L} {K : LeftLeibnizSubalgebra F L} :
    cyclicSubalgebra F a ≤ K ↔ a ∈ K :=
  ⟨fun h ↦ h (self_mem_cyclicSubalgebra a), fun h ↦ sInf_le h⟩

/-- Every left normed commutator `\textbf{ln}_k(a)` belongs to `cyclicSubalgebra F a`. -/
theorem ln_mem_cyclicSubalgebra (a : L) (k : ℕ) : ln k a ∈ cyclicSubalgebra F a := by
  rcases k with _ | k
  · exact zero_mem _
  · induction k with
    | zero => exact self_mem_cyclicSubalgebra a
    | succ k ih =>
      rw [ln_succ_of_pos (Nat.succ_le_succ (Nat.zero_le k))]
      exact (cyclicSubalgebra F a).lie_mem (self_mem_cyclicSubalgebra a) ih

variable (F) in
/-- The `F`-submodule of `L` spanned by `\{\textbf{ln}_t(a) \mid t ≥ k\}`. -/
def lnTailSpan (k : ℕ) (a : L) : Submodule F L :=
  Submodule.span F {x : L | ∃ t ≥ k, ln t a = x}

theorem lnTailSpan_def (k : ℕ) (a : L) :
    lnTailSpan F k a = Submodule.span F {x : L | ∃ t ≥ k, ln t a = x} := rfl

theorem ln_mem_lnTailSpan {k t : ℕ} (hkt : k ≤ t) (a : L) :
    ln t a ∈ lnTailSpan F k a :=
  Submodule.subset_span ⟨t, hkt, rfl⟩

theorem lnTailSpan_antitone (a : L) : Antitone (fun k ↦ lnTailSpan F k a) :=
  fun _ _ h ↦ Submodule.span_mono fun _ ⟨t, ht, hx⟩ ↦ ⟨t, h.trans ht, hx⟩

theorem bracketSubmodule_lnTailSpan_one_lnTailSpan (a : L) {k : ℕ} (hk : 1 ≤ k) :
    LeftLeibnizAlgebra.bracketSubmodule F L (lnTailSpan F 1 a) (lnTailSpan F k a) =
      lnTailSpan F (k + 1) a := by
  refine le_antisymm ?_ ?_
  · rw [LeftLeibnizAlgebra.bracketSubmodule_le_iff]
    intro u hu v hv
    induction hu using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨m, hm, rfl⟩ := h
      induction hv using Submodule.span_induction with
      | mem _ h' =>
        obtain ⟨t, ht, rfl⟩ := h'
        rw [lie_ln_ln a hm (hk.trans ht)]
        split_ifs
        · exact ln_mem_lnTailSpan (Nat.add_le_add_right ht 1) a
        · exact Submodule.zero_mem _
      | zero => rw [LeftLeibnizRing.lie_zero]; exact Submodule.zero_mem _
      | add _ _ _ _ ha hb => rw [LeftLeibnizRing.lie_add]; exact Submodule.add_mem _ ha hb
      | smul r _ _ ha => rw [LeftLeibnizAlgebra.lie_smul]; exact Submodule.smul_mem _ r ha
    | zero => rw [LeftLeibnizRing.zero_lie]; exact Submodule.zero_mem _
    | add _ _ _ _ ha hb => rw [LeftLeibnizRing.add_lie]; exact Submodule.add_mem _ ha hb
    | smul r _ _ ha => rw [LeftLeibnizAlgebra.smul_lie]; exact Submodule.smul_mem _ r ha
  · rw [lnTailSpan, Submodule.span_le]
    rintro _ ⟨t, ht, rfl⟩
    obtain ⟨m, rfl⟩ : ∃ m, t = m + 1 := ⟨t - 1, by omega⟩
    have hm : k ≤ m := by omega
    rw [ln_succ_of_pos (hk.trans hm), ← ln_one a]
    exact LeftLeibnizAlgebra.lie_mem_bracketSubmodule
      (ln_mem_lnTailSpan (le_rfl : 1 ≤ 1) a) (ln_mem_lnTailSpan hm a)

/-- **Proposition 1 (iii)** (`main.tex`, line 201):
The cyclic subalgebra `\langle a \rangle` is generated as a subspace by the elements
`\textbf{ln}_k(a)`, `k ≥ 1`. -/
theorem prop1_iii (a : L) :
    (cyclicSubalgebra F a).toSubmodule =
      Submodule.span F {x : L | ∃ k ≥ 1, ln k a = x} := by
  change (cyclicSubalgebra F a).toSubmodule = lnTailSpan F 1 a
  let S : LeftLeibnizSubalgebra F L :=
    { toSubmodule := lnTailSpan F 1 a
      lie_mem' := fun {x y} hx hy ↦ by
        have hbr : ⁅x, y⁆ ∈
            LeftLeibnizAlgebra.bracketSubmodule F L (lnTailSpan F 1 a) (lnTailSpan F 1 a) :=
          LeftLeibnizAlgebra.lie_mem_bracketSubmodule hx hy
        rw [bracketSubmodule_lnTailSpan_one_lnTailSpan a le_rfl] at hbr
        exact lnTailSpan_antitone a (by omega : 1 ≤ 2) hbr }
  refine le_antisymm ?_ ?_
  · rw [← LeftLeibnizSubalgebra.toSubmodule_mk (lnTailSpan F 1 a) S.lie_mem',
      LeftLeibnizSubalgebra.toSubmodule_le_toSubmodule, cyclicSubalgebra_le_iff]
    simpa using ln_mem_lnTailSpan (F := F) (le_rfl : 1 ≤ 1) a
  · rw [lnTailSpan, Submodule.span_le]
    rintro _ ⟨k, _, rfl⟩
    exact ln_mem_cyclicSubalgebra a k

/-- **Proposition 1 (iv)** (`main.tex`, line 203):
The subalgebra `[\langle a \rangle, \langle a \rangle]` is generated as a subspace by the elements
`\textbf{ln}_k(a)` where `k ≥ 2`. -/
theorem prop1_iv (a : L) :
    LeftLeibnizAlgebra.bracketSubmodule F L
        (cyclicSubalgebra F a).toSubmodule (cyclicSubalgebra F a).toSubmodule =
      Submodule.span F {x : L | ∃ k ≥ 2, ln k a = x} := by
  rw [prop1_iii a]
  exact bracketSubmodule_lnTailSpan_one_lnTailSpan a le_rfl

/-- Mapping a bracket submodule of `↥K` into `L` along `K.incl.toLinearMap` gives the ambient
bracket submodule. -/
theorem map_incl_bracketSubmodule (K : LeftLeibnizSubalgebra F L)
    (U V : Submodule F ↥K) :
    (LeftLeibnizAlgebra.bracketSubmodule F ↥K U V).map K.incl.toLinearMap =
      LeftLeibnizAlgebra.bracketSubmodule F L
        (U.map K.incl.toLinearMap) (V.map K.incl.toLinearMap) := by
  refine le_antisymm ?_ ?_
  · rw [Submodule.map_le_iff_le_comap, LeftLeibnizAlgebra.bracketSubmodule_le_iff]
    intro u hu v hv
    exact LeftLeibnizAlgebra.lie_mem_bracketSubmodule
      (Submodule.mem_map_of_mem hu) (Submodule.mem_map_of_mem hv)
  · rw [LeftLeibnizAlgebra.bracketSubmodule_le_iff]
    rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
    exact ⟨⁅u, v⁆, LeftLeibnizAlgebra.lie_mem_bracketSubmodule hu hv, rfl⟩

/-- Image of `leibnizKernel F ↥(cyclicSubalgebra F a)` in `L` equals
`[\langle a \rangle, \langle a \rangle]`. -/
theorem map_incl_leibnizKernel_cyclicSubalgebra (a : L) :
    (LeftLeibnizAlgebra.leibnizKernel F ↥(cyclicSubalgebra F a)).map
        (cyclicSubalgebra F a).incl.toLinearMap =
      LeftLeibnizAlgebra.bracketSubmodule F L
        (cyclicSubalgebra F a).toSubmodule (cyclicSubalgebra F a).toSubmodule := by
  refine le_antisymm ?_ ?_
  · have hle := LeftLeibnizAlgebra.leibnizKernel_le_derivedIdeal (R := F)
      (L := ↥(cyclicSubalgebra F a))
    refine (Submodule.map_mono hle).trans ?_
    rw [LeftLeibnizAlgebra.derivedIdeal_toSubmodule, map_incl_bracketSubmodule,
      Submodule.map_top, LeftLeibnizSubalgebra.incl_range]
  · rw [prop1_iv a, Submodule.span_le]
    rintro _ ⟨k, hk, rfl⟩
    let aK : ↥(cyclicSubalgebra F a) := ⟨a, self_mem_cyclicSubalgebra a⟩
    have hcoe : (cyclicSubalgebra F a).incl.toLinearMap (ln k aK) = ln k a :=
      coe_ln_subalgebra (cyclicSubalgebra F a) aK k
    rw [← hcoe]
    exact Submodule.mem_map_of_mem (ln_mem_leibnizKernel (F := F) hk aK)

/-- **Proposition 1 (v)** (`main.tex`, line 205):
`[\langle a \rangle, \langle a \rangle] = \textbf{Leib}(\langle a \rangle)`. -/
theorem prop1_v (a : L) :
    (LeftLeibnizAlgebra.derivedIdeal F ↥(cyclicSubalgebra F a)).toSubmodule =
      LeftLeibnizAlgebra.leibnizKernel F ↥(cyclicSubalgebra F a) := by
  apply Submodule.map_injective_of_injective (cyclicSubalgebra F a).incl_injective
  rw [map_incl_leibnizKernel_cyclicSubalgebra, LeftLeibnizAlgebra.derivedIdeal_toSubmodule,
    map_incl_bracketSubmodule, Submodule.map_top, LeftLeibnizSubalgebra.incl_range]

/-- **Proposition 1 (vi)** (`main.tex`, line 207):
For every `k ≥ 1`, the lower central series subalgebra `\gamma_k(\langle a \rangle)` is generated
as a subspace by the elements `\textbf{ln}_t(a)` where `t ≥ k`. -/
theorem prop1_vi (a : L) {k : ℕ} (hk : 1 ≤ k) :
    (LeftLeibnizAlgebra.lowerCentralSeries F ↥(cyclicSubalgebra F a)
        (k : Ordinal.{v})).map (cyclicSubalgebra F a).incl.toLinearMap =
      Submodule.span F {x : L | ∃ t ≥ k, ln t a = x} := by
  change (LeftLeibnizAlgebra.lowerCentralSeries F ↥(cyclicSubalgebra F a)
      (k : Ordinal.{v})).map (cyclicSubalgebra F a).incl.toLinearMap = lnTailSpan F k a
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk; clear hk
  induction m with
  | zero =>
    rw [zero_add, Nat.cast_one, LeftLeibnizAlgebra.lowerCentralSeries_one, Submodule.map_top,
      LeftLeibnizSubalgebra.incl_range, prop1_iii a]
    rfl
  | succ m ih =>
    have hm1 : (1 : Ordinal.{v}) ≤ ((m + 1 : ℕ) : Ordinal.{v}) := by
      exact_mod_cast Nat.succ_le_succ (Nat.zero_le m)
    rw [show m + 1 + 1 = (m + 1) + 1 from rfl, Nat.cast_add_one (m + 1),
      LeftLeibnizAlgebra.lowerCentralSeries_add_one hm1, map_incl_bracketSubmodule,
      Submodule.map_top, LeftLeibnizSubalgebra.incl_range, ih, prop1_iii a]
    exact bracketSubmodule_lnTailSpan_one_lnTailSpan a (Nat.succ_le_succ (Nat.zero_le m))

/-- **Proposition 1 (vii)** (`main.tex`, line 209):
`[\langle a \rangle, \langle a \rangle] ≤ \zeta^{left}(L)`, `[\langle a \rangle, \langle a \rangle]`
is an abelian subalgebra, and `[[x, y], z] = 0` for all `x, y ∈ \langle a \rangle` and `z ∈ L`. -/
theorem prop1_vii (a : L) :
    LeftLeibnizAlgebra.bracketSubmodule F L
        (cyclicSubalgebra F a).toSubmodule (cyclicSubalgebra F a).toSubmodule ≤
      (LeftLeibnizAlgebra.leftCenter F L).toSubmodule ∧
    (∀ u ∈ LeftLeibnizAlgebra.bracketSubmodule F L
        (cyclicSubalgebra F a).toSubmodule (cyclicSubalgebra F a).toSubmodule,
      ∀ v ∈ LeftLeibnizAlgebra.bracketSubmodule F L
        (cyclicSubalgebra F a).toSubmodule (cyclicSubalgebra F a).toSubmodule,
      ⁅u, v⁆ = 0) ∧
    (∀ x ∈ cyclicSubalgebra F a, ∀ y ∈ cyclicSubalgebra F a, ∀ z : L, ⁅⁅x, y⁆, z⁆ = 0) := by
  have hle : LeftLeibnizAlgebra.bracketSubmodule F L
      (cyclicSubalgebra F a).toSubmodule (cyclicSubalgebra F a).toSubmodule ≤
      (LeftLeibnizAlgebra.leftCenter F L).toSubmodule := by
    rw [prop1_iv a, Submodule.span_le]
    rintro _ ⟨k, hk, rfl⟩ z
    exact lie_ln_left_eq_zero hk a z
  refine ⟨hle, fun u hu v _ ↦ hle hu v, fun x hx y hy z ↦ ?_⟩
  exact hle (LeftLeibnizAlgebra.lie_mem_bracketSubmodule hx hy) z

variable (F) in
/-- A left Leibniz subalgebra `K ≤ L` is cyclic if `K = \langle a \rangle` for some `a ∈ L`. -/
def IsCyclicSubalgebra (K : LeftLeibnizSubalgebra F L) : Prop :=
  ∃ a : L, K = cyclicSubalgebra F a

variable (F L) in
/-- A left Leibniz algebra `L` is cyclic if `L = \langle a \rangle` for some `a ∈ L`. -/
def IsCyclicLeibniz : Prop :=
  ∃ a : L, cyclicSubalgebra F a = ⊤

/-- A subalgebra `K` is cyclic as a subalgebra of `L` if and only if `↥K` is a cyclic left Leibniz
algebra. -/
theorem isCyclicSubalgebra_iff_isCyclicLeibniz (K : LeftLeibnizSubalgebra F L) :
    IsCyclicSubalgebra F K ↔ IsCyclicLeibniz F ↥K := by
  constructor
  · rintro ⟨a, rfl⟩
    let aK : ↥(cyclicSubalgebra F a) := ⟨a, self_mem_cyclicSubalgebra a⟩
    refine ⟨aK, eq_top_iff.mpr fun x _ ↦ ?_⟩
    have hx : (x : L) ∈ Submodule.span F {y : L | ∃ k ≥ 1, ln k a = y} := by
      rw [← prop1_iii a]; exact x.2
    have hle : Submodule.span F {y : L | ∃ k ≥ 1, ln k a = y} ≤
        ((cyclicSubalgebra F aK).toSubmodule.map (cyclicSubalgebra F a).incl.toLinearMap) := by
      rw [Submodule.span_le]
      rintro _ ⟨k, _, rfl⟩
      exact ⟨ln k aK, ln_mem_cyclicSubalgebra aK k, coe_ln_subalgebra (cyclicSubalgebra F a) aK k⟩
    obtain ⟨y, hy, hyx⟩ := hle hx
    exact Subtype.ext hyx ▸ hy
  · rintro ⟨a, ha⟩
    refine ⟨(a : L), le_antisymm ?_ (cyclicSubalgebra_le_iff.mpr a.2)⟩
    intro x hx
    have hxK : (⟨x, hx⟩ : ↥K) ∈ Submodule.span F {y : ↥K | ∃ k ≥ 1, ln k a = y} := by
      rw [← prop1_iii a, ha]; trivial
    have hle : Submodule.span F {y : ↥K | ∃ k ≥ 1, ln k a = y} ≤
        (cyclicSubalgebra F (a : L)).toSubmodule.comap K.incl.toLinearMap := by
      rw [Submodule.span_le]
      rintro _ ⟨k, _, rfl⟩
      change ((ln k a : ↥K) : L) ∈ cyclicSubalgebra F (a : L)
      rw [coe_ln_subalgebra K a k]
      exact ln_mem_cyclicSubalgebra (a : L) k
    exact hle hxK

end LeftNormedCommutators

/-! ### Lemma 1: Algebras Without Proper Non-Zero Subalgebras -/

section Lemma1

variable {F : Type u} {L : Type v} [Field F] [LeftLeibnizRing L] [LeftLeibnizAlgebra F L]

/-- **Lemma 1** (``, `main.tex`, lines 219–225):
Let `L` be a nontrivial left Leibniz algebra over a field `F`. If `L` does not include proper
non-zero subalgebras, then `\dim_F(L) = 1`, `L` is an abelian (hence Lie) algebra, and `L` is
cyclic. -/
theorem lemma1_finrank_eq_one [Nontrivial L]
    (hmin : ∀ K : LeftLeibnizSubalgebra F L, K = ⊥ ∨ K = ⊤) :
    Module.finrank F L = 1 ∧ (∀ x y : L, ⁅x, y⁆ = 0) ∧ IsCyclicLeibniz F L := by
  have hLeib : LeftLeibnizAlgebra.leibnizKernel F L = ⊥ := by
    let K : LeftLeibnizSubalgebra F L :=
      (LeftLeibnizAlgebra.leibnizKernelIdeal F L).toLeftLeibnizSubalgebra
    rcases hmin K with hbot | htop
    · exact congrArg LeftLeibnizSubalgebra.toSubmodule hbot
    · have hab : ∀ x y : L, ⁅x, y⁆ = 0 := fun x y ↦ by
        have hx : x ∈ LeftLeibnizAlgebra.leibnizKernel F L := by
          change x ∈ K.toSubmodule
          rw [htop]; trivial
        exact LeftLeibnizAlgebra.lie_eq_zero_of_mem_leibnizKernel hx y
      exact LeftLeibnizAlgebra.leibnizKernel_eq_bot_iff.mpr fun x ↦ hab x x
  have hlie_self : ∀ x : L, ⁅x, x⁆ = 0 :=
    LeftLeibnizAlgebra.leibnizKernel_eq_bot_iff.mp hLeib
  obtain ⟨a, ha⟩ := exists_ne (0 : L)
  let Ka : LeftLeibnizSubalgebra F L :=
    { toSubmodule := Submodule.span F {a}
      lie_mem' := fun {x y} hx hy ↦ by
        obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hx
        obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.mp hy
        rw [LeftLeibnizAlgebra.smul_lie, LeftLeibnizAlgebra.lie_smul, hlie_self a,
          smul_zero, smul_zero]
        exact Submodule.zero_mem _ }
  have hKa_ne_bot : Ka ≠ ⊥ := by
    intro hbot
    have ha0 : a ∈ (⊥ : LeftLeibnizSubalgebra F L) := by
      rw [← hbot]; exact Submodule.mem_span_singleton_self a
    exact ha (LeftLeibnizSubalgebra.mem_bot.mp ha0)
  have hKa_top : Ka = ⊤ := (hmin Ka).resolve_left hKa_ne_bot
  have hspan_top : Submodule.span F ({a} : Set L) = ⊤ :=
    congrArg LeftLeibnizSubalgebra.toSubmodule hKa_top
  have hab : ∀ x y : L, ⁅x, y⁆ = 0 := fun x y ↦ by
    have hx : x ∈ Submodule.span F ({a} : Set L) := by rw [hspan_top]; trivial
    have hy : y ∈ Submodule.span F ({a} : Set L) := by rw [hspan_top]; trivial
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hx
    obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.mp hy
    rw [LeftLeibnizAlgebra.smul_lie, LeftLeibnizAlgebra.lie_smul, hlie_self a, smul_zero, smul_zero]
  have hcyc : cyclicSubalgebra F a = ⊤ := by
    refine (hmin (cyclicSubalgebra F a)).resolve_left fun hbot ↦ ha ?_
    have ha0 : a ∈ (⊥ : LeftLeibnizSubalgebra F L) := hbot ▸ self_mem_cyclicSubalgebra a
    exact LeftLeibnizSubalgebra.mem_bot.mp ha0
  refine ⟨?_, hab, ⟨a, hcyc⟩⟩
  rw [← finrank_top F L, ← hspan_top, finrank_span_singleton ha]

end Lemma1

end Papers.arxiv_2104_03371
