module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Chase, Petr Lisonek, "Construction
   of APN permutations via Walsh zero spaces", arXiv:2110.15582 (v1),
   https://arxiv.org/abs/2110.15582. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_15582.Defs
public import Papers.arxiv_2110_15582.GoldWalshZeros
public import Papers.arxiv_2110_15582.TrivialIntersections
public import Papers.arxiv_2110_15582.WZConstructions

import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Tactic.Ring

/-!
# Section 6.1: WZ Spaces of $f(x) = x^3$ on $\mathbb{F}_{2^5}$

This module formalizes Section 6.1 of Benjamin Chase and Petr Lisoněk,
*Construction of APN permutations via Walsh zero spaces* (`arXiv:2110.15582v1`), including the
exact count of the constructed WZ spaces for $f(x) = x^3$ on $\mathbb{F}_{2^5}$ and the
discrepancy/repair documented in `README.md#formalization-notes`:

* `traceFullWZSpace_one_injective`: for any finite field `F` of characteristic `2` with
  $[F : \mathbb{F}_2] \ge 2$, the map $\mu \mapsto \texttt{traceFullWZSpace}\ 1\ \mu$ is injective
  on $F^\times$, producing exactly $2^n - 1$ distinct WZ spaces (hence $31$ when $n = 5$, not
  $32$ as written in `main.tex:820-821`).
* `not_isWZSpace_traceFullWZSpace_zero`: at $\mu = 0$, `traceFullWZSpace 1 0 = ⊥` has dimension
  $0 \ne n$ and is not a WZ space.
* `compWZSpace_one_smul_f2_injective`: the map
  $\mu \mapsto \texttt{compWZSpace}\ 1\ (\mu \mathbb{F}_2)$ is injective on all of `F`, producing
  exactly $2^n$ distinct WZ spaces ($32$ when $n = 5$, including $Z_{a0}$ at $\mu = 0$).
* `f32_wzSpaces_counterexample_thirty_two`: public counterexample on `GaloisField 2 5` refuting
  the literal count of `32` spaces from Proposition 4.3 with $m = n = 5$.
* `f32_wzSpaces_card_sixty_four`, `f32_wzSpaces_card_sixty_four_galoisField_five`: sharp repair
  showing that the $31$ spaces from Proposition 4.3 ($m = n = 5$, $\mu \in F^\times$), the $32$
  spaces from Proposition 4.1 ($S = \mu\mathbb{F}_2$, $\mu \in F$), and the trivial space $Z_{0b}$
  are pairwise disjoint and yield $31 + 32 + 1 = 64$ distinct WZ spaces of $f(x) = x^3$ on
  $\mathbb{F}_{2^5}$.
-/

public section

namespace Papers.arxiv_2110_15582

section GeneralCounts

variable {F : Type*} [Field F] [Finite F] [Algebra (ZMod 2) F]

private lemma exists_two_ne_zero (hn : 2 ≤ Module.finrank (ZMod 2) F) :
    ∃ y₁ y₂ : F, y₁ ≠ 0 ∧ y₂ ≠ 0 ∧ y₁ ≠ y₂ := by
  have hcard : 4 ≤ Nat.card F := by
    rw [natCard_eq_two_pow_finrank F]
    have h4 : 2 ^ 2 ≤ 2 ^ Module.finrank (ZMod 2) F := Nat.pow_le_pow_right (by decide) hn
    simpa using h4
  have hex : ∃ y : F, y ≠ 0 ∧ y ≠ 1 := by
    classical
    by_contra hall
    push Not at hall
    let g : F → Bool := fun x ↦ decide (x = 0)
    have hinj : Function.Injective g := by
      intro a b hab
      have hiff : a = 0 ↔ b = 0 := by simpa [g] using hab
      by_cases ha : a = 0
      · rw [ha, hiff.mp ha]
      · have hb : b ≠ 0 := fun hb0 ↦ ha (hiff.mpr hb0)
        rw [hall a ha, hall b hb]
    have hle := Nat.card_le_card_of_injective g hinj
    have hbool : Nat.card Bool = 2 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_bool]
    rw [hbool] at hle
    omega
  rcases hex with ⟨y, hy0, hy1⟩
  exact ⟨1, y, one_ne_zero, hy0, hy1.symm⟩

/-- For $[F : \mathbb{F}_2] \ge 2$, the family $\mu \mapsto \texttt{traceFullWZSpace}\ 1\ \mu$
($\mu \in F^\times$, Proposition 4.3 with $m = n$ and $i = 1$) is injective. -/
theorem traceFullWZSpace_one_injective (hn : 2 ≤ Module.finrank (ZMod 2) F) :
    Function.Injective (fun μ : Fˣ ↦ traceFullWZSpace (F := F) 1 (μ : F)) := by
  intro μ₁ μ₂ hEq
  dsimp only at hEq
  apply Units.ext
  have hrel : ∀ y : F,
      (((μ₁ : F) ^ 4)⁻¹ + ((μ₂ : F) ^ 4)⁻¹) * y ^ 2 + ((μ₁ : F)⁻¹ + (μ₂ : F)⁻¹) * y = 0 := by
    intro y
    let b₁ : F := ((μ₁ : F) ^ 3)⁻¹ * y
    let x₁ : F := (μ₁ : F) * (b₁ + frobPow F (-1) b₁)
    have hmem₁ : (x₁, y) ∈ traceFullWZSpace (F := F) 1 (μ₁ : F) := by
      rw [mem_traceFullWZSpace]
      refine ⟨b₁, Prod.ext rfl ?_⟩
      change y = (μ₁ : F) ^ 3 * (((μ₁ : F) ^ 3)⁻¹ * y)
      rw [mul_inv_cancel_left₀ (pow_ne_zero 3 μ₁.ne_zero)]
    have hmem₂ : (x₁, y) ∈ traceFullWZSpace (F := F) 1 (μ₂ : F) := by
      rwa [← hEq]
    rcases mem_traceFullWZSpace.mp hmem₂ with ⟨b₂, hb₂⟩
    have hy₂ : y = (μ₂ : F) ^ 3 * b₂ := congrArg Prod.snd hb₂
    have hx₂ : x₁ = (μ₂ : F) * (b₂ + frobPow F (-1) b₂) := congrArg Prod.fst hb₂
    have hb₂_eq : b₂ = ((μ₂ : F) ^ 3)⁻¹ * y := by
      rw [hy₂, inv_mul_cancel_left₀ (pow_ne_zero 3 μ₂.ne_zero)]
    have hsq_form : ∀ (μ : Fˣ) (b : F), b = ((μ : F) ^ 3)⁻¹ * y →
        ((μ : F) * (b + frobPow F (-1) b)) ^ 2 = ((μ : F) ^ 4)⁻¹ * y ^ 2 + (μ : F)⁻¹ * y := by
      intro μ b hb
      have : CharP F 2 := charP_two_of_algebra F
      have hfsq : (frobPow F (-1) b) ^ 2 = b := by
        rw [← frobPow_one, frobPow_apply_neg]
      rw [mul_pow, CharTwo.add_sq, hfsq, hb, mul_pow]
      have h1 : (μ : F) ^ 2 * ((((μ : F) ^ 3)⁻¹) ^ 2 * y ^ 2) = ((μ : F) ^ 4)⁻¹ * y ^ 2 := by
        rw [inv_pow, ← pow_mul]
        field_simp [μ.ne_zero]
      have h2 : (μ : F) ^ 2 * (((μ : F) ^ 3)⁻¹ * y) = (μ : F)⁻¹ * y := by
        field_simp [μ.ne_zero]
      rw [mul_add, h1, h2]
    have hsq₁ : x₁ ^ 2 = ((μ₁ : F) ^ 4)⁻¹ * y ^ 2 + (μ₁ : F)⁻¹ * y := hsq_form μ₁ b₁ rfl
    have hsq₂ : x₁ ^ 2 = ((μ₂ : F) ^ 4)⁻¹ * y ^ 2 + (μ₂ : F)⁻¹ * y := by
      rw [hx₂]
      exact hsq_form μ₂ b₂ hb₂_eq
    have heq := hsq₁.symm.trans hsq₂
    have h0 := congrArg (· + (((μ₂ : F) ^ 4)⁻¹ * y ^ 2 + (μ₂ : F)⁻¹ * y)) heq
    rw [add_self_eq_zero_of_algebra] at h0
    calc
      (((μ₁ : F) ^ 4)⁻¹ + ((μ₂ : F) ^ 4)⁻¹) * y ^ 2 + ((μ₁ : F)⁻¹ + (μ₂ : F)⁻¹) * y
          = ((μ₁ : F) ^ 4)⁻¹ * y ^ 2 + (μ₁ : F)⁻¹ * y +
              (((μ₂ : F) ^ 4)⁻¹ * y ^ 2 + (μ₂ : F)⁻¹ * y) := by ring
      _ = 0 := h0
  obtain ⟨y₁, y₂, hy₁, hy₂, hne⟩ := exists_two_ne_zero (F := F) hn
  have hlin : ∀ y : F, y ≠ 0 →
      (((μ₁ : F) ^ 4)⁻¹ + ((μ₂ : F) ^ 4)⁻¹) * y + ((μ₁ : F)⁻¹ + (μ₂ : F)⁻¹) = 0 := by
    intro y hy
    have h := hrel y
    have hfac :
        ((((μ₁ : F) ^ 4)⁻¹ + ((μ₂ : F) ^ 4)⁻¹) * y + ((μ₁ : F)⁻¹ + (μ₂ : F)⁻¹)) * y = 0 := by
      calc
        ((((μ₁ : F) ^ 4)⁻¹ + ((μ₂ : F) ^ 4)⁻¹) * y + ((μ₁ : F)⁻¹ + (μ₂ : F)⁻¹)) * y
            = (((μ₁ : F) ^ 4)⁻¹ + ((μ₂ : F) ^ 4)⁻¹) * y ^ 2 +
                ((μ₁ : F)⁻¹ + (μ₂ : F)⁻¹) * y := by ring
        _ = 0 := h
    exact (mul_eq_zero.mp hfac).resolve_right hy
  have hdiff : (((μ₁ : F) ^ 4)⁻¹ + ((μ₂ : F) ^ 4)⁻¹) * (y₁ + y₂) = 0 := by
    have h1 := hlin y₁ hy₁
    have h2 := hlin y₂ hy₂
    have hadd := congrArg₂ (· + ·) h1 h2
    rw [add_zero] at hadd
    have hrew :
        ((((μ₁ : F) ^ 4)⁻¹ + ((μ₂ : F) ^ 4)⁻¹) * y₁ + ((μ₁ : F)⁻¹ + (μ₂ : F)⁻¹)) +
            ((((μ₁ : F) ^ 4)⁻¹ + ((μ₂ : F) ^ 4)⁻¹) * y₂ + ((μ₁ : F)⁻¹ + (μ₂ : F)⁻¹)) =
          (((μ₁ : F) ^ 4)⁻¹ + ((μ₂ : F) ^ 4)⁻¹) * (y₁ + y₂) +
            (((μ₁ : F)⁻¹ + (μ₂ : F)⁻¹) + ((μ₁ : F)⁻¹ + (μ₂ : F)⁻¹)) := by ring
    rw [hrew, add_self_eq_zero_of_algebra, add_zero] at hadd
    exact hadd
  have hy12 : y₁ + y₂ ≠ 0 := by
    intro h0
    rw [add_eq_zero_iff_eq_neg, neg_eq_self_of_algebra] at h0
    exact hne h0
  have h4inv : ((μ₁ : F) ^ 4)⁻¹ + ((μ₂ : F) ^ 4)⁻¹ = 0 :=
    (mul_eq_zero.mp hdiff).resolve_right hy12
  rw [add_eq_zero_iff_eq_neg, neg_eq_self_of_algebra] at h4inv
  have h4 : (μ₁ : F) ^ 4 = (μ₂ : F) ^ 4 := inv_injective h4inv
  have h4' : frobPow F ((2 : ℕ) : ℤ) (μ₁ : F) = frobPow F ((2 : ℕ) : ℤ) (μ₂ : F) := by
    rw [frobPow_natCast, frobPow_natCast]
    exact h4
  exact (frobPow F ((2 : ℕ) : ℤ)).injective h4'

/-- At $\mu = 0$, `traceFullWZSpace i 0` collapses to the zero subspace `⊥` and is never a WZ
space. -/
theorem not_isWZSpace_traceFullWZSpace_zero (i : ℕ) (f : F → F) :
    traceFullWZSpace (F := F) i 0 = ⊥ ∧
      ¬ IsWZSpace f (traceFullWZSpace (F := F) i 0) := by
  have hbot : traceFullWZSpace (F := F) i 0 = ⊥ := by
    ext p
    rw [mem_traceFullWZSpace, Submodule.mem_bot]
    constructor
    · rintro ⟨b, rfl⟩
      simp [zero_pow (Nat.succ_ne_zero _)]
    · rintro rfl
      exact ⟨0, by simp [zero_pow (Nat.succ_ne_zero _)]; rfl⟩
  refine ⟨hbot, fun h ↦ ?_⟩
  have hdim := (isWZSpace_iff.mp h).1
  rw [hbot, finrank_bot] at hdim
  have hpos := finrank_pos_of_algebra F
  omega

omit [Finite F] in
/-- The family $\mu \mapsto \texttt{compWZSpace}\ i\ (\mu\mathbb{F}_2)$ ($\mu \in F$,
Proposition 4.1 with $S = \mu\mathbb{F}_2$) is injective on all of `F`. -/
theorem compWZSpace_smul_f2_injective (i : ℕ) :
    Function.Injective
      (fun μ : F ↦ compWZSpace i (smulSubmodule μ (Submodule.span (ZMod 2) {(1 : F)}))) := by
  intro μ₁ μ₂ hEq
  dsimp only at hEq
  have hS : smulSubmodule μ₁ (Submodule.span (ZMod 2) {(1 : F)}) =
      smulSubmodule μ₂ (Submodule.span (ZMod 2) {(1 : F)}) := by
    ext s
    have h0 : (0, s) ∈ compWZSpace i (smulSubmodule μ₁ (Submodule.span (ZMod 2) {(1 : F)})) ↔
        (0, s) ∈ compWZSpace i (smulSubmodule μ₂ (Submodule.span (ZMod 2) {(1 : F)})) := by
      rw [hEq]
    simpa [mem_compWZSpace, Submodule.zero_mem] using h0
  have hmem : μ₁ ∈ smulSubmodule μ₂ (Submodule.span (ZMod 2) {(1 : F)}) := by
    rw [← hS, mem_smulSubmodule]
    exact ⟨1, Submodule.subset_span rfl, mul_one μ₁⟩
  rcases mem_smulSubmodule.mp hmem with ⟨s, hs, hμ⟩
  rcases Submodule.mem_span_singleton.mp hs with ⟨c, rfl⟩
  rcases zmod_two_eq_zero_or_one c with rfl | rfl
  · have hμ₁0 : μ₁ = 0 := by simpa using hμ.symm
    have hmem₂ : μ₂ ∈ smulSubmodule μ₁ (Submodule.span (ZMod 2) {(1 : F)}) := by
      rw [hS, mem_smulSubmodule]
      exact ⟨1, Submodule.subset_span rfl, mul_one μ₂⟩
    rcases mem_smulSubmodule.mp hmem₂ with ⟨t, _, ht⟩
    rw [hμ₁0, zero_mul] at ht
    exact hμ₁0.trans ht
  · simpa using hμ.symm

/-- For $[F : \mathbb{F}_2] \ge 2$, no space from Proposition 4.3 (`traceFullWZSpace 1 μ`,
$\mu \ne 0$) equals a space from Proposition 4.1 with $S = \mu'\mathbb{F}_2$. -/
theorem traceFullWZSpace_one_ne_compWZSpace_smul_f2 (hn : 2 ≤ Module.finrank (ZMod 2) F)
    (μ : Fˣ) (μ' : F) :
    traceFullWZSpace (F := F) 1 (μ : F) ≠
      compWZSpace 1 (smulSubmodule μ' (Submodule.span (ZMod 2) {(1 : F)})) := by
  intro hEq
  obtain ⟨y₁, y₂, hy₁, hy₂, hne⟩ := exists_two_ne_zero (F := F) hn
  have hsub : ∀ y : F, y ∈ smulSubmodule μ' (Submodule.span (ZMod 2) {(1 : F)}) := by
    intro y
    let b : F := ((μ : F) ^ 3)⁻¹ * y
    have hmem : ((μ : F) * (b + frobPow F (-1) b), y) ∈ traceFullWZSpace (F := F) 1 (μ : F) := by
      rw [mem_traceFullWZSpace]
      refine ⟨b, Prod.ext rfl ?_⟩
      change y = (μ : F) ^ 3 * (((μ : F) ^ 3)⁻¹ * y)
      rw [mul_inv_cancel_left₀ (pow_ne_zero 3 μ.ne_zero)]
    rw [hEq, mem_compWZSpace] at hmem
    exact hmem.2
  have hval : ∀ y : F, y = 0 ∨ y = μ' := by
    intro y
    rcases mem_smulSubmodule.mp (hsub y) with ⟨s, hs, rfl⟩
    rcases Submodule.mem_span_singleton.mp hs with ⟨c, rfl⟩
    rcases zmod_two_eq_zero_or_one c with rfl | rfl
    · exact Or.inl (by simp)
    · exact Or.inr (by simp)
  have h1 : y₁ = μ' := (hval y₁).resolve_left hy₁
  have h2 : y₂ = μ' := (hval y₂).resolve_left hy₂
  exact hne (h1.trans h2.symm)

/-- For $[F : \mathbb{F}_2] \ge 2$, no space `traceFullWZSpace 1 μ` ($\mu \ne 0$) equals the
trivial WZ space $Z_{0b}$. -/
theorem traceFullWZSpace_one_ne_trivialWZSpaceRight (hn : 2 ≤ Module.finrank (ZMod 2) F)
    (μ : Fˣ) :
    traceFullWZSpace (F := F) 1 (μ : F) ≠ trivialWZSpaceRight F := by
  intro hEq
  obtain ⟨y₁, y₂, hy₁, hy₂, hne⟩ := exists_two_ne_zero (F := F) hn
  have hex : ∃ b : F, b ≠ 0 ∧ b ≠ 1 := by
    by_cases h1 : y₁ = 1
    · exact ⟨y₂, hy₂, fun h2 ↦ hne (h1.trans h2.symm)⟩
    · exact ⟨y₁, hy₁, h1⟩
  rcases hex with ⟨b, hb0, hb1⟩
  have hmem : ((μ : F) * (b + frobPow F (-1) b), (μ : F) ^ 3 * b) ∈
      traceFullWZSpace (F := F) 1 (μ : F) := by
    rw [mem_traceFullWZSpace]
    exact ⟨b, rfl⟩
  rw [hEq, mem_trivialWZSpaceRight] at hmem
  have hsum0 : b + frobPow F (-1) b = 0 := (mul_eq_zero.mp hmem).resolve_left μ.ne_zero
  rw [add_eq_zero_iff_eq_neg, neg_eq_self_of_algebra] at hsum0
  have hsq : b ^ 2 = b := by
    have h := congrArg (frobPow F 1) hsum0
    simpa [frobPow_one] using h
  have hfac : b * (b + 1) = 0 := by
    calc
      b * (b + 1) = b ^ 2 + b := by ring
      _ = b + b := by rw [hsq]
      _ = 0 := add_self_eq_zero_of_algebra b
  rcases mul_eq_zero.mp hfac with h0 | h1
  · exact hb0 h0
  · rw [add_eq_zero_iff_eq_neg, neg_eq_self_of_algebra] at h1
    exact hb1 h1

/-- For $[F : \mathbb{F}_2] \ge 2$, no space `compWZSpace 1 (μ' 𝔽₂)` equals the trivial WZ space
$Z_{0b}$. -/
theorem compWZSpace_one_smul_f2_ne_trivialWZSpaceRight (hn : 2 ≤ Module.finrank (ZMod 2) F)
    (μ' : F) :
    compWZSpace 1 (smulSubmodule μ' (Submodule.span (ZMod 2) {(1 : F)})) ≠
      trivialWZSpaceRight F := by
  intro hEq
  obtain ⟨y₁, y₂, hy₁, hy₂, hne⟩ := exists_two_ne_zero (F := F) hn
  have hsub : ∀ y : F, y ∈ smulSubmodule μ' (Submodule.span (ZMod 2) {(1 : F)}) := by
    intro y
    have hmem : (0, y) ∈ trivialWZSpaceRight F := mem_trivialWZSpaceRight.mpr rfl
    rw [← hEq, mem_compWZSpace] at hmem
    exact hmem.2
  have hval : ∀ y : F, y = 0 ∨ y = μ' := by
    intro y
    rcases mem_smulSubmodule.mp (hsub y) with ⟨s, hs, rfl⟩
    rcases Submodule.mem_span_singleton.mp hs with ⟨c, rfl⟩
    rcases zmod_two_eq_zero_or_one c with rfl | rfl
    · exact Or.inl (by simp)
    · exact Or.inr (by simp)
  have h1 : y₁ = μ' := (hval y₁).resolve_left hy₁
  have h2 : y₂ = μ' := (hval y₂).resolve_left hy₂
  exact hne (h1.trans h2.symm)

end GeneralCounts

/-! ### Section 6.1 Erratum Counterexample and Sharp Repair on $\mathbb{F}_{2^5}$ -/

section F32Applications

/-- **Section 6.1 counterexample (`main.tex:820-821`)**: on `GaloisField 2 5`, Proposition 4.3
with $m = n = 5$ ($\mu \in \mathbb{F}_{2^5}^\times$) yields `31` distinct WZ spaces (not `32`),
and the degenerate parameter $\mu = 0$ yields the zero subspace `⊥`, which is not a WZ space. -/
theorem f32_wzSpaces_counterexample_thirty_two :
    Nat.card (Set.range fun μ : (GaloisField 2 5)ˣ ↦
      traceFullWZSpace (F := GaloisField 2 5) 1 (μ : GaloisField 2 5)) = 31 ∧
    Nat.card (Set.range fun μ : (GaloisField 2 5)ˣ ↦
      traceFullWZSpace (F := GaloisField 2 5) 1 (μ : GaloisField 2 5)) ≠ 32 ∧
    ¬ IsWZSpace (FiniteField.goldFunction (F := GaloisField 2 5) 1)
        (traceFullWZSpace (F := GaloisField 2 5) 1 0) := by
  have hfin : Module.finrank (ZMod 2) (GaloisField 2 5) = 5 :=
    finrank_galoisField_two 5 (by decide)
  have hge2 : 2 ≤ Module.finrank (ZMod 2) (GaloisField 2 5) := by omega
  have hcard :
      Nat.card (Set.range fun μ : (GaloisField 2 5)ˣ ↦
        traceFullWZSpace (F := GaloisField 2 5) 1 (μ : GaloisField 2 5)) = 31 := by
    rw [Nat.card_range_of_injective (traceFullWZSpace_one_injective hge2),
      Nat.card_units, natCard_eq_two_pow_finrank, hfin]
    norm_num
  refine ⟨hcard, by omega, (not_isWZSpace_traceFullWZSpace_zero 1 _).2⟩

/-- **Section 6.1 sharp repair**: over any field `F` with $[F : \mathbb{F}_2] = 5$, the three
pairwise disjoint families — `31` spaces from Proposition 4.3 ($m = n = 5$, $\mu \in F^\times$),
`32` spaces from Proposition 4.1 ($S = \mu\mathbb{F}_2$, $\mu \in F$), and the trivial space
$Z_{0b}$ — consist exclusively of WZ spaces of $f(x) = x^3$ and have union of cardinality
$31 + 32 + 1 = 64$. -/
theorem f32_wzSpaces_card_sixty_four {F : Type*} [Field F] [Finite F] [Algebra (ZMod 2) F]
    (hfin : Module.finrank (ZMod 2) F = 5) :
    let F₁ : Set (Submodule (ZMod 2) (F × F)) :=
      Set.range fun μ : Fˣ ↦ traceFullWZSpace (F := F) 1 (μ : F)
    let F₂ : Set (Submodule (ZMod 2) (F × F)) :=
      Set.range fun μ : F ↦
        compWZSpace (F := F) 1 (smulSubmodule μ (Submodule.span (ZMod 2) {(1 : F)}))
    let F₃ : Set (Submodule (ZMod 2) (F × F)) := {trivialWZSpaceRight F}
    (∀ Z ∈ F₁ ∪ F₂ ∪ F₃, IsWZSpace (FiniteField.goldFunction (F := F) 1) Z) ∧
    Nat.card F₁ = 31 ∧ Nat.card F₂ = 32 ∧ Nat.card F₃ = 1 ∧
    Disjoint F₁ F₂ ∧ Disjoint F₁ F₃ ∧ Disjoint F₂ F₃ ∧
    Nat.card (F₁ ∪ F₂ ∪ F₃ : Set (Submodule (ZMod 2) (F × F))) = 64 := by
  dsimp only
  let F₁ : Set (Submodule (ZMod 2) (F × F)) :=
    Set.range fun μ : Fˣ ↦ traceFullWZSpace (F := F) 1 (μ : F)
  let F₂ : Set (Submodule (ZMod 2) (F × F)) :=
    Set.range fun μ : F ↦
      compWZSpace (F := F) 1 (smulSubmodule μ (Submodule.span (ZMod 2) {(1 : F)}))
  let F₃ : Set (Submodule (ZMod 2) (F × F)) := {trivialWZSpaceRight F}
  have hn : Odd (Module.finrank (ZMod 2) F) := by rw [hfin]; exact ⟨2, rfl⟩
  have hge2 : 2 ≤ Module.finrank (ZMod 2) F := by omega
  have hi : Nat.Coprime 1 (Module.finrank (ZMod 2) F) := Nat.coprime_one_left _
  have hWZ : ∀ Z ∈ F₁ ∪ F₂ ∪ F₃, IsWZSpace (FiniteField.goldFunction (F := F) 1) Z := by
    intro Z hZ
    rcases hZ with (hZ | hZ) | hZ
    · rcases hZ with ⟨μ, rfl⟩
      exact isWZSpace_traceFullWZSpace hn hi μ.ne_zero
    · rcases hZ with ⟨μ, rfl⟩
      exact prop_comp hn hi (ex_triv_compa_mul hn (ex_triv_compa_f2 hn 1) μ)
    · rw [Set.mem_singleton_iff] at hZ
      rw [hZ]
      exact isWZSpace_trivialWZSpaceRight (bijective_goldFunction_of_odd hn 1)
  have hcard1 : Nat.card F₁ = 31 := by
    rw [Nat.card_range_of_injective (traceFullWZSpace_one_injective hge2),
      Nat.card_units, natCard_eq_two_pow_finrank, hfin]
    norm_num
  have hcard2 : Nat.card F₂ = 32 := by
    rw [Nat.card_range_of_injective (compWZSpace_smul_f2_injective (F := F) 1),
      natCard_eq_two_pow_finrank, hfin]
    norm_num
  have hcard3 : Nat.card F₃ = 1 := by
    simp [F₃]
  have hd12 : Disjoint F₁ F₂ := by
    rw [Set.disjoint_left]
    rintro Z ⟨μ, rfl⟩ ⟨μ', hEq⟩
    exact traceFullWZSpace_one_ne_compWZSpace_smul_f2 hge2 μ μ' hEq.symm
  have hd13 : Disjoint F₁ F₃ := by
    rw [Set.disjoint_left]
    rintro Z ⟨μ, rfl⟩ hZ
    rw [Set.mem_singleton_iff] at hZ
    exact traceFullWZSpace_one_ne_trivialWZSpaceRight hge2 μ hZ
  have hd23 : Disjoint F₂ F₃ := by
    rw [Set.disjoint_left]
    rintro Z ⟨μ', rfl⟩ hZ
    rw [Set.mem_singleton_iff] at hZ
    exact compWZSpace_one_smul_f2_ne_trivialWZSpaceRight hge2 μ' hZ
  have hd12_3 : Disjoint (F₁ ∪ F₂) F₃ := Disjoint.union_left hd13 hd23
  have hfin1 : F₁.Finite := Set.toFinite F₁
  have hfin2 : F₂.Finite := Set.toFinite F₂
  have hfin3 : F₃.Finite := Set.toFinite F₃
  have hcard_union :
      Nat.card (F₁ ∪ F₂ ∪ F₃ : Set (Submodule (ZMod 2) (F × F))) = 64 := by
    rw [Nat.card_coe_set_eq, Set.ncard_union_eq hd12_3 (hfin1.union hfin2) hfin3,
      Set.ncard_union_eq hd12 hfin1 hfin2, ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq,
      ← Nat.card_coe_set_eq, hcard1, hcard2, hcard3]
  exact ⟨hWZ, hcard1, hcard2, hcard3, hd12, hd13, hd23, hcard_union⟩

/-- Concrete instantiation of the Section 6.1 repair on `GaloisField 2 5`. -/
theorem f32_wzSpaces_card_sixty_four_galoisField_five :
    let F := GaloisField 2 5
    let F₁ : Set (Submodule (ZMod 2) (F × F)) :=
      Set.range fun μ : Fˣ ↦ traceFullWZSpace (F := F) 1 (μ : F)
    let F₂ : Set (Submodule (ZMod 2) (F × F)) :=
      Set.range fun μ : F ↦
        compWZSpace (F := F) 1 (smulSubmodule μ (Submodule.span (ZMod 2) {(1 : F)}))
    let F₃ : Set (Submodule (ZMod 2) (F × F)) := {trivialWZSpaceRight F}
    (∀ Z ∈ F₁ ∪ F₂ ∪ F₃, IsWZSpace (FiniteField.goldFunction (F := F) 1) Z) ∧
    Nat.card F₁ = 31 ∧ Nat.card F₂ = 32 ∧ Nat.card F₃ = 1 ∧
    Disjoint F₁ F₂ ∧ Disjoint F₁ F₃ ∧ Disjoint F₂ F₃ ∧
    Nat.card (F₁ ∪ F₂ ∪ F₃ : Set (Submodule (ZMod 2) (F × F))) = 64 :=
  f32_wzSpaces_card_sixty_four (finrank_galoisField_two 5 (by decide))

end F32Applications

end Papers.arxiv_2110_15582
