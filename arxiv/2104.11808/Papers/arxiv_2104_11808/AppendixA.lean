module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Libor Barto, Zarathustra Brady, Andrei
   Bulatov, Marcin Kozik, Dmitriy Zhuk, "Unifying the Three Algebraic Approaches to the CSP via
   Minimal Taylor Algebras", arXiv:2104.11808, https://arxiv.org/abs/2104.11808, DOI:
   https://doi.org/10.46298/theoretics.24.14. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_11808.CloneTransfer

import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FinCases

/-!
# Appendix A: Compositions, PP-Definitions, and Relational Characterizations

Formalizes Appendix A of *Unifying the Three Algebraic Approaches to the CSP via Minimal Taylor
Algebras*.

## Main results

* `Papers.arxiv_2104_11808.starComp_isCyclic` and `cyclicComp_isCyclic`: cyclicity of star and
  cyclic compositions (Appendix A.1).
* `Papers.arxiv_2104_11808.ppDef_relInv`, `ppDef_relComp`, `ppDef_leftCenter`,
  `ppDef_rightCenter`: primitive positive definability of binary relation operations (Appendix A.2).
* `Papers.arxiv_2104_11808.prop_cubetermblocker` (Proposition 3.8): relational description of
  projective subuniverses.
* `Papers.arxiv_2104_11808.lem_absorption_and_pp` (Lemma A.1): absorption under pp-definitions
  and transitivity of absorption.
* `Papers.arxiv_2104_11808.prop_abs_blockers` (Proposition A.2): `B`-essential blocker
  characterization of `n`-absorption.
* `Papers.arxiv_2104_11808.prop_rel_descr_strong_blocking` (Proposition A.3): relational
  description of strongly projective subuniverses.
* `Papers.arxiv_2104_11808.prop_impliesAbelian` (Proposition 4.8): strongly functional ternary
  subpowers imply abelianness.

## References

* L. Barto, Z. Brady, A. Bulatov, M. Kozik, D. Zhuk, *Unifying the Three Algebraic Approaches to
  the CSP via Minimal Taylor Algebras*, TheoretiCS 3 (2024), 11361 (arXiv:2104.11808).
-/

public section

namespace Papers.arxiv_2104_11808

open Cslib.Logic

universe u v

/-! ### Star and Cyclic Compositions (Appendix A.1) -/

private def starIdx {p q : ℕ} (i : Fin p) (j : Fin q) : Fin (p * q) :=
  ⟨j.1 * p + i.1, by
    calc j.1 * p + i.1 < j.1 * p + p := Nat.add_lt_add_left i.2 _
      _ = (j.1 + 1) * p := by rw [Nat.add_mul, Nat.one_mul]
      _ ≤ q * p := Nat.mul_le_mul_right p j.2
      _ = p * q := Nat.mul_comm q p⟩

private theorem starIdx_ne_of_left_ne {p q : ℕ} {i₁ i₂ : Fin p} {j₁ j₂ : Fin q}
    (hne : i₁ ≠ i₂) : starIdx i₁ j₁ ≠ starIdx i₂ j₂ := by
  intro heq
  have hval : j₁.1 * p + i₁.1 = j₂.1 * p + i₂.1 := congrArg Fin.val heq
  have hmod := congrArg (· % p) hval
  simp only [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt i₁.2,
    Nat.mod_eq_of_lt i₂.2] at hmod
  exact hne (Fin.ext hmod)

private theorem starIdx_ne_of_right_ne {p q : ℕ} {i : Fin p} {j₁ j₂ : Fin q}
    (hne : j₁ ≠ j₂) : starIdx i j₁ ≠ starIdx i j₂ := by
  intro heq
  have hval : j₁.1 * p + i.1 = j₂.1 * p + i.1 := congrArg Fin.val heq
  have hp : 0 < p := Nat.lt_of_le_of_lt (Nat.zero_le _) i.2
  exact hne (Fin.ext (Nat.eq_of_mul_eq_mul_right hp (Nat.add_right_cancel hval)))

/-- Star composition preserves clone membership. -/
theorem starComp_mem_clone {A : Type v} {C : Clone A} {p q : ℕ}
    {t : (Fin p → A) → A} {s : (Fin q → A) → A}
    (ht : t ∈ C.ops p) (hs : s ∈ C.ops q) :
    starComp t s ∈ C.ops (p * q) := by
  have hp : 0 < p := C.arity_pos ht
  have hq : 0 < q := C.arity_pos hs
  have hpq : 0 < p * q := Nat.mul_pos hp hq
  exact C.comp hp hpq ht fun i => C.minor hq hpq hs fun j => starIdx i j

/-- Cyclic composition preserves clone membership. -/
theorem cyclicComp_mem_clone {A : Type v} {C : Clone A} {p : ℕ}
    {t s : (Fin p → A) → A} (ht : t ∈ C.ops p) (hs : s ∈ C.ops p) :
    cyclicComp t s ∈ C.ops p := by
  have hp : 0 < p := C.arity_pos ht
  have heq : cyclicComp t s = fun x => t fun i => s (x ∘ fun j =>
      ⟨(i.1 + j.1) % p, Nat.mod_lt _ hp⟩) := funext fun x => cyclicComp_eq t s x
  rw [heq]
  exact C.comp hp hp ht fun i =>
    C.minor hp hp hs fun j => ⟨(i.1 + j.1) % p, Nat.mod_lt _ hp⟩

/-- Star composition of cyclic operations is cyclic (Appendix A.1). -/
theorem starComp_isCyclic {A : Type v} {p q : ℕ}
    {t : (Fin p → A) → A} {s : (Fin q → A) → A}
    (ht : IsCyclic t) (hs : IsCyclic s) :
    IsCyclic (starComp t s) := by
  intro x
  rw [starComp_eq, starComp_eq]
  rw [ht]
  congr 1
  funext i
  by_cases hi : i.1 + 1 < p
  · congr 1
    funext j
    congr 1
    apply Fin.ext
    dsimp only
    rw [cycShift_val, cycShift_val]
    have hlt : j.1 * p + i.1 + 1 < p * q := by
      calc j.1 * p + i.1 + 1 = j.1 * p + (i.1 + 1) := by omega
        _ < j.1 * p + p := Nat.add_lt_add_left hi _
        _ = (j.1 + 1) * p := by rw [Nat.add_mul, Nat.one_mul]
        _ ≤ q * p := Nat.mul_le_mul_right p j.2
        _ = p * q := Nat.mul_comm q p
    rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hlt]
    omega
  · have hip : i.1 + 1 = p := by omega
    rw [hs]
    congr 1
    funext j
    congr 1
    apply Fin.ext
    dsimp only
    rw [cycShift_val, cycShift_val, cycShift_val]
    have hmod_i : (i.1 + 1) % p = 0 := by rw [hip, Nat.mod_self]
    rw [hmod_i, Nat.add_zero]
    by_cases hj : j.1 + 1 < q
    · rw [Nat.mod_eq_of_lt hj]
      have hlt : j.1 * p + i.1 + 1 < p * q := by
        calc j.1 * p + i.1 + 1 = j.1 * p + p := by omega
          _ = (j.1 + 1) * p := by rw [Nat.add_mul, Nat.one_mul]
          _ < q * p := Nat.mul_lt_mul_of_pos_right hj (Nat.lt_of_le_of_lt (Nat.zero_le _) i.2)
          _ = p * q := Nat.mul_comm q p
      rw [Nat.mod_eq_of_lt hlt]
      have h1 : j.1 * p + i.1 + 1 = (j.1 + 1) * p := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      exact h1.symm
    · have hjq : j.1 + 1 = q := by omega
      have hmod_j : (j.1 + 1) % q = 0 := by rw [hjq, Nat.mod_self]
      rw [hmod_j, Nat.zero_mul]
      have heq : j.1 * p + i.1 + 1 = p * q := by
        calc j.1 * p + i.1 + 1 = j.1 * p + p := by omega
          _ = (j.1 + 1) * p := by rw [Nat.add_mul, Nat.one_mul]
          _ = q * p := by rw [hjq]
          _ = p * q := Nat.mul_comm q p
      rw [heq, Nat.mod_self]

/-- Cyclic composition of a cyclic operation `t` with any `p`-ary operation `s` is cyclic
(Appendix A.1). -/
theorem cyclicComp_isCyclic {A : Type v} {p : ℕ}
    {t s : (Fin p → A) → A} (ht : IsCyclic t) :
    IsCyclic (cyclicComp t s) := by
  intro x
  rw [cyclicComp_eq, cyclicComp_eq]
  rw [ht]
  congr 1
  funext i
  congr 1
  funext j
  congr 1
  apply Fin.ext
  dsimp only
  rw [cycShift_val, cycShift_val]
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_mod ((i.1 + j.1) % p), Nat.mod_mod,
    ← Nat.add_mod]
  congr 1
  omega

/-- If `B` is a subuniverse absorbed by `t`, then `starComp t s` also absorbs `B`. -/
theorem absorbsBy_starComp_left {σ : AlgSignature.{u}} {A : Type v} {𝒜 : FinAlg σ A}
    {B : Set A} (hB : 𝒜.IsSubuniverse B) {p q : ℕ}
    {t : (Fin p → A) → A} {s : (Fin q → A) → A}
    (ht : 𝒜.AbsorbsBy B t) (hs : s ∈ 𝒜.clone.ops q) :
    𝒜.AbsorbsBy B (starComp t s) := by
  refine ⟨starComp_mem_clone ht.1 hs, fun a ha => ?_⟩
  apply ht.2
  intro i₁ i₂ hne
  by_cases h1 : ∀ j : Fin q, a (starIdx i₁ j) ∈ B
  · exact Or.inl (hB.termOp (FinAlg.mem_clone_iff.mp hs) h1)
  · right
    push Not at h1
    obtain ⟨j₁, hj₁⟩ := h1
    exact hB.termOp (FinAlg.mem_clone_iff.mp hs) fun j₂ =>
      (ha _ _ (starIdx_ne_of_left_ne hne)).resolve_left hj₁

/-- If `B` is a subuniverse absorbed by `s`, then `starComp t s` also absorbs `B`. -/
theorem absorbsBy_starComp_right {σ : AlgSignature.{u}} {A : Type v} {𝒜 : FinAlg σ A}
    {B : Set A} (hB : 𝒜.IsSubuniverse B) {p q : ℕ}
    {t : (Fin p → A) → A} {s : (Fin q → A) → A}
    (ht : t ∈ 𝒜.clone.ops p) (hs : 𝒜.AbsorbsBy B s) :
    𝒜.AbsorbsBy B (starComp t s) := by
  refine ⟨starComp_mem_clone ht hs.1, fun a ha => ?_⟩
  exact hB.termOp (FinAlg.mem_clone_iff.mp ht) fun i =>
    hs.2 _ fun j₁ j₂ hne => ha _ _ (starIdx_ne_of_right_ne hne)

/-- Transitivity of absorption via star composition (Appendix A.3). -/
theorem absorbsBy_trans {σ : AlgSignature.{u}} {A : Type v} {𝒜 : FinAlg σ A}
    {B C : Set A} (hCB : C ⊆ B) (hC : 𝒜.IsSubuniverse C)
    {p q : ℕ} {s : (Fin p → A) → A} {t : (Fin q → A) → A}
    (hs_mem : s ∈ 𝒜.clone.ops p)
    (hs_abs : ∀ a : Fin p → A, (∀ i, a i ∈ B) → (∀ i j, i ≠ j → a i ∈ C ∨ a j ∈ C) → s a ∈ C)
    (ht : 𝒜.AbsorbsBy B t) :
    𝒜.AbsorbsBy C (starComp s t) := by
  refine ⟨starComp_mem_clone hs_mem ht.1, fun a ha => ?_⟩
  apply hs_abs
  · intro i
    exact ht.2 _ fun j₁ j₂ hne =>
      (ha _ _ (starIdx_ne_of_right_ne hne)).imp (fun h => hCB h) (fun h => hCB h)
  · intro i₁ i₂ hne
    by_cases h1 : ∀ j : Fin q, a (starIdx i₁ j) ∈ C
    · exact Or.inl (hC.termOp (FinAlg.mem_clone_iff.mp ht.1) h1)
    · right
      push Not at h1
      obtain ⟨j₁, hj₁⟩ := h1
      exact hC.termOp (FinAlg.mem_clone_iff.mp ht.1) fun j₂ =>
        (ha _ _ (starIdx_ne_of_left_ne hne)).resolve_left hj₁

/-- Intersection of two absorbing subuniverses is an absorbing subuniverse. -/
theorem absorbsAny_inter {σ : AlgSignature.{u}} {A : Type v} {𝒜 : FinAlg σ A}
    {B C : Set A} (hB : 𝒜.AbsorbsAny B) (hC : 𝒜.AbsorbsAny C) :
    𝒜.AbsorbsAny (B ∩ C) := by
  obtain ⟨hBsub, p, t, ht⟩ := hB
  obtain ⟨hCsub, q, s, hs⟩ := hC
  refine ⟨hBsub.inter hCsub, p * q, starComp t s, starComp_mem_clone ht.1 hs.1, fun a ha => ?_⟩
  have ht' := absorbsBy_starComp_left hBsub ht hs.1
  have hs' := absorbsBy_starComp_right hCsub ht.1 hs
  exact ⟨ht'.2 a fun i j hne => (ha i j hne).imp And.left And.left,
    hs'.2 a fun i j hne => (ha i j hne).imp And.right And.right⟩

/-! ### PP-Definitions of Standard Relation Operations (Appendix A.2) -/

/-- Inverse `-R` is pp-definable from `R`. -/
theorem ppDef_relInv {A : Type v} {ℱ : RelFamily A} {R : Set (A × A)}
    (hR : PPDef ℱ 2 (binToRel2 R)) :
    PPDef ℱ 2 (binToRel2 (relInv R)) := by
  have heq : binToRel2 (relInv R) =
      {x : Fin 2 → A | x ∘ (![1, 0] : Fin 2 → Fin 2) ∈ binToRel2 R} := by
    ext x
    simp only [mem_binToRel2_iff, mem_relInv_iff, Set.mem_ofPred_eq, Function.comp_apply]
    rfl
  rw [heq]
  exact PPDef.subst ![1, 0] hR

/-- Composition `R + S` is pp-definable from `{R, S}`. -/
theorem ppDef_relComp {A : Type v} {ℱ : RelFamily A} {R S : Set (A × A)}
    (hR : PPDef ℱ 2 (binToRel2 R)) (hS : PPDef ℱ 2 (binToRel2 S)) :
    PPDef ℱ 2 (binToRel2 (relComp R S)) := by
  let R3 : Set (Fin 3 → A) := {x | x ∘ (![0, 2] : Fin 2 → Fin 3) ∈ binToRel2 R}
  let S3 : Set (Fin 3 → A) := {x | x ∘ (![2, 1] : Fin 2 → Fin 3) ∈ binToRel2 S}
  have hRS : PPDef ℱ 3 (R3 ∩ S3) := PPDef.inter (PPDef.subst ![0, 2] hR) (PPDef.subst ![2, 1] hS)
  have heq : binToRel2 (relComp R S) = relProj (![0, 1] : Fin 2 → Fin 3) (R3 ∩ S3) := by
    ext x
    simp only [mem_binToRel2_iff, mem_relComp_iff, mem_relProj_iff, R3, S3, Set.mem_ofPred_eq,
      Set.mem_inter_iff]
    constructor
    · rintro ⟨b, h1, h2⟩
      refine ⟨![x 0, x 1, b], ⟨h1, h2⟩, ?_⟩
      ext i; fin_cases i <;> rfl
    · rintro ⟨y, ⟨h1, h2⟩, hy⟩
      refine ⟨y 2, ?_, ?_⟩
      · have h0 : y 0 = x 0 := congrFun hy 0
        rw [← h0]; exact h1
      · have h1' : y 1 = x 1 := congrFun hy 1
        rw [← h1']; exact h2
  rw [heq]
  exact PPDef.project ![0, 1] hRS

/-- Difference `R - S` is pp-definable from `{R, S}`. -/
theorem ppDef_relSub {A : Type v} {ℱ : RelFamily A} {R S : Set (A × A)}
    (hR : PPDef ℱ 2 (binToRel2 R)) (hS : PPDef ℱ 2 (binToRel2 S)) :
    PPDef ℱ 2 (binToRel2 (relSub R S)) :=
  ppDef_relComp hR (ppDef_relInv hS)

/-- Iterated composition `relIterComp R k` is pp-definable from `R`. -/
theorem ppDef_relIterComp {A : Type v} {ℱ : RelFamily A} {R : Set (A × A)}
    (hR : PPDef ℱ 2 (binToRel2 R)) :
    ∀ k : ℕ, PPDef ℱ 2 (binToRel2 (relIterComp R k))
  | 0 => hR
  | k + 1 => ppDef_relComp (ppDef_relIterComp hR k) hR

/-- Finite intersections of pp-definable relations are pp-definable. -/
theorem ppDef_finset_iInter {A : Type v} {ι : Type*} {ℱ : RelFamily A} {n : ℕ}
    (s : Finset ι) {R : ι → Set (Fin n → A)} (hR : ∀ i ∈ s, PPDef ℱ n (R i)) :
    PPDef ℱ n (⋂ i ∈ s, R i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using (PPDef.univ (ℱ := ℱ) (n := n))
  | insert a s ha ih =>
    have heq : (⋂ i ∈ insert a s, R i) = R a ∩ (⋂ i ∈ s, R i) := by
      ext x
      simp only [Set.mem_iInter, Finset.mem_insert, Set.mem_inter_iff]
      constructor
      · intro h
        exact ⟨h a (Or.inl rfl), fun i hi => h i (Or.inr hi)⟩
      · rintro ⟨ha', hs'⟩ i (rfl | hi)
        · exact ha'
        · exact hs' i hi
    rw [heq]
    exact PPDef.inter (hR a (Finset.mem_insert_self a s))
      (ih fun i hi => hR i (Finset.mem_insert_of_mem hi))

/-- On a finite carrier `A`, `leftCenter R` (as a unary relation) is pp-definable from `R`. -/
theorem ppDef_leftCenter {A : Type v} [Finite A] {ℱ : RelFamily A} {R : Set (A × A)}
    (hR : PPDef ℱ 2 (binToRel2 R)) :
    PPDef ℱ 1 {x : Fin 1 → A | x 0 ∈ leftCenter R} := by
  have : Fintype A := Fintype.ofFinite A
  have heq : {x : Fin 1 → A | x 0 ∈ leftCenter R} =
      ⋂ b ∈ (Finset.univ : Finset A),
        relProj (![0] : Fin 1 → Fin 2)
          (binToRel2 R ∩ {y : Fin 2 → A | y 1 = b}) := by
    ext x
    simp only [Set.mem_ofPred_eq, mem_leftCenter_iff, Set.mem_iInter, Finset.mem_univ,
      forall_true_left, mem_relProj_iff, Set.mem_inter_iff, mem_binToRel2_iff]
    constructor
    · intro h b
      refine ⟨![x 0, b], ⟨h b, rfl⟩, ?_⟩
      ext i; fin_cases i; rfl
    · intro h b
      obtain ⟨y, ⟨hyR, hy1⟩, hyx⟩ := h b
      have hy0 : y 0 = x 0 := congrFun hyx 0
      rw [← hy0, ← hy1]
      exact hyR
  rw [heq]
  exact ppDef_finset_iInter Finset.univ fun b _ =>
    PPDef.project ![0] (PPDef.inter hR (PPDef.const 1 b))

/-- On a finite carrier `A`, `rightCenter R` (as a unary relation) is pp-definable from `R`. -/
theorem ppDef_rightCenter {A : Type v} [Finite A] {ℱ : RelFamily A} {R : Set (A × A)}
    (hR : PPDef ℱ 2 (binToRel2 R)) :
    PPDef ℱ 1 {x : Fin 1 → A | x 0 ∈ rightCenter R} :=
  ppDef_leftCenter (ppDef_relInv hR)

/-! ### Proposition 3.8: Relational Characterization of Projective Subuniverses -/

/-- Every projective subset of `𝒜` is a subuniverse (Remark after Def 3.7). -/
theorem IsProjective.isSubuniverse {σ : AlgSignature.{u}} {A : Type v} {𝒜 : FinAlg σ A}
    {B : Set A} (hB : 𝒜.IsProjective B) : 𝒜.IsSubuniverse B := by
  intro s x hx
  obtain ⟨i, hi⟩ := hB (σ.arity s) (𝒜.interp s) (𝒜.interp_mem_clone s)
  exact hi x (hx i)

/-- Proposition 3.8 (Lemma 3.2 in Marković–Maróti–McKenzie 2012): `B` is a projective subuniverse
of `𝒜` iff for every `n`, the relation `B(x₁) ∨ ... ∨ B(xₙ)` is a subpower of `𝒜`. -/
theorem prop_cubetermblocker {σ : AlgSignature.{u}} {A : Type v} {𝒜 : FinAlg σ A}
    (B : Set A) :
    𝒜.IsProjective B ↔ ∀ n : ℕ, 𝒜.IsSubpower {x : Fin n → A | ∃ i : Fin n, x i ∈ B} := by
  constructor
  · intro hproj n s a ha
    obtain ⟨j, hj⟩ := hproj (σ.arity s) (𝒜.interp s) (𝒜.interp_mem_clone s)
    obtain ⟨i, hi⟩ := Set.mem_ofPred.mp (ha j)
    exact Set.mem_ofPred.mpr ⟨i, hj (fun k => a k i) hi⟩
  · intro hsub n f hf
    by_contra hno
    push Not at hno
    choose a haB hfa using hno
    have hfpoly := (hsub n).isPolymorphism_termOp (FinAlg.mem_clone_iff.mp hf)
    have hcol : ∀ j : Fin n, (fun i : Fin n => a i j) ∈ {x : Fin n → A | ∃ i, x i ∈ B} :=
      fun j => Set.mem_ofPred.mpr ⟨j, haB j⟩
    obtain ⟨i, hi⟩ := Set.mem_ofPred.mp (hfpoly (fun j i => a i j) hcol)
    exact hfa i hi

/-! ### Lemma A.1: Absorption and PP-Definitions -/

/-- Lemma A.1 (common-witness form): if `R` is pp-defined from subpowers `R₁, ..., Rₖ` and `Sᵢ`
absorbs `Rᵢ` via the same term operation `t`, then the correspondingly pp-defined `S` absorbs `R`
via `t`. -/
theorem lem_absorption_and_pp_same_witness {A : Type v}
    {n m k : ℕ} {r : Fin k → ℕ}
    {R : ∀ j : Fin k, Set (Fin (r j) → A)} {S : ∀ j : Fin k, Set (Fin (r j) → A)}
    (coord : ∀ j : Fin k, Fin (r j) → Fin n ⊕ Fin m)
    (hSR : ∀ j, S j ⊆ R j)
    {p : ℕ} {t : (Fin p → A) → A}
    (habs : ∀ j : Fin k, ∀ a : Fin p → Fin (r j) → A,
      (∀ l, a l ∈ R j) →
      (∀ l₁ l₂, l₁ ≠ l₂ → a l₁ ∈ S j ∨ a l₂ ∈ S j) →
      (fun u => t (fun l => a l u)) ∈ S j) :
    let Rdef : Set (Fin n → A) :=
      {x | ∃ y : Fin m → A, ∀ j : Fin k, (Sum.elim x y ∘ coord j) ∈ R j}
    let Sdef : Set (Fin n → A) :=
      {x | ∃ y : Fin m → A, ∀ j : Fin k, (Sum.elim x y ∘ coord j) ∈ S j}
    Sdef ⊆ Rdef ∧
    ∀ a : Fin p → Fin n → A,
      (∀ l, a l ∈ Rdef) →
      (∀ l₁ l₂, l₁ ≠ l₂ → a l₁ ∈ Sdef ∨ a l₂ ∈ Sdef) →
      (fun u => t (fun l => a l u)) ∈ Sdef := by
  intro Rdef Sdef
  refine ⟨fun x ⟨y, hy⟩ => ⟨y, fun j => hSR j (hy j)⟩, fun a haR haS => ?_⟩
  classical
  have hy_ex : ∀ l : Fin p, ∃ y : Fin m → A,
      (∀ j, (Sum.elim (a l) y ∘ coord j) ∈ R j) ∧
      (a l ∈ Sdef → ∀ j, (Sum.elim (a l) y ∘ coord j) ∈ S j) := by
    intro l
    by_cases hl : a l ∈ Sdef
    · obtain ⟨y, hy⟩ := hl
      exact ⟨y, fun j => hSR j (hy j), fun _ => hy⟩
    · obtain ⟨y, hy⟩ := haR l
      exact ⟨y, hy, fun h => absurd h hl⟩
  choose y hyR hyS using hy_ex
  refine ⟨fun v => t (fun l => y l v), fun j => ?_⟩
  have hcomb : (Sum.elim (fun u => t (fun l => a l u)) (fun v => t (fun l => y l v)) ∘ coord j) =
      fun w => t (fun l => (Sum.elim (a l) (y l) ∘ coord j) w) := by
    funext w
    cases h : coord j w <;> simp [h]
  rw [hcomb]
  exact habs j (fun l => Sum.elim (a l) (y l) ∘ coord j) (fun l => hyR l j) fun l₁ l₂ hne =>
    (haS l₁ l₂ hne).imp (fun h => hyS l₁ h j) (fun h => hyS l₂ h j)

/-- Lemma A.1 (general form): if `Rᵢ` are subpowers of `𝒜` and `Sᵢ ◁ Rᵢ` are absorbing
subpowers, then the correspondingly pp-defined `S` absorbs `R`. -/
theorem lem_absorption_and_pp {σ : AlgSignature.{u}} {A : Type v} {𝒜 : FinAlg σ A}
    {n m k : ℕ} {r : Fin k → ℕ}
    {R : ∀ j : Fin k, Set (Fin (r j) → A)} {S : ∀ j : Fin k, Set (Fin (r j) → A)}
    (coord : ∀ j : Fin k, Fin (r j) → Fin n ⊕ Fin m)
    (hRsub : ∀ j, 𝒜.IsSubpower (R j))
    (hSsub : ∀ j, 𝒜.IsSubpower (S j))
    (hSR : ∀ j, S j ⊆ R j)
    (habs : ∀ j : Fin k, ∃ (p : ℕ) (t : (Fin p → A) → A),
      t ∈ 𝒜.clone.ops p ∧
      ∀ a : Fin p → Fin (r j) → A, (∀ l, a l ∈ R j) →
        (∀ l₁ l₂, l₁ ≠ l₂ → a l₁ ∈ S j ∨ a l₂ ∈ S j) →
        (fun u => t (fun l => a l u)) ∈ S j) :
    let Rdef : Set (Fin n → A) :=
      {x | ∃ y : Fin m → A, ∀ j : Fin k, (Sum.elim x y ∘ coord j) ∈ R j}
    let Sdef : Set (Fin n → A) :=
      {x | ∃ y : Fin m → A, ∀ j : Fin k, (Sum.elim x y ∘ coord j) ∈ S j}
    𝒜.IsSubpower Rdef ∧ 𝒜.IsSubpower Sdef ∧ Sdef ⊆ Rdef ∧
    ∃ (p : ℕ) (t : (Fin p → A) → A),
      t ∈ 𝒜.clone.ops p ∧
      ∀ a : Fin p → Fin n → A, (∀ l, a l ∈ Rdef) →
        (∀ l₁ l₂, l₁ ≠ l₂ → a l₁ ∈ Sdef ∨ a l₂ ∈ Sdef) →
        (fun u => t (fun l => a l u)) ∈ Sdef := by
  have hcommon : ∀ (m' : ℕ) (hm' : m' ≤ k),
      ∃ (p : ℕ) (t : (Fin p → A) → A), t ∈ 𝒜.clone.ops p ∧
        ∀ (j : Fin k), j.1 < m' → ∀ a : Fin p → Fin (r j) → A, (∀ l, a l ∈ R j) →
          (∀ l₁ l₂, l₁ ≠ l₂ → a l₁ ∈ S j ∨ a l₂ ∈ S j) →
          (fun u => t (fun l => a l u)) ∈ S j := by
    intro m'
    induction m' with
    | zero =>
      intro _
      exact ⟨1, fun x => x 0, 𝒜.clone.proj 0, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
    | succ m' ih =>
      intro hm'
      obtain ⟨p, t, ht, ht_abs⟩ := ih (Nat.le_of_succ_le hm')
      let j₀ : Fin k := ⟨m', hm'⟩
      obtain ⟨q, s, hs, hs_abs⟩ := habs j₀
      refine ⟨p * q, starComp t s, starComp_mem_clone ht hs, fun j hj a haR haS => ?_⟩
      by_cases hjm : j.1 < m'
      · have hsR : ∀ i : Fin p, (fun u => s (fun l => a (starIdx i l) u)) ∈ R j :=
          fun i => (hRsub j).isPolymorphism_termOp (FinAlg.mem_clone_iff.mp hs) _ (fun l => haR _)
        exact ht_abs j hjm (fun i u => s (fun l => a (starIdx i l) u)) hsR fun i₁ i₂ hne => by
          by_cases h1 : ∀ l : Fin q, a (starIdx i₁ l) ∈ S j
          · exact Or.inl ((hSsub j).isPolymorphism_termOp (FinAlg.mem_clone_iff.mp hs) _ h1)
          · right
            push Not at h1
            obtain ⟨l₁, hl₁⟩ := h1
            exact (hSsub j).isPolymorphism_termOp (FinAlg.mem_clone_iff.mp hs) _ fun l₂ =>
              (haS _ _ (starIdx_ne_of_left_ne hne)).resolve_left hl₁
      · have hjeq : j = j₀ := Fin.ext (by dsimp [j₀]; omega)
        subst hjeq
        exact (hSsub j₀).isPolymorphism_termOp (FinAlg.mem_clone_iff.mp ht)
          (fun i u => s (fun l => a (starIdx i l) u)) fun i =>
            hs_abs (fun l => a (starIdx i l)) (fun l => haR _) fun l₁ l₂ hne =>
              haS _ _ (starIdx_ne_of_right_ne hne)
  obtain ⟨p, t, ht, ht_abs⟩ := hcommon k le_rfl
  intro Rdef Sdef
  have hRdef : 𝒜.IsSubpower Rdef := by
    intro s a ha
    choose y hy using ha
    refine ⟨fun v => 𝒜.interp s (fun l => y l v), fun j => ?_⟩
    have hcomb : (Sum.elim (fun u => 𝒜.interp s (fun l => a l u))
        (fun v => 𝒜.interp s (fun l => y l v)) ∘ coord j) =
        fun w => 𝒜.interp s (fun l => (Sum.elim (a l) (y l) ∘ coord j) w) := by
      funext w; cases h : coord j w <;> simp [h]
    rw [hcomb]
    exact hRsub j s _ (fun l => hy l j)
  have hSdef : 𝒜.IsSubpower Sdef := by
    intro s a ha
    choose y hy using ha
    refine ⟨fun v => 𝒜.interp s (fun l => y l v), fun j => ?_⟩
    have hcomb : (Sum.elim (fun u => 𝒜.interp s (fun l => a l u))
        (fun v => 𝒜.interp s (fun l => y l v)) ∘ coord j) =
        fun w => 𝒜.interp s (fun l => (Sum.elim (a l) (y l) ∘ coord j) w) := by
      funext w; cases h : coord j w <;> simp [h]
    rw [hcomb]
    exact hSsub j s _ (fun l => hy l j)
  obtain ⟨hsub, habs'⟩ := lem_absorption_and_pp_same_witness coord hSR (fun j => ht_abs j j.2)
  exact ⟨hRdef, hSdef, hsub, p, t, ht, habs'⟩

/-- Special case of Lemma A.1: if `R ≤_sd 𝒜²` and `B` absorbs `𝒜` by `t`, then `B + R` absorbs
`𝒜` by `t`. -/
theorem absorbsBy_setImage {σ : AlgSignature.{u}} {A : Type v} {𝒜 : FinAlg σ A}
    {B : Set A} {R : Set (A × A)} (hR : (𝒜.prod 𝒜).IsSubuniverse R)
    (hsub : IsSubdirect₂ R) {p : ℕ} {t : (Fin p → A) → A} (ht : 𝒜.AbsorbsBy B t) :
    𝒜.AbsorbsBy (setImage B R) t := by
  refine ⟨ht.1, fun a ha => ?_⟩
  classical
  have hpair : ∀ i : Fin p, ∃ c : A, (c, a i) ∈ R ∧ (a i ∈ setImage B R → c ∈ B) := by
    intro i
    by_cases hi : a i ∈ setImage B R
    · obtain ⟨c, hcB, hcR⟩ := hi
      exact ⟨c, hcR, fun _ => hcB⟩
    · obtain ⟨c, hcR⟩ := hsub.2 (a i)
      exact ⟨c, hcR, fun h => absurd h hi⟩
  choose c hcR hcB using hpair
  refine ⟨t c, ht.2 c fun i j hne => (ha i j hne).imp (hcB i) (hcB j), ?_⟩
  have hpoly := ((isSubpower_binToRel2_iff 𝒜 R).mpr hR).isPolymorphism_termOp
    (FinAlg.mem_clone_iff.mp ht.1)
  exact hpoly (fun i => ![c i, a i]) (fun i => hcR i)

/-! ### Proposition A.2: Blocker Characterization of `n`-Absorption -/

/-- Proposition A.2 (Proposition 2.14 in Barto–Kozik 2016): for a finite algebra `𝒜`, a
subuniverse `B ≤ 𝒜`, and `n > 0`, `B ◁_n 𝒜` iff for every `a₁, ..., aₙ ∈ A^n` with `aᵢ(j) ∈ B`
for `i ≠ j`, `Sg_{𝒜^n}(a₁, ..., aₙ) ∩ B^n ≠ ∅`. -/
theorem prop_abs_blockers {σ : AlgSignature.{u}} {A : Type v} [Finite A]
    {𝒜 : FinAlg σ A} {B : Set A} (hB : 𝒜.IsSubuniverse B) {n : ℕ} (hn : 0 < n) :
    𝒜.Absorbs n B ↔
      ∀ a : Fin n → Fin n → A, (∀ i j : Fin n, i ≠ j → a i j ∈ B) →
        ((𝒜.pow (Fin n)).Sg (Set.range a) ∩ {x | ∀ j : Fin n, x j ∈ B}).Nonempty := by
  constructor
  · rintro ⟨_, t, ht_mem, ht_abs⟩ a ha
    refine ⟨fun j => t (fun i => a i j), ?_, ?_⟩
    · rw [FinAlg.mem_sg_range_iff _ hn]
      exact ⟨fun x j => t (fun i => x i j),
        FinAlg.termOp_pow_of_termOp (Fin n) (FinAlg.mem_clone_iff.mp ht_mem), rfl⟩
    · intro j
      exact ht_abs (fun i => a i j) fun i₁ i₂ hne => by
        by_cases h1 : i₁ = j
        · right; exact ha i₂ j (fun h => hne (h1.trans h.symm))
        · left; exact ha i₁ j h1
  · intro hblock
    classical
    have : Fintype A := Fintype.ofFinite A
    refine ⟨hB, ?_⟩
    let T : Finset (Fin n → A) :=
      Finset.univ.filter fun u : Fin n → A => ∀ i j : Fin n, i ≠ j → u i ∈ B ∨ u j ∈ B
    have hstep : ∀ (k : ℕ) (S : Finset (Fin n → A)), S ⊆ T → S.card ≤ k →
        ∃ t : (Fin n → A) → A, t ∈ 𝒜.clone.ops n ∧ ∀ u ∈ S, t u ∈ B := by
      intro k
      induction k with
      | zero =>
        intro S _ hcard
        have hS : S = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
        exact ⟨fun x => x ⟨0, hn⟩, 𝒜.clone.proj ⟨0, hn⟩, fun u hu => by simp [hS] at hu⟩
      | succ k ih =>
        intro S hST hcard
        by_cases hle : S.card ≤ n
        · by_cases hcol : ∃ i : Fin n, ∀ u ∈ S, u i ∈ B
          · obtain ⟨i, hi⟩ := hcol
            exact ⟨fun x => x i, 𝒜.clone.proj i, hi⟩
          · push Not at hcol
            choose u huS hui using hcol
            have hinj : Function.Injective u := by
              intro i₁ i₂ heq
              by_contra hne
              have huT := Finset.mem_filter.mp (hST (huS i₁))
              rcases huT.2 i₁ i₂ hne with h1 | h2
              · exact hui i₁ h1
              · rw [heq] at h2; exact hui i₂ h2
            have hcard_eq : (Finset.univ.image u).card = n := by
              rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
            have himg_sub : Finset.univ.image u ⊆ S := by
              intro x hx
              obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
              exact huS i
            have himg_eq : Finset.univ.image u = S :=
              Finset.eq_of_subset_of_card_le himg_sub (by omega)
            let a : Fin n → Fin n → A := fun i j => u j i
            have ha : ∀ i j : Fin n, i ≠ j → a i j ∈ B := by
              intro i j hne
              have huT := Finset.mem_filter.mp (hST (huS j))
              exact (huT.2 i j hne).resolve_right (hui j)
            obtain ⟨x, hxSg, hxB⟩ := hblock a ha
            rw [FinAlg.mem_sg_range_iff _ hn] at hxSg
            obtain ⟨g, hg, hgx⟩ := hxSg
            obtain ⟨t, ht, hgt⟩ := (FinAlg.termOp_pow_iff).mp hg
            refine ⟨t, FinAlg.mem_clone_iff.mpr ht, fun v hv => ?_⟩
            rw [← himg_eq] at hv
            obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv
            have hxj := congrFun hgx j
            rw [hgt a j] at hxj
            have hxj' : t (u j) = x j := hxj
            rw [hxj']
            exact hxB j
        · have hgt : n < S.card := Nat.lt_of_not_ge hle
          let eS : Fin (Fintype.card S) ≃ S := (Fintype.equivFin S).symm
          let e : Fin n ↪ S :=
            (Fin.castLEEmb (by rw [Fintype.card_coe]; omega)).trans eS.toEmbedding
          have hsub_ih : ∀ r : Fin n,
              ∃ t : (Fin n → A) → A, t ∈ 𝒜.clone.ops n ∧
                ∀ v ∈ S.erase (e r).1, t v ∈ B := by
            intro r
            have hsubT : S.erase (e r).1 ⊆ T := (Finset.erase_subset _ _).trans hST
            have hcard' : (S.erase (e r).1).card ≤ k := by
              have hmem : (e r).1 ∈ S := (e r).2
              rw [Finset.card_erase_of_mem hmem]
              omega
            exact ih (S.erase (e r).1) hsubT hcard'
          choose tr htr_mem htr_B using hsub_ih
          let a : Fin n → Fin n → A := fun r j => tr r (e j).1
          have ha : ∀ r j : Fin n, r ≠ j → a r j ∈ B := by
            intro r j hne
            apply htr_B r
            rw [Finset.mem_erase]
            refine ⟨fun heq => hne (e.injective (Subtype.ext heq)).symm, (e j).2⟩
          obtain ⟨x, hxSg, hxB⟩ := hblock a ha
          rw [FinAlg.mem_sg_range_iff _ hn] at hxSg
          obtain ⟨g, hg, hgx⟩ := hxSg
          obtain ⟨h, hh, hgh⟩ := (FinAlg.termOp_pow_iff).mp hg
          refine ⟨fun v => h (fun r => tr r v),
            𝒜.clone.comp hn hn (FinAlg.mem_clone_iff.mpr hh) htr_mem, fun v hv => ?_⟩
          by_cases hmem : ∃ j : Fin n, (e j).1 = v
          · obtain ⟨j, rfl⟩ := hmem
            have hxj := congrFun hgx j
            rw [hgh a j] at hxj
            dsimp only
            have hval : h (fun r => tr r (e j).1) = x j := hxj
            rw [hval]
            exact hxB j
          · push Not at hmem
            apply hB.termOp hh
            intro r
            apply htr_B r
            rw [Finset.mem_erase]
            exact ⟨fun heq => hmem r heq.symm, hv⟩
    obtain ⟨t, ht_mem, ht_T⟩ := hstep T.card T (Finset.Subset.refl T) le_rfl
    refine ⟨t, ht_mem, fun u hu => ht_T u (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩)⟩

/-! ### Proposition A.3: Relational Characterization of Strong Projectivity -/

/-- Proposition A.3: `B ⊆ A` is a strongly projective subuniverse of `𝒜` iff the ternary relation
`R(x, y, z) := B(x) ∨ (y = z)` is a subpower of `𝒜`. -/
theorem prop_rel_descr_strong_blocking {σ : AlgSignature.{u}} {A : Type v}
    (𝒜 : FinAlg σ A) (B : Set A) :
    𝒜.IsStronglyProjective B ↔
      𝒜.IsSubpower {x : Fin 3 → A | x 0 ∈ B ∨ x 1 = x 2} := by
  constructor
  · intro hsp s a ha
    by_contra hnot
    simp only [Set.mem_ofPred_eq, not_or] at hnot
    obtain ⟨h0, h12⟩ := hnot
    let m := σ.arity s
    have hchange : ∀ k : ℕ, k ≤ m →
        𝒜.interp s (fun j => if j.1 < k then a j 2 else a j 1) =
        𝒜.interp s (fun j => a j 1) := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        rw [← ih (Nat.le_of_succ_le hk)]
        let j₀ : Fin m := ⟨k, hk⟩
        by_cases h12j : a j₀ 1 = a j₀ 2
        · congr 1
          funext j
          by_cases hlt : j.1 < k
          · have hlt' : j.1 < k + 1 := by omega
            simp [hlt, hlt']
          · by_cases heq : j.1 = k
            · have hjeq : j = j₀ := Fin.ext heq
              subst hjeq
              simp [j₀, h12j]
            · have hlt' : ¬ (j.1 < k + 1) := by omega
              simp [hlt, hlt']
        · have hjB : a j₀ 0 ∈ B := (Set.mem_ofPred.mp (ha j₀)).resolve_right h12j
          have hnotess : ¬ IsEssentialCoord (𝒜.interp s) j₀ := by
            intro hess
            exact h0 (hsp m (𝒜.interp s) (𝒜.interp_mem_clone s) j₀ hess (fun j => a j 0) hjB)
          by_contra hne
          apply hnotess
          refine ⟨fun j => if j.1 < k + 1 then a j 2 else a j 1,
            fun j => if j.1 < k then a j 2 else a j 1, ?_, hne⟩
          intro j hjne
          have hne_val : j.1 ≠ k := fun h => hjne (Fin.ext h)
          by_cases hlt : j.1 < k
          · have hlt' : j.1 < k + 1 := by omega
            simp [hlt, hlt']
          · have hlt' : ¬ (j.1 < k + 1) := by omega
            simp [hlt, hlt']
    have hfull := hchange m le_rfl
    have hrew : (fun j : Fin m => if j.1 < m then a j 2 else a j 1) = fun j => a j 2 := by
      funext j; simp [j.2]
    rw [hrew] at hfull
    exact h12 hfull.symm
  · intro hsub n f hf i ⟨c, c', hcc', hfc⟩ a haB
    have hfpoly := hsub.isPolymorphism_termOp (FinAlg.mem_clone_iff.mp hf)
    have hrows : ∀ j : Fin n, (![a j, c j, c' j] : Fin 3 → A) ∈
        {x : Fin 3 → A | x 0 ∈ B ∨ x 1 = x 2} := by
      intro j
      apply Set.mem_ofPred.mpr
      by_cases hj : j = i
      · left; rw [hj]; exact haB
      · right; exact hcc' j hj
    have hres := Set.mem_ofPred.mp (hfpoly (fun j => ![a j, c j, c' j]) hrows)
    exact hres.resolve_right hfc

/-! ### Proposition 4.8: Strongly Functional Ternary Subpower Implies Abelianness -/

/-- Proposition 4.8: if `R ≤ 𝒜³` is a strongly functional ternary subpower of a finite nonempty
algebra `𝒜`, then `𝒜` is abelian. -/
theorem prop_impliesAbelian {σ : AlgSignature.{u}} {A : Type v} [Finite A] [Nonempty A]
    {𝒜 : FinAlg σ A} {R : Set (Fin 3 → A)}
    (hRsub : 𝒜.IsSubpower R) (hRsf : FinAlg.IsStronglyFunctional R) :
    𝒜.IsAbelian := by
  have : Fintype A := Fintype.ofFinite A
  let S : Set ((A × A) × (A × A)) :=
    {p | ∃ u v u' v' : A,
      ![u, v, p.1.1] ∈ R ∧ ![u, v', p.1.2] ∈ R ∧
      ![u', v, p.2.1] ∈ R ∧ ![u', v', p.2.2] ∈ R}
  have hSsub : ((𝒜.prod 𝒜).prod (𝒜.prod 𝒜)).IsSubuniverse S := by
    intro s x hx
    choose u v u' v' h1 h2 h3 h4 using hx
    refine ⟨𝒜.interp s u, 𝒜.interp s v, 𝒜.interp s u', 𝒜.interp s v', ?_, ?_, ?_, ?_⟩
    · have h := hRsub s (fun i => ![u i, v i, (x i).1.1]) h1
      convert h using 1; ext j; fin_cases j <;> rfl
    · have h := hRsub s (fun i => ![u i, v' i, (x i).1.2]) h2
      convert h using 1; ext j; fin_cases j <;> rfl
    · have h := hRsub s (fun i => ![u' i, v i, (x i).2.1]) h3
      convert h using 1; ext j; fin_cases j <;> rfl
    · have h := hRsub s (fun i => ![u' i, v' i, (x i).2.2]) h4
      convert h using 1; ext j; fin_cases j <;> rfl
  have hSrefl : ∀ p : A × A, (p, p) ∈ S := by
    intro ⟨x₁, x₂⟩
    obtain ⟨u⟩ := ‹Nonempty A›
    obtain ⟨t₁, ht₁R, ht₁0, ht₁2⟩ := hRsf.1 0 2 (by decide) u x₁
    obtain ⟨t₂, ht₂R, ht₂0, ht₂2⟩ := hRsf.1 0 2 (by decide) u x₂
    have ht₁eq : ![u, t₁ 1, x₁] = t₁ := by
      ext i; fin_cases i
      · exact ht₁0.symm
      · rfl
      · exact ht₁2.symm
    have ht₂eq : ![u, t₂ 1, x₂] = t₂ := by
      ext i; fin_cases i
      · exact ht₂0.symm
      · rfl
      · exact ht₂2.symm
    refine ⟨u, t₁ 1, u, t₂ 1, ?_, ?_, ?_, ?_⟩ <;> simp [ht₁eq, ht₂eq, ht₁R, ht₂R]
  have hSdiag : ∀ x y : A, ((x, x), (y, y)) ∈ S := by
    intro x y
    obtain ⟨u⟩ := ‹Nonempty A›
    obtain ⟨t₁, ht₁R, ht₁0, ht₁2⟩ := hRsf.1 0 2 (by decide) u x
    obtain ⟨t₂, ht₂R, ht₂1, ht₂2⟩ := hRsf.1 1 2 (by decide) (t₁ 1) y
    have ht₁eq : ![u, t₁ 1, x] = t₁ := by
      ext i; fin_cases i
      · exact ht₁0.symm
      · rfl
      · exact ht₁2.symm
    have ht₂eq : ![t₂ 0, t₁ 1, y] = t₂ := by
      ext i; fin_cases i
      · rfl
      · exact ht₂1.symm
      · exact ht₂2.symm
    refine ⟨u, t₁ 1, t₂ 0, t₁ 1, ?_, ?_, ?_, ?_⟩ <;> simp [ht₁eq, ht₂eq, ht₁R, ht₂R]
  have hSpres_diag : ∀ p q : A × A, (p, q) ∈ S → (p.1 = p.2 ↔ q.1 = q.2) := by
    rintro ⟨x₁, x₂⟩ ⟨y₁, y₂⟩ ⟨u, v, u', v', h1, h2, h3, h4⟩
    constructor
    · intro hx
      have hvv' : v = v' := by
        have heq := hRsf.2 _ h1 _ h2 0 2 (by decide) rfl hx
        exact congrFun heq 1
      rw [hvv'] at h3
      exact congrFun (hRsf.2 _ h3 _ h4 0 1 (by decide) rfl rfl) 2
    · intro hy
      have hvv' : v = v' := by
        have heq := hRsf.2 _ h3 _ h4 0 2 (by decide) rfl hy
        exact congrFun heq 1
      rw [hvv'] at h1
      exact congrFun (hRsf.2 _ h1 _ h2 0 1 (by decide) rfl rfl) 2
  let θ := linkedCongruence hSsub (fun p => ⟨p, hSrefl p⟩)
  refine ⟨θ, ?_, ?_⟩
  · intro a b
    exact (relIterComp_relSub_eq_eqvGen (fun p => ⟨p, hSrefl p⟩) (a, a) (b, b)).mpr
      (Relation.ReflTransGen.single ⟨(b, b), hSdiag a b, hSrefl (b, b)⟩)
  · intro a b c hab
    have hrtg := (relIterComp_relSub_eq_eqvGen (fun p => ⟨p, hSrefl p⟩) (a, b) (c, c)).mp hab
    suffices ∀ p q : A × A,
        Relation.ReflTransGen (fun x y => (x, y) ∈ relSub S S) p q → (p.1 = p.2 ↔ q.1 = q.2) by
      exact (this (a, b) (c, c) hrtg).mpr rfl
    intro p q h
    induction h with
    | refl => exact Iff.rfl
    | tail _ hstep ih =>
      obtain ⟨r, h1, h2⟩ := hstep
      exact ih.trans ((hSpres_diag _ r h1).trans (hSpres_diag _ r h2).symm)

end Papers.arxiv_2104_11808
