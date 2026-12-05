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

public import Papers.arxiv_2104_11808.Defs
public import Papers.arxiv_2104_11808.Section6Omitting
public import Papers.arxiv_2104_11808.Section6SynTerm

import Papers.arxiv_2104_11808.Section4Connected
import Papers.arxiv_2104_11808.CyclicTerms
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases

/-!
# Section 6 (Part 4d): CSP Bounded Width, `(iv) → (i)`, and Linkage Reduction

This module defines CSP instances, `(k, l)`-minimality, width `(k, l)`, and bounded width
(`CSPConstraint`, `CSPInstance`, `CSPInstance.IsSolution`, `CSPInstance.IsSat`,
`CSPInstance.IsKLMinimal`, `FinAlg.HasWidth`, `FinAlg.HasBoundedWidth`), and proves:
- `isAFree_of_hasWidth` and `isAFree_of_hasBoundedWidth`: Theorem 6.1 `(iv) → (i)`, using a
  two-equation unsatisfiable `(k, l)`-minimal linear instance on `l + 1` variables;
- `Good`, `good_of_isKLMinimal_2_3`, `isSat_of_good_singleton`: reduction of `(2, 3)`-minimal
  instances to `1`-minimal cycle-consistent instances;
- `shrink_not_linked`: Case 1 (linkage congruence reduction) of the bounded width induction.

## References

* L. Barto, Z. Brady, A. Bulatov, M. Kozik, D. Zhuk, *Unifying the Three Algebraic Approaches to
  the CSP via Minimal Taylor Algebras*, TheoretiCS 3 (2024), 11361 (arXiv:2104.11808).
-/

namespace Papers.arxiv_2104_11808

universe u v w

public section

/-! ### CSP Instances, `(k, l)`-Minimality, and Bounded Width -/

/-- A constraint over a finite algebra `𝒜` on `N` variables: a variable scope `S ⊆ Fin N`
together with a subpower relation `rel ≤ 𝒜^S`. -/
@[ext]
structure CSPConstraint {σ : AlgSignature.{u}} {A : Type v} (𝒜 : FinAlg σ A) (N : ℕ) where
  /-- Variables constrained by this constraint. -/
  scope : Finset (Fin N)
  /-- Allowed assignments to `scope`. -/
  rel : Set (scope → A)
  /-- Compatibility with all basic operations of `𝒜`. -/
  isSubpower : (𝒜.pow scope).IsSubuniverse rel

/-- A CSP instance over `𝒜` on `N` variables. -/
@[ext]
structure CSPInstance {σ : AlgSignature.{u}} {A : Type v} (𝒜 : FinAlg σ A) (N : ℕ) where
  /-- List of constraints. -/
  constraints : List (CSPConstraint 𝒜 N)

/-- An assignment `f : Fin N → A` satisfies `ℐ` if its restriction to every constraint's scope
lies in that constraint's relation. -/
@[expose] def CSPInstance.IsSolution {σ : AlgSignature.{u}} {A : Type v} {𝒜 : FinAlg σ A}
    {N : ℕ} (ℐ : CSPInstance 𝒜 N) (f : Fin N → A) : Prop :=
  ∀ c ∈ ℐ.constraints, (fun v : c.scope => f v.1) ∈ c.rel

/-- A CSP instance is satisfiable if it admits a solution. -/
@[expose] def CSPInstance.IsSat {σ : AlgSignature.{u}} {A : Type v} {𝒜 : FinAlg σ A}
    {N : ℕ} (ℐ : CSPInstance 𝒜 N) : Prop :=
  ∃ f : Fin N → A, ℐ.IsSolution f

/-- A CSP instance `ℐ` is `(k, l)`-minimal if every constraint relation is nonempty, every set of
at most `l` variables is contained in some constraint scope, and any two constraints agree on their
projections to every shared subset of at most `k` variables. -/
@[expose] def CSPInstance.IsKLMinimal {σ : AlgSignature.{u}} {A : Type v} {𝒜 : FinAlg σ A}
    {N : ℕ} (k l : ℕ) (ℐ : CSPInstance 𝒜 N) : Prop :=
  (∀ c ∈ ℐ.constraints, c.rel.Nonempty) ∧
  (∀ S : Finset (Fin N), S.card ≤ l → ∃ c ∈ ℐ.constraints, S ⊆ c.scope) ∧
  (∀ c₁ ∈ ℐ.constraints, ∀ c₂ ∈ ℐ.constraints, ∀ T : Finset (Fin N), T.card ≤ k →
    ∀ (h₁ : T ⊆ c₁.scope) (h₂ : T ⊆ c₂.scope) (g : T → A),
      (∃ f ∈ c₁.rel, ∀ v : T, f ⟨v.1, h₁ v.2⟩ = g v) ↔
      (∃ f ∈ c₂.rel, ∀ v : T, f ⟨v.1, h₂ v.2⟩ = g v))

/-- `𝒜` has width `(k, l)` if every `(k, l)`-minimal CSP instance over `𝒜` is satisfiable. -/
@[expose] def FinAlg.HasWidth {σ : AlgSignature.{u}} {A : Type v} (𝒜 : FinAlg σ A)
    (k l : ℕ) : Prop :=
  ∀ (N : ℕ) (ℐ : CSPInstance 𝒜 N), ℐ.IsKLMinimal k l → ℐ.IsSat

/-- Section 6: `𝒜` has bounded width if it has width `(k, l)` for some `1 ≤ k ≤ l`. -/
@[expose] def FinAlg.HasBoundedWidth {σ : AlgSignature.{u}} {A : Type v}
    (𝒜 : FinAlg σ A) : Prop :=
  ∃ k l : ℕ, 1 ≤ k ∧ k ≤ l ∧ 𝒜.HasWidth k l

/-! ### Theorem 6.1 `(iv) → (i)`: Bounded Width Implies `a`-Free -/

/-- Helper: any subalgebra `E ≤ 𝒜` with a surjective map `π : E → G` into a nontrivial finite
abelian group whose sum equations `∑ v, π (f v) = c` on `Fin (l + 1)` are subpowers rules out
width `(k, l)` for all `k ≤ l`. -/
private theorem not_hasWidth_of_sum_subpower {σ : AlgSignature.{u}} {A : Type v} {𝒜 : FinAlg σ A}
    {k l : ℕ} (hkl : k ≤ l)
    {E : Set A} {G : Type w} [AddCommGroup G] [Nontrivial G]
    (π : E → G) (hsurj : Function.Surjective π)
    (hsub : ∀ c : G, (𝒜.pow (Finset.univ : Finset (Fin (l + 1)))).IsSubuniverse
      {f | ∃ h : ∀ v, f v ∈ E, (∑ v : ↥(Finset.univ : Finset (Fin (l + 1))), π ⟨f v, h v⟩) = c}) :
    ¬ 𝒜.HasWidth k l := by
  classical
  intro hwidth
  obtain ⟨g₀, hg₀⟩ := exists_ne (0 : G)
  let relOf : G → Set (↥(Finset.univ : Finset (Fin (l + 1))) → A) := fun c =>
    {f | ∃ h : ∀ v, f v ∈ E, (∑ v : ↥(Finset.univ : Finset (Fin (l + 1))), π ⟨f v, h v⟩) = c}
  let c₁ : CSPConstraint 𝒜 (l + 1) := ⟨Finset.univ, relOf 0, hsub 0⟩
  let c₂ : CSPConstraint 𝒜 (l + 1) := ⟨Finset.univ, relOf g₀, hsub g₀⟩
  let ℐ : CSPInstance 𝒜 (l + 1) := ⟨[c₁, c₂]⟩
  have hproj : ∀ (c : G) (T : Finset (Fin (l + 1))) (hT : T.card ≤ l) (g : T → A),
      (∃ f ∈ relOf c, ∀ v : T, f ⟨v.1, Finset.mem_univ v.1⟩ = g v) ↔ ∀ v : T, g v ∈ E := by
    intro c T hT g
    constructor
    · rintro ⟨f, ⟨hfE, _⟩, hfg⟩ v
      rw [← hfg v]; exact hfE _
    · intro hgE
      have hTne : T ≠ Finset.univ := fun hall => by
        rw [hall, Finset.card_univ, Fintype.card_fin] at hT; omega
      have hex_j : ∃ j₀ : Fin (l + 1), j₀ ∉ T := by
        by_contra hall; push Not at hall
        exact hTne (Finset.eq_univ_iff_forall.mpr hall)
      obtain ⟨j₀, hj₀⟩ := hex_j
      obtain ⟨e₀, he₀⟩ := hsurj 0
      let sT : G := ∑ v : T, π ⟨g v, hgE v⟩
      obtain ⟨ej, hej⟩ := hsurj (c - sT)
      let f : ↥(Finset.univ : Finset (Fin (l + 1))) → A := fun v =>
        if hv : v.1 ∈ T then g ⟨v.1, hv⟩ else if v.1 = j₀ then ej.1 else e₀.1
      have hfE : ∀ v, f v ∈ E := fun v => by
        dsimp only [f]
        split_ifs with hv hEq
        · exact hgE ⟨v.1, hv⟩
        · exact ej.2
        · exact e₀.2
      refine ⟨f, ⟨hfE, ?_⟩, fun v => by simp [f, v.2]⟩
      let eUniv : ↥(Finset.univ : Finset (Fin (l + 1))) ≃ Fin (l + 1) :=
        { toFun := fun v => v.1
          invFun := fun i => ⟨i, Finset.mem_univ i⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      have hsum1 : (∑ v : ↥(Finset.univ : Finset (Fin (l + 1))), π ⟨f v, hfE v⟩) =
          ∑ i : Fin (l + 1), π ⟨f ⟨i, Finset.mem_univ i⟩, hfE ⟨i, Finset.mem_univ i⟩⟩ :=
        Fintype.sum_equiv eUniv _ _ (fun _ => rfl)
      rw [hsum1]
      have hval : ∀ i : Fin (l + 1),
          π ⟨f ⟨i, Finset.mem_univ i⟩, hfE ⟨i, Finset.mem_univ i⟩⟩ =
          if hi : i ∈ T then π ⟨g ⟨i, hi⟩, hgE ⟨i, hi⟩⟩
          else if i = j₀ then c - sT else 0 := fun i => by
        by_cases hi : i ∈ T
        · simp only [hi, ↓reduceDIte]
          congr 1; apply Subtype.ext; simp [f, hi]
        · by_cases hij : i = j₀
          · simp only [hi, ↓reduceDIte]; simp only [hij, ↓reduceIte]
            rw [← hej]; congr 1; apply Subtype.ext; simp [f, hj₀]
          · simp only [hi, ↓reduceDIte]; simp only [hij, ↓reduceIte]
            rw [← he₀]; congr 1; apply Subtype.ext; simp [f, hi, hij]
      simp_rw [hval]
      have hsplit : ∀ (S : Finset (Fin (l + 1))),
          (∑ i ∈ S, if hi : i ∈ T then π ⟨g ⟨i, hi⟩, hgE ⟨i, hi⟩⟩
            else if i = j₀ then c - sT else 0) =
          (∑ i ∈ S.filter (· ∈ T), if hi : i ∈ T then π ⟨g ⟨i, hi⟩, hgE ⟨i, hi⟩⟩ else 0) +
          (if j₀ ∈ S then c - sT else 0) := by
        intro S
        induction S using Finset.induction_on with
        | empty => simp
        | insert a S' ha ih =>
          rw [Finset.sum_insert ha, ih]
          by_cases haT : a ∈ T
          · have haj : j₀ ≠ a := fun h => hj₀ (h ▸ haT)
            rw [Finset.filter_insert]
            simp only [haT, ↓reduceIte, ↓reduceDIte, Finset.sum_insert
              (fun h => ha (Finset.mem_filter.mp h).1)]
            simp [haj, add_assoc]
          · rw [Finset.filter_insert]
            simp only [haT, ↓reduceIte, ↓reduceDIte]
            by_cases haj : a = j₀
            · subst haj; simp [ha]; abel
            · simp [haj, Ne.symm haj]
      have hU := hsplit Finset.univ
      simp only [Finset.mem_univ, ↓reduceIte, Finset.filter_mem_eq_inter, Finset.univ_inter] at hU
      rw [hU]
      have hTsum : (∑ i ∈ T, if hi : i ∈ T then π ⟨g ⟨i, hi⟩, hgE ⟨i, hi⟩⟩ else 0) = sT := by
        dsimp only [sT]
        rw [← Finset.sum_attach T (fun i => if hi : i ∈ T then π ⟨g ⟨i, hi⟩, hgE ⟨i, hi⟩⟩ else 0)]
        refine Finset.sum_congr rfl fun v _ => by simp [v.2]
      rw [hTsum]; abel
  have hmin : ℐ.IsKLMinimal k l := by
    refine ⟨?_, ?_, ?_⟩
    · intro c hc
      simp only [ℐ, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · obtain ⟨f, hf, _⟩ := (hproj 0 ∅ (by simp) (fun v => (Finset.notMem_empty v.1 v.2).elim)).mpr
          (fun v => (Finset.notMem_empty v.1 v.2).elim)
        exact ⟨f, hf⟩
      · obtain ⟨f, hf, _⟩ :=
        (hproj g₀ ∅ (by simp) (fun v => (Finset.notMem_empty v.1 v.2).elim)).mpr
          (fun v => (Finset.notMem_empty v.1 v.2).elim)
        exact ⟨f, hf⟩
    · intro S _; exact ⟨c₁, by simp [ℐ], Finset.subset_univ S⟩
    · intro ca hca cb hcb T hTk h₁ h₂ g
      simp only [ℐ, List.mem_cons, List.not_mem_nil, or_false] at hca hcb
      have hTl : T.card ≤ l := le_trans hTk hkl
      rcases hca with rfl | rfl <;> rcases hcb with rfl | rfl
      · exact Iff.rfl
      · rw [hproj 0 T hTl g, hproj g₀ T hTl g]
      · rw [hproj g₀ T hTl g, hproj 0 T hTl g]
      · exact Iff.rfl
  obtain ⟨f, hsol⟩ := hwidth (l + 1) ℐ hmin
  obtain ⟨hfE1, hsum1⟩ := hsol c₁ (by simp [ℐ])
  obtain ⟨hfE2, hsum2⟩ := hsol c₂ (by simp [ℐ])
  have heq : (∑ v : (Finset.univ : Finset (Fin (l + 1))), π ⟨f v.1, hfE1 v⟩) =
      ∑ v : (Finset.univ : Finset (Fin (l + 1))), π ⟨f v.1, hfE2 v⟩ := rfl
  exact hg₀ ((hsum2.symm.trans heq.symm).trans hsum1)

/-- Theorem 6.1 `(iv) → (i)` (fixed width `(k, l)` with `k ≤ l`): any finite idempotent algebra of
width `(k, l)` (`k ≤ l`) is `a`-free. -/
theorem isAFree_of_hasWidth {σ : AlgSignature.{u}} {A : Type v} [Finite A] {𝒜 : FinAlg σ A}
    (hid : 𝒜.IsIdempotent) {k l : ℕ} (hkl : k ≤ l) (hw : 𝒜.HasWidth k l) :
    𝒜.IsAFree := by
  by_contra hnot
  have hnot' : ∃ a b : A, 𝒜.IsAbelianEdge a b := by
    by_contra hall; push Not at hall; exact hnot hall
  obtain ⟨a, b, θ, hθprop, hθab⟩ := hnot'
  by_cases hT : 𝒜.IsTaylor
  · let ℰ := 𝒜.sgPairAlg a b
    let 𝒬 := ℰ.quotient θ
    have hEid : ℰ.IsIdempotent := fun s x => Subtype.ext (hid s x.1)
    have hQid : 𝒬.IsIdempotent := ℰ.quotient_idempotent hEid θ
    obtain ⟨p, hp1, tc, htc_clo, htc_cyc⟩ := (thm_cyclic hid).1.mp hT
    obtain ⟨τ, hτ⟩ := SynTerm.of_termOp (FinAlg.mem_clone_iff.mp htc_clo)
    have hQT : 𝒬.IsTaylor := (thm_cyclic hQid).1.mpr
      ⟨p, hp1, τ.eval 𝒬, FinAlg.mem_clone_iff.mpr (τ.eval_termOp 𝒬 (by omega)),
       τ.isCyclic_quotient θ (τ.isCyclic_restrict _ (hτ.symm ▸ htc_cyc))⟩
    have hQnt : Nontrivial (Quotient θ.toSetoid) := by
      by_contra hsub; rw [not_nontrivial_iff_subsingleton] at hsub
      apply hθprop; exact FinAlg.Congruence.ext (funext₂ fun x y => propext
        ⟨fun _ => trivial, fun _ =>
          Quotient.exact (Subsingleton.elim (Quotient.mk θ.toSetoid x) (Quotient.mk θ.toSetoid y))⟩)
    have hQne : Nonempty (Quotient θ.toSetoid) :=
      ⟨Quotient.mk θ.toSetoid ⟨a, 𝒜.left_mem_sgPair a b⟩⟩
    obtain ⟨instG, R, instR, instM, hQaff⟩ := thm_FTA hQid hθab hQT
    let : AddCommGroup (Quotient θ.toSetoid) := instG
    let : Ring R := instR
    let : Module R (Quotient θ.toSetoid) := instM
    refine not_hasWidth_of_sum_subpower hkl (E := 𝒜.sgPair a b) (G := Quotient θ.toSetoid)
      (Quotient.mk θ.toSetoid) Quotient.mk_surjective (fun c s fs hfs => ?_) hw
    choose hfE hsum using hfs
    have hE' : ∀ v : ↥(Finset.univ : Finset (Fin (l + 1))),
        ((𝒜.pow _).interp s fs) v ∈ 𝒜.sgPair a b := fun v =>
      (𝒜.sg_isSubuniverse {a, b}) s (fun i => fs i v) (fun i => hfE i v)
    refine ⟨hE', ?_⟩
    have hs_mem : 𝒬.interp s ∈ (FinAlg.affineModuleClone R (Quotient θ.toSetoid)).ops (σ.arity s) :=
      hQaff ▸ 𝒬.interp_mem_clone s
    have har : σ.arity s ≠ 0 := (σ.arity_pos s).ne'
    rw [FinAlg.mem_affineModuleClone_iff _ _ har] at hs_mem
    obtain ⟨r, hr, hs_eq⟩ := hs_mem
    have hstep : ∀ v : ↥(Finset.univ : Finset (Fin (l + 1))),
        Quotient.mk θ.toSetoid ⟨((𝒜.pow _).interp s fs) v, hE' v⟩ =
        ∑ i : Fin (σ.arity s), r i • Quotient.mk θ.toSetoid ⟨fs i v, hfE i v⟩ := fun v => by
      have h1 : Quotient.mk θ.toSetoid ⟨((𝒜.pow _).interp s fs) v, hE' v⟩ =
          𝒬.interp s (fun i => Quotient.mk θ.toSetoid ⟨fs i v, hfE i v⟩) :=
        (FinAlg.quotient_interp_mk ℰ θ s (fun i => ⟨fs i v, hfE i v⟩)).symm
      rw [h1, hs_eq]
    simp_rw [hstep]
    rw [Finset.sum_comm]
    have hpull : ∀ i : Fin (σ.arity s),
        (∑ v : ↥(Finset.univ : Finset (Fin (l + 1))),
          r i • Quotient.mk θ.toSetoid ⟨fs i v, hfE i v⟩) = r i • c := fun i => by
      rw [← Finset.smul_sum, hsum i]
    simp_rw [hpull]
    rw [← Finset.sum_smul, hr, one_smul]
  · rw [isTaylor_iff_no_subalg_quotient_proj hid] at hT
    push Not at hT
    obtain ⟨E, hE, η, ⟨eB⟩, hproj⟩ := hT
    let b2z : Bool → ZMod 2 := fun b => if b then 1 else 0
    have hb2z_surj : Function.Surjective b2z := fun z => by
      fin_cases z
      · exact ⟨false, rfl⟩
      · exact ⟨true, rfl⟩
    let π : E → ZMod 2 := fun x => b2z (eB (Quotient.mk η.toSetoid x))
    have hsurj : Function.Surjective π := hb2z_surj.comp (eB.surjective.comp Quotient.mk_surjective)
    refine not_hasWidth_of_sum_subpower hkl (E := E) (G := ZMod 2) π hsurj
      (fun c s fs hfs => ?_) hw
    choose hfE hsum using hfs
    have hE' : ∀ v : (Finset.univ : Finset (Fin (l + 1))), ((𝒜.pow _).interp s fs) v ∈ E :=
      fun v => hE s (fun i => fs i v) (fun i => hfE i v)
    refine ⟨hE', ?_⟩
    obtain ⟨i₀, hi₀⟩ := hproj s
    have hstep : ∀ v : (Finset.univ : Finset (Fin (l + 1))),
        π ⟨((𝒜.pow _).interp s fs) v, hE' v⟩ = π ⟨fs i₀ v, hfE i₀ v⟩ := fun v => by
      dsimp only [π]
      congr 2
      have h1 : Quotient.mk η.toSetoid ⟨((𝒜.pow _).interp s fs) v, hE' v⟩ =
          ((𝒜.restrict E hE).quotient η).interp s
            (fun i => Quotient.mk η.toSetoid ⟨fs i v, hfE i v⟩) :=
        (FinAlg.quotient_interp_mk (𝒜.restrict E hE) η s (fun i => ⟨fs i v, hfE i v⟩)).symm
      rw [h1, hi₀]
    simp_rw [hstep]
    exact hsum i₀

/-- Theorem 6.1 `(iv) → (i)`: any finite idempotent algebra of bounded width is `a`-free. -/
theorem isAFree_of_hasBoundedWidth {σ : AlgSignature.{u}} {A : Type v} [Finite A] {𝒜 : FinAlg σ A}
    (hid : 𝒜.IsIdempotent) (hbw : 𝒜.HasBoundedWidth) : 𝒜.IsAFree := by
  obtain ⟨_, _, _, hkl, hw⟩ := hbw
  exact isAFree_of_hasWidth hid hkl hw

/-! ### Constraint Walks, `Good` (`1`-Minimal & Cycle-Consistent) Instances -/

/-- A walk of constraint steps in an indexed CSP with scopes `scope : Fin M → Finset (Fin N)`. -/
inductive CWalk {N M : ℕ} (scope : Fin M → Finset (Fin N)) : Fin N → Fin N → Type
  | nil (u : Fin N) : CWalk scope u u
  | cons {u v w : Fin N} (c : Fin M) (hu : u ∈ scope c) (hv : v ∈ scope c)
      (rest : CWalk scope v w) : CWalk scope u w

/-- Concatenation of two constraint walks. -/
@[expose] def CWalk.append {N M : ℕ} {scope : Fin M → Finset (Fin N)} {u v w : Fin N} :
    CWalk scope u v → CWalk scope v w → CWalk scope u w
  | .nil _, γ₂ => γ₂
  | .cons c hu hv rest, γ₂ => .cons c hu hv (rest.append γ₂)

/-- Reversal of a constraint walk. -/
@[expose] def CWalk.rev {N M : ℕ} {scope : Fin M → Finset (Fin N)} {u v : Fin N} :
    CWalk scope u v → CWalk scope v u
  | .nil u => .nil u
  | .cons c hu hv rest => rest.rev.append (.cons c hv hu (.nil _))

/-- Single-step binary projection of constraint `c` from `u` to `v`. -/
@[expose] def stepRel {A : Type v} {N M : ℕ} {scope : Fin M → Finset (Fin N)}
    (R : ∀ c : Fin M, Set (scope c → A)) (c : Fin M) {u v : Fin N}
    (hu : u ∈ scope c) (hv : v ∈ scope c) : Set (A × A) :=
  {p | ∃ f ∈ R c, f ⟨u, hu⟩ = p.1 ∧ f ⟨v, hv⟩ = p.2}

/-- Binary relation induced by a constraint walk `γ : CWalk scope u w`. -/
@[expose] def walkRel {A : Type v} {N M : ℕ} {scope : Fin M → Finset (Fin N)}
    (D : Fin N → Set A) (R : ∀ c : Fin M, Set (scope c → A)) :
    ∀ {u w : Fin N}, CWalk scope u w → Set (A × A)
  | u, _, .nil _ => {p | p.1 = p.2 ∧ p.1 ∈ D u}
  | _, _, .cons c hu hv rest => relComp (stepRel R c hu hv) (walkRel D R rest)

/-- Membership in `walkRel` for the trivial walk `.nil u`. -/
theorem mem_walkRel_nil_iff {A : Type v} {N M : ℕ} {scope : Fin M → Finset (Fin N)}
    (D : Fin N → Set A) (R : ∀ c : Fin M, Set (scope c → A)) (u : Fin N) (p : A × A) :
    p ∈ walkRel D R (.nil u) ↔ p.1 = p.2 ∧ p.1 ∈ D u := Iff.rfl

/-- Membership in `walkRel` for a cons walk `.cons c hu hv rest`. -/
theorem mem_walkRel_cons_iff {A : Type v} {N M : ℕ} {scope : Fin M → Finset (Fin N)}
    (D : Fin N → Set A) (R : ∀ c : Fin M, Set (scope c → A)) {u v w : Fin N}
    (c : Fin M) (hu : u ∈ scope c) (hv : v ∈ scope c) (rest : CWalk scope v w) (p : A × A) :
    p ∈ walkRel D R (.cons c hu hv rest) ↔
      ∃ b : A, (p.1, b) ∈ stepRel R c hu hv ∧ (b, p.2) ∈ walkRel D R rest := Iff.rfl

/-- A `1`-minimal and cycle-consistent indexed CSP instance `(D, R)` over `𝒜`. -/
structure Good {σ : AlgSignature.{u}} {A : Type v} (𝒜 : FinAlg σ A)
    {N M : ℕ} (scope : Fin M → Finset (Fin N))
    (D : Fin N → Set A) (R : ∀ c : Fin M, Set (scope c → A)) : Prop where
  /-- Each domain `D v` is a subuniverse of `𝒜`. -/
  hDsub : ∀ v, 𝒜.IsSubuniverse (D v)
  /-- Each domain `D v` is nonempty. -/
  hDne : ∀ v, (D v).Nonempty
  /-- Each constraint relation `R c` is a subpower of `𝒜`. -/
  hRsub : ∀ c, (𝒜.pow (scope c)).IsSubuniverse (R c)
  /-- Each constraint relation `R c` is nonempty. -/
  hRne : ∀ c, (R c).Nonempty
  /-- Every tuple in `R c` takes values in the domains `D`. -/
  hRdom : ∀ c, ∀ f ∈ R c, ∀ v : scope c, f v ∈ D v.1
  /-- `1`-minimality: every domain element extends to every incident constraint. -/
  h1min : ∀ c (v : scope c) (a : A), a ∈ D v.1 → ∃ f ∈ R c, f v = a
  /-- Cycle-consistency: every closed walk relation contains the diagonal of `D v`. -/
  hcyc : ∀ (v : Fin N) (γ : CWalk scope v v) (a : A), a ∈ D v → (a, a) ∈ walkRel D R γ

theorem walkRel_dom {A : Type v} {N M : ℕ} {scope : Fin M → Finset (Fin N)}
    {D : Fin N → Set A} {R : ∀ c : Fin M, Set (scope c → A)}
    (hRdom : ∀ c, ∀ f ∈ R c, ∀ v : scope c, f v ∈ D v.1) :
    ∀ {u w : Fin N} (γ : CWalk scope u w) {a b : A}, (a, b) ∈ walkRel D R γ → a ∈ D u ∧ b ∈ D w
  | _, _, .nil _, a, b, h => by
    have hEq : a = b := h.1
    exact ⟨h.2, hEq ▸ h.2⟩
  | _, _, .cons c hu hv rest, a, b, h => by
    obtain ⟨m, ⟨f, hf, h1, _⟩, hrest⟩ := h
    have h1' : f ⟨_, hu⟩ = a := h1
    exact ⟨h1' ▸ hRdom c f hf ⟨_, hu⟩, (walkRel_dom hRdom rest hrest).2⟩

theorem walkRel_append {A : Type v} {N M : ℕ} {scope : Fin M → Finset (Fin N)}
    {D : Fin N → Set A} {R : ∀ c : Fin M, Set (scope c → A)}
    (hRdom : ∀ c, ∀ f ∈ R c, ∀ v : scope c, f v ∈ D v.1) :
    ∀ {u v w : Fin N} (γ₁ : CWalk scope u v) (γ₂ : CWalk scope v w),
      walkRel D R (γ₁.append γ₂) = relComp (walkRel D R γ₁) (walkRel D R γ₂)
  | _, _, _, .nil u, γ₂ => by
    ext ⟨a, b⟩; constructor
    · intro h; exact ⟨a, ⟨rfl, (walkRel_dom hRdom γ₂ h).1⟩, h⟩
    · rintro ⟨m, hm, h⟩
      have heq : a = m := hm.1
      exact heq.symm ▸ h
  | _, _, _, .cons c hu hv rest, γ₂ => by
    change relComp (stepRel R c hu hv) (walkRel D R (rest.append γ₂)) = _
    rw [walkRel_append hRdom rest γ₂]
    ext ⟨a, b⟩; constructor
    · rintro ⟨m₁, h1, m₂, h2, h3⟩; exact ⟨m₂, ⟨m₁, h1, h2⟩, h3⟩
    · rintro ⟨m₂, ⟨m₁, h1, h2⟩, h3⟩; exact ⟨m₁, h1, m₂, h2, h3⟩

theorem walkRel_rev {A : Type v} {N M : ℕ} {scope : Fin M → Finset (Fin N)}
    {D : Fin N → Set A} {R : ∀ c : Fin M, Set (scope c → A)}
    (hRdom : ∀ c, ∀ f ∈ R c, ∀ v : scope c, f v ∈ D v.1) :
    ∀ {u v : Fin N} (γ : CWalk scope u v), walkRel D R γ.rev = relInv (walkRel D R γ)
  | _, _, .nil u => by
    ext ⟨a, b⟩; constructor
    · rintro ⟨h, ha⟩; have h' : a = b := h; exact ⟨h'.symm, h' ▸ ha⟩
    · rintro ⟨h, ha⟩; have h' : b = a := h; exact ⟨h'.symm, h' ▸ ha⟩
  | _, _, .cons c hu hv rest => by
    change walkRel D R (rest.rev.append (.cons c hv hu (.nil _))) = _
    rw [walkRel_append hRdom, walkRel_rev hRdom rest]
    ext ⟨a, b⟩; constructor
    · rintro ⟨m, h1, m', ⟨f, hf, hfv, hfu⟩, hm'⟩
      have hm'eq : m' = b := hm'.1
      exact ⟨m, ⟨f, hf, hfu.trans hm'eq, hfv⟩, h1⟩
    · rintro ⟨m, ⟨f, hf, hfu, hfv⟩, hrest⟩
      exact ⟨m, hrest, b, ⟨f, hf, hfv, hfu⟩, rfl, hfu ▸ hRdom c f hf ⟨_, hu⟩⟩

theorem stepRel_isSubuniverse {σ : AlgSignature.{u}} {A : Type v} {𝒜 : FinAlg σ A}
    {N M : ℕ} {scope : Fin M → Finset (Fin N)} {R : ∀ c : Fin M, Set (scope c → A)}
    (hRsub : ∀ c, (𝒜.pow (scope c)).IsSubuniverse (R c))
    (c : Fin M) {u v : Fin N} (hu : u ∈ scope c) (hv : v ∈ scope c) :
    (𝒜.prod 𝒜).IsSubuniverse (stepRel R c hu hv) := fun s ps hps => by
  choose fs hfs h1 h2 using hps
  refine ⟨(𝒜.pow (scope c)).interp s fs, hRsub c s fs hfs, ?_, ?_⟩
  · change 𝒜.interp s (fun i => fs i ⟨u, hu⟩) = 𝒜.interp s (fun i => (ps i).1)
    congr 1; funext i; exact h1 i
  · change 𝒜.interp s (fun i => fs i ⟨v, hv⟩) = 𝒜.interp s (fun i => (ps i).2)
    congr 1; funext i; exact h2 i

theorem walkRel_isSubuniverse {σ : AlgSignature.{u}} {A : Type v} {𝒜 : FinAlg σ A}
    {N M : ℕ} {scope : Fin M → Finset (Fin N)}
    {D : Fin N → Set A} {R : ∀ c : Fin M, Set (scope c → A)}
    (hDsub : ∀ v, 𝒜.IsSubuniverse (D v))
    (hRsub : ∀ c, (𝒜.pow (scope c)).IsSubuniverse (R c)) :
    ∀ {u w : Fin N} (γ : CWalk scope u w), (𝒜.prod 𝒜).IsSubuniverse (walkRel D R γ)
  | _, _, .nil u => fun s ps hps =>
    ⟨congrArg (𝒜.interp s) (funext fun i => (hps i).1), hDsub u s _ (fun i => (hps i).2)⟩
  | _, _, .cons c hu hv rest => fun s ps hps => by
    choose ms hm1 hm2 using hps
    exact ⟨𝒜.interp s ms, stepRel_isSubuniverse hRsub c hu hv s (fun i => ((ps i).1, ms i)) hm1,
      walkRel_isSubuniverse hDsub hRsub rest s (fun i => (ms i, (ps i).2)) hm2⟩

theorem walkRel_subdirect {A : Type v} {N M : ℕ} {scope : Fin M → Finset (Fin N)}
    {D : Fin N → Set A} {R : ∀ c : Fin M, Set (scope c → A)}
    (h1min : ∀ c (v : scope c) (a : A), a ∈ D v.1 → ∃ f ∈ R c, f v = a)
    (hRdom : ∀ c, ∀ f ∈ R c, ∀ v : scope c, f v ∈ D v.1) :
    ∀ {u w : Fin N} (γ : CWalk scope u w),
      (∀ a ∈ D u, ∃ b ∈ D w, (a, b) ∈ walkRel D R γ) ∧
      (∀ b ∈ D w, ∃ a ∈ D u, (a, b) ∈ walkRel D R γ)
  | _, _, .nil _ => ⟨fun a ha => ⟨a, ha, rfl, ha⟩, fun b hb => ⟨b, hb, rfl, hb⟩⟩
  | _, _, .cons c hu hv rest => by
    have ih := walkRel_subdirect h1min hRdom rest
    refine ⟨fun a ha => ?_, fun b hb => ?_⟩
    · obtain ⟨f, hf, hfu⟩ := h1min c ⟨_, hu⟩ a ha
      obtain ⟨b, hb, hrest⟩ := ih.1 (f ⟨_, hv⟩) (hRdom c f hf ⟨_, hv⟩)
      exact ⟨b, hb, f ⟨_, hv⟩, ⟨f, hf, hfu, rfl⟩, hrest⟩
    · obtain ⟨m, hm, hrest⟩ := ih.2 b hb
      obtain ⟨f, hf, hfv⟩ := h1min c ⟨_, hv⟩ m hm
      exact ⟨f ⟨_, hu⟩, hRdom c f hf ⟨_, hu⟩, m, ⟨f, hf, rfl, hfv⟩, hrest⟩

/-- A `(2, 3)`-minimal CSP instance yields a `Good` (`1`-minimal and cycle-consistent) indexed
instance with identical constraints. -/
theorem good_of_isKLMinimal_2_3 {σ : AlgSignature.{u}} {A : Type v} {𝒜 : FinAlg σ A}
    {N : ℕ} (ℐ : CSPInstance 𝒜 N) (hmin : ℐ.IsKLMinimal 2 3) :
    let M := ℐ.constraints.length
    let scope : Fin M → Finset (Fin N) := fun c => (ℐ.constraints.get c).scope
    let R : ∀ c : Fin M, Set (scope c → A) := fun c => (ℐ.constraints.get c).rel
    ∃ D : Fin N → Set A, Good 𝒜 scope D R := by
  intro M scope R
  let D : Fin N → Set A := fun v =>
    {a | ∃ c : Fin M, ∃ hv : v ∈ scope c, ∃ f ∈ R c, f ⟨v, hv⟩ = a}
  have h1eq : ∀ (c : Fin M) (v : scope c) (a : A),
      a ∈ D v.1 ↔ ∃ f ∈ R c, f v = a := fun c v a => by
    constructor
    · rintro ⟨c', hv', f', hf', hfeq⟩
      have hT : ({v.1} : Finset (Fin N)).card ≤ 2 := by simp
      have h1 : ({v.1} : Finset (Fin N)) ⊆ (ℐ.constraints.get c').scope :=
        Finset.singleton_subset_iff.mpr hv'
      have h2 : ({v.1} : Finset (Fin N)) ⊆ (ℐ.constraints.get c).scope :=
        Finset.singleton_subset_iff.mpr v.2
      have hiff := hmin.2.2 _ (List.get_mem _ c') _ (List.get_mem _ c) {v.1} hT h1 h2 (fun _ => a)
      obtain ⟨f, hf, hfg⟩ := hiff.mp ⟨f', hf', fun u => by
        have hu : u.1 = v.1 := Finset.mem_singleton.mp u.2
        exact (congrArg f' (Subtype.ext hu)).trans hfeq⟩
      exact ⟨f, hf, hfg ⟨v.1, Finset.mem_singleton_self v.1⟩⟩
    · intro h; exact ⟨c, v.2, h⟩
  have h2eq : ∀ (c₁ c₂ : Fin M) {u w : Fin N} (hu₁ : u ∈ scope c₁) (hw₁ : w ∈ scope c₁)
      (hu₂ : u ∈ scope c₂) (hw₂ : w ∈ scope c₂),
      stepRel R c₁ hu₁ hw₁ = stepRel R c₂ hu₂ hw₂ := by
    intro c₁ c₂ u w hu₁ hw₁ hu₂ hw₂
    ext ⟨a, b⟩
    have hT : ({u, w} : Finset (Fin N)).card ≤ 2 := Finset.card_le_two
    have h1 : ({u, w} : Finset (Fin N)) ⊆ (ℐ.constraints.get c₁).scope := by
      intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hu₁
      · rw [Finset.mem_singleton.mp hx]; exact hw₁
    have h2 : ({u, w} : Finset (Fin N)) ⊆ (ℐ.constraints.get c₂).scope := by
      intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hu₂
      · rw [Finset.mem_singleton.mp hx]; exact hw₂
    by_cases huw : u = w
    · subst huw
      constructor
      · rintro ⟨f, hf, rfl, h2'⟩
        have ha : f ⟨u, hu₁⟩ ∈ D u := ⟨c₁, hu₁, f, hf, rfl⟩
        obtain ⟨f', hf', hf'u⟩ := (h1eq c₂ ⟨u, hu₂⟩ _).mp ha
        exact ⟨f', hf', hf'u, hf'u.trans h2'⟩
      · rintro ⟨f, hf, rfl, h2'⟩
        have ha : f ⟨u, hu₂⟩ ∈ D u := ⟨c₂, hu₂, f, hf, rfl⟩
        obtain ⟨f', hf', hf'u⟩ := (h1eq c₁ ⟨u, hu₁⟩ _).mp ha
        exact ⟨f', hf', hf'u, hf'u.trans h2'⟩
    · let g : ({u, w} : Finset (Fin N)) → A := fun x => if x.1 = u then a else b
      have hiff := hmin.2.2 _ (List.get_mem _ c₁) _ (List.get_mem _ c₂) {u, w} hT h1 h2 g
      constructor
      · rintro ⟨f, hf, hfu, hfw⟩
        obtain ⟨f', hf', hf'g⟩ := hiff.mp ⟨f, hf, fun x => by
          dsimp only [g]
          rcases Finset.mem_insert.mp x.2 with hx | hx
          · simp only [hx, ↓reduceIte]; exact hfu
          · have hxw : x.1 = w := Finset.mem_singleton.mp hx
            have hne : x.1 ≠ u := fun h => huw (h.symm.trans hxw)
            simp only [hne, ↓reduceIte]; convert hfw⟩
        exact ⟨f', hf', by simpa [g] using hf'g ⟨u, Finset.mem_insert_self u {w}⟩,
          by simpa [g, Ne.symm huw] using hf'g ⟨w, Finset.mem_insert_of_mem
            (Finset.mem_singleton_self w)⟩⟩
      · rintro ⟨f, hf, hfu, hfw⟩
        obtain ⟨f', hf', hf'g⟩ := hiff.mpr ⟨f, hf, fun x => by
          dsimp only [g]
          rcases Finset.mem_insert.mp x.2 with hx | hx
          · simp only [hx, ↓reduceIte]; exact hfu
          · have hxw : x.1 = w := Finset.mem_singleton.mp hx
            have hne : x.1 ≠ u := fun h => huw (h.symm.trans hxw)
            simp only [hne, ↓reduceIte]; convert hfw⟩
        exact ⟨f', hf', by simpa [g] using hf'g ⟨u, Finset.mem_insert_self u {w}⟩,
          by simpa [g, Ne.symm huw] using hf'g ⟨w, Finset.mem_insert_of_mem
            (Finset.mem_singleton_self w)⟩⟩
  have hcov : ∀ S : Finset (Fin N), S.card ≤ 3 → ∃ c : Fin M, S ⊆ scope c := fun S hS => by
    obtain ⟨c₀, hc₀, hsub⟩ := hmin.2.1 S hS
    obtain ⟨i, rfl⟩ := List.get_of_mem hc₀
    exact ⟨i, hsub⟩
  have hE2_sub : ∀ {u w : Fin N} (γ : CWalk scope u w) (c : Fin M)
      (hu : u ∈ scope c) (hw : w ∈ scope c),
      stepRel R c hu hw ⊆ walkRel D R γ := by
    intro u w γ
    induction γ with
    | nil u =>
      rintro c hu _ ⟨a, b⟩ ⟨f, hf, h1, h2⟩
      exact ⟨h1.symm.trans h2, c, hu, f, hf, h1⟩
    | @cons u m w c₁ hu₁ hm₁ rest ih =>
      rintro c₂ hu₂ hw₂ ⟨a, b⟩ hab
      have hcard : ({u, m, w} : Finset (Fin N)).card ≤ 3 := by
        calc ({u, m, w} : Finset (Fin N)).card
            ≤ ({m, w} : Finset (Fin N)).card + 1 := Finset.card_insert_le u {m, w}
          _ ≤ 2 + 1 := Nat.add_le_add_right Finset.card_le_two 1
      obtain ⟨c₃, hc₃⟩ := hcov {u, m, w} hcard
      have hu₃ : u ∈ scope c₃ := hc₃ (Finset.mem_insert_self u {m, w})
      have hm₃ : m ∈ scope c₃ := hc₃ (Finset.mem_insert_of_mem (Finset.mem_insert_self m {w}))
      have hw₃ : w ∈ scope c₃ := hc₃ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_singleton_self w)))
      rw [h2eq c₂ c₃ hu₂ hw₂ hu₃ hw₃] at hab
      obtain ⟨f, hf, hfu, hfw⟩ := hab
      refine ⟨f ⟨m, hm₃⟩, ?_, ih c₃ hm₃ hw₃ ⟨f, hf, rfl, hfw⟩⟩
      rw [h2eq c₁ c₃ hu₁ hm₁ hu₃ hm₃]
      exact ⟨f, hf, hfu, rfl⟩
  refine ⟨D, ?_, ?_, fun c => (ℐ.constraints.get c).isSubpower,
    fun c => hmin.1 _ (List.get_mem _ c), fun c f hf v => ⟨c, v.2, f, hf, rfl⟩,
    fun c v a ha => (h1eq c v a).mp ha, ?_⟩
  · intro v s xs hxs
    obtain ⟨c, hc⟩ := hcov {v} (by simp)
    have hv : v ∈ scope c := hc (Finset.mem_singleton_self v)
    choose fs hfs hfeq using fun i => (h1eq c ⟨v, hv⟩ (xs i)).mp (hxs i)
    refine ⟨c, hv, (𝒜.pow (scope c)).interp s fs, (ℐ.constraints.get c).isSubpower s fs hfs, ?_⟩
    change 𝒜.interp s (fun i => fs i ⟨v, hv⟩) = 𝒜.interp s xs
    congr 1; funext i; exact hfeq i
  · intro v
    obtain ⟨c, hc⟩ := hcov {v} (by simp)
    have hv : v ∈ scope c := hc (Finset.mem_singleton_self v)
    obtain ⟨f, hf⟩ := hmin.1 _ (List.get_mem _ c)
    exact ⟨f ⟨v, hv⟩, c, hv, f, hf, rfl⟩
  · intro v γ a ha
    obtain ⟨c, hc⟩ := hcov {v} (by simp)
    have hv : v ∈ scope c := hc (Finset.mem_singleton_self v)
    obtain ⟨f, hf, hfv⟩ := (h1eq c ⟨v, hv⟩ a).mp ha
    exact hE2_sub γ c hv hv ⟨f, hf, hfv, hfv⟩

/-- A `Good` instance in which every domain has at most one element is satisfiable. -/
theorem isSat_of_good_singleton {σ : AlgSignature.{u}} {A : Type v} {𝒜 : FinAlg σ A}
    {N M : ℕ} {scope : Fin M → Finset (Fin N)}
    {D : Fin N → Set A} {R : ∀ c : Fin M, Set (scope c → A)}
    (hG : Good 𝒜 scope D R) (hsub : ∀ v, Subsingleton (D v)) :
    ∃ f : Fin N → A, ∀ c : Fin M, (fun v : scope c => f v.1) ∈ R c := by
  choose f hfD using hG.hDne
  refine ⟨f, fun c => ?_⟩
  obtain ⟨g, hgR⟩ := hG.hRne c
  have heq : (fun v : scope c => f v.1) = g := funext fun v => by
    have := hsub v.1
    exact congrArg Subtype.val (Subsingleton.elim (⟨f v.1, hfD v.1⟩ : D v.1)
      ⟨g v, hG.hRdom c g hgR v⟩)
  rwa [heq]

/-! ### Case 1: Linkage Congruence Reduction (`shrink_not_linked`) -/

/-- Case 1: if some variable `v₀` has two elements of `D v₀` not linked by any closed walk at `v₀`,
then `(D, R)` can be shrunk to a strictly smaller `Good` sub-instance `(D', R')`. -/
theorem shrink_not_linked {σ : AlgSignature.{u}} {A : Type v} {𝒜 : FinAlg σ A}
    (hid : 𝒜.IsIdempotent)
    {N M : ℕ} {scope : Fin M → Finset (Fin N)}
    {D : Fin N → Set A} {R : ∀ c : Fin M, Set (scope c → A)}
    (hG : Good 𝒜 scope D R) (v₀ : Fin N)
    (hnot : ¬ ∀ a ∈ D v₀, ∀ b ∈ D v₀, ∃ γ : CWalk scope v₀ v₀, (a, b) ∈ walkRel D R γ) :
    ∃ (D' : Fin N → Set A) (R' : ∀ c : Fin M, Set (scope c → A)),
      Good 𝒜 scope D' R' ∧ (∀ v, D' v ⊆ D v) ∧ (∀ c, R' c ⊆ R c) ∧ D' v₀ ≠ D v₀ := by
  classical
  push Not at hnot
  obtain ⟨a₀, ha₀, b₀, hb₀, hno_ab⟩ := hnot
  let lam : D v₀ → D v₀ → Prop := fun x y => ∃ γ : CWalk scope v₀ v₀, (x.1, y.1) ∈ walkRel D R γ
  have hlam_refl : ∀ x : D v₀, lam x x := fun x => ⟨.nil v₀, rfl, x.2⟩
  have hlam_symm : ∀ {x y : D v₀}, lam x y → lam y x := fun ⟨γ, hγ⟩ =>
    ⟨γ.rev, (walkRel_rev hG.hRdom γ).symm ▸ hγ⟩
  have hlam_trans : ∀ {x y z : D v₀}, lam x y → lam y z → lam x z := fun ⟨γ₁, h1⟩ ⟨γ₂, h2⟩ =>
    ⟨γ₁.append γ₂, (walkRel_append hG.hRdom γ₁ γ₂).symm ▸ ⟨_, h1, h2⟩⟩
  have hlam_compat : ∀ (s : σ.Sym) (xs ys : Fin (σ.arity s) → D v₀),
      (∀ i, lam (xs i) (ys i)) →
      lam ((𝒜.restrict (D v₀) (hG.hDsub v₀)).interp s xs)
        ((𝒜.restrict (D v₀) (hG.hDsub v₀)).interp s ys) := by
    intro s xs ys hxy
    choose γs hγs using hxy
    have hjoin : ∀ (k : ℕ) (hk : k ≤ σ.arity s), ∃ δ : CWalk scope v₀ v₀,
        ∀ i : Fin (σ.arity s), i.1 < k → ((xs i).1, (ys i).1) ∈ walkRel D R δ := by
      intro k
      induction k with
      | zero => intro _; exact ⟨.nil v₀, fun _ hi => by omega⟩
      | succ k ih =>
        intro hk
        obtain ⟨δ, hδ⟩ := ih (by omega)
        let ik : Fin (σ.arity s) := ⟨k, by omega⟩
        refine ⟨δ.append (γs ik), fun i hi => ?_⟩
        rw [walkRel_append hG.hRdom]
        by_cases hik : i.1 < k
        · exact ⟨(ys i).1, hδ i hik, hG.hcyc v₀ (γs ik) (ys i).1 (ys i).2⟩
        · have hieq : i = ik := Fin.ext (by dsimp only [ik]; omega)
          rw [hieq]
          exact ⟨(xs ik).1, hG.hcyc v₀ δ (xs ik).1 (xs ik).2, hγs ik⟩
    obtain ⟨δ, hδ⟩ := hjoin (σ.arity s) le_rfl
    exact ⟨δ, walkRel_isSubuniverse hG.hDsub hG.hRsub δ s (fun i => ((xs i).1, (ys i).1))
      (fun i => hδ i i.2)⟩
  let E₀ : Set A := {x | ∃ hx : x ∈ D v₀, lam ⟨a₀, ha₀⟩ ⟨x, hx⟩}
  have hE₀_sub : 𝒜.IsSubuniverse E₀ := fun s xs hxs => by
    have hxD : ∀ i, xs i ∈ D v₀ := fun i => (hxs i).1
    refine ⟨hG.hDsub v₀ s xs hxD, ?_⟩
    have h := hlam_compat s (fun _ => ⟨a₀, ha₀⟩) (fun i => ⟨xs i, hxD i⟩) (fun i => (hxs i).2)
    have ha_id : (𝒜.restrict (D v₀) (hG.hDsub v₀)).interp s (fun _ => ⟨a₀, ha₀⟩) = ⟨a₀, ha₀⟩ :=
      Subtype.ext (hid s a₀)
    rwa [ha_id] at h
  have ha₀E : a₀ ∈ E₀ := ⟨ha₀, hlam_refl ⟨a₀, ha₀⟩⟩
  let D' : Fin N → Set A := fun v =>
    if Nonempty (CWalk scope v₀ v) then
      {b | b ∈ D v ∧ ∃ (γ : CWalk scope v₀ v) (a : A), a ∈ E₀ ∧ (a, b) ∈ walkRel D R γ}
    else D v
  have hD'_sub_D : ∀ v, D' v ⊆ D v := fun v b hb => by
    dsimp only [D'] at hb
    split_ifs at hb with h
    · exact hb.1
    · exact hb
  have hD'_eq_of_walk : ∀ {v : Fin N} (γ₀ : CWalk scope v₀ v) (b : A),
      b ∈ D' v ↔ ∃ a ∈ E₀, (a, b) ∈ walkRel D R γ₀ := by
    intro v γ₀ b
    have hne : Nonempty (CWalk scope v₀ v) := ⟨γ₀⟩
    dsimp only [D']; simp only [hne, ↓reduceIte]
    constructor
    · rintro ⟨hbD, γ₁, a₁, ⟨ha₁D, ha₁lam⟩, h1⟩
      obtain ⟨a, haD, ha0⟩ := (walkRel_subdirect hG.h1min hG.hRdom γ₀).2 b hbD
      refine ⟨a, ⟨haD, hlam_trans ha₁lam ⟨γ₁.append γ₀.rev, ?_⟩⟩, ha0⟩
      rw [walkRel_append hG.hRdom, walkRel_rev hG.hRdom]
      exact ⟨b, h1, ha0⟩
    · rintro ⟨a, haE, hab⟩
      exact ⟨(walkRel_dom hG.hRdom γ₀ hab).2, γ₀, a, haE, hab⟩
  have hD'_sub : ∀ v, 𝒜.IsSubuniverse (D' v) := fun v => by
    by_cases h : Nonempty (CWalk scope v₀ v)
    · obtain ⟨γ₀⟩ := h
      intro s xs hxs
      rw [hD'_eq_of_walk γ₀]
      choose as hasE hasW using fun i => (hD'_eq_of_walk γ₀ (xs i)).mp (hxs i)
      exact ⟨𝒜.interp s as, hE₀_sub s as hasE,
        walkRel_isSubuniverse hG.hDsub hG.hRsub γ₀ s (fun i => (as i, xs i)) hasW⟩
    · dsimp only [D']; simp only [h, ↓reduceIte]; exact hG.hDsub v
  have hD'_ne : ∀ v, (D' v).Nonempty := fun v => by
    by_cases h : Nonempty (CWalk scope v₀ v)
    · obtain ⟨γ₀⟩ := h
      obtain ⟨b, _, hab⟩ := (walkRel_subdirect hG.h1min hG.hRdom γ₀).1 a₀ ha₀
      exact ⟨b, (hD'_eq_of_walk γ₀ b).mpr ⟨a₀, ha₀E, hab⟩⟩
    · dsimp only [D']; simp only [h, ↓reduceIte]; exact hG.hDne v
  have hD'_v0_ne : D' v₀ ≠ D v₀ := fun hall => by
    have hbD' : b₀ ∈ D' v₀ := hall.symm ▸ hb₀
    obtain ⟨a, ⟨_, γ, hγ⟩, hnil⟩ := (hD'_eq_of_walk (.nil v₀) b₀).mp hbD'
    have hab : a = b₀ := hnil.1
    exact hno_ab γ (hab ▸ hγ)
  let R' : ∀ c : Fin M, Set (scope c → A) := fun c => {f | f ∈ R c ∧ ∀ u : scope c, f u ∈ D' u.1}
  have hstep_closed : ∀ (c : Fin M) (f : scope c → A), f ∈ R c →
      ∀ (u₀ : scope c), f u₀ ∈ D' u₀.1 → f ∈ R' c := by
    intro c f hf u₀ hu₀
    refine ⟨hf, fun u => ?_⟩
    by_cases h : Nonempty (CWalk scope v₀ u₀.1)
    · obtain ⟨γ₀⟩ := h
      obtain ⟨a, haE, haW⟩ := (hD'_eq_of_walk γ₀ (f u₀)).mp hu₀
      let γ₁ : CWalk scope v₀ u.1 := γ₀.append (.cons c u₀.2 u.2 (.nil u.1))
      rw [hD'_eq_of_walk γ₁]
      refine ⟨a, haE, ?_⟩
      rw [walkRel_append hG.hRdom]
      exact ⟨f u₀, haW, f u, ⟨f, hf, rfl, rfl⟩, rfl, hG.hRdom c f hf u⟩
    · have hnotu : ¬ Nonempty (CWalk scope v₀ u.1) := fun ⟨γu⟩ =>
        h ⟨γu.append (.cons c u.2 u₀.2 (.nil u₀.1))⟩
      dsimp only [D']; simp only [hnotu, ↓reduceIte]; exact hG.hRdom c f hf u
  have hwalk_closed : ∀ {u w : Fin N} (γ : CWalk scope u w) {a b : A},
      a ∈ D' u → (a, b) ∈ walkRel D R γ → (a, b) ∈ walkRel D' R' γ := by
    intro u w γ
    induction γ with
    | nil u => rintro a b ha hnil; exact ⟨hnil.1, ha⟩
    | cons c hu hv rest ih =>
      rintro a b ha ⟨m, ⟨f, hf, rfl, rfl⟩, hrest⟩
      have hf' : f ∈ R' c := hstep_closed c f hf ⟨_, hu⟩ ha
      exact ⟨f ⟨_, hv⟩, ⟨f, hf', rfl, rfl⟩, ih (hf'.2 ⟨_, hv⟩) hrest⟩
  refine ⟨D', R', ⟨hD'_sub, hD'_ne, ?_, ?_, fun c f hf => hf.2, ?_, ?_⟩,
    hD'_sub_D, fun c _ hf => hf.1, hD'_v0_ne⟩
  · intro c s fs hfs
    exact ⟨hG.hRsub c s fs (fun i => (hfs i).1),
      fun u => hD'_sub u.1 s (fun i => fs i u) (fun i => (hfs i).2 u)⟩
  · intro c
    by_cases hsc : (scope c).Nonempty
    · obtain ⟨u, hu⟩ := hsc
      obtain ⟨a, ha⟩ := hD'_ne u
      obtain ⟨f, hf, hfu⟩ := hG.h1min c ⟨u, hu⟩ a (hD'_sub_D u ha)
      exact ⟨f, hstep_closed c f hf ⟨u, hu⟩ (hfu.symm ▸ ha)⟩
    · obtain ⟨f, hf⟩ := hG.hRne c
      exact ⟨f, hf, fun u => (hsc ⟨u.1, u.2⟩).elim⟩
  · intro c u a ha
    obtain ⟨f, hf, hfu⟩ := hG.h1min c u a (hD'_sub_D u.1 ha)
    exact ⟨f, hstep_closed c f hf u (hfu.symm ▸ ha), hfu⟩
  · intro v γ a ha
    exact hwalk_closed γ ha (hG.hcyc v γ a (hD'_sub_D v ha))

end

end Papers.arxiv_2104_11808
