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

public import Papers.arxiv_2104_11808.Section6PC

import Papers.arxiv_2104_11808.CloneTransfer
import Papers.arxiv_2104_11808.Section4Abs
import Papers.arxiv_2104_11808.CyclicTerms
import Mathlib.Tactic.FinCases

/-!
# Section 6 (Part 4c): Binary Intersections Modulo PC Congruences and WNU Existence

This module proves:
- `inter_subdirect_pc_full`: if `𝒟₁, 𝒟₂` are finite idempotent `a`-free `3`-abs-free algebras,
  `θ₁, θ₂` are maximal congruences, `R₁, R₂ ≤_sd 𝒟₁ × 𝒟₂` project onto `(𝒟₁/θ₁) × (𝒟₂/θ₂)`,
  and `R₁ ∩ R₂` is subdirect, then `R₁ ∩ R₂` also projects onto `(𝒟₁/θ₁) × (𝒟₂/θ₂)`;
- `exists_const_mem_of_symm_isAFree` and `exists_wnu_of_isAFree`: every finite idempotent `a`-free
  algebra admits weak near-unanimity term operations of every arity `n ≥ 3`.

## References

* L. Barto, Z. Brady, A. Bulatov, M. Kozik, D. Zhuk, *Unifying the Three Algebraic Approaches to
  the CSP via Minimal Taylor Algebras*, TheoretiCS 3 (2024), 11361 (arXiv:2104.11808).
-/

namespace Papers.arxiv_2104_11808

universe u v w

public section

/-! ### Intersection of Subdirect Binary Relations Modulo Maximal PC Congruences -/

/-- Helper: if `𝒟` is finite idempotent `3`-abs-free and `B ◁_3 R` where `Δ_D ⊆ R ≤ 𝒟 × 𝒟`,
then `Δ_D ⊆ B`. -/
private theorem diag_subset_of_absorbs3_refl {σ : AlgSignature.{u}} {D : Type v} [Finite D]
    {𝒟 : FinAlg σ D} (hDid : 𝒟.IsIdempotent) (hD3 : 𝒟.IsAbs3Free)
    {R : Set (D × D)} (hRsub : (𝒟.prod 𝒟).IsSubuniverse R) (hRrefl : ∀ d : D, (d, d) ∈ R)
    {B : Set R} (hBne : B.Nonempty) (hB3 : ((𝒟.prod 𝒟).restrict R hRsub).Absorbs 3 B) :
    ∀ d : D, (⟨(d, d), hRrefl d⟩ : R) ∈ B := by
  by_cases hneD : Nonempty D
  · obtain ⟨hBsub, tB, htB_clo, htB_abs⟩ := hB3
    obtain ⟨τ, hτ⟩ := SynTerm.of_termOp (FinAlg.mem_clone_iff.mp htB_clo)
    let B' : Set (D × D) := {p | ∃ h : p ∈ R, (⟨p, h⟩ : R) ∈ B}
    have hB'sub : (𝒟.prod 𝒟).IsSubuniverse B' := fun s ps hps =>
      ⟨hRsub s ps (fun i => (hps i).1), hBsub s (fun i => ⟨ps i, (hps i).1⟩) (fun i => (hps i).2)⟩
    have hB'abs : ∀ (u : Fin 3 → D × D), (∀ i, u i ∈ R) →
        (∀ i j, i ≠ j → u i ∈ B' ∨ u j ∈ B') → τ.eval (𝒟.prod 𝒟) u ∈ B' := by
      intro u huR huB
      refine ⟨hRsub.termOp (τ.eval_termOp (𝒟.prod 𝒟) (by decide)) huR, ?_⟩
      have hmem : τ.eval ((𝒟.prod 𝒟).restrict R hRsub) (fun i => ⟨u i, huR i⟩) ∈ B := by
        rw [hτ]
        exact htB_abs (fun i => ⟨u i, huR i⟩) fun i j hij =>
          (huB i j hij).imp (fun h => h.2) (fun h => h.2)
      have heq : (⟨τ.eval (𝒟.prod 𝒟) u,
          hRsub.termOp (τ.eval_termOp (𝒟.prod 𝒟) (by decide)) huR⟩ : R) =
          τ.eval ((𝒟.prod 𝒟).restrict R hRsub) (fun i => ⟨u i, huR i⟩) :=
        Subtype.ext (τ.eval_restrict hRsub (fun i => ⟨u i, huR i⟩)).symm
      rwa [heq]
    have hB'subd : IsSubdirect₂ B' := by
      constructor
      · intro d
        let P₁ : Set D := {x | ∃ y : D, (x, y) ∈ B'}
        have hP₁3 : 𝒟.Absorbs 3 P₁ := by
          refine ⟨fun s xs hxs => ?_, τ.eval 𝒟,
            FinAlg.mem_clone_iff.mpr (τ.eval_termOp 𝒟 (by decide)), fun xs hxs => ?_⟩
          · choose ys hys using hxs
            exact ⟨𝒟.interp s ys, hB'sub s (fun i => (xs i, ys i)) hys⟩
          · have hex : ∀ i : Fin 3, ∃ y : D, (xs i, y) ∈ R ∧ (xs i ∈ P₁ → (xs i, y) ∈ B') :=
              fun i => by
                by_cases hi : xs i ∈ P₁
                · obtain ⟨y, hyB'⟩ := hi; exact ⟨y, hyB'.1, fun _ => hyB'⟩
                · exact ⟨xs i, hRrefl (xs i), fun h => (hi h).elim⟩
            choose ys hysR hysB using hex
            have hmem := hB'abs (fun i => (xs i, ys i)) hysR fun i j hij =>
              (hxs i j hij).imp (hysB i) (hysB j)
            rw [τ.eval_prod] at hmem
            exact ⟨_, hmem⟩
        have hP₁univ : P₁ = Set.univ := by
          by_contra hprop
          obtain ⟨⟨p₀, hp₀⟩, hp₀B⟩ := hBne
          exact hD3 P₁ ⟨⟨p₀.1, p₀.2, hp₀, hp₀B⟩, hprop⟩ hP₁3
        exact (Set.ext_iff.mp hP₁univ d).mpr trivial
      · intro d
        let P₂ : Set D := {y | ∃ x : D, (x, y) ∈ B'}
        have hP₂3 : 𝒟.Absorbs 3 P₂ := by
          refine ⟨fun s ys hys => ?_, τ.eval 𝒟,
            FinAlg.mem_clone_iff.mpr (τ.eval_termOp 𝒟 (by decide)), fun ys hys => ?_⟩
          · choose xs hxs using hys
            exact ⟨𝒟.interp s xs, hB'sub s (fun i => (xs i, ys i)) hxs⟩
          · have hex : ∀ i : Fin 3, ∃ x : D, (x, ys i) ∈ R ∧ (ys i ∈ P₂ → (x, ys i) ∈ B') :=
              fun i => by
                by_cases hi : ys i ∈ P₂
                · obtain ⟨x, hxB'⟩ := hi; exact ⟨x, hxB'.1, fun _ => hxB'⟩
                · exact ⟨ys i, hRrefl (ys i), fun h => (hi h).elim⟩
            choose xs hxsR hxsB using hex
            have hmem := hB'abs (fun i => (xs i, ys i)) hxsR fun i j hij =>
              (hys i j hij).imp (hxsB i) (hxsB j)
            rw [τ.eval_prod] at hmem
            exact ⟨_, hmem⟩
        have hP₂univ : P₂ = Set.univ := by
          by_contra hprop
          obtain ⟨⟨p₀, hp₀⟩, hp₀B⟩ := hBne
          exact hD3 P₂ ⟨⟨p₀.2, p₀.1, hp₀, hp₀B⟩, hprop⟩ hP₂3
        exact (Set.ext_iff.mp hP₂univ d).mpr trivial
    have hloop : ∃ y : D, (y, y) ∈ B' := by
      refine loop_of_subdirect_abs3 hB'subd (t := τ.eval 𝒟)
        (fun d => by
          have : (![d, d, d] : Fin 3 → D) = fun _ => d := by funext i; fin_cases i <;> rfl
          rw [this]; exact (τ.eval_termOp 𝒟 (by decide)).idempotent hDid d)
        (fun p₀ p₁ p₂ h0 h1 h2 => by
          have hm := hB'abs ![p₀, p₁, p₂]
            (fun i => by fin_cases i; exacts [h0.1, h1.1, h2.1])
            (fun i j _ => by fin_cases i; exacts [Or.inl h0, Or.inl h1, Or.inl h2])
          rw [τ.eval_prod] at hm
          have heq : (τ.eval 𝒟 ![p₀.1, p₁.1, p₂.1], τ.eval 𝒟 ![p₀.2, p₁.2, p₂.2]) =
              (τ.eval 𝒟 (fun i => (![p₀, p₁, p₂] i).1),
               τ.eval 𝒟 (fun i => (![p₀, p₁, p₂] i).2)) :=
            Prod.ext (congrArg (τ.eval 𝒟) (funext fun i => by fin_cases i <;> rfl))
              (congrArg (τ.eval 𝒟) (funext fun i => by fin_cases i <;> rfl))
          rwa [heq])
        (fun b p₁ p₂ h1 h2 => by
          have hm := hB'abs ![(b, b), p₁, p₂]
            (fun i => by fin_cases i; exacts [hRrefl b, h1.1, h2.1])
            (fun i j hij => by fin_cases i <;> fin_cases j <;> simp_all)
          rw [τ.eval_prod] at hm
          have heq : (τ.eval 𝒟 ![b, p₁.1, p₂.1], τ.eval 𝒟 ![b, p₁.2, p₂.2]) =
              (τ.eval 𝒟 (fun i => (![(b, b), p₁, p₂] i).1),
               τ.eval 𝒟 (fun i => (![(b, b), p₁, p₂] i).2)) :=
            Prod.ext (congrArg (τ.eval 𝒟) (funext fun i => by fin_cases i <;> rfl))
              (congrArg (τ.eval 𝒟) (funext fun i => by fin_cases i <;> rfl))
          rwa [heq])
        (fun p₀ b p₂ h0 h2 => by
          have hm := hB'abs ![p₀, (b, b), p₂]
            (fun i => by fin_cases i; exacts [h0.1, hRrefl b, h2.1])
            (fun i j hij => by fin_cases i <;> fin_cases j <;> simp_all)
          rw [τ.eval_prod] at hm
          have heq : (τ.eval 𝒟 ![p₀.1, b, p₂.1], τ.eval 𝒟 ![p₀.2, b, p₂.2]) =
              (τ.eval 𝒟 (fun i => (![p₀, (b, b), p₂] i).1),
               τ.eval 𝒟 (fun i => (![p₀, (b, b), p₂] i).2)) :=
            Prod.ext (congrArg (τ.eval 𝒟) (funext fun i => by fin_cases i <;> rfl))
              (congrArg (τ.eval 𝒟) (funext fun i => by fin_cases i <;> rfl))
          rwa [heq])
        (fun p₀ p₁ b h0 h1 => by
          have hm := hB'abs ![p₀, p₁, (b, b)]
            (fun i => by fin_cases i; exacts [h0.1, h1.1, hRrefl b])
            (fun i j hij => by fin_cases i <;> fin_cases j <;> simp_all)
          rw [τ.eval_prod] at hm
          have heq : (τ.eval 𝒟 ![p₀.1, p₁.1, b], τ.eval 𝒟 ![p₀.2, p₁.2, b]) =
              (τ.eval 𝒟 (fun i => (![p₀, p₁, (b, b)] i).1),
               τ.eval 𝒟 (fun i => (![p₀, p₁, (b, b)] i).2)) :=
            Prod.ext (congrArg (τ.eval 𝒟) (funext fun i => by fin_cases i <;> rfl))
              (congrArg (τ.eval 𝒟) (funext fun i => by fin_cases i <;> rfl))
          rwa [heq])
    let C : Set D := {d | (d, d) ∈ B'}
    have hC3 : 𝒟.Absorbs 3 C := by
      refine ⟨fun s xs hxs => hB'sub s (fun i => (xs i, xs i)) hxs,
        τ.eval 𝒟, FinAlg.mem_clone_iff.mpr (τ.eval_termOp 𝒟 (by decide)), fun xs hxs => ?_⟩
      have hm := hB'abs (fun i => (xs i, xs i)) (fun i => hRrefl (xs i)) hxs
      rw [τ.eval_prod] at hm; exact hm
    have hCuniv : C = Set.univ := by
      by_contra hprop; exact hD3 C ⟨hloop, hprop⟩ hC3
    intro d
    have hd : (d, d) ∈ B' := (Set.ext_iff.mp hCuniv d).mpr trivial
    exact hd.2
  · intro d; exact (hneD ⟨d⟩).elim

/-- Reflexive specialization of `inter_subdirect_pc_full`: if `𝒟` is finite idempotent `a`-free
`3`-abs-free, `Θ` is a maximal congruence on `𝒟`, and `W₁, W₂ ≤ 𝒟 × 𝒟` are reflexive subalgebras
with `W₁ / (Θ × Θ) = Q × Q` and `W₂ / (Θ × Θ) = Q × Q`, then `(W₁ ∩ W₂) ⊈ Θ`. -/
private theorem refl_inter_not_le_max_cong {σ : AlgSignature.{u}} {D : Type v} [Finite D]
    {𝒟 : FinAlg σ D} (hDid : 𝒟.IsIdempotent) (hDA : 𝒟.IsAFree) (hD3 : 𝒟.IsAbs3Free)
    {Θ : 𝒟.Congruence} (hΘmax : Θ.IsMaximal)
    {W₁ W₂ : Set (D × D)} (hW₁sub : (𝒟.prod 𝒟).IsSubuniverse W₁)
    (hW₂sub : (𝒟.prod 𝒟).IsSubuniverse W₂)
    (hW₁refl : ∀ d : D, (d, d) ∈ W₁) (hW₂refl : ∀ d : D, (d, d) ∈ W₂)
    (hW₁full : ∀ q₁ q₂ : Quotient Θ.toSetoid, ∃ x y : D, (x, y) ∈ W₁ ∧
      Quotient.mk Θ.toSetoid x = q₁ ∧ Quotient.mk Θ.toSetoid y = q₂)
    (hW₂full : ∀ q₁ q₂ : Quotient Θ.toSetoid, ∃ x y : D, (x, y) ∈ W₂ ∧
      Quotient.mk Θ.toSetoid x = q₁ ∧ Quotient.mk Θ.toSetoid y = q₂) :
    ∃ x y : D, (x, y) ∈ W₁ ∧ (x, y) ∈ W₂ ∧ ¬ Θ.rel x y := by
  classical
  have : Fintype D := Fintype.ofFinite D
  have hDT : 𝒟.IsTaylor := isTaylor_of_isAFree hDid hDA
  obtain ⟨p, hp1, tc, htc_clo, htc_cyc⟩ := (thm_cyclic hDid).1.mp hDT
  obtain ⟨τ, hτ⟩ := SynTerm.of_termOp (FinAlg.mem_clone_iff.mp htc_clo)
  have hcycD : IsCyclic (τ.eval 𝒟) := hτ.symm ▸ htc_cyc
  let Q := Quotient Θ.toSetoid
  let 𝒬 := 𝒟.quotient Θ
  have hQid : 𝒬.IsIdempotent := 𝒟.quotient_idempotent hDid Θ
  have hQsimp : 𝒬.IsSimple := 𝒟.quotient_isSimple_of_isMaximal hΘmax
  have : Nontrivial Q := hQsimp.1
  have hQpc : 𝒬.IsPolynomiallyComplete :=
    isPolynomiallyComplete_quotient_of_isMaximal hDid hDA hD3 hΘmax
  have hQ3 : 𝒬.IsAbs3Free := isAbs3Free_quotient Θ hD3
  have hQT : 𝒬.IsTaylor := isTaylor_of_isAFree hQid (isAFree_quotient Θ hDA)
  have hcycQ : IsCyclic (τ.eval 𝒬) := τ.isCyclic_quotient Θ hcycD
  -- Step 1: Define `α := ⋂ { β ∈ Con(𝒟) | β ≰ Θ }` and `γ := α ∩ Θ`, and prove `α ≰ Θ`.
  let α : 𝒟.Congruence :=
    { rel := fun x y => ∀ β : 𝒟.Congruence, (∃ a b, β.rel a b ∧ ¬ Θ.rel a b) → β.rel x y
      iseqv := ⟨fun x β _ => β.iseqv.refl x,
        fun h β hβ => β.iseqv.symm (h β hβ),
        fun h1 h2 β hβ => β.iseqv.trans (h1 β hβ) (h2 β hβ)⟩
      compat := fun s xs ys hxy β hβ => β.compat s xs ys (fun i => hxy i β hβ) }
  have hα_not_le : ∃ a b : D, α.rel a b ∧ ¬ Θ.rel a b := by
    let Scon : Finset (Set (D × D)) :=
      Finset.univ.filter fun R => ∃ β : 𝒟.Congruence,
        (∀ x y, (x, y) ∈ R ↔ β.rel x y) ∧ (∃ a b, β.rel a b ∧ ¬ Θ.rel a b)
    have htop_mem : Set.univ ∈ Scon := by
      simp only [Scon, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨FinAlg.Congruence.top 𝒟, fun _ _ => ⟨fun _ => trivial, fun _ => trivial⟩, ?_⟩
      obtain ⟨q₁, q₂, hne⟩ := hQsimp.1
      obtain ⟨a, rfl⟩ := Quotient.exists_rep q₁; obtain ⟨b, rfl⟩ := Quotient.exists_rep q₂
      exact ⟨a, b, trivial, fun h => hne (Quotient.sound h)⟩
    have hfold : ∀ T : Finset (Set (D × D)), T.Nonempty → T ⊆ Scon →
        ∃ η : 𝒟.Congruence, (∀ x y, η.rel x y ↔ ∀ R ∈ T, (x, y) ∈ R) ∧
          (∃ a b, η.rel a b ∧ ¬ Θ.rel a b) := by
      intro T
      induction T using Finset.induction_on with
      | empty => intro hne; simp at hne
      | insert R₀ T' hR₀ ih =>
        intro _ hsub
        have hR₀in : R₀ ∈ Scon := hsub (Finset.mem_insert_self R₀ T')
        simp only [Scon, Finset.mem_filter, Finset.mem_univ, true_and] at hR₀in
        obtain ⟨β₀, hβ₀eq, hβ₀not⟩ := hR₀in
        by_cases hT' : T' = ∅
        · subst hT'
          refine ⟨β₀, fun x y => by simp [hβ₀eq], hβ₀not⟩
        · obtain ⟨η', hη'eq, hη'not⟩ := ih (Finset.nonempty_iff_ne_empty.mpr hT')
            (fun R hR => hsub (Finset.mem_insert_of_mem hR))
          let η : 𝒟.Congruence :=
            { rel := fun x y => β₀.rel x y ∧ η'.rel x y
              iseqv := ⟨fun x => ⟨β₀.iseqv.refl x, η'.iseqv.refl x⟩,
                fun h => ⟨β₀.iseqv.symm h.1, η'.iseqv.symm h.2⟩,
                fun h1 h2 => ⟨β₀.iseqv.trans h1.1 h2.1, η'.iseqv.trans h1.2 h2.2⟩⟩
              compat := fun s xs ys hxy =>
                ⟨β₀.compat s xs ys (fun i => (hxy i).1), η'.compat s xs ys (fun i => (hxy i).2)⟩ }
          refine ⟨η, fun x y => by
            simp only [Finset.mem_insert, forall_eq_or_imp, η, hβ₀eq, hη'eq], ?_⟩
          by_contra hall; push Not at hall
          rcases meet_prime_of_pc_max_cong hDid hp1 τ hcycD hΘmax hQpc
              (fun x y h1 h2 => hall x y ⟨h1, h2⟩) with h1 | h2
          · obtain ⟨a, b, hab, hnab⟩ := hβ₀not; exact hnab (h1 a b hab)
          · obtain ⟨a, b, hab, hnab⟩ := hη'not; exact hnab (h2 a b hab)
    obtain ⟨η, hηeq, a, b, hab, hnab⟩ := hfold Scon ⟨Set.univ, htop_mem⟩ (Finset.Subset.refl _)
    refine ⟨a, b, fun β hβ => ?_, hnab⟩
    have hmem : {p : D × D | β.rel p.1 p.2} ∈ Scon := by
      simp only [Scon, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨β, fun _ _ => Iff.rfl, hβ⟩
    exact (hηeq a b).mp hab _ hmem
  let γ : 𝒟.Congruence :=
    { rel := fun x y => α.rel x y ∧ Θ.rel x y
      iseqv := ⟨fun x => ⟨α.iseqv.refl x, Θ.iseqv.refl x⟩,
        fun h => ⟨α.iseqv.symm h.1, Θ.iseqv.symm h.2⟩,
        fun h1 h2 => ⟨α.iseqv.trans h1.1 h2.1, Θ.iseqv.trans h1.2 h2.2⟩⟩
      compat := fun s xs ys hxy =>
        ⟨α.compat s xs ys (fun i => (hxy i).1), Θ.compat s xs ys (fun i => (hxy i).2)⟩ }
  -- Step 2: `D → (D / α) × Q` is surjective via `cor_B9`.
  let A := Quotient α.toSetoid
  let 𝒜 := 𝒟.quotient α
  have hAid : 𝒜.IsIdempotent := 𝒟.quotient_idempotent hDid α
  have hA3 : 𝒜.IsAbs3Free := isAbs3Free_quotient α hD3
  have hAQ_surj : ∀ (a : A) (q : Q), ∃ d : D,
      Quotient.mk α.toSetoid d = a ∧ Quotient.mk Θ.toSetoid d = q := by
    let E : Set (A × Q) :=
      {z | ∃ d : D, Quotient.mk α.toSetoid d = z.1 ∧ Quotient.mk Θ.toSetoid d = z.2}
    have hEsub : (𝒜.prod 𝒬).IsSubuniverse E := fun s zs hzs => by
      choose ds hds1 hds2 using hzs
      refine ⟨𝒟.interp s ds, ?_, ?_⟩
      · change Quotient.mk α.toSetoid (𝒟.interp s ds) = 𝒜.interp s (fun i => (zs i).1)
        rw [← FinAlg.quotient_interp_mk]; congr 1; funext i; exact hds1 i
      · change Quotient.mk Θ.toSetoid (𝒟.interp s ds) = 𝒬.interp s (fun i => (zs i).2)
        rw [← FinAlg.quotient_interp_mk]; congr 1; funext i; exact hds2 i
    have hEsubd : IsSubdirect₂ E :=
      ⟨fun a => by
        obtain ⟨d, rfl⟩ := Quotient.exists_rep a; exact ⟨Quotient.mk Θ.toSetoid d, d, rfl, rfl⟩,
       fun q => by
        obtain ⟨d, rfl⟩ := Quotient.exists_rep q; exact ⟨Quotient.mk α.toSetoid d, d, rfl, rfl⟩⟩
    have hEuniv : E = Set.univ := by
      by_contra hprop
      obtain ⟨φ, _, hφiff⟩ := exists_hom_of_proper_subdirect_simple hAid hQid hQT hA3 hQ3 hQsimp
        hEsub hEsubd hprop
      obtain ⟨x, y, hxyα, hxyΘ⟩ := hα_not_le
      have h1 : φ.toFun (Quotient.mk α.toSetoid x) = Quotient.mk Θ.toSetoid x :=
        (hφiff _ _).mp ⟨x, rfl, rfl⟩
      have h2 : φ.toFun (Quotient.mk α.toSetoid y) = Quotient.mk Θ.toSetoid y :=
        (hφiff _ _).mp ⟨y, rfl, rfl⟩
      rw [Quotient.sound hxyα] at h1
      exact hxyΘ (Quotient.exact (h1.symm.trans h2))
    intro a q
    exact (Set.ext_iff.mp hEuniv (a, q)).mpr trivial
  -- Step 3: For any reflexive `W ≤ 𝒟 × 𝒟` with `W / (Θ × Θ) = Q × Q`, `proj_{D, Q}(W ∩ α) = D × Q`.
  have hproj_inter_alpha : ∀ (W : Set (D × D)), (𝒟.prod 𝒟).IsSubuniverse W →
      (∀ d : D, (d, d) ∈ W) →
      (∀ q₁ q₂ : Q, ∃ x y : D, (x, y) ∈ W ∧
        Quotient.mk Θ.toSetoid x = q₁ ∧ Quotient.mk Θ.toSetoid y = q₂) →
      ∀ (d : D) (q : Q), ∃ y : D, (d, y) ∈ W ∧ α.rel d y ∧ Quotient.mk Θ.toSetoid y = q := by
    intro W hWsub hWrefl hWfull
    let Wbar : Set ((A × A) × (Fin 2 → Q)) :=
      {z | ∃ x y : D, (x, y) ∈ W ∧
        Quotient.mk α.toSetoid x = z.1.1 ∧ Quotient.mk α.toSetoid y = z.1.2 ∧
        Quotient.mk Θ.toSetoid x = z.2 0 ∧ Quotient.mk Θ.toSetoid y = z.2 1}
    have hWbar_sub : ((𝒜.prod 𝒜).prod (FinAlg.pi fun _ : Fin 2 => 𝒬)).IsSubuniverse Wbar := by
      intro s zs hzs
      choose xs ys hxy hax hay hqx hqy using hzs
      refine ⟨𝒟.interp s xs, 𝒟.interp s ys, hWsub s (fun i => (xs i, ys i)) hxy, ?_, ?_, ?_, ?_⟩
      · change Quotient.mk α.toSetoid _ = 𝒜.interp s _
        rw [← FinAlg.quotient_interp_mk]; congr 1; funext i; exact hax i
      · change Quotient.mk α.toSetoid _ = 𝒜.interp s _
        rw [← FinAlg.quotient_interp_mk]; congr 1; funext i; exact hay i
      · change Quotient.mk Θ.toSetoid _ = 𝒬.interp s _
        rw [← FinAlg.quotient_interp_mk]; congr 1; funext i; exact hqx i
      · change Quotient.mk Θ.toSetoid _ = 𝒬.interp s _
        rw [← FinAlg.quotient_interp_mk]; congr 1; funext i; exact hqy i
    let Pfull : Set (A × A) := {p | ∃ qs : Fin 2 → Q, (p, qs) ∈ Wbar}
    have hPfull_sub : (𝒜.prod 𝒜).IsSubuniverse Pfull := fun s ps hps => by
      choose qs hqs using hps
      exact ⟨_, hWbar_sub s (fun i => (ps i, qs i)) hqs⟩
    have hPfull_refl : ∀ a : A, (a, a) ∈ Pfull := fun a => by
      obtain ⟨d, rfl⟩ := Quotient.exists_rep a
      exact ⟨![Quotient.mk Θ.toSetoid d, Quotient.mk Θ.toSetoid d],
        d, d, hWrefl d, rfl, rfl, rfl, rfl⟩
    have hexP : ∃ k : ℕ, ∃ (P : Set (A × A)), (𝒜.prod 𝒜).IsSubuniverse P ∧ P ⊆ Pfull ∧
        (∀ a : A, (a, a) ∈ P) ∧
        (∀ q₁ q₂ : Q, ∃ p ∈ P, (p, ![q₁, q₂]) ∈ Wbar) ∧ Nat.card P = k := by
      refine ⟨Nat.card Pfull, Pfull, hPfull_sub, Set.Subset.rfl, hPfull_refl, fun q₁ q₂ => ?_, rfl⟩
      obtain ⟨x, y, hxy, hx, hy⟩ := hWfull q₁ q₂
      exact ⟨(Quotient.mk α.toSetoid x, Quotient.mk α.toSetoid y),
        ⟨![q₁, q₂], x, y, hxy, rfl, rfl, hx, hy⟩, x, y, hxy, rfl, rfl, hx, hy⟩
    obtain ⟨P₀, hP₀sub, hP₀full, hP₀refl, hP₀Q, hcardP₀⟩ := Nat.find_spec hexP
    have hP₀3 : ((𝒜.prod 𝒜).restrict P₀ hP₀sub).IsAbs3Free := by
      intro B ⟨hBne, hBprop⟩ hB3
      have hBrefl := diag_subset_of_absorbs3_refl hAid hA3 hP₀sub hP₀refl hBne hB3
      obtain ⟨hBsub, tB, htB_clo, htB_abs⟩ := hB3
      obtain ⟨η, hη⟩ := SynTerm.of_termOp (FinAlg.mem_clone_iff.mp htB_clo)
      let B' : Set (A × A) := {p | ∃ h : p ∈ P₀, (⟨p, h⟩ : P₀) ∈ B}
      have hB'sub : (𝒜.prod 𝒜).IsSubuniverse B' := fun s ps hps =>
        ⟨hP₀sub s ps (fun i => (hps i).1),
         hBsub s (fun i => ⟨ps i, (hps i).1⟩) (fun i => (hps i).2)⟩
      have hB'full : B' ⊆ Pfull := fun _ hp => hP₀full hp.1
      have hB'refl : ∀ a : A, (a, a) ∈ B' := fun a => ⟨hP₀refl a, hBrefl a⟩
      let ImB : Set (Q × Q) := {q | ∃ p ∈ B', (p, ![q.1, q.2]) ∈ Wbar}
      have hImB3 : (𝒬.prod 𝒬).Absorbs 3 ImB := by
        refine ⟨fun s qs hqs => ?_, η.eval (𝒬.prod 𝒬),
          FinAlg.mem_clone_iff.mpr (η.eval_termOp (𝒬.prod 𝒬) (by decide)), fun qs hqs => ?_⟩
        · choose ps hpsB hpsW using hqs
          refine ⟨(𝒜.prod 𝒜).interp s ps, hB'sub s ps hpsB, ?_⟩
          have hw := hWbar_sub s (fun i => (ps i, ![(qs i).1, (qs i).2])) hpsW
          convert hw using 1
          apply Prod.ext
          · rfl
          · funext k; fin_cases k <;> rfl
        · have hex : ∀ i : Fin 3, ∃ p : A × A, p ∈ P₀ ∧ (p, ![(qs i).1, (qs i).2]) ∈ Wbar ∧
              (qs i ∈ ImB → p ∈ B') := fun i => by
            by_cases hi : qs i ∈ ImB
            · obtain ⟨p, hpB', hpW⟩ := hi; exact ⟨p, hpB'.1, hpW, fun _ => hpB'⟩
            · obtain ⟨p, hpP₀, hpW⟩ := hP₀Q (qs i).1 (qs i).2
              exact ⟨p, hpP₀, hpW, fun h => (hi h).elim⟩
          choose ps hpsP₀ hpsW hpsB using hex
          have hp_in_B : η.eval ((𝒜.prod 𝒜).restrict P₀ hP₀sub)
              (fun i => ⟨ps i, hpsP₀ i⟩) ∈ B := by
            rw [hη]
            exact htB_abs (fun i => ⟨ps i, hpsP₀ i⟩) fun i j hij =>
              (hqs i j hij).imp (fun h => (hpsB i h).2) (fun h => (hpsB j h).2)
          have hp_in_B' : η.eval (𝒜.prod 𝒜) ps ∈ B' := by
            refine ⟨hP₀sub.termOp (η.eval_termOp (𝒜.prod 𝒜) (by decide)) hpsP₀, ?_⟩
            have heq : (⟨η.eval (𝒜.prod 𝒜) ps,
                hP₀sub.termOp (η.eval_termOp (𝒜.prod 𝒜) (by decide)) hpsP₀⟩ : P₀) =
                η.eval ((𝒜.prod 𝒜).restrict P₀ hP₀sub) (fun i => ⟨ps i, hpsP₀ i⟩) :=
              Subtype.ext (η.eval_restrict hP₀sub (fun i => ⟨ps i, hpsP₀ i⟩)).symm
            rwa [heq]
          refine ⟨η.eval (𝒜.prod 𝒜) ps, hp_in_B', ?_⟩
          have hw := hWbar_sub.termOp
            (η.eval_termOp ((𝒜.prod 𝒜).prod (FinAlg.pi fun _ : Fin 2 => 𝒬)) (by decide)) hpsW
          rw [η.eval_prod] at hw
          convert hw using 1
          apply Prod.ext
          · rfl
          · funext k
            change ![(η.eval (𝒬.prod 𝒬) qs).1, (η.eval (𝒬.prod 𝒬) qs).2] k =
              η.eval (FinAlg.pi fun _ : Fin 2 => 𝒬) (fun i => ![(qs i).1, (qs i).2]) k
            rw [η.eval_pi, η.eval_prod]
            fin_cases k <;> rfl
      have hImB_ne : ImB.Nonempty := by
        obtain ⟨q₀, _, _⟩ := hQsimp.1
        obtain ⟨d₀, hd₀⟩ := Quotient.exists_rep q₀
        refine ⟨(q₀, q₀), (Quotient.mk α.toSetoid d₀, Quotient.mk α.toSetoid d₀),
          hB'refl _, d₀, d₀, hWrefl d₀, rfl, rfl, hd₀, hd₀⟩
      have hImB_univ : ImB = Set.univ := by
        by_contra hprop
        exact prod_abs3Free hQid hQid hQT hQ3 hQ3 ImB ⟨hImB_ne, hprop⟩ hImB3
      have hlt : Nat.card B' < Nat.find hexP := by
        have : Fintype P₀ := Fintype.ofFinite P₀
        have : Fintype B := Fintype.ofFinite B
        let eB : B' ≃ B :=
          { toFun := fun z => ⟨⟨z.1, z.2.1⟩, z.2.2⟩
            invFun := fun z => ⟨z.1.1, z.1.2, z.2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        rw [← hcardP₀, Nat.card_congr eB, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
          Fintype.card_subtype]
        have hne_u : Finset.univ.filter (· ∈ B) ≠ Finset.univ := fun h => hBprop (by
          ext z; simpa using Finset.ext_iff.mp h z)
        exact Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hne_u)
      exact Nat.find_min hexP hlt
        ⟨B', hB'sub, hB'full, hB'refl,
          fun q₁ q₂ => (Set.ext_iff.mp hImB_univ (q₁, q₂)).mpr trivial, rfl⟩
    let 𝒫₀ := (𝒜.prod 𝒜).restrict P₀ hP₀sub
    have hP₀id : 𝒫₀.IsIdempotent := fun s u => Subtype.ext (Prod.ext (hAid s u.1.1) (hAid s u.1.2))
    let W₀ : Set (P₀ × (Fin 2 → Q)) := {z | (z.1.1, z.2) ∈ Wbar}
    have hW₀sub : (𝒫₀.prod (FinAlg.pi fun _ : Fin 2 => 𝒬)).IsSubuniverse W₀ := fun s zs hzs =>
      hWbar_sub s (fun i => ((zs i).1.1, (zs i).2)) hzs
    have hW₀subD : ∀ p : P₀, ∃ z ∈ W₀, z.1 = p := fun p => by
      obtain ⟨qs, hqs⟩ := hP₀full p.2
      exact ⟨(p, qs), hqs, rfl⟩
    have hW₀projD : ∀ (i : Fin 2) (p : P₀) (q : Q), ∃ z ∈ W₀, z.1 = p ∧ z.2 i = q := by
      intro i
      let Ri : Set (P₀ × Q) := {z | ∃ qs : Fin 2 → Q, (z.1.1, qs) ∈ Wbar ∧ qs i = z.2}
      have hRi_sub : (𝒫₀.prod 𝒬).IsSubuniverse Ri := fun s zs hzs => by
        choose qs hqsW hqsi using hzs
        refine ⟨(FinAlg.pi fun _ : Fin 2 => 𝒬).interp s qs,
          hWbar_sub s (fun r => ((zs r).1.1, qs r)) hqsW, ?_⟩
        change 𝒬.interp s (fun r => qs r i) = 𝒬.interp s (fun r => (zs r).2)
        congr 1; funext r; exact hqsi r
      have hRi_subd : IsSubdirect₂ Ri :=
        ⟨fun p => by obtain ⟨qs, hqs⟩ := hP₀full p.2; exact ⟨qs i, qs, hqs, rfl⟩,
         fun q => by
          obtain ⟨d, hd⟩ := Quotient.exists_rep q
          let a := Quotient.mk α.toSetoid d
          refine ⟨⟨(a, a), hP₀refl a⟩, ![q, q], ⟨d, d, hWrefl d, rfl, rfl, hd, hd⟩, ?_⟩
          fin_cases i <;> rfl⟩
      have hRi_univ : Ri = Set.univ := by
        by_contra hprop
        obtain ⟨φ, _, hφiff⟩ := exists_hom_of_proper_subdirect_simple hP₀id hQid hQT hP₀3 hQ3
          hQsimp hRi_sub hRi_subd hprop
        obtain ⟨q₁, q₂, hqne⟩ := hQsimp.1
        obtain ⟨d₁, hd₁⟩ := Quotient.exists_rep q₁
        let a := Quotient.mk α.toSetoid d₁
        obtain ⟨d₂, ha₂, hq₂⟩ := hAQ_surj a q₂
        have hmem1 : (⟨(a, a), hP₀refl a⟩, q₁) ∈ Ri :=
          ⟨![q₁, q₁], ⟨d₁, d₁, hWrefl d₁, rfl, rfl, hd₁, hd₁⟩, by fin_cases i <;> rfl⟩
        have hmem2 : (⟨(a, a), hP₀refl a⟩, q₂) ∈ Ri :=
          ⟨![q₂, q₂], ⟨d₂, d₂, hWrefl d₂, ha₂, ha₂, hq₂, hq₂⟩, by fin_cases i <;> rfl⟩
        exact hqne (((hφiff _ _).mp hmem1).symm.trans ((hφiff _ _).mp hmem2))
      intro p q
      obtain ⟨qs, hqsW, hqsi⟩ := (Set.ext_iff.mp hRi_univ (p, q)).mpr trivial
      exact ⟨(p, qs), hqsW, rfl, hqsi⟩
    have hW₀projQ : ∀ (i j : Fin 2), i ≠ j → ∀ qi qj : Q,
        ∃ z ∈ W₀, z.2 i = qi ∧ z.2 j = qj := by
      intro i j hij qi qj
      fin_cases i <;> fin_cases j
      · exact (hij rfl).elim
      · obtain ⟨p, hp, hW⟩ := hP₀Q qi qj
        exact ⟨(⟨p, hp⟩, ![qi, qj]), hW, rfl, rfl⟩
      · obtain ⟨p, hp, hW⟩ := hP₀Q qj qi
        exact ⟨(⟨p, hp⟩, ![qj, qi]), hW, rfl, rfl⟩
      · exact (hij rfl).elim
    have hW₀univ : W₀ = Set.univ :=
      subdirect_prod_pc_full hP₀id hP₀3 hp1 τ 2 (fun _ => hQid) (fun _ => hQpc)
        (fun _ => hQsimp) (fun _ => hQ3) (fun _ => hcycQ) hW₀sub hW₀subD hW₀projD hW₀projQ
    obtain ⟨q₁, q₂, hqne⟩ := hQsimp.1
    obtain ⟨d₀, _⟩ := Quotient.exists_rep q₁
    let a₀ := Quotient.mk α.toSetoid d₀
    have hmemWbar : ((a₀, a₀), ![q₁, q₂]) ∈ Wbar :=
      (Set.ext_iff.mp hW₀univ (⟨(a₀, a₀), hP₀refl a₀⟩, ![q₁, q₂])).mpr trivial
    obtain ⟨x₀, y₀, hx₀y₀W, hax₀, hay₀, hqx₀, hqy₀⟩ := hmemWbar
    have hαx₀y₀ : α.rel x₀ y₀ := Quotient.exact (hax₀.trans hay₀.symm)
    have hnx₀y₀ : ¬ Θ.rel x₀ y₀ := fun h => hqne (hqx₀.symm.trans ((Quotient.sound h).trans hqy₀))
    let Rw : Set (D × Q) :=
      {z | ∃ y : D, (z.1, y) ∈ W ∧ α.rel z.1 y ∧ Quotient.mk Θ.toSetoid y = z.2}
    have hRw_sub : (𝒟.prod 𝒬).IsSubuniverse Rw := fun s zs hzs => by
      choose ys hysW hysα hysQ using hzs
      refine ⟨𝒟.interp s ys, hWsub s (fun i => ((zs i).1, ys i)) hysW,
        α.compat s (fun i => (zs i).1) ys hysα, ?_⟩
      change Quotient.mk Θ.toSetoid (𝒟.interp s ys) = 𝒬.interp s (fun i => (zs i).2)
      rw [← FinAlg.quotient_interp_mk]; congr 1; funext i; exact hysQ i
    have hRw_subd : IsSubdirect₂ Rw :=
      ⟨fun d => ⟨Quotient.mk Θ.toSetoid d, d, hWrefl d, α.iseqv.refl d, rfl⟩,
       fun q => by
        obtain ⟨d, rfl⟩ := Quotient.exists_rep q; exact ⟨d, d, hWrefl d, α.iseqv.refl d, rfl⟩⟩
    have hRw_univ : Rw = Set.univ := by
      by_contra hprop
      obtain ⟨φ, _, hφiff⟩ := exists_hom_of_proper_subdirect_simple hDid hQid hQT hD3 hQ3 hQsimp
        hRw_sub hRw_subd hprop
      have hφx₀ : φ.toFun x₀ = Quotient.mk Θ.toSetoid x₀ :=
        (hφiff _ _).mp ⟨x₀, hWrefl x₀, α.iseqv.refl x₀, rfl⟩
      have hφy₀ : φ.toFun x₀ = Quotient.mk Θ.toSetoid y₀ :=
        (hφiff _ _).mp ⟨y₀, hx₀y₀W, hαx₀y₀, rfl⟩
      exact hnx₀y₀ (Quotient.exact (hφx₀.symm.trans hφy₀))
    intro d q
    exact (Set.ext_iff.mp hRw_univ (d, q)).mpr trivial
  -- Step 4: Assume `(W₁ ∩ W₂) ⊆ Θ` and derive a contradiction via `Γ₀` and `F ≤ Q × Γ₀`.
  by_contra hcontra
  push Not at hcontra
  have h1proj := hproj_inter_alpha W₁ hW₁sub hW₁refl hW₁full
  have h2proj := hproj_inter_alpha W₂ hW₂sub hW₂refl hW₂full
  let Γ₀ : Set (D × D) :=
    {p | γ.rel p.1 p.2 ∧ ∃ x : D, (x, p.1) ∈ W₁ ∧ α.rel x p.1 ∧ (x, p.2) ∈ W₂ ∧ α.rel x p.2}
  have hΓ₀sub : (𝒟.prod 𝒟).IsSubuniverse Γ₀ := fun s ps hps => by
    have hγ := γ.compat s (fun i => (ps i).1) (fun i => (ps i).2) (fun i => (hps i).1)
    choose xs hx1 hα1 hx2 hα2 using fun i => (hps i).2
    exact ⟨hγ, 𝒟.interp s xs, hW₁sub s (fun i => (xs i, (ps i).1)) hx1,
      α.compat s xs (fun i => (ps i).1) hα1,
      hW₂sub s (fun i => (xs i, (ps i).2)) hx2,
      α.compat s xs (fun i => (ps i).2) hα2⟩
  have hΓ₀refl : ∀ d : D, (d, d) ∈ Γ₀ := fun d =>
    ⟨γ.iseqv.refl d, d, hW₁refl d, α.iseqv.refl d, hW₂refl d, α.iseqv.refl d⟩
  let F : Set (Q × (D × D)) :=
    {z | z.2 ∈ Γ₀ ∧ ∃ x : D, Quotient.mk Θ.toSetoid x = z.1 ∧
      (x, z.2.1) ∈ W₁ ∧ α.rel x z.2.1 ∧ (x, z.2.2) ∈ W₂ ∧ α.rel x z.2.2}
  have hFsub : (𝒬.prod (𝒟.prod 𝒟)).IsSubuniverse F := fun s zs hzs => by
    have hΓ := hΓ₀sub s (fun i => (zs i).2) (fun i => (hzs i).1)
    choose xs hqx hx1 hα1 hx2 hα2 using fun i => (hzs i).2
    refine ⟨hΓ, 𝒟.interp s xs, ?_,
      hW₁sub s (fun i => (xs i, (zs i).2.1)) hx1, α.compat s xs (fun i => (zs i).2.1) hα1,
      hW₂sub s (fun i => (xs i, (zs i).2.2)) hx2, α.compat s xs (fun i => (zs i).2.2) hα2⟩
    change Quotient.mk Θ.toSetoid (𝒟.interp s xs) = 𝒬.interp s (fun i => (zs i).1)
    rw [← FinAlg.quotient_interp_mk]; congr 1; funext i; exact hqx i
  have hF_diag : ∀ (q : Q) (y : D), (q, (y, y)) ∈ F → q = Quotient.mk Θ.toSetoid y := by
    rintro q y ⟨_, x, rfl, hx1, _, hx2, _⟩
    exact Quotient.sound (hcontra x y hx1 hx2)
  have hexB : ∃ k : ℕ, ∃ (B : Set (D × D)), (𝒟.prod 𝒟).IsSubuniverse B ∧ B ⊆ Γ₀ ∧
      (∀ d : D, (d, d) ∈ B) ∧
      (∀ q₁ q₂ : Q, ∃ p ∈ B, (q₁, p) ∈ F ∧ Quotient.mk Θ.toSetoid p.1 = q₂) ∧
      Nat.card B = k := by
    refine ⟨Nat.card Γ₀, Γ₀, hΓ₀sub, Set.Subset.rfl, hΓ₀refl, fun q₁ q₂ => ?_, rfl⟩
    obtain ⟨x, rfl⟩ := Quotient.exists_rep q₁
    obtain ⟨y₁, hy₁W, hy₁α, hy₁q⟩ := h1proj x q₂
    obtain ⟨y₂, hy₂W, hy₂α, hy₂q⟩ := h2proj x q₂
    have hγy : γ.rel y₁ y₂ :=
      ⟨α.iseqv.trans (α.iseqv.symm hy₁α) hy₂α, Quotient.exact (hy₁q.trans hy₂q.symm)⟩
    have hmemΓ : (y₁, y₂) ∈ Γ₀ := ⟨hγy, x, hy₁W, hy₁α, hy₂W, hy₂α⟩
    exact ⟨(y₁, y₂), hmemΓ, ⟨hmemΓ, x, rfl, hy₁W, hy₁α, hy₂W, hy₂α⟩, hy₁q⟩
  obtain ⟨B₀, hB₀sub, hB₀Γ, hB₀refl, hB₀im, hcardB₀⟩ := Nat.find_spec hexB
  let ℬ₀ := (𝒟.prod 𝒟).restrict B₀ hB₀sub
  have hB₀id : ℬ₀.IsIdempotent := fun s u => Subtype.ext (Prod.ext (hDid s u.1.1) (hDid s u.1.2))
  have hB₀3 : ℬ₀.IsAbs3Free := by
    intro C ⟨hCne, hCprop⟩ hC3
    have hCrefl := diag_subset_of_absorbs3_refl hDid hD3 hB₀sub hB₀refl hCne hC3
    obtain ⟨hCsub, tC, htC_clo, htC_abs⟩ := hC3
    obtain ⟨η, hη⟩ := SynTerm.of_termOp (FinAlg.mem_clone_iff.mp htC_clo)
    let C' : Set (D × D) := {p | ∃ h : p ∈ B₀, (⟨p, h⟩ : B₀) ∈ C}
    have hC'sub : (𝒟.prod 𝒟).IsSubuniverse C' := fun s ps hps =>
      ⟨hB₀sub s ps (fun i => (hps i).1),
       hCsub s (fun i => ⟨ps i, (hps i).1⟩) (fun i => (hps i).2)⟩
    have hC'Γ : C' ⊆ Γ₀ := fun _ hp => hB₀Γ hp.1
    have hC'refl : ∀ d : D, (d, d) ∈ C' := fun d => ⟨hB₀refl d, hCrefl d⟩
    let ImC : Set (Q × Q) := {q | ∃ p ∈ C', (q.1, p) ∈ F ∧ Quotient.mk Θ.toSetoid p.1 = q.2}
    have hImC3 : (𝒬.prod 𝒬).Absorbs 3 ImC := by
      refine ⟨fun s qs hqs => ?_, η.eval (𝒬.prod 𝒬),
        FinAlg.mem_clone_iff.mpr (η.eval_termOp (𝒬.prod 𝒬) (by decide)), fun qs hqs => ?_⟩
      · choose ps hpsC hpsF hpsQ using hqs
        refine ⟨(𝒟.prod 𝒟).interp s ps, hC'sub s ps hpsC,
          hFsub s (fun i => ((qs i).1, ps i)) hpsF, ?_⟩
        change Quotient.mk Θ.toSetoid (𝒟.interp s (fun i => (ps i).1)) =
          𝒬.interp s (fun i => (qs i).2)
        rw [← FinAlg.quotient_interp_mk]; congr 1; funext i; exact hpsQ i
      · have hex : ∀ i : Fin 3, ∃ p : D × D, p ∈ B₀ ∧ ((qs i).1, p) ∈ F ∧
            Quotient.mk Θ.toSetoid p.1 = (qs i).2 ∧ (qs i ∈ ImC → p ∈ C') := fun i => by
          by_cases hi : qs i ∈ ImC
          · obtain ⟨p, hpC', hpF, hpQ⟩ := hi; exact ⟨p, hpC'.1, hpF, hpQ, fun _ => hpC'⟩
          · obtain ⟨p, hpB₀, hpF, hpQ⟩ := hB₀im (qs i).1 (qs i).2
            exact ⟨p, hpB₀, hpF, hpQ, fun h => (hi h).elim⟩
        choose ps hpsB₀ hpsF hpsQ hpsC using hex
        have hp_in_C : η.eval ℬ₀ (fun i => ⟨ps i, hpsB₀ i⟩) ∈ C := by
          rw [hη]
          exact htC_abs (fun i => ⟨ps i, hpsB₀ i⟩) fun i j hij =>
            (hqs i j hij).imp (fun h => (hpsC i h).2) (fun h => (hpsC j h).2)
        have hp_in_C' : η.eval (𝒟.prod 𝒟) ps ∈ C' := by
          refine ⟨hB₀sub.termOp (η.eval_termOp (𝒟.prod 𝒟) (by decide)) hpsB₀, ?_⟩
          have heq : (⟨η.eval (𝒟.prod 𝒟) ps,
              hB₀sub.termOp (η.eval_termOp (𝒟.prod 𝒟) (by decide)) hpsB₀⟩ : B₀) =
              η.eval ℬ₀ (fun i => ⟨ps i, hpsB₀ i⟩) :=
            Subtype.ext (η.eval_restrict hB₀sub (fun i => ⟨ps i, hpsB₀ i⟩)).symm
          rwa [heq]
        have hFmem := hFsub.termOp (η.eval_termOp (𝒬.prod (𝒟.prod 𝒟)) (by decide)) hpsF
        rw [η.eval_prod] at hFmem
        refine ⟨η.eval (𝒟.prod 𝒟) ps, hp_in_C', ?_, ?_⟩
        · convert hFmem using 1
          apply Prod.ext
          · rw [η.eval_prod]
          · rfl
        · rw [η.eval_prod, ← η.eval_quotient Θ, η.eval_prod]
          dsimp only; congr 1; funext i; exact hpsQ i
    have hImC_ne : ImC.Nonempty := by
      obtain ⟨q₀, _, _⟩ := hQsimp.1
      obtain ⟨d₀, hd₀⟩ := Quotient.exists_rep q₀
      exact ⟨(q₀, q₀), (d₀, d₀), hC'refl d₀,
        ⟨hΓ₀refl d₀, d₀, hd₀, hW₁refl d₀, α.iseqv.refl d₀, hW₂refl d₀, α.iseqv.refl d₀⟩, hd₀⟩
    have hImC_univ : ImC = Set.univ := by
      by_contra hprop
      exact prod_abs3Free hQid hQid hQT hQ3 hQ3 ImC ⟨hImC_ne, hprop⟩ hImC3
    have hlt : Nat.card C' < Nat.find hexB := by
      have : Fintype B₀ := Fintype.ofFinite B₀
      have : Fintype C := Fintype.ofFinite C
      let eC : C' ≃ C :=
        { toFun := fun z => ⟨⟨z.1, z.2.1⟩, z.2.2⟩
          invFun := fun z => ⟨z.1.1, z.1.2, z.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [← hcardB₀, Nat.card_congr eC, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
        Fintype.card_subtype]
      have hne_u : Finset.univ.filter (· ∈ C) ≠ Finset.univ := fun h => hCprop (by
        ext z; simpa using Finset.ext_iff.mp h z)
      exact Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hne_u)
    exact Nat.find_min hexB hlt
      ⟨C', hC'sub, hC'Γ, hC'refl,
        fun q₁ q₂ => (Set.ext_iff.mp hImC_univ (q₁, q₂)).mpr trivial, rfl⟩
  let FB : Set (B₀ × Q) := {z | (z.2, z.1.1) ∈ F}
  have hFB_sub : (ℬ₀.prod 𝒬).IsSubuniverse FB := fun s zs hzs =>
    hFsub s (fun i => ((zs i).2, (zs i).1.1)) hzs
  have hFB_subd : IsSubdirect₂ FB :=
    ⟨fun b => by
      obtain ⟨_, x, hx1, hα1, hx2, hα2⟩ := hB₀Γ b.2
      exact ⟨Quotient.mk Θ.toSetoid x, hB₀Γ b.2, x, rfl, hx1, hα1, hx2, hα2⟩,
     fun q => by
      obtain ⟨p, hpB₀, hpF, _⟩ := hB₀im q q
      exact ⟨⟨p, hpB₀⟩, hpF⟩⟩
  have hFB_prop : IsProper FB := by
    intro hall
    obtain ⟨q₁, q₂, hqne⟩ := hQsimp.1
    obtain ⟨y, hy⟩ := Quotient.exists_rep q₁
    have hmem : (q₂, (y, y)) ∈ F := (Set.ext_iff.mp hall (⟨(y, y), hB₀refl y⟩, q₂)).mpr trivial
    exact hqne (hy.symm.trans (hF_diag q₂ y hmem).symm)
  obtain ⟨φ, hφsurj, hφiff⟩ := exists_hom_of_proper_subdirect_simple hB₀id hQid hQT hB₀3 hQ3 hQsimp
    hFB_sub hFB_subd hFB_prop
  have hφ_diag : ∀ y : D, φ.toFun ⟨(y, y), hB₀refl y⟩ = Quotient.mk Θ.toSetoid y := fun y =>
    (hφiff _ _).mp ⟨hΓ₀refl y, y, rfl, hW₁refl y, α.iseqv.refl y, hW₂refl y, α.iseqv.refl y⟩
  have hφ_const : ∀ b : B₀, φ.toFun b = Quotient.mk Θ.toSetoid b.1.1 := by
    rcases no_essential_hom_to_pc_of_cyclic hQid hQpc hp1 τ hcycD hB₀sub φ hφsurj with h1 | h2
    · intro b
      exact (h1 b ⟨(b.1.1, b.1.1), hB₀refl b.1.1⟩ rfl).trans (hφ_diag b.1.1)
    · intro b
      have hγ : Θ.rel b.1.1 b.1.2 := (hB₀Γ b.2).1.2
      exact (h2 b ⟨(b.1.2, b.1.2), hB₀refl b.1.2⟩ rfl).trans
        ((hφ_diag b.1.2).trans (Quotient.sound hγ).symm)
  obtain ⟨q₁, q₂, hqne⟩ := hQsimp.1
  obtain ⟨p, hpB₀, hpF, hpQ⟩ := hB₀im q₁ q₂
  have h1 : φ.toFun ⟨p, hpB₀⟩ = q₁ := (hφiff _ _).mp hpF
  have h2 : φ.toFun ⟨p, hpB₀⟩ = q₂ := (hφ_const ⟨p, hpB₀⟩).trans hpQ
  exact hqne (h1.symm.trans h2)

/-- General intersection theorem: if `𝒟₁, 𝒟₂` are finite idempotent `a`-free `3`-abs-free
algebras, `θ₁, θ₂` are maximal congruences, `R₁, R₂ ≤_sd 𝒟₁ × 𝒟₂` both project onto
`(𝒟₁ / θ₁) × (𝒟₂ / θ₂)`, and `R₁ ∩ R₂` is subdirect, then `R₁ ∩ R₂` also projects onto
`(𝒟₁ / θ₁) × (𝒟₂ / θ₂)`. -/
theorem inter_subdirect_pc_full {σ : AlgSignature.{u}} {D₁ : Type v} {D₂ : Type v}
    [Finite D₁] [Finite D₂] {𝒟₁ : FinAlg σ D₁} {𝒟₂ : FinAlg σ D₂}
    (h1id : 𝒟₁.IsIdempotent) (h2id : 𝒟₂.IsIdempotent)
    (h1A : 𝒟₁.IsAFree) (h2A : 𝒟₂.IsAFree)
    (h13 : 𝒟₁.IsAbs3Free) (h23 : 𝒟₂.IsAbs3Free)
    {θ₁ : 𝒟₁.Congruence} {θ₂ : 𝒟₂.Congruence}
    (h1max : θ₁.IsMaximal) (h2max : θ₂.IsMaximal)
    {R₁ R₂ : Set (D₁ × D₂)}
    (hR₁sub : (𝒟₁.prod 𝒟₂).IsSubuniverse R₁) (hR₂sub : (𝒟₁.prod 𝒟₂).IsSubuniverse R₂)
    (hSsubd : IsSubdirect₂ (R₁ ∩ R₂))
    (hR₁full : ∀ (q₁ : Quotient θ₁.toSetoid) (q₂ : Quotient θ₂.toSetoid),
      ∃ x y, (x, y) ∈ R₁ ∧ Quotient.mk θ₁.toSetoid x = q₁ ∧ Quotient.mk θ₂.toSetoid y = q₂)
    (hR₂full : ∀ (q₁ : Quotient θ₁.toSetoid) (q₂ : Quotient θ₂.toSetoid),
      ∃ x y, (x, y) ∈ R₂ ∧ Quotient.mk θ₁.toSetoid x = q₁ ∧ Quotient.mk θ₂.toSetoid y = q₂) :
    ∀ (q₁ : Quotient θ₁.toSetoid) (q₂ : Quotient θ₂.toSetoid),
      ∃ x y, (x, y) ∈ R₁ ∩ R₂ ∧ Quotient.mk θ₁.toSetoid x = q₁ ∧
        Quotient.mk θ₂.toSetoid y = q₂ := by
  classical
  let Q₁ := Quotient θ₁.toSetoid; let Q₂ := Quotient θ₂.toSetoid
  let 𝒬₁ := 𝒟₁.quotient θ₁; let 𝒬₂ := 𝒟₂.quotient θ₂
  have hQ₁id : 𝒬₁.IsIdempotent := 𝒟₁.quotient_idempotent h1id θ₁
  have hQ₂id : 𝒬₂.IsIdempotent := 𝒟₂.quotient_idempotent h2id θ₂
  have hQ₁simp : 𝒬₁.IsSimple := 𝒟₁.quotient_isSimple_of_isMaximal h1max
  have hQ₂simp : 𝒬₂.IsSimple := 𝒟₂.quotient_isSimple_of_isMaximal h2max
  have hQ₁3 : 𝒬₁.IsAbs3Free := isAbs3Free_quotient θ₁ h13
  have hQ₂3 : 𝒬₂.IsAbs3Free := isAbs3Free_quotient θ₂ h23
  have hQ₂T : 𝒬₂.IsTaylor := isTaylor_of_isAFree hQ₂id (isAFree_quotient θ₂ h2A)
  let SQ : Set (Q₁ × Q₂) :=
    {z | ∃ x y, (x, y) ∈ R₁ ∩ R₂ ∧ Quotient.mk θ₁.toSetoid x = z.1 ∧
      Quotient.mk θ₂.toSetoid y = z.2}
  have hSQ_sub : (𝒬₁.prod 𝒬₂).IsSubuniverse SQ := fun s zs hzs => by
    choose xs ys hxy hq1 hq2 using hzs
    refine ⟨𝒟₁.interp s xs, 𝒟₂.interp s ys,
      ⟨hR₁sub s (fun i => (xs i, ys i)) (fun i => (hxy i).1),
       hR₂sub s (fun i => (xs i, ys i)) (fun i => (hxy i).2)⟩, ?_, ?_⟩
    · change Quotient.mk θ₁.toSetoid _ = 𝒬₁.interp s _
      rw [← FinAlg.quotient_interp_mk]; congr 1; funext i; exact hq1 i
    · change Quotient.mk θ₂.toSetoid _ = 𝒬₂.interp s _
      rw [← FinAlg.quotient_interp_mk]; congr 1; funext i; exact hq2 i
  have hSQ_subd : IsSubdirect₂ SQ :=
    ⟨fun q₁ => by
      obtain ⟨x, rfl⟩ := Quotient.exists_rep q₁; obtain ⟨y, hy⟩ := hSsubd.1 x
      exact ⟨Quotient.mk θ₂.toSetoid y, x, y, hy, rfl, rfl⟩,
     fun q₂ => by
      obtain ⟨y, rfl⟩ := Quotient.exists_rep q₂; obtain ⟨x, hx⟩ := hSsubd.2 y
      exact ⟨Quotient.mk θ₁.toSetoid x, x, y, hx, rfl, rfl⟩⟩
  by_contra hnot
  have hSQ_prop : IsProper SQ :=
    fun hall => hnot fun q₁ q₂ => (Set.ext_iff.mp hall (q₁, q₂)).mpr trivial
  obtain ⟨φ, hφsurj, hφiff⟩ := exists_hom_of_proper_subdirect_simple hQ₁id hQ₂id hQ₂T hQ₁3 hQ₂3
    hQ₂simp hSQ_sub hSQ_subd hSQ_prop
  have hφinj : Function.Injective φ.toFun := by
    rcases hQ₁simp.2 φ.ker with hbot | htop
    · intro a b hab
      have h : φ.ker.rel a b := hab
      rw [hbot] at h; exact h
    · exfalso; obtain ⟨y₁, y₂, hyne⟩ := hQ₂simp.1
      obtain ⟨x₁, rfl⟩ := hφsurj y₁; obtain ⟨x₂, rfl⟩ := hφsurj y₂
      have h : φ.ker.rel x₁ x₂ := by rw [htop]; trivial
      exact hyne h
  have hexD : ∃ k : ℕ, ∃ (D₀ : Set (D₁ × D₂)), (𝒟₁.prod 𝒟₂).IsSubuniverse D₀ ∧
      D₀ ⊆ R₁ ∩ R₂ ∧ IsSubdirect₂ D₀ ∧ Nat.card D₀ = k :=
    ⟨Nat.card (R₁ ∩ R₂ : Set (D₁ × D₂)), R₁ ∩ R₂, hR₁sub.inter hR₂sub, Set.Subset.rfl, hSsubd, rfl⟩
  obtain ⟨D₀, hD₀sub, hD₀le, hD₀subd, hcardD₀⟩ := Nat.find_spec hexD
  let 𝒟₀ := (𝒟₁.prod 𝒟₂).restrict D₀ hD₀sub
  have hD₀id : 𝒟₀.IsIdempotent := fun s u => Subtype.ext (Prod.ext (h1id s u.1.1) (h2id s u.1.2))
  have hD₀A : 𝒟₀.IsAFree := isAFree_restrict hD₀sub (isAFree_prod h1id h2id h1A h2A)
  have hD₀3 : 𝒟₀.IsAbs3Free := by
    intro B ⟨hBne, hBprop⟩ ⟨hBsub, tB, htB_clo, htB_abs⟩
    obtain ⟨η, hη⟩ := SynTerm.of_termOp (FinAlg.mem_clone_iff.mp htB_clo)
    let B' : Set (D₁ × D₂) := {p | ∃ h : p ∈ D₀, (⟨p, h⟩ : D₀) ∈ B}
    have hB'sub : (𝒟₁.prod 𝒟₂).IsSubuniverse B' := fun s ps hps =>
      ⟨hD₀sub s ps (fun i => (hps i).1),
       hBsub s (fun i => ⟨ps i, (hps i).1⟩) (fun i => (hps i).2)⟩
    have hB'le : B' ⊆ R₁ ∩ R₂ := fun _ hp => hD₀le hp.1
    have hB'subd : IsSubdirect₂ B' := by
      constructor
      · intro x
        let P₁ : Set D₁ := {a | ∃ y : D₂, (a, y) ∈ B'}
        have hP₁3 : 𝒟₁.Absorbs 3 P₁ := by
          refine ⟨fun s xs hxs => ?_, η.eval 𝒟₁,
            FinAlg.mem_clone_iff.mpr (η.eval_termOp 𝒟₁ (by decide)), fun xs hxs => ?_⟩
          · choose ys hys using hxs
            exact ⟨𝒟₂.interp s ys, hB'sub s (fun i => (xs i, ys i)) hys⟩
          · have hex : ∀ i : Fin 3, ∃ y : D₂, (xs i, y) ∈ D₀ ∧ (xs i ∈ P₁ → (xs i, y) ∈ B') :=
              fun i => by
                by_cases hi : xs i ∈ P₁
                · obtain ⟨y, hyB'⟩ := hi; exact ⟨y, hyB'.1, fun _ => hyB'⟩
                · obtain ⟨y, hyD₀⟩ := hD₀subd.1 (xs i); exact ⟨y, hyD₀, fun h => (hi h).elim⟩
            choose ys hysD hysB using hex
            have hm : η.eval 𝒟₀ (fun i => ⟨(xs i, ys i), hysD i⟩) ∈ B := by
              rw [hη]
              exact htB_abs (fun i => ⟨(xs i, ys i), hysD i⟩) fun i j hij =>
                (hxs i j hij).imp (fun h => (hysB i h).2) (fun h => (hysB j h).2)
            have heval := η.eval_restrict hD₀sub (fun i => ⟨(xs i, ys i), hysD i⟩)
            rw [η.eval_prod] at heval
            refine ⟨η.eval 𝒟₂ ys, ?_⟩
            have hmem : (η.eval 𝒟₁ xs, η.eval 𝒟₂ ys) ∈ B' := by
              refine ⟨heval ▸ (η.eval 𝒟₀ (fun i => ⟨(xs i, ys i), hysD i⟩)).2, ?_⟩
              have heq : (⟨(η.eval 𝒟₁ xs, η.eval 𝒟₂ ys),
                  heval ▸ (η.eval 𝒟₀ (fun i => ⟨(xs i, ys i), hysD i⟩)).2⟩ : D₀) =
                  η.eval 𝒟₀ (fun i => ⟨(xs i, ys i), hysD i⟩) := Subtype.ext heval.symm
              rwa [heq]
            exact hmem
        have hP₁univ : P₁ = Set.univ := by
          by_contra hprop
          obtain ⟨⟨p₀, hp₀⟩, hp₀B⟩ := hBne
          exact h13 P₁ ⟨⟨p₀.1, p₀.2, hp₀, hp₀B⟩, hprop⟩ hP₁3
        exact (Set.ext_iff.mp hP₁univ x).mpr trivial
      · intro y
        let P₂ : Set D₂ := {b | ∃ x : D₁, (x, b) ∈ B'}
        have hP₂3 : 𝒟₂.Absorbs 3 P₂ := by
          refine ⟨fun s ys hys => ?_, η.eval 𝒟₂,
            FinAlg.mem_clone_iff.mpr (η.eval_termOp 𝒟₂ (by decide)), fun ys hys => ?_⟩
          · choose xs hxs using hys
            exact ⟨𝒟₁.interp s xs, hB'sub s (fun i => (xs i, ys i)) hxs⟩
          · have hex : ∀ i : Fin 3, ∃ x : D₁, (x, ys i) ∈ D₀ ∧ (ys i ∈ P₂ → (x, ys i) ∈ B') :=
              fun i => by
                by_cases hi : ys i ∈ P₂
                · obtain ⟨x, hxB'⟩ := hi; exact ⟨x, hxB'.1, fun _ => hxB'⟩
                · obtain ⟨x, hxD₀⟩ := hD₀subd.2 (ys i); exact ⟨x, hxD₀, fun h => (hi h).elim⟩
            choose xs hxsD hxsB using hex
            have hm : η.eval 𝒟₀ (fun i => ⟨(xs i, ys i), hxsD i⟩) ∈ B := by
              rw [hη]
              exact htB_abs (fun i => ⟨(xs i, ys i), hxsD i⟩) fun i j hij =>
                (hys i j hij).imp (fun h => (hxsB i h).2) (fun h => (hxsB j h).2)
            have heval := η.eval_restrict hD₀sub (fun i => ⟨(xs i, ys i), hxsD i⟩)
            rw [η.eval_prod] at heval
            refine ⟨η.eval 𝒟₁ xs, ?_⟩
            have hmem : (η.eval 𝒟₁ xs, η.eval 𝒟₂ ys) ∈ B' := by
              refine ⟨heval ▸ (η.eval 𝒟₀ (fun i => ⟨(xs i, ys i), hxsD i⟩)).2, ?_⟩
              have heq : (⟨(η.eval 𝒟₁ xs, η.eval 𝒟₂ ys),
                  heval ▸ (η.eval 𝒟₀ (fun i => ⟨(xs i, ys i), hxsD i⟩)).2⟩ : D₀) =
                  η.eval 𝒟₀ (fun i => ⟨(xs i, ys i), hxsD i⟩) := Subtype.ext heval.symm
              rwa [heq]
            exact hmem
        have hP₂univ : P₂ = Set.univ := by
          by_contra hprop
          obtain ⟨⟨p₀, hp₀⟩, hp₀B⟩ := hBne
          exact h23 P₂ ⟨⟨p₀.2, p₀.1, hp₀, hp₀B⟩, hprop⟩ hP₂3
        exact (Set.ext_iff.mp hP₂univ y).mpr trivial
    have hlt : Nat.card B' < Nat.find hexD := by
      have : Fintype D₀ := Fintype.ofFinite D₀
      have : Fintype B := Fintype.ofFinite B
      let eB : B' ≃ B :=
        { toFun := fun z => ⟨⟨z.1, z.2.1⟩, z.2.2⟩
          invFun := fun z => ⟨z.1.1, z.1.2, z.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [← hcardD₀, Nat.card_congr eB, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
        Fintype.card_subtype]
      have hne_u : Finset.univ.filter (· ∈ B) ≠ Finset.univ := fun h => hBprop (by
        ext z; simpa using Finset.ext_iff.mp h z)
      exact Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hne_u)
    exact Nat.find_min hexD hlt ⟨B', hB'sub, hB'le, hB'subd, rfl⟩
  let Θ : 𝒟₀.Congruence :=
    { rel := fun u v => θ₁.rel u.1.1 v.1.1
      iseqv := ⟨fun u => θ₁.iseqv.refl u.1.1, fun h => θ₁.iseqv.symm h,
        fun h1 h2 => θ₁.iseqv.trans h1 h2⟩
      compat := fun s us vs huv => θ₁.compat s (fun i => (us i).1.1) (fun i => (vs i).1.1) huv }
  have hΘmax : Θ.IsMaximal := by
    refine ⟨fun htop => ?_, fun η hΘη => ?_⟩
    · obtain ⟨q₁, q₂, hqne⟩ := hQ₁simp.1
      obtain ⟨x₁, rfl⟩ := Quotient.exists_rep q₁; obtain ⟨x₂, rfl⟩ := Quotient.exists_rep q₂
      obtain ⟨y₁, hy₁⟩ := hD₀subd.1 x₁; obtain ⟨y₂, hy₂⟩ := hD₀subd.1 x₂
      have h : Θ.rel ⟨(x₁, y₁), hy₁⟩ ⟨(x₂, y₂), hy₂⟩ := by rw [htop]; trivial
      exact hqne (Quotient.sound h)
    · let ψ : 𝒟₀.Hom 𝒬₁ :=
        { toFun := fun u => Quotient.mk θ₁.toSetoid u.1.1
          map_interp := fun s us => (FinAlg.quotient_interp_mk 𝒟₁ θ₁ s (fun i => (us i).1.1)).symm }
      have hψsurj : Function.Surjective ψ.toFun := fun q => by
        obtain ⟨x, rfl⟩ := Quotient.exists_rep q; obtain ⟨y, hy⟩ := hD₀subd.1 x
        exact ⟨⟨(x, y), hy⟩, rfl⟩
      let ηQ : 𝒬₁.Congruence :=
        { rel := fun a b => ∀ u v : D₀, ψ.toFun u = a → ψ.toFun v = b → η.rel u v
          iseqv := ⟨fun _ u v hu hv => hΘη.1 u v (Quotient.exact (hu.trans hv.symm)),
            fun h u v hu hv => η.iseqv.symm (h v u hv hu),
            fun {a b c} h12 h23 u w hu hw => by
              obtain ⟨v, hv⟩ := hψsurj b
              exact η.iseqv.trans (h12 u v hu hv) (h23 v w hv hw)⟩
          compat := fun s as bs hab u v hu hv => by
            choose us hus using fun i => hψsurj (as i)
            choose vs hvs using fun i => hψsurj (bs i)
            have h1 : η.rel u (𝒟₀.interp s us) := hΘη.1 u _ (Quotient.exact (hu.trans (by
              change 𝒬₁.interp s as = ψ.toFun (𝒟₀.interp s us)
              rw [ψ.map_interp]; congr 1; funext i; exact (hus i).symm)))
            have h2 : η.rel (𝒟₀.interp s us) (𝒟₀.interp s vs) :=
              η.compat s us vs (fun i => hab i (us i) (vs i) (hus i) (hvs i))
            have h3 : η.rel (𝒟₀.interp s vs) v := hΘη.1 _ v (Quotient.exact
              ((show ψ.toFun (𝒟₀.interp s vs) = 𝒬₁.interp s bs by
                rw [ψ.map_interp]; congr 1; funext i; exact hvs i).trans hv.symm))
            exact η.iseqv.trans h1 (η.iseqv.trans h2 h3) }
      rcases hQ₁simp.2 ηQ with hbot | htop
      · exfalso
        exact hΘη.2 fun u v h => by
          have hq : ηQ.rel (ψ.toFun u) (ψ.toFun v) := fun u' v' hu' hv' =>
            η.iseqv.trans (hΘη.1 u' u (Quotient.exact hu'))
              (η.iseqv.trans h (hΘη.1 v v' (Quotient.exact hv'.symm)))
          rw [hbot] at hq; exact Quotient.exact hq
      · exact FinAlg.Congruence.ext (funext₂ fun u v => propext ⟨fun _ => trivial, fun _ => by
          have hq : ηQ.rel (ψ.toFun u) (ψ.toFun v) := by rw [htop]; trivial
          exact hq u v rfl rfl⟩)
  let W₁ : Set (D₀ × D₀) := {p | (p.1.1.1, p.2.1.2) ∈ R₁}
  let W₂ : Set (D₀ × D₀) := {p | (p.1.1.1, p.2.1.2) ∈ R₂}
  have hW₁sub : (𝒟₀.prod 𝒟₀).IsSubuniverse W₁ := fun s ps hps =>
    hR₁sub s (fun i => ((ps i).1.1.1, (ps i).2.1.2)) hps
  have hW₂sub : (𝒟₀.prod 𝒟₀).IsSubuniverse W₂ := fun s ps hps =>
    hR₂sub s (fun i => ((ps i).1.1.1, (ps i).2.1.2)) hps
  have hW₁refl : ∀ u : D₀, (u, u) ∈ W₁ := fun u => (hD₀le u.2).1
  have hW₂refl : ∀ u : D₀, (u, u) ∈ W₂ := fun u => (hD₀le u.2).2
  have hφ_on_D₀ : ∀ u : D₀, φ.toFun (Quotient.mk θ₁.toSetoid u.1.1) =
      Quotient.mk θ₂.toSetoid u.1.2 := fun u =>
    (hφiff _ _).mp ⟨u.1.1, u.1.2, hD₀le u.2, rfl, rfl⟩
  have hW₁full : ∀ qa qb : Quotient Θ.toSetoid, ∃ u v : D₀, (u, v) ∈ W₁ ∧
      Quotient.mk Θ.toSetoid u = qa ∧ Quotient.mk Θ.toSetoid v = qb := by
    intro qa qb
    obtain ⟨u₀, rfl⟩ := Quotient.exists_rep qa; obtain ⟨v₀, rfl⟩ := Quotient.exists_rep qb
    obtain ⟨x, y, hxy, hx, hy⟩ := hR₁full (Quotient.mk θ₁.toSetoid u₀.1.1)
      (φ.toFun (Quotient.mk θ₁.toSetoid v₀.1.1))
    obtain ⟨y', hy'⟩ := hD₀subd.1 x; obtain ⟨x', hx'⟩ := hD₀subd.2 y
    refine ⟨⟨(x, y'), hy'⟩, ⟨(x', y), hx'⟩, hxy,
      Quotient.sound (show Θ.rel ⟨(x, y'), hy'⟩ u₀ from Quotient.exact hx), ?_⟩
    apply Quotient.sound
    change θ₁.rel x' v₀.1.1
    exact Quotient.exact (hφinj ((hφ_on_D₀ ⟨(x', y), hx'⟩).trans hy))
  have hW₂full : ∀ qa qb : Quotient Θ.toSetoid, ∃ u v : D₀, (u, v) ∈ W₂ ∧
      Quotient.mk Θ.toSetoid u = qa ∧ Quotient.mk Θ.toSetoid v = qb := by
    intro qa qb
    obtain ⟨u₀, rfl⟩ := Quotient.exists_rep qa; obtain ⟨v₀, rfl⟩ := Quotient.exists_rep qb
    obtain ⟨x, y, hxy, hx, hy⟩ := hR₂full (Quotient.mk θ₁.toSetoid u₀.1.1)
      (φ.toFun (Quotient.mk θ₁.toSetoid v₀.1.1))
    obtain ⟨y', hy'⟩ := hD₀subd.1 x; obtain ⟨x', hx'⟩ := hD₀subd.2 y
    refine ⟨⟨(x, y'), hy'⟩, ⟨(x', y), hx'⟩, hxy,
      Quotient.sound (show Θ.rel ⟨(x, y'), hy'⟩ u₀ from Quotient.exact hx), ?_⟩
    apply Quotient.sound
    change θ₁.rel x' v₀.1.1
    exact Quotient.exact (hφinj ((hφ_on_D₀ ⟨(x', y), hx'⟩).trans hy))
  obtain ⟨u, v, huv1, huv2, huvnΘ⟩ := refl_inter_not_le_max_cong hD₀id hD₀A hD₀3 hΘmax
    hW₁sub hW₂sub hW₁refl hW₂refl hW₁full hW₂full
  have hφeq : φ.toFun (Quotient.mk θ₁.toSetoid u.1.1) = Quotient.mk θ₂.toSetoid v.1.2 :=
    (hφiff _ _).mp ⟨u.1.1, v.1.2, ⟨huv1, huv2⟩, rfl, rfl⟩
  rw [← hφ_on_D₀ v] at hφeq
  exact huvnΘ (Quotient.exact (hφinj hφeq))

/-! ### Theorem 6.1 `(i) → (iii)`: Existence of `n`-ary WNU Operations for All `n ≥ 3` -/

/-- Every nonempty `S_n`-invariant subpower `S ≤ ℬ^n` (`n ≥ 3`) of a finite idempotent `a`-free
algebra `ℬ` contains a constant tuple `(c, ..., c)`. -/
theorem exists_const_mem_of_symm_isAFree {σ : AlgSignature.{u}} {n : ℕ} (hn : 3 ≤ n) :
    ∀ k : ℕ, ∀ {B : Type v} [Finite B] {ℬ : FinAlg σ B},
      Nat.card B ≤ k → ℬ.IsIdempotent → ℬ.IsAFree →
      ∀ {S : Set (Fin n → B)}, (ℬ.pow (Fin n)).IsSubuniverse S → S.Nonempty →
      (∀ (π : Equiv.Perm (Fin n)) (x : Fin n → B), x ∈ S → (x ∘ π) ∈ S) →
      ∃ c : B, (fun _ : Fin n => c) ∈ S := by
  classical
  intro k
  induction k with
  | zero =>
    intro B _ ℬ hle _ _ S _ ⟨x, _⟩ _
    have : Fintype B := Fintype.ofFinite B
    have hpos : 0 < Nat.card B := by
      rw [Nat.card_eq_fintype_card]; exact Fintype.card_pos_iff.mpr ⟨x ⟨0, by omega⟩⟩
    omega
  | succ k ih =>
    intro B _ ℬ hle hBid hBA S hSsub hSne hSsym
    have : Fintype B := Fintype.ofFinite B
    by_cases hsubB : Subsingleton B
    · obtain ⟨x, hx⟩ := hSne
      exact ⟨x ⟨0, by omega⟩, by convert hx⟩
    · have hntB : Nontrivial B := not_subsingleton_iff_nontrivial.mp hsubB
      let P : Set B := {b | ∃ x ∈ S, x ⟨0, by omega⟩ = b}
      have hPsub : ℬ.IsSubuniverse P := fun s bs hbs => by
        choose xs hxs hx0 using hbs
        refine ⟨(ℬ.pow (Fin n)).interp s xs, hSsub s xs hxs, ?_⟩
        change ℬ.interp s (fun r => xs r ⟨0, by omega⟩) = ℬ.interp s bs
        congr 1; funext r; exact hx0 r
      have hPin : ∀ x ∈ S, ∀ i : Fin n, x i ∈ P := fun x hx i =>
        ⟨x ∘ Equiv.swap ⟨0, by omega⟩ i, hSsym _ x hx, by simp⟩
      by_cases hPuniv : P ≠ Set.univ
      · have hcardP : Nat.card P ≤ k := by
          have : Fintype P := Fintype.ofFinite P
          rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
          have hne_u : Finset.univ.filter (· ∈ P) ≠ Finset.univ := fun h => hPuniv (by
            ext z; simpa using Finset.ext_iff.mp h z)
          have hlt := Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hne_u)
          rw [Finset.card_univ, ← Nat.card_eq_fintype_card] at hlt; omega
        let SP : Set (Fin n → P) := {y | (fun i => (y i).1) ∈ S}
        have hSPsub : ((ℬ.restrict P hPsub).pow (Fin n)).IsSubuniverse SP := fun s ys hys =>
          hSsub s (fun r i => (ys r i).1) hys
        obtain ⟨x₀, hx₀⟩ := hSne
        have hSPne : SP.Nonempty := ⟨fun i => ⟨x₀ i, hPin x₀ hx₀ i⟩, hx₀⟩
        obtain ⟨c, hc⟩ :=
          ih hcardP (fun s x => Subtype.ext (hBid s x.1)) (isAFree_restrict hPsub hBA)
          hSPsub hSPne (fun π y hy => hSsym π (fun i => (y i).1) hy)
        exact ⟨c.1, hc⟩
      · push Not at hPuniv
        have hSsubd : IsSubdirect S := fun i b => by
          obtain ⟨x, hx, hx0⟩ := (Set.ext_iff.mp hPuniv b).mpr trivial
          exact ⟨x ∘ Equiv.swap ⟨0, by omega⟩ i, hSsym _ x hx, by simp [hx0]⟩
        by_cases hsimp : ℬ.IsSimple
        · by_cases h3 : ℬ.IsAbs3Free
          · have hBT : ℬ.IsTaylor := isTaylor_of_isAFree hBid hBA
            let R : Set (B × B) := {p | ∃ x ∈ S, x ⟨0, by omega⟩ = p.1 ∧ x ⟨1, by omega⟩ = p.2}
            have hRsub : (ℬ.prod ℬ).IsSubuniverse R := fun s ps hps => by
              choose xs hxs h0 h1 using hps
              exact ⟨(ℬ.pow (Fin n)).interp s xs, hSsub s xs hxs,
                by change ℬ.interp s (fun r => xs r ⟨0, by omega⟩) =
                  _; congr 1; funext r; exact h0 r,
                by change ℬ.interp s (fun r => xs r ⟨1, by omega⟩) =
                  _; congr 1; funext r; exact h1 r⟩
            have hRsubd : IsSubdirect₂ R :=
              ⟨fun a => by
                obtain ⟨x, hx, h0⟩ :=
                  hSsubd ⟨0, by omega⟩ a; exact ⟨x ⟨1, by omega⟩, x, hx, h0, rfl⟩,
               fun b => by
                obtain ⟨x, hx, h1⟩ :=
                  hSsubd ⟨1, by omega⟩ b; exact ⟨x ⟨0, by omega⟩, x, hx, rfl, h1⟩⟩
            have hRpair : ∀ (i j : Fin n), i ≠ j → ∀ a b : B,
                (a, b) ∈ R ↔ ∃ x ∈ S, x i = a ∧ x j = b := by
              intro i j hij a b
              let i0 : Fin n := ⟨0, by omega⟩; let i1 : Fin n := ⟨1, by omega⟩
              have h01 : i0 ≠ i1 := by
                intro h; have := congrArg Fin.val h; dsimp [i0, i1] at this; omega
              let π₁ := Equiv.swap i0 i; let j' := π₁.symm j
              have hj'ne : j' ≠ i0 := fun h => hij (by
                have := congrArg π₁ h; simp [j', π₁] at this; exact this.symm)
              let π : Equiv.Perm (Fin n) := (Equiv.swap i1 j').trans π₁
              have hπ0 : π i0 = i := by
                dsimp [π]; rw [Equiv.swap_apply_of_ne_of_ne h01 hj'ne.symm]; simp [π₁]
              have hπ1 : π i1 = j := by dsimp [π]; rw [Equiv.swap_apply_left]; simp [j']
              constructor
              · rintro ⟨x, hx, h0, h1⟩
                refine ⟨x ∘ π.symm, hSsym π.symm x hx, ?_, ?_⟩
                · change x (π.symm i) = a; rw [← hπ0, Equiv.symm_apply_apply]; exact h0
                · change x (π.symm j) = b; rw [← hπ1, Equiv.symm_apply_apply]; exact h1
              · rintro ⟨x, hx, hi, hj⟩
                refine ⟨x ∘ π, hSsym π x hx, ?_, ?_⟩
                · change x (π i0) = a; rw [hπ0, hi]
                · change x (π i1) = b; rw [hπ1, hj]
            by_cases hRuniv : R = Set.univ
            · obtain ⟨p, hp1, tc, htc_clo, htc_cyc⟩ := (thm_cyclic hBid).1.mp hBT
              obtain ⟨τ, hτ⟩ := SynTerm.of_termOp (FinAlg.mem_clone_iff.mp htc_clo)
              have hcycB : IsCyclic (τ.eval ℬ) := hτ.symm ▸ htc_cyc
              have hBpc : ℬ.IsPolynomiallyComplete := by
                have hbotmax : (FinAlg.Congruence.bot ℬ).IsMaximal :=
                  ⟨fun htop => by
                    obtain ⟨a, b, hab⟩ := hntB
                    have h : (FinAlg.Congruence.bot ℬ).rel a b := by rw [htop]; trivial
                    exact hab h,
                   fun η hlt => (hsimp.2 η).resolve_left (ne_of_gt hlt)⟩
                have hpc := isPolynomiallyComplete_quotient_of_isMaximal hBid hBA h3 hbotmax
                let e : Quotient (FinAlg.Congruence.bot ℬ).toSetoid ≃ B :=
                  { toFun := Quotient.lift id (fun _ _ h => h)
                    invFun := Quotient.mk _
                    left_inv := fun q => by induction q using Quotient.ind with | _ x => rfl
                    right_inv := fun _ => rfl }
                refine isPolynomiallyComplete_of_iso { toEquiv := e, map_interp :=
                  fun s qs => ?_ } hpc
                choose xs hxs using fun i => Quotient.exists_rep (qs i)
                rw [show qs = fun i => Quotient.mk _ (xs i) from funext fun i => (hxs i).symm,
                  FinAlg.quotient_interp_mk]; rfl
              let S' : Set (B × (Fin (n - 1) → B)) :=
                {z | (fun i : Fin n => if h : i.1 = 0 then z.1 else z.2 ⟨i.1 - 1, by omega⟩) ∈ S}
              have hS'sub : (ℬ.prod (FinAlg.pi fun _ : Fin (n - 1) => ℬ)).IsSubuniverse S' := by
                intro s zs hzs
                have hm := hSsub s (fun r i =>
                  if h : i.1 = 0 then (zs r).1 else (zs r).2 ⟨i.1 - 1, by omega⟩) hzs
                change _ ∈ S
                convert hm using 1; funext i
                by_cases h0 : i.1 = 0 <;>
                  simp [h0, FinAlg.pi_interp_apply, FinAlg.prod_interp_fst, FinAlg.prod_interp_snd,
                    FinAlg.pow_interp_apply]
              have hS'univ : S' = Set.univ :=
                subdirect_prod_pc_full hBid h3 hp1 τ (n - 1) (fun _ => hBid) (fun _ => hBpc)
                  (fun _ => hsimp) (fun _ => h3) (fun _ => hcycB) hS'sub
                  (fun b => by
                    obtain ⟨x, hx, hx0⟩ := hSsubd ⟨0, by omega⟩ b
                    refine ⟨(b, fun j => x ⟨j.1 + 1, by omega⟩), ?_, rfl⟩
                    change _ ∈ S
                    convert hx using 1; funext i
                    by_cases h0 : i.1 = 0
                    · simp only [h0, ↓reduceDIte, ← hx0]; congr 1; exact Fin.ext h0.symm
                    · simp only [h0, ↓reduceDIte]; congr 1
                      exact Fin.ext (show i.1 - 1 + 1 = i.1 by omega))
                  (fun j d q => by
                    have hne : (⟨0, by omega⟩ : Fin n) ≠ ⟨j.1 + 1, by omega⟩ := by
                      intro h; have := congrArg Fin.val h; dsimp at this; omega
                    obtain ⟨x, hx, h0, hj⟩ :=
                      (hRpair _ _ hne d q).mp ((Set.ext_iff.mp hRuniv (d, q)).mpr trivial)
                    refine ⟨(d, fun k => x ⟨k.1 + 1, by omega⟩), ?_, rfl, hj⟩
                    change _ ∈ S
                    convert hx using 1; funext i
                    by_cases h0' : i.1 = 0
                    · simp only [h0', ↓reduceDIte, ← h0]; congr 1; exact Fin.ext h0'.symm
                    · simp only [h0', ↓reduceDIte]; congr 1
                      exact Fin.ext (show i.1 - 1 + 1 = i.1 by omega))
                  (fun j₁ j₂ hjne q₁ q₂ => by
                    have hne : (⟨j₁.1 + 1, by omega⟩ : Fin n) ≠ ⟨j₂.1 + 1, by omega⟩ := by
                      intro h; apply hjne
                      exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
                    obtain ⟨x, hx, h1, h2⟩ :=
                      (hRpair _ _ hne q₁ q₂).mp ((Set.ext_iff.mp hRuniv (q₁, q₂)).mpr trivial)
                    refine ⟨(x ⟨0, by omega⟩, fun k => x ⟨k.1 + 1, by omega⟩), ?_, h1, h2⟩
                    change _ ∈ S
                    convert hx using 1; funext i
                    by_cases h0' : i.1 = 0
                    · simp only [h0', ↓reduceDIte]; congr 1; exact Fin.ext h0'.symm
                    · simp only [h0', ↓reduceDIte]; congr 1
                      exact Fin.ext (show i.1 - 1 + 1 = i.1 by omega))
              obtain ⟨b₀, _, _⟩ := hntB
              have hmem : (b₀, fun _ : Fin (n - 1) => b₀) ∈ S' :=
                (Set.ext_iff.mp hS'univ _).mpr trivial
              refine ⟨b₀, ?_⟩
              change _ ∈ S at hmem
              convert hmem using 1; funext i; split_ifs <;> rfl
            · obtain ⟨φ, _, hφiff⟩ := exists_hom_of_proper_subdirect_simple hBid hBid hBT h3 h3
                hsimp hRsub hRsubd hRuniv
              obtain ⟨x, hx⟩ := hSne
              have hne12 : (⟨1, by omega⟩ : Fin n) ≠ ⟨2, by omega⟩ := by
                intro h; have := congrArg Fin.val h; dsimp at this; omega
              have hne02 : (⟨0, by omega⟩ : Fin n) ≠ ⟨2, by omega⟩ := by
                intro h; have := congrArg Fin.val h; dsimp at this; omega
              have hne20 : (⟨2, by omega⟩ : Fin n) ≠ ⟨0, by omega⟩ := hne02.symm
              have h01 : φ.toFun (x ⟨0, by omega⟩) = x ⟨1, by omega⟩ :=
                (hφiff _ _).mp ⟨x, hx, rfl, rfl⟩
              have h12 : φ.toFun (x ⟨1, by omega⟩) = x ⟨2, by omega⟩ :=
                (hφiff _ _).mp ((hRpair _ _ hne12 _ _).mpr ⟨x, hx, rfl, rfl⟩)
              have h02 : φ.toFun (x ⟨0, by omega⟩) = x ⟨2, by omega⟩ :=
                (hφiff _ _).mp ((hRpair _ _ hne02 _ _).mpr ⟨x, hx, rfl, rfl⟩)
              have h20 : φ.toFun (x ⟨2, by omega⟩) = x ⟨0, by omega⟩ :=
                (hφiff _ _).mp ((hRpair _ _ hne20 _ _).mpr ⟨x, hx, rfl, rfl⟩)
              have hfix : φ.toFun (x ⟨0, by omega⟩) = x ⟨0, by omega⟩ := by
                have h12' : x ⟨1, by omega⟩ = x ⟨2, by omega⟩ := h01.symm.trans h02
                rw [h12'] at h12
                exact h02.trans (h12.symm.trans h20)
              refine ⟨x ⟨0, by omega⟩, ?_⟩
              convert hx using 1; funext i
              by_cases hi : i = ⟨0, by omega⟩
              · rw [hi]
              · have h0i : φ.toFun (x ⟨0, by omega⟩) = x i :=
                  (hφiff _ _).mp ((hRpair ⟨0, by omega⟩ i (Ne.symm hi) _ _).mpr ⟨x, hx, rfl, rfl⟩)
                exact hfix.symm.trans h0i
          · have h3' : ∃ C : Set B, IsNontrivial C ∧ ℬ.Absorbs 3 C := by
              by_contra hall; push Not at hall; exact h3 hall
            obtain ⟨C, ⟨⟨c₀, hc₀⟩, hCprop⟩, hCsub, t, ht_clo, ht_abs⟩ := h3'
            let R : Set (B × B) := {p | ∃ x ∈ S, x ⟨0, by omega⟩ = p.1 ∧ x ⟨1, by omega⟩ = p.2}
            have hRsub : (ℬ.prod ℬ).IsSubuniverse R := fun s ps hps => by
              choose xs hxs h0 h1 using hps
              exact ⟨(ℬ.pow (Fin n)).interp s xs, hSsub s xs hxs,
                by change ℬ.interp s (fun r => xs r ⟨0, by omega⟩) =
                  _; congr 1; funext r; exact h0 r,
                by change ℬ.interp s (fun r => xs r ⟨1, by omega⟩) =
                  _; congr 1; funext r; exact h1 r⟩
            have hRpair : ∀ (i j : Fin n), i ≠ j → ∀ a b : B,
                (a, b) ∈ R ↔ ∃ x ∈ S, x i = a ∧ x j = b := by
              intro i j hij a b
              let i0 : Fin n := ⟨0, by omega⟩; let i1 : Fin n := ⟨1, by omega⟩
              have h01 : i0 ≠ i1 := by
                intro h; have := congrArg Fin.val h; dsimp [i0, i1] at this; omega
              let π₁ := Equiv.swap i0 i; let j' := π₁.symm j
              have hj'ne : j' ≠ i0 := fun h => hij (by
                have := congrArg π₁ h; simp [j', π₁] at this; exact this.symm)
              let π : Equiv.Perm (Fin n) := (Equiv.swap i1 j').trans π₁
              have hπ0 : π i0 = i := by
                dsimp [π]; rw [Equiv.swap_apply_of_ne_of_ne h01 hj'ne.symm]; simp [π₁]
              have hπ1 : π i1 = j := by dsimp [π]; rw [Equiv.swap_apply_left]; simp [j']
              constructor
              · rintro ⟨x, hx, h0, h1⟩
                refine ⟨x ∘ π.symm, hSsym π.symm x hx, ?_, ?_⟩
                · change x (π.symm i) = a; rw [← hπ0, Equiv.symm_apply_apply]; exact h0
                · change x (π.symm j) = b; rw [← hπ1, Equiv.symm_apply_apply]; exact h1
              · rintro ⟨x, hx, hi, hj⟩
                refine ⟨x ∘ π, hSsym π x hx, ?_, ?_⟩
                · change x (π i0) = a; rw [hπ0, hi]
                · change x (π i1) = b; rw [hπ1, hj]
            let C2 : Set B := setImage C R
            have hC2sub : ℬ.IsSubuniverse C2 := isSubuniverse_setImage hCsub hRsub
            obtain ⟨τt, hτt⟩ := SynTerm.of_termOp (FinAlg.mem_clone_iff.mp ht_clo)
            have hC2abs : ℬ.AbsorbsBy C2 t := by
              refine ⟨ht_clo, fun xs hxs => ?_⟩
              have hex : ∀ i : Fin 3, ∃ a : B, (a, xs i) ∈ R ∧ (xs i ∈ C2 → a ∈ C) := fun i => by
                by_cases hi : xs i ∈ C2
                · obtain ⟨a, haC, haR⟩ := hi; exact ⟨a, haR, fun _ => haC⟩
                · obtain ⟨x, hxS, hx1⟩ := hSsubd ⟨1, by omega⟩ (xs i)
                  exact ⟨x ⟨0, by omega⟩, ⟨x, hxS, rfl, hx1⟩, fun h => (hi h).elim⟩
              choose as hasR hasC using hex
              have hmemR : (t as, t xs) ∈ R := by
                have hm := hRsub.termOp (τt.eval_termOp (ℬ.prod ℬ) (by decide)) hasR
                rw [τt.eval_prod, hτt] at hm; exact hm
              exact ⟨t as, ht_abs as fun i j hij => (hxs i j hij).imp (hasC i) (hasC j), hmemR⟩
            have hex_pair : ∃ (D : Set B), ℬ.IsSubuniverse D ∧ D ≠ Set.univ ∧
                ℬ.AbsorbsBy D t ∧ ∃ x ∈ S, x ⟨0, by omega⟩ ∈ D ∧ x ⟨1, by omega⟩ ∈ D := by
              by_cases hC2univ : C2 = Set.univ
              · obtain ⟨a, haC, haR⟩ := (Set.ext_iff.mp hC2univ c₀).mpr trivial
                obtain ⟨x, hxS, hx0, hx1⟩ := haR
                exact ⟨C, hCsub, hCprop, ⟨ht_clo, ht_abs⟩, x, hxS, hx0.symm ▸ haC, hx1.symm ▸ hc₀⟩
              · obtain ⟨x, hxS, hx0⟩ := hSsubd ⟨0, by omega⟩ c₀
                have hne02 : (⟨0, by omega⟩ : Fin n) ≠ ⟨2, by omega⟩ := by
                  intro h; have := congrArg Fin.val h; dsimp at this; omega
                have hne10 : (⟨1, by omega⟩ : Fin n) ≠ ⟨0, by omega⟩ := by
                  intro h; have := congrArg Fin.val h; dsimp at this; omega
                have hne12 : (⟨1, by omega⟩ : Fin n) ≠ ⟨2, by omega⟩ := by
                  intro h; have := congrArg Fin.val h; dsimp at this; omega
                have hx1 : x ⟨1, by omega⟩ ∈ C2 := ⟨c₀, hc₀, x, hxS, hx0, rfl⟩
                have hx2 : x ⟨2, by omega⟩ ∈ C2 :=
                  ⟨c₀, hc₀, (hRpair _ _ hne02 _ _).mpr ⟨x, hxS, hx0, rfl⟩⟩
                let π := Equiv.swap (⟨0, by omega⟩ : Fin n) ⟨2, by omega⟩
                refine ⟨C2, hC2sub, hC2univ, hC2abs, x ∘ π, hSsym π x hxS, ?_, ?_⟩
                · change x (π ⟨0, by omega⟩) ∈ C2; simp [π, hx2]
                · change x (π ⟨1, by omega⟩) ∈ C2
                  rw [Equiv.swap_apply_of_ne_of_ne hne10 hne12]; exact hx1
            obtain ⟨D, hDsub, hDprop, ⟨_, htD_abs⟩, x2, hx2S, hx20, hx21⟩ := hex_pair
            have hpair_or : ∀ {a b c : B},
                (a ∈ D ∧ b ∈ D) ∨ (a ∈ D ∧ c ∈ D) ∨ (b ∈ D ∧ c ∈ D) →
                ∀ r₁ r₂ : Fin 3, r₁ ≠ r₂ → ![a, b, c] r₁ ∈ D ∨ ![a, b, c] r₂ ∈ D := by
              intro a b c h r₁ r₂ hr
              rcases h with ⟨ha, hb⟩ | ⟨ha, hc⟩ | ⟨hb, hc⟩
              · fin_cases r₁ <;> fin_cases r₂
                all_goals first | exact (hr rfl).elim | simp [ha, hb]
              · fin_cases r₁ <;> fin_cases r₂
                all_goals first | exact (hr rfl).elim | simp [ha, hc]
              · fin_cases r₁ <;> fin_cases r₂
                all_goals first | exact (hr rfl).elim | simp [hb, hc]
            have hboost : ∀ m : ℕ, 2 ≤ m → m ≤ n →
                ∃ x ∈ S, ∀ i : Fin n, i.1 < m → x i ∈ D := by
              intro m hm2 hmn
              induction m with
              | zero => omega
              | succ m ihm =>
                by_cases hm2' : m < 2
                · refine ⟨x2, hx2S, fun i hi => ?_⟩
                  have hlt : i.1 < 2 := by omega
                  rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h0 | h1
                  · have hi0 : i = ⟨0, by omega⟩ := Fin.ext (show i.1 = 0 by omega)
                    rw [hi0]; exact hx20
                  · have hi1 : i = ⟨1, by omega⟩ := Fin.ext h1
                    rw [hi1]; exact hx21
                · obtain ⟨x, hxS, hxD⟩ := ihm (by omega) (by omega)
                  let im : Fin n := ⟨m, by omega⟩
                  let i0 : Fin n := ⟨0, by omega⟩
                  let i1 : Fin n := ⟨1, by omega⟩
                  let y := x ∘ Equiv.swap i0 im
                  let z := x ∘ Equiv.swap i1 im
                  have hyS : y ∈ S := hSsym _ x hxS
                  have hzS : z ∈ S := hSsym _ x hxS
                  let w : Fin n → B := fun i => t ![x i, y i, z i]
                  have hwS : w ∈ S := by
                    have hm := hSsub.termOp
                      (FinAlg.termOp_pow_of_termOp (Fin n) (FinAlg.mem_clone_iff.mp ht_clo))
                      (x := ![x, y, z]) (fun r => by fin_cases r; exacts [hxS, hyS, hzS])
                    convert hm using 1; funext i; dsimp only [w]; congr 1
                    funext r; fin_cases r <;> rfl
                  refine ⟨w, hwS, fun i hi => ?_⟩
                  refine htD_abs ![x i, y i, z i] (hpair_or ?_)
                  by_cases hi0 : i.1 = 0
                  · have hx_in : x i ∈ D := hxD i (by omega)
                    have hz_in : z i ∈ D := by
                      have hne1 : i ≠ i1 := fun h => by
                        have := congrArg Fin.val h; dsimp [i1] at this; omega
                      have hnem : i ≠ im := fun h => by
                        have := congrArg Fin.val h; dsimp [im] at this; omega
                      change x (Equiv.swap i1 im i) ∈ D
                      rw [Equiv.swap_apply_of_ne_of_ne hne1 hnem]; exact hx_in
                    exact Or.inr (Or.inl ⟨hx_in, hz_in⟩)
                  · by_cases hi1 : i.1 = 1
                    · have hx_in : x i ∈ D := hxD i (by omega)
                      have hy_in : y i ∈ D := by
                        have hne0 : i ≠ i0 := fun h => by
                          have := congrArg Fin.val h; dsimp [i0] at this; omega
                        have hnem : i ≠ im := fun h => by
                          have := congrArg Fin.val h; dsimp [im] at this; omega
                        change x (Equiv.swap i0 im i) ∈ D
                        rw [Equiv.swap_apply_of_ne_of_ne hne0 hnem]; exact hx_in
                      exact Or.inl ⟨hx_in, hy_in⟩
                    · by_cases him : i.1 = m
                      · have hieq : i = im := Fin.ext him
                        have hy_in : y i ∈ D := by
                          change x (Equiv.swap i0 im i) ∈ D
                          rw [hieq, Equiv.swap_apply_right]
                          exact hxD i0 (show i0.1 < m by dsimp [i0]; omega)
                        have hz_in : z i ∈ D := by
                          change x (Equiv.swap i1 im i) ∈ D
                          rw [hieq, Equiv.swap_apply_right]
                          exact hxD i1 (show i1.1 < m by dsimp [i1]; omega)
                        exact Or.inr (Or.inr ⟨hy_in, hz_in⟩)
                      · have hne0 : i ≠ i0 := fun h => hi0 (congrArg Fin.val h)
                        have hnem : i ≠ im := fun h => him (congrArg Fin.val h)
                        have hx_in : x i ∈ D := hxD i (by omega)
                        have hy_in : y i ∈ D := by
                          change x (Equiv.swap i0 im i) ∈ D
                          rw [Equiv.swap_apply_of_ne_of_ne hne0 hnem]; exact hx_in
                        exact Or.inl ⟨hx_in, hy_in⟩
            obtain ⟨xD, hxDS, hxDD⟩ := hboost n (by omega) le_rfl
            have hcardD : Nat.card D ≤ k := by
              have : Fintype D := Fintype.ofFinite D
              rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
              have hne_u : Finset.univ.filter (· ∈ D) ≠ Finset.univ := fun h => hDprop (by
                ext z; simpa using Finset.ext_iff.mp h z)
              have hlt := Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hne_u)
              rw [Finset.card_univ, ← Nat.card_eq_fintype_card] at hlt; omega
            let SD : Set (Fin n → D) := {y | (fun i => (y i).1) ∈ S}
            have hSDsub : ((ℬ.restrict D hDsub).pow (Fin n)).IsSubuniverse SD := fun s ys hys =>
              hSsub s (fun r i => (ys r i).1) hys
            have hSDne : SD.Nonempty := ⟨fun i => ⟨xD i, hxDD i i.2⟩, hxDS⟩
            obtain ⟨c, hc⟩ := ih hcardD (fun s x => Subtype.ext (hBid s x.1))
              (isAFree_restrict hDsub hBA) hSDsub hSDne
              (fun π y hy => hSsym π (fun i => (y i).1) hy)
            exact ⟨c.1, hc⟩
        · have hsimp' : ∃ θ : ℬ.Congruence,
              θ ≠ FinAlg.Congruence.bot ℬ ∧ θ ≠ FinAlg.Congruence.top ℬ := by
            by_contra hall; push Not at hall
            exact hsimp ⟨hntB, fun θ => Classical.or_iff_not_imp_left.mpr (hall θ)⟩
          obtain ⟨θ, hθbot, hθtop⟩ := hsimp'
          have hcardQ : Nat.card (Quotient θ.toSetoid) ≤ k := by
            have hex_pair : ∃ a b : B, a ≠ b ∧ θ.rel a b := by
              by_contra hall; push Not at hall
              apply hθbot
              exact FinAlg.Congruence.ext (funext₂ fun a b => propext
                ⟨fun h => by by_contra hne; exact hall a b hne h, fun h => h ▸ θ.iseqv.refl b⟩)
            obtain ⟨a, b, hab, hrel⟩ := hex_pair
            have : Fintype (Quotient θ.toSetoid) := Fintype.ofFinite _
            have hlt : Fintype.card (Quotient θ.toSetoid) < Fintype.card B := by
              have hnotinj : ¬ Function.Injective (Quotient.mk θ.toSetoid) := fun hinj =>
                hab (hinj (Quotient.sound hrel))
              have hle' := Fintype.card_le_of_surjective (Quotient.mk θ.toSetoid)
                Quotient.mk_surjective
              rcases lt_or_eq_of_le hle' with hlt' | heq'
              · exact hlt'
              · exfalso; exact hnotinj ((Fintype.bijective_iff_surjective_and_card _).mpr
                  ⟨Quotient.mk_surjective, heq'.symm⟩).1
            rw [Nat.card_eq_fintype_card]; rw [Nat.card_eq_fintype_card] at hle; omega
          let SQ : Set (Fin n → Quotient θ.toSetoid) :=
            {q | ∃ x ∈ S, ∀ i, Quotient.mk θ.toSetoid (x i) = q i}
          have hSQsub : ((ℬ.quotient θ).pow (Fin n)).IsSubuniverse SQ := fun s qs hqs => by
            choose xs hxs hxmk using hqs
            refine ⟨(ℬ.pow (Fin n)).interp s xs, hSsub s xs hxs, fun i => ?_⟩
            change Quotient.mk θ.toSetoid (ℬ.interp s (fun r => xs r i)) =
              (ℬ.quotient θ).interp s (fun r => qs r i)
            rw [← FinAlg.quotient_interp_mk]; congr 1; funext r; exact hxmk r i
          obtain ⟨x₀, hx₀⟩ := hSne
          have hSQne : SQ.Nonempty :=
            ⟨fun i => Quotient.mk θ.toSetoid (x₀ i), x₀, hx₀, fun _ => rfl⟩
          have hSQsym : ∀ (π : Equiv.Perm (Fin n)) (q : Fin n → Quotient θ.toSetoid),
              q ∈ SQ → (q ∘ π) ∈ SQ := fun π q ⟨x, hx, hmk⟩ =>
            ⟨x ∘ π, hSsym π x hx, fun i => hmk (π i)⟩
          obtain ⟨q₀, hq₀⟩ := ih hcardQ (ℬ.quotient_idempotent hBid θ) (isAFree_quotient θ hBA)
            hSQsub hSQne hSQsym
          obtain ⟨x₁, hx₁S, hx₁q⟩ := hq₀
          obtain ⟨c₀, rfl⟩ := Quotient.exists_rep q₀
          let E : Set B := θ.block c₀
          have hEsub : ℬ.IsSubuniverse E := θ.block_isSubuniverse hBid c₀
          have hEprop : E ≠ Set.univ := fun hall => hθtop (FinAlg.Congruence.ext (funext₂ fun u v =>
            propext (by
              have hu : u ∈ E := (Set.ext_iff.mp hall u).mpr trivial
              have hv : v ∈ E := (Set.ext_iff.mp hall v).mpr trivial
              exact ⟨fun _ => trivial, fun _ => θ.iseqv.trans (θ.iseqv.symm hu) hv⟩)))
          have hcardE : Nat.card E ≤ k := by
            have : Fintype E := Fintype.ofFinite E
            rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
            have hne_u : Finset.univ.filter (· ∈ E) ≠ Finset.univ := fun h => hEprop (by
              ext z; simpa using Finset.ext_iff.mp h z)
            have hlt := Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hne_u)
            rw [Finset.card_univ, ← Nat.card_eq_fintype_card] at hlt; omega
          let SE : Set (Fin n → E) := {y | (fun i => (y i).1) ∈ S}
          have hSEsub : ((ℬ.restrict E hEsub).pow (Fin n)).IsSubuniverse SE := fun s ys hys =>
            hSsub s (fun r i => (ys r i).1) hys
          have hSEne : SE.Nonempty :=
            ⟨fun i => ⟨x₁ i, θ.iseqv.symm (Quotient.exact (hx₁q i))⟩, hx₁S⟩
          obtain ⟨c, hc⟩ := ih hcardE (fun s x => Subtype.ext (hBid s x.1))
            (isAFree_restrict hEsub hBA) hSEsub hSEne (fun π y hy => hSsym π (fun i => (y i).1) hy)
          exact ⟨c.1, hc⟩

/-- Theorem 6.1 `(i) → (iii)`: every finite idempotent `a`-free algebra has a WNU term operation of
every arity `n ≥ 3`. -/
theorem exists_wnu_of_isAFree {σ : AlgSignature.{u}} {A : Type v} [Finite A]
    {𝒜 : FinAlg σ A} (hid : 𝒜.IsIdempotent) (hA : 𝒜.IsAFree) {n : ℕ} (hn : 3 ≤ n) :
    ∃ w : (Fin n → A) → A, w ∈ 𝒜.clone.ops n ∧ IsWNU w := by
  classical
  let B := A × A → A
  let ℬ := 𝒜.pow (A × A)
  have hBid : ℬ.IsIdempotent := fun s f => funext fun p => hid s (f p)
  have hBA : ℬ.IsAFree := isAFree_pow hid hA
  let g : Fin n → Fin n → B := fun i j p => if i = j then p.2 else p.1
  let S : Set (Fin n → B) := (ℬ.pow (Fin n)).Sg (Set.range g)
  have hSsub : (ℬ.pow (Fin n)).IsSubuniverse S := (ℬ.pow (Fin n)).sg_isSubuniverse _
  have hSne : S.Nonempty := ⟨g ⟨0, by omega⟩, (ℬ.pow (Fin n)).subset_sg _ ⟨⟨0, by omega⟩, rfl⟩⟩
  have hSsym : ∀ (π : Equiv.Perm (Fin n)) (x : Fin n → B), x ∈ S → (x ∘ π) ∈ S := by
    intro π x hx
    let Sπ : Set (Fin n → B) := {y | (y ∘ π) ∈ S}
    have hSπsub : (ℬ.pow (Fin n)).IsSubuniverse Sπ := fun s ys hys =>
      hSsub s (fun r => ys r ∘ π) hys
    have hrange : Set.range g ⊆ Sπ := by
      rintro _ ⟨i, rfl⟩
      have hge : g i ∘ π = g (π.symm i) := by
        funext j p; dsimp [g]
        by_cases h : i = π j
        · simp [h]
        · have h' : π.symm i ≠ j := fun h' => h (by rw [← h', Equiv.apply_symm_apply])
          simp [h, h']
      change g i ∘ π ∈ S
      rw [hge]; exact (ℬ.pow (Fin n)).subset_sg _ ⟨π.symm i, rfl⟩
    exact (ℬ.pow (Fin n)).sg_min hSπsub hrange hx
  obtain ⟨c, hc⟩ :=
    exists_const_mem_of_symm_isAFree hn (Nat.card B) le_rfl hBid hBA hSsub hSne hSsym
  rw [(ℬ.pow (Fin n)).mem_sg_range_iff (by omega)] at hc
  obtain ⟨f, hf_term, hf_eq⟩ := hc
  obtain ⟨wB, hwB_term, hwB_eq⟩ := FinAlg.termOp_pow_iff.mp hf_term
  obtain ⟨w, hw_term, hw_eq⟩ := FinAlg.termOp_pow_iff.mp hwB_term
  refine ⟨w, FinAlg.mem_clone_iff.mpr hw_term, hw_term.idempotent hid, fun x y i j => ?_⟩
  have heval : ∀ r : Fin n, w (Function.update (fun _ => x) r y) = c (x, y) := fun r => by
    have h1 := congrFun (congrFun hf_eq r) (x, y)
    rw [hwB_eq, hw_eq] at h1
    refine (congrArg w ?_).trans h1
    funext k
    dsimp [g]
    by_cases hkr : k = r
    · subst hkr; simp
    · simp [hkr]
  exact (heval i).trans (heval j).symm

end

end Papers.arxiv_2104_11808
