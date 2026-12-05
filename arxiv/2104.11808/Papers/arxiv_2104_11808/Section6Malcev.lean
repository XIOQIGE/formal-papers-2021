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
import Papers.arxiv_2104_11808.CloneTransfer
import Papers.arxiv_2104_11808.AppendixA
import Papers.arxiv_2104_11808.Section4Connected
import Papers.arxiv_2104_11808.Section4Abs
import Papers.arxiv_2104_11808.CyclicTerms
import Papers.arxiv_2104_11808.Section5General
import Papers.arxiv_2104_11808.Section5MajClone
import Papers.arxiv_2104_11808.Section5Center
import Papers.arxiv_2104_11808.Section5EdgeQuotients
import Papers.arxiv_2104_11808.Section5SymRel
import Papers.arxiv_2104_11808.Section5AbsStable
import Papers.arxiv_2104_11808.Section5Unified
import Mathlib.Data.ZMod.Basic

/-!
# Section 6 (Part 2): Mal'cev and Majority Characterizations (`sm`-free and `as`-free)

This module proves:
- `thm_sm_free` (Theorem 6.5): characterization of `sm`-free minimal Taylor algebras via hereditary
  absorption-freeness (HAF) and Mal'cev term operations;
- `thm_as_free` (Theorem 6.6): characterization of `as`-free minimal Taylor algebras via
  near-unanimity and majority term operations.
-/

namespace Papers.arxiv_2104_11808

universe u v w

public section

/-! ### Theorem 6.5 (`thm:sm-free`) -/

/-- Helper: hereditary absorption-freeness (HAF) passes to finite powers `𝒜.pow I` and all their
subalgebras. -/
private theorem haf_pow_restrict {σ : AlgSignature.{u}} {A : Type v}
    {𝒜 : FinAlg σ A} (hid : 𝒜.IsIdempotent)
    (hHAF : ∀ (B : Set A) (hB : 𝒜.IsSubuniverse B) (C : Set B),
      (𝒜.restrict B hB).AbsorbsAny C → ¬ IsNontrivial C)
    {I : Type v} [Finite I] {S : Set (I → A)} (hS : (𝒜.pow I).IsSubuniverse S)
    {D : Set S} (hDabs : ((𝒜.pow I).restrict S hS).AbsorbsAny D) :
    ¬ IsNontrivial D := by
  classical
  have : Fintype I := Fintype.ofFinite I
  rintro ⟨⟨x, hxD⟩, hDprop⟩
  have hex_out : ∃ y : S, y ∉ D := by
    by_contra hall; push Not at hall; exact hDprop (Set.eq_univ_of_forall hall)
  obtain ⟨y, hyD⟩ := hex_out
  obtain ⟨hDsub, n, tS, htS_clo, htS_abs⟩ := hDabs
  obtain ⟨tP, htP_term, htP_eq⟩ := FinAlg.termOp_of_restrict hS (FinAlg.mem_clone_iff.mp htS_clo)
  obtain ⟨t, ht_term, ht_eq⟩ := FinAlg.termOp_pow_iff.mp htP_term
  -- Even cleaner: induct on `|I|` via `Fintype.card I` by projecting onto the first coordinate!
  -- Wait: `S` is a SUBALGEBRA of `𝒜.pow I`, not all of `𝒜.pow I`, so single-coordinate updates
  -- might leave `S`! Instead, induct on `k = Fintype.card I` using `proj_head` and fibers!
  have hind : ∀ k : ℕ, ∀ {J : Type v} [Fintype J], Fintype.card J = k →
      ∀ {U : Set (J → A)} (hU : (𝒜.pow J).IsSubuniverse U)
        {E : Set U}, ((𝒜.pow J).restrict U hU).AbsorbsAny E → ¬ IsNontrivial E := by
    intro k
    induction k with
    | zero =>
      intro J _ hJ U hU E _ ⟨⟨u, hu⟩, hEprop⟩
      apply hEprop; ext v; simp only [Set.mem_univ, iff_true]
      have huv : v = u := Subtype.ext (funext fun j => by
        have hlt := (Fintype.equivFin J j).2
        omega)
      rwa [huv]
    | succ k ih =>
      intro J _ hJ U hU E hEabs ⟨⟨u₀, hu₀⟩, hEprop⟩
      have hex_j₀ : Nonempty J := Fintype.card_pos_iff.mp (by omega)
      obtain ⟨j₀⟩ := hex_j₀
      -- Split `J` into `j₀` and `J' := {j : J // j ≠ j₀}` (`card J' = k`)!
      let J' := {j : J // j ≠ j₀}
      have hJ'card : Fintype.card J' = k := by
        rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, hJ]; omega
      let U' : Set (J' → A) := {w | ∃ f : U, ∀ j : J', f.1 j.1 = w j}
      have hU'sub : (𝒜.pow J').IsSubuniverse U' := fun s ws hws => by
        choose fs hfs using hws
        refine ⟨((𝒜.pow J).restrict U hU).interp s fs, fun j => ?_⟩
        change 𝒜.interp s (fun r => (fs r).1 j.1) = 𝒜.interp s (fun r => ws r j)
        congr 1; funext r; exact hfs r j
      let E' : Set U' := {w | ∃ f : U, f ∈ E ∧ ∀ j : J', f.1 j.1 = w.1 j}
      obtain ⟨hEsub, m, tU, htU_clo, htU_abs⟩ := hEabs
      obtain ⟨tP', htP'_term, htP'_eq⟩ :=
        FinAlg.termOp_of_restrict hU (FinAlg.mem_clone_iff.mp htU_clo)
      obtain ⟨t', ht'_term, ht'_eq⟩ := FinAlg.termOp_pow_iff.mp htP'_term
      have hE'abs : ((𝒜.pow J').restrict U' hU'sub).AbsorbsAny E' := by
        obtain ⟨tU', htU'_term, htU'_eq⟩ := termOp_restrict_spec hU'sub
          (FinAlg.termOp_pow_of_termOp J' ht'_term)
        refine ⟨fun s ws hws => by
          choose fs hfsE hfsEq using hws
          refine ⟨((𝒜.pow J).restrict U hU).interp s fs, hEsub s fs hfsE, fun j => ?_⟩
          change 𝒜.interp s (fun r => (fs r).1 j.1) = 𝒜.interp s (fun r => (ws r).1 j)
          congr 1; funext r; exact hfsEq r j,
          m, tU', FinAlg.mem_clone_iff.mpr htU'_term, fun ws hws => ?_⟩
        have hex_f : ∀ r : Fin m, ∃ f : U, (∀ j : J', f.1 j.1 = (ws r).1 j) ∧
            (ws r ∈ E' → f ∈ E) := fun r => by
          by_cases hr : ws r ∈ E'
          · obtain ⟨f, hfE, hfeq⟩ := hr; exact ⟨f, hfeq, fun _ => hfE⟩
          · obtain ⟨f, hfeq⟩ := (ws r).2; exact ⟨f, hfeq, fun h => (hr h).elim⟩
        choose fs hfsEq hfsE using hex_f
        refine ⟨tU fs, htU_abs fs fun r₁ r₂ hne => ?_, fun j => ?_⟩
        · rcases hws r₁ r₂ hne with h1 | h2
          · exact Or.inl (hfsE r₁ h1)
          · exact Or.inr (hfsE r₂ h2)
        · have h1 := congrFun (htP'_eq fs) j.1
          have h2 := congrFun (htU'_eq ws) j
          rw [h1, h2, ht'_eq]
          change t' (fun r => (fs r).1 j.1) = t' (fun r => (ws r).1 j)
          congr 1; funext r; exact hfsEq r j
      have hE'ne : E'.Nonempty := ⟨⟨fun j => u₀.1 j.1, u₀, fun _ => rfl⟩, u₀, hu₀, fun _ => rfl⟩
      have hE'univ : E' = Set.univ := by
        by_contra hprop
        exact ih hJ'card hU'sub hE'abs ⟨hE'ne, hprop⟩
      -- Pick `v₀ ∈ U \ E`; since `E' = Set.univ`, fiber `B := {a | ∃ f ∈ U, f j₀ = a ∧ ∀ j ≠ j₀, f
      -- j = v₀ j}`
      -- is a subuniverse of `𝒜` with nontrivial absorbing subuniverse `C := {a ∈ B | ... ∈ E}`!
      have hex_v : ∃ v₀ : U, v₀ ∉ E := by
        by_contra hall; push Not at hall; exact hEprop (Set.eq_univ_of_forall hall)
      obtain ⟨v₀, hv₀⟩ := hex_v
      let B : Set A := {a | ∃ f : U, f.1 j₀ = a ∧ ∀ j : J', f.1 j.1 = v₀.1 j.1}
      have hBsub : 𝒜.IsSubuniverse B := fun s as has => by
        choose fs hfs0 hfs' using has
        refine ⟨((𝒜.pow J).restrict U hU).interp s fs, ?_, fun j => ?_⟩
        · change 𝒜.interp s (fun r => (fs r).1 j₀) = 𝒜.interp s as
          congr 1; funext r; exact hfs0 r
        · change 𝒜.interp s (fun r => (fs r).1 j.1) = v₀.1 j.1
          have : (fun r => (fs r).1 j.1) = fun _ => v₀.1 j.1 := funext fun r => hfs' r j
          rw [this, hid s]
      let C : Set B := {a | ∃ f : U, f ∈ E ∧ f.1 j₀ = a.1 ∧ ∀ j : J', f.1 j.1 = v₀.1 j.1}
      have hCne : C.Nonempty := by
        let w : U' := ⟨fun j => v₀.1 j.1, v₀, fun _ => rfl⟩
        obtain ⟨f, hfE, hfeq⟩ : w ∈ E' := hE'univ ▸ Set.mem_univ w
        exact ⟨⟨f.1 j₀, f, rfl, hfeq⟩, f, hfE, rfl, hfeq⟩
      have hCprop : C ≠ Set.univ := fun hall => by
        have hvB : v₀.1 j₀ ∈ B := ⟨v₀, rfl, fun _ => rfl⟩
        obtain ⟨f, hfE, hf0, hf'⟩ : (⟨v₀.1 j₀, hvB⟩ : B) ∈ C := hall ▸ Set.mem_univ _
        have hf_eq : f = v₀ := Subtype.ext (funext fun j => by
          by_cases hj : j = j₀
          · subst hj; exact hf0
          · exact hf' ⟨j, hj⟩)
        exact hv₀ (hf_eq ▸ hfE)
      have hCabs : (𝒜.restrict B hBsub).AbsorbsAny C := by
        obtain ⟨tB, htB_term, htB_eq⟩ := termOp_restrict_spec hBsub ht'_term
        refine ⟨fun s as has => by
          choose fs hfsE hfs0 hfs' using has
          refine ⟨((𝒜.pow J).restrict U hU).interp s fs, hEsub s fs hfsE, ?_, fun j => ?_⟩
          · change 𝒜.interp s (fun r => (fs r).1 j₀) = 𝒜.interp s (fun r => (as r).1)
            congr 1; funext r; exact hfs0 r
          · change 𝒜.interp s (fun r => (fs r).1 j.1) = v₀.1 j.1
            have : (fun r => (fs r).1 j.1) = fun _ => v₀.1 j.1 := funext fun r => hfs' r j
            rw [this, hid s],
          m, tB, FinAlg.mem_clone_iff.mpr htB_term, fun as has => ?_⟩
        have hex_f : ∀ r : Fin m, ∃ f : U, f.1 j₀ = (as r).1 ∧
            (∀ j : J', f.1 j.1 = v₀.1 j.1) ∧ (as r ∈ C → f ∈ E) := fun r => by
          by_cases hr : as r ∈ C
          · obtain ⟨f, hfE, hf0, hf'⟩ := hr; exact ⟨f, hf0, hf', fun _ => hfE⟩
          · obtain ⟨f, hf0, hf'⟩ := (as r).2; exact ⟨f, hf0, hf', fun h => (hr h).elim⟩
        choose fs hfs0 hfs' hfsE using hex_f
        refine ⟨tU fs, htU_abs fs fun r₁ r₂ hne => ?_, ?_, fun j => ?_⟩
        · rcases has r₁ r₂ hne with h1 | h2
          · exact Or.inl (hfsE r₁ h1)
          · exact Or.inr (hfsE r₂ h2)
        · have h1 := congrFun (htP'_eq fs) j₀
          rw [h1, ht'_eq, htB_eq]
          congr 1; funext r; exact hfs0 r
        · have h1 := congrFun (htP'_eq fs) j.1
          rw [h1, ht'_eq]
          have : (fun r => (fs r).1 j.1) = fun _ => v₀.1 j.1 := funext fun r => hfs' r j
          rw [this, ht'_term.idempotent hid]
      exact hHAF B hBsub C hCabs ⟨hCne, hCprop⟩
  exact hind (Fintype.card I) rfl hS ⟨hDsub, n, tS, htS_clo, htS_abs⟩ ⟨⟨x, hxD⟩, hDprop⟩

/-- Theorem 6.5 (`thm:sm-free`): for any finite idempotent minimal Taylor algebra `𝒜`, the
following are equivalent:
(i) `𝒜` is `sm`-free;
(ii) no subalgebra of `𝒜` has a nontrivial absorbing subuniverse (HAF);
(iii) `𝒜` has a Mal'cev term operation. -/
theorem thm_sm_free {σ : AlgSignature.{u}} {A : Type v} [Finite A] {𝒜 : FinAlg σ A}
    (hid : 𝒜.IsIdempotent) (hMT : 𝒜.IsMinimalTaylor) :
    (𝒜.IsSMFree ↔
      ∀ (B : Set A) (hB : 𝒜.IsSubuniverse B) (C : Set B),
        (𝒜.restrict B hB).AbsorbsAny C → ¬ IsNontrivial C) ∧
    ((∀ (B : Set A) (hB : 𝒜.IsSubuniverse B) (C : Set B),
        (𝒜.restrict B hB).AbsorbsAny C → ¬ IsNontrivial C) ↔
      ∃ p : (Fin 3 → A) → A, p ∈ 𝒜.clone.ops 3 ∧ IsMalcevOp p) := by
  classical
  have hi_to_ii : 𝒜.IsSMFree →
      ∀ (B : Set A) (hB : 𝒜.IsSubuniverse B) (C : Set B),
        (𝒜.restrict B hB).AbsorbsAny C → ¬ IsNontrivial C := by
    rintro ⟨hS, hM⟩
    have hind : ∀ n : ℕ, ∀ {X : Type v} [Finite X] {𝒳 : FinAlg σ X},
        Nat.card X ≤ n → 𝒳.IsIdempotent → 𝒳.IsMinimalTaylor → 𝒳.IsSFree → 𝒳.IsMFree →
        ∀ C : Set X, 𝒳.AbsorbsAny C → ¬ IsNontrivial C := by
      intro n
      induction n using Nat.strong_induction_on with
      | ind n ih =>
        intro X _ 𝒳 hcard hXid hXMT hXS hXM C hCabs ⟨⟨c₀, hc₀⟩, hCprop⟩
        have hex_out : ∃ d₀ : X, d₀ ∉ C := by
          by_contra hall; push Not at hall; exact hCprop (Set.eq_univ_of_forall hall)
        obtain ⟨d₀, hd₀⟩ := hex_out
        have hconn : Relation.EqvGen 𝒳.IsMinimalEdge c₀ d₀ := cor_connected hXid c₀ d₀
        -- Along any minimal-edge chain from `c₀ ∈ C` to `d₀ ∉ C`, find a minimal edge `(u, v)`
        -- (in either direction) crossing from `C` to `X \ C`!
        have hex_cross : ∃ u v : X, (𝒳.IsMinimalEdge u v ∨ 𝒳.IsMinimalEdge v u) ∧
            u ∈ C ∧ v ∉ C := by
          -- Use `Relation.EqvGen` with symmetric predicate `x ∈ C ≠ y ∈ C`!
          have hsym : ∀ x y : X, Relation.EqvGen 𝒳.IsMinimalEdge x y →
              (x ∈ C → y ∉ C → ∃ u v : X,
                (𝒳.IsMinimalEdge u v ∨ 𝒳.IsMinimalEdge v u) ∧ u ∈ C ∧ v ∉ C) ∧
              (y ∈ C → x ∉ C → ∃ u v : X,
                (𝒳.IsMinimalEdge u v ∨ 𝒳.IsMinimalEdge v u) ∧ u ∈ C ∧ v ∉ C) := by
            intro x y h
            induction h with
            | rel x y hxy =>
              exact ⟨fun hx hy => ⟨x, y, Or.inl hxy, hx, hy⟩,
                fun hy hx => ⟨y, x, Or.inr hxy, hy, hx⟩⟩
            | refl x => exact ⟨fun h hn => (hn h).elim, fun h hn => (hn h).elim⟩
            | symm _ _ _ ih' => exact ⟨ih'.2, ih'.1⟩
            | trans x y z _ _ ih1 ih2 =>
              refine ⟨fun hx hnz => if hy : y ∈ C then ih2.1 hy hnz else ih1.1 hx hy,
                fun hz hnx => if hy : y ∈ C then ih1.2 hy hnx else ih2.2 hz hy⟩
          exact (hsym c₀ d₀ hconn).1 hc₀ hd₀
        obtain ⟨u, v, huv_edge, huC, hvC⟩ := hex_cross
        -- Extract a witnessing abelian edge `(u, v, θ)` (abelian edges are symmetric!)
        have hex_ab : ∃ θ : (𝒳.sgPairAlg u v).Congruence, 𝒳.IsAbelianEdgeWitness u v θ := by
          rcases huv_edge with ⟨θ, hθw, _⟩ | ⟨θ, hθw, _⟩
          · rcases hθw with hsem | hmaj | hab
            · exact (hXS u v ⟨θ, hsem⟩).elim
            · exact (hXM u v ⟨θ, hmaj⟩).elim
            · exact ⟨θ, hab⟩
          · rcases hθw with hsem | hmaj | hab
            · exact (hXS v u ⟨θ, hsem⟩).elim
            · exact (hXM v u ⟨θ, hmaj⟩).elim
            · -- Flip `(v, u)` to `(u, v)`!
              have hsg : 𝒳.sgPair u v = 𝒳.sgPair v u := 𝒳.sgPair_comm u v
              let euv : 𝒳.sgPair u v ≃ 𝒳.sgPair v u :=
                ⟨fun z => ⟨z.1, hsg ▸ z.2⟩, fun z => ⟨z.1, hsg.symm ▸ z.2⟩,
                  fun _ => rfl, fun _ => rfl⟩
              let θ' : (𝒳.sgPairAlg u v).Congruence :=
                { rel := fun x y => θ.rel (euv x) (euv y)
                  iseqv := ⟨fun _ => θ.iseqv.1 _, fun h => θ.iseqv.2 h,
                    fun h1 h2 => θ.iseqv.3 h1 h2⟩
                  compat := fun s us vs huv => θ.compat s (fun i => euv (us i))
                    (fun i => euv (vs i)) huv }
              let qe : Quotient θ'.toSetoid ≃ Quotient θ.toSetoid :=
                { toFun := Quotient.lift (fun x => Quotient.mk θ.toSetoid (euv x))
                    (fun _ _ h => Quotient.sound h)
                  invFun := Quotient.lift (fun x => Quotient.mk θ'.toSetoid (euv.symm x))
                    (fun _ _ h => Quotient.sound
                      (show θ.rel (euv (euv.symm _)) (euv (euv.symm _)) by
                        rw [euv.apply_symm_apply, euv.apply_symm_apply]; exact h))
                  left_inv := fun q => by
                    induction q using Quotient.ind with | _ x =>
                    change Quotient.mk θ'.toSetoid (euv.symm (euv x)) = _
                    rw [euv.symm_apply_apply]
                  right_inv := fun q => by
                    induction q using Quotient.ind with | _ x =>
                    change Quotient.mk θ.toSetoid (euv (euv.symm x)) = _
                    rw [euv.apply_symm_apply] }
              have hqe_hom : ∀ (s : σ.Sym) (ws : Fin (σ.arity s) → Quotient θ'.toSetoid),
                  qe (((𝒳.sgPairAlg u v).quotient θ').interp s ws) =
                    ((𝒳.sgPairAlg v u).quotient θ).interp s (fun i => qe (ws i)) := by
                intro s ws; choose xs hxs using fun i => Quotient.exists_rep (ws i)
                rw [show ws = fun i => Quotient.mk θ'.toSetoid (xs i) from
                    funext fun i => (hxs i).symm,
                  FinAlg.quotient_interp_mk]
                exact (FinAlg.quotient_interp_mk (𝒳.sgPairAlg v u) θ s (fun i => euv (xs i))).symm
              obtain ⟨hθprop, η, hηd, hηo⟩ := hab
              refine ⟨θ', fun htop => hθprop (by
                  ext x y; have h : θ'.rel (euv.symm x) (euv.symm y) := by rw [htop]; trivial
                  exact ⟨fun _ => trivial, fun _ => by simpa [θ'] using h⟩),
                ⟨{ rel := fun p q => η.rel (qe p.1, qe p.2) (qe q.1, qe q.2)
                   iseqv := ⟨fun _ => η.iseqv.1 _, fun h => η.iseqv.2 h,
                     fun h1 h2 => η.iseqv.3 h1 h2⟩
                   compat := fun s ps qs hpq => by
                     have hc := η.compat s (fun i => (qe (ps i).1, qe (ps i).2))
                       (fun i => (qe (qs i).1, qe (qs i).2)) hpq
                     have hp1 : (qe ((((𝒳.sgPairAlg u v).quotient θ').prod
                         ((𝒳.sgPairAlg u v).quotient θ')).interp s ps).1,
                         qe ((((𝒳.sgPairAlg u v).quotient θ').prod
                         ((𝒳.sgPairAlg u v).quotient θ')).interp s ps).2) =
                         (((𝒳.sgPairAlg v u).quotient θ).prod
                         ((𝒳.sgPairAlg v u).quotient θ)).interp s
                           (fun i => (qe (ps i).1, qe (ps i).2)) :=
                       Prod.ext (hqe_hom s (fun i => (ps i).1)) (hqe_hom s (fun i => (ps i).2))
                     have hq1 : (qe ((((𝒳.sgPairAlg u v).quotient θ').prod
                         ((𝒳.sgPairAlg u v).quotient θ')).interp s qs).1,
                         qe ((((𝒳.sgPairAlg u v).quotient θ').prod
                         ((𝒳.sgPairAlg u v).quotient θ')).interp s qs).2) =
                         (((𝒳.sgPairAlg v u).quotient θ).prod
                         ((𝒳.sgPairAlg v u).quotient θ)).interp s
                           (fun i => (qe (qs i).1, qe (qs i).2)) :=
                       Prod.ext (hqe_hom s (fun i => (qs i).1)) (hqe_hom s (fun i => (qs i).2))
                     rw [hp1, hq1]; exact hc },
                 fun p q => hηd (qe p) (qe q),
                 fun p q r h => qe.injective (hηo (qe p) (qe q) (qe r) h)⟩⟩
        obtain ⟨θ, hθab⟩ := hex_ab
        have hst := (thm_abs_stable hXid hXMT).1 C hCabs u v θ (Or.inr hθab)
          ⟨⟨u, 𝒳.left_mem_sgPair u v⟩, θ.iseqv.refl _, huC⟩ ⟨v, 𝒳.right_mem_sgPair u v⟩
        obtain ⟨z, hzrel, hzC⟩ := hst
        -- Proper subuniverse `D := {x ∈ Sg_𝒳(u, v) | θ.rel v x}` avoids `u` (`θ` proper!)
        let D : Set X := {x | ∃ h : x ∈ 𝒳.sgPair u v, θ.rel ⟨v, 𝒳.right_mem_sgPair u v⟩ ⟨x, h⟩}
        have hDsub : 𝒳.IsSubuniverse D := fun s xs hxs =>
          ⟨(𝒳.sg_isSubuniverse {u, v}) s xs (fun i => (hxs i).1), by
            have hc := θ.compat s (fun _ => ⟨v, 𝒳.right_mem_sgPair u v⟩)
              (fun i => ⟨xs i, (hxs i).1⟩) (fun i => (hxs i).2)
            have hv_id : (𝒳.sgPairAlg u v).interp s (fun _ => ⟨v, 𝒳.right_mem_sgPair u v⟩) =
                ⟨v, 𝒳.right_mem_sgPair u v⟩ := Subtype.ext (hXid s v)
            rw [hv_id] at hc; exact hc⟩
        have hDprop : D ≠ Set.univ := fun hall => hθab.1 (by
          ext x y
          have hx : θ.rel ⟨v, 𝒳.right_mem_sgPair u v⟩ x := (hall ▸ Set.mem_univ x.1).2
          have hy : θ.rel ⟨v, 𝒳.right_mem_sgPair u v⟩ y := (hall ▸ Set.mem_univ y.1).2
          exact ⟨fun _ => trivial, fun _ => θ.iseqv.trans (θ.iseqv.symm hx) hy⟩)
        have hDcard : Nat.card D < n := by
          have : Fintype X := Fintype.ofFinite _; have : Fintype D := Fintype.ofFinite _
          rw [Nat.card_eq_fintype_card] at hcard ⊢; rw [Fintype.card_subtype]
          have hne : Finset.univ.filter (· ∈ D) ≠ Finset.univ := fun h => hDprop (by
            ext x; simpa using Finset.ext_iff.mp h x)
          have hlt := Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hne)
          rw [Finset.card_univ] at hlt; omega
        obtain ⟨hCsub, k, t, ht_clo, ht_abs⟩ := hCabs
        obtain ⟨tD, htD_term, htD_eq⟩ := termOp_restrict_spec hDsub (FinAlg.mem_clone_iff.mp ht_clo)
        let CD : Set D := {x : D | x.1 ∈ C}
        have hCDabs : (𝒳.restrict D hDsub).AbsorbsAny CD :=
          ⟨fun s xs hxs => hCsub s (fun i => (xs i).1) hxs,
           k, tD, FinAlg.mem_clone_iff.mpr htD_term, fun xs hxs => by
             change (tD xs).1 ∈ C; rw [htD_eq]; exact ht_abs (fun i => (xs i).1) hxs⟩
        have hCDnt : IsNontrivial CD :=
          ⟨⟨⟨z.1, z.2, hzrel⟩, hzC⟩, fun hall => by
            have hmem : (⟨v, 𝒳.right_mem_sgPair u v, θ.iseqv.refl _⟩ : D) ∈ CD :=
              hall ▸ Set.mem_univ _
            exact hvC hmem⟩
        exact ih (Nat.card D) hDcard le_rfl (fun s x => Subtype.ext (hXid s x.1))
          (prop_MinimalVariety_restrict hXid hXMT hDsub)
          (isSFree_restrict hDsub hXS) (isMFree_restrict hDsub hXM) CD hCDabs hCDnt
    intro B hB C hCabs
    have : Fintype A := Fintype.ofFinite _; have : Fintype B := Fintype.ofFinite _
    have hcard : Nat.card B ≤ Nat.card A := by
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
      exact Fintype.card_subtype_le (· ∈ B)
    exact hind (Nat.card A) hcard (fun s x => Subtype.ext (hid s x.1))
      (prop_MinimalVariety_restrict hid hMT hB) (isSFree_restrict hB hS) (isMFree_restrict hB hM)
      C hCabs
  have hii_to_iii :
      (∀ (B : Set A) (hB : 𝒜.IsSubuniverse B) (C : Set B),
        (𝒜.restrict B hB).AbsorbsAny C → ¬ IsNontrivial C) →
      ∃ p : (Fin 3 → A) → A, p ∈ 𝒜.clone.ops 3 ∧ IsMalcevOp p := by
    intro hHAF
    have : Fintype A := Fintype.ofFinite A
    let I := A × A
    let 𝒜pow := 𝒜.pow I
    have h𝒫id : 𝒜pow.IsIdempotent := fun s f => funext fun i => hid s (f i)
    let π0 : I → A := Prod.fst
    let π1 : I → A := Prod.snd
    let R : Set ((I → A) × (I → A)) := (𝒜pow.prod 𝒜pow).Sg {(π0, π0), (π0, π1), (π1, π1)}
    have hRsub : (𝒜pow.prod 𝒜pow).IsSubuniverse R := (𝒜pow.prod 𝒜pow).sg_isSubuniverse _
    have h00 : (π0, π0) ∈ R := (𝒜pow.prod 𝒜pow).subset_sg _ (Or.inl rfl)
    have h01 : (π0, π1) ∈ R := (𝒜pow.prod 𝒜pow).subset_sg _ (Or.inr (Or.inl rfl))
    have h11 : (π1, π1) ∈ R := (𝒜pow.prod 𝒜pow).subset_sg _ (Or.inr (Or.inr rfl))
    let E1 : Set ((I → A) × (I → A)) := relSub R R
    let E2 : Set ((I → A) × (I → A)) := relSub (relInv R) (relInv R)
    have hE1sub : (𝒜pow.prod 𝒜pow).IsSubuniverse E1 := isSubuniverse_relSub hRsub hRsub
    have hE2sub : (𝒜pow.prod 𝒜pow).IsSubuniverse E2 :=
      isSubuniverse_relSub (isSubuniverse_relInv hRsub) (isSubuniverse_relInv hRsub)
    -- Connected component `B'` of `π0` in `E1`, and `C'` of `π1` in `E2`!
    let B' : Set (I → A) := {x | ∃ m : ℕ, EdgePath E1 m π0 x}
    let C' : Set (I → A) := {y | ∃ m : ℕ, EdgePath E2 m π1 y}
    have hE1_refl_on : ∀ x : I → A, (∃ y, (x, y) ∈ R) → (x, x) ∈ E1 :=
      fun x ⟨y, hxy⟩ => ⟨y, hxy, hxy⟩
    have hE2_refl_on : ∀ y : I → A, (∃ x, (x, y) ∈ R) → (y, y) ∈ E2 :=
      fun y ⟨x, hxy⟩ => ⟨x, hxy, hxy⟩
    have hE1_in : ∀ {x y}, (x, y) ∈ E1 → (∃ w, (x, w) ∈ R) ∧ (∃ w, (y, w) ∈ R) :=
      fun ⟨w, h1, h2⟩ => ⟨⟨w, h1⟩, ⟨w, h2⟩⟩
    have hE2_in : ∀ {x y}, (x, y) ∈ E2 → (∃ w, (w, x) ∈ R) ∧ (∃ w, (w, y) ∈ R) :=
      fun ⟨w, h1, h2⟩ => ⟨⟨w, h1⟩, ⟨w, h2⟩⟩
    have hB'sub : 𝒜pow.IsSubuniverse B' := fun s xs hxs => by
      choose ms hms using hxs
      let M := Finset.univ.sup ms
      have hpad : ∀ i : Fin (σ.arity s), EdgePath E1 M π0 (xs i) := fun i => by
        obtain ⟨v, hv0, hvm, hvE⟩ := hms i
        have hle : ms i ≤ M := Finset.le_sup (Finset.mem_univ i)
        have htail : (xs i, xs i) ∈ E1 := by
          rcases Nat.eq_zero_or_pos (ms i) with hm0 | hmpos
          · have hxeq : π0 = xs i := hv0.symm.trans (by
              have : (0 : Fin (ms i + 1)) = ⟨ms i, Nat.lt_succ_self _⟩ := Fin.ext hm0.symm
              rw [this, hvm])
            exact hxeq ▸ ⟨π0, h00, h00⟩
          · have hlast := hvE ⟨ms i - 1, by omega⟩
            have hv_eq : v (⟨ms i - 1, by omega⟩ : Fin (ms i)).succ = xs i := by
              rw [← hvm]; congr 1; apply Fin.ext; simp; omega
            rw [hv_eq] at hlast
            exact (hE1_in hlast).2 |> hE1_refl_on (xs i)
        refine ⟨fun r => if hr : r.1 ≤ ms i then v ⟨r.1, Nat.lt_succ_of_le hr⟩ else xs i,
          by simp [hv0], by
            by_cases h : M ≤ ms i
            · have heq : M = ms i := le_antisymm h hle
              simp only [h, ↓reduceDIte]; rw [← hvm]; congr 1; apply Fin.ext; exact heq
            · simp [h], fun j => ?_⟩
        by_cases hj : j.1 < ms i
        · have h1 : j.castSucc.1 ≤ ms i := by simp [Fin.val_castSucc]; omega
          have h2 : j.succ.1 ≤ ms i := by simp [Fin.val_succ]; omega
          simp only [h1, h2, ↓reduceDIte]; exact hvE ⟨j.1, hj⟩
        · by_cases hjeq : j.1 = ms i
          · have h1 : j.castSucc.1 ≤ ms i := by simp [hjeq]
            have h2 : ¬ j.succ.1 ≤ ms i := by simp [hjeq]
            simp only [h1, h2, ↓reduceDIte]
            have hv1 : v ⟨j.castSucc.1, Nat.lt_succ_of_le h1⟩ = xs i := by
              rw [← hvm]; congr 1; apply Fin.ext; simp [hjeq]
            rw [hv1]; exact htail
          · have h1 : ¬ j.castSucc.1 ≤ ms i := by simp [Fin.val_castSucc]; omega
            have h2 : ¬ j.succ.1 ≤ ms i := by simp [Fin.val_succ]; omega
            simp only [h1, h2, ↓reduceDIte]; exact htail
      choose ws hw0 hwm hwE using hpad
      refine ⟨M, fun r => 𝒜pow.interp s (fun i => ws i r),
        by change 𝒜pow.interp s (fun i => ws i 0) = π0
           rw [show (fun i => ws i 0) = fun _ => π0 from funext hw0, h𝒫id s],
        by change 𝒜pow.interp s (fun i => ws i ⟨M, Nat.lt_succ_self M⟩) = 𝒜pow.interp s xs
           congr 1; funext i; exact hwm i,
        fun j => hE1sub s (fun i => (ws i j.castSucc, ws i j.succ)) (fun i => hwE i j)⟩
    have hC'sub : 𝒜pow.IsSubuniverse C' := fun s ys hys => by
      choose ms hms using hys
      let M := Finset.univ.sup ms
      have hpad : ∀ i : Fin (σ.arity s), EdgePath E2 M π1 (ys i) := fun i => by
        obtain ⟨v, hv0, hvm, hvE⟩ := hms i
        have hle : ms i ≤ M := Finset.le_sup (Finset.mem_univ i)
        have htail : (ys i, ys i) ∈ E2 := by
          rcases Nat.eq_zero_or_pos (ms i) with hm0 | hmpos
          · have hyeq : π1 = ys i := hv0.symm.trans (by
              have : (0 : Fin (ms i + 1)) = ⟨ms i, Nat.lt_succ_self _⟩ := Fin.ext hm0.symm
              rw [this, hvm])
            exact hyeq ▸ ⟨π1, h11, h11⟩
          · have hlast := hvE ⟨ms i - 1, by omega⟩
            have hv_eq : v (⟨ms i - 1, by omega⟩ : Fin (ms i)).succ = ys i := by
              rw [← hvm]; congr 1; apply Fin.ext; simp; omega
            rw [hv_eq] at hlast
            exact (hE2_in hlast).2 |> hE2_refl_on (ys i)
        refine ⟨fun r => if hr : r.1 ≤ ms i then v ⟨r.1, Nat.lt_succ_of_le hr⟩ else ys i,
          by simp [hv0], by
            by_cases h : M ≤ ms i
            · have heq : M = ms i := le_antisymm h hle
              simp only [h, ↓reduceDIte]; rw [← hvm]; congr 1; apply Fin.ext; exact heq
            · simp [h], fun j => ?_⟩
        by_cases hj : j.1 < ms i
        · have h1 : j.castSucc.1 ≤ ms i := by simp [Fin.val_castSucc]; omega
          have h2 : j.succ.1 ≤ ms i := by simp [Fin.val_succ]; omega
          simp only [h1, h2, ↓reduceDIte]; exact hvE ⟨j.1, hj⟩
        · by_cases hjeq : j.1 = ms i
          · have h1 : j.castSucc.1 ≤ ms i := by simp [hjeq]
            have h2 : ¬ j.succ.1 ≤ ms i := by simp [hjeq]
            simp only [h1, h2, ↓reduceDIte]
            have hv1 : v ⟨j.castSucc.1, Nat.lt_succ_of_le h1⟩ = ys i := by
              rw [← hvm]; congr 1; apply Fin.ext; simp [hjeq]
            rw [hv1]; exact htail
          · have h1 : ¬ j.castSucc.1 ≤ ms i := by simp [Fin.val_castSucc]; omega
            have h2 : ¬ j.succ.1 ≤ ms i := by simp [Fin.val_succ]; omega
            simp only [h1, h2, ↓reduceDIte]; exact htail
      choose ws hw0 hwm hwE using hpad
      refine ⟨M, fun r => 𝒜pow.interp s (fun i => ws i r),
        by change 𝒜pow.interp s (fun i => ws i 0) = π1
           rw [show (fun i => ws i 0) = fun _ => π1 from funext hw0, h𝒫id s],
        by change 𝒜pow.interp s (fun i => ws i ⟨M, Nat.lt_succ_self M⟩) = 𝒜pow.interp s ys
           congr 1; funext i; exact hwm i,
        fun j => hE2sub s (fun i => (ws i j.castSucc, ws i j.succ)) (fun i => hwE i j)⟩
    have hπ0B' : π0 ∈ B' := ⟨0, ![π0], rfl, rfl, fun j => (Nat.not_lt_zero j.1 j.2).elim⟩
    have hπ1B' : π1 ∈ B' := ⟨1, ![π0, π1], rfl, rfl, fun j => by fin_cases j; exact ⟨π1, h01, h11⟩⟩
    have hπ1C' : π1 ∈ C' := ⟨0, ![π1], rfl, rfl, fun j => (Nat.not_lt_zero j.1 j.2).elim⟩
    have hπ0C' : π0 ∈ C' := ⟨1, ![π1, π0], rfl, rfl, fun j => by fin_cases j; exact ⟨π0, h01, h00⟩⟩
    -- Notice: if `x ∈ B'` and `(x, y) ∈ R`, then `y ∈ C'` (and vice versa)!
    have hB'toC' : ∀ x ∈ B', ∀ y, (x, y) ∈ R → y ∈ C' := by
      rintro x ⟨m, v, hv0, hvm, hvE⟩ y hxy
      have hpath : ∀ k : ℕ, ∀ hk : k < m + 1, ∀ z, (v ⟨k, hk⟩, z) ∈ R → z ∈ C' := by
        intro k; induction k with
        | zero =>
          intro hk z hz
          have h0 : v ⟨0, hk⟩ = π0 := hv0
          rw [h0] at hz
          exact ⟨1, ![π1, z], rfl, rfl, fun j => by fin_cases j; exact ⟨π0, h01, hz⟩⟩
        | succ k ihk =>
          intro hk z hz
          obtain ⟨w, hw1, hw2⟩ := hvE ⟨k, by omega⟩
          obtain ⟨l, u, hu0, hul, huE⟩ := ihk (by omega) w hw1
          refine ⟨l + 1, Fin.snoc (α := fun _ => I → A) u z, by simp [hu0],
            Fin.snoc_last (α := fun _ => I → A) z u, fun j => ?_⟩
          refine Fin.lastCases ?_ (fun j' => ?_) j
          · rw [Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last,
              show u (Fin.last l) = w from hul]
            exact ⟨v ⟨k + 1, hk⟩, hw2, hz⟩
          · change (Fin.snoc (α := fun _ => I → A) u z j'.castSucc.castSucc,
              Fin.snoc (α := fun _ => I → A) u z j'.succ.castSucc) ∈ E2
            rw [Fin.snoc_castSucc, Fin.snoc_castSucc]; exact huE j'
      exact hpath m (Nat.lt_succ_self m) y (hvm.symm ▸ hxy)
    have hC'toB' : ∀ y ∈ C', ∀ x, (x, y) ∈ R → x ∈ B' := by
      rintro y ⟨m, v, hv0, hvm, hvE⟩ x hxy
      have hpath : ∀ k : ℕ, ∀ hk : k < m + 1, ∀ z, (z, v ⟨k, hk⟩) ∈ R → z ∈ B' := by
        intro k; induction k with
        | zero =>
          intro hk z hz
          have h0 : v ⟨0, hk⟩ = π1 := hv0
          rw [h0] at hz
          exact ⟨1, ![π0, z], rfl, rfl, fun j => by fin_cases j; exact ⟨π1, h01, hz⟩⟩
        | succ k ihk =>
          intro hk z hz
          obtain ⟨w, hw1, hw2⟩ := hvE ⟨k, by omega⟩
          obtain ⟨l, u, hu0, hul, huE⟩ := ihk (by omega) w hw1
          refine ⟨l + 1, Fin.snoc (α := fun _ => I → A) u z, by simp [hu0],
            Fin.snoc_last (α := fun _ => I → A) z u, fun j => ?_⟩
          refine Fin.lastCases ?_ (fun j' => ?_) j
          · rw [Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last,
              show u (Fin.last l) = w from hul]
            exact ⟨v ⟨k + 1, hk⟩, hw2, hz⟩
          · change (Fin.snoc (α := fun _ => I → A) u z j'.castSucc.castSucc,
              Fin.snoc (α := fun _ => I → A) u z j'.succ.castSucc) ∈ E1
            rw [Fin.snoc_castSucc, Fin.snoc_castSucc]; exact huE j'
      exact hpath m (Nat.lt_succ_self m) x (hvm.symm ▸ hxy)
    let R' : Set (B' × C') := {p | (p.1.1, p.2.1) ∈ R}
    have hR'sub : ((𝒜pow.restrict B' hB'sub).prod (𝒜pow.restrict C' hC'sub)).IsSubuniverse R' :=
      fun s ps hps => hRsub s (fun r => ((ps r).1.1, (ps r).2.1)) hps
    have hR'sd : IsSubdirect₂ R' := by
      refine ⟨fun x => ?_, fun y => ?_⟩
      · obtain ⟨m, v, hv0, hvm, hvE⟩ := x.2
        have hex : ∃ w, (x.1, w) ∈ R := by
          rcases Nat.eq_zero_or_pos m with rfl | hm
          · exact ⟨π0, (hv0.symm.trans hvm) ▸ h00⟩
          · have hlast := hvE ⟨m - 1, by omega⟩
            have hv_eq : v (⟨m - 1, by omega⟩ : Fin m).succ = x.1 := by
              rw [← hvm]; congr 1; apply Fin.ext; simp; omega
            rw [hv_eq] at hlast; exact (hE1_in hlast).2
        obtain ⟨w, hxw⟩ := hex
        exact ⟨⟨w, hB'toC' x.1 x.2 w hxw⟩, hxw⟩
      · obtain ⟨m, v, hv0, hvm, hvE⟩ := y.2
        have hex : ∃ w, (w, y.1) ∈ R := by
          rcases Nat.eq_zero_or_pos m with rfl | hm
          · exact ⟨π1, (hv0.symm.trans hvm) ▸ h11⟩
          · have hlast := hvE ⟨m - 1, by omega⟩
            have hv_eq : v (⟨m - 1, by omega⟩ : Fin m).succ = y.1 := by
              rw [← hvm]; congr 1; apply Fin.ext; simp; omega
            rw [hv_eq] at hlast; exact (hE2_in hlast).2
        obtain ⟨w, hwy⟩ := hex
        exact ⟨⟨w, hC'toB' y.1 y.2 w hwy⟩, hwy⟩
    have hR'link : IsLinked R' := by
      have : Fintype B' := Fintype.ofFinite _
      refine ⟨Fintype.card B', ?_⟩
      have hfst : Prod.fst '' R' = Set.univ := by
        ext x; simp only [Set.mem_image, Prod.exists, exists_and_right, exists_eq_right,
          Set.mem_univ, iff_true]; exact hR'sd.1 x
      rw [hfst, Set.univ_prod_univ]
      ext ⟨x, y⟩; simp only [Set.mem_univ, iff_true]
      -- Every `u ∈ B'` has an `EdgePath (relSub R' R')` from `⟨π0, hπ0B'⟩` to `u`!
      have hE1_to_R' : ∀ u : B', ∃ l : ℕ, EdgePath (relSub R' R') l ⟨π0, hπ0B'⟩ u := by
        intro u
        obtain ⟨m, v, hv0, hvm, hvE⟩ := u.2
        have hvB' : ∀ r : Fin (m + 1), v r ∈ B' := fun r =>
          ⟨r.1, fun i => v ⟨i.1, by have := i.2; omega⟩, hv0, rfl,
            fun j => hvE ⟨j.1, by have := j.2; omega⟩⟩
        refine ⟨m, fun r => ⟨v r, hvB' r⟩, Subtype.ext hv0, Subtype.ext hvm, fun j => ?_⟩
        obtain ⟨w, hw1, hw2⟩ := hvE j
        exact ⟨⟨w, hB'toC' _ (hvB' j.castSucc) w hw1⟩, hw1, hw2⟩
      obtain ⟨l₁, hl₁⟩ := hE1_to_R' x
      obtain ⟨l₂, hl₂⟩ := hE1_to_R' y
      have hsymR' : ∀ u v : B', (u, v) ∈ relSub R' R' → (v, u) ∈ relSub R' R' :=
        fun _ _ ⟨w, h1, h2⟩ => ⟨w, h2, h1⟩
      have hreflR' : ∀ u : B', (u, u) ∈ relSub R' R' := fun u =>
        let ⟨w, huw⟩ := hR'sd.1 u; ⟨w, huw, huw⟩
      have hrev : EdgePath (relSub R' R') l₁ x ⟨π0, hπ0B'⟩ := by
        obtain ⟨v, hv0, hvm, hvE⟩ := hl₁
        refine ⟨fun i => v ⟨l₁ -
          i.1, by omega⟩, by simpa using hvm, by simpa using hv0, fun j => ?_⟩
        have hjlt : l₁ - 1 - j.1 < l₁ := by have := j.2; omega
        have hst := hsymR' _ _ (hvE ⟨l₁ - 1 - j.1, hjlt⟩)
        have ha : v ⟨l₁ - j.castSucc.1, by omega⟩ = v (⟨l₁ - 1 - j.1, hjlt⟩ : Fin l₁).succ :=
          congrArg v (Fin.ext (by simp [Fin.val_castSucc]; omega))
        have hb : v ⟨l₁ - j.succ.1, by omega⟩ = v (⟨l₁ - 1 - j.1, hjlt⟩ : Fin l₁).castSucc :=
          congrArg v (Fin.ext (by simp [Fin.val_succ]; omega))
        change (v ⟨l₁ - j.castSucc.1, by omega⟩, v ⟨l₁ - j.succ.1, by omega⟩) ∈ relSub R' R'
        rw [ha, hb]; exact hst
      have hxy_path : EdgePath (relSub R' R') (l₁ + l₂) x y := by
        obtain ⟨v₁, hv₁0, hv₁m, hv₁E⟩ := hrev
        obtain ⟨v₂, hv₂0, hv₂m, hv₂E⟩ := hl₂
        refine ⟨fun i => if hi : i.1 ≤ l₁ then v₁ ⟨i.1, Nat.lt_succ_of_le hi⟩
          else v₂ ⟨i.1 - l₁, by have := i.2; omega⟩, by simp [hv₁0], ?_, fun j => ?_⟩
        · by_cases hl : l₂ = 0
          · subst hl; simp only [Nat.add_zero, le_refl, ↓reduceDIte]; rw [hv₁m, ← hv₂0]; exact hv₂m
          · have hnot : ¬ (l₁ + l₂ ≤ l₁) := by omega
            simp only [hnot, ↓reduceDIte]; convert hv₂m using 1; congr 1; apply Fin.ext; simp
        · by_cases hj : j.1 < l₁
          · have h1 : j.castSucc.1 ≤ l₁ := by simp [Fin.val_castSucc]; omega
            have h2 : j.succ.1 ≤ l₁ := by simp [Fin.val_succ]; omega
            simp only [h1, h2, ↓reduceDIte]; exact hv₁E ⟨j.1, hj⟩
          · by_cases hjeq : j.1 = l₁
            · have h1 : j.castSucc.1 ≤ l₁ := by simp [hjeq]
              have h2 : ¬ j.succ.1 ≤ l₁ := by simp [hjeq]
              simp only [h1, h2, ↓reduceDIte]
              have hl2pos : 0 < l₂ := by have := j.2; omega
              have heq1 : v₁ ⟨j.castSucc.1, Nat.lt_succ_of_le h1⟩ =
                  v₂ (⟨0, hl2pos⟩ : Fin l₂).castSucc := by
                rw [show (⟨0, hl2pos⟩ : Fin l₂).castSucc = 0 from rfl, hv₂0, ← hv₁m]
                congr 1; apply Fin.ext; simp [hjeq]
              have heq2 : v₂ ⟨j.succ.1 - l₁, by have := j.2; omega⟩ =
                  v₂ (⟨0, hl2pos⟩ : Fin l₂).succ :=
                congrArg v₂ (Fin.ext (by simp [Fin.val_succ, hjeq]))
              rw [heq1, heq2]; exact hv₂E ⟨0, hl2pos⟩
            · have h1 : ¬ j.castSucc.1 ≤ l₁ := by simp [Fin.val_castSucc]; omega
              have h2 : ¬ j.succ.1 ≤ l₁ := by simp [Fin.val_succ]; omega
              simp only [h1, h2, ↓reduceDIte]
              have hjlt : j.1 - l₁ < l₂ := by have := j.2; omega
              have heq1 : v₂ ⟨j.castSucc.1 - l₁, by have := j.2; omega⟩ =
                  v₂ (⟨j.1 - l₁, hjlt⟩ : Fin l₂).castSucc :=
                congrArg v₂ (Fin.ext (by simp [Fin.val_castSucc]))
              have heq2 : v₂ ⟨j.succ.1 - l₁, by have := j.2; omega⟩ =
                  v₂ (⟨j.1 - l₁, hjlt⟩ : Fin l₂).succ :=
                congrArg v₂ (Fin.ext (by simp [Fin.val_succ]; omega))
              rw [heq1, heq2]; exact hv₂E ⟨j.1 - l₁, hjlt⟩
      exact (mem_relIterComp_iff_edgePath (Fintype.card B') x y).mpr
        (edgePath_mono_of_refl hreflR' (Nat.le_succ _) (edgePath_le_card hreflR' hxy_path))
    have hR'univ : R' = Set.univ := by
      by_contra hR'prop
      have hC'id : (𝒜pow.restrict C' hC'sub).IsIdempotent :=
        fun s x => Subtype.ext (h𝒫id s x.1)
      have hC'T : (𝒜pow.restrict C' hC'sub).IsTaylor := by
        obtain ⟨p, hp_gt, hp⟩ := Nat.exists_infinite_primes (Nat.card A + 1)
        obtain ⟨t, ht_clo, ht_cyc⟩ := exists_cyclic_of_isTaylor hid hMT.1 hp (by omega)
        obtain ⟨tC, htC_term, htC_eq⟩ := termOp_restrict_spec hC'sub
          (FinAlg.termOp_pow_of_termOp I (FinAlg.mem_clone_iff.mp ht_clo))
        rw [isTaylor_iff_no_subalg_quotient_proj hC'id]
        rintro B hB θ ⟨⟨e⟩, hproj⟩
        obtain ⟨tB, htB_term, htB_eq⟩ := termOp_restrict_spec hB htC_term
        obtain ⟨tQ, htQ_term, htQ_eq⟩ :=
          (((𝒜pow.restrict C' hC'sub).restrict B hB).quotientHom θ).map_termOp htB_term
        have hproj_term : ∀ {k} {g : (Fin k → Quotient θ.toSetoid) → Quotient θ.toSetoid},
            (((𝒜pow.restrict C' hC'sub).restrict B hB).quotient θ).TermOp k g →
            ∃ j : Fin k, ∀ u, g u = u j := by
          intro k g hg
          induction hg with
          | proj i => exact ⟨i, fun _ => rfl⟩
          | @comp s _ _ gs _ ih =>
            obtain ⟨r, hr⟩ := hproj s
            obtain ⟨j, hj⟩ := ih r
            exact ⟨j, fun u => (hr (fun i => gs i u)).trans (hj u)⟩
        obtain ⟨j, hj⟩ := hproj_term htQ_term
        let x₀ : B := Quotient.out (e.symm false)
        let x₁ : B := Quotient.out (e.symm true)
        have hne : Quotient.mk θ.toSetoid x₀ ≠ Quotient.mk θ.toSetoid x₁ := fun h => by
          simp only [x₀, x₁, Quotient.out_eq] at h
          exact Bool.noConfusion (e.symm.injective h)
        let u : Fin p → B := fun i => if i = j then x₀ else x₁
        have h1 : tQ (fun i => Quotient.mk θ.toSetoid (u i)) =
            tQ (fun i => Quotient.mk θ.toSetoid (u (cycShift i))) := by
          have hu1 := htQ_eq u
          have hu2 := htQ_eq (u ∘ cycShift)
          simp only [FinAlg.quotientHom_apply, Function.comp] at hu1 hu2
          rw [← hu1, ← hu2]
          congr 1; apply Subtype.ext; apply Subtype.ext; funext idx
          rw [htB_eq, htB_eq, htC_eq, htC_eq]
          exact ht_cyc (fun i => (u i).1.1 idx)
        rw [hj, hj] at h1
        have hshift_ne : cycShift j ≠ j := fun h => by
          have hv := congrArg Fin.val h
          rw [cycShift_val] at hv
          have hp2 := hp.two_le
          have hjlt := j.2
          by_cases hj' : j.1 + 1 < p
          · rw [Nat.mod_eq_of_lt hj'] at hv; omega
          · have hjeq : j.1 + 1 = p := by omega
            rw [hjeq, Nat.mod_self] at hv; omega
        simp only [u, ↓reduceIte, hshift_ne] at h1
        exact hne h1
      rcases cor_B9 (fun s x => Subtype.ext (h𝒫id s x.1)) hC'id
          hC'T hR'sub hR'sd hR'prop hR'link with ⟨D, hDnt, hD3⟩ | ⟨D, hDnt, hD3⟩
      · exact haf_pow_restrict hid hHAF hB'sub ⟨hD3.1, 3, hD3.2⟩ hDnt
      · exact haf_pow_restrict hid hHAF hC'sub ⟨hD3.1, 3, hD3.2⟩ hDnt
    have h10 : (π1, π0) ∈ R := by
      have hmem : (⟨π1, hπ1B'⟩, ⟨π0, hπ0C'⟩) ∈ R' := hR'univ ▸ Set.mem_univ _
      exact hmem
    -- Unpack `(π1, π0) ∈ Sg_𝒜pow²({(π0, π0), (π0, π1), (π1, π1)})` into a Mal'cev term op `p`!
    let W : Set ((I → A) × (I → A)) := {q | ∃ p : (Fin 3 → A) → A, p ∈ 𝒜.clone.ops 3 ∧
      (∀ x y : A, p ![x, x, y] = q.1 (x, y)) ∧ (∀ x y : A, p ![x, y, y] = q.2 (x, y))}
    have hWsub : (𝒜pow.prod 𝒜pow).IsSubuniverse W := fun s qs hqs => by
      choose ps hps_clo h1 h2 using hqs
      refine ⟨fun u => 𝒜.interp s (fun r => ps r u),
        𝒜.clone.comp (σ.arity_pos s) (by decide : 0 < 3) (𝒜.interp_mem_clone s) hps_clo,
        fun x y => by
          change 𝒜.interp s (fun r => ps r ![x, x, y]) = 𝒜.interp s (fun r => (qs r).1 (x, y))
          congr 1; funext r; exact h1 r x y,
        fun x y => by
          change 𝒜.interp s (fun r => ps r ![x, y, y]) = 𝒜.interp s (fun r => (qs r).2 (x, y))
          congr 1; funext r; exact h2 r x y⟩
    have hWgen : ({(π0, π0), (π0, π1), (π1, π1)} : Set ((I → A) × (I → A))) ⊆ W := by
      rintro q (rfl | rfl | rfl)
      · exact ⟨fun u => u 0, 𝒜.clone.proj 0, fun _ _ => rfl, fun _ _ => rfl⟩
      · exact ⟨fun u => u 1, 𝒜.clone.proj 1, fun _ _ => rfl, fun _ _ => rfl⟩
      · exact ⟨fun u => u 2, 𝒜.clone.proj 2, fun _ _ => rfl, fun _ _ => rfl⟩
    obtain ⟨p, hp_clo, hp1, hp2⟩ := (𝒜pow.prod 𝒜pow).sg_min hWsub hWgen h10
    exact ⟨p, hp_clo, fun x y => ⟨hp2 y x, hp1 x y⟩⟩
  have hiii_to_i : (∃ p : (Fin 3 → A) → A, p ∈ 𝒜.clone.ops 3 ∧ IsMalcevOp p) → 𝒜.IsSMFree := by
    rintro ⟨p, hp_clo, hp_mal⟩
    refine ⟨?_, ?_⟩
    · rintro a b ⟨θ, hθsem⟩
      obtain ⟨⟨e, _, _, hec⟩, _, _⟩ := thm_minimaledgesquotients_semilattice hid hMT hθsem
      obtain ⟨pE, hpE_term, hpE_eq⟩ := termOp_restrict_spec (𝒜.sg_isSubuniverse {a, b})
        (FinAlg.mem_clone_iff.mp hp_clo)
      obtain ⟨pQ, hpQ_term, hpQ_eq⟩ := ((𝒜.sgPairAlg a b).quotientHom θ).map_termOp hpE_term
      let pB : (Fin 3 → Bool) → Bool := fun u => e (pQ (fun i => e.symm (u i)))
      have hpB_in : pB ∈ orClone.ops 3 := by
        rw [← hec]
        change (fun q => e.symm (pB (fun i => e (q i)))) ∈
          ((𝒜.sgPairAlg a b).quotient θ).clone.ops 3
        convert FinAlg.mem_clone_iff.mpr hpQ_term using 1; funext q; simp [pB]
      have hpB_mal : IsMalcevOp pB := fun x y => by
        obtain ⟨u, hu⟩ := Quotient.exists_rep (e.symm x)
        obtain ⟨v, hv⟩ := Quotient.exists_rep (e.symm y)
        have hmalQ : ∀ w₁ w₂ : 𝒜.sgPair a b,
            pQ ![Quotient.mk θ.toSetoid w₂, Quotient.mk θ.toSetoid w₁, Quotient.mk θ.toSetoid w₁] =
              Quotient.mk θ.toSetoid w₂ ∧
            pQ ![Quotient.mk θ.toSetoid w₁, Quotient.mk θ.toSetoid w₁, Quotient.mk θ.toSetoid w₂] =
              Quotient.mk θ.toSetoid w₂ := fun w₁ w₂ => by
          have h1 := hpQ_eq ![w₂, w₁, w₁]; have h2 := hpQ_eq ![w₁, w₁, w₂]
          refine ⟨?_, ?_⟩
          · convert h1.symm using 1
            · congr 1; ext i; fin_cases i <;> rfl
            · congr 1; apply Subtype.ext
              change w₂.1 = (pE ![w₂, w₁, w₁]).1
              rw [hpE_eq]
              convert (hp_mal w₁.1 w₂.1).1.symm using 1
              congr 1; funext i; fin_cases i <;> rfl
          · convert h2.symm using 1
            · congr 1; ext i; fin_cases i <;> rfl
            · congr 1; apply Subtype.ext
              change w₂.1 = (pE ![w₁, w₁, w₂]).1
              rw [hpE_eq]
              convert (hp_mal w₁.1 w₂.1).2.symm using 1
              congr 1; funext i; fin_cases i <;> rfl
        have h1 := congrArg e (hmalQ u v).1; have h2 := congrArg e (hmalQ u v).2
        rw [hu, hv, e.apply_symm_apply] at h1 h2
        refine ⟨?_, ?_⟩
        · exact (congrArg (fun q => e (pQ q)) (funext fun i => by fin_cases i <;> rfl)).trans h1
        · exact (congrArg (fun q => e (pQ q)) (funext fun i => by fin_cases i <;> rfl)).trans h2
      -- `orClone` consists solely of monotone ops, contradicting `pB ![false, true, true] = false`
      -- vs `pB ![false, false, true] = true`!
      have hmono_all : ∀ {k : ℕ} {g : (Fin k → Bool) → Bool},
          (FinAlg.ofOp (by decide : 0 < 2) orBoolOp).TermOp k g → FinAlg.IsMonotoneBool g := by
        intro k g ht
        induction ht with
        | proj i => exact fun _ _ hxy hx => hxy i hx
        | @comp s _ _ gs _ ih =>
          cases s; intro u v huv hu
          have h01 : orBoolOp (fun r => gs r u) = (gs (0 : Fin 2) u || gs (1 : Fin 2) u) := rfl
          have h01' : orBoolOp (fun r => gs r v) = (gs (0 : Fin 2) v || gs (1 : Fin 2) v) := rfl
          change orBoolOp (fun r => gs r u) = true at hu
          change orBoolOp (fun r => gs r v) = true
          rw [h01] at hu; rw [h01']
          rcases Bool.or_eq_true _ _ |>.mp hu with h0 | h1
          · rw [ih (0 : Fin 2) u v huv h0]; rfl
          · rw [ih (1 : Fin 2) u v huv h1]; simp
      have hmono : FinAlg.IsMonotoneBool pB := hmono_all (FinAlg.mem_clone_iff.mp hpB_in)
      have htrue : pB ![false, false, true] = true := (hpB_mal false true).2
      have hfalse : pB ![false, true, true] = false := (hpB_mal true false).1
      have hge := hmono ![false, false, true] ![false, true, true]
        (fun i hi => by fin_cases i <;> simp_all) htrue
      rw [hfalse] at hge; exact Bool.noConfusion hge
    · rintro a b ⟨θ, hθmaj⟩
      obtain ⟨⟨e, _, _, hec⟩, _, _⟩ := thm_minimaledgesquotients_majority hid hMT hθmaj
      obtain ⟨pE, hpE_term, hpE_eq⟩ := termOp_restrict_spec (𝒜.sg_isSubuniverse {a, b})
        (FinAlg.mem_clone_iff.mp hp_clo)
      obtain ⟨pQ, hpQ_term, hpQ_eq⟩ := ((𝒜.sgPairAlg a b).quotientHom θ).map_termOp hpE_term
      let pB : (Fin 3 → Bool) → Bool := fun u => e (pQ (fun i => e.symm (u i)))
      have hpB_in : pB ∈ majClone.ops 3 := by
        rw [← hec]
        change (fun q => e.symm (pB (fun i => e (q i)))) ∈
          ((𝒜.sgPairAlg a b).quotient θ).clone.ops 3
        convert FinAlg.mem_clone_iff.mpr hpQ_term using 1; funext q; simp [pB]
      have hmono : FinAlg.IsMonotoneBool pB := (mem_majClone_iff.mp hpB_in).2.1
      have hpB_mal : IsMalcevOp pB := fun x y => by
        obtain ⟨u, hu⟩ := Quotient.exists_rep (e.symm x)
        obtain ⟨v, hv⟩ := Quotient.exists_rep (e.symm y)
        have he1 : pE ![v, u, u] = v := Subtype.ext (by
          change (pE ![v, u, u]).1 = v.1; rw [hpE_eq]
          convert (hp_mal u.1 v.1).1 using 1; congr 1; funext i; fin_cases i <;> rfl)
        have he2 : pE ![u, u, v] = v := Subtype.ext (by
          change (pE ![u, u, v]).1 = v.1; rw [hpE_eq]
          convert (hp_mal u.1 v.1).2 using 1; congr 1; funext i; fin_cases i <;> rfl)
        have h1 := (congrArg e (hpQ_eq ![v, u, u]).symm).trans
          (congrArg (fun z : 𝒜.sgPair a b => e (Quotient.mk θ.toSetoid z)) he1)
        have h2 := (congrArg e (hpQ_eq ![u, u, v]).symm).trans
          (congrArg (fun z : 𝒜.sgPair a b => e (Quotient.mk θ.toSetoid z)) he2)
        refine ⟨?_, ?_⟩
        · dsimp only [pB]; convert h1 using 1
          · congr 1; congr 1; funext i; fin_cases i
            · exact hv.symm
            · exact hu.symm
            · exact hu.symm
          · rw [hv, e.apply_symm_apply]
        · dsimp only [pB]; convert h2 using 1
          · congr 1; congr 1; funext i; fin_cases i
            · exact hu.symm
            · exact hu.symm
            · exact hv.symm
          · rw [hv, e.apply_symm_apply]
      have htrue : pB ![false, false, true] = true := (hpB_mal false true).2
      have hfalse : pB ![false, true, true] = false := (hpB_mal true false).1
      have hge := hmono ![false, false, true] ![false, true, true]
        (fun i hi => by fin_cases i <;> simp_all) htrue
      rw [hfalse] at hge; exact Bool.noConfusion hge
  exact ⟨⟨hi_to_ii, fun h => hiii_to_i (hii_to_iii h)⟩,
    ⟨hii_to_iii, fun h => hi_to_ii (hiii_to_i h)⟩⟩

/-! ### Theorem 6.6 (`thm:as-free`) -/

/-- Theorem 6.6 (`thm:as-free`): for any finite idempotent minimal Taylor algebra `𝒜`, the
following are equivalent:
(i) `𝒜` is `as`-free;
(iii) `𝒜` has a near-unanimity term operation;
(iii') `𝒜` has a majority term operation. -/
theorem thm_as_free {σ : AlgSignature.{u}} {A : Type v} [Finite A] {𝒜 : FinAlg σ A}
    (hid : 𝒜.IsIdempotent) (hMT : 𝒜.IsMinimalTaylor) :
    (𝒜.IsASFree ↔ ∃ (n : ℕ) (f : (Fin n → A) → A), f ∈ 𝒜.clone.ops n ∧ IsNearUnanimity f) ∧
    ((∃ (n : ℕ) (f : (Fin n → A) → A), f ∈ 𝒜.clone.ops n ∧ IsNearUnanimity f) ↔
      ∃ m : (Fin 3 → A) → A, m ∈ 𝒜.clone.ops 3 ∧ IsMajorityOp m) := by
  have hi_to_iiip : 𝒜.IsASFree →
      ∃ m : (Fin 3 → A) → A, m ∈ 𝒜.clone.ops 3 ∧ IsMajorityOp m := by
    rintro ⟨hA, hS⟩
    obtain ⟨f, hf_clo, _, _, _, hf3, _⟩ := thm_unifiededges hid hMT
    refine ⟨f, hf_clo, fun x y => ?_⟩
    have hsing_abs : 𝒜.AbsorbsAny {x} := ((thm_abs_stable hid hMT).2 x).mpr fun b a θ hθ => by
      rcases hθ with hsem | hab
      · exact (hS b a ⟨θ, hsem⟩).elim
      · exact (hA b a ⟨θ, hab⟩).elim
    have hsing3 : 𝒜.Absorbs 3 {x} := (thm_center_abs_singleton hid hMT x).mp hsing_abs
    have hf_x := hf3 {x} hsing3
    exact ⟨hf_x.2 ![x, x, y] fun i j hij => by fin_cases i <;> fin_cases j <;> simp at hij ⊢,
      hf_x.2 ![x, y, x] fun i j hij => by fin_cases i <;> fin_cases j <;> simp at hij ⊢,
      hf_x.2 ![y, x, x] fun i j hij => by fin_cases i <;> fin_cases j <;> simp at hij ⊢⟩
  have hiiip_to_iii : (∃ m : (Fin 3 → A) → A, m ∈ 𝒜.clone.ops 3 ∧ IsMajorityOp m) →
      ∃ (n : ℕ) (f : (Fin n → A) → A), f ∈ 𝒜.clone.ops n ∧ IsNearUnanimity f := by
    rintro ⟨m, hm_clo, hm_maj⟩
    refine ⟨3, m, hm_clo, le_rfl, fun x y i => ?_⟩
    fin_cases i
    · convert (hm_maj x y).2.2 using 1; congr 1; ext j; fin_cases j <;> simp
    · convert (hm_maj x y).2.1 using 1; congr 1; ext j; fin_cases j <;> simp
    · convert (hm_maj x y).1 using 1; congr 1; ext j; fin_cases j <;> simp
  have hiii_to_i : (∃ (n : ℕ) (f : (Fin n → A) → A), f ∈ 𝒜.clone.ops n ∧ IsNearUnanimity f) →
      𝒜.IsASFree := by
    rintro ⟨n, f, hf_clo, hn3, hf_nu⟩
    refine ⟨?_, ?_⟩
    · -- `𝒜.IsAFree`: an affine Mal'cev algebra `(ZMod m; x - y + z)` (`1 < m`) has no NU term op!
      rintro a b ⟨θ, hθab⟩
      obtain ⟨_, _, m, hm1, e, hec⟩ := thm_minimaledgesquotients_abelian hid hMT hθab
      have : Fact (1 < m) := ⟨hm1⟩
      obtain ⟨fE, hfE_term, hfE_eq⟩ := termOp_restrict_spec (𝒜.sg_isSubuniverse {a, b})
        (FinAlg.mem_clone_iff.mp hf_clo)
      obtain ⟨fQ, hfQ_term, hfQ_eq⟩ := ((𝒜.sgPairAlg a b).quotientHom θ).map_termOp hfE_term
      let fZ : (Fin n → ZMod m) → ZMod m := fun u => e (fQ (fun i => e.symm (u i)))
      have hfZ_in : fZ ∈ (FinAlg.ofOp (n := 3) (by decide)
          (fun u : Fin 3 → ZMod m => u 0 - u 1 + u 2)).clone.ops n := by
        rw [← hec]
        change (fun q => e.symm (fZ (fun i => e (q i)))) ∈
          ((𝒜.sgPairAlg a b).quotient θ).clone.ops n
        convert FinAlg.mem_clone_iff.mpr hfQ_term using 1; funext q; simp [fZ]
      obtain ⟨cInt, hcSum, hfZ_eq⟩ := mem_affineMalcev_clone_exists_coeffs hfZ_in
      have hfZ_nu : ∀ (x y : ZMod m) (i : Fin n),
          fZ (Function.update (fun _ => x) i y) = x := fun x y i => by
        obtain ⟨u, hu⟩ := Quotient.exists_rep (e.symm x)
        obtain ⟨v, hv⟩ := Quotient.exists_rep (e.symm y)
        have he1 : fE (Function.update (fun _ => u) i v) = u := Subtype.ext (by
          change (fE (Function.update (fun _ => u) i v)).1 = u.1
          rw [hfE_eq]; convert hf_nu u.1 v.1 i using 1
          congr 1; funext j; by_cases hj : j = i
          · subst hj; simp only [Function.update, ↓reduceDIte]
          · simp only [Function.update, hj, ↓reduceDIte])
        have h1 := (congrArg e (hfQ_eq (Function.update (fun _ => u) i v)).symm).trans
          (congrArg (fun z : 𝒜.sgPair a b => e (Quotient.mk θ.toSetoid z)) he1)
        dsimp only [fZ]
        convert h1 using 1
        · congr 1; congr 1; funext j; by_cases hj : j = i
          · subst hj; simp only [Function.update, ↓reduceDIte]; exact hv.symm
          · simp only [Function.update, hj, ↓reduceDIte]; exact hu.symm
        · rw [hu, e.apply_symm_apply]
      have hc0 : ∀ i : Fin n, (cInt i : ZMod m) = 0 := fun i => by
        have h := hfZ_nu 0 1 i
        rw [hfZ_eq] at h
        rw [Finset.sum_eq_single i] at h
        · simpa [zsmul_eq_mul] using h
        · intro j _ hj; rw [Function.update_of_ne hj, smul_zero]
        · intro h'; exact (h' (Finset.mem_univ i)).elim
      have hsum0 : ((∑ i : Fin n, cInt i : ℤ) : ZMod m) = 0 := by
        rw [show ((∑ i : Fin n, cInt i : ℤ) : ZMod m) = ∑ i : Fin n, (cInt i : ZMod m) from
          map_sum (Int.castRingHom (ZMod m)) cInt Finset.univ]
        exact Finset.sum_eq_zero fun i _ => hc0 i
      rw [hcSum, Int.cast_one] at hsum0
      exact one_ne_zero hsum0
    · -- `𝒜.IsSFree`: `({0, 1}; ∨)` has no NU term operation!
      rintro a b ⟨θ, hθsem⟩
      obtain ⟨⟨e, _, _, hec⟩, _, _⟩ := thm_minimaledgesquotients_semilattice hid hMT hθsem
      obtain ⟨fE, hfE_term, hfE_eq⟩ := termOp_restrict_spec (𝒜.sg_isSubuniverse {a, b})
        (FinAlg.mem_clone_iff.mp hf_clo)
      obtain ⟨fQ, hfQ_term, hfQ_eq⟩ := ((𝒜.sgPairAlg a b).quotientHom θ).map_termOp hfE_term
      let fB : (Fin n → Bool) → Bool := fun u => e (fQ (fun i => e.symm (u i)))
      have hfB_in : fB ∈ orClone.ops n := by
        rw [← hec]
        change (fun q => e.symm (fB (fun i => e (q i)))) ∈
          ((𝒜.sgPairAlg a b).quotient θ).clone.ops n
        convert FinAlg.mem_clone_iff.mpr hfQ_term using 1; funext q; simp [fB]
      have hfB_nu : ∀ (x y : Bool) (i : Fin n),
          fB (Function.update (fun _ => x) i y) = x := fun x y i => by
        obtain ⟨u, hu⟩ := Quotient.exists_rep (e.symm x)
        obtain ⟨v, hv⟩ := Quotient.exists_rep (e.symm y)
        have he1 : fE (Function.update (fun _ => u) i v) = u := Subtype.ext (by
          change (fE (Function.update (fun _ => u) i v)).1 = u.1
          rw [hfE_eq]; convert hf_nu u.1 v.1 i using 1
          congr 1; funext j; by_cases hj : j = i
          · subst hj; simp only [Function.update, ↓reduceDIte]
          · simp only [Function.update, hj, ↓reduceDIte])
        have h1 := (congrArg e (hfQ_eq (Function.update (fun _ => u) i v)).symm).trans
          (congrArg (fun z : 𝒜.sgPair a b => e (Quotient.mk θ.toSetoid z)) he1)
        dsimp only [fB]
        convert h1 using 1
        · congr 1; congr 1; funext j; by_cases hj : j = i
          · subst hj; simp only [Function.update, ↓reduceDIte]; exact hv.symm
          · simp only [Function.update, hj, ↓reduceDIte]; exact hu.symm
        · rw [hu, e.apply_symm_apply]
      have hform : ∀ {k : ℕ} {h : (Fin k → Bool) → Bool},
          (FinAlg.ofOp (by decide : 0 < 2) orBoolOp).TermOp k h →
          ∃ S : Finset (Fin k), S.Nonempty ∧
            ∀ u : Fin k → Bool, h u = decide (∃ i ∈ S, u i = true) := by
        intro k h hh
        induction hh with
        | proj i =>
          refine ⟨{i}, ⟨i, Finset.mem_singleton_self i⟩, fun u => ?_⟩
          cases hu : u i <;> simp [hu]
        | @comp s _ _ gs _ ih =>
          cases s
          obtain ⟨S0, hS0ne, hS0⟩ := ih (0 : Fin 2)
          obtain ⟨S1, hS1ne, hS1⟩ := ih (1 : Fin 2)
          refine ⟨S0 ∪ S1, hS0ne.mono Finset.subset_union_left, fun u => ?_⟩
          change (gs (0 : Fin 2) u || gs (1 : Fin 2) u) = decide (∃ i ∈ S0 ∪ S1, u i = true)
          rw [hS0 u, hS1 u]
          apply Bool.eq_iff_iff.mpr
          simp only [Bool.or_eq_true, decide_eq_true_eq, Finset.mem_union]
          constructor
          · rintro (⟨i, hi, hui⟩ | ⟨i, hi, hui⟩)
            · exact ⟨i, Or.inl hi, hui⟩
            · exact ⟨i, Or.inr hi, hui⟩
          · rintro ⟨i, hi | hi, hui⟩
            · exact Or.inl ⟨i, hi, hui⟩
            · exact Or.inr ⟨i, hi, hui⟩
      obtain ⟨S, ⟨i₀, hi₀⟩, hS⟩ := hform (FinAlg.mem_clone_iff.mp hfB_in)
      have h0 := hfB_nu false true i₀
      rw [hS] at h0
      have htrue : ∃ i ∈ S, Function.update (fun _ => false) i₀ true i = true :=
        ⟨i₀, hi₀, by simp⟩
      simp [htrue] at h0
  exact ⟨⟨fun h => hiiip_to_iii (hi_to_iiip h), hiii_to_i⟩,
    ⟨fun h => hi_to_iiip (hiii_to_i h), hiiip_to_iii⟩⟩

end

end Papers.arxiv_2104_11808
