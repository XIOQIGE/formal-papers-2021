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

public import Papers.arxiv_2104_11808.Section4Edges

import CslibFrontier.Logics.BooleanClone.Classification
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Sets
import Mathlib.Tactic.FinCases

/-!
# Section 4 (Part 4): Edge Transfer, Lemma B.11, and The Connectivity Theorem

Formalizes edge transfer across subalgebras and quotients, Lemma B.11 (`lem:weaklyconnected`), and
Corollary 4.13 (`cor:connected`, The Connectivity Theorem) of *Unifying the Three Algebraic
Approaches to the CSP via Minimal Taylor Algebras*.

## Main results

* `Papers.arxiv_2104_11808.isAbelian_of_iso` and `isAbelian_of_isProjectionAlg`: abelianity
  under isomorphism and for projection algebras.
* `Papers.arxiv_2104_11808.edge_of_restrict` and `edge_of_quotient`: lifting edge witnesses from
  subalgebras and quotients.
* `Papers.arxiv_2104_11808.lem_weaklyconnected` (Lemma B.11): the directed graph formed by the
  edges of any finite idempotent algebra is weakly connected.
* `Papers.arxiv_2104_11808.cor_connected` (Corollary 4.13): The Connectivity Theorem — the
  directed graph formed by the minimal edges of any finite idempotent algebra is weakly connected.

## References

* L. Barto, Z. Brady, A. Bulatov, M. Kozik, D. Zhuk, *Unifying the Three Algebraic Approaches to
  the CSP via Minimal Taylor Algebras*, TheoretiCS 3 (2024), 11361 (arXiv:2104.11808).
-/

public section

namespace Papers.arxiv_2104_11808

open Cslib.Logic

universe u v w

/-! ### Boolean Clone Abelianity Helper for `|A| = 2` -/

private theorem isAbelian_of_boolean_parity_only
    {σ : AlgSignature.{u}} {𝒜 : FinAlg σ Bool} (hid : 𝒜.IsIdempotent)
    (hand : BooleanClone.andOp ∉ 𝒜.clone.toBooleanClone.operations 2)
    (hor : BooleanClone.orOp ∉ 𝒜.clone.toBooleanClone.operations 2)
    (hmaj : Cslib.majority 3 ∉ 𝒜.clone.toBooleanClone.operations 3)
    (hpar : Cslib.parity 3 ∈ 𝒜.clone.toBooleanClone.operations 3) :
    𝒜.IsAbelian := by
  let C := 𝒜.clone.toBooleanClone
  have hmem : ∀ {n : ℕ} {f : (Fin n → Bool) → Bool}, f ∈ C.operations n ↔ f ∈ 𝒜.clone.ops n :=
    fun {_ _} => Iff.rfl
  have hidC : ∀ {n : ℕ} {f : (Fin n → Bool) → Bool}, f ∈ C.operations n →
      ∀ b : Bool, f (fun _ => b) = b :=
    fun hf b => (FinAlg.mem_clone_iff.mp (hmem.mp hf)).idempotent hid b
  have hbin_flip : ∀ {b : (Fin 2 → Bool) → Bool}, b ∈ C.operations 2 →
      b ![true, false] = !(b ![false, true]) := by
    intro b hb
    have hb00 : b ![false, false] = false := by
      convert hidC hb false using 1; congr 1; funext i; fin_cases i <;> rfl
    have hb11 : b ![true, true] = true := by
      convert hidC hb true using 1; congr 1; funext i; fin_cases i <;> rfl
    cases h01 : b ![false, true] <;> cases h10 : b ![true, false]
    · exfalso; apply hand
      have : b = BooleanClone.andOp := by
        funext x; rw [BooleanClone.andOp]
        have hx : x = ![x 0, x 1] := by ext i; fin_cases i <;> rfl
        rw [hx]; cases h0 : x 0 <;> cases h1 : x 1 <;> simp_all
      exact this ▸ hb
    · rfl
    · rfl
    · exfalso; apply hor
      have : b = BooleanClone.orOp := by
        funext x; rw [BooleanClone.orOp]
        have hx : x = ![x 0, x 1] := by ext i; fin_cases i <;> rfl
        rw [hx]; cases h0 : x 0 <;> cases h1 : x 1 <;> simp_all
      exact this ▸ hb
  have hpres : ∀ {n : ℕ} {f : (Fin n → Bool) → Bool}, f ∈ C.operations n →
      ∀ a b c d : Fin n → Bool, (∀ i, xor (a i) (b i) = xor (c i) (d i)) →
      xor (f a) (f b) = xor (f c) (f d) := by
    intro n f hf a b c d habcd
    by_contra hne
    have hn : 0 < n := 𝒜.clone.arity_pos (hmem.mp hf)
    let par3 : (Fin 3 → Bool) → Bool := Cslib.parity 3
    have hpar_eval : ∀ x y z : Bool, par3 ![x, y, z] = xor (xor x y) z := by decide
    let rOp : Bool → Bool → Bool → (Fin 4 → Bool) → Bool := fun ca cb cc v =>
      match ca, cb, cc with
      | false, false, false => v 0
      | true,  true,  true  => v 1
      | false, false, true  => v 2
      | true,  true,  false => par3 ![v 2, v 0, v 1]
      | false, true,  false => v 3
      | true,  false, true  => par3 ![v 3, v 0, v 1]
      | false, true,  true  => par3 ![v 2, v 3, v 0]
      | true,  false, false => par3 ![v 2, v 3, v 1]
    have hrOp_mem : ∀ ca cb cc, rOp ca cb cc ∈ C.operations 4 := by
      intro ca cb cc
      cases ca <;> cases cb <;> cases cc
      · exact C.projection 0
      · exact C.projection 2
      · exact C.projection 3
      · exact C.minor (n := 4) (by decide) (by decide) hpar ![2, 3, 0]
      · exact C.minor (n := 4) (by decide) (by decide) hpar ![2, 3, 1]
      · exact C.minor (n := 4) (by decide) (by decide) hpar ![3, 0, 1]
      · exact C.minor (n := 4) (by decide) (by decide) hpar ![2, 0, 1]
      · exact C.projection 1
    let g : (Fin 4 → Bool) → Bool := fun v => f (fun i => rOp (a i) (b i) (c i) v)
    have hg : g ∈ C.operations 4 := C.comp hn (by decide) hf (fun i => hrOp_mem (a i) (b i) (c i))
    have hga : g ![false, true, false, false] = f a := by
      dsimp only [g]; congr 1; funext i
      cases ha : a i <;> cases hb : b i <;> cases hc : c i <;> simp [rOp, hpar_eval]
    have hgb : g ![false, true, false, true] = f b := by
      dsimp only [g]; congr 1; funext i
      cases ha : a i <;> cases hb : b i <;> cases hc : c i <;> simp [rOp, hpar_eval]
    have hgc : g ![false, true, true, false] = f c := by
      dsimp only [g]; congr 1; funext i
      cases ha : a i <;> cases hb : b i <;> cases hc : c i <;> simp [rOp, hpar_eval]
    have hgd : g ![false, true, true, true] = f d := by
      dsimp only [g]; congr 1; funext i
      have h := habcd i
      cases ha : a i <;> cases hb : b i <;> cases hc : c i <;> cases hd : d i <;>
        (rw [ha, hb, hc, hd] at h; simp [rOp, hpar_eval] at h ⊢)
    have hex_g' : ∃ g' ∈ C.operations 4,
        ∀ x y : Bool, g' ![false, true, x, y] = (x && y) := by
      let flip (b : Bool) (k : Fin 4) : (Fin 4 → Bool) → Bool :=
        if b then fun v => par3 ![v k, v 0, v 1] else fun v => v k
      have hflip : ∀ b k, flip b k ∈ C.operations 4 := fun b k => by
        cases b
        · exact C.projection k
        · exact C.minor (n := 4) (by decide) (by decide) hpar ![k, 0, 1]
      let mkG (fx fy fo : Bool) : (Fin 4 → Bool) → Bool := fun v =>
        let raw := g ![v 0, v 1, flip fx 2 v, flip fy 3 v]
        if fo then par3 ![raw, v 0, v 1] else raw
      have hmkG : ∀ fx fy fo, mkG fx fy fo ∈ C.operations 4 := fun fx fy fo => by
        have hraw : (fun v => g ![v 0, v 1, flip fx 2 v, flip fy 3 v]) ∈ C.operations 4 :=
          C.comp (by decide) (by decide) hg (fun i => by
            fin_cases i
            · exact C.projection 0
            · exact C.projection 1
            · exact hflip fx 2
            · exact hflip fy 3)
        cases fo
        · exact hraw
        · exact C.comp (by decide) (by decide) hpar (fun i => by
            fin_cases i
            · exact hraw
            · exact C.projection 0
            · exact C.projection 1)
      have hmkG_eval : ∀ fx fy fo x y : Bool,
          mkG fx fy fo ![false, true, x, y] =
            xor fo (g ![false, true, xor fx x, xor fy y]) := by
        intro fx fy fo x y
        cases fx <;> cases fy <;> cases fo <;> cases x <;> cases y <;>
          simp [mkG, flip, hpar_eval]
      have hne' : xor (g ![false, true, false, false]) (g ![false, true, false, true]) ≠
          xor (g ![false, true, true, false]) (g ![false, true, true, true]) := by
        rwa [hga, hgb, hgc, hgd]
      -- Purely finite truth-table fact: any 4 bits of odd parity become `x && y` via `fx, fy, fo`
      have hbits : ∀ v00 v01 v10 v11 : Bool, xor v00 v01 ≠ xor v10 v11 →
          ∃ fx fy fo : Bool, ∀ x y : Bool,
            xor fo (match xor fx x, xor fy y with
              | false, false => v00 | false, true => v01
              | true, false => v10 | true, true => v11) = (x && y) := by decide
      obtain ⟨fx, fy, fo, hfo⟩ := hbits _ _ _ _ hne'
      refine ⟨mkG fx fy fo, hmkG fx fy fo, fun x y => ?_⟩
      rw [hmkG_eval]
      have h := hfo x y
      cases h1 : xor fx x <;> cases h2 : xor fy y <;> simpa [h1, h2] using h
    obtain ⟨g', hg', hg'01⟩ := hex_g'
    have hg'10 : ∀ x y : Bool, g' ![true, false, x, y] = (x || y) := by
      have hq1 : g' ![true, false, true, false] = true := by
        have h := hbin_flip (C.minor (n := 2) (by decide) (by decide) hg' ![0, 1, 0, 1])
        have hL : (![false, true] : Fin 2 →
          Bool) ∘ ![0, 1, 0, 1] = ![false, true, false, true] := by
          funext i; fin_cases i <;> rfl
        have hR : (![true, false] : Fin 2 →
          Bool) ∘ ![0, 1, 0, 1] = ![true, false, true, false] := by
          funext i; fin_cases i <;> rfl
        rw [hL, hR, hg'01] at h; exact h
      have hq2 : g' ![true, false, false, true] = true := by
        have h := hbin_flip (C.minor (n := 2) (by decide) (by decide) hg' ![0, 1, 1, 0])
        have hL : (![false, true] : Fin 2 →
          Bool) ∘ ![0, 1, 1, 0] = ![false, true, true, false] := by
          funext i; fin_cases i <;> rfl
        have hR : (![true, false] : Fin 2 →
          Bool) ∘ ![0, 1, 1, 0] = ![true, false, false, true] := by
          funext i; fin_cases i <;> rfl
        rw [hL, hR, hg'01] at h; exact h
      have hq3 : g' ![true, false, true, true] = true := by
        have h := hbin_flip (C.minor (n := 2) (by decide) (by decide) hg' ![0, 1, 0, 0])
        have hL : (![false, true] : Fin 2 →
          Bool) ∘ ![0, 1, 0, 0] = ![false, true, false, false] := by
          funext i; fin_cases i <;> rfl
        have hR : (![true, false] : Fin 2 → Bool) ∘ ![0, 1, 0, 0] = ![true, false, true, true] := by
          funext i; fin_cases i <;> rfl
        rw [hL, hR, hg'01] at h; exact h
      have hq4 : g' ![true, false, false, false] = false := by
        have h := hbin_flip (C.minor (n := 2) (by decide) (by decide) hg' ![0, 1, 1, 1])
        have hL : (![false, true] : Fin 2 → Bool) ∘ ![0, 1, 1, 1] = ![false, true, true, true] := by
          funext i; fin_cases i <;> rfl
        have hR : (![true, false] : Fin 2 →
          Bool) ∘ ![0, 1, 1, 1] = ![true, false, false, false] := by
          funext i; fin_cases i <;> rfl
        rw [hL, hR, hg'01] at h; exact h
      intro x y; cases x <;> cases y <;> assumption
    have hbf : ∀ p : Fin 4 → Fin 2,
        g' (![true, false] ∘ p) = !(g' (![false, true] ∘ p)) :=
      fun p => hbin_flip (C.minor (n := 2) (by decide) (by decide) hg' p)
    have hb1 : g' ![true, true, false, false] = !(g' ![false, false, true, true]) := by
      have h := hbf ![0, 0, 1, 1]
      have h1 : (![true, false] : Fin 2 → Bool) ∘ ![0, 0, 1, 1] = ![true, true, false, false] := by
        funext i; fin_cases i <;> rfl
      have h2 : (![false, true] : Fin 2 → Bool) ∘ ![0, 0, 1, 1] = ![false, false, true, true] := by
        funext i; fin_cases i <;> rfl
      rwa [h1, h2] at h
    have hb2 : g' ![true, true, true, false] = !(g' ![false, false, false, true]) := by
      have h := hbf ![0, 0, 0, 1]
      have h1 : (![true, false] : Fin 2 → Bool) ∘ ![0, 0, 0, 1] = ![true, true, true, false] := by
        funext i; fin_cases i <;> rfl
      have h2 : (![false, true] : Fin 2 → Bool) ∘ ![0, 0, 0, 1] = ![false, false, false, true] := by
        funext i; fin_cases i <;> rfl
      rwa [h1, h2] at h
    have hb3 : g' ![true, true, false, true] = !(g' ![false, false, true, false]) := by
      have h := hbf ![0, 0, 1, 0]
      have h1 : (![true, false] : Fin 2 → Bool) ∘ ![0, 0, 1, 0] = ![true, true, false, true] := by
        funext i; fin_cases i <;> rfl
      have h2 : (![false, true] : Fin 2 → Bool) ∘ ![0, 0, 1, 0] = ![false, false, true, false] := by
        funext i; fin_cases i <;> rfl
      rwa [h1, h2] at h
    have hmaj_eval : ∀ x y z : Bool, Cslib.majority 3 ![x, y, z] =
        ((x && y) || (x && z) || (y && z)) := by decide
    have hEqMaj : ∀ h : (Fin 3 → Bool) → Bool, h ∈ C.operations 3 →
        (∀ x y z : Bool, h ![x, y, z] = ((x && y) || (x && z) || (y && z))) → False := by
      intro h hh heq
      apply hmaj
      have : h = Cslib.majority 3 := by
        funext v
        have hv : v = ![v 0, v 1, v 2] := by funext i; fin_cases i <;> rfl
        rw [hv, heq, hmaj_eval]
      exact this ▸ hh
    have h0000 : g' ![false, false, false, false] = false := by
      convert hidC hg' false using 1; congr 1; funext i; fin_cases i <;> rfl
    have h1111 : g' ![true, true, true, true] = true := by
      convert hidC hg' true using 1; congr 1; funext i; fin_cases i <;> rfl
    cases h1 : g' ![false, false, true, true]
    · have h1' : g' ![true, true, false, false] = true := by simpa [h1] using hb1
      exact hEqMaj _ (C.minor (n := 3) (by decide) (by decide) hg' ![0, 1, 2, 2]) fun x y z => by
        have hev : (![x, y, z] : Fin 3 → Bool) ∘ ![0, 1, 2, 2] = ![x, y, z, z] := by
          funext i; fin_cases i <;> rfl
        rw [hev]; cases x <;> cases y <;> cases z <;> simp [hg'01, hg'10, h0000, h1111, h1, h1']
    · cases h2 : g' ![false, false, false, true]
      · have h2' : g' ![true, true, true, false] = true := by simpa [h2] using hb2
        exact hEqMaj _ (C.minor (n := 3) (by decide) (by decide) hg' ![0, 1, 1, 2]) fun x y z => by
          have hev : (![x, y, z] : Fin 3 → Bool) ∘ ![0, 1, 1, 2] = ![x, y, y, z] := by
            funext i; fin_cases i <;> rfl
          rw [hev]; cases x <;> cases y <;> cases z <;> simp [hg'01, hg'10, h0000, h1111, h2, h2']
      · cases h3 : g' ![false, false, true, false]
        · have h3' : g' ![true, true, false, true] = true := by simpa [h3] using hb3
          exact hEqMaj _ (C.minor (n :=
            3) (by decide) (by decide) hg' ![0, 1, 2, 1]) fun x y z => by
            have hev : (![x, y, z] : Fin 3 → Bool) ∘ ![0, 1, 2, 1] = ![x, y, z, y] := by
              funext i; fin_cases i <;> rfl
            rw [hev]; cases x <;> cases y <;> cases z <;> simp [hg'01, hg'10, h0000, h1111, h3, h3']
        · have h1' : g' ![true, true, false, false] = false := by simpa [h1] using hb1
          have h2' : g' ![true, true, true, false] = false := by simpa [h2] using hb2
          have h3' : g' ![true, true, false, true] = false := by simpa [h3] using hb3
          let m4 : (Fin 3 → Bool) → Bool := fun v => par3 ![g' (v ∘ ![0, 0, 1, 2]), v 1, v 2]
          have hm4 : m4 ∈ C.operations 3 := C.comp (by decide) (by decide) hpar (fun i => by
            fin_cases i
            · exact C.minor (n := 3) (by decide) (by decide) hg' ![0, 0, 1, 2]
            · exact C.projection 1
            · exact C.projection 2)
          exact hEqMaj m4 hm4 fun x y z => by
            have hev : (![x, y, z] : Fin 3 → Bool) ∘ ![0, 0, 1, 2] = ![x, x, y, z] := by
              ext i; fin_cases i <;> rfl
            dsimp only [m4]; rw [hev]
            cases x <;> cases y <;> cases z <;>
              simp [hpar_eval, h0000, h1111, h1, h1', h2, h2', h3, h3']
  refine ⟨{ rel := fun p q => xor p.1 p.2 = xor q.1 q.2
            iseqv := ⟨fun _ => rfl, fun h => h.symm, fun h1 h2 => h1.trans h2⟩
            compat := fun op xs ys hxy =>
              hpres (hmem.mpr (𝒜.interp_mem_clone op))
                (fun i => (xs i).1) (fun i => (xs i).2)
                (fun i => (ys i).1) (fun i => (ys i).2) hxy },
    fun a b => by cases a <;> cases b <;> rfl,
    fun a b c h => by cases a <;> cases b <;> cases c <;> simp_all⟩

/-! ### Edge Transfer Helpers (Subalgebras, Isomorphisms, Quotients) -/

/-- Any algebra isomorphic to an abelian algebra is abelian. -/
theorem isAbelian_of_iso {σ : AlgSignature.{u}} {A : Type v} {B : Type w}
    {𝒜 : FinAlg σ A} {ℬ : FinAlg σ B}
    (e : 𝒜.Iso ℬ) (hab : ℬ.IsAbelian) : 𝒜.IsAbelian := by
  obtain ⟨θ, hdiag, hblock⟩ := hab
  refine ⟨{ rel := fun p q => θ.rel (e.toEquiv p.1, e.toEquiv p.2) (e.toEquiv q.1, e.toEquiv q.2)
            iseqv := ⟨fun p => θ.iseqv.refl _, fun h => θ.iseqv.symm h,
              fun h1 h2 => θ.iseqv.trans h1 h2⟩
            compat := fun op xs ys hxy => by
              change θ.rel (e.toEquiv (𝒜.interp op _), e.toEquiv (𝒜.interp op _))
                (e.toEquiv (𝒜.interp op _), e.toEquiv (𝒜.interp op _))
              rw [e.map_interp, e.map_interp, e.map_interp, e.map_interp]
              exact θ.compat op (fun i => (e.toEquiv (xs i).1, e.toEquiv (xs i).2))
                (fun i => (e.toEquiv (ys i).1, e.toEquiv (ys i).2)) hxy },
    fun a b => hdiag (e.toEquiv a) (e.toEquiv b),
    fun a b c h => e.toEquiv.injective (hblock _ _ _ h)⟩

/-- Any projection algebra is abelian. -/
theorem isAbelian_of_isProjectionAlg {σ : AlgSignature.{u}} {A : Type v} {𝒜 : FinAlg σ A}
    (hproj : 𝒜.IsProjectionAlg) : 𝒜.IsAbelian := by
  refine ⟨{ rel := fun p q => p = q ∨ (p.1 = p.2 ∧ q.1 = q.2)
            iseqv := ⟨fun _ => Or.inl rfl,
              by
                rintro p q (rfl | ⟨h1, h2⟩)
                · exact Or.inl rfl
                · exact Or.inr ⟨h2, h1⟩,
              by
                rintro p q r (rfl | ⟨h1, h2⟩) (rfl | ⟨h3, h4⟩)
                · exact Or.inl rfl
                · exact Or.inr ⟨h3, h4⟩
                · exact Or.inr ⟨h1, h2⟩
                · exact Or.inr ⟨h1, h4⟩⟩
            compat := fun op xs ys hxy => by
              obtain ⟨i, hi⟩ := hproj op
              have h1 : 𝒜.interp op (fun j => (xs j).1) = (xs i).1 := hi _
              have h2 : 𝒜.interp op (fun j => (xs j).2) = (xs i).2 := hi _
              have h3 : 𝒜.interp op (fun j => (ys j).1) = (ys i).1 := hi _
              have h4 : 𝒜.interp op (fun j => (ys j).2) = (ys i).2 := hi _
              change (𝒜.interp op _, 𝒜.interp op _) = (𝒜.interp op _, 𝒜.interp op _) ∨
                (𝒜.interp op _ = 𝒜.interp op _ ∧ 𝒜.interp op _ = 𝒜.interp op _)
              rw [h1, h2, h3, h4]
              exact hxy i },
    fun a b => Or.inr ⟨rfl, rfl⟩,
    fun a b c h => by
      rcases h with h | ⟨h1, _⟩
      · exact (congrArg Prod.fst h).trans (congrArg Prod.snd h).symm
      · exact h1⟩

/-- Helper: `Sg_ℬ(a, b)` inside a subalgebra `ℬ = 𝒜.restrict S hS` coincides as a subset of `A`
with `Sg_𝒜(a, b)`. -/
theorem sgPair_restrict_val {σ : AlgSignature.{u}} {A : Type v} {𝒜 : FinAlg σ A}
    {S : Set A} (hS : 𝒜.IsSubuniverse S) (a b : S) :
    Subtype.val '' (𝒜.restrict S hS).sgPair a b = 𝒜.sgPair a.1 b.1 := by
  ext x
  simp only [Set.mem_image]
  constructor
  · rintro ⟨⟨y, hyS⟩, hy, rfl⟩
    have hy' : (⟨y, hyS⟩ : S) ∈ (𝒜.restrict S hS).Sg (Set.range (![a, b] : Fin 2 → S)) := by
      rw [range_pair_eq]; exact hy
    obtain ⟨f, hf, hfy⟩ := ((𝒜.restrict S hS).mem_sg_range_iff (by decide) ![a, b] _).mp hy'
    obtain ⟨g, hg, hgeq⟩ := 𝒜.termOp_of_restrict hS (FinAlg.mem_clone_iff.mp hf)
    change y ∈ 𝒜.Sg {a.1, b.1}
    rw [← range_pair_eq, 𝒜.mem_sg_range_iff (by decide)]
    refine ⟨g, FinAlg.mem_clone_iff.mpr hg, ?_⟩
    have h := congrArg Subtype.val hfy
    rw [hgeq] at h
    convert h using 1; congr 1; funext i; fin_cases i <;> rfl
  · intro hx
    have hsub : 𝒜.sgPair a.1 b.1 ⊆ S :=
      𝒜.sg_min hS (by
        intro z hz
        rcases hz with rfl | rfl
        · exact a.2
        · exact b.2)
    have hxS : x ∈ S := hsub hx
    refine ⟨⟨x, hxS⟩, ?_, rfl⟩
    have hx' : x ∈ 𝒜.Sg (Set.range (![a.1, b.1] : Fin 2 → A)) := by
      rw [range_pair_eq]; exact hx
    obtain ⟨g, hg, hgx⟩ := (𝒜.mem_sg_range_iff (by decide) ![a.1, b.1] x).mp hx'
    have hf := 𝒜.termOp_restrict_exists hS (FinAlg.mem_clone_iff.mp hg)
    change (⟨x, hxS⟩ : S) ∈ (𝒜.restrict S hS).Sg {a, b}
    rw [← range_pair_eq, (𝒜.restrict S hS).mem_sg_range_iff (by decide)]
    refine ⟨_, FinAlg.mem_clone_iff.mpr hf, Subtype.ext ?_⟩
    dsimp only; convert hgx using 1; congr 1; funext i; fin_cases i <;> rfl

/-- Helper: `θ.IsProper` iff `∃ x y, ¬ θ.rel x y`. -/
theorem isProper_iff_exists_not_rel {σ : AlgSignature.{u}} {A : Type v} {𝒜 : FinAlg σ A}
    {θ : 𝒜.Congruence} : θ.IsProper ↔ ∃ x y : A, ¬ θ.rel x y := by
  constructor
  · intro hp
    by_contra hall; push Not at hall
    apply hp; apply FinAlg.Congruence.ext; funext x y
    exact propext ⟨fun _ => trivial, fun _ => hall x y⟩
  · rintro ⟨x, y, hxy⟩ htop
    exact hxy (by rw [htop]; trivial)

/-- Transfer an edge witness (and optional minimality/maximality witness) from a subalgebra
`𝒜.restrict S hS` back to `𝒜`. -/
theorem edge_of_restrict {σ : AlgSignature.{u}} {A : Type v} {𝒜 : FinAlg σ A}
    {S : Set A} (hS : 𝒜.IsSubuniverse S) {a b : S}
    {θ : ((𝒜.restrict S hS).sgPairAlg a b).Congruence}
    (hedge : (𝒜.restrict S hS).IsEdgeWitness a b θ) :
    ∃ θ' : (𝒜.sgPairAlg a.1 b.1).Congruence, 𝒜.IsEdgeWitness a.1 b.1 θ' ∧
      ((𝒜.restrict S hS).IsMinimalWitness a b θ → 𝒜.IsMinimalWitness a.1 b.1 θ') ∧
      (θ.IsMaximal → θ'.IsMaximal) := by
  let ℬ := 𝒜.restrict S hS
  have hsub : 𝒜.sgPair a.1 b.1 ⊆ S :=
    𝒜.sg_min hS (by
      intro z hz
      rcases hz with rfl | rfl
      · exact a.2
      · exact b.2)
  have hmem_iff : ∀ x : S, x ∈ ℬ.sgPair a b ↔ x.1 ∈ 𝒜.sgPair a.1 b.1 := fun x => by
    rw [← sgPair_restrict_val hS a b]
    exact ⟨fun hx => ⟨x, hx, rfl⟩, fun ⟨y, hy, hyx⟩ => (Subtype.ext hyx) ▸ hy⟩
  let e : (ℬ.sgPair a b) ≃ (𝒜.sgPair a.1 b.1) :=
    { toFun := fun x => ⟨x.1.1, (hmem_iff x.1).mp x.2⟩
      invFun := fun y => ⟨⟨y.1, hsub y.2⟩, (hmem_iff ⟨y.1, hsub y.2⟩).mpr y.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let θ' : (𝒜.sgPairAlg a.1 b.1).Congruence :=
    { rel := fun x y => θ.rel (e.symm x) (e.symm y)
      iseqv := ⟨fun x => θ.iseqv.refl _, fun h => θ.iseqv.symm h, fun h1 h2 => θ.iseqv.trans h1 h2⟩
      compat := fun op xs ys hxy => θ.compat op (fun i => e.symm (xs i))
        (fun i => e.symm (ys i)) hxy }
  have hproper : θ.IsProper → θ'.IsProper := fun hp => by
    obtain ⟨x, y, hxy⟩ := isProper_iff_exists_not_rel.mp hp
    exact isProper_iff_exists_not_rel.mpr ⟨e x, e y, hxy⟩
  have hmax : θ.IsMaximal → θ'.IsMaximal := fun ⟨hp, hm⟩ => by
    refine ⟨hproper hp, fun ψ hlt => ?_⟩
    let ψ₀ : (ℬ.sgPairAlg a b).Congruence :=
      { rel := fun x y => ψ.rel (e x) (e y)
        iseqv := ⟨fun x => ψ.iseqv.refl _, fun h => ψ.iseqv.symm h,
          fun h1 h2 => ψ.iseqv.trans h1 h2⟩
        compat := fun op xs ys hxy => ψ.compat op (fun i => e (xs i)) (fun i => e (ys i)) hxy }
    have hlt₀ : θ < ψ₀ := by
      refine ⟨fun x y h => hlt.1 (e x) (e y) h, fun hle => hlt.2 fun x y h => ?_⟩
      exact hle (e.symm x) (e.symm y) h
    have htop₀ := hm ψ₀ hlt₀
    apply FinAlg.Congruence.ext; funext x y
    exact propext ⟨fun _ => trivial, fun _ => by
      have h : ψ₀.rel (e.symm x) (e.symm y) := by rw [htop₀]; trivial
      exact h⟩
  let qEquiv : Quotient θ'.toSetoid ≃ Quotient θ.toSetoid :=
    { toFun := Quotient.lift (fun x => Quotient.mk θ.toSetoid (e.symm x))
        (fun _ _ h => Quotient.sound h)
      invFun := Quotient.lift (fun x => Quotient.mk θ'.toSetoid (e x))
        (fun _ _ h => Quotient.sound h)
      left_inv := fun q => by induction q using Quotient.ind with | _ x => rfl
      right_inv := fun q => by induction q using Quotient.ind with | _ x => rfl }
  let qiso : ((𝒜.sgPairAlg a.1 b.1).quotient θ').Iso ((ℬ.sgPairAlg a b).quotient θ) :=
    { toEquiv := qEquiv
      map_interp := fun op qs => by
        choose xs hxs using fun i => Quotient.exists_rep (qs i)
        have hqeq : qs = fun i => Quotient.mk θ'.toSetoid (xs i) := funext fun i => (hxs i).symm
        rw [hqeq, FinAlg.quotient_interp_mk]
        exact (FinAlg.quotient_interp_mk (ℬ.sgPairAlg a b) θ op (fun i => e.symm (xs i))).symm }
  have hedge' : 𝒜.IsEdgeWitness a.1 b.1 θ' := by
    have he_val : ∀ z : 𝒜.sgPair a.1 b.1, (e.symm z).1.1 = z.1 := fun z =>
      congrArg Subtype.val (e.apply_symm_apply z)
    have hrel_subst : ∀ {x₁ x₂ y₁ y₂ : ℬ.sgPair a b}, x₁.1.1 = x₂.1.1 → y₁.1.1 = y₂.1.1 →
        θ.rel x₂ y₂ → θ.rel x₁ y₁ := fun hx hy h => by
      rw [Subtype.ext (Subtype.ext hx), Subtype.ext (Subtype.ext hy)]; exact h
    rcases hedge with ⟨hp, f, hf, h1, h2, h3, h4⟩ | ⟨hp, m, hm, hmaj⟩ | ⟨hp, hab⟩
    · obtain ⟨g, hg, hgeq⟩ := 𝒜.termOp_of_restrict hS (FinAlg.mem_clone_iff.mp hf)
      have hge : ∀ u v : S, g ![u.1, v.1] = (f ![u, v]).1 := fun u v => by
        have h := (hgeq ![u, v]).symm
        convert h using 1; congr 1; funext i; fin_cases i <;> rfl
      refine Or.inl ⟨hproper hp, g, FinAlg.mem_clone_iff.mpr hg, ?_, ?_, ?_, ?_⟩
      · exact hrel_subst ((he_val _).trans (hge a a)) (he_val _) h1
      · exact hrel_subst ((he_val _).trans (hge a b)) (he_val _) h2
      · exact hrel_subst ((he_val _).trans (hge b a)) (he_val _) h3
      · exact hrel_subst ((he_val _).trans (hge b b)) (he_val _) h4
    · obtain ⟨g, hg, hgeq⟩ := 𝒜.termOp_of_restrict hS (FinAlg.mem_clone_iff.mp hm)
      have hge : ∀ u v w : S, g ![u.1, v.1, w.1] = (m ![u, v, w]).1 := fun u v w => by
        have h := (hgeq ![u, v, w]).symm
        convert h using 1; congr 1; funext i; fin_cases i <;> rfl
      refine Or.inr (Or.inl ⟨hproper hp, g, FinAlg.mem_clone_iff.mpr hg, fun x y hx hy => ?_⟩)
      have h1 := hmaj (e.symm x) (e.symm y)
        (by
          rcases hx with h | h
          · exact Or.inl (Subtype.ext ((he_val x).trans h))
          · exact Or.inr (Subtype.ext ((he_val x).trans h)))
        (by
          rcases hy with h | h
          · exact Or.inl (Subtype.ext ((he_val y).trans h))
          · exact Or.inr (Subtype.ext ((he_val y).trans h)))
      have hx' : (e.symm x).1.1 = x.1 := he_val x
      have hy' : (e.symm y).1.1 = y.1 := he_val y
      have h1g : g ![x.1, x.1, y.1] = (m ![(e.symm x).1, (e.symm x).1, (e.symm y).1]).1 := by
        rw [← hx', ← hy']; exact hge _ _ _
      have h2g : g ![x.1, y.1, x.1] = (m ![(e.symm x).1, (e.symm y).1, (e.symm x).1]).1 := by
        rw [← hx', ← hy']; exact hge _ _ _
      have h3g : g ![y.1, x.1, x.1] = (m ![(e.symm y).1, (e.symm x).1, (e.symm x).1]).1 := by
        rw [← hx', ← hy']; exact hge _ _ _
      refine ⟨?_, ?_, ?_⟩
      · exact hrel_subst ((he_val _).trans h1g) rfl h1.1
      · exact hrel_subst ((he_val _).trans h2g) rfl h1.2.1
      · exact hrel_subst ((he_val _).trans h3g) rfl h1.2.2
    · exact Or.inr (Or.inr ⟨hproper hp, isAbelian_of_iso qiso hab⟩)
  refine ⟨θ', hedge', fun ⟨hmx, hmin⟩ => ⟨hmax hmx, fun a' b' ha' hb' => ?_⟩, hmax⟩
  have h := hmin (e.symm a') (e.symm b') ha' hb'
  calc 𝒜.sgPair a'.1 b'.1
      = Subtype.val '' ℬ.sgPair (e.symm a').1 (e.symm b').1 :=
          (sgPair_restrict_val hS (e.symm a').1 (e.symm b').1).symm
    _ = Subtype.val '' ℬ.sgPair a b := congrArg (Set.image Subtype.val) h
    _ = 𝒜.sgPair a.1 b.1 := sgPair_restrict_val hS a b

/-- Pull back a maximal-congruence edge witness from a quotient `𝒜 / α` to `𝒜`. -/
theorem edge_of_quotient {σ : AlgSignature.{u}} {A : Type v} {𝒜 : FinAlg σ A}
    (α : 𝒜.Congruence) {a b : A}
    {θ : ((𝒜.quotient α).sgPairAlg (Quotient.mk α.toSetoid a)
      (Quotient.mk α.toSetoid b)).Congruence}
    (hedge : (𝒜.quotient α).IsEdgeWitness (Quotient.mk α.toSetoid a)
      (Quotient.mk α.toSetoid b) θ) :
    ∃ θ' : (𝒜.sgPairAlg a b).Congruence, 𝒜.IsEdgeWitness a b θ' ∧
      (θ.IsMaximal → θ'.IsMaximal) := by
  let ℬ := 𝒜.quotient α
  let q : 𝒜.Hom ℬ := 𝒜.quotientHom α
  have hq_mem : ∀ x : 𝒜.sgPair a b, q.toFun x.1 ∈ ℬ.sgPair (q.toFun a) (q.toFun b) := by
    intro x
    have hx : x.1 ∈ 𝒜.Sg (Set.range (![a, b] : Fin 2 → A)) := by
      rw [range_pair_eq]; exact x.2
    obtain ⟨f, hf, hfx⟩ := (𝒜.mem_sg_range_iff (by decide) ![a, b] x.1).mp hx
    obtain ⟨h, hh, hheq⟩ := q.map_termOp (FinAlg.mem_clone_iff.mp hf)
    change q.toFun x.1 ∈ ℬ.Sg {q.toFun a, q.toFun b}
    rw [← range_pair_eq, ℬ.mem_sg_range_iff (by decide)]
    refine ⟨h, FinAlg.mem_clone_iff.mpr hh, ?_⟩
    rw [← hfx, hheq]
    congr 1; funext i; fin_cases i <;> rfl
  let qSub : (𝒜.sgPairAlg a b).Hom (ℬ.sgPairAlg (q.toFun a) (q.toFun b)) :=
    { toFun := fun x => ⟨q.toFun x.1, hq_mem x⟩
      map_interp := fun op xs => Subtype.ext (q.map_interp op (fun i => (xs i).1)) }
  have hq_lift : ∀ {n : ℕ} {f : (Fin n → Quotient α.toSetoid) → Quotient α.toSetoid},
      ℬ.TermOp n f → ∃ g : (Fin n → A) →
        A, 𝒜.TermOp n g ∧ ∀ z, q.toFun (g z) = f (q.toFun ∘ z) := by
    intro n f hf
    induction hf with
    | proj i => exact ⟨fun z => z i, FinAlg.TermOp.proj i, fun _ => rfl⟩
    | comp op hn hs ih =>
      choose gs hgs hgeq using ih
      refine ⟨fun z => 𝒜.interp op (fun i => gs i z), FinAlg.TermOp.comp op hn hgs, fun z => ?_⟩
      rw [q.map_interp]; congr 1; funext i; exact hgeq i z
  have hqSub_surj : Function.Surjective qSub.toFun := by
    intro y
    have hy : y.1 ∈ ℬ.Sg (Set.range (![q.toFun a, q.toFun b] : Fin 2 → Quotient α.toSetoid)) := by
      rw [range_pair_eq]; exact y.2
    obtain ⟨h, hh, hhy⟩ := (ℬ.mem_sg_range_iff (by decide) ![q.toFun a, q.toFun b] y.1).mp hy
    obtain ⟨g, hg, hgeq⟩ := hq_lift (FinAlg.mem_clone_iff.mp hh)
    have hmem : g ![a, b] ∈ 𝒜.sgPair a b :=
      (𝒜.sg_isSubuniverse _).termOp hg (fun i => by
        fin_cases i <;> first | exact 𝒜.left_mem_sgPair a b | exact 𝒜.right_mem_sgPair a b)
    refine ⟨⟨g ![a, b], hmem⟩, Subtype.ext ?_⟩
    change q.toFun (g ![a, b]) = y.1
    rw [hgeq]
    convert hhy using 1; congr 1; ext i; fin_cases i <;> rfl
  let θ' : (𝒜.sgPairAlg a b).Congruence :=
    { rel := fun x y => θ.rel (qSub.toFun x) (qSub.toFun y)
      iseqv := ⟨fun x => θ.iseqv.refl _, fun h => θ.iseqv.symm h, fun h1 h2 => θ.iseqv.trans h1 h2⟩
      compat := fun op xs ys hxy => by
        rw [qSub.map_interp, qSub.map_interp]
        exact θ.compat op (fun i => qSub.toFun (xs i)) (fun i => qSub.toFun (ys i)) hxy }
  have hproper : θ.IsProper → θ'.IsProper := fun hp => by
    obtain ⟨y₁, y₂, h⟩ := isProper_iff_exists_not_rel.mp hp
    obtain ⟨x₁, rfl⟩ := hqSub_surj y₁
    obtain ⟨x₂, rfl⟩ := hqSub_surj y₂
    exact isProper_iff_exists_not_rel.mpr ⟨x₁, x₂, h⟩
  let fwd : Quotient θ'.toSetoid → Quotient θ.toSetoid :=
    Quotient.lift (fun x => Quotient.mk θ.toSetoid (qSub.toFun x)) (fun _ _ h => Quotient.sound h)
  have hfwd_bij : Function.Bijective fwd := by
    constructor
    · intro u v huv
      induction u using Quotient.ind with | _ x =>
      induction v using Quotient.ind with | _ y =>
      change Quotient.mk θ.toSetoid (qSub.toFun x) = Quotient.mk θ.toSetoid (qSub.toFun y) at huv
      exact Quotient.sound (@Quotient.exact _ θ.toSetoid _ _ huv)
    · intro w
      induction w using Quotient.ind with | _ y =>
      obtain ⟨x, rfl⟩ := hqSub_surj y
      exact ⟨Quotient.mk θ'.toSetoid x, rfl⟩
  let qiso : ((𝒜.sgPairAlg a b).quotient θ').Iso
      ((ℬ.sgPairAlg (q.toFun a) (q.toFun b)).quotient θ) :=
    { toEquiv := Equiv.ofBijective fwd hfwd_bij
      map_interp := fun op qs => by
        choose xs hxs using fun i => Quotient.exists_rep (qs i)
        have hqeq : qs = fun i => Quotient.mk θ'.toSetoid (xs i) := funext fun i => (hxs i).symm
        rw [hqeq, FinAlg.quotient_interp_mk]
        change Quotient.mk θ.toSetoid (qSub.toFun ((𝒜.sgPairAlg a b).interp op xs)) =
          ((ℬ.sgPairAlg (q.toFun a) (q.toFun b)).quotient θ).interp op
            (fun i => Quotient.mk θ.toSetoid (qSub.toFun (xs i)))
        rw [qSub.map_interp]
        exact (FinAlg.quotient_interp_mk (ℬ.sgPairAlg (q.toFun a) (q.toFun b)) θ op
          (fun i => qSub.toFun (xs i))).symm }
  have hmax : θ.IsMaximal → θ'.IsMaximal := fun ⟨hp, hm⟩ => by
    refine ⟨hproper hp, fun ψ hlt => ?_⟩
    let ψB : (ℬ.sgPairAlg (q.toFun a) (q.toFun b)).Congruence :=
      { rel := fun y₁ y₂ => ∃ x₁ x₂, qSub.toFun x₁ = y₁ ∧ qSub.toFun x₂ = y₂ ∧ ψ.rel x₁ x₂
        iseqv := ⟨fun y => by
            obtain ⟨x, rfl⟩ := hqSub_surj y
            exact ⟨x, x, rfl, rfl, ψ.iseqv.refl x⟩,
          by rintro _ _ ⟨x₁, x₂, rfl, rfl, h⟩; exact ⟨x₂, x₁, rfl, rfl, ψ.iseqv.symm h⟩,
          by
            rintro _ _ _ ⟨x₁, x₂, rfl, h2, h12⟩ ⟨x₂', x₃, h2', rfl, h23⟩
            have hker : θ'.rel x₂ x₂' := by
              change θ.rel (qSub.toFun x₂) (qSub.toFun x₂')
              rw [h2, h2']; exact θ.iseqv.refl _
            exact ⟨x₁, x₃, rfl, rfl, ψ.iseqv.trans h12 (ψ.iseqv.trans (hlt.1 _ _ hker) h23)⟩⟩
        compat := fun op ys₁ ys₂ hys => by
          choose xs₁ xs₂ h1 h2 hrel using hys
          refine ⟨(𝒜.sgPairAlg a b).interp op xs₁, (𝒜.sgPairAlg a b).interp op xs₂, ?_, ?_,
            ψ.compat op xs₁ xs₂ hrel⟩
          · rw [qSub.map_interp]; congr 1; funext i; exact h1 i
          · rw [qSub.map_interp]; congr 1; funext i; exact h2 i }
    have hltB : θ < ψB := by
      refine ⟨fun y₁ y₂ h => ?_, fun hle => hlt.2 fun x₁ x₂ h => hle _ _ ⟨x₁, x₂, rfl, rfl, h⟩⟩
      obtain ⟨x₁, rfl⟩ := hqSub_surj y₁
      obtain ⟨x₂, rfl⟩ := hqSub_surj y₂
      exact ⟨x₁, x₂, rfl, rfl, hlt.1 _ _ h⟩
    have htopB := hm ψB hltB
    apply FinAlg.Congruence.ext; funext x₁ x₂
    refine propext ⟨fun _ => trivial, fun _ => ?_⟩
    have hB : ψB.rel (qSub.toFun x₁) (qSub.toFun x₂) := by rw [htopB]; trivial
    obtain ⟨u₁, u₂, hu1, hu2, hrel⟩ := hB
    have h1 : θ'.rel x₁ u₁ := by change θ.rel _ _; rw [hu1]; exact θ.iseqv.refl _
    have h2 : θ'.rel u₂ x₂ := by change θ.rel _ _; rw [hu2]; exact θ.iseqv.refl _
    exact ψ.iseqv.trans (hlt.1 _ _ h1) (ψ.iseqv.trans hrel (hlt.1 _ _ h2))
  have hedge' : 𝒜.IsEdgeWitness a b θ' := by
    have hrel_subst : ∀ {x₁ x₂ y₁ y₂ : ℬ.sgPair (q.toFun a) (q.toFun b)},
        x₁.1 = x₂.1 → y₁.1 = y₂.1 → θ.rel x₂ y₂ → θ.rel x₁ y₁ := fun hx hy h => by
      rw [Subtype.ext hx, Subtype.ext hy]; exact h
    rcases hedge with ⟨hp, f, hf, h1, h2, h3, h4⟩ | ⟨hp, m, hm, hmaj⟩ | ⟨hp, hab⟩
    · obtain ⟨g, hg, hgeq⟩ := hq_lift (FinAlg.mem_clone_iff.mp hf)
      have hge : ∀ u v : A, q.toFun (g ![u, v]) = f ![q.toFun u, q.toFun v] := fun u v => by
        rw [hgeq]; congr 1; ext i; fin_cases i <;> rfl
      refine Or.inl ⟨hproper hp, g, FinAlg.mem_clone_iff.mpr hg, ?_, ?_, ?_, ?_⟩
      · exact hrel_subst (hge a a) rfl h1
      · exact hrel_subst (hge a b) rfl h2
      · exact hrel_subst (hge b a) rfl h3
      · exact hrel_subst (hge b b) rfl h4
    · obtain ⟨g, hg, hgeq⟩ := hq_lift (FinAlg.mem_clone_iff.mp hm)
      have hge : ∀ u v w : A, q.toFun (g ![u, v, w]) = m ![q.toFun u, q.toFun v, q.toFun w] :=
        fun u v w => by rw [hgeq]; congr 1; funext i; fin_cases i <;> rfl
      refine Or.inr (Or.inl ⟨hproper hp, g, FinAlg.mem_clone_iff.mpr hg, fun x y hx hy => ?_⟩)
      have h1 := hmaj (qSub.toFun x) (qSub.toFun y)
        (by
          rcases hx with h | h
          · exact Or.inl (congrArg q.toFun h)
          · exact Or.inr (congrArg q.toFun h))
        (by
          rcases hy with h | h
          · exact Or.inl (congrArg q.toFun h)
          · exact Or.inr (congrArg q.toFun h))
      refine ⟨?_, ?_, ?_⟩
      · exact hrel_subst (hge x.1 x.1 y.1) rfl h1.1
      · exact hrel_subst (hge x.1 y.1 x.1) rfl h1.2.1
      · exact hrel_subst (hge y.1 x.1 x.1) rfl h1.2.2
    · exact Or.inr (Or.inr ⟨hproper hp, isAbelian_of_iso qiso hab⟩)
  exact ⟨θ', hedge', hmax⟩

/-! ### Lemma B.11 and Corollary 4.13: The Connectivity Theorem -/

/-- Helper: when `Sg_ℬ(a, b) = Set.univ`, `Sg_ℬ(a, b) / ⊥ ≃ ℬ`. -/
private noncomputable def sgPairQuotBotIso {σ : AlgSignature.{u}} {B : Type v} (ℬ : FinAlg σ B)
    {a b : B} (hsg : ℬ.sgPair a b = Set.univ) :
    ((ℬ.sgPairAlg a b).quotient (FinAlg.Congruence.bot (ℬ.sgPairAlg a b))).Iso ℬ where
  toEquiv :=
    { toFun := Quotient.lift (fun x => x.1) (fun _ _ h => congrArg Subtype.val h)
      invFun := fun z => Quotient.mk _ ⟨z, hsg ▸ Set.mem_univ z⟩
      left_inv := fun q => by induction q using Quotient.ind with | _ x => rfl
      right_inv := fun _ => rfl }
  map_interp := fun op qs => by
    choose xs hxs using fun i => Quotient.exists_rep (qs i)
    have hqeq : qs = fun i => Quotient.mk _ (xs i) := funext fun i => (hxs i).symm
    rw [hqeq, FinAlg.quotient_interp_mk]
    rfl

/-- Strengthened Lemma B.11: the directed graph formed by edges witnessed by maximal congruences is
weakly connected. -/
theorem lem_weaklyconnected_maximal {σ : AlgSignature.{u}} {A : Type v} [Finite A]
    {𝒜 : FinAlg σ A} (hid : 𝒜.IsIdempotent) :
    ∀ a b : A, Relation.EqvGen (fun x y => ∃ θ, 𝒜.IsEdgeWitness x y θ ∧ θ.IsMaximal) a b := by
  classical
  have : Fintype A := Fintype.ofFinite A
  have hind : ∀ (m : ℕ) (B : Type v) [Fintype B] (ℬ : FinAlg σ B),
      Fintype.card B ≤ m → ℬ.IsIdempotent →
      ∀ a b : B, Relation.EqvGen (fun x y => ∃ θ, ℬ.IsEdgeWitness x y θ ∧ θ.IsMaximal) a b := by
    intro m
    induction m with
    | zero =>
      intro B _ _ hcard _ a _
      exact (Nat.not_lt_zero _ (lt_of_lt_of_le (Fintype.card_pos_iff.mpr ⟨a⟩) hcard)).elim
    | succ m ih =>
      intro B _ ℬ hcard hℬid
      let MaxEdge : B → B → Prop := fun x y => ∃ θ, ℬ.IsEdgeWitness x y θ ∧ θ.IsMaximal
      by_cases hle1 : Fintype.card B ≤ 1
      · intro a b
        have : Subsingleton B := Fintype.card_le_one_iff_subsingleton.mp hle1
        rw [Subsingleton.elim a b]; exact Relation.EqvGen.refl b
      · by_cases hcard2 : Fintype.card B = 2
        · have heqB : Fintype.card B = Fintype.card Bool := by rw [hcard2, Fintype.card_bool]
          let e : B ≃ Bool := Fintype.equivOfCardEq heqB
          let 𝒞 : FinAlg σ Bool :=
            { interp := fun op xs => e (ℬ.interp op (fun i => e.symm (xs i))) }
          let iso : ℬ.Iso 𝒞 :=
            { toEquiv := e
              map_interp := fun op xs => by simp [𝒞] }
          have h𝒞id : 𝒞.IsIdempotent := fun op b => by
            change e (ℬ.interp op (fun _ => e.symm b)) = b
            rw [hℬid op (e.symm b), e.apply_symm_apply]
          have hcl_to_B : ∀ {n : ℕ} {f : (Fin n → Bool) → Bool}, f ∈ 𝒞.clone.ops n →
              (fun a : Fin n → B => e.symm (f (fun i => e (a i)))) ∈ ℬ.clone.ops n := by
            intro n f hf
            rw [FinAlg.mem_clone_iff] at hf ⊢
            induction hf with
            | proj i =>
              have : (fun x : Fin _ → B => e.symm (e (x i))) = fun x => x i := by
                funext x; exact e.symm_apply_apply _
              rw [this]; exact FinAlg.TermOp.proj i
            | comp op hn gs ih' =>
              have h := FinAlg.TermOp.comp op hn ih'
              convert h using 1; funext x
              simp only [𝒞, Equiv.symm_apply_apply]
          have hbot_max : ∀ {x y : B}, x ≠ y →
              (FinAlg.Congruence.bot (ℬ.sgPairAlg x y)).IsMaximal := by
            intro x y hne
            have hcardS : Fintype.card (ℬ.sgPair x y) ≤ 2 :=
              (Fintype.card_subtype_le _).trans (le_of_eq hcard2)
            refine ⟨bot_isProper_of_ne (ℬ.sgPairAlg x y) (a := ⟨x, ℬ.left_mem_sgPair x y⟩)
              (b := ⟨y, ℬ.right_mem_sgPair x y⟩) (fun h => hne (congrArg Subtype.val h)),
              fun ψ hlt => ?_⟩
            have hex_ne : ∃ u v : ℬ.sgPair x y, u ≠ v ∧ ψ.rel u v := by
              by_contra hall; push Not at hall
              apply hlt.2; intro u v h
              by_contra huv; exact hall u v huv h
            obtain ⟨u, v, huv, hrel⟩ := hex_ne
            have hall : ∀ w : ℬ.sgPair x y, w = u ∨ w = v := by
              intro w; by_contra hnot; push Not at hnot
              have h3 : ({u, v, w} : Finset (ℬ.sgPair x y)).card = 3 := by
                rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
                  Finset.card_singleton]
                · simp [hnot.2.symm]
                · simp [huv, hnot.1.symm]
              have hle := Finset.card_le_univ ({u, v, w} : Finset (ℬ.sgPair x y))
              rw [h3] at hle; omega
            apply FinAlg.Congruence.ext; funext w₁ w₂
            refine propext ⟨fun _ => trivial, fun _ => ?_⟩
            rcases hall w₁ with rfl | rfl <;> rcases hall w₂ with rfl | rfl
            · exact ψ.iseqv.refl _
            · exact hrel
            · exact ψ.iseqv.symm hrel
            · exact ψ.iseqv.refl _
          -- Helper: produce edge from `and`, `or`, `maj`, or abelianity on 2-element `ℬ`
          have hedge_and : BooleanClone.andOp ∈ 𝒞.clone.toBooleanClone.operations 2 →
              ∃ x y : B, x ≠ y ∧ MaxEdge x y := fun hand => by
            have hand' : (fun x : Fin 2 → B => e.symm (BooleanClone.andOp (fun i => e (x i)))) ∈
                ℬ.clone.ops 2 := hcl_to_B hand
            let a := e.symm true; let b := e.symm false
            have hne : a ≠ b := fun h => by have := e.symm.injective h; cases this
            refine ⟨a, b, hne, FinAlg.Congruence.bot _,
              Or.inl (isSemilatticeEdgeWitness_bot hne hand' ?_ ?_ ?_ ?_), hbot_max hne⟩
            all_goals simp [a, b, BooleanClone.andOp]
          have hedge_or : BooleanClone.orOp ∈ 𝒞.clone.toBooleanClone.operations 2 →
              ∃ x y : B, x ≠ y ∧ MaxEdge x y := fun hor => by
            have hor' : (fun x : Fin 2 → B => e.symm (BooleanClone.orOp (fun i => e (x i)))) ∈
                ℬ.clone.ops 2 := hcl_to_B hor
            let a := e.symm false; let b := e.symm true
            have hne : a ≠ b := fun h => by have := e.symm.injective h; cases this
            refine ⟨a, b, hne, FinAlg.Congruence.bot _,
              Or.inl (isSemilatticeEdgeWitness_bot hne hor' ?_ ?_ ?_ ?_), hbot_max hne⟩
            all_goals simp [a, b, BooleanClone.orOp]
          have hedge_maj : Cslib.majority 3 ∈ 𝒞.clone.toBooleanClone.operations 3 →
              ∃ x y : B, x ≠ y ∧ MaxEdge x y := fun hmaj => by
            have hmaj' : (fun x : Fin 3 → B => e.symm (Cslib.majority 3 (fun i => e (x i)))) ∈
                ℬ.clone.ops 3 := hcl_to_B hmaj
            let a := e.symm false; let b := e.symm true
            have hne : a ≠ b := fun h => by have := e.symm.injective h; cases this
            have hmev : ∀ u v w : Bool,
                e.symm (Cslib.majority 3 (fun i => e (![e.symm u, e.symm v, e.symm w] i))) =
                  e.symm ((u && v) || (u && w) || (v && w)) := by
              intro u v w
              congr 1
              have h1 : (fun i => e (![e.symm u, e.symm v, e.symm w] i)) = ![u, v, w] := by
                funext i; fin_cases i <;> simp
              rw [h1]; cases u <;> cases v <;> cases w <;> decide
            refine ⟨a, b, hne, FinAlg.Congruence.bot _,
              Or.inr (Or.inl (isMajorityEdgeWitness_bot hℬid hne hmaj'
                ?_ ?_ ?_ ?_ ?_ ?_)), hbot_max hne⟩
            all_goals simp [a, b, hmev]
          have hedge_ab : 𝒞.IsAbelian → ∃ x y : B, x ≠ y ∧ MaxEdge x y := fun h𝒞ab => by
            let a := e.symm false; let b := e.symm true
            have hne : a ≠ b := fun h => Bool.false_ne_true (e.symm.injective h)
            have hsg : ℬ.sgPair a b = Set.univ := by
              ext z; simp only [Set.mem_univ, iff_true]
              cases hz : e z
              · have : z = a := e.injective (by simp [a, hz])
                rw [this]; exact ℬ.left_mem_sgPair a b
              · have : z = b := e.injective (by simp [b, hz])
                rw [this]; exact ℬ.right_mem_sgPair a b
            exact ⟨a, b, hne, FinAlg.Congruence.bot _,
              Or.inr (Or.inr ⟨(hbot_max hne).1,
                isAbelian_of_iso (sgPairQuotBotIso ℬ hsg) (isAbelian_of_iso iso h𝒞ab)⟩),
              hbot_max hne⟩
          have hconn_pair : ∃ x y : B, x ≠ y ∧ MaxEdge x y := by
            rcases BooleanClone.classification 𝒞.clone.toBooleanClone with
                huni | hand | hor | hmaj | hpar
            · have hproj : 𝒞.IsProjectionAlg := fun op =>
                (huni (σ.arity op) (σ.arity_pos op) (𝒞.interp op)
                  (𝒞.interp_mem_clone op)).exists_projection (h𝒞id op)
              exact hedge_ab (isAbelian_of_isProjectionAlg hproj)
            · exact hedge_and hand
            · exact hedge_or hor
            · exact hedge_maj hmaj
            · by_cases hand2 : BooleanClone.andOp ∈ 𝒞.clone.toBooleanClone.operations 2
              · exact hedge_and hand2
              · by_cases hor2 : BooleanClone.orOp ∈ 𝒞.clone.toBooleanClone.operations 2
                · exact hedge_or hor2
                · by_cases hmaj2 : Cslib.majority 3 ∈ 𝒞.clone.toBooleanClone.operations 3
                  · exact hedge_maj hmaj2
                  · exact hedge_ab (isAbelian_of_boolean_parity_only h𝒞id hand2 hor2 hmaj2 hpar)
          obtain ⟨x₀, y₀, hne, hedge⟩ := hconn_pair
          intro a b
          have hall : ∀ z : B, z = x₀ ∨ z = y₀ := by
            intro z; by_contra hnot; push Not at hnot
            have h3 : ({x₀, y₀, z} : Finset B).card = 3 := by
              rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
              · simp [hnot.2.symm]
              · simp [hne, hnot.1.symm]
            have hle := Finset.card_le_univ ({x₀, y₀, z} : Finset B)
            rw [h3] at hle; omega
          rcases hall a with rfl | rfl <;> rcases hall b with rfl | rfl
          · exact Relation.EqvGen.refl _
          · exact Relation.EqvGen.rel _ _ hedge
          · exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ hedge)
          · exact Relation.EqvGen.refl _
        · have hcard3 : 2 < Fintype.card B := by omega
          have hntB : Nontrivial B := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
          have hsub_conn : ∀ {S : Set B} (hS : ℬ.IsSubuniverse S), S ≠ Set.univ →
              ∀ a b : B, a ∈ S → b ∈ S → Relation.EqvGen MaxEdge a b := by
            intro S hS hSprop a b ha hb
            have hlt : Fintype.card S < Fintype.card B := by
              have hex : ∃ z : B, z ∉ S := by
                by_contra hall; push Not at hall
                exact hSprop (Set.eq_univ_of_forall hall)
              obtain ⟨z, hz⟩ := hex
              rw [Fintype.card_subtype]
              have hss : Finset.univ.filter (· ∈ S) ⊂ Finset.univ :=
                Finset.ssubset_univ_iff.mpr fun h =>
                  hz (Finset.mem_filter.mp (h ▸ Finset.mem_univ z)).2
              simpa [Finset.card_univ] using Finset.card_lt_card hss
            have hrel := ih S (ℬ.restrict S hS) (by omega) (ℬ.restrict_idempotent hℬid S hS)
              ⟨a, ha⟩ ⟨b, hb⟩
            have hlift : ∀ x y : S, Relation.EqvGen
                (fun u v => ∃ θ, (ℬ.restrict S hS).IsEdgeWitness u v θ ∧ θ.IsMaximal) x y →
                Relation.EqvGen MaxEdge x.1 y.1 := by
              intro x y h
              induction h with
              | rel u v huv =>
                obtain ⟨θ, hedge, hmx⟩ := huv
                obtain ⟨θ', hedge', _, hmx'⟩ := edge_of_restrict hS hedge
                exact Relation.EqvGen.rel _ _ ⟨θ', hedge', hmx' hmx⟩
              | refl u => exact Relation.EqvGen.refl _
              | symm _ _ _ ih' => exact Relation.EqvGen.symm _ _ ih'
              | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
            exact hlift ⟨a, ha⟩ ⟨b, hb⟩ hrel
          have hμ_conn : ∀ a b : B, ℬ.connBySubuniv a b → Relation.EqvGen MaxEdge a b := by
            intro a b h
            induction h with
            | rel x y hne =>
              exact hsub_conn (ℬ.sg_isSubuniverse _) hne x y
                (ℬ.left_mem_sgPair x y) (ℬ.right_mem_sgPair x y)
            | refl x => exact Relation.EqvGen.refl x
            | symm _ _ _ ih' => exact Relation.EqvGen.symm _ _ ih'
            | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
          by_cases hμfull : ∀ a b : B, ℬ.connBySubuniv a b
          · exact fun a b => hμ_conn a b (hμfull a b)
          · by_cases hsimple : ℬ.IsSimple
            · have hbot_max_univ : ∀ {x y : B}, ¬ ℬ.connBySubuniv x y →
                  (FinAlg.Congruence.bot (ℬ.sgPairAlg x y)).IsMaximal := by
                intro x y hμxy
                have hsg : ℬ.sgPair x y = Set.univ := by
                  by_contra hne; exact hμxy (Relation.EqvGen.rel x y hne)
                have hne : x ≠ y := fun h => hμxy (h ▸ Relation.EqvGen.refl x)
                refine ⟨bot_isProper_of_ne (ℬ.sgPairAlg x y) (a := ⟨x, ℬ.left_mem_sgPair x y⟩)
                  (b := ⟨y, ℬ.right_mem_sgPair x y⟩) (fun h => hne (congrArg Subtype.val h)),
                  fun ψ hlt => ?_⟩
                let ψB : ℬ.Congruence :=
                  { rel := fun u v => ψ.rel ⟨u, hsg ▸ Set.mem_univ u⟩ ⟨v, hsg ▸ Set.mem_univ v⟩
                    iseqv := ⟨fun u => ψ.iseqv.refl _, fun h => ψ.iseqv.symm h,
                      fun h1 h2 => ψ.iseqv.trans h1 h2⟩
                    compat := fun op us vs huv => ψ.compat op
                      (fun i => ⟨us i, hsg ▸ Set.mem_univ _⟩)
                      (fun i => ⟨vs i, hsg ▸ Set.mem_univ _⟩) huv }
                rcases hsimple.2 ψB with hbot | htop
                · exfalso; apply hlt.2; intro u v h
                  have h1 : ψB.rel u.1 v.1 := h
                  rw [hbot] at h1; exact Subtype.ext h1
                · apply FinAlg.Congruence.ext; funext u v
                  exact propext ⟨fun _ => trivial, fun _ => by
                    have h1 : ψB.rel u.1 v.1 := by rw [htop]; trivial
                    exact h1⟩
              by_cases hno : ∀ (n : ℕ) (R : Set (Fin n → B)), 0 < n → ℬ.IsSubpower R →
                  IsSubdirect R → IsIrredundant R → ¬ IsProper R
              · obtain ⟨t, ht, htmaj⟩ := thm_maj hno
                intro a b
                by_cases hμab : ℬ.connBySubuniv a b
                · exact hμ_conn a b hμab
                · have hμba : ¬ ℬ.connBySubuniv b a := fun h =>
                    hμab (Relation.EqvGen.symm _ _ h)
                  have hne : a ≠ b := fun h => hμab (h ▸ Relation.EqvGen.refl a)
                  obtain ⟨h1, h2, h3⟩ := htmaj a b hμab
                  obtain ⟨h4, h5, h6⟩ := htmaj b a hμba
                  exact Relation.EqvGen.rel a b
                    ⟨FinAlg.Congruence.bot _,
                     Or.inr (Or.inl (isMajorityEdgeWitness_bot hℬid hne ht h1 h2 h3 h4 h5 h6)),
                     hbot_max_univ hμab⟩
              · push Not at hno
                obtain ⟨n, R, hnpos, hRsub, hRsubd, hRirr, hRprop⟩ := hno
                rcases thm_subdirect hnpos hRsubd hRirr hRprop with
                    ⟨R', hR'pp, hR'subd, hR'irr, hR'prop⟩ | ⟨k, Ts, hTs, hTppR, hRppT⟩
                · have hR'sub : ℬ.IsSubpower R' :=
                    PPDef.isSubpower hℬid (fun T hT => by rcases hT with rfl; exact hRsub) hR'pp
                  obtain ⟨x₀, hx₀⟩ := thm_semilat hℬid hsimple
                    (by rwa [Nat.card_eq_fintype_card]) hR'sub hR'subd hR'irr hR'prop
                  have hto_x0 : ∀ a : B, Relation.EqvGen MaxEdge a x₀ := by
                    intro a
                    by_cases hμ : ℬ.connBySubuniv x₀ a
                    · exact hμ_conn a x₀ (Relation.EqvGen.symm _ _ hμ)
                    · have hμax : ¬ ℬ.connBySubuniv a x₀ := fun h =>
                        hμ (Relation.EqvGen.symm _ _ h)
                      exact Relation.EqvGen.rel a x₀
                        ⟨FinAlg.Congruence.bot _,
                         Or.inl (hx₀ x₀ (Relation.EqvGen.refl x₀) a hμ), hbot_max_univ hμax⟩
                  intro a b
                  exact Relation.EqvGen.trans a x₀ b (hto_x0 a)
                    (Relation.EqvGen.symm b x₀ (hto_x0 b))
                · have hkpos : 0 < k := by
                    by_contra hk0
                    have hkz : k = 0 := by omega
                    subst hkz
                    have hemp : Set.range (fun i : Fin 0 => (⟨3, Ts i⟩ : Σ r, Set (Fin r → B))) =
                        ∅ := by ext ⟨_, _⟩; simp
                    have hpp0 : PPDef (∅ : RelFamily B) n R :=
                      hemp ▸ hRppT ⟨n, R⟩ (Set.mem_singleton _)
                    exact hRprop (eq_univ_of_ppDef_empty hnpos hpp0 hRsubd hRirr)
                  have hT0sub : ℬ.IsSubpower (Ts ⟨0, hkpos⟩) :=
                    PPDef.isSubpower hℬid (fun T hT => by rcases hT with rfl; exact hRsub)
                      (hTppR ⟨3, Ts ⟨0, hkpos⟩⟩ ⟨⟨0, hkpos⟩, rfl⟩)
                  have hℬab : ℬ.IsAbelian := prop_impliesAbelian hT0sub (hTs ⟨0, hkpos⟩).2
                  intro a b
                  by_cases hμab : ℬ.connBySubuniv a b
                  · exact hμ_conn a b hμab
                  · have hsg : ℬ.sgPair a b = Set.univ := by
                      by_contra hne; exact hμab (Relation.EqvGen.rel a b hne)
                    exact Relation.EqvGen.rel a b
                      ⟨FinAlg.Congruence.bot _,
                       Or.inr (Or.inr ⟨(hbot_max_univ hμab).1,
                         isAbelian_of_iso (sgPairQuotBotIso ℬ hsg) hℬab⟩),
                       hbot_max_univ hμab⟩
            · obtain ⟨b₁, b₂, hbne⟩ := id hntB
              obtain ⟨α, _, hαmax⟩ := ℬ.exists_maximal_congruence (FinAlg.Congruence.bot ℬ)
                (bot_isProper_of_ne ℬ hbne)
              have hαne_bot : α ≠ FinAlg.Congruence.bot ℬ := by
                intro hbot
                apply hsimple
                refine ⟨hntB, fun θ => ?_⟩
                by_cases htop : θ = FinAlg.Congruence.top ℬ
                · exact Or.inr htop
                · left
                  by_contra hθne
                  have hlt : α < θ := by
                    refine ⟨fun _ _ h => by rw [hbot] at h; exact h ▸ θ.iseqv.refl _,
                      fun hle => hθne ?_⟩
                    apply FinAlg.Congruence.ext; funext x y
                    exact propext ⟨fun h => hle x y h |> fun h' => by rw [hbot] at h'; exact h',
                      fun h => h ▸ θ.iseqv.refl _⟩
                  exact htop (hαmax.2 θ hlt)
              have hcardQ : Fintype.card (Quotient α.toSetoid) < Fintype.card B := by
                have hex : ∃ x y : B, x ≠ y ∧ α.rel x y := by
                  by_contra hall; push Not at hall
                  apply hαne_bot; apply FinAlg.Congruence.ext; funext x y
                  exact propext ⟨fun h => by by_contra hne; exact hall x y hne h,
                    fun h => h ▸ α.iseqv.refl x⟩
                obtain ⟨x, y, hxy, hrel⟩ := hex
                have hsurj : Function.Surjective (Quotient.mk α.toSetoid) := Quotient.mk_surjective
                let f : Quotient α.toSetoid → B := fun q => (hsurj q).choose
                have hfinj : Function.Injective f := fun q₁ q₂ h => by
                  have h1 := (hsurj q₁).choose_spec
                  have h2 := (hsurj q₂).choose_spec
                  change (hsurj q₁).choose = (hsurj q₂).choose at h
                  rw [← h1, ← h2, h]
                have hnot_surj : ¬ Function.Surjective f := by
                  intro hfsurj
                  obtain ⟨q₁, hq1⟩ := hfsurj x
                  obtain ⟨q₂, hq2⟩ := hfsurj y
                  have h1 : Quotient.mk α.toSetoid x = q₁ := by
                    rw [← hq1]; exact (hsurj q₁).choose_spec
                  have h2 : Quotient.mk α.toSetoid y = q₂ := by
                    rw [← hq2]; exact (hsurj q₂).choose_spec
                  have hqeq : q₁ = q₂ := h1.symm.trans ((Quotient.sound hrel).trans h2)
                  exact hxy (hq1.symm.trans (congrArg f hqeq |>.trans hq2))
                exact lt_of_le_of_ne (Fintype.card_le_of_injective f hfinj) fun heq =>
                  hnot_surj ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hfinj, heq⟩).2
              have hblock_conn : ∀ a b : B, α.rel a b → Relation.EqvGen MaxEdge a b := by
                intro a b hab
                have hprop : α.block a ≠ Set.univ := by
                  intro hall
                  obtain ⟨u, v, huv⟩ := isProper_iff_exists_not_rel.mp hαmax.1
                  have hu : α.rel a u := by change u ∈ α.block a; rw [hall]; trivial
                  have hv : α.rel a v := by change v ∈ α.block a; rw [hall]; trivial
                  exact huv (α.iseqv.trans (α.iseqv.symm hu) hv)
                exact hsub_conn (α.block_isSubuniverse hℬid a) hprop a b (α.iseqv.refl a) hab
              have hQconn := ih (Quotient α.toSetoid) (ℬ.quotient α) (by omega)
                (ℬ.quotient_idempotent hℬid α)
              have hliftQ : ∀ q₁ q₂ : Quotient α.toSetoid,
                  Relation.EqvGen (fun u v => ∃ θ, (ℬ.quotient α).IsEdgeWitness u v θ ∧
                    θ.IsMaximal) q₁ q₂ →
                  ∀ a b : B, Quotient.mk α.toSetoid a = q₁ → Quotient.mk α.toSetoid b = q₂ →
                    Relation.EqvGen MaxEdge a b := by
                intro q₁ q₂ h
                induction h with
                | rel u v huv =>
                  intro a b ha hb; subst ha; subst hb
                  obtain ⟨θ, hedge, hmx⟩ := huv
                  obtain ⟨θ', hedge', hmx'⟩ := edge_of_quotient α hedge
                  exact Relation.EqvGen.rel a b ⟨θ', hedge', hmx' hmx⟩
                | refl u =>
                  intro a b ha hb
                  exact hblock_conn a b (Quotient.exact (ha.trans hb.symm))
                | symm _ _ _ ih' => intro a b ha hb; exact Relation.EqvGen.symm _ _ (ih' b a hb ha)
                | trans _ v _ _ _ ih1 ih2 =>
                  intro a c ha hc
                  obtain ⟨b, hb⟩ := Quotient.exists_rep v
                  exact Relation.EqvGen.trans a b c (ih1 a b ha hb) (ih2 b c hb hc)
              intro a b
              exact hliftQ _ _ (hQconn (Quotient.mk α.toSetoid a) (Quotient.mk α.toSetoid b))
                a b rfl rfl
  exact hind (Fintype.card A) A 𝒜 le_rfl hid

/-- Lemma B.11 (`lem:weaklyconnected`): the directed graph formed by the edges of any finite
idempotent algebra is weakly connected. -/
theorem lem_weaklyconnected {σ : AlgSignature.{u}} {A : Type v} [Finite A]
    {𝒜 : FinAlg σ A} (hid : 𝒜.IsIdempotent) :
    ∀ a b : A, Relation.EqvGen 𝒜.IsEdge a b := by
  intro a b
  have h := lem_weaklyconnected_maximal hid a b
  induction h with
  | rel x y hxy =>
    obtain ⟨θ, hedge, _⟩ := hxy
    exact Relation.EqvGen.rel x y ⟨θ, hedge⟩
  | refl x => exact Relation.EqvGen.refl x
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2

/-- Corollary 4.13 (`cor:connected`, The Connectivity Theorem): the directed graph formed by the
minimal edges of any finite idempotent algebra is weakly connected. -/
theorem cor_connected {σ : AlgSignature.{u}} {A : Type v} [Finite A]
    {𝒜 : FinAlg σ A} (hid : 𝒜.IsIdempotent) :
    ∀ a b : A, Relation.EqvGen 𝒜.IsMinimalEdge a b := by
  classical
  have : Fintype A := Fintype.ofFinite A
  have hind : ∀ (m : ℕ) (B : Type v) [Fintype B] (ℬ : FinAlg σ B),
      Fintype.card B ≤ m → ℬ.IsIdempotent →
      ∀ a b : B, Relation.EqvGen ℬ.IsMinimalEdge a b := by
    intro m
    induction m with
    | zero =>
      intro B _ _ hcard _ a _
      exact (Nat.not_lt_zero _ (lt_of_lt_of_le (Fintype.card_pos_iff.mpr ⟨a⟩) hcard)).elim
    | succ m ih =>
      intro B _ ℬ hcard hℬid
      have hsub_min : ∀ {S : Set B} (hS : ℬ.IsSubuniverse S), S ≠ Set.univ →
          ∀ x y : B, x ∈ S → y ∈ S → Relation.EqvGen ℬ.IsMinimalEdge x y := by
        intro S hS hSprop x y hx hy
        have hlt : Fintype.card S < Fintype.card B := by
          have hex : ∃ z : B, z ∉ S := by
            by_contra hall; push Not at hall
            exact hSprop (Set.eq_univ_of_forall hall)
          obtain ⟨z, hz⟩ := hex
          rw [Fintype.card_subtype]
          have hss : Finset.univ.filter (· ∈ S) ⊂ Finset.univ :=
            Finset.ssubset_univ_iff.mpr fun h =>
              hz (Finset.mem_filter.mp (h ▸ Finset.mem_univ z)).2
          simpa [Finset.card_univ] using Finset.card_lt_card hss
        have hrel := ih S (ℬ.restrict S hS) (by omega) (ℬ.restrict_idempotent hℬid S hS)
          ⟨x, hx⟩ ⟨y, hy⟩
        have hlift : ∀ u v : S, Relation.EqvGen (ℬ.restrict S hS).IsMinimalEdge u v →
            Relation.EqvGen ℬ.IsMinimalEdge u.1 v.1 := by
          intro u v h
          induction h with
          | rel p q hpq =>
            obtain ⟨θ, hedge, hmin⟩ := hpq
            obtain ⟨θ', hedge', hmin', _⟩ := edge_of_restrict hS hedge
            exact Relation.EqvGen.rel p.1 q.1 ⟨θ', hedge', hmin' hmin⟩
          | refl p => exact Relation.EqvGen.refl p.1
          | symm _ _ _ ih' => exact Relation.EqvGen.symm _ _ ih'
          | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
        exact hlift ⟨x, hx⟩ ⟨y, hy⟩ hrel
      have hstep : ∀ a b : B, (∃ θ, ℬ.IsEdgeWitness a b θ ∧ θ.IsMaximal) →
          Relation.EqvGen ℬ.IsMinimalEdge a b := by
        rintro a b ⟨θ, hedge, hθmax⟩
        let S := ℬ.sgPair a b
        let 𝒮 := ℬ.sgPairAlg a b
        let aS : S := ⟨a, ℬ.left_mem_sgPair a b⟩
        let bS : S := ⟨b, ℬ.right_mem_sgPair a b⟩
        have h𝒮id : 𝒮.IsIdempotent := ℬ.restrict_idempotent hℬid _ _
        have hblock_min : ∀ u v : S, θ.rel u v → Relation.EqvGen ℬ.IsMinimalEdge u.1 v.1 := by
          intro u v huv
          let C : Set B := Subtype.val '' θ.block u
          have hCsub : ℬ.IsSubuniverse C := by
            intro op xs hxs
            choose us hus hus_eq using hxs
            refine ⟨𝒮.interp op us, (θ.block_isSubuniverse h𝒮id u) op us hus, ?_⟩
            change ℬ.interp op (fun i => (us i).1) = ℬ.interp op xs
            congr 1; funext i; exact hus_eq i
          have hCprop : C ≠ Set.univ := by
            intro hall
            obtain ⟨x, y, hxy⟩ := isProper_iff_exists_not_rel.mp hθmax.1
            obtain ⟨x', hx', hx'eq⟩ := hall ▸ Set.mem_univ x.1
            obtain ⟨y', hy', hy'eq⟩ := hall ▸ Set.mem_univ y.1
            have hx_eq : x' = x := Subtype.ext hx'eq
            have hy_eq : y' = y := Subtype.ext hy'eq
            rw [hx_eq] at hx'; rw [hy_eq] at hy'
            exact hxy (θ.iseqv.trans (θ.iseqv.symm hx') hy')
          exact hsub_min hCsub hCprop u.1 v.1 ⟨u, θ.iseqv.refl u, rfl⟩ ⟨v, huv, rfl⟩
        let P : Finset (S × S) := Finset.univ.filter fun p => θ.rel aS p.1 ∧ θ.rel bS p.2
        have hPne : P.Nonempty := ⟨(aS, bS), Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, θ.iseqv.refl aS, θ.iseqv.refl bS⟩⟩
        obtain ⟨⟨a', b'⟩, hmemP, hminCard⟩ :=
          Finset.exists_min_image P (fun p => Fintype.card (ℬ.sgPair p.1.1 p.2.1)) hPne
        obtain ⟨ha'θ, hb'θ⟩ := (Finset.mem_filter.mp hmemP).2
        let E := ℬ.sgPair a'.1 b'.1
        let ℰ := ℬ.sgPairAlg a'.1 b'.1
        have hES : E ⊆ S := ℬ.sg_min (ℬ.sg_isSubuniverse _) (by
          intro z hz
          rcases hz with rfl | rfl
          · exact a'.2
          · exact b'.2)
        let ι : ℰ.Hom 𝒮 :=
          { toFun := fun x => ⟨x.1, hES x.2⟩
            map_interp := fun _ _ => rfl }
        let θE : ℰ.Congruence :=
          { rel := fun x y => θ.rel (ι.toFun x) (ι.toFun y)
            iseqv := ⟨fun x => θ.iseqv.refl _, fun h => θ.iseqv.symm h,
              fun h1 h2 => θ.iseqv.trans h1 h2⟩
            compat := fun op xs ys hxy => θ.compat op (fun i => ι.toFun (xs i))
              (fun i => ι.toFun (ys i)) hxy }
        let fwd : Quotient θE.toSetoid → Quotient θ.toSetoid :=
          Quotient.lift (fun x => Quotient.mk θ.toSetoid (ι.toFun x))
            (fun _ _ h => Quotient.sound h)
        have hfwd_inj : Function.Injective fwd := by
          intro u v huv
          induction u using Quotient.ind with | _ x =>
          induction v using Quotient.ind with | _ y =>
          change Quotient.mk θ.toSetoid (ι.toFun x) = Quotient.mk θ.toSetoid (ι.toFun y) at huv
          exact Quotient.sound (@Quotient.exact _ θ.toSetoid _ _ huv)
        have hfwd_surj : Function.Surjective fwd := by
          let Rng : Set (Quotient θ.toSetoid) := Set.range fwd
          have hRng_sub : (𝒮.quotient θ).IsSubuniverse Rng := by
            intro op qs hqs
            choose us hus using hqs
            choose xs hxs using fun i => Quotient.exists_rep (us i)
            refine ⟨Quotient.mk θE.toSetoid (ℰ.interp op xs), ?_⟩
            have hqeq : qs = fun i => Quotient.mk θ.toSetoid (ι.toFun (xs i)) := by
              funext i; rw [← hus i, ← hxs i]; rfl
            rw [hqeq, FinAlg.quotient_interp_mk]
            rfl
          have ha_rng : Quotient.mk θ.toSetoid aS ∈ Rng :=
            ⟨Quotient.mk θE.toSetoid ⟨a'.1, ℬ.left_mem_sgPair a'.1 b'.1⟩,
             Quotient.sound (θ.iseqv.symm ha'θ)⟩
          have hb_rng : Quotient.mk θ.toSetoid bS ∈ Rng :=
            ⟨Quotient.mk θE.toSetoid ⟨b'.1, ℬ.right_mem_sgPair a'.1 b'.1⟩,
             Quotient.sound (θ.iseqv.symm hb'θ)⟩
          intro q
          induction q using Quotient.ind with
          | _ x =>
            have hx : x.1 ∈ ℬ.Sg (Set.range (![a, b] : Fin 2 → B)) := by
              rw [range_pair_eq]; exact x.2
            obtain ⟨f, hf, hfx⟩ := (ℬ.mem_sg_range_iff (by decide) ![a, b] x.1).mp hx
            have hfS := ℬ.termOp_restrict_exists (ℬ.sg_isSubuniverse {a, b}) hf
            obtain ⟨h, hh, hheq⟩ := (𝒮.quotientHom θ).map_termOp hfS
            have hx_eq : Quotient.mk θ.toSetoid x =
                h (fun i => Quotient.mk θ.toSetoid (![aS, bS] i)) := by
              have hmem := hheq ![aS, bS]
              change Quotient.mk θ.toSetoid _ =
                h (fun i => Quotient.mk θ.toSetoid (![aS, bS] i)) at hmem
              rw [← hmem]
              congr 1; apply Subtype.ext; dsimp only
              convert hfx.symm using 1; congr 1; funext i; fin_cases i <;> rfl
            change Quotient.mk θ.toSetoid x ∈ Rng
            rw [hx_eq]
            exact hRng_sub.termOp hh (x := fun i => Quotient.mk θ.toSetoid (![aS, bS] i))
              (fun i => by fin_cases i <;> first | exact ha_rng | exact hb_rng)
        let qiso : (ℰ.quotient θE).Iso (𝒮.quotient θ) :=
          { toEquiv := Equiv.ofBijective fwd ⟨hfwd_inj, hfwd_surj⟩
            map_interp := fun op qs => by
              choose xs hxs using fun i => Quotient.exists_rep (qs i)
              have hqeq : qs = fun i => Quotient.mk θE.toSetoid (xs i) :=
                funext fun i => (hxs i).symm
              rw [hqeq, FinAlg.quotient_interp_mk]
              change Quotient.mk θ.toSetoid (ι.toFun (ℰ.interp op xs)) =
                (𝒮.quotient θ).interp op (fun i => Quotient.mk θ.toSetoid (ι.toFun (xs i)))
              rw [FinAlg.quotient_interp_mk]; rfl }
        have hθEmax : θE.IsMaximal := by
          have hSsimple : (𝒮.quotient θ).IsSimple := 𝒮.quotient_isSimple_of_isMaximal hθmax
          have hθEp : θE.IsProper := by
            obtain ⟨u, v, huv⟩ := hSsimple.1
            obtain ⟨u', hu'⟩ := hfwd_surj u
            obtain ⟨v', hv'⟩ := hfwd_surj v
            induction u' using Quotient.ind with | _ x =>
            induction v' using Quotient.ind with | _ y =>
            refine isProper_iff_exists_not_rel.mpr ⟨x, y, fun h => huv ?_⟩
            rw [← hu', ← hv']; exact Quotient.sound h
          refine ⟨hθEp, fun ψ hlt => ?_⟩
          let ψQ : (𝒮.quotient θ).Congruence :=
            { rel := fun u v => ∃ x y : E, qiso.toEquiv (Quotient.mk θE.toSetoid x) = u ∧
                qiso.toEquiv (Quotient.mk θE.toSetoid y) = v ∧ ψ.rel x y
              iseqv := ⟨fun u => by
                obtain ⟨q, hq⟩ := qiso.toEquiv.surjective u
                induction q using Quotient.ind with | _ x =>
                exact ⟨x, x, hq, hq, ψ.iseqv.refl x⟩,
                by rintro _ _ ⟨x, y, rfl, rfl, h⟩; exact ⟨y, x, rfl, rfl, ψ.iseqv.symm h⟩,
                by
                  rintro _ _ _ ⟨x, y, rfl, hy, h1⟩ ⟨y', z, hy', rfl, h2⟩
                  have hyeq : θE.rel y y' :=
                    Quotient.exact (qiso.toEquiv.injective (hy.trans hy'.symm))
                  exact ⟨x, z, rfl, rfl, ψ.iseqv.trans h1 (ψ.iseqv.trans (hlt.1 _ _ hyeq) h2)⟩⟩
              compat := fun op us vs huv => by
                choose xs ys hx hy hrel using huv
                refine ⟨ℰ.interp op xs, ℰ.interp op ys, ?_, ?_, ψ.compat op xs ys hrel⟩
                · rw [← FinAlg.quotient_interp_mk, qiso.map_interp]; congr 1; funext i; exact hx i
                · rw [← FinAlg.quotient_interp_mk, qiso.map_interp]; congr 1; funext i; exact hy i }
          rcases hSsimple.2 ψQ with hbot | htop
          · exfalso; apply hlt.2; intro x y h
            have hQ : ψQ.rel (qiso.toEquiv (Quotient.mk θE.toSetoid x))
                (qiso.toEquiv (Quotient.mk θE.toSetoid y)) := ⟨x, y, rfl, rfl, h⟩
            rw [hbot] at hQ
            exact Quotient.exact (qiso.toEquiv.injective hQ)
          · apply FinAlg.Congruence.ext; funext x y
            refine propext ⟨fun _ => trivial, fun _ => ?_⟩
            have hQ : ψQ.rel (qiso.toEquiv (Quotient.mk θE.toSetoid x))
                (qiso.toEquiv (Quotient.mk θE.toSetoid y)) := by rw [htop]; trivial
            obtain ⟨x', y', hx', hy', hrel⟩ := hQ
            have h1 : θE.rel x x' := Quotient.exact (qiso.toEquiv.injective hx'.symm)
            have h2 : θE.rel y' y := Quotient.exact (qiso.toEquiv.injective hy')
            exact ψ.iseqv.trans (hlt.1 _ _ h1) (ψ.iseqv.trans hrel (hlt.1 _ _ h2))
        have hθEedge : ℬ.IsEdgeWitness a'.1 b'.1 θE := by
          rcases hedge with ⟨_, f, hf, h1, h2, h3, h4⟩ | ⟨_, m, hm, hmaj⟩ | ⟨_, hab⟩
          · have hcompat : ∀ u₁ u₂ v₁ v₂ : S, θ.rel u₁ v₁ → θ.rel u₂ v₂ →
                θ.rel ⟨f ![u₁.1, u₂.1], (ℬ.sg_isSubuniverse _).termOp (FinAlg.mem_clone_iff.mp hf)
                  (fun i => by fin_cases i <;> first | exact u₁.2 | exact u₂.2)⟩
                  ⟨f ![v₁.1, v₂.1], (ℬ.sg_isSubuniverse _).termOp (FinAlg.mem_clone_iff.mp hf)
                  (fun i => by fin_cases i <;> first | exact v₁.2 | exact v₂.2)⟩ := by
              intro u₁ u₂ v₁ v₂ h1' h2'
              have hfS := ℬ.termOp_restrict_exists (ℬ.sg_isSubuniverse {a, b})
                (FinAlg.mem_clone_iff.mp hf)
              have hrel := θ.compat_termOp hfS (x := ![u₁, u₂]) (y := ![v₁, v₂]) (fun i => by
                fin_cases i <;> first | exact h1' | exact h2')
              have hsub : ∀ {x₁ x₂ y₁ y₂ : S}, x₁.1 = x₂.1 → y₁.1 = y₂.1 →
                  θ.rel x₂ y₂ → θ.rel x₁ y₁ := fun hx hy h => by
                rw [Subtype.ext hx, Subtype.ext hy]; exact h
              exact hsub (congrArg f (funext fun i => by fin_cases i <;> rfl))
                (congrArg f (funext fun i => by fin_cases i <;> rfl)) hrel
            refine Or.inl ⟨hθEmax.1, f, hf, ?_, ?_, ?_, ?_⟩
            · exact θ.iseqv.trans (hcompat a' a' aS aS (θ.iseqv.symm ha'θ) (θ.iseqv.symm ha'θ))
                (θ.iseqv.trans h1 ha'θ)
            · exact θ.iseqv.trans (hcompat a' b' aS bS (θ.iseqv.symm ha'θ) (θ.iseqv.symm hb'θ))
                (θ.iseqv.trans h2 hb'θ)
            · exact θ.iseqv.trans (hcompat b' a' bS aS (θ.iseqv.symm hb'θ) (θ.iseqv.symm ha'θ))
                (θ.iseqv.trans h3 hb'θ)
            · exact θ.iseqv.trans (hcompat b' b' bS bS (θ.iseqv.symm hb'θ) (θ.iseqv.symm hb'θ))
                (θ.iseqv.trans h4 hb'θ)
          · have hcompat3 : ∀ u₁ u₂ u₃ v₁ v₂ v₃ : S,
                θ.rel u₁ v₁ → θ.rel u₂ v₂ → θ.rel u₃ v₃ →
                θ.rel ⟨m ![u₁.1, u₂.1, u₃.1],
                  (ℬ.sg_isSubuniverse _).termOp (FinAlg.mem_clone_iff.mp hm)
                    (fun i => by fin_cases i <;> first | exact u₁.2 | exact u₂.2 | exact u₃.2)⟩
                  ⟨m ![v₁.1, v₂.1, v₃.1],
                  (ℬ.sg_isSubuniverse _).termOp (FinAlg.mem_clone_iff.mp hm)
                    (fun i => by fin_cases i <;> first | exact v₁.2 | exact v₂.2 | exact v₃.2)⟩
                      := by
              intro u₁ u₂ u₃ v₁ v₂ v₃ h1' h2' h3'
              have hmS := ℬ.termOp_restrict_exists (ℬ.sg_isSubuniverse {a, b})
                (FinAlg.mem_clone_iff.mp hm)
              have hrel := θ.compat_termOp hmS (x := ![u₁, u₂, u₃]) (y := ![v₁, v₂, v₃])
                (fun i => by fin_cases i <;> first | exact h1' | exact h2' | exact h3')
              have hsub : ∀ {x₁ x₂ y₁ y₂ : S}, x₁.1 = x₂.1 → y₁.1 = y₂.1 →
                  θ.rel x₂ y₂ → θ.rel x₁ y₁ := fun hx hy h => by
                rw [Subtype.ext hx, Subtype.ext hy]; exact h
              exact hsub (congrArg m (funext fun i => by fin_cases i <;> rfl))
                (congrArg m (funext fun i => by fin_cases i <;> rfl)) hrel
            refine Or.inr (Or.inl ⟨hθEmax.1, m, hm, fun x y hx hy => ?_⟩)
            have hx_rel : ∃ x₀ : S, (x₀.1 = a ∨ x₀.1 = b) ∧ θ.rel (ι.toFun x) x₀ := by
              rcases hx with hx | hx
              · exact ⟨aS, Or.inl rfl, by
                  have hxa : ι.toFun x = a' := Subtype.ext hx
                  rw [hxa]; exact θ.iseqv.symm ha'θ⟩
              · exact ⟨bS, Or.inr rfl, by
                  have hxb : ι.toFun x = b' := Subtype.ext hx
                  rw [hxb]; exact θ.iseqv.symm hb'θ⟩
            have hy_rel : ∃ y₀ : S, (y₀.1 = a ∨ y₀.1 = b) ∧ θ.rel (ι.toFun y) y₀ := by
              rcases hy with hy | hy
              · exact ⟨aS, Or.inl rfl, by
                  have hya : ι.toFun y = a' := Subtype.ext hy
                  rw [hya]; exact θ.iseqv.symm ha'θ⟩
              · exact ⟨bS, Or.inr rfl, by
                  have hyb : ι.toFun y = b' := Subtype.ext hy
                  rw [hyb]; exact θ.iseqv.symm hb'θ⟩
            obtain ⟨x₀, hx₀, hxrel⟩ := hx_rel
            obtain ⟨y₀, hy₀, hyrel⟩ := hy_rel
            obtain ⟨hm1, hm2, hm3⟩ := hmaj x₀ y₀ hx₀ hy₀
            refine ⟨θ.iseqv.trans (hcompat3 _ _ _ _ _ _ hxrel hxrel hyrel)
                (θ.iseqv.trans hm1 (θ.iseqv.symm hxrel)),
              θ.iseqv.trans (hcompat3 _ _ _ _ _ _ hxrel hyrel hxrel)
                (θ.iseqv.trans hm2 (θ.iseqv.symm hxrel)),
              θ.iseqv.trans (hcompat3 _ _ _ _ _ _ hyrel hxrel hxrel)
                (θ.iseqv.trans hm3 (θ.iseqv.symm hxrel))⟩
          · exact Or.inr (Or.inr ⟨hθEmax.1, isAbelian_of_iso qiso hab⟩)
        have hθEmin : ℬ.IsMinimalWitness a'.1 b'.1 θE := by
          refine ⟨hθEmax, fun a'' b'' ha'' hb'' => ?_⟩
          have hsub : ℬ.sgPair a''.1 b''.1 ⊆ E :=
            ℬ.sg_min (ℬ.sg_isSubuniverse _) (by
              intro z hz
              rcases hz with rfl | rfl
              · exact a''.2
              · exact b''.2)
          have hmemP' : (ι.toFun a'', ι.toFun b'') ∈ P :=
            Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, θ.iseqv.trans ha'θ ha'', θ.iseqv.trans hb'θ hb''⟩
          have hcard_le : Fintype.card E ≤ Fintype.card (ℬ.sgPair a''.1 b''.1) :=
            hminCard (ι.toFun a'', ι.toFun b'') hmemP'
          have hfs_sub : Finset.univ.filter (· ∈ ℬ.sgPair a''.1 b''.1) ⊆
              Finset.univ.filter (· ∈ E) :=
            fun z hz => Finset.mem_filter.mpr ⟨Finset.mem_univ z, hsub (Finset.mem_filter.mp hz).2⟩
          have hfs_eq : Finset.univ.filter (· ∈ ℬ.sgPair a''.1 b''.1) =
              Finset.univ.filter (· ∈ E) :=
            Finset.eq_of_subset_of_card_le hfs_sub (by
              simpa only [Fintype.card_subtype] using hcard_le)
          ext z
          simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using Finset.ext_iff.mp hfs_eq z
        have h1 : Relation.EqvGen ℬ.IsMinimalEdge a a'.1 := hblock_min aS a' ha'θ
        have h2 : Relation.EqvGen ℬ.IsMinimalEdge a'.1 b'.1 :=
          Relation.EqvGen.rel a'.1 b'.1 ⟨θE, hθEedge, hθEmin⟩
        have h3 : Relation.EqvGen ℬ.IsMinimalEdge b'.1 b :=
          hblock_min b' bS (θ.iseqv.symm hb'θ)
        exact Relation.EqvGen.trans a a'.1 b h1 (Relation.EqvGen.trans a'.1 b'.1 b h2 h3)
      intro a b
      have hconn := lem_weaklyconnected_maximal hℬid a b
      induction hconn with
      | rel x y hxy => exact hstep x y hxy
      | refl x => exact Relation.EqvGen.refl x
      | symm _ _ _ ih' => exact Relation.EqvGen.symm _ _ ih'
      | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
  exact hind (Fintype.card A) A 𝒜 le_rfl hid

end Papers.arxiv_2104_11808
