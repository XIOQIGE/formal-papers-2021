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
import Papers.arxiv_2104_11808.Section5General
import Papers.arxiv_2104_11808.Section5EdgeQuotients
import Papers.arxiv_2104_11808.Section5Edges
import Papers.arxiv_2104_11808.Section5Unified
import Papers.arxiv_2104_11808.Section5Gen
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 6 (Part 3): `s`-Free Minimal Taylor Algebras, 3-Edge Terms, and Few Subpowers

This module proves `thm_s_free` (Theorem 6.2): for any finite idempotent minimal Taylor algebra
`𝒜`, the following are equivalent:
(i) `𝒜` is `s`-free (omits semilattice edges);
(ii) no subalgebra of `𝒜` has a nontrivial 2-absorbing subuniverse;
(iii) `𝒜` has a 3-edge term operation;
(iv) `𝒜` has few subpowers.
-/

namespace Papers.arxiv_2104_11808

universe u v w

public section

/-! ### Helper 1: Absence of Nontrivial 2-Absorbing Subuniverses Passes to Finite Powers -/

private theorem no2abs_pow_restrict {σ : AlgSignature.{u}} {A : Type v}
    {𝒜 : FinAlg σ A} (hid : 𝒜.IsIdempotent)
    (hno2 : ∀ (B : Set A) (hB : 𝒜.IsSubuniverse B) (C : Set B),
      (𝒜.restrict B hB).Absorbs 2 C → ¬ IsNontrivial C)
    {I : Type w} [Finite I] {S : Set (I → A)} (hS : (𝒜.pow I).IsSubuniverse S)
    {D : Set S} (hD2 : ((𝒜.pow I).restrict S hS).Absorbs 2 D) :
    ¬ IsNontrivial D := by
  classical
  have : Fintype I := Fintype.ofFinite I
  have hind : ∀ k : ℕ, ∀ {J : Type w} [Fintype J], Fintype.card J = k →
      ∀ {U : Set (J → A)} (hU : (𝒜.pow J).IsSubuniverse U)
        {E : Set U}, ((𝒜.pow J).restrict U hU).Absorbs 2 E → ¬ IsNontrivial E := by
    intro k
    induction k with
    | zero =>
      intro J _ hJ U hU E _ ⟨⟨u, hu⟩, hEprop⟩
      apply hEprop; ext v; simp only [Set.mem_univ, iff_true]
      have huv : v = u := Subtype.ext (funext fun j => by
        have hlt := (Fintype.equivFin J j).2; omega)
      rwa [huv]
    | succ k ih =>
      intro J _ hJ U hU E hE2 ⟨⟨u₀, hu₀⟩, hEprop⟩
      have hex_j₀ : Nonempty J := Fintype.card_pos_iff.mp (by omega)
      obtain ⟨j₀⟩ := hex_j₀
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
      obtain ⟨hEsub, tU, htU_clo, htU_abs⟩ := hE2
      obtain ⟨tP', htP'_term, htP'_eq⟩ :=
        FinAlg.termOp_of_restrict hU (FinAlg.mem_clone_iff.mp htU_clo)
      obtain ⟨t', ht'_term, ht'_eq⟩ := FinAlg.termOp_pow_iff.mp htP'_term
      have hE'2 : ((𝒜.pow J').restrict U' hU'sub).Absorbs 2 E' := by
        obtain ⟨tU', htU'_term, htU'_eq⟩ := termOp_restrict_spec hU'sub
          (FinAlg.termOp_pow_of_termOp J' ht'_term)
        refine ⟨fun s ws hws => by
          choose fs hfsE hfsEq using hws
          refine ⟨((𝒜.pow J).restrict U hU).interp s fs, hEsub s fs hfsE, fun j => ?_⟩
          change 𝒜.interp s (fun r => (fs r).1 j.1) = 𝒜.interp s (fun r => (ws r).1 j)
          congr 1; funext r; exact hfsEq r j,
          tU', FinAlg.mem_clone_iff.mpr htU'_term, fun ws hws => ?_⟩
        have hex_f : ∀ r : Fin 2, ∃ f : U, (∀ j : J', f.1 j.1 = (ws r).1 j) ∧
            (ws r ∈ E' → f ∈ E) := fun r => by
          by_cases hr : ws r ∈ E'
          · obtain ⟨f, hfE, hfeq⟩ := hr; exact ⟨f, hfeq, fun _ => hfE⟩
          · obtain ⟨f, hfeq⟩ := (ws r).2; exact ⟨f, hfeq, fun h => (hr h).elim⟩
        choose fs hfsEq hfsE using hex_f
        refine ⟨tU fs, htU_abs fs fun i₁ i₂ hne => (hws i₁ i₂ hne).imp (hfsE i₁) (hfsE i₂),
          fun j => ?_⟩
        rw [htP'_eq, ht'_eq, htU'_eq]
        congr 1; funext r; exact hfsEq r j
      have hE'ne : E'.Nonempty :=
        ⟨⟨fun j => u₀.1 j.1, u₀, fun _ => rfl⟩, u₀, hu₀, fun _ => rfl⟩
      have hE'univ : E' = Set.univ := by
        by_contra hprop; exact ih hJ'card hU'sub hE'2 ⟨hE'ne, hprop⟩
      have hex_out : ∃ v : U, v ∉ E := by
        by_contra hall; push Not at hall; exact hEprop (Set.eq_univ_of_forall hall)
      obtain ⟨v, hvE⟩ := hex_out
      let wv : U' := ⟨fun j => v.1 j.1, v, fun _ => rfl⟩
      obtain ⟨f₀, hf₀E, hf₀eq⟩ := hE'univ ▸ Set.mem_univ wv
      let B : Set A := {a | ∃ f : U, f.1 j₀ = a ∧ ∀ j : J', f.1 j.1 = v.1 j.1}
      have hBsub : 𝒜.IsSubuniverse B := fun s as has => by
        choose fs hfs0 hfs' using has
        refine ⟨((𝒜.pow J).restrict U hU).interp s fs, ?_, fun j => ?_⟩
        · change 𝒜.interp s (fun r => (fs r).1 j₀) = 𝒜.interp s as
          congr 1; funext r; exact hfs0 r
        · change 𝒜.interp s (fun r => (fs r).1 j.1) = v.1 j.1
          rw [show (fun r => (fs r).1 j.1) = fun _ => v.1 j.1 from funext fun r => hfs' r j]
          exact hid s (v.1 j.1)
      let C : Set B := {a | ∃ f : U, f ∈ E ∧ f.1 j₀ = a.1 ∧ ∀ j : J', f.1 j.1 = v.1 j.1}
      have hC2 : (𝒜.restrict B hBsub).Absorbs 2 C := by
        obtain ⟨tB, htB_term, htB_eq⟩ := termOp_restrict_spec hBsub ht'_term
        refine ⟨fun s as has => by
          choose fs hfsE hfs0 hfs' using has
          refine ⟨((𝒜.pow J).restrict U hU).interp s fs, hEsub s fs hfsE, ?_, fun j => ?_⟩
          · change 𝒜.interp s (fun r => (fs r).1 j₀) = 𝒜.interp s (fun r => (as r).1)
            congr 1; funext r; exact hfs0 r
          · change 𝒜.interp s (fun r => (fs r).1 j.1) = v.1 j.1
            rw [show (fun r => (fs r).1 j.1) = fun _ => v.1 j.1 from funext fun r => hfs' r j]
            exact hid s (v.1 j.1),
          tB, FinAlg.mem_clone_iff.mpr htB_term, fun as has => ?_⟩
        have hex_f : ∀ r : Fin 2, ∃ f : U,
            f.1 j₀ = (as r).1 ∧ (∀ j : J', f.1 j.1 = v.1 j.1) ∧ (as r ∈ C → f ∈ E) := fun r => by
          by_cases hr : as r ∈ C
          · obtain ⟨f, hfE, hf0, hf'⟩ := hr; exact ⟨f, hf0, hf', fun _ => hfE⟩
          · obtain ⟨f, hf0, hf'⟩ := (as r).2; exact ⟨f, hf0, hf', fun h => (hr h).elim⟩
        choose fs hfs0 hfs' hfsE using hex_f
        refine ⟨tU fs, htU_abs fs fun i₁ i₂ hne => (has i₁ i₂ hne).imp (hfsE i₁) (hfsE i₂), ?_,
          fun j => ?_⟩
        · rw [htP'_eq, ht'_eq, htB_eq]; congr 1; funext r; exact hfs0 r
        · rw [htP'_eq, ht'_eq,
            show (fun r => (fs r).1 j.1) = fun _ => v.1 j.1 from funext fun r => hfs' r j]
          exact ht'_term.idempotent hid (v.1 j.1)
      have hCnt : IsNontrivial C := by
        refine ⟨⟨⟨f₀.1 j₀, f₀, rfl, hf₀eq⟩, f₀, hf₀E, rfl, hf₀eq⟩, fun hall => hvE ?_⟩
        have hvB : v.1 j₀ ∈ B := ⟨v, rfl, fun _ => rfl⟩
        obtain ⟨f, hfE, hf0, hf'⟩ := hall ▸ Set.mem_univ (⟨v.1 j₀, hvB⟩ : B)
        have hfv : f = v := Subtype.ext (funext fun j => by
          by_cases hj : j = j₀
          · subst hj; exact hf0
          · exact hf' ⟨j, hj⟩)
        rwa [← hfv]
      exact hno2 B hBsub C hC2 hCnt
  exact hind (Fintype.card I) rfl hS hD2

/-! ### Helper 2: Berman–Idziak–Marković–McKenzie–Valeriote–Willard (2010) Thm 2.12
(3-Cube Term ⇒ 3-Edge Term) -/

/-- A 7-ary `3`-cube operation `c(u_{012}, u_{01}, u_{02}, u_{12}, u_0, u_1, u_2)` on `A`. -/
private def IsThreeCubeOp {A : Type v} (c : (Fin 7 → A) → A) : Prop :=
  ∀ x y : A,
    c ![y, y, y, x, y, x, x] = x ∧
    c ![y, y, x, y, x, y, x] = x ∧
    c ![y, x, y, y, x, x, y] = x

/-- Explicit 3-step universal reduction (`7 → 6 → 5 → 4`, Berman et al. 2010 Theorem 2.12):
every `3`-cube term operation yields a `3`-edge term operation in the same clone. -/
private theorem exists_threeEdge_of_threeCube {A : Type v} {C : Clone A}
    {c : (Fin 7 → A) → A} (hc_clo : c ∈ C.ops 7) (hc_cube : IsThreeCubeOp c) :
    ∃ e : (Fin 4 → A) → A, e ∈ C.ops 4 ∧ IsThreeEdgeOp e := by
  have hc_id : ∀ x : A, c ![x, x, x, x, x, x, x] = x := fun x => (hc_cube x x).1
  have hc_r0 : ∀ x y : A, c ![y, y, y, x, y, x, x] = x := fun x y => (hc_cube x y).1
  have hc_r1 : ∀ x y : A, c ![y, y, x, y, x, y, x] = x := fun x y => (hc_cube x y).2.1
  have hc_r2 : ∀ x y : A, c ![y, x, y, y, x, x, y] = x := fun x y => (hc_cube x y).2.2
  -- Step 1 (`7 → 6`): drop column `(y, y, y)` to obtain a 6-ary operation `t6`.
  let c6 : (Fin 7 → Fin 6) → (Fin 6 → A) → A := fun π u => c (u ∘ π)
  have hc6_clo : ∀ π : Fin 7 → Fin 6, c6 π ∈ C.ops 6 := fun π =>
    C.minor (by decide : 0 < 7) (by decide : 0 < 6) hc_clo π
  let t6 : (Fin 6 → A) → A := fun u =>
    c ![c6 ![3, 0, 1, 1, 0, 0, 1] u, u 0, c6 ![3, 3, 1, 1, 3, 3, 1] u,
      c6 ![3, 0, 1, 5, 0, 4, 5] u, u 3, u 4, c6 ![0, 0, 1, 2, 3, 4, 5] u]
  have ht6_clo : t6 ∈ C.ops 6 := by
    convert C.comp (by decide : 0 < 7) (by decide : 0 < 6) hc_clo
      (g := ![c6 ![3, 0, 1, 1, 0, 0, 1], fun u => u 0, c6 ![3, 3, 1, 1, 3, 3, 1],
        c6 ![3, 0, 1, 5, 0, 4, 5], fun u => u 3, fun u => u 4, c6 ![0, 0, 1, 2, 3, 4, 5]])
      (fun r => by
        fin_cases r
        · exact hc6_clo _
        · exact C.proj 0
        · exact hc6_clo _
        · exact hc6_clo _
        · exact C.proj 3
        · exact C.proj 4
        · exact hc6_clo _) using 1
    funext u; dsimp only [t6]; congr 1; funext r; fin_cases r <;> rfl
  have ht6_r0 : ∀ x y : A, t6 ![y, y, x, y, x, x] = x := fun x y => by
    have h1 : c6 ![3, 0, 1, 1, 0, 0, 1] ![y, y, x, y, x, x] = y := by
      change c (![y, y, x, y, x, x] ∘ ![3, 0, 1, 1, 0, 0, 1]) = y
      convert hc_id y using 2; funext i; fin_cases i <;> rfl
    have h2 : c6 ![3, 3, 1, 1, 3, 3, 1] ![y, y, x, y, x, x] = y := by
      change c (![y, y, x, y, x, x] ∘ ![3, 3, 1, 1, 3, 3, 1]) = y
      convert hc_id y using 2; funext i; fin_cases i <;> rfl
    have h3 : c6 ![3, 0, 1, 5, 0, 4, 5] ![y, y, x, y, x, x] = x := by
      change c (![y, y, x, y, x, x] ∘ ![3, 0, 1, 5, 0, 4, 5]) = x
      convert hc_r0 x y using 2; funext i; fin_cases i <;> rfl
    have h4 : c6 ![0, 0, 1, 2, 3, 4, 5] ![y, y, x, y, x, x] = x := by
      change c (![y, y, x, y, x, x] ∘ ![0, 0, 1, 2, 3, 4, 5]) = x
      convert hc_r0 x y using 2; funext i; fin_cases i <;> rfl
    dsimp only [t6]; rw [h1, h2, h3, h4]
    exact hc_r0 x y
  have ht6_r1 : ∀ x y : A, t6 ![y, x, y, x, y, x] = x := fun x y => by
    have h1 : c6 ![3, 0, 1, 1, 0, 0, 1] ![y, x, y, x, y, x] = y := by
      change c (![y, x, y, x, y, x] ∘ ![3, 0, 1, 1, 0, 0, 1]) = y
      convert hc_r2 y x using 2; funext i; fin_cases i <;> rfl
    have h2 : c6 ![3, 3, 1, 1, 3, 3, 1] ![y, x, y, x, y, x] = x := by
      change c (![y, x, y, x, y, x] ∘ ![3, 3, 1, 1, 3, 3, 1]) = x
      convert hc_id x using 2; funext i; fin_cases i <;> rfl
    have h3 : c6 ![3, 0, 1, 5, 0, 4, 5] ![y, x, y, x, y, x] = y := by
      change c (![y, x, y, x, y, x] ∘ ![3, 0, 1, 5, 0, 4, 5]) = y
      convert hc_r2 y x using 2; funext i; fin_cases i <;> rfl
    have h4 : c6 ![0, 0, 1, 2, 3, 4, 5] ![y, x, y, x, y, x] = x := by
      change c (![y, x, y, x, y, x] ∘ ![0, 0, 1, 2, 3, 4, 5]) = x
      convert hc_r1 x y using 2; funext i; fin_cases i <;> rfl
    dsimp only [t6]; rw [h1, h2, h3, h4]
    exact hc_r1 x y
  have ht6_r2 : ∀ x y : A, t6 ![x, y, y, x, x, y] = x := fun x y => by
    let a : A := c ![x, x, y, y, x, x, y]
    have h1 : c6 ![3, 0, 1, 1, 0, 0, 1] ![x, y, y, x, x, y] = a := by
      change c (![x, y, y, x, x, y] ∘ ![3, 0, 1, 1, 0, 0, 1]) = a
      congr 1; funext i; fin_cases i <;> rfl
    have h2 : c6 ![3, 3, 1, 1, 3, 3, 1] ![x, y, y, x, x, y] = a := by
      change c (![x, y, y, x, x, y] ∘ ![3, 3, 1, 1, 3, 3, 1]) = a
      congr 1; funext i; fin_cases i <;> rfl
    have h3 : c6 ![3, 0, 1, 5, 0, 4, 5] ![x, y, y, x, x, y] = a := by
      change c (![x, y, y, x, x, y] ∘ ![3, 0, 1, 5, 0, 4, 5]) = a
      congr 1; funext i; fin_cases i <;> rfl
    have h4 : c6 ![0, 0, 1, 2, 3, 4, 5] ![x, y, y, x, x, y] = a := by
      change c (![x, y, y, x, x, y] ∘ ![0, 0, 1, 2, 3, 4, 5]) = a
      congr 1; funext i; fin_cases i <;> rfl
    dsimp only [t6]; rw [h1, h2, h3, h4]
    exact hc_r2 x a
  have ht6_id : ∀ x : A, t6 ![x, x, x, x, x, x] = x := fun x => ht6_r0 x x
  -- Step 2 (`6 → 5`): drop column `(x, y, y)` to obtain a 5-ary operation `t5`.
  let c5 : (Fin 6 → Fin 5) → (Fin 5 → A) → A := fun π u => t6 (u ∘ π)
  have hc5_clo : ∀ π : Fin 6 → Fin 5, c5 π ∈ C.ops 5 := fun π =>
    C.minor (by decide : 0 < 6) (by decide : 0 < 5) ht6_clo π
  let t5 : (Fin 5 → A) → A := fun u =>
    t6 ![c5 ![0, 0, 0, 3, 0, 0] u, c5 ![0, 0, 2, 3, 1, 2] u, c5 ![2, 3, 2, 3, 1, 3] u,
      c5 ![0, 0, 2, 3, 2, 2] u, u 3, c5 ![2, 0, 3, 2, 4, 3] u]
  have ht5_clo : t5 ∈ C.ops 5 := by
    convert C.comp (by decide : 0 < 6) (by decide : 0 < 5) ht6_clo
      (g := ![c5 ![0, 0, 0, 3, 0, 0], c5 ![0, 0, 2, 3, 1, 2], c5 ![2, 3, 2, 3, 1, 3],
        c5 ![0, 0, 2, 3, 2, 2], fun u => u 3, c5 ![2, 0, 3, 2, 4, 3]])
      (fun r => by
        fin_cases r
        · exact hc5_clo _
        · exact hc5_clo _
        · exact hc5_clo _
        · exact hc5_clo _
        · exact C.proj 3
        · exact hc5_clo _) using 1
    funext u; dsimp only [t5]; congr 1; funext r; fin_cases r <;> rfl
  have ht5_r0 : ∀ x y : A, t5 ![y, y, y, x, x] = x := fun x y => by
    let a : A := t6 ![y, y, y, x, y, y]
    have h1 : c5 ![0, 0, 0, 3, 0, 0] ![y, y, y, x, x] = a := by
      change t6 (![y, y, y, x, x] ∘ ![0, 0, 0, 3, 0, 0]) = a
      congr 1; funext i; fin_cases i <;> rfl
    have h2 : c5 ![0, 0, 2, 3, 1, 2] ![y, y, y, x, x] = a := by
      change t6 (![y, y, y, x, x] ∘ ![0, 0, 2, 3, 1, 2]) = a
      congr 1; funext i; fin_cases i <;> rfl
    have h3 : c5 ![2, 3, 2, 3, 1, 3] ![y, y, y, x, x] = x := by
      change t6 (![y, y, y, x, x] ∘ ![2, 3, 2, 3, 1, 3]) = x
      convert ht6_r1 x y using 2; funext i; fin_cases i <;> rfl
    have h4 : c5 ![0, 0, 2, 3, 2, 2] ![y, y, y, x, x] = a := by
      change t6 (![y, y, y, x, x] ∘ ![0, 0, 2, 3, 2, 2]) = a
      congr 1; funext i; fin_cases i <;> rfl
    have h5 : c5 ![2, 0, 3, 2, 4, 3] ![y, y, y, x, x] = x := by
      change t6 (![y, y, y, x, x] ∘ ![2, 0, 3, 2, 4, 3]) = x
      convert ht6_r0 x y using 2; funext i; fin_cases i <;> rfl
    dsimp only [t5]; rw [h1, h2, h3, h4, h5]
    exact ht6_r0 x a
  have ht5_r1 : ∀ x y : A, t5 ![y, x, x, y, x] = x := fun x y => by
    have h1 : c5 ![0, 0, 0, 3, 0, 0] ![y, x, x, y, x] = y := by
      change t6 (![y, x, x, y, x] ∘ ![0, 0, 0, 3, 0, 0]) = y
      convert ht6_id y using 2; funext i; fin_cases i <;> rfl
    have h2 : c5 ![0, 0, 2, 3, 1, 2] ![y, x, x, y, x] = x := by
      change t6 (![y, x, x, y, x] ∘ ![0, 0, 2, 3, 1, 2]) = x
      convert ht6_r0 x y using 2; funext i; fin_cases i <;> rfl
    have h3 : c5 ![2, 3, 2, 3, 1, 3] ![y, x, x, y, x] = y := by
      change t6 (![y, x, x, y, x] ∘ ![2, 3, 2, 3, 1, 3]) = y
      convert ht6_r1 y x using 2; funext i; fin_cases i <;> rfl
    have h4 : c5 ![0, 0, 2, 3, 2, 2] ![y, x, x, y, x] = x := by
      change t6 (![y, x, x, y, x] ∘ ![0, 0, 2, 3, 2, 2]) = x
      convert ht6_r0 x y using 2; funext i; fin_cases i <;> rfl
    have h5 : c5 ![2, 0, 3, 2, 4, 3] ![y, x, x, y, x] = x := by
      change t6 (![y, x, x, y, x] ∘ ![2, 0, 3, 2, 4, 3]) = x
      convert ht6_r2 x y using 2; funext i; fin_cases i <;> rfl
    dsimp only [t5]; rw [h1, h2, h3, h4, h5]
    exact ht6_r1 x y
  have ht5_r2 : ∀ x y : A, t5 ![x, y, x, x, y] = x := fun x y => by
    let b : A := t6 ![x, x, x, x, y, x]
    have h1 : c5 ![0, 0, 0, 3, 0, 0] ![x, y, x, x, y] = x := by
      change t6 (![x, y, x, x, y] ∘ ![0, 0, 0, 3, 0, 0]) = x
      convert ht6_id x using 2; funext i; fin_cases i <;> rfl
    have h2 : c5 ![0, 0, 2, 3, 1, 2] ![x, y, x, x, y] = b := by
      change t6 (![x, y, x, x, y] ∘ ![0, 0, 2, 3, 1, 2]) = b
      congr 1; funext i; fin_cases i <;> rfl
    have h3 : c5 ![2, 3, 2, 3, 1, 3] ![x, y, x, x, y] = b := by
      change t6 (![x, y, x, x, y] ∘ ![2, 3, 2, 3, 1, 3]) = b
      congr 1; funext i; fin_cases i <;> rfl
    have h4 : c5 ![0, 0, 2, 3, 2, 2] ![x, y, x, x, y] = x := by
      change t6 (![x, y, x, x, y] ∘ ![0, 0, 2, 3, 2, 2]) = x
      convert ht6_id x using 2; funext i; fin_cases i <;> rfl
    have h5 : c5 ![2, 0, 3, 2, 4, 3] ![x, y, x, x, y] = b := by
      change t6 (![x, y, x, x, y] ∘ ![2, 0, 3, 2, 4, 3]) = b
      congr 1; funext i; fin_cases i <;> rfl
    dsimp only [t5]; rw [h1, h2, h3, h4, h5]
    exact ht6_r2 x b
  have ht5_id : ∀ x : A, t5 ![x, x, x, x, x] = x := fun x => ht5_r0 x x
  -- Step 3 (`5 → 4`): drop column `(y, x, y)` to obtain the 4-ary `3`-edge operation `e`!
  let c4 : (Fin 5 → Fin 4) → (Fin 4 → A) → A := fun π u => t5 (u ∘ π)
  have hc4_clo : ∀ π : Fin 5 → Fin 4, c4 π ∈ C.ops 4 := fun π =>
    C.minor (by decide : 0 < 5) (by decide : 0 < 4) ht5_clo π
  let e : (Fin 4 → A) → A := fun u =>
    t5 ![c4 ![0, 2, 0, 2, 2] u, c4 ![0, 2, 0, 3, 3] u, c4 ![0, 3, 1, 2, 3] u, u 2, u 3]
  have he_clo : e ∈ C.ops 4 := by
    convert C.comp (by decide : 0 < 5) (by decide : 0 < 4) ht5_clo
      (g := ![c4 ![0, 2, 0, 2, 2], c4 ![0, 2, 0, 3, 3], c4 ![0, 3, 1, 2, 3],
        fun u => u 2, fun u => u 3])
      (fun r => by
        fin_cases r
        · exact hc4_clo _
        · exact hc4_clo _
        · exact hc4_clo _
        · exact C.proj 2
        · exact C.proj 3) using 1
    funext u; dsimp only [e]; congr 1; funext r; fin_cases r <;> rfl
  refine ⟨e, he_clo, fun x y => ⟨?_, ?_, ?_⟩⟩
  · -- Row 0: `e ![y, y, x, x] = x`
    let a : A := t5 ![y, x, y, x, x]
    have h1 : c4 ![0, 2, 0, 2, 2] ![y, y, x, x] = a := by
      change t5 (![y, y, x, x] ∘ ![0, 2, 0, 2, 2]) = a; congr 1; funext i; fin_cases i <;> rfl
    have h2 : c4 ![0, 2, 0, 3, 3] ![y, y, x, x] = a := by
      change t5 (![y, y, x, x] ∘ ![0, 2, 0, 3, 3]) = a; congr 1; funext i; fin_cases i <;> rfl
    have h3 : c4 ![0, 3, 1, 2, 3] ![y, y, x, x] = a := by
      change t5 (![y, y, x, x] ∘ ![0, 3, 1, 2, 3]) = a; congr 1; funext i; fin_cases i <;> rfl
    dsimp only [e]; rw [h1, h2, h3]
    exact ht5_r0 x a
  · -- Row 1: `e ![y, x, y, x] = x`
    have h1 : c4 ![0, 2, 0, 2, 2] ![y, x, y, x] = y := by
      change t5 (![y, x, y, x] ∘ ![0, 2, 0, 2, 2]) = y
      convert ht5_id y using 2; funext i; fin_cases i <;> rfl
    have h2 : c4 ![0, 2, 0, 3, 3] ![y, x, y, x] = x := by
      change t5 (![y, x, y, x] ∘ ![0, 2, 0, 3, 3]) = x
      convert ht5_r0 x y using 2; funext i; fin_cases i <;> rfl
    have h3 : c4 ![0, 3, 1, 2, 3] ![y, x, y, x] = x := by
      change t5 (![y, x, y, x] ∘ ![0, 3, 1, 2, 3]) = x
      convert ht5_r1 x y using 2; funext i; fin_cases i <;> rfl
    dsimp only [e]; rw [h1, h2, h3]
    exact ht5_r1 x y
  · -- Row 2: `e ![x, x, x, y] = x`
    have h1 : c4 ![0, 2, 0, 2, 2] ![x, x, x, y] = x := by
      change t5 (![x, x, x, y] ∘ ![0, 2, 0, 2, 2]) = x
      convert ht5_id x using 2; funext i; fin_cases i <;> rfl
    have h2 : c4 ![0, 2, 0, 3, 3] ![x, x, x, y] = y := by
      change t5 (![x, x, x, y] ∘ ![0, 2, 0, 3, 3]) = y
      convert ht5_r0 y x using 2; funext i; fin_cases i <;> rfl
    have h3 : c4 ![0, 3, 1, 2, 3] ![x, x, x, y] = x := by
      change t5 (![x, x, x, y] ∘ ![0, 3, 1, 2, 3]) = x
      convert ht5_r2 x y using 2; funext i; fin_cases i <;> rfl
    dsimp only [e]; rw [h1, h2, h3]
    exact ht5_r2 x y

/-! ### Helper 3: Kazda–Zhuk (2021) Theorem 4.5 (Ternary Generator + No Projective Subuniverse
⇒ 3-Cube Term) -/

private theorem exists_threeCube_of_no2abs {σ : AlgSignature.{u}} {A : Type v} [Finite A]
    {𝒜 : FinAlg σ A} (hid : 𝒜.IsIdempotent) (hMT : 𝒜.IsMinimalTaylor)
    (hno2 : ∀ (B : Set A) (hB : 𝒜.IsSubuniverse B) (C : Set B),
      (𝒜.restrict B hB).Absorbs 2 C → ¬ IsNontrivial C) :
    ∃ c : (Fin 7 → A) → A, c ∈ 𝒜.clone.ops 7 ∧ IsThreeCubeOp c := by
  classical
  have : Fintype A := Fintype.ofFinite A
  -- Step 1: Obtain a single ternary generator `f` of `Clo(𝒜)` via Theorems 5.22 & 5.23!
  obtain ⟨f, hf_clo, hsem, hmaj, hab, _, _⟩ := thm_unifiededges hid hMT
  have hf_gen : (FinAlg.ofOp (by decide : 0 < 3) f).clone = 𝒜.clone :=
    thm_single_operation_generates hid hMT hf_clo hsem hmaj
      (fun a b θ hθ fQ hfQ => (hab a b θ hθ fQ hfQ).1)
  -- Work in the finite power `𝒫 := 𝒜.pow (Fin m)` where `m = |A × A|`!
  let m := Fintype.card (A × A)
  let eI : A × A ≃ Fin m := Fintype.equivFin (A × A)
  let 𝒜pow := 𝒜.pow (Fin m)
  have h𝒫id : 𝒜pow.IsIdempotent := fun s u => funext fun i => hid s (u i)
  have h𝒫MT : 𝒜pow.IsMinimalTaylor := prop_MinimalVariety_pow hid hMT m
  let fP : (Fin 3 → Fin m → A) → (Fin m → A) := fun xs i => f (fun r => xs r i)
  have hfP_term : 𝒜pow.TermOp 3 fP :=
    FinAlg.termOp_pow_of_termOp (Fin m) (FinAlg.mem_clone_iff.mp hf_clo)
  -- For any subalgebra `D ≤ 𝒜pow` and nonempty proper subuniverse `C ⊊ D`, `fP` is NOT projective!
  have hf_not_proj : ∀ (D : Set (Fin m → A)) (hD : 𝒜pow.IsSubuniverse D)
      (C : Set (Fin m → A)), 𝒜pow.IsSubuniverse C → C ⊆ D → C.Nonempty → C ≠ D →
      ∀ k : Fin 3, ∃ u : Fin 3 → Fin m → A,
        (∀ r, u r ∈ D) ∧ u k ∈ C ∧ fP u ∉ C := by
    intro D hD C hC hCD hCne hCneD k
    by_contra hproj_k; push Not at hproj_k
    -- If `fP` is projective in coordinate `k` on `(D, C)`, then every operation in `Clo(D)` is
    -- projective on `CD := {x : D | x.1 ∈ C}`!
    let CD : Set D := {x : D | x.1 ∈ C}
    have hDMT : (𝒜pow.restrict D hD).IsMinimalTaylor :=
      prop_MinimalVariety_restrict h𝒫id h𝒫MT hD
    have hDid : (𝒜pow.restrict D hD).IsIdempotent := fun s x => Subtype.ext (h𝒫id s x.1)
    have hCD_proj : (𝒜pow.restrict D hD).IsProjective CD := by
      intro n g hg
      obtain ⟨gP, hgP_term, hgP_eq⟩ := FinAlg.termOp_of_restrict hD (FinAlg.mem_clone_iff.mp hg)
      obtain ⟨gA, hgA_term, hgA_eq⟩ := FinAlg.termOp_pow_iff.mp hgP_term
      have hgA_f : (FinAlg.ofOp (by decide : 0 < 3) f).TermOp n gA := by
        have hmem : gA ∈ (FinAlg.ofOp (by decide : 0 < 3) f).clone.ops n := by
          rw [hf_gen]; exact FinAlg.mem_clone_iff.mpr hgA_term
        exact FinAlg.mem_clone_iff.mp hmem
      have hind : ∀ {r : ℕ} {h : (Fin r → A) → A},
          (FinAlg.ofOp (by decide : 0 < 3) f).TermOp r h →
          ∃ j : Fin r, ∀ u : Fin r → Fin m → A, (∀ l, u l ∈ D) → u j ∈ C →
            (fun i => h (fun l => u l i)) ∈ C := by
        intro r h hh
        induction hh with
        | proj i => exact ⟨i, fun u _ huj => huj⟩
        | @comp s _ _ gs hgs ih =>
          cases s
          obtain ⟨j, hj⟩ := ih k
          refine ⟨j, fun u huD huj => ?_⟩
          have hgsD : ∀ r' : Fin 3, (fun i => gs r' (fun l => u l i)) ∈ D := fun r' => by
            have hr'A : gs r' ∈ 𝒜.clone.ops _ := by
              rw [← hf_gen]; exact FinAlg.mem_clone_iff.mpr (hgs r')
            exact hD.termOp (FinAlg.termOp_pow_of_termOp (Fin m) (FinAlg.mem_clone_iff.mp hr'A))
              huD
          exact hproj_k (fun r' i => gs r' (fun l => u l i)) hgsD (hj u huD huj)
      obtain ⟨j, hj⟩ := hind hgA_f
      refine ⟨j, fun xs hxj => ?_⟩
      change (g xs).1 ∈ C
      rw [hgP_eq, show gP (fun l => (xs l).1) = fun i => gA (fun l => (xs l).1 i) from
        funext fun i => hgA_eq (fun l => (xs l).1) i]
      exact hj (fun l => (xs l).1) (fun l => (xs l).2) hxj
    have hCD2 : (𝒜pow.restrict D hD).Absorbs 2 CD :=
      (thm_bin_abs hDid hDMT CD).1.mpr ((thm_bin_abs hDid hDMT CD).2.1.mpr hCD_proj)
    have hCDnt : IsNontrivial CD := by
      obtain ⟨c₀, hc₀⟩ := hCne
      refine ⟨⟨⟨c₀, hCD hc₀⟩, hc₀⟩, fun hall => hCneD (Set.Subset.antisymm hCD fun d hd => ?_)⟩
      have hmem : (⟨d, hd⟩ : D) ∈ CD := hall ▸ Set.mem_univ _
      exact hmem
    exact no2abs_pow_restrict hid hno2 hD hCD2 hCDnt
  -- Main Kazda–Zhuk (2021) Theorem 4.5 double induction on `|D₀| + |D₁| + |D₂|` and
  -- `|D₀ \ C₀| + |D₁ \ C₁| + |D₂ \ C₂|`!
  let 𝒫3 := 𝒜pow.pow (Fin 3)
  let R3 : (Fin 3 → Set (Fin m → A)) → (Fin 3 → Set (Fin m → A)) → Set (Fin 3 → Fin m → A) :=
    fun D C => {t | (∀ i, t i ∈ D i) ∧ ∃ i : Fin 3, t i ∈ C i}
  let hcard_set : Set (Fin m → A) → ℕ := fun S => (Finset.univ.filter (· ∈ S)).card
  have hmain : ∀ N : ℕ, ∀ (D : Fin 3 → Set (Fin m → A)),
      (∀ i, 𝒜pow.IsSubuniverse (D i)) →
      hcard_set (D 0) + hcard_set (D 1) + hcard_set (D 2) ≤ N →
      ∀ K : ℕ, ∀ (C : Fin 3 → Set (Fin m → A)),
        (∀ i, 𝒜pow.IsSubuniverse (C i)) → (∀ i, C i ⊆ D i) → (∀ i, (C i).Nonempty) →
        hcard_set (D 0 \ C 0) + hcard_set (D 1 \ C 1) + hcard_set (D 2 \ C 2) ≤ K →
        ∀ t : Fin 3 → Fin m → A, (∀ i, t i ∈ D i) → t ∈ 𝒫3.Sg (R3 D C) := by
    intro N
    induction N using Nat.strong_induction_on with
    | ind N ihN =>
      intro D hD hND K
      induction K using Nat.strong_induction_on with
      | ind K ihK =>
        intro C hC hCD hCne hKC t htD
        by_cases hfull : C 0 = D 0 ∨ C 1 = D 1 ∨ C 2 = D 2
        · refine 𝒫3.subset_sg _ ⟨htD, ?_⟩
          rcases hfull with h0 | h1 | h2
          · exact ⟨0, h0.symm ▸ htD 0⟩
          · exact ⟨1, h1.symm ▸ htD 1⟩
          · exact ⟨2, h2.symm ▸ htD 2⟩
        push Not at hfull
        rcases hfull with ⟨hC0ne, hC1ne, hC2ne⟩
        have hlt_card : ∀ {X Y : Set (Fin m → A)}, X ⊆ Y → X ≠ Y → hcard_set X < hcard_set Y :=
          fun {X Y} hXY hne => by
            refine Finset.card_lt_card ⟨fun x hx => ?_, fun hle => hne (Set.Subset.antisymm hXY
              fun y hy => ?_)⟩
            · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢; exact hXY hx
            · have := hle (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy⟩)
              simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using this
        -- Check whether some `C i` is NOT a maximal proper subuniverse of `D i`!
        by_cases hnonmax : ∃ (i₀ : Fin 3) (M : Set (Fin m → A)),
            𝒜pow.IsSubuniverse M ∧ C i₀ ⊆ M ∧ M ⊆ D i₀ ∧ C i₀ ≠ M ∧ M ≠ D i₀
        · obtain ⟨i₀, M, hM, hCM, hMD, hCMne, hMDne⟩ := hnonmax
          let D' : Fin 3 → Set (Fin m → A) := Function.update D i₀ M
          have hD'sub : ∀ i, 𝒜pow.IsSubuniverse (D' i) := fun i => by
            by_cases hi : i = i₀
            · subst hi; simpa [D'] using hM
            · simp [D', Function.update_of_ne hi, hD i]
          have hCD' : ∀ i, C i ⊆ D' i := fun i => by
            by_cases hi : i = i₀
            · subst hi; simpa [D'] using hCM
            · simp [D', Function.update_of_ne hi, hCD i]
          have hD'card_lt : hcard_set (D' 0) + hcard_set (D' 1) + hcard_set (D' 2) < N := by
            have hlt := hlt_card hMD hMDne
            have hsum : hcard_set (D' 0) + hcard_set (D' 1) + hcard_set (D' 2) +
                hcard_set (D i₀) =
                hcard_set (D 0) + hcard_set (D 1) + hcard_set (D 2) + hcard_set M := by
              fin_cases i₀ <;> simp [D'] <;> ring
            omega
          have hR3_sub : R3 D' C ⊆ R3 D C := fun u ⟨huD', huC⟩ =>
            ⟨fun i => by
              by_cases hi : i = i₀
              · subst hi; exact hMD (by simpa [D'] using huD' i)
              · simpa [D', Function.update_of_ne hi] using huD' i, huC⟩
          have hM_in : ∀ u : Fin 3 → Fin m → A, (∀ i, u i ∈ D' i) → u ∈ 𝒫3.Sg (R3 D C) :=
            fun u hu => 𝒫3.sg_mono hR3_sub
              (ihN _ hD'card_lt D' hD'sub le_rfl _ C hC hCD' hCne le_rfl u hu)
          let C' : Fin 3 → Set (Fin m → A) := Function.update C i₀ M
          have hC'sub : ∀ i, 𝒜pow.IsSubuniverse (C' i) := fun i => by
            by_cases hi : i = i₀
            · subst hi; simpa [C'] using hM
            · simp [C', Function.update_of_ne hi, hC i]
          have hC'D : ∀ i, C' i ⊆ D i := fun i => by
            by_cases hi : i = i₀
            · subst hi; simpa [C'] using hMD
            · simp [C', Function.update_of_ne hi, hCD i]
          have hC'ne : ∀ i, (C' i).Nonempty := fun i => by
            by_cases hi : i = i₀
            · subst hi; simpa [C'] using (hCne i).mono hCM
            · simp [C', Function.update_of_ne hi, hCne i]
          have hC'card_lt :
              hcard_set (D 0 \ C' 0) + hcard_set (D 1 \ C' 1) + hcard_set (D 2 \ C' 2) < K := by
            have hss : D i₀ \ M ⊆ D i₀ \ C i₀ := fun x ⟨hxD, hxM⟩ => ⟨hxD, fun hxC => hxM (hCM hxC)⟩
            have hne : D i₀ \ M ≠ D i₀ \ C i₀ := fun heq =>
              hCMne (Set.Subset.antisymm hCM fun x hxM => by
                by_contra hxC
                have hmem : x ∈ D i₀ \ C i₀ := ⟨hMD hxM, hxC⟩
                rw [← heq] at hmem; exact hmem.2 hxM)
            have hlt := hlt_card hss hne
            have hsum : hcard_set (D 0 \ C' 0) + hcard_set (D 1 \ C' 1) +
                hcard_set (D 2 \ C' 2) + hcard_set (D i₀ \ C i₀) =
                hcard_set (D 0 \ C 0) + hcard_set (D 1 \ C 1) + hcard_set (D 2 \ C 2) +
                hcard_set (D i₀ \ M) := by
              fin_cases i₀ <;> simp [C'] <;> ring
            omega
          have hR3_C'_sub : R3 D C' ⊆ 𝒫3.Sg (R3 D C) := fun u ⟨huD, i, hui⟩ => by
            by_cases hi : i = i₀
            · subst hi
              have huD' : ∀ j, u j ∈ D' j := fun j => by
                by_cases hj : j = i
                · subst hj; simpa [D', C'] using hui
                · simp [D', Function.update_of_ne hj, huD j]
              exact hM_in u huD'
            · exact 𝒫3.subset_sg _ ⟨huD, i, by simpa [C', Function.update_of_ne hi] using hui⟩
          exact 𝒫3.sg_min (𝒫3.sg_isSubuniverse _) hR3_C'_sub
            (ihK _ hC'card_lt C' hC'sub hC'D hC'ne le_rfl t htD)
        · -- Case 2: EVERY `C i` is a maximal proper subuniverse of `D i`!
          push Not at hnonmax
          have hmax : ∀ (i : Fin 3) (w : Fin m → A), w ∈ D i → w ∉ C i →
              𝒜pow.Sg (C i ∪ {w}) = D i := fun i w hwD hwC => by
            let M := 𝒜pow.Sg (C i ∪ {w})
            have hMsub : 𝒜pow.IsSubuniverse M := 𝒜pow.sg_isSubuniverse _
            have hCM : C i ⊆ M := fun x hx => 𝒜pow.subset_sg _ (Or.inl hx)
            have hMD : M ⊆ D i := 𝒜pow.sg_min (hD i) (Set.union_subset (hCD i)
              (Set.singleton_subset_iff.mpr hwD))
            have hCMne : C i ≠ M := fun heq => hwC (heq ▸ 𝒜pow.subset_sg _ (Or.inr rfl))
            exact hnonmax i M hMsub hCM hMD hCMne
          obtain ⟨u0, hu0D, hu0C, hfu0⟩ :=
            hf_not_proj (D 0) (hD 0) (C 0) (hC 0) (hCD 0) (hCne 0) hC0ne 0
          obtain ⟨u1, hu1D, hu1C, hfu1⟩ :=
            hf_not_proj (D 1) (hD 1) (C 1) (hC 1) (hCD 1) (hCne 1) hC1ne 1
          obtain ⟨u2, hu2D, hu2C, hfu2⟩ :=
            hf_not_proj (D 2) (hD 2) (C 2) (hC 2) (hCD 2) (hCne 2) hC2ne 2
          let ts : Fin 3 → Fin 3 → Fin m → A := fun r => ![u0 r, u1 r, u2 r]
          have hts_in : ∀ r : Fin 3, ts r ∈ 𝒫3.Sg (R3 D C) := fun r =>
            𝒫3.subset_sg _ ⟨fun i => by fin_cases i; exacts [hu0D r, hu1D r, hu2D r],
              ⟨r, by fin_cases r; exacts [hu0C, hu1C, hu2C]⟩⟩
          let w0 := fP u0; let w1 := fP u1; let w2 := fP u2
          have hw_in : (![w0, w1, w2] : Fin 3 → Fin m → A) ∈ 𝒫3.Sg (R3 D C) := by
            have hmem := (𝒫3.sg_isSubuniverse (R3 D C)).termOp
              (FinAlg.termOp_pow_of_termOp (Fin 3) hfP_term) hts_in
            convert hmem using 1; funext i; fin_cases i <;> rfl
          have hw0D : w0 ∈ D 0 := (hD 0).termOp hfP_term hu0D
          have hw1D : w1 ∈ D 1 := (hD 1).termOp hfP_term hu1D
          have hw2D : w2 ∈ D 2 := (hD 2).termOp hfP_term hu2D
          -- Step 2a: `∀ x ∈ D 0, ![x, w1, w2] ∈ Sg(R3 D C)`
          have hstep0 : ∀ x ∈ D 0, (![x, w1, w2] : Fin 3 → Fin m → A) ∈ 𝒫3.Sg (R3 D C) := by
            have hS : 𝒜pow.IsSubuniverse
                {x | (![x, w1, w2] : Fin 3 → Fin m → A) ∈ 𝒫3.Sg (R3 D C)} :=
              fun s xs hxs => by
                have hm := (𝒫3.sg_isSubuniverse (R3 D C)) s (fun r => ![xs r, w1, w2]) hxs
                change (![𝒜pow.interp s xs, w1, w2] : Fin 3 → Fin m → A) ∈ 𝒫3.Sg (R3 D C)
                convert hm using 1; funext i; fin_cases i
                · rfl
                · exact (h𝒫id s w1).symm
                · exact (h𝒫id s w2).symm
            intro x hx
            have hxM : x ∈ 𝒜pow.Sg (C 0 ∪ {w0}) := (hmax 0 w0 hw0D hfu0).symm ▸ hx
            exact 𝒜pow.sg_min hS (by
              rintro z (hz | rfl)
              · exact 𝒫3.subset_sg _ ⟨fun i => by fin_cases i; exacts [hCD 0 hz, hw1D, hw2D],
                  ⟨0, hz⟩⟩
              · exact hw_in) hxM
          -- Step 2b: `∀ x ∈ D 0, ∀ y ∈ D 1, ![x, y, w2] ∈ Sg(R3 D C)`
          have hstep1 : ∀ x ∈ D 0, ∀ y ∈ D 1,
              (![x, y, w2] : Fin 3 → Fin m → A) ∈ 𝒫3.Sg (R3 D C) := by
            intro x hx
            have hS : 𝒜pow.IsSubuniverse {y | (![x, y, w2] : Fin 3 → Fin m → A) ∈ 𝒫3.Sg (R3 D C)} :=
              fun s ys hys => by
                have hm := (𝒫3.sg_isSubuniverse (R3 D C)) s (fun r => ![x, ys r, w2]) hys
                change (![x, 𝒜pow.interp s ys, w2] : Fin 3 → Fin m → A) ∈ 𝒫3.Sg (R3 D C)
                convert hm using 1; funext i; fin_cases i
                · exact (h𝒫id s x).symm
                · rfl
                · exact (h𝒫id s w2).symm
            intro y hy
            have hyM : y ∈ 𝒜pow.Sg (C 1 ∪ {w1}) := (hmax 1 w1 hw1D hfu1).symm ▸ hy
            exact 𝒜pow.sg_min hS (by
              rintro z (hz | rfl)
              · exact 𝒫3.subset_sg _ ⟨fun i => by fin_cases i; exacts [hx, hCD 1 hz, hw2D],
                  ⟨1, hz⟩⟩
              · exact hstep0 x hx) hyM
          -- Step 2c: `∀ x ∈ D 0, ∀ y ∈ D 1, ∀ z ∈ D 2, ![x, y, z] ∈ Sg(R3 D C)`
          have hstep2 : ∀ x ∈ D 0, ∀ y ∈ D 1, ∀ z ∈ D 2,
              (![x, y, z] : Fin 3 → Fin m → A) ∈ 𝒫3.Sg (R3 D C) := by
            intro x hx y hy
            have hS : 𝒜pow.IsSubuniverse {z | (![x, y, z] : Fin 3 → Fin m → A) ∈ 𝒫3.Sg (R3 D C)} :=
              fun s zs hzs => by
                have hm := (𝒫3.sg_isSubuniverse (R3 D C)) s (fun r => ![x, y, zs r]) hzs
                change (![x, y, 𝒜pow.interp s zs] : Fin 3 → Fin m → A) ∈ 𝒫3.Sg (R3 D C)
                convert hm using 1; funext i; fin_cases i
                · exact (h𝒫id s x).symm
                · exact (h𝒫id s y).symm
                · rfl
            intro z hz
            have hzM : z ∈ 𝒜pow.Sg (C 2 ∪ {w2}) := (hmax 2 w2 hw2D hfu2).symm ▸ hz
            exact 𝒜pow.sg_min hS (by
              rintro u (hu | rfl)
              · exact 𝒫3.subset_sg _ ⟨fun i => by fin_cases i; exacts [hx, hy, hCD 2 hu],
                  ⟨2, hu⟩⟩
              · exact hstep1 x hx y hy) hzM
          have ht_eq : t = ![t 0, t 1, t 2] := funext fun i => by fin_cases i <;> rfl
          rw [ht_eq]; exact hstep2 (t 0) (htD 0) (t 1) (htD 1) (t 2) (htD 2)
  -- Apply `hmain` to `D_i := 𝒜pow.sgPair π0 π1` and `C_i := {π1}`!
  let π0 : Fin m → A := fun i => (eI.symm i).1
  let π1 : Fin m → A := fun i => (eI.symm i).2
  let D0 : Set (Fin m → A) := 𝒜pow.sgPair π0 π1
  have hD0sub : 𝒜pow.IsSubuniverse D0 := 𝒜pow.sg_isSubuniverse {π0, π1}
  have hπ0D : π0 ∈ D0 := 𝒜pow.left_mem_sgPair π0 π1
  have hπ1D : π1 ∈ D0 := 𝒜pow.right_mem_sgPair π0 π1
  let Scube : Set (Fin 3 → Fin m → A) :=
    {![π1, π1, π1], ![π1, π1, π0], ![π1, π0, π1], ![π0, π1, π1],
     ![π1, π0, π0], ![π0, π1, π0], ![π0, π0, π1]}
  -- Show `R3 (fun _ => D0) (fun _ => {π1}) ⊆ 𝒫3.Sg Scube`!
  have hpair_prod : ∀ {X : Set (Fin 3 → Fin m → A)}, 𝒫3.IsSubuniverse X →
      ∀ (i₀ : Fin 3) (c₀ : Fin m → A),
      (∀ (a b : Fin m → A), (a = π0 ∨ a = π1) → (b = π0 ∨ b = π1) →
        (fun i : Fin 3 => if i = i₀ then c₀
          else if i = (if i₀ = 0 then (1 : Fin 3) else 0) then a else b) ∈ X) →
      ∀ u : Fin 3 → Fin m → A, (∀ i, u i ∈ D0) → u i₀ = c₀ → u ∈ X := by
    intro X hX i₀ c₀ hgen u huD hui₀
    let j1 : Fin 3 := if i₀ = 0 then 1 else 0
    let j2 : Fin 3 := if i₀ = 2 then 1 else 2
    have hneq : i₀ ≠ j1 ∧ i₀ ≠ j2 ∧ j1 ≠ j2 := by fin_cases i₀ <;> decide
    let mk : (Fin m → A) → (Fin m → A) → (Fin 3 → Fin m → A) :=
      fun a b i => if i = i₀ then c₀ else if i = j1 then a else b
    have hmk_u : mk (u j1) (u j2) = u := funext fun i => by
      dsimp only [mk]
      by_cases hi0 : i = i₀
      · subst hi0; simp [hui₀]
      · by_cases hi1 : i = j1
        · subst hi1; simp [hi0]
        · have hi2 : i = j2 := by
            revert hi0 hi1; dsimp only [j1, j2]; fin_cases i₀ <;> fin_cases i <;> decide
          subst hi2; simp [hi0, hi1]
    have hstepA : ∀ a ∈ D0, ∀ b : Fin m → A, (b = π0 ∨ b = π1) → mk a b ∈ X := fun a ha b hb => by
      have hS : 𝒜pow.IsSubuniverse {x | mk x b ∈ X} := fun s xs hxs => by
        have hm := hX s (fun r => mk (xs r) b) hxs
        change mk (𝒜pow.interp s xs) b ∈ X
        convert hm using 1; funext i
        change (if i = i₀ then c₀ else if i = j1 then 𝒜pow.interp s xs else b) =
          𝒜pow.interp s (fun r => if i = i₀ then c₀ else if i = j1 then xs r else b)
        split_ifs
        · exact (h𝒫id s c₀).symm
        · rfl
        · exact (h𝒫id s b).symm
      exact 𝒜pow.sg_min hS (by
        rintro z (hz | hz)
        · rw [hz]; exact hgen π0 b (Or.inl rfl) hb
        · rw [hz]; exact hgen π1 b (Or.inr rfl) hb) ha
    have hstepB : ∀ a ∈ D0, ∀ b ∈ D0, mk a b ∈ X := fun a ha b hb => by
      have hS : 𝒜pow.IsSubuniverse {y | mk a y ∈ X} := fun s ys hys => by
        have hm := hX s (fun r => mk a (ys r)) hys
        change mk a (𝒜pow.interp s ys) ∈ X
        convert hm using 1; funext i
        change (if i = i₀ then c₀ else if i = j1 then a else 𝒜pow.interp s ys) =
          𝒜pow.interp s (fun r => if i = i₀ then c₀ else if i = j1 then a else ys r)
        split_ifs
        · exact (h𝒫id s c₀).symm
        · exact (h𝒫id s a).symm
        · rfl
      exact 𝒜pow.sg_min hS (by
        rintro z (hz | hz)
        · rw [hz]; exact hstepA a ha π0 (Or.inl rfl)
        · rw [hz]; exact hstepA a ha π1 (Or.inr rfl)) hb
    rw [← hmk_u]; exact hstepB (u j1) (huD j1) (u j2) (huD j2)
  have hR3_in_Scube : R3 (fun _ => D0) (fun _ => {π1}) ⊆ 𝒫3.Sg Scube := by
    rintro u ⟨huD, i₀, hui₀⟩
    refine hpair_prod (𝒫3.sg_isSubuniverse Scube) i₀ π1 (fun a b ha hb => ?_) u huD hui₀
    refine 𝒫3.subset_sg Scube ?_
    fin_cases i₀ <;> rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · right; right; right; right; left; funext i; fin_cases i <;> rfl
    · right; right; left; funext i; fin_cases i <;> rfl
    · right; left; funext i; fin_cases i <;> rfl
    · left; funext i; fin_cases i <;> rfl
    · right; right; right; right; right; left; funext i; fin_cases i <;> rfl
    · right; right; right; left; funext i; fin_cases i <;> rfl
    · right; left; funext i; fin_cases i <;> rfl
    · left; funext i; fin_cases i <;> rfl
    · right; right; right; right; right; right; funext i; fin_cases i <;> rfl
    · right; right; right; left; funext i; fin_cases i <;> rfl
    · right; right; left; funext i; fin_cases i <;> rfl
    · left; funext i; fin_cases i <;> rfl
  have h000 : (![π0, π0, π0] : Fin 3 → Fin m → A) ∈ 𝒫3.Sg Scube :=
    𝒫3.sg_min (𝒫3.sg_isSubuniverse Scube) hR3_in_Scube
      (hmain _ (fun _ => D0) (fun _ => hD0sub) le_rfl _ (fun _ => {π1})
        (fun _ => 𝒜pow.isSubuniverse_singleton h𝒫id π1)
        (fun _ => Set.singleton_subset_iff.mpr hπ1D)
        (fun _ => ⟨π1, rfl⟩) le_rfl ![π0, π0, π0]
        (fun i => by fin_cases i <;> exact hπ0D))
  -- Unpack `![π0, π0, π0] ∈ 𝒫3.Sg Scube` into a 7-ary `3`-cube operation `c ∈ 𝒜.clone.ops 7`!
  let W : Set (Fin 3 → Fin m → A) := {q | ∃ c : (Fin 7 → A) → A, c ∈ 𝒜.clone.ops 7 ∧
    (∀ x y : A, c ![y, y, y, x, y, x, x] = q 0 (eI (x, y))) ∧
    (∀ x y : A, c ![y, y, x, y, x, y, x] = q 1 (eI (x, y))) ∧
    (∀ x y : A, c ![y, x, y, y, x, x, y] = q 2 (eI (x, y)))}
  have hWsub : 𝒫3.IsSubuniverse W := fun s qs hqs => by
    choose cs hcs h0 h1 h2 using hqs
    refine ⟨fun u => 𝒜.interp s (fun r => cs r u),
      𝒜.clone.comp (σ.arity_pos s) (by decide : 0 < 7) (𝒜.interp_mem_clone s) hcs,
      fun x y => by
        change 𝒜.interp s (fun r => cs r ![y, y, y, x, y, x, x]) =
          𝒜.interp s (fun r => qs r 0 (eI (x, y)))
        congr 1; funext r; exact h0 r x y,
      fun x y => by
        change 𝒜.interp s (fun r => cs r ![y, y, x, y, x, y, x]) =
          𝒜.interp s (fun r => qs r 1 (eI (x, y)))
        congr 1; funext r; exact h1 r x y,
      fun x y => by
        change 𝒜.interp s (fun r => cs r ![y, x, y, y, x, x, y]) =
          𝒜.interp s (fun r => qs r 2 (eI (x, y)))
        congr 1; funext r; exact h2 r x y⟩
  have hWgen : Scube ⊆ W := by
    rintro q (rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · exact ⟨fun u => u 0, 𝒜.clone.proj 0, fun _ _ => by simp [π1], fun _ _ => by simp [π1],
        fun _ _ => by simp [π1]⟩
    · exact ⟨fun u => u 1, 𝒜.clone.proj 1, fun _ _ => by simp [π1], fun _ _ => by simp [π1],
        fun _ _ => by simp [π0]⟩
    · exact ⟨fun u => u 2, 𝒜.clone.proj 2, fun _ _ => by simp [π1], fun _ _ => by simp [π0],
        fun _ _ => by simp [π1]⟩
    · exact ⟨fun u => u 3, 𝒜.clone.proj 3, fun _ _ => by simp [π0], fun _ _ => by simp [π1],
        fun _ _ => by simp [π1]⟩
    · exact ⟨fun u => u 4, 𝒜.clone.proj 4, fun _ _ => by simp [π1], fun _ _ => by simp [π0],
        fun _ _ => by simp [π0]⟩
    · exact ⟨fun u => u 5, 𝒜.clone.proj 5, fun _ _ => by simp [π0], fun _ _ => by simp [π1],
        fun _ _ => by simp [π0]⟩
    · exact ⟨fun u => u 6, 𝒜.clone.proj 6, fun _ _ => by simp [π0], fun _ _ => by simp [π0],
        fun _ _ => by simp [π1]⟩
  obtain ⟨c, hc_clo, hc0, hc1, hc2⟩ := 𝒫3.sg_min hWsub hWgen h000
  exact ⟨c, hc_clo, fun x y => ⟨by simpa [π0] using hc0 x y, by simpa [π0] using hc1 x y,
    by simpa [π0] using hc2 x y⟩⟩

/-! ### Helper 4: Berman et al. (2010) Thm 3.4 & Cor 3.6 (3-Edge Term ⇒ Few Subpowers) -/

private theorem hasFewSubpowers_of_threeEdge {σ : AlgSignature.{u}} {A : Type v} [Finite A]
    {𝒜 : FinAlg σ A} {e : (Fin 4 → A) → A} (he_clo : e ∈ 𝒜.clone.ops 4)
    (he_edge : IsThreeEdgeOp e) :
    𝒜.HasFewSubpowers := by
  classical
  have : Fintype A := Fintype.ofFinite A
  let a := Fintype.card A
  let c := max 3 (4 * a ^ 2 * (a + 1) + 4 * (a + 1))
  refine ⟨c, fun n => ?_⟩
  -- For any subpower `R ≤ 𝒜^n`, build a compact generating set `G ⊆ R` of size
  -- `≤ 1 + n^2 * a^2 + 2 * n * a^2` consisting of: 1 base element (if nonempty), 1 witness per
  -- `≤ 2`-projection `(i, j, x, y)`, and 2 elements per fork `(m, x, y)`!
  let eP : (Fin 4 → Fin n → A) → (Fin n → A) := fun us i => e (fun r => us r i)
  have heP_term : (𝒜.pow (Fin n)).TermOp 4 eP :=
    FinAlg.termOp_pow_of_termOp (Fin n) (FinAlg.mem_clone_iff.mp he_clo)
  -- Index type for the compact generator tuple (one `Option (Fin n → A)` per slot):
  let Idx := Unit ⊕ (Fin n × Fin n × A × A) ⊕ (Fin n × A × A × Bool)
  have hcompact : ∀ (R : Set (Fin n → A)), (𝒜.pow (Fin n)).IsSubuniverse R →
      ∃ g : Idx → Option (Fin n → A),
        (𝒜.pow (Fin n)).Sg {t | ∃ idx : Idx, g idx = some t} = R := by
    intro R hR
    by_cases hRne : R.Nonempty
    · obtain ⟨t₀, ht₀⟩ := hRne
      let g : Idx → Option (Fin n → A) := fun idx =>
        match idx with
        | Sum.inl () => some t₀
        | Sum.inr (Sum.inl (i, j, x, y)) =>
            if h : ∃ w ∈ R, w i = x ∧ w j = y then some h.choose else none
        | Sum.inr (Sum.inr (m, x, y, b)) =>
            if h : ∃ p : (Fin n → A) × (Fin n → A),
                p.1 ∈ R ∧ p.2 ∈ R ∧ (∀ i : Fin n, i.1 < m.1 → p.1 i = p.2 i) ∧
                p.1 m = x ∧ p.2 m = y then
              some (if b then h.choose.2 else h.choose.1)
            else none
      let G : Set (Fin n → A) := {t | ∃ idx : Idx, g idx = some t}
      have hGR : G ⊆ R := by
        rintro t ⟨idx, hidx⟩
        rcases idx with ⟨⟩ | ⟨⟨i, j, x, y⟩ | ⟨m, x, y, b⟩⟩
        · simp only [g, Option.some.injEq] at hidx; exact hidx ▸ ht₀
        · by_cases h : ∃ w ∈ R, w i = x ∧ w j = y
          · simp only [g, h, ↓reduceDIte, Option.some.injEq] at hidx
            exact hidx ▸ h.choose_spec.1
          · simp only [g, h, ↓reduceDIte, reduceCtorEq] at hidx
        · by_cases h : ∃ p : (Fin n → A) × (Fin n → A),
              p.1 ∈ R ∧ p.2 ∈ R ∧ (∀ i : Fin n, i.1 < m.1 → p.1 i = p.2 i) ∧
              p.1 m = x ∧ p.2 m = y
          · simp only [g, h, ↓reduceDIte, Option.some.injEq] at hidx
            rw [← hidx]; cases b
            · exact h.choose_spec.1
            · exact h.choose_spec.2.1
          · simp only [g, h, ↓reduceDIte, reduceCtorEq] at hidx
      let H := (𝒜.pow (Fin n)).Sg G
      have hHsub : (𝒜.pow (Fin n)).IsSubuniverse H := (𝒜.pow (Fin n)).sg_isSubuniverse G
      have hHR : H ⊆ R := (𝒜.pow (Fin n)).sg_min hR hGR
      have hpair : ∀ (i j : Fin n) {t : Fin n → A}, t ∈ R →
          ∃ w ∈ H, w i = t i ∧ w j = t j := fun i j t ht => by
        have hex : ∃ w ∈ R, w i = t i ∧ w j = t j := ⟨t, ht, rfl, rfl⟩
        refine ⟨hex.choose, (𝒜.pow (Fin n)).subset_sg G ⟨Sum.inr (Sum.inl (i, j, t i, t j)), ?_⟩,
          hex.choose_spec.2.1, hex.choose_spec.2.2⟩
        simp [g, hex]
      have hfork : ∀ (m : Fin n) {u v : Fin n → A}, u ∈ R → v ∈ R →
          (∀ i : Fin n, i.1 < m.1 → u i = v i) →
          ∃ u' ∈ H, ∃ v' ∈ H, (∀ i : Fin n, i.1 < m.1 → u' i = v' i) ∧
            u' m = u m ∧ v' m = v m := fun m u v hu hv hpre => by
        have hex : ∃ p : (Fin n → A) × (Fin n → A),
            p.1 ∈ R ∧ p.2 ∈ R ∧ (∀ i : Fin n, i.1 < m.1 → p.1 i = p.2 i) ∧
            p.1 m = u m ∧ p.2 m = v m := ⟨(u, v), hu, hv, hpre, rfl, rfl⟩
        refine ⟨hex.choose.1,
          (𝒜.pow (Fin n)).subset_sg G ⟨Sum.inr (Sum.inr (m, u m, v m, false)), by
            simp only [g, hex, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte]⟩,
          hex.choose.2,
          (𝒜.pow (Fin n)).subset_sg G ⟨Sum.inr (Sum.inr (m, u m, v m, true)), by
            simp only [g, hex, ↓reduceDIte, ↓reduceIte]⟩,
          hex.choose_spec.2.2.1, hex.choose_spec.2.2.2.1, hex.choose_spec.2.2.2.2⟩
      -- Outer induction on `m ≤ n`: every `t ∈ R` is matched on `{0, ..., m - 1}` by some `h ∈ H`!
      have houter : ∀ m : ℕ, m ≤ n → ∀ t ∈ R, ∃ h ∈ H, ∀ i : Fin n, i.1 < m → h i = t i := by
        intro m
        induction m with
        | zero =>
          intro _ t _
          exact ⟨t₀, (𝒜.pow (Fin n)).subset_sg G ⟨Sum.inl (), rfl⟩,
            fun i hi => (Nat.not_lt_zero _ hi).elim⟩
        | succ m ihm =>
          intro hm t ht
          obtain ⟨g₁, hg₁H, hg₁pre⟩ := ihm (Nat.le_of_succ_le hm) t ht
          let mFin : Fin n := ⟨m, hm⟩
          obtain ⟨u₀, hu₀H, v₀, hv₀H, hpre₀, hu₀m, hv₀m⟩ :=
            hfork mFin (hHR hg₁H) ht hg₁pre
          -- Inner induction on `r ≤ m`: pull `(u, v)` to match `t` on `{0, ..., r - 1}`!
          have hinner : ∀ r : ℕ, r ≤ m →
              ∃ u ∈ H, ∃ v ∈ H,
                (∀ i : Fin n, i.1 < r → u i = t i ∧ v i = t i) ∧
                (∀ i : Fin n, i.1 < m → u i = v i) ∧
                u mFin = g₁ mFin ∧ v mFin = t mFin := by
            intro r
            induction r with
            | zero =>
              intro _
              exact ⟨u₀, hu₀H, v₀, hv₀H, fun i hi => (Nat.not_lt_zero _ hi).elim,
                hpre₀, hu₀m, hv₀m⟩
            | succ r ihr =>
              intro hr
              obtain ⟨u, huH, v, hvH, hpre_r, hpre_m, hum, hvm⟩ := ihr (Nat.le_of_succ_le hr)
              let rFin : Fin n := ⟨r, Nat.lt_trans hr hm⟩
              obtain ⟨w, hwH, hwr, hwm⟩ := hpair rFin mFin ht
              let u' : Fin n → A := eP ![u, u, g₁, w]
              let v' : Fin n → A := eP ![u, v, g₁, w]
              have hu'H : u' ∈ H := hHsub.termOp heP_term (fun k => by
                fin_cases k; exacts [huH, huH, hg₁H, hwH])
              have hv'H : v' ∈ H := hHsub.termOp heP_term (fun k => by
                fin_cases k; exacts [huH, hvH, hg₁H, hwH])
              refine ⟨u', hu'H, v', hv'H, fun i hi => ?_, fun i hi => ?_, ?_, ?_⟩
              · by_cases hir : i.1 < r
                · obtain ⟨hui, hvi⟩ := hpre_r i hir
                  have hgi : g₁ i = t i := hg₁pre i (Nat.lt_trans hir hr)
                  have he1 : u' i = t i := by
                    change e (fun k => (![u, u, g₁, w] k) i) = t i
                    convert (he_edge (t i) (w i)).2.2 using 1
                    congr 1; funext k; fin_cases k <;> simp [hui, hgi]
                  have he2 : v' i = t i := by
                    change e (fun k => (![u, v, g₁, w] k) i) = t i
                    convert (he_edge (t i) (w i)).2.2 using 1
                    congr 1; funext k; fin_cases k <;> simp [hui, hvi, hgi]
                  exact ⟨he1, he2⟩
                · have hieq : i = rFin := Fin.ext (by dsimp only [rFin]; omega)
                  subst hieq
                  have huvr : u rFin = v rFin := hpre_m rFin hr
                  have hgr : g₁ rFin = t rFin := hg₁pre rFin hr
                  have he1 : u' rFin = t rFin := by
                    change e (fun k => (![u, u, g₁, w] k) rFin) = t rFin
                    convert (he_edge (t rFin) (u rFin)).1 using 1
                    congr 1; funext k; fin_cases k <;> simp [hgr, hwr]
                  have he2 : v' rFin = t rFin := by
                    change e (fun k => (![u, v, g₁, w] k) rFin) = t rFin
                    convert (he_edge (t rFin) (u rFin)).1 using 1
                    congr 1; funext k; fin_cases k <;> simp [huvr, hgr, hwr]
                  exact ⟨he1, he2⟩
              · have huvi : u i = v i := hpre_m i hi
                change e (fun k => (![u, u, g₁, w] k) i) = e (fun k => (![u, v, g₁, w] k) i)
                congr 1; funext k; fin_cases k <;> simp [huvi]
              · change e (fun k => (![u, u, g₁, w] k) mFin) = g₁ mFin
                convert (he_edge (g₁ mFin) (t mFin)).2.2 using 1
                congr 1; funext k; fin_cases k <;> simp [hum, hwm]
              · change e (fun k => (![u, v, g₁, w] k) mFin) = t mFin
                convert (he_edge (t mFin) (g₁ mFin)).2.1 using 1
                congr 1; funext k; fin_cases k <;> simp [hum, hvm, hwm]
          obtain ⟨_, _, v, hvH, hpre_m, _, _, hvm⟩ := hinner m le_rfl
          refine ⟨v, hvH, fun i hi => ?_⟩
          by_cases him : i.1 < m
          · exact (hpre_m i him).2
          · have hieq : i = mFin := Fin.ext (by dsimp only [mFin]; omega)
            rw [hieq]; exact hvm
      refine ⟨g, Set.Subset.antisymm hHR fun t ht => ?_⟩
      obtain ⟨h, hhH, hheq⟩ := houter n le_rfl t ht
      have hteq : h = t := funext fun i => hheq i i.2
      rwa [← hteq]
    · -- Empty subuniverse `R = ∅`: `g := fun _ => none` generates `∅`!
      have hRempty : R = ∅ := Set.not_nonempty_iff_eq_empty.mp hRne
      refine ⟨fun _ => none, Set.Subset.antisymm ?_ (hRempty ▸ Set.empty_subset _)⟩
      exact (𝒜.pow (Fin n)).sg_min hR (by rintro t ⟨_, h⟩; simp only [reduceCtorEq] at h)
  -- Count the number of functions `Idx → Option (Fin n → A)`!
  choose gen hgen using fun R : {R : Set (Fin n → A) // (𝒜.pow (Fin n)).IsSubuniverse R} =>
    hcompact R.1 R.2
  have hgen_inj : Function.Injective gen := fun R₁ R₂ h => Subtype.ext (by
    rw [← hgen R₁, ← hgen R₂, h])
  have hcard_le : Nat.card {R : Set (Fin n → A) // (𝒜.pow (Fin n)).IsSubuniverse R} ≤
      Nat.card (Idx → Option (Fin n → A)) :=
    Nat.card_le_card_of_injective gen hgen_inj
  have hIdx_card : Fintype.card Idx = 1 + n * n * a * a + n * a * a * 2 := by
    simp only [Idx, Fintype.card_sum, Fintype.card_unit, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_bool, a]
    ring
  have hOpt_card : Fintype.card (Option (Fin n → A)) = a ^ n + 1 := by
    simp only [Fintype.card_option, Fintype.card_fun, Fintype.card_fin, a]
  have hpow_bound : (a ^ n + 1) ^ (Fintype.card Idx) ≤ 2 ^ (c * (n + 1) ^ c) := by
    have ha_le : a ≤ 2 ^ a := le_of_lt Nat.lt_two_pow_self
    have han : a ^ n ≤ 2 ^ (a * n) := by
      calc a ^ n ≤ (2 ^ a) ^ n := Nat.pow_le_pow_left ha_le n
        _ = 2 ^ (a * n) := (pow_mul 2 a n).symm
    have hopt_le : a ^ n + 1 ≤ 2 ^ (a * n + 1) := by
      have h1 : 1 ≤ 2 ^ (a * n) := Nat.one_le_pow _ _ (by decide)
      calc a ^ n + 1 ≤ 2 ^ (a * n) + 2 ^ (a * n) := Nat.add_le_add han h1
        _ = 2 ^ (a * n + 1) := by rw [pow_succ, mul_two]
    have hIdx_le : Fintype.card Idx ≤ (4 * a ^ 2 + 4) * (n + 1) ^ 2 := by
      rw [hIdx_card]
      have h1 : n * n ≤ (n + 1) ^ 2 := by nlinarith
      have h2 : n ≤ (n + 1) ^ 2 := by nlinarith
      have h3 : 1 ≤ (n + 1) ^ 2 := by nlinarith
      nlinarith
    have han1_le : a * n + 1 ≤ (a + 1) * (n + 1) := by nlinarith
    have hc3 : 3 ≤ c := le_max_left _ _
    have hc_coeff : (a + 1) * (4 * a ^ 2 + 4) ≤ c := by
      dsimp only [c]
      have hle := le_max_right 3 (4 * a ^ 2 * (a + 1) + 4 * (a + 1))
      linarith
    have hexp : (a * n + 1) * Fintype.card Idx ≤ c * (n + 1) ^ c := by
      calc (a * n + 1) * Fintype.card Idx
          ≤ ((a + 1) * (n + 1)) * ((4 * a ^ 2 + 4) * (n + 1) ^ 2) :=
            Nat.mul_le_mul han1_le hIdx_le
        _ = ((a + 1) * (4 * a ^ 2 + 4)) * (n + 1) ^ 3 := by ring
        _ ≤ c * (n + 1) ^ c := Nat.mul_le_mul hc_coeff
            (Nat.pow_le_pow_right (Nat.succ_pos n) hc3)
    calc (a ^ n + 1) ^ (Fintype.card Idx)
        ≤ (2 ^ (a * n + 1)) ^ (Fintype.card Idx) := Nat.pow_le_pow_left hopt_le _
      _ = 2 ^ ((a * n + 1) * Fintype.card Idx) := (pow_mul 2 _ _).symm
      _ ≤ 2 ^ (c * (n + 1) ^ c) := Nat.pow_le_pow_right (by decide) hexp
  refine le_trans hcard_le ?_
  rw [Nat.card_eq_fintype_card, Fintype.card_fun, hOpt_card]
  exact hpow_bound

/-! ### Helper 5: Semilattice Does Not Have Few Subpowers -/

private theorem not_hasFewSubpowers_orBoolOp :
    ¬ (FinAlg.ofOp (by decide : 0 < 2) orBoolOp).HasFewSubpowers := by
  classical
  rintro ⟨c, hc⟩
  let 𝒜or := FinAlg.ofOp (by decide : 0 < 2) orBoolOp
  -- Elementary exponential-vs-polynomial bound: `∃ k, c * (2 * k + 1) ^ c < 2 ^ k`!
  have hsq : ∀ t : ℕ, 5 ≤ t → t ^ 2 < 2 ^ t := by
    intro t ht
    induction t with
    | zero => omega
    | succ t ih =>
      by_cases h5 : 5 ≤ t
      · have ih' := ih h5
        have hlin : 2 * t + 1 < t ^ 2 := by nlinarith
        calc (t + 1) ^ 2 = t ^ 2 + (2 * t + 1) := by ring
          _ < t ^ 2 + t ^ 2 := Nat.add_lt_add_left hlin _
          _ = 2 * t ^ 2 := by ring
          _ < 2 * 2 ^ t := Nat.mul_lt_mul_of_pos_left ih' (by decide)
          _ = 2 ^ (t + 1) := by rw [pow_succ, mul_comm]
      · have ht4 : t = 4 := by omega
        subst ht4; decide
  let t := max 5 (2 * c + 3)
  have ht5 : 5 ≤ t := le_max_left _ _
  have ht2c : 2 * c + 3 ≤ t := le_max_right _ _
  have htsq : t ^ 2 < 2 ^ t := hsq t ht5
  let k := (c + 1) * t
  have hexp_lt : c * (2 * k + 1) ^ c < 2 ^ k := by
    have h1 : c < 2 ^ t := by
      have : c < t ^ 2 := by nlinarith
      exact lt_trans this htsq
    have h2 : 2 * k + 1 ≤ 2 ^ t := by
      have : 2 * k + 1 ≤ t ^ 2 := by dsimp only [k]; nlinarith
      exact le_of_lt (lt_of_le_of_lt this htsq)
    calc c * (2 * k + 1) ^ c
        ≤ c * (2 ^ t) ^ c := Nat.mul_le_mul_left c (Nat.pow_le_pow_left h2 c)
      _ < 2 ^ t * (2 ^ t) ^ c :=
          Nat.mul_lt_mul_of_pos_right h1 (Nat.pow_pos (Nat.pow_pos (by decide)))
      _ = (2 ^ t) ^ (c + 1) := by rw [pow_succ, mul_comm]
      _ = 2 ^ k := by rw [← pow_mul, mul_comm]
  -- Construct `2 ^ (2 ^ k)` distinct subpowers of `𝒜or^(2 * k)` via middle-layer antichain!
  let wt : (Fin (2 * k) → Bool) → ℕ := fun x => (Finset.univ.filter fun i => x i = true).card
  let M : Set (Fin (2 * k) → Bool) := {x | wt x = k}
  let U : Set (Fin (2 * k) → Bool) := {x | k < wt x}
  let mkSub : Set M → Set (Fin (2 * k) → Bool) := fun T => (Subtype.val '' T) ∪ U
  have hmk_sub : ∀ T : Set M, (𝒜or.pow (Fin (2 * k))).IsSubuniverse (mkSub T) := by
    intro T s xs hxs
    cases s
    let x := xs (0 : Fin 2)
    let y := xs (1 : Fin 2)
    have hx : x ∈ mkSub T := hxs (0 : Fin 2)
    have hy : y ∈ mkSub T := hxs (1 : Fin 2)
    change (fun i => x i || y i) ∈ mkSub T
    by_cases hxy : x = y
    · have heq : (fun i => x i || y i) = x := funext fun i => by rw [hxy]; cases y i <;> rfl
      rw [heq]; exact hx
    · right
      change k < wt (fun i => x i || y i)
      have hsup_x : (Finset.univ.filter fun i => x i = true) ⊆
          (Finset.univ.filter fun i => (x i || y i) = true) := fun i hi => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.or_eq_true] at hi ⊢
        exact Or.inl hi
      have hsup_y : (Finset.univ.filter fun i => y i = true) ⊆
          (Finset.univ.filter fun i => (x i || y i) = true) := fun i hi => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.or_eq_true] at hi ⊢
        exact Or.inr hi
      rcases hx with ⟨⟨x', hx'M⟩, _, hxx'⟩ | hxU
      · rcases hy with ⟨⟨y', hy'M⟩, _, hyy'⟩ | hyU
        · -- Both `x, y` have weight `k` and `x ≠ y`, so `x || y` has weight `> k`!
          have hxM : wt x = k := hxx' ▸ hx'M
          have hyM : wt y = k := hyy' ▸ hy'M
          have hex : ∃ i : Fin (2 * k), x i = false ∧ y i = true := by
            by_contra hno; push Not at hno
            have hle : (Finset.univ.filter fun i => y i = true) ⊆
                (Finset.univ.filter fun i => x i = true) := fun i hi => by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
              cases hxi : x i
              · exact (hno i hxi hi).elim
              · rfl
            have heq_set : (Finset.univ.filter fun i => y i = true) =
                (Finset.univ.filter fun i => x i = true) :=
              Finset.eq_of_subset_of_card_le hle (by change wt x ≤ wt y; rw [hxM, hyM])
            apply hxy; funext i
            have hi := Finset.ext_iff.mp heq_set i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
            cases h1 : x i <;> cases h2 : y i <;> simp_all
          obtain ⟨i₀, hxi₀, hyi₀⟩ := hex
          have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsup_x, fun heq => by
            have hmem : i₀ ∈ Finset.univ.filter fun i => (x i || y i) = true := by
              simp [hyi₀]
            rw [← heq] at hmem; simp [hxi₀] at hmem⟩)
          change wt x < wt (fun i => x i || y i) at hlt
          rw [hxM] at hlt; exact hlt
        · exact lt_of_lt_of_le hyU (Finset.card_le_card hsup_y)
      · exact lt_of_lt_of_le hxU (Finset.card_le_card hsup_x)
  have hmk_inj : Function.Injective (fun T : Set M =>
      (⟨mkSub T, hmk_sub T⟩ : {R // (𝒜or.pow (Fin (2 * k))).IsSubuniverse R})) := by
    intro T₁ T₂ h
    have heq : mkSub T₁ = mkSub T₂ := congrArg Subtype.val h
    ext ⟨x, hxM⟩
    have hnotU : x ∉ U := fun hU => by change k < wt x at hU; change wt x = k at hxM; omega
    constructor
    · intro h1
      have hm : x ∈ mkSub T₂ := heq ▸ Or.inl ⟨⟨x, hxM⟩, h1, rfl⟩
      rcases hm with ⟨y, hy, hyx⟩ | hU
      · exact (Subtype.ext hyx : y = ⟨x, hxM⟩) ▸ hy
      · exact (hnotU hU).elim
    · intro h2
      have hm : x ∈ mkSub T₁ := heq.symm ▸ Or.inl ⟨⟨x, hxM⟩, h2, rfl⟩
      rcases hm with ⟨y, hy, hyx⟩ | hU
      · exact (Subtype.ext hyx : y = ⟨x, hxM⟩) ▸ hy
      · exact (hnotU hU).elim
  -- Lower bound `2 ^ k ≤ |M|` via paired coordinates `(2*j, 2*j + 1)`!
  let pairVec : (Fin k → Bool) → Fin (2 * k) → Bool := fun f i =>
    if i.1 % 2 = 0 then f ⟨i.1 / 2, by have := i.2; omega⟩
    else !f ⟨i.1 / 2, by have := i.2; omega⟩
  have hpair_M : ∀ f : Fin k → Bool, pairVec f ∈ M := fun f => by
    change (Finset.univ.filter fun i : Fin (2 * k) => pairVec f i = true).card = k
    let φ : Fin k → Fin (2 * k) := fun j =>
      if f j = true then ⟨2 * j.1, by have := j.2; omega⟩
      else ⟨2 * j.1 + 1, by have := j.2; omega⟩
    have hφ_inj : Function.Injective φ := fun j₁ j₂ h => by
      have hv := congrArg Fin.val h
      dsimp only [φ] at hv
      split_ifs at hv <;> (dsimp only at hv; exact Fin.ext (by omega))
    have hset : Finset.univ.filter (fun i : Fin (2 * k) => pairVec f i = true) =
        Finset.univ.image φ := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hi
        let j : Fin k := ⟨i.1 / 2, by have := i.2; omega⟩
        refine ⟨j, ?_⟩
        dsimp only [pairVec] at hi; dsimp only [φ, j]
        by_cases heven : i.1 % 2 = 0
        · simp only [heven, ↓reduceIte] at hi
          simp only [hi, ↓reduceIte]; apply Fin.ext; dsimp only; omega
        · simp only [heven, ↓reduceIte, Bool.not_eq_true'] at hi
          simp only [hi, Bool.false_eq_true, ↓reduceIte]; apply Fin.ext; dsimp only; omega
      · rintro ⟨j, rfl⟩
        dsimp only [φ, pairVec]
        cases hfj : f j
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have hdiv : (2 * j.1 + 1) / 2 = j.1 := by omega
          simp [hdiv, hfj]
        · simp only [↓reduceIte]
          have hev : (2 * j.1) % 2 = 0 := by omega
          have hdiv : (2 * j.1) / 2 = j.1 := by omega
          simp [hev, hdiv, hfj]
    rw [hset, Finset.card_image_of_injective _ hφ_inj, Finset.card_univ, Fintype.card_fin]
  have hpair_inj : Function.Injective (fun f : Fin k → Bool =>
      (⟨pairVec f, hpair_M f⟩ : M)) := fun f₁ f₂ h => by
    funext j
    have hv := congrFun (congrArg Subtype.val h) ⟨2 * j.1, by have := j.2; omega⟩
    dsimp only [pairVec] at hv
    have hev : (2 * j.1) % 2 = 0 := by omega
    have hdiv : (2 * j.1) / 2 = j.1 := by omega
    simpa [hev, hdiv] using hv
  have hcardM : 2 ^ k ≤ Nat.card M := by
    have h1 := Nat.card_le_card_of_injective _ hpair_inj
    rwa [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at h1
  have hcard_sub : 2 ^ (Nat.card M) ≤
      Nat.card {R : Set (Fin (2 * k) → Bool) // (𝒜or.pow (Fin (2 * k))).IsSubuniverse R} := by
    have h1 := Nat.card_le_card_of_injective _ hmk_inj
    have : Fintype M := Fintype.ofFinite M
    have hSet : Nat.card (Set M) = 2 ^ (Nat.card M) := by
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_set]
    rwa [hSet] at h1
  have hcontra : 2 ^ (2 ^ k) ≤ 2 ^ (c * (2 * k + 1) ^ c) :=
    le_trans (Nat.pow_le_pow_right (by decide) hcardM) (le_trans hcard_sub (hc (2 * k)))
  have hle_exp : 2 ^ k ≤ c * (2 * k + 1) ^ c :=
    (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hcontra
  omega

/-! ### Theorem 6.2 (`thm:s-free`) -/

/-- Theorem 6.2 (`thm:s-free`): for any finite idempotent minimal Taylor algebra `𝒜`, the
following are equivalent:
(i) `𝒜` is `s`-free (omits semilattice edges);
(ii) no subalgebra of `𝒜` has a nontrivial 2-absorbing subuniverse;
(iii) `𝒜` has a 3-edge term operation;
(iv) `𝒜` has few subpowers. -/
theorem thm_s_free {σ : AlgSignature.{u}} {A : Type v} [Finite A] {𝒜 : FinAlg σ A}
    (hid : 𝒜.IsIdempotent) (hMT : 𝒜.IsMinimalTaylor) :
    (𝒜.IsSFree ↔
      ∀ (B : Set A) (hB : 𝒜.IsSubuniverse B) (C : Set B),
        (𝒜.restrict B hB).Absorbs 2 C → ¬ IsNontrivial C) ∧
    ((∀ (B : Set A) (hB : 𝒜.IsSubuniverse B) (C : Set B),
        (𝒜.restrict B hB).Absorbs 2 C → ¬ IsNontrivial C) ↔
      ∃ e : (Fin 4 → A) → A, e ∈ 𝒜.clone.ops 4 ∧ IsThreeEdgeOp e) ∧
    ((∃ e : (Fin 4 → A) → A, e ∈ 𝒜.clone.ops 4 ∧ IsThreeEdgeOp e) ↔
      𝒜.HasFewSubpowers) := by
  have hi_to_ii : 𝒜.IsSFree →
      ∀ (B : Set A) (hB : 𝒜.IsSubuniverse B) (C : Set B),
        (𝒜.restrict B hB).Absorbs 2 C → ¬ IsNontrivial C := by
    intro hS B hB C hC2 ⟨hCne, hCprop⟩
    have hex_out : ∃ a : B, a ∉ C := by
      by_contra hall; push Not at hall; exact hCprop (Set.eq_univ_of_forall hall)
    obtain ⟨a, ha⟩ := hex_out
    have hBid : (𝒜.restrict B hB).IsIdempotent := fun s x => Subtype.ext (hid s x.1)
    have hBMT : (𝒜.restrict B hB).IsMinimalTaylor := prop_MinimalVariety_restrict hid hMT hB
    obtain ⟨b, _, hab_s, _⟩ := (prop_inside_abs hBid hBMT hCne ha).1 hC2
    obtain ⟨θ, hθs, _⟩ := hab_s
    exact isSFree_restrict hB hS a b ⟨θ, hθs⟩
  have hii_to_iii :
      (∀ (B : Set A) (hB : 𝒜.IsSubuniverse B) (C : Set B),
        (𝒜.restrict B hB).Absorbs 2 C → ¬ IsNontrivial C) →
      ∃ e : (Fin 4 → A) → A, e ∈ 𝒜.clone.ops 4 ∧ IsThreeEdgeOp e := by
    intro hno2
    obtain ⟨c, hc_clo, hc_cube⟩ := exists_threeCube_of_no2abs hid hMT hno2
    exact exists_threeEdge_of_threeCube hc_clo hc_cube
  have hiii_to_iv :
      (∃ e : (Fin 4 → A) → A, e ∈ 𝒜.clone.ops 4 ∧ IsThreeEdgeOp e) → 𝒜.HasFewSubpowers := by
    rintro ⟨e, he_clo, he_edge⟩
    exact hasFewSubpowers_of_threeEdge he_clo he_edge
  have hiv_to_i : 𝒜.HasFewSubpowers → 𝒜.IsSFree := by
    intro ⟨c, hc⟩ a b ⟨θ, hθsem⟩
    obtain ⟨⟨e, _, _, hec⟩, _, _⟩ := thm_minimaledgesquotients_semilattice hid hMT hθsem
    apply not_hasFewSubpowers_orBoolOp
    refine ⟨c, fun n => ?_⟩
    -- Pull back every subpower `R ≤ (Bool; ∨)^n` to a subpower of `𝒜^n` via `e`, `θ`, and
    -- inclusion `Sg_𝒜(a, b) ⊆ A`!
    let 𝒜or := FinAlg.ofOp (by decide : 0 < 2) orBoolOp
    let liftSub : {R : Set (Fin n → Bool) // (𝒜or.pow (Fin n)).IsSubuniverse R} →
        {S : Set (Fin n → A) // (𝒜.pow (Fin n)).IsSubuniverse S} := fun R =>
      ⟨{x : Fin n → A | ∃ h : ∀ i, x i ∈ 𝒜.sgPair a b,
        (fun i => e (Quotient.mk θ.toSetoid ⟨x i, h i⟩)) ∈ R.1},
        fun s xs hxs => by
          have hmem : ∀ i : Fin n, 𝒜.interp s (fun r => xs r i) ∈ 𝒜.sgPair a b := fun i =>
            (𝒜.sg_isSubuniverse {a, b}) s (fun r => xs r i) (fun r => (hxs r).1 i)
          refine ⟨hmem, ?_⟩
          have hsym_or : (fun u : Fin (σ.arity s) → Bool =>
              e (((𝒜.sgPairAlg a b).quotient θ).interp s (fun r => e.symm (u r)))) ∈
              orClone.ops (σ.arity s) := by
            rw [← hec]
            change (fun q => e.symm (e (((𝒜.sgPairAlg a b).quotient θ).interp s
              (fun r => e.symm (e (q r)))))) ∈
              ((𝒜.sgPairAlg a b).quotient θ).clone.ops (σ.arity s)
            convert ((𝒜.sgPairAlg a b).quotient θ).interp_mem_clone s using 1
            funext q; simp
          have hres := R.2.termOp
            (FinAlg.termOp_pow_of_termOp (Fin n) (FinAlg.mem_clone_iff.mp hsym_or))
            (fun r => (hxs r).2)
          convert hres using 1
          funext i
          have hq := FinAlg.quotient_interp_mk (𝒜.sgPairAlg a b) θ s
            (fun r => ⟨xs r i, (hxs r).1 i⟩)
          have hq' : (Quotient.mk θ.toSetoid ⟨𝒜.interp s (fun r => xs r i), hmem i⟩) =
              ((𝒜.sgPairAlg a b).quotient θ).interp s
                (fun r => Quotient.mk θ.toSetoid ⟨xs r i, (hxs r).1 i⟩) := hq.symm
          change e (Quotient.mk θ.toSetoid ⟨𝒜.interp s (fun r => xs r i), hmem i⟩) = _
          rw [hq']; congr 1; congr 1; funext r; exact (e.symm_apply_apply _).symm⟩
    have hlift_inj : Function.Injective liftSub := fun R₁ R₂ h => Subtype.ext (by
      have heq : (liftSub R₁).1 = (liftSub R₂).1 := congrArg Subtype.val h
      ext u
      choose xs hxs using fun i => Quotient.exists_rep (e.symm (u i))
      have h1 : (fun i => (xs i).1) ∈ (liftSub R₁).1 ↔ u ∈ R₁.1 := by
        simp only [liftSub, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨_, hmem⟩
          convert hmem using 1; funext i; rw [hxs i, e.apply_symm_apply]
        · intro hu
          refine ⟨fun i => (xs i).2, ?_⟩
          convert hu using 1; funext i; rw [hxs i, e.apply_symm_apply]
      have h2 : (fun i => (xs i).1) ∈ (liftSub R₂).1 ↔ u ∈ R₂.1 := by
        simp only [liftSub, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨_, hmem⟩
          convert hmem using 1; funext i; rw [hxs i, e.apply_symm_apply]
        · intro hu
          refine ⟨fun i => (xs i).2, ?_⟩
          convert hu using 1; funext i; rw [hxs i, e.apply_symm_apply]
      rw [← h1, ← h2, heq])
    exact le_trans (Nat.card_le_card_of_injective liftSub hlift_inj) (hc n)
  exact ⟨⟨hi_to_ii, fun h => hiv_to_i (hiii_to_iv (hii_to_iii h))⟩,
    ⟨hii_to_iii, fun h => hi_to_ii (hiv_to_i (hiii_to_iv h))⟩,
    ⟨hiii_to_iv, fun h => hii_to_iii (hi_to_ii (hiv_to_i h))⟩⟩

end

end Papers.arxiv_2104_11808
