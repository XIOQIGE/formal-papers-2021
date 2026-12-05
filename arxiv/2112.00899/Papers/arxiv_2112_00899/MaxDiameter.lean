module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James East, Michael Hendriksen, Laurence
   Park, "On the enumeration of integer tetrahedra", arXiv:2112.00899,
   https://arxiv.org/abs/2112.00899. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_00899.Burnside
public import Papers.arxiv_2112_00899.DiameterBounds
public import Mathlib.Order.Lex
public import Mathlib.Order.Prod.Lex.Basic

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Geometry.Euclidean.Volume.Triangle
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2112_00899.Triangles

/-!
# Sum Decompositions, Enumeration Algorithm, and Maximal-Diameter Formulas

Sum decompositions by perimeter and diameter, the base-marked-triangle enumeration algorithm with
lexicographically maximal opposite-pair orbit representatives, exact closed-form counts at the
maximal-diameter boundaries `n = 3d + 3` and `n = 3d + 4`, and the `n = 3d + 5` conjecture from
East–Hendriksen–Park, *"On the enumeration of integer tetrahedra"* (`arXiv:2112.00899`), under
standard Lean axioms:

1. **Sum decompositions**: full and proper orbit-count identities `tn_eq_sum_tnd`,
   `tn'_eq_sum_tnd'`, `td_eq_sum_tnd`, and `td'_eq_sum_tnd'` over the tight `Icc` support ranges.
2. **Base-marked triangle algorithm**: computable `baseMarkedTriangles`, `S₄`-invariant
   lexicographic maximum `pairTupleLexMax`, computable representative set `algoRepSet`, and the
   exact cardinality identity `card_algoRepSet_eq_tnd`.
3. **Maximal-diameter boundary `n = 3d + 3`**: `tnd_three_mul_add_three` (`(d + 1) / 2`) and
   ceiling formulation `tnd_three_mul_add_three_eq_ceil` (`⌈d / 2⌉`), via circle-gap constraints
   (`natAbs_B_sub_c_lt_a`, `natAbs_C_sub_b_lt_a`), `altitude_gt_inv_sqrt_two`, and the
   `S₄`-invariant edge multiset.
4. **Next diagonal `n = 3d + 4`**: complete proof of `tnd_three_mul_add_four` (`d - 1`) via
   orbit reduction, elimination of the `a = 1` case, `(a1)`/`(a2)` classification,
   `altitude_gt_one_of_two_le` for `(a1)`, an exact polynomial positivity identity for `(a2)`,
   `permDoubleSwap` symmetry, and separation by `oppPairMultiset` and `edgeMultiset`.
5. **Linear `n = 3d + 5` conjecture and checks**: `Conj3dAdd5` with `conj3dAdd5_def` and verified
   boundary evaluations `tnd_eight_one` and `tnd_eleven_two`.

## Main declarations

- `tn_eq_sum_tnd`, `tn'_eq_sum_tnd'`, `td_eq_sum_tnd`, `td'_eq_sum_tnd'`
- `baseMarkedTriangles`, `pairTupleKey`, `tuple6ToLex`, `lex6Max`, `pairTupleLexMax`,
  `algoValidPair`, `algoPairKey`, `algoRepSet`, `card_algoRepSet_eq_tnd`
- `oppPairMultiset`, `edgeMultiset`, `tnd_three_mul_add_three`, `tnd_three_mul_add_three_eq_ceil`
- `tnd_three_mul_add_four`
- `Conj3dAdd5`, `conj3dAdd5_def`, `tnd_eight_one`, `tnd_eleven_two`

## Source correspondence

- Problem  (sum decompositions):
  `tn_eq_sum_tnd`, `tn'_eq_sum_tnd'`, `td_eq_sum_tnd`, `td'_eq_sum_tnd'`.
- Section , steps –:
  `baseMarkedTriangles`, `pairTupleLexMax`, `algoRepSet`, `card_algoRepSet_eq_tnd`.
- Section :
  - Lemma : `tnd_three_mul_add_three`, `tnd_three_mul_add_three_eq_ceil`.
  - Lemma : `tnd_three_mul_add_four`.
  - Equation  and Table :
    `Conj3dAdd5`, `conj3dAdd5_def`, `tnd_eight_one`, `tnd_eleven_two`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2112_00899

open scoped RealInnerProductSpace

/-! ### 1. Sum decompositions by diameter and perimeter -/

private lemma orbitQuotient_sigma_card {Γ X : Type*} [Group Γ] [MulAction Γ X] [Finite X]
    (f : X → ℕ) (hf : ∀ (γ : Γ) (x : X), f (γ • x) = f x) (S : Finset ℕ)
    (hmem : ∀ x : X, f x ∈ S) (Y : ℕ → Type*) [∀ k, MulAction Γ (Y k)]
    [∀ k, Finite (Y k)] (e : ∀ k, { x : X // f x = k } ≃ Y k)
    (he : ∀ (k : ℕ) (γ : Γ) (x : { z : X // f z = k }),
      e k ⟨γ • x.1, (hf γ x.1).trans x.2⟩ = γ • e k x) :
    Nat.card (MulAction.orbitRel.Quotient Γ X) =
      ∑ k ∈ S, Nat.card (MulAction.orbitRel.Quotient Γ (Y k)) := by
  let mkSig (k : ℕ) (hk : k ∈ S) (y : Y k) :
      Σ k : S, MulAction.orbitRel.Quotient Γ (Y k.1) :=
    ⟨⟨k, hk⟩, Quotient.mk _ y⟩
  have hcongr : ∀ {k₁ k₂ : ℕ} (hk₁ : k₁ ∈ S) (hk₂ : k₂ ∈ S) (heq : k₁ = k₂)
      (x : X) (hx₁ : f x = k₁) (hx₂ : f x = k₂),
      mkSig k₁ hk₁ (e k₁ ⟨x, hx₁⟩) = mkSig k₂ hk₂ (e k₂ ⟨x, hx₂⟩) := by
    intro k₁ k₂ hk₁ hk₂ heq x hx₁ hx₂
    subst heq
    rfl
  let eqv : MulAction.orbitRel.Quotient Γ X ≃
      Σ k : S, MulAction.orbitRel.Quotient Γ (Y k.1) :=
    { toFun := Quotient.lift (fun x ↦ mkSig (f x) (hmem x) (e (f x) ⟨x, rfl⟩))
        fun x₁ x₂ h ↦ by
          obtain ⟨γ, hγ⟩ := MulAction.orbitRel_apply.mp h
          dsimp only at hγ
          have hfx := hf γ x₂
          rw [← hγ, hcongr (hmem (γ • x₂)) (hmem x₂) hfx (γ • x₂) rfl hfx]
          refine congrArg
            (fun q : MulAction.orbitRel.Quotient Γ (Y (f x₂)) ↦
              (⟨⟨f x₂, hmem x₂⟩, q⟩ : Σ k : S, MulAction.orbitRel.Quotient Γ (Y k.1)))
            (Quotient.sound ?_)
          exact MulAction.orbitRel_apply.mpr ⟨γ, (he (f x₂) γ ⟨x₂, rfl⟩).symm⟩
      invFun := fun ⟨k, q⟩ ↦ Quotient.lift (fun y ↦ Quotient.mk _ ((e k.1).symm y).1)
        (fun y₁ y₂ h ↦ by
          obtain ⟨γ, hγ⟩ := MulAction.orbitRel_apply.mp h
          dsimp only at hγ
          have hsym := he k.1 γ ((e k.1).symm y₂)
          rw [Equiv.apply_symm_apply, hγ] at hsym
          have hpre : γ • ((e k.1).symm y₂).1 = ((e k.1).symm y₁).1 := by
            have h' := congrArg (fun y ↦ ((e k.1).symm y).1) hsym
            simpa using h'
          exact Quotient.sound (MulAction.orbitRel_apply.mpr ⟨γ, hpre⟩)) q
      left_inv := fun q ↦ Quotient.inductionOn q fun x ↦ by
        dsimp only
        rw [Quotient.lift_mk]
        dsimp only [mkSig]
        rw [Quotient.lift_mk, Equiv.symm_apply_apply]
      right_inv := fun ⟨⟨k, hk⟩, q⟩ ↦ Quotient.inductionOn q fun y ↦ by
        simp only [Quotient.lift_mk]
        have hx := ((e k).symm y).2
        rw [hcongr (hmem ((e k).symm y).1) hk hx ((e k).symm y).1 rfl hx]
        simp [mkSig] }
  have : Finite (MulAction.orbitRel.Quotient Γ X) := Quotient.finite _
  let _ := Fintype.ofFinite (MulAction.orbitRel.Quotient Γ X)
  have hfin : ∀ k : S, Finite (MulAction.orbitRel.Quotient Γ (Y k.1)) :=
    fun _ ↦ Quotient.finite _
  let _ := fun k : S ↦ Fintype.ofFinite (MulAction.orbitRel.Quotient Γ (Y k.1))
  rw [Nat.card_congr eqv, Nat.card_eq_fintype_card, Fintype.card_sigma]
  simp_rw [← Nat.card_eq_fintype_card]
  exact Finset.sum_coe_sort S fun k ↦ Nat.card (MulAction.orbitRel.Quotient Γ (Y k))

private lemma tn_diam_mem_Icc {n : ℕ} (G : Tn n) :
    G.1.diameter ∈ Finset.Icc ((n + 5) / 6) ((n - 3) / 3) := by
  have hp : G.1.perimeter = n := G.2.1
  have h6 : 6 ≤ n := by
    rw [← hp, K4EdgeGraph.perimeter_def]
    have := G.1.hA; have := G.1.hB; have := G.1.hC
    have := G.1.ha; have := G.1.hb; have := G.1.hc
    omega
  have hlo := three_mul_diameter_add_three_le_of_mem_Tn G
  have hhi := le_six_mul_diameter_of_mem_Tn G
  exact Finset.mem_Icc.mpr ((perim_diam_bounds_nat_iff (by omega)).mp ⟨hlo, hhi⟩)

private lemma td_perim_mem_Icc {d : ℕ} (G : Td d) :
    G.1.perimeter ∈ Finset.Icc (3 * d + 3) (6 * d) := by
  have hd : G.1.diameter = d := G.2.1
  have h26 := G.2.2
  have hlo := G.1.three_mul_diameter_add_three_le_perimeter h26.1 h26.2.1 h26.2.2.1 h26.2.2.2.1
  have hhi := G.1.perimeter_le_six_mul_diameter
  rw [hd] at hlo hhi
  exact Finset.mem_Icc.mpr ⟨hlo, hhi⟩

private def tnFiberEquivTnd (n d : ℕ) :
    { G : Tn n // G.1.diameter = d } ≃ Tnd n d where
  toFun G := ⟨G.1.1, G.1.2.1, G.2, G.1.2.2⟩
  invFun G := ⟨⟨G.1, G.2.1, G.2.2.2⟩, G.2.2.1⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def tdFiberEquivTnd (d n : ℕ) :
    { G : Td d // G.1.perimeter = n } ≃ Tnd n d where
  toFun G := ⟨G.1.1, G.2, G.1.2.1, G.1.2.2⟩
  invFun G := ⟨⟨G.1, G.2.2.1, G.2.2.2⟩, G.2.1⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Perimeter enumeration `tn n` decomposes as the sum of `tnd n d` over all valid diameters `d`
in `[⌈n / 6⌉, ⌊(n - 3) / 3⌋]`. -/
theorem tn_eq_sum_tnd (n : ℕ) :
    tn n = ∑ d ∈ Finset.Icc ((n + 5) / 6) ((n - 3) / 3), tnd n d := by
  rw [tn_def]
  simp_rw [tnd_def]
  exact orbitQuotient_sigma_card (Γ := Equiv.Perm (Fin 4))
    (fun G : Tn n ↦ G.1.diameter) (fun σ G ↦ K4EdgeGraph.smul_diameter σ G.1)
    (Finset.Icc ((n + 5) / 6) ((n - 3) / 3)) tn_diam_mem_Icc
    (fun d ↦ Tnd n d) (tnFiberEquivTnd n) fun _ _ _ ↦ rfl

/-- Proper congruence count `tn' n` decomposes as the sum of `tnd' n d` over all valid diameters
`d` in `[⌈n / 6⌉, ⌊(n - 3) / 3⌋]`. -/
theorem tn'_eq_sum_tnd' (n : ℕ) :
    tn' n = ∑ d ∈ Finset.Icc ((n + 5) / 6) ((n - 3) / 3), tnd' n d := by
  rw [tn'_def]
  simp_rw [tnd'_def]
  exact orbitQuotient_sigma_card (Γ := alternatingGroup (Fin 4))
    (fun G : Tn n ↦ G.1.diameter) (fun σ G ↦ K4EdgeGraph.smul_diameter σ.1 G.1)
    (Finset.Icc ((n + 5) / 6) ((n - 3) / 3)) tn_diam_mem_Icc
    (fun d ↦ Tnd n d) (tnFiberEquivTnd n) fun _ _ _ ↦ rfl

/-- Diameter enumeration `td d` decomposes as the sum of `tnd n d` over all valid perimeters `n`
in `[3d + 3, 6d]`. -/
theorem td_eq_sum_tnd (d : ℕ) :
    td d = ∑ n ∈ Finset.Icc (3 * d + 3) (6 * d), tnd n d := by
  rw [td_def]
  simp_rw [tnd_def]
  exact orbitQuotient_sigma_card (Γ := Equiv.Perm (Fin 4))
    (fun G : Td d ↦ G.1.perimeter) (fun σ G ↦ K4EdgeGraph.smul_perimeter σ G.1)
    (Finset.Icc (3 * d + 3) (6 * d)) td_perim_mem_Icc
    (fun n ↦ Tnd n d) (tdFiberEquivTnd d) fun _ _ _ ↦ rfl

/-- Proper congruence count `td' d` decomposes as the sum of `tnd' n d` over all valid perimeters
`n` in `[3d + 3, 6d]`. -/
theorem td'_eq_sum_tnd' (d : ℕ) :
    td' d = ∑ n ∈ Finset.Icc (3 * d + 3) (6 * d), tnd' n d := by
  rw [td'_def]
  simp_rw [tnd'_def]
  exact orbitQuotient_sigma_card (Γ := alternatingGroup (Fin 4))
    (fun G : Td d ↦ G.1.perimeter) (fun σ G ↦ K4EdgeGraph.smul_perimeter σ.1 G.1)
    (Finset.Icc (3 * d + 3) (6 * d)) td_perim_mem_Icc
    (fun n ↦ Tnd n d) (tdFiberEquivTnd d) fun _ _ _ ↦ rfl

/-! ### 2. Base-marked triangle enumeration algorithm -/

/-- Set of oriented base-marked integer triangles `(d, x, y)` of maximum side `d` and perimeter at
most `⌊(2n - 3) / 3⌋`, represented by pairs `(x, y)` with `1 ≤ x ≤ d`, `1 ≤ y ≤ d`, `d < x + y`,
and `d + x + y ≤ (2 * n - 3) / 3`. -/
@[expose] def baseMarkedTriangles (n d : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Icc 1 d ×ˢ Finset.Icc 1 d).filter fun p ↦ d < p.1 + p.2 ∧ d + p.1 + p.2 ≤ (2 * n - 3) / 3

/-- Definitional unfolding of `baseMarkedTriangles`. -/
theorem baseMarkedTriangles_def (n d : ℕ) : baseMarkedTriangles n d =
    (Finset.Icc 1 d ×ˢ Finset.Icc 1 d).filter
      fun p ↦ d < p.1 + p.2 ∧ d + p.1 + p.2 ≤ (2 * n - 3) / 3 := rfl

/-- Pack a triple `t : Fin 3 → ℕ × ℕ` of opposite edge pairs into a `Lex` 6-tuple
`(A, a, B, b, C, c)`. -/
@[expose] def pairTupleKey (t : Fin 3 → ℕ × ℕ) : Lex (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
  toLex ((t 0).1, (t 0).2, (t 1).1, (t 1).2, (t 2).1, (t 2).2)

/-- Definitional unfolding of `pairTupleKey`. -/
theorem pairTupleKey_def (t : Fin 3 → ℕ × ℕ) :
    pairTupleKey t = toLex ((t 0).1, (t 0).2, (t 1).1, (t 1).2, (t 2).1, (t 2).2) := rfl

/-- Embed `Lex (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)` into the iterated lexicographic linear order
`ℕ ×ₗ ℕ ×ₗ ℕ ×ₗ ℕ ×ₗ ℕ ×ₗ ℕ`. -/
@[expose] def tuple6ToLex (x : Lex (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)) :
    ℕ ×ₗ ℕ ×ₗ ℕ ×ₗ ℕ ×ₗ ℕ ×ₗ ℕ :=
  let p := ofLex x
  toLex (p.1, toLex (p.2.1, toLex (p.2.2.1, toLex (p.2.2.2.1, toLex (p.2.2.2.2.1, p.2.2.2.2.2)))))

/-- Definitional unfolding of `tuple6ToLex`. -/
theorem tuple6ToLex_def (x : Lex (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)) : tuple6ToLex x = let p := ofLex x;
    toLex (p.1, toLex (p.2.1, toLex (p.2.2.1, toLex (p.2.2.2.1,
      toLex (p.2.2.2.2.1, p.2.2.2.2.2))))) := rfl

private lemma tuple6ToLex_injective : Function.Injective tuple6ToLex := by
  intro x y h
  apply ofLex_inj.mp
  simp only [tuple6ToLex, toLex_inj, Prod.mk.injEq] at h
  exact Prod.ext h.1
    (Prod.ext h.2.1 (Prod.ext h.2.2.1 (Prod.ext h.2.2.2.1 (Prod.ext h.2.2.2.2.1 h.2.2.2.2.2))))

private lemma pairTupleKey_injective : Function.Injective pairTupleKey := by
  intro t₁ t₂ h
  simp only [pairTupleKey, toLex_inj, Prod.mk.injEq] at h
  funext i
  fin_cases i <;> exact Prod.ext (by simp [h]) (by simp [h])

/-- Binary maximum of two 6-tuples with respect to full 6-coordinate lexicographic order. -/
@[expose] def lex6Max (a b : Lex (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)) : Lex (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
  if tuple6ToLex a ≤ tuple6ToLex b then b else a

/-- Definitional unfolding of `lex6Max`. -/
theorem lex6Max_def (a b : Lex (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)) :
    lex6Max a b = if tuple6ToLex a ≤ tuple6ToLex b then b else a := rfl

/-- The lexicographically greatest opposite-pair 6-tuple `(A, a, B, b, C, c)` over the `S₄`
orbit of `G`, computed across `pairTupleList G`. -/
@[expose] def pairTupleLexMax (G : K4EdgeGraph) : Lex (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
  (pairTupleList G).foldl (fun acc t ↦ lex6Max acc (pairTupleKey t)) (pairTupleKey G.pairTuple)

/-- Definitional unfolding of `pairTupleLexMax`. -/
theorem pairTupleLexMax_def (G : K4EdgeGraph) : pairTupleLexMax G =
    (pairTupleList G).foldl (fun acc t ↦ lex6Max acc (pairTupleKey t))
      (pairTupleKey G.pairTuple) := rfl

private lemma foldl_lex6Max_mem (L : List (Fin 3 → ℕ × ℕ)) (init : Lex (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ))
    (hinit : init ∈ L.map pairTupleKey) :
    L.foldl (fun acc t ↦ lex6Max acc (pairTupleKey t)) init ∈ L.map pairTupleKey := by
  have hgen : ∀ (M : List (Fin 3 → ℕ × ℕ)) (acc : Lex (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)),
      acc ∈ L.map pairTupleKey → (∀ t ∈ M, t ∈ L) →
      M.foldl (fun a t ↦ lex6Max a (pairTupleKey t)) acc ∈ L.map pairTupleKey := by
    intro M
    induction M with
    | nil => intro acc hacc _; exact hacc
    | cons t M ih =>
        intro acc hacc hsub
        refine ih (lex6Max acc (pairTupleKey t)) ?_ (fun u hu ↦ hsub u (List.mem_cons_of_mem t hu))
        dsimp only [lex6Max]
        split_ifs
        · exact List.mem_map.mpr ⟨t, hsub t List.mem_cons_self, rfl⟩
        · exact hacc
  exact hgen L init hinit fun _ h ↦ h

private lemma foldl_lex6Max_ge (M : List (Fin 3 → ℕ × ℕ)) (init : Lex (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)) :
    tuple6ToLex init ≤ tuple6ToLex (M.foldl (fun acc t ↦ lex6Max acc (pairTupleKey t)) init) ∧
      ∀ t ∈ M, tuple6ToLex (pairTupleKey t) ≤
        tuple6ToLex (M.foldl (fun acc t ↦ lex6Max acc (pairTupleKey t)) init) := by
  induction M generalizing init with
  | nil => exact ⟨le_rfl, fun _ h ↦ by simp at h⟩
  | cons t M ih =>
      obtain ⟨hinit', hM⟩ := ih (lex6Max init (pairTupleKey t))
      have hmax : tuple6ToLex init ≤ tuple6ToLex (lex6Max init (pairTupleKey t)) ∧
          tuple6ToLex (pairTupleKey t) ≤ tuple6ToLex (lex6Max init (pairTupleKey t)) := by
        dsimp only [lex6Max]
        split_ifs with h
        · exact ⟨h, le_rfl⟩
        · exact ⟨le_rfl, le_of_not_ge h⟩
      refine ⟨hmax.1.trans hinit', fun u hu ↦ ?_⟩
      rcases List.mem_cons.mp hu with rfl | huM
      · exact hmax.2.trans hinit'
      · exact hM u huM

/-- `pairTupleLexMax G` belongs to the mapped `24`-element orbit list `(pairTupleList G).map
pairTupleKey`. -/
theorem pairTupleLexMax_mem (G : K4EdgeGraph) :
    pairTupleLexMax G ∈ (pairTupleList G).map pairTupleKey :=
  foldl_lex6Max_mem (pairTupleList G) (pairTupleKey G.pairTuple)
    (List.mem_map.mpr ⟨G.pairTuple, (mem_pairTupleList_iff G G.pairTuple).mpr
      ⟨1, congrArg K4EdgeGraph.pairTuple (one_smul _ G)⟩, rfl⟩)

/-- Every representative in `pairTupleList G` is lexicographically at most `pairTupleLexMax G`. -/
theorem pairTupleLexMax_ge (G : K4EdgeGraph) {t : Fin 3 → ℕ × ℕ} (ht : t ∈ pairTupleList G) :
    tuple6ToLex (pairTupleKey t) ≤ tuple6ToLex (pairTupleLexMax G) :=
  (foldl_lex6Max_ge (pairTupleList G) (pairTupleKey G.pairTuple)).2 t ht

/-- `pairTupleLexMax` is invariant under the `Perm (Fin 4)` action. -/
@[simp, grind =]
theorem pairTupleLexMax_smul (σ : Equiv.Perm (Fin 4)) (G : K4EdgeGraph) :
    pairTupleLexMax (σ • G) = pairTupleLexMax G := by
  obtain ⟨t₁, ht₁, hkey₁⟩ := List.mem_map.mp (pairTupleLexMax_mem (σ • G))
  obtain ⟨t₂, ht₂, hkey₂⟩ := List.mem_map.mp (pairTupleLexMax_mem G)
  have ht₁' : t₁ ∈ pairTupleList G := by
    rw [mem_pairTupleList_iff] at ht₁ ⊢
    obtain ⟨τ, hτ⟩ := ht₁
    exact ⟨τ * σ, by rw [mul_smul, hτ]⟩
  have ht₂' : t₂ ∈ pairTupleList (σ • G) := by
    rw [mem_pairTupleList_iff] at ht₂ ⊢
    obtain ⟨τ, hτ⟩ := ht₂
    exact ⟨τ * σ⁻¹, by rw [mul_smul, inv_smul_smul, hτ]⟩
  have hle1 : tuple6ToLex (pairTupleLexMax (σ • G)) ≤ tuple6ToLex (pairTupleLexMax G) := by
    rw [← hkey₁]
    exact pairTupleLexMax_ge G ht₁'
  have hle2 : tuple6ToLex (pairTupleLexMax G) ≤ tuple6ToLex (pairTupleLexMax (σ • G)) := by
    rw [← hkey₂]
    exact pairTupleLexMax_ge (σ • G) ht₂'
  exact tuple6ToLex_injective (le_antisymm hle1 hle2)

/-- Two `K4EdgeGraph`s share the same `pairTupleLexMax` iff they lie in the same `Perm (Fin 4)`
orbit. -/
theorem pairTupleLexMax_eq_iff (G₁ G₂ : K4EdgeGraph) :
    pairTupleLexMax G₁ = pairTupleLexMax G₂ ↔ ∃ σ : Equiv.Perm (Fin 4), σ • G₁ = G₂ := by
  constructor
  · intro heq
    obtain ⟨t₁, ht₁, hkey₁⟩ := List.mem_map.mp (pairTupleLexMax_mem G₁)
    obtain ⟨t₂, ht₂, hkey₂⟩ := List.mem_map.mp (pairTupleLexMax_mem G₂)
    have ht : t₁ = t₂ := pairTupleKey_injective (hkey₁.trans (heq.trans hkey₂.symm))
    subst ht
    obtain ⟨σ₁, hσ₁⟩ := (mem_pairTupleList_iff G₁ t₁).mp ht₁
    obtain ⟨σ₂, hσ₂⟩ := (mem_pairTupleList_iff G₂ t₁).mp ht₂
    refine ⟨σ₂⁻¹ * σ₁, ?_⟩
    have hpt : (σ₁ • G₁).pairTuple = (σ₂ • G₂).pairTuple := hσ₁.trans hσ₂.symm
    have heqg : σ₁ • G₁ = σ₂ • G₂ := by
      have h0 := congrArg (fun f : Fin 3 → ℕ × ℕ ↦ f 0) hpt
      have h1 := congrArg (fun f : Fin 3 → ℕ × ℕ ↦ f 1) hpt
      have h2 := congrArg (fun f : Fin 3 → ℕ × ℕ ↦ f 2) hpt
      simp only [K4EdgeGraph.pairTuple_zero, K4EdgeGraph.pairTuple_one,
        K4EdgeGraph.pairTuple_two, Prod.mk.injEq] at h0 h1 h2
      exact K4EdgeGraph.ext h0.1 h1.1 h2.1 h0.2 h1.2 h2.2
    rw [mul_smul, heqg, inv_smul_smul]
  · rintro ⟨σ, rfl⟩
    exact (pairTupleLexMax_smul σ G₁).symm

/-- Decidable validity filter in the algorithm: given `d`, `(B, C)`, `(b, c)`, verifies positivity,
`a = n - (d + B + C + b + c) ≥ 1`, `a ≤ d`, and `(T6)`. -/
@[expose] def algoValidPair (n d : ℕ) (p : (ℕ × ℕ) × (ℕ × ℕ)) : Prop :=
  if h : 0 < d ∧ 0 < p.1.1 ∧ 0 < p.1.2 ∧ d + p.1.1 + p.1.2 + p.2.1 + p.2.2 < n ∧
      0 < p.2.1 ∧ 0 < p.2.2 then
    let a := n - (d + p.1.1 + p.1.2 + p.2.1 + p.2.2)
    let G : K4EdgeGraph := ⟨d, p.1.1, p.1.2, a, p.2.1, p.2.2,
      h.1, h.2.1, h.2.2.1, Nat.sub_pos_of_lt h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩
    a ≤ d ∧ CondT6 G
  else False

/-- Definitional unfolding of `algoValidPair`. -/
theorem algoValidPair_def (n d : ℕ) (p : (ℕ × ℕ) × (ℕ × ℕ)) : algoValidPair n d p =
    if h : 0 < d ∧ 0 < p.1.1 ∧ 0 < p.1.2 ∧ d + p.1.1 + p.1.2 + p.2.1 + p.2.2 < n ∧
        0 < p.2.1 ∧ 0 < p.2.2 then
      let a := n - (d + p.1.1 + p.1.2 + p.2.1 + p.2.2)
      let G : K4EdgeGraph := ⟨d, p.1.1, p.1.2, a, p.2.1, p.2.2,
        h.1, h.2.1, h.2.2.1, Nat.sub_pos_of_lt h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩
      a ≤ d ∧ CondT6 G
    else False := rfl

instance instDecidableAlgoValidPair (n d : ℕ) (p : (ℕ × ℕ) × (ℕ × ℕ)) :
    Decidable (algoValidPair n d p) :=
  inferInstanceAs (Decidable (if h : 0 < d ∧ 0 < p.1.1 ∧ 0 < p.1.2 ∧
      d + p.1.1 + p.1.2 + p.2.1 + p.2.2 < n ∧ 0 < p.2.1 ∧ 0 < p.2.2 then
    let a := n - (d + p.1.1 + p.1.2 + p.2.1 + p.2.2)
    let G : K4EdgeGraph := ⟨d, p.1.1, p.1.2, a, p.2.1, p.2.2,
      h.1, h.2.1, h.2.2.1, Nat.sub_pos_of_lt h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩
    a ≤ d ∧ CondT6 G else False))

/-- Compute `pairTupleLexMax` for a pair `((B, C), (b, c))` satisfying the positivity and perimeter
guards. -/
@[expose] def algoPairKey (n d : ℕ) (p : (ℕ × ℕ) × (ℕ × ℕ)) : Lex (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
  if h : 0 < d ∧ 0 < p.1.1 ∧ 0 < p.1.2 ∧ d + p.1.1 + p.1.2 + p.2.1 + p.2.2 < n ∧
      0 < p.2.1 ∧ 0 < p.2.2 then
    let a := n - (d + p.1.1 + p.1.2 + p.2.1 + p.2.2)
    pairTupleLexMax ⟨d, p.1.1, p.1.2, a, p.2.1, p.2.2,
      h.1, h.2.1, h.2.2.1, Nat.sub_pos_of_lt h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩
  else toLex (0, 0, 0, 0, 0, 0)

/-- Definitional unfolding of `algoPairKey`. -/
theorem algoPairKey_def (n d : ℕ) (p : (ℕ × ℕ) × (ℕ × ℕ)) : algoPairKey n d p =
    if h : 0 < d ∧ 0 < p.1.1 ∧ 0 < p.1.2 ∧ d + p.1.1 + p.1.2 + p.2.1 + p.2.2 < n ∧
        0 < p.2.1 ∧ 0 < p.2.2 then
      let a := n - (d + p.1.1 + p.1.2 + p.2.1 + p.2.2)
      pairTupleLexMax ⟨d, p.1.1, p.1.2, a, p.2.1, p.2.2,
        h.1, h.2.1, h.2.2.1, Nat.sub_pos_of_lt h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩
    else toLex (0, 0, 0, 0, 0, 0) := rfl

/-- Finite set of canonical `S₄`-orbit representatives produced by the base-marked triangle
enumeration algorithm for perimeter `n` and diameter `d`. -/
@[expose] def algoRepSet (n d : ℕ) : Finset (Lex (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)) :=
  @Finset.image _ _ (instDecidableEqLex _) (algoPairKey n d)
    ((baseMarkedTriangles n d ×ˢ baseMarkedTriangles n d).filter (algoValidPair n d))

/-- Definitional unfolding of `algoRepSet`. -/
theorem algoRepSet_def (n d : ℕ) : algoRepSet n d =
    @Finset.image _ _ (instDecidableEqLex _) (algoPairKey n d)
      ((baseMarkedTriangles n d ×ˢ baseMarkedTriangles n d).filter (algoValidPair n d)) := rfl

private lemma exists_perm_apply_one_two {i j : Fin 4} (hij : i ≠ j) :
    ∃ τ : Equiv.Perm (Fin 4), τ 1 = i ∧ τ 2 = j := by
  let τ₁ : Equiv.Perm (Fin 4) := Equiv.swap 1 i
  have h1 : τ₁ 1 = i := Equiv.swap_apply_left 1 i
  let k : Fin 4 := τ₁⁻¹ j
  have hk1 : k ≠ 1 := fun hk ↦ hij (by calc i = τ₁ 1 := h1.symm
    _ = τ₁ k := by rw [hk]
    _ = j := τ₁.apply_symm_apply j)
  by_cases hk2 : k = 2
  · exact ⟨τ₁, h1, by rw [← hk2]; exact τ₁.apply_symm_apply j⟩
  · refine ⟨τ₁ * Equiv.swap 2 k, ?_, ?_⟩
    · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (by decide) hk1.symm, h1]
    · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left]; exact τ₁.apply_symm_apply j

private lemma le_two_mul_sub_three_div_three_of_le_floor {m n : ℕ}
    (h : (m : ℤ) ≤ Int.floor ((2 * (n : ℝ) - 3) / 3)) : m ≤ (2 * n - 3) / 3 := by
  rw [Int.le_floor] at h
  push_cast at h
  have hr : 3 * (m : ℝ) + 3 ≤ 2 * (n : ℝ) := by linarith
  have hn : 3 * m + 3 ≤ 2 * n := by exact_mod_cast hr
  omega

private lemma pairTupleLexMax_mem_algoRepSet {n d : ℕ} (G : Tnd n d) :
    pairTupleLexMax G.1 ∈ algoRepSet n d := by
  obtain ⟨i, j, hij, hij_eq⟩ := G.1.exists_edge_eq_diameter
  obtain ⟨τ, hτ1, hτ2⟩ := exists_perm_apply_one_two hij
  let σ : Equiv.Perm (Fin 4) := τ⁻¹
  let H : Tnd n d := σ • G
  have hHd : H.1.diameter = d := H.2.2.1
  have hHA : H.1.A = d := by
    change (σ • G.1).A = d
    rw [K4EdgeGraph.smul_A, inv_inv, hτ1, hτ2, hij_eq, G.2.2.1]
  have hHmax : pairTupleLexMax H.1 = pairTupleLexMax G.1 := pairTupleLexMax_smul σ G.1
  have hTn : CondT1 n H.1 ∧ CondT2_T6 H.1 := ⟨H.2.1, H.2.2.2⟩
  have hM := le_two_mul_sub_three_div_three_of_le_floor
    (Tn_maxFacePerimeter_le_floor_two_mul_perim_sub_three_div_three ⟨H.1, hTn⟩)
  have hB_le : H.1.B ≤ d := (H.1.edge_le_diameter 0 2).trans_eq hHd
  have hC_le : H.1.C ≤ d := (H.1.edge_le_diameter 0 1).trans_eq hHd
  have ha_le : H.1.a ≤ d := (H.1.edge_le_diameter 0 3).trans_eq hHd
  have hb_le : H.1.b ≤ d := (H.1.edge_le_diameter 1 3).trans_eq hHd
  have hc_le : H.1.c ≤ d := (H.1.edge_le_diameter 2 3).trans_eq hHd
  have h2 := H.2.2.2.1
  have h3 := H.2.2.2.2.1
  rw [condT2_def, hHA] at h2
  rw [condT3_def, hHA] at h3
  have hBC_gt : d < H.1.B + H.1.C := by omega
  have hbc_gt : d < H.1.b + H.1.c := by omega
  have hF1 : d + H.1.B + H.1.C ≤ H.1.maxFacePerimeter := by
    rw [K4EdgeGraph.maxFacePerimeter_def, hHA]; omega
  have hF2 : d + H.1.b + H.1.c ≤ H.1.maxFacePerimeter := by
    rw [K4EdgeGraph.maxFacePerimeter_def, hHA]; omega
  have hmemBC : (H.1.B, H.1.C) ∈ baseMarkedTriangles n d := by
    rw [baseMarkedTriangles_def, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
      Finset.mem_Icc]
    exact ⟨⟨⟨H.1.hB, hB_le⟩, ⟨H.1.hC, hC_le⟩⟩, hBC_gt, hF1.trans hM⟩
  have hmembc : (H.1.b, H.1.c) ∈ baseMarkedTriangles n d := by
    rw [baseMarkedTriangles_def, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
      Finset.mem_Icc]
    exact ⟨⟨⟨H.1.hb, hb_le⟩, ⟨H.1.hc, hc_le⟩⟩, hbc_gt, hF2.trans hM⟩
  have hp : H.1.perimeter = n := H.2.1
  rw [K4EdgeGraph.perimeter_def, hHA] at hp
  have hlt_n : d + H.1.B + H.1.C + H.1.b + H.1.c < n := by have := H.1.ha; omega
  have hd_pos : 0 < d := hHA ▸ H.1.hA
  have hguard : 0 < d ∧ 0 < H.1.B ∧ 0 < H.1.C ∧ d + H.1.B + H.1.C + H.1.b + H.1.c < n ∧
      0 < H.1.b ∧ 0 < H.1.c :=
    ⟨hd_pos, H.1.hB, H.1.hC, hlt_n, H.1.hb, H.1.hc⟩
  have ha_eq : n - (d + H.1.B + H.1.C + H.1.b + H.1.c) = H.1.a := by omega
  have hGeq : (⟨d, H.1.B, H.1.C, n - (d + H.1.B + H.1.C + H.1.b + H.1.c), H.1.b, H.1.c,
      hguard.1, hguard.2.1, hguard.2.2.1, Nat.sub_pos_of_lt hguard.2.2.2.1,
      hguard.2.2.2.2.1, hguard.2.2.2.2.2⟩ : K4EdgeGraph) = H.1 :=
    K4EdgeGraph.ext hHA.symm rfl rfl ha_eq rfl rfl
  rw [algoRepSet_def, @Finset.mem_image _ _ (instDecidableEqLex _)]
  refine ⟨((H.1.B, H.1.C), (H.1.b, H.1.c)), ?_, ?_⟩
  · rw [Finset.mem_filter, Finset.mem_product]
    refine ⟨⟨hmemBC, hmembc⟩, ?_⟩
    rw [algoValidPair_def]
    split_ifs
    · refine ⟨by dsimp only; rw [ha_eq]; exact ha_le, ?_⟩
      dsimp only
      rw [hGeq]
      exact H.2.2.2.2.2.2.2
    · exact absurd hguard ‹_›
  · rw [algoPairKey_def]
    split_ifs
    · dsimp only; rw [hGeq, hHmax]
    · exact absurd hguard ‹_›

private lemma exists_Tnd_of_mem_algoRepSet {n d : ℕ}
    {x : Lex (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)} (hx : x ∈ algoRepSet n d) :
    ∃ G : Tnd n d, pairTupleLexMax G.1 = x := by
  rw [algoRepSet_def, @Finset.mem_image _ _ (instDecidableEqLex _)] at hx
  obtain ⟨⟨⟨B, C⟩, ⟨b, c⟩⟩, hmem, hkey⟩ := hx
  rw [Finset.mem_filter, Finset.mem_product] at hmem
  rcases hmem with ⟨⟨hBC, hbc⟩, hval⟩
  rw [baseMarkedTriangles_def, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
    Finset.mem_Icc] at hBC hbc
  rw [algoValidPair_def] at hval
  split_ifs at hval with hguard
  · dsimp only at hBC hbc hguard hval
    rcases hval with ⟨ha_le, h6⟩
    set a := n - (d + B + C + b + c)
    let G : K4EdgeGraph := ⟨d, B, C, a, b, c, hguard.1, hguard.2.1, hguard.2.2.1,
      Nat.sub_pos_of_lt hguard.2.2.2.1, hguard.2.2.2.2.1, hguard.2.2.2.2.2⟩
    have hlt_n : d + B + C + b + c < n := hguard.2.2.2.1
    have h1 : CondT1 n G := by
      rw [condT1_def, K4EdgeGraph.perimeter_def]
      dsimp [G, a]; omega
    have h1' : CondT1' d G := by
      rw [condT1'_def, K4EdgeGraph.diameter_def]
      dsimp [G]
      have := hBC.1.1.2; have := hBC.1.2.2
      have := hbc.1.1.2; have := hbc.1.2.2
      omega
    have h2 : CondT2 G := by
      rw [condT2_def]; dsimp [G]
      have := hBC.1.1.2; have := hBC.1.2.2; have := hBC.2.1
      omega
    have h3 : CondT3 G := by
      rw [condT3_def]; dsimp [G]
      have := hbc.1.1.2; have := hbc.1.2.2; have := hbc.2.1
      omega
    have h26 : CondT2_T6 G := (T2_T3_T6_iff_T2_T3_T4_T5_T6 G).mp ⟨h2, h3, h6⟩
    refine ⟨⟨G, h1, h1', h26⟩, ?_⟩
    rw [algoPairKey_def] at hkey
    split_ifs at hkey with hguard'
    · exact hkey
    · exact absurd hguard hguard'

/-- **Correctness of the base-marked triangle enumeration algorithm**: the cardinality of
`algoRepSet n d` equals `tnd n d` for all `n d : ℕ`. -/
theorem card_algoRepSet_eq_tnd (n d : ℕ) : (algoRepSet n d).card = tnd n d := by
  let f : MulAction.orbitRel.Quotient (Equiv.Perm (Fin 4)) (Tnd n d) →
      { x : Lex (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) // x ∈ algoRepSet n d } :=
    Quotient.lift (fun G ↦ ⟨pairTupleLexMax G.1, pairTupleLexMax_mem_algoRepSet G⟩)
      fun G₁ G₂ h ↦ by
        obtain ⟨σ, hσ⟩ := MulAction.orbitRel_apply.mp h
        dsimp only at hσ
        have heq : pairTupleLexMax G₁.1 = pairTupleLexMax G₂.1 := by
          rw [← hσ, smul_tnd_coe, pairTupleLexMax_smul]
        exact Subtype.ext heq
  have hbij : Function.Bijective f := by
    refine ⟨fun q₁ q₂ h ↦ ?_, fun ⟨x, hx⟩ ↦ ?_⟩
    · refine Quotient.inductionOn₂ q₁ q₂ (fun G₁ G₂ h ↦ ?_) h
      have heq : pairTupleLexMax G₁.1 = pairTupleLexMax G₂.1 := congrArg Subtype.val h
      obtain ⟨σ, hσ⟩ := (pairTupleLexMax_eq_iff G₁.1 G₂.1).mp heq
      exact Quotient.sound (MulAction.orbitRel_apply.mpr
        ⟨σ⁻¹, Subtype.ext (by rw [smul_tnd_coe, inv_smul_eq_iff]; exact hσ.symm)⟩)
    · obtain ⟨G, hG⟩ := exists_Tnd_of_mem_algoRepSet hx
      exact ⟨Quotient.mk _ G, Subtype.ext hG⟩
  rw [tnd_def, Nat.card_congr (Equiv.ofBijective f hbij), Nat.card_eq_fintype_card,
    Fintype.card_coe]

/-! ### 3. Orbit invariants, triangle altitudes, and Lemma `l:3d+3` -/

/-- `S₄`-invariant 3-element multiset of normalized opposite-edge pairs
`{(min A a, max A a), (min B b, max B b), (min C c, max C c)}`. -/
@[expose] def oppPairMultiset (G : K4EdgeGraph) : Multiset (ℕ × ℕ) :=
  let norm := fun p : ℕ × ℕ ↦ (min p.1 p.2, max p.1 p.2)
  {norm (G.A, G.a), norm (G.B, G.b), norm (G.C, G.c)}

/-- Definitional unfolding of `oppPairMultiset`. -/
theorem oppPairMultiset_def (G : K4EdgeGraph) : oppPairMultiset G =
    let norm := fun p : ℕ × ℕ ↦ (min p.1 p.2, max p.1 p.2)
    {norm (G.A, G.a), norm (G.B, G.b), norm (G.C, G.c)} := rfl

private lemma normPair_swap (p : ℕ × ℕ) :
    (min p.swap.1 p.swap.2, max p.swap.1 p.swap.2) = (min p.1 p.2, max p.1 p.2) := by
  simp [Prod.swap, min_comm, max_comm]

/-- `oppPairMultiset` is invariant under the `Perm (Fin 4)` action. -/
@[simp, grind =]
theorem oppPairMultiset_smul (σ : Equiv.Perm (Fin 4)) (G : K4EdgeGraph) :
    oppPairMultiset (σ • G) = oppPairMultiset G := by
  let τ : SignedPerm.typeDSubgroup 3 := typeDSubgroupThreeEquivPermFour.symm σ
  have hσ : σ = typeDSubgroupThreeEquivPermFour τ :=
    (typeDSubgroupThreeEquivPermFour.apply_symm_apply σ).symm
  let norm : ℕ × ℕ → ℕ × ℕ := fun p ↦ (min p.1 p.2, max p.1 p.2)
  have hmult : ∀ H : K4EdgeGraph, oppPairMultiset H =
      (Finset.univ : Finset (Fin 3)).val.map fun j ↦ norm (H.pairTuple j) := fun H ↦ by
    rw [oppPairMultiset_def]
    have hfin : (Finset.univ : Finset (Fin 3)).val = {0, 1, 2} := rfl
    rw [hfin]
    simp [norm]
  rw [hmult, hmult, hσ]
  have hstep : (fun j : Fin 3 ↦ norm (((typeDSubgroupThreeEquivPermFour τ) • G).pairTuple j)) =
      fun j : Fin 3 ↦ norm (G.pairTuple ((τ.1⁻¹).perm j)) := by
    funext j
    rw [typeDSubgroupThreeEquivPermFour_smul_pairTuple]
    split_ifs
    · exact normPair_swap _
    · rfl
  rw [hstep]
  have hcomp :
      (Finset.univ : Finset (Fin 3)).val.map (fun j ↦ norm (G.pairTuple ((τ.1⁻¹).perm j))) =
        ((Finset.univ : Finset (Fin 3)).val.map (τ.1⁻¹).perm).map fun j ↦
          norm (G.pairTuple j) := by
    rw [Multiset.map_map]
    rfl
  rw [hcomp]
  have hperm_val : (Finset.univ : Finset (Fin 3)).val.map (τ.1⁻¹).perm =
      (Finset.univ : Finset (Fin 3)).val :=
    congrArg Finset.val (Finset.map_univ_equiv (τ.1⁻¹).perm)
  rw [hperm_val]

/-- `S₄`-invariant 6-element multiset of edge lengths `{A, B, C, a, b, c}`. -/
@[expose] def edgeMultiset (G : K4EdgeGraph) : Multiset ℕ :=
  {G.A, G.B, G.C, G.a, G.b, G.c}

/-- Definitional unfolding of `edgeMultiset`. -/
theorem edgeMultiset_def (G : K4EdgeGraph) :
    edgeMultiset G = {G.A, G.B, G.C, G.a, G.b, G.c} := rfl

private lemma edgeMultiset_eq_bind (G : K4EdgeGraph) :
    edgeMultiset G = (oppPairMultiset G).bind fun p ↦ {p.1, p.2} := by
  have hpair (x y : ℕ) : (min x y ::ₘ {max x y} : Multiset ℕ) = x ::ₘ {y} := by
    rcases le_total x y with h | h
    · rw [min_eq_left h, max_eq_right h]
    · rw [min_eq_right h, max_eq_left h]; exact Multiset.pair_comm y x
  rw [edgeMultiset_def, oppPairMultiset_def]
  simp only [Multiset.insert_eq_cons, Multiset.cons_bind, Multiset.singleton_bind]
  rw [hpair G.A G.a, hpair G.B G.b, hpair G.C G.c]
  ext z
  simp only [Multiset.count_cons, Multiset.count_add, Multiset.count_singleton]
  omega

/-- `edgeMultiset` is invariant under the `Perm (Fin 4)` action. -/
@[simp, grind =]
theorem edgeMultiset_smul (σ : Equiv.Perm (Fin 4)) (G : K4EdgeGraph) :
    edgeMultiset (σ • G) = edgeMultiset G := by
  rw [edgeMultiset_eq_bind, edgeMultiset_eq_bind, oppPairMultiset_smul]

private lemma count_edgeMultiset (G : K4EdgeGraph) (x : ℕ) :
    Multiset.count x (edgeMultiset G) =
      (if x = G.A then 1 else 0) + (if x = G.B then 1 else 0) +
        (if x = G.C then 1 else 0) + (if x = G.a then 1 else 0) +
        (if x = G.b then 1 else 0) + (if x = G.c then 1 else 0) := by
  rw [edgeMultiset_def]
  simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton]
  simp_rw [eq_comm]
  split_ifs <;> omega

private lemma orderedTriangle_height_eq_apexY (t : OrderedIntegerTriangle) :
    t.toIntegerTriangle.simplex.height 2 = t.apexY := by
  let s := t.toIntegerTriangle.simplex
  have hc_pos : 0 < t.1.2.2 := lt_of_lt_of_le (lt_of_lt_of_le t.2.1 t.2.2.1) t.2.2.2.1
  have hc_r : (0 : ℝ) < t.1.2.2 := Nat.cast_pos.mpr hc_pos
  have hvol := Affine.Triangle.volume_eq_height_mul s (i₁ := 2) (i₂ := 0) (i₃ := 1)
    (by decide) (by decide) (by decide)
  have hdist01 : dist (s.points 0) (s.points 1) = (t.1.2.2 : ℝ) := by
    rw [← t.toIntegerTriangle.side_eq_dist 0 1, OrderedIntegerTriangle.toIntegerTriangle_side_01]
  rw [hdist01] at hvol
  let v : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun k ↦ s.points k.succ -ᵥ s.points 0
  have hgram : (Matrix.gram ℝ v).det = 4 * s.volume ^ 2 := by
    have hdet := Affine.Simplex.det_gram_eq_factorial_mul_volume_sq s
    rw [show ((2 : ℕ).factorial : ℝ) = 2 by norm_num] at hdet
    nlinarith [hdet]
  have hv0 : ⟪v 0, v 0⟫ = (t.1.2.2 : ℝ) ^ 2 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp [v, s, OrderedIntegerTriangle.toIntegerTriangle_def, OrderedIntegerTriangle.vertices_def]
  have hv1 : ⟪v 1, v 1⟫ = t.apexX ^ 2 + t.apexY ^ 2 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp [v, s, OrderedIntegerTriangle.toIntegerTriangle_def, OrderedIntegerTriangle.vertices_def]
  have hv01 : ⟪v 0, v 1⟫ = (t.1.2.2 : ℝ) * t.apexX := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp [v, s, OrderedIntegerTriangle.toIntegerTriangle_def, OrderedIntegerTriangle.vertices_def]
    ring
  have hv10 : ⟪v 1, v 0⟫ = (t.1.2.2 : ℝ) * t.apexX := by
    rw [real_inner_comm]; exact hv01
  have hdet_v : (Matrix.gram ℝ v).det = (t.1.2.2 : ℝ) ^ 2 * t.apexY ^ 2 := by
    rw [Matrix.det_fin_two]
    simp only [Matrix.gram_apply, Fin.isValue, hv0, hv1, hv01, hv10]
    ring
  have hsq : (t.1.2.2 : ℝ) ^ 2 * s.height 2 ^ 2 = (t.1.2.2 : ℝ) ^ 2 * t.apexY ^ 2 := by
    rw [← hdet_v, hgram, hvol]; ring
  have hsq' : s.height 2 ^ 2 = t.apexY ^ 2 := mul_left_cancel₀ (pow_ne_zero 2 hc_r.ne') hsq
  exact (sq_eq_sq₀ (s.height_pos 2).le t.apexY_pos.le).mp hsq'

private lemma foldY1Sq_gt_inv_two_of_ordered (G : K4EdgeGraph) {B C d : ℕ}
    (hA : G.A = d) (hB : G.B = B) (hC : G.C = C)
    (h1B : 1 ≤ B) (hBC : B ≤ C) (hCd : C ≤ d) (hlt : d < B + C) :
    (1 / 2 : ℝ) < foldY1Sq G := by
  let t : OrderedIntegerTriangle := ⟨(B, C, d), h1B, hBC, hCd, hlt⟩
  have hx : foldX1 G = t.apexX := by
    rw [foldX1_def, OrderedIntegerTriangle.apexX_def, hA, hB, hC]
  have hnonneg : 0 ≤ ((t.1.1 : ℝ) ^ 2 - t.apexX ^ 2) := by
    have h2 : CondT2 G := by rw [condT2_def, hA, hB, hC]; omega
    have hpos := (condT2_iff_foldY1Sq_pos G).mp h2
    rw [foldY1Sq_def, hB, hx] at hpos
    exact hpos.le
  have hy : foldY1Sq G = t.apexY ^ 2 := by
    rw [foldY1Sq_def, OrderedIntegerTriangle.apexY_def, Real.sq_sqrt hnonneg, ← hx, hB]
  rw [hy, ← orderedTriangle_height_eq_apexY t]
  have halt := altitude_gt_inv_sqrt_two t.toIntegerTriangle 2
  have hsq := (sq_lt_sq₀ (by positivity) (t.toIntegerTriangle.simplex.height_pos 2).le).mpr halt
  rwa [div_pow, one_pow, Real.sq_sqrt (by norm_num)] at hsq

private lemma foldY1Sq_gt_one_of_ordered (G : K4EdgeGraph) {B C d : ℕ}
    (hA : G.A = d) (hB : G.B = B) (hC : G.C = C)
    (h2B : 2 ≤ B) (hBC : B ≤ C) (hCd : C ≤ d) (hlt : d < B + C) :
    (1 : ℝ) < foldY1Sq G := by
  let t : OrderedIntegerTriangle := ⟨(B, C, d), by omega, hBC, hCd, hlt⟩
  have hx : foldX1 G = t.apexX := by
    rw [foldX1_def, OrderedIntegerTriangle.apexX_def, hA, hB, hC]
  have hnonneg : 0 ≤ ((t.1.1 : ℝ) ^ 2 - t.apexX ^ 2) := by
    have h2 : CondT2 G := by rw [condT2_def, hA, hB, hC]; omega
    have hpos := (condT2_iff_foldY1Sq_pos G).mp h2
    rw [foldY1Sq_def, hB, hx] at hpos
    exact hpos.le
  have hy : foldY1Sq G = t.apexY ^ 2 := by
    rw [foldY1Sq_def, OrderedIntegerTriangle.apexY_def, Real.sq_sqrt hnonneg, ← hx, hB]
  rw [hy, ← orderedTriangle_height_eq_apexY t]
  have halt := altitude_gt_one_of_two_le t.toIntegerTriangle (fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> dsimp
    · exact absurd rfl hab
    · rw [OrderedIntegerTriangle.toIntegerTriangle_side_01]; dsimp [t]; omega
    · rw [OrderedIntegerTriangle.toIntegerTriangle_side_02]; dsimp [t]; exact h2B
    · rw [IntegerTriangle.side_comm, OrderedIntegerTriangle.toIntegerTriangle_side_01]
      dsimp [t]; omega
    · exact absurd rfl hab
    · rw [OrderedIntegerTriangle.toIntegerTriangle_side_12]; dsimp [t]; omega
    · rw [IntegerTriangle.side_comm, OrderedIntegerTriangle.toIntegerTriangle_side_02]
      dsimp [t]; exact h2B
    · rw [IntegerTriangle.side_comm, OrderedIntegerTriangle.toIntegerTriangle_side_12]
      dsimp [t]; omega
    · exact absurd rfl hab) 2
  nlinarith [t.toIntegerTriangle.simplex.height_pos 2]

private def graph3d3 (d : ℕ) (hd : 1 ≤ d) (B : ℕ) (hB1 : 1 ≤ B) (hB2 : B ≤ (d + 1) / 2) :
    K4EdgeGraph :=
  ⟨d, B, d + 1 - B, 1, d + 1 - B, B, hd, hB1, by omega, by decide, by omega, hB1⟩

private lemma graph3d3_mem_Tnd (d : ℕ) (hd : 1 ≤ d) (B : ℕ) (hB1 : 1 ≤ B)
    (hB2 : B ≤ (d + 1) / 2) :
    CondT1 (3 * d + 3) (graph3d3 d hd B hB1 hB2) ∧
      CondT1' d (graph3d3 d hd B hB1 hB2) ∧ CondT2_T6 (graph3d3 d hd B hB1 hB2) := by
  let G := graph3d3 d hd B hB1 hB2
  have hp : CondT1 (3 * d + 3) G := by
    rw [condT1_def, K4EdgeGraph.perimeter_def]; dsimp [G, graph3d3]; omega
  have hd' : CondT1' d G := by
    rw [condT1'_def, K4EdgeGraph.diameter_def]; dsimp [G, graph3d3]; omega
  have h2 : CondT2 G := by
    rw [condT2_def]; dsimp [G, graph3d3]; omega
  have h3 : CondT3 G := by
    rw [condT3_def]; dsimp [G, graph3d3]; omega
  have hx : foldX1 G = foldX2 G := by
    rw [foldX1_def, foldX2_def]; rfl
  have hy_sq : foldY1Sq G = foldY2Sq G := by
    rw [foldY1Sq_def, foldY2Sq_def, hx]; rfl
  have hy : foldY1 G = foldY2 G := by
    rw [foldY1_def, foldY2_def, hy_sq]
  have hy_gt : (1 / 2 : ℝ) < foldY1Sq G :=
    foldY1Sq_gt_inv_two_of_ordered G rfl rfl rfl hB1 (by dsimp [G, graph3d3]; omega)
      (by dsimp [G, graph3d3]; omega) (by dsimp [G, graph3d3]; omega)
  have hysq : foldY1 G ^ 2 = foldY1Sq G := foldY1_sq_of_condT2 h2
  have h6 : CondT6 G := by
    rw [condT6_iff_circle_gap h2 h3, hx, hy]
    have ha : (G.a : ℝ) = 1 := by dsimp [G, graph3d3]; norm_num
    have hsum : (foldY2 G + foldY2 G) ^ 2 = 4 * foldY1Sq G := by
      rw [← hy, ← hysq]; ring
    rw [ha, sub_self, zero_pow (by decide), zero_add, sub_self, zero_pow (by decide), zero_add,
      hsum]
    exact ⟨by norm_num, by linarith⟩
  exact ⟨hp, hd', (T2_T3_T6_iff_T2_T3_T4_T5_T6 G).mp ⟨h2, h3, h6⟩⟩

private lemma graph3d3_edgeMultiset_inj {d : ℕ} (hd : 1 ≤ d) {B₁ B₂ : ℕ}
    (h1 : 1 ≤ B₁) (h1' : B₁ ≤ (d + 1) / 2) (h2 : 1 ≤ B₂) (h2' : B₂ ≤ (d + 1) / 2)
    (heq : edgeMultiset (graph3d3 d hd B₁ h1 h1') = edgeMultiset (graph3d3 d hd B₂ h2 h2')) :
    B₁ = B₂ := by
  by_contra hne
  wlog hlt : B₁ < B₂ generalizing B₁ B₂
  · exact this h2 h2' h1 h1' heq.symm (Ne.symm hne) (by omega)
  have hc := congrArg (Multiset.count B₁) heq
  rw [count_edgeMultiset, count_edgeMultiset] at hc
  dsimp [graph3d3] at hc
  have hne1 : B₁ ≠ d := by omega
  have hne2 : B₁ ≠ B₂ := by omega
  have hne3 : B₁ ≠ d + 1 - B₂ := by omega
  simp only [hne1, hne2, hne3, ↓reduceIte] at hc
  rcases eq_or_ne B₁ 1 with rfl | h11
  · simp only [↓reduceIte] at hc; omega
  · simp only [h11, ↓reduceIte] at hc; omega

private lemma swap12_smul (G : K4EdgeGraph) : Equiv.swap (1 : Fin 4) 2 • G =
    ⟨G.A, G.C, G.B, G.a, G.c, G.b, G.hA, G.hC, G.hB, G.ha, G.hc, G.hb⟩ :=
  K4EdgeGraph.swap12_smul G

private lemma swap03_smul (G : K4EdgeGraph) : Equiv.swap (0 : Fin 4) 3 • G =
    ⟨G.A, G.c, G.b, G.a, G.C, G.B, G.hA, G.hc, G.hb, G.ha, G.hC, G.hB⟩ := by
  ext <;> simp [Equiv.Perm.inv_def, Equiv.swap_apply_def]

private lemma exists_Tnd_A_eq {n d : ℕ} (G : Tnd n d) :
    ∃ H : Tnd n d, Quotient.mk (MulAction.orbitRel (Equiv.Perm (Fin 4)) (Tnd n d)) H =
      Quotient.mk _ G ∧ H.1.A = d := by
  obtain ⟨i, j, hij, hij_eq⟩ := G.1.exists_edge_eq_diameter
  obtain ⟨τ, hτ1, hτ2⟩ := exists_perm_apply_one_two hij
  refine ⟨τ⁻¹ • G, Quotient.sound (MulAction.orbitRel_apply.mpr ⟨τ⁻¹, rfl⟩), ?_⟩
  change (τ⁻¹ • G.1).A = d
  rw [K4EdgeGraph.smul_A, inv_inv, hτ1, hτ2, hij_eq, G.2.2.1]

/-- Exact count of integer tetrahedra with diameter `d ≥ 1` and minimal perimeter `3d + 3`:
`tnd (3 * d + 3) d = (d + 1) / 2`. -/
theorem tnd_three_mul_add_three {d : ℕ} (hd : 1 ≤ d) : tnd (3 * d + 3) d = (d + 1) / 2 := by
  let f : { B : ℕ // B ∈ Finset.Icc 1 ((d + 1) / 2) } →
      MulAction.orbitRel.Quotient (Equiv.Perm (Fin 4)) (Tnd (3 * d + 3) d) :=
    fun ⟨B, hB⟩ ↦ Quotient.mk _
      ⟨graph3d3 d hd B (Finset.mem_Icc.mp hB).1 (Finset.mem_Icc.mp hB).2,
        graph3d3_mem_Tnd d hd B (Finset.mem_Icc.mp hB).1 (Finset.mem_Icc.mp hB).2⟩
  have hbij : Function.Bijective f := by
    constructor
    · rintro ⟨B₁, hB₁⟩ ⟨B₂, hB₂⟩ h
      obtain ⟨σ, hσ⟩ := MulAction.orbitRel_apply.mp (Quotient.exact h)
      have hG : σ • graph3d3 d hd B₂ (Finset.mem_Icc.mp hB₂).1 (Finset.mem_Icc.mp hB₂).2 =
          graph3d3 d hd B₁ (Finset.mem_Icc.mp hB₁).1 (Finset.mem_Icc.mp hB₁).2 :=
        congrArg Subtype.val hσ
      have hm : edgeMultiset (graph3d3 d hd B₁ (Finset.mem_Icc.mp hB₁).1
            (Finset.mem_Icc.mp hB₁).2) =
          edgeMultiset (graph3d3 d hd B₂ (Finset.mem_Icc.mp hB₂).1
            (Finset.mem_Icc.mp hB₂).2) := by
        rw [← hG, edgeMultiset_smul]
      exact Subtype.ext (graph3d3_edgeMultiset_inj hd (Finset.mem_Icc.mp hB₁).1
        (Finset.mem_Icc.mp hB₁).2 (Finset.mem_Icc.mp hB₂).1 (Finset.mem_Icc.mp hB₂).2 hm)
    · intro q
      refine Quotient.inductionOn q fun G ↦ ?_
      obtain ⟨H₁, hH₁_orb, hH₁A⟩ := exists_Tnd_A_eq G
      have hH₁d : H₁.1.diameter = d := H₁.2.2.1
      have h2 := H₁.2.2.2.1
      have h3 := H₁.2.2.2.2.1
      have h6 := H₁.2.2.2.2.2.2.2
      have hp : H₁.1.perimeter = 3 * d + 3 := H₁.2.1
      rw [K4EdgeGraph.perimeter_def, hH₁A] at hp
      have hB1 : H₁.1.B ≤ d := (H₁.1.edge_le_diameter 0 2).trans_eq hH₁d
      have hC1 : H₁.1.C ≤ d := (H₁.1.edge_le_diameter 0 1).trans_eq hH₁d
      have hb1 : H₁.1.b ≤ d := (H₁.1.edge_le_diameter 1 3).trans_eq hH₁d
      have hc1 : H₁.1.c ≤ d := (H₁.1.edge_le_diameter 2 3).trans_eq hH₁d
      have h2' := h2; have h3' := h3
      rw [condT2_def, hH₁A] at h2'
      rw [condT3_def, hH₁A] at h3'
      have ha1 : H₁.1.a = 1 := by have := H₁.1.ha; omega
      have hBc : H₁.1.B = H₁.1.c := by
        have habs := natAbs_B_sub_c_lt_a h2 h3 h6
        rw [ha1] at habs; omega
      have hCb : H₁.1.C = H₁.1.b := by
        have habs := natAbs_C_sub_b_lt_a h2 h3 h6
        rw [ha1] at habs; omega
      have mk_hit : ∀ H : Tnd (3 * d + 3) d,
          Quotient.mk (MulAction.orbitRel (Equiv.Perm (Fin 4)) (Tnd (3 * d + 3) d)) H =
            Quotient.mk _ G →
          H.1.A = d → H.1.a = 1 → H.1.B ≤ H.1.C → H.1.B = H.1.c → H.1.C = H.1.b →
          ∃ x, f x = Quotient.mk _ G := fun H hHorb hHA hHa hBC hBc' hCb' ↦ by
        have hpH : H.1.perimeter = 3 * d + 3 := H.2.1
        rw [K4EdgeGraph.perimeter_def, hHA, hHa, ← hBc', ← hCb'] at hpH
        have hmem : H.1.B ∈ Finset.Icc 1 ((d + 1) / 2) :=
          Finset.mem_Icc.mpr ⟨H.1.hB, by omega⟩
        refine ⟨⟨H.1.B, hmem⟩, ?_⟩
        dsimp only [f]
        rw [← hHorb]
        congr 1
        apply Subtype.ext
        dsimp only
        refine K4EdgeGraph.ext hHA.symm rfl ?_ hHa.symm ?_ hBc'
        · dsimp [graph3d3]; omega
        · dsimp [graph3d3]; omega
      by_cases hle : H₁.1.B ≤ H₁.1.C
      · exact mk_hit H₁ hH₁_orb hH₁A ha1 hle hBc hCb
      · let H := Equiv.swap (1 : Fin 4) 2 • H₁
        have hHorb : Quotient.mk (MulAction.orbitRel (Equiv.Perm (Fin 4)) (Tnd (3 * d + 3) d)) H =
            Quotient.mk _ G :=
          (Quotient.sound (MulAction.orbitRel_apply.mpr ⟨Equiv.swap 1 2, rfl⟩)).trans hH₁_orb
        have hHcoe : H.1 = Equiv.swap (1 : Fin 4) 2 • H₁.1 := rfl
        rw [swap12_smul] at hHcoe
        exact mk_hit H hHorb (by rw [hHcoe]; exact hH₁A) (by rw [hHcoe]; exact ha1)
          (by rw [hHcoe]; dsimp; omega) (by rw [hHcoe]; exact hCb) (by rw [hHcoe]; exact hBc)
  rw [tnd_def, ← Nat.card_congr (Equiv.ofBijective f hbij), Nat.card_eq_fintype_card,
    Fintype.card_coe, Nat.card_Icc]
  omega

/-- Ceiling formulation of `tnd_three_mul_add_three`: `tnd (3 * d + 3) d = ⌈d / 2⌉` for `d ≥ 1`. -/
theorem tnd_three_mul_add_three_eq_ceil {d : ℕ} (hd : 1 ≤ d) :
    (tnd (3 * d + 3) d : ℤ) = Int.ceil ((d : ℝ) / 2) := by
  rw [tnd_three_mul_add_three hd]
  let q : ℕ := (d + 1) / 2
  change (q : ℤ) = Int.ceil ((d : ℝ) / 2)
  symm
  rw [Int.ceil_eq_iff, Int.cast_natCast]
  have h1 : 2 * (q : ℝ) < (d : ℝ) + 2 := by
    exact_mod_cast (by dsimp [q]; omega : 2 * q < d + 2)
  have h2 : (d : ℝ) ≤ 2 * (q : ℝ) := by
    exact_mod_cast (by dsimp [q]; omega : d ≤ 2 * q)
  exact ⟨by linarith, by linarith⟩

/-! ### 4. Complete proof of Lemma `l:3d+4` -/

private def graph3d4a1 (d : ℕ) (hd : 1 ≤ d) (B : ℕ) (hB1 : 2 ≤ B) (hB2 : B ≤ (d + 1) / 2) :
    K4EdgeGraph :=
  ⟨d, B, d + 1 - B, 2, d + 1 - B, B, hd, by omega, by omega, by decide, by omega, by omega⟩

private def graph3d4a2 (d : ℕ) (hd : 1 ≤ d) (B : ℕ) (hB1 : 1 ≤ B) (hB2 : B ≤ d / 2) :
    K4EdgeGraph :=
  ⟨d, B, d + 1 - B, 2, d - B, B + 1, hd, hB1, by omega, by decide, by omega, by omega⟩

private lemma graph3d4a1_mem_Tnd (d : ℕ) (hd : 1 ≤ d) (B : ℕ) (hB1 : 2 ≤ B)
    (hB2 : B ≤ (d + 1) / 2) :
    CondT1 (3 * d + 4) (graph3d4a1 d hd B hB1 hB2) ∧
      CondT1' d (graph3d4a1 d hd B hB1 hB2) ∧ CondT2_T6 (graph3d4a1 d hd B hB1 hB2) := by
  have hd3 : 3 ≤ d := by omega
  let G := graph3d4a1 d hd B hB1 hB2
  have hp : CondT1 (3 * d + 4) G := by
    rw [condT1_def, K4EdgeGraph.perimeter_def]; dsimp [G, graph3d4a1]; omega
  have hd' : CondT1' d G := by
    rw [condT1'_def, K4EdgeGraph.diameter_def]; dsimp [G, graph3d4a1]; omega
  have h2 : CondT2 G := by
    rw [condT2_def]; dsimp [G, graph3d4a1]; omega
  have h3 : CondT3 G := by
    rw [condT3_def]; dsimp [G, graph3d4a1]; omega
  have hx : foldX1 G = foldX2 G := by
    rw [foldX1_def, foldX2_def]; rfl
  have hy_sq : foldY1Sq G = foldY2Sq G := by
    rw [foldY1Sq_def, foldY2Sq_def, hx]; rfl
  have hy : foldY1 G = foldY2 G := by
    rw [foldY1_def, foldY2_def, hy_sq]
  have hy_gt : (1 : ℝ) < foldY1Sq G :=
    foldY1Sq_gt_one_of_ordered G rfl rfl rfl hB1 (by dsimp [G, graph3d4a1]; omega)
      (by dsimp [G, graph3d4a1]; omega) (by dsimp [G, graph3d4a1]; omega)
  have hysq : foldY1 G ^ 2 = foldY1Sq G := foldY1_sq_of_condT2 h2
  have h6 : CondT6 G := by
    rw [condT6_iff_circle_gap h2 h3, hx, hy]
    have ha : (G.a : ℝ) = 2 := by simp [G, graph3d4a1]
    have hsum : (foldY2 G + foldY2 G) ^ 2 = 4 * foldY1Sq G := by
      rw [← hy, ← hysq]; ring
    rw [ha, sub_self, zero_pow (by decide), zero_add, sub_self, zero_pow (by decide), zero_add,
      hsum]
    exact ⟨by norm_num, by linarith⟩
  exact ⟨hp, hd', (T2_T3_T6_iff_T2_T3_T4_T5_T6 G).mp ⟨h2, h3, h6⟩⟩

private lemma not_condT6_graph3d4_b1 (d : ℕ) (hd : 1 ≤ d) :
    ¬ CondT6 ⟨d, 1, d, 2, d, 1, hd, by decide, hd, by decide, hd, by decide⟩ := by
  rw [condT6_iff_condT6Int, condT6Int_def]
  dsimp only
  have h1Z : ((1 : ℕ) : ℤ) = 1 := rfl
  have h2Z : ((2 : ℕ) : ℤ) = 2 := rfl
  rw [h1Z, h2Z]
  have hlhs : (2 * (d : ℤ) ^ 2 * (2 ^ 2 - 1 ^ 2 - 1 ^ 2) +
      ((d : ℤ) ^ 2 + 1 ^ 2 - (d : ℤ) ^ 2) *
        ((d : ℤ) ^ 2 + 1 ^ 2 - (d : ℤ) ^ 2)) ^ 2 =
      (4 * (d : ℤ) ^ 2 + 1) ^ 2 := by ring
  have hrhs : (4 * (d : ℤ) ^ 2 * 1 ^ 2 - ((d : ℤ) ^ 2 + 1 ^ 2 - (d : ℤ) ^ 2) ^ 2) *
      (4 * (d : ℤ) ^ 2 * 1 ^ 2 - ((d : ℤ) ^ 2 + 1 ^ 2 - (d : ℤ) ^ 2) ^ 2) =
      (4 * (d : ℤ) ^ 2 - 1) ^ 2 := by ring
  rw [hlhs, hrhs]
  have hdZ : (1 : ℤ) ≤ d := by exact_mod_cast hd
  nlinarith

private lemma condT6_graph3d4a2_raw (d B : ℕ) (hd : 2 ≤ d) (hB1 : 1 ≤ B) (hB2 : B ≤ d - 1) :
    CondT6 ⟨d, B, d + 1 - B, 2, d - B, B + 1,
      by omega, hB1, by omega, by decide, by omega, by omega⟩ := by
  rw [condT6_iff_condT6Int, condT6Int_def]
  dsimp only
  have hC : ((d + 1 - B : ℕ) : ℤ) = (d : ℤ) + 1 - B := Int.ofNat_sub (by omega)
  have hb : ((d - B : ℕ) : ℤ) = (d : ℤ) - B := Int.ofNat_sub (by omega)
  have hc : ((B + 1 : ℕ) : ℤ) = (B : ℤ) + 1 := by push_cast; rfl
  have h2Z : ((2 : ℕ) : ℤ) = 2 := rfl
  rw [hC, hb, hc, h2Z]
  let u : ℤ := B
  let w : ℤ := (d : ℤ) - B
  have hu : 1 ≤ u := by dsimp [u]; exact_mod_cast hB1
  have hw : 1 ≤ w := by dsimp [w]; omega
  have hdZ : (2 : ℤ) ≤ d := by exact_mod_cast hd
  have hdiff :
      (4 * (d : ℤ) ^ 2 * (B : ℤ) ^ 2 -
          ((d : ℤ) ^ 2 + (B : ℤ) ^ 2 - ((d : ℤ) + 1 - B) ^ 2) ^ 2) *
        (4 * (d : ℤ) ^ 2 * ((B : ℤ) + 1) ^ 2 -
          ((d : ℤ) ^ 2 + ((B : ℤ) + 1) ^ 2 - ((d : ℤ) - B) ^ 2) ^ 2) -
        (2 * (d : ℤ) ^ 2 * (2 ^ 2 - (B : ℤ) ^ 2 - ((B : ℤ) + 1) ^ 2) +
          ((d : ℤ) ^ 2 + (B : ℤ) ^ 2 - ((d : ℤ) + 1 - B) ^ 2) *
            ((d : ℤ) ^ 2 + ((B : ℤ) + 1) ^ 2 - ((d : ℤ) - B) ^ 2)) ^ 2 =
      4 * (d : ℤ) ^ 2 * (12 * (2 * (d : ℤ) + 1) * (u * w) - 13 * (d : ℤ) ^ 2 + 2 * d + 2) := by
    dsimp [u, w]; ring
  have huw : (d : ℤ) - 1 ≤ u * w := by
    have h0 : 0 ≤ (u - 1) * (w - 1) := mul_nonneg (by linarith) (by linarith)
    have hsum : u + w = d := by dsimp [u, w]; ring
    linarith
  have hpos1 : 0 < 12 * (2 * (d : ℤ) + 1) * (u * w) - 13 * (d : ℤ) ^ 2 + 2 * d + 2 := by
    have hmul : 12 * (2 * (d : ℤ) + 1) * ((d : ℤ) - 1) ≤ 12 * (2 * (d : ℤ) + 1) * (u * w) :=
      mul_le_mul_of_nonneg_left huw (by linarith)
    have hpoly : 12 * (2 * (d : ℤ) + 1) * ((d : ℤ) - 1) - 13 * (d : ℤ) ^ 2 + 2 * d + 2 =
        ((d : ℤ) - 2) * (11 * d + 12) + 14 := by ring
    have h2 : 0 ≤ ((d : ℤ) - 2) * (11 * d + 12) := mul_nonneg (by linarith) (by linarith)
    linarith
  have hpos : 0 < 4 * (d : ℤ) ^ 2 *
      (12 * (2 * (d : ℤ) + 1) * (u * w) - 13 * (d : ℤ) ^ 2 + 2 * d + 2) := by positivity
  rw [← hdiff] at hpos
  linarith

private lemma graph3d4a2_mem_Tnd (d : ℕ) (hd : 1 ≤ d) (B : ℕ) (hB1 : 1 ≤ B) (hB2 : B ≤ d / 2) :
    CondT1 (3 * d + 4) (graph3d4a2 d hd B hB1 hB2) ∧
      CondT1' d (graph3d4a2 d hd B hB1 hB2) ∧ CondT2_T6 (graph3d4a2 d hd B hB1 hB2) := by
  have hd2 : 2 ≤ d := by omega
  let G := graph3d4a2 d hd B hB1 hB2
  have hp : CondT1 (3 * d + 4) G := by
    rw [condT1_def, K4EdgeGraph.perimeter_def]; dsimp [G, graph3d4a2]; omega
  have hd' : CondT1' d G := by
    rw [condT1'_def, K4EdgeGraph.diameter_def]; dsimp [G, graph3d4a2]; omega
  have h2 : CondT2 G := by
    rw [condT2_def]; dsimp [G, graph3d4a2]; omega
  have h3 : CondT3 G := by
    rw [condT3_def]; dsimp [G, graph3d4a2]; omega
  have h6 : CondT6 G := condT6_graph3d4a2_raw d B hd2 hB1 (by omega)
  exact ⟨hp, hd', (T2_T3_T6_iff_T2_T3_T4_T5_T6 G).mp ⟨h2, h3, h6⟩⟩

private lemma graph3d4a1_edgeMultiset_inj {d : ℕ} (hd : 1 ≤ d) {B₁ B₂ : ℕ}
    (h1 : 2 ≤ B₁) (h1' : B₁ ≤ (d + 1) / 2) (h2 : 2 ≤ B₂) (h2' : B₂ ≤ (d + 1) / 2)
    (heq : edgeMultiset (graph3d4a1 d hd B₁ h1 h1') =
      edgeMultiset (graph3d4a1 d hd B₂ h2 h2')) : B₁ = B₂ := by
  by_contra hne
  wlog hlt : B₁ < B₂ generalizing B₁ B₂
  · exact this h2 h2' h1 h1' heq.symm (Ne.symm hne) (by omega)
  have hc := congrArg (Multiset.count B₁) heq
  rw [count_edgeMultiset, count_edgeMultiset] at hc
  dsimp [graph3d4a1] at hc
  have hne1 : B₁ ≠ d := by omega
  have hne2 : B₁ ≠ B₂ := by omega
  have hne3 : B₁ ≠ d + 1 - B₂ := by omega
  simp only [hne1, hne2, hne3, ↓reduceIte] at hc
  rcases eq_or_ne B₁ 2 with rfl | h12
  · simp only [↓reduceIte] at hc; omega
  · simp only [h12, ↓reduceIte] at hc; omega

private lemma graph3d4a2_edgeMultiset_inj {d : ℕ} (hd : 1 ≤ d) {B₁ B₂ : ℕ}
    (h1 : 1 ≤ B₁) (h1' : B₁ ≤ d / 2) (h2 : 1 ≤ B₂) (h2' : B₂ ≤ d / 2)
    (heq : edgeMultiset (graph3d4a2 d hd B₁ h1 h1') =
      edgeMultiset (graph3d4a2 d hd B₂ h2 h2')) : B₁ = B₂ := by
  by_contra hne
  wlog hlt : B₁ < B₂ generalizing B₁ B₂
  · exact this h2 h2' h1 h1' heq.symm (Ne.symm hne) (by omega)
  have hc := congrArg (Multiset.count B₁) heq
  rw [count_edgeMultiset, count_edgeMultiset] at hc
  dsimp [graph3d4a2] at hc
  have hne1 : B₁ ≠ d := by omega
  have hne2 : B₁ ≠ B₂ := by omega
  have hne3 : B₁ ≠ d - B₂ := by omega
  have hne4 : B₁ ≠ d + 1 - B₂ := by omega
  have hne5 : B₁ ≠ B₂ + 1 := by omega
  have hne6 : B₁ ≠ B₁ + 1 := by omega
  simp only [hne1, hne2, hne3, hne4, hne5, hne6, ↓reduceIte] at hc
  rcases eq_or_ne B₁ 2 with rfl | h12
  · simp only [↓reduceIte] at hc; omega
  · simp only [h12, ↓reduceIte] at hc; omega

private lemma graph3d4_a1_ne_a2 {d : ℕ} (hd : 1 ≤ d) {B₁ B₂ : ℕ}
    (h1 : 2 ≤ B₁) (h1' : B₁ ≤ (d + 1) / 2) (h2 : 1 ≤ B₂) (h2' : B₂ ≤ d / 2) :
    oppPairMultiset (graph3d4a1 d hd B₁ h1 h1') ≠
      oppPairMultiset (graph3d4a2 d hd B₂ h2 h2') := by
  intro heq
  have hsum := congrArg (Multiset.map fun p : ℕ × ℕ ↦ p.1 + p.2) heq
  have hmemR : d ∈ (oppPairMultiset (graph3d4a2 d hd B₂ h2 h2')).map
      (fun p : ℕ × ℕ ↦ p.1 + p.2) := by
    rw [oppPairMultiset_def]
    simp only [graph3d4a2, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
      Multiset.mem_cons, Multiset.mem_singleton]
    right; left
    have : min B₂ (d - B₂) + max B₂ (d - B₂) = B₂ + (d - B₂) := min_add_max _ _
    omega
  rw [← hsum, oppPairMultiset_def] at hmemR
  simp only [graph3d4a1, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
    Multiset.mem_cons, Multiset.mem_singleton] at hmemR
  rcases hmemR with h | h | h
  · have := min_add_max d 2; omega
  · have := min_add_max B₁ (d + 1 - B₁); omega
  · have := min_add_max (d + 1 - B₁) B₁; omega

/-- Exact count of integer tetrahedra with diameter `d ≥ 1` and perimeter `3d + 4`:
`tnd (3 * d + 4) d = d - 1`. -/
theorem tnd_three_mul_add_four {d : ℕ} (hd : 1 ≤ d) : tnd (3 * d + 4) d = d - 1 := by
  let S₁ := Finset.Icc 2 ((d + 1) / 2)
  let S₂ := Finset.Icc 1 (d / 2)
  let f : { B : ℕ // B ∈ S₁ } ⊕ { B : ℕ // B ∈ S₂ } →
      MulAction.orbitRel.Quotient (Equiv.Perm (Fin 4)) (Tnd (3 * d + 4) d)
    | Sum.inl ⟨B, hB⟩ => Quotient.mk _
        ⟨graph3d4a1 d hd B (Finset.mem_Icc.mp hB).1 (Finset.mem_Icc.mp hB).2,
          graph3d4a1_mem_Tnd d hd B (Finset.mem_Icc.mp hB).1 (Finset.mem_Icc.mp hB).2⟩
    | Sum.inr ⟨B, hB⟩ => Quotient.mk _
        ⟨graph3d4a2 d hd B (Finset.mem_Icc.mp hB).1 (Finset.mem_Icc.mp hB).2,
          graph3d4a2_mem_Tnd d hd B (Finset.mem_Icc.mp hB).1 (Finset.mem_Icc.mp hB).2⟩
  have hbij : Function.Bijective f := by
    constructor
    · rintro (⟨B₁, hB₁⟩ | ⟨B₁, hB₁⟩) (⟨B₂, hB₂⟩ | ⟨B₂, hB₂⟩) h
      · obtain ⟨σ, hσ⟩ := MulAction.orbitRel_apply.mp (Quotient.exact h)
        have hG : σ • graph3d4a1 d hd B₂ (Finset.mem_Icc.mp hB₂).1 (Finset.mem_Icc.mp hB₂).2 =
            graph3d4a1 d hd B₁ (Finset.mem_Icc.mp hB₁).1 (Finset.mem_Icc.mp hB₁).2 :=
          congrArg Subtype.val hσ
        have hm : edgeMultiset (graph3d4a1 d hd B₁ (Finset.mem_Icc.mp hB₁).1
              (Finset.mem_Icc.mp hB₁).2) =
            edgeMultiset (graph3d4a1 d hd B₂ (Finset.mem_Icc.mp hB₂).1
              (Finset.mem_Icc.mp hB₂).2) := by
          rw [← hG, edgeMultiset_smul]
        exact congrArg Sum.inl (Subtype.ext (graph3d4a1_edgeMultiset_inj hd
          (Finset.mem_Icc.mp hB₁).1 (Finset.mem_Icc.mp hB₁).2
          (Finset.mem_Icc.mp hB₂).1 (Finset.mem_Icc.mp hB₂).2 hm))
      · obtain ⟨σ, hσ⟩ := MulAction.orbitRel_apply.mp (Quotient.exact h)
        have hG : σ • graph3d4a2 d hd B₂ (Finset.mem_Icc.mp hB₂).1 (Finset.mem_Icc.mp hB₂).2 =
            graph3d4a1 d hd B₁ (Finset.mem_Icc.mp hB₁).1 (Finset.mem_Icc.mp hB₁).2 :=
          congrArg Subtype.val hσ
        have hm : oppPairMultiset (graph3d4a1 d hd B₁ (Finset.mem_Icc.mp hB₁).1
              (Finset.mem_Icc.mp hB₁).2) =
            oppPairMultiset (graph3d4a2 d hd B₂ (Finset.mem_Icc.mp hB₂).1
              (Finset.mem_Icc.mp hB₂).2) := by
          rw [← hG, oppPairMultiset_smul]
        exact (graph3d4_a1_ne_a2 hd (Finset.mem_Icc.mp hB₁).1 (Finset.mem_Icc.mp hB₁).2
          (Finset.mem_Icc.mp hB₂).1 (Finset.mem_Icc.mp hB₂).2 hm).elim
      · obtain ⟨σ, hσ⟩ := MulAction.orbitRel_apply.mp (Quotient.exact h)
        have hG : σ • graph3d4a1 d hd B₂ (Finset.mem_Icc.mp hB₂).1 (Finset.mem_Icc.mp hB₂).2 =
            graph3d4a2 d hd B₁ (Finset.mem_Icc.mp hB₁).1 (Finset.mem_Icc.mp hB₁).2 :=
          congrArg Subtype.val hσ
        have hm : oppPairMultiset (graph3d4a1 d hd B₂ (Finset.mem_Icc.mp hB₂).1
              (Finset.mem_Icc.mp hB₂).2) =
            oppPairMultiset (graph3d4a2 d hd B₁ (Finset.mem_Icc.mp hB₁).1
              (Finset.mem_Icc.mp hB₁).2) := by
          rw [← oppPairMultiset_smul σ, hG]
        exact (graph3d4_a1_ne_a2 hd (Finset.mem_Icc.mp hB₂).1 (Finset.mem_Icc.mp hB₂).2
          (Finset.mem_Icc.mp hB₁).1 (Finset.mem_Icc.mp hB₁).2 hm).elim
      · obtain ⟨σ, hσ⟩ := MulAction.orbitRel_apply.mp (Quotient.exact h)
        have hG : σ • graph3d4a2 d hd B₂ (Finset.mem_Icc.mp hB₂).1 (Finset.mem_Icc.mp hB₂).2 =
            graph3d4a2 d hd B₁ (Finset.mem_Icc.mp hB₁).1 (Finset.mem_Icc.mp hB₁).2 :=
          congrArg Subtype.val hσ
        have hm : edgeMultiset (graph3d4a2 d hd B₁ (Finset.mem_Icc.mp hB₁).1
              (Finset.mem_Icc.mp hB₁).2) =
            edgeMultiset (graph3d4a2 d hd B₂ (Finset.mem_Icc.mp hB₂).1
              (Finset.mem_Icc.mp hB₂).2) := by
          rw [← hG, edgeMultiset_smul]
        exact congrArg Sum.inr (Subtype.ext (graph3d4a2_edgeMultiset_inj hd
          (Finset.mem_Icc.mp hB₁).1 (Finset.mem_Icc.mp hB₁).2
          (Finset.mem_Icc.mp hB₂).1 (Finset.mem_Icc.mp hB₂).2 hm))
    · intro q
      refine Quotient.inductionOn q fun G ↦ ?_
      obtain ⟨H₁, hH₁_orb, hH₁A⟩ := exists_Tnd_A_eq G
      have hStep2 : ∃ H₂ : Tnd (3 * d + 4) d,
          Quotient.mk (MulAction.orbitRel (Equiv.Perm (Fin 4)) (Tnd (3 * d + 4) d)) H₂ =
            Quotient.mk _ G ∧ H₂.1.A = d ∧ H₂.1.B ≤ H₂.1.c := by
        by_cases hBc : H₁.1.B ≤ H₁.1.c
        · exact ⟨H₁, hH₁_orb, hH₁A, hBc⟩
        · let H₂ := Equiv.swap (0 : Fin 4) 3 • H₁
          have hH₂coe : H₂.1 = Equiv.swap (0 : Fin 4) 3 • H₁.1 := rfl
          rw [swap03_smul] at hH₂coe
          refine ⟨H₂, (Quotient.sound (MulAction.orbitRel_apply.mpr ⟨Equiv.swap 0 3, rfl⟩)).trans
            hH₁_orb, ?_, ?_⟩
          · rw [hH₂coe]; exact hH₁A
          · rw [hH₂coe]; dsimp; omega
      obtain ⟨H₂, hH₂_orb, hH₂A, hH₂Bc⟩ := hStep2
      have hH₂d : H₂.1.diameter = d := H₂.2.2.1
      have h2 := H₂.2.2.2.1
      have h3 := H₂.2.2.2.2.1
      have h6 := H₂.2.2.2.2.2.2.2
      have hp : H₂.1.perimeter = 3 * d + 4 := H₂.2.1
      rw [K4EdgeGraph.perimeter_def, hH₂A] at hp
      have hB2 : H₂.1.B ≤ d := (H₂.1.edge_le_diameter 0 2).trans_eq hH₂d
      have hC2 : H₂.1.C ≤ d := (H₂.1.edge_le_diameter 0 1).trans_eq hH₂d
      have hb2 : H₂.1.b ≤ d := (H₂.1.edge_le_diameter 1 3).trans_eq hH₂d
      have hc2 : H₂.1.c ≤ d := (H₂.1.edge_le_diameter 2 3).trans_eq hH₂d
      have h2' := h2; have h3' := h3
      rw [condT2_def, hH₂A] at h2'
      rw [condT3_def, hH₂A] at h3'
      have ha_ne_1 : H₂.1.a ≠ 1 := fun ha1 ↦ by
        have hBc : H₂.1.B = H₂.1.c := by
          have habs := natAbs_B_sub_c_lt_a h2 h3 h6; rw [ha1] at habs; omega
        have hCb : H₂.1.C = H₂.1.b := by
          have habs := natAbs_C_sub_b_lt_a h2 h3 h6; rw [ha1] at habs; omega
        omega
      have ha2 : H₂.1.a = 2 := by have := H₂.1.ha; omega
      have hBC_sum : H₂.1.B + H₂.1.C = d + 1 := by omega
      have hbc_sum : H₂.1.b + H₂.1.c = d + 1 := by omega
      have hdiff_cB : H₂.1.c = H₂.1.B ∨ H₂.1.c = H₂.1.B + 1 := by
        have habs := natAbs_B_sub_c_lt_a h2 h3 h6; rw [ha2] at habs; omega
      rcases hdiff_cB with hcB | hcB1
      · have hbC : H₂.1.b = H₂.1.C := by omega
        have mk_a1 : ∀ H : Tnd (3 * d + 4) d,
            Quotient.mk (MulAction.orbitRel (Equiv.Perm (Fin 4)) (Tnd (3 * d + 4) d)) H =
              Quotient.mk _ G →
            H.1.A = d → H.1.a = 2 → H.1.B ≤ H.1.C → H.1.B = H.1.c → H.1.C = H.1.b →
            ∃ x, f x = Quotient.mk _ G := fun H hHorb hHA hHa hBC hBc' hCb' ↦ by
          have hpH : H.1.perimeter = 3 * d + 4 := H.2.1
          rw [K4EdgeGraph.perimeter_def, hHA, hHa, ← hBc', ← hCb'] at hpH
          have hB_ge2 : 2 ≤ H.1.B := by
            by_contra hlt2
            have hB1 : H.1.B = 1 := by have := H.1.hB; omega
            have hC_d : H.1.C = d := by omega
            have hb_d : H.1.b = d := by omega
            have hc_1 : H.1.c = 1 := by rw [← hBc', hB1]
            have hG1 : H.1 = ⟨d, 1, d, 2, d, 1, hd, by decide, hd, by decide, hd, by decide⟩ :=
              K4EdgeGraph.ext hHA hB1 hC_d hHa hb_d hc_1
            exact not_condT6_graph3d4_b1 d hd (hG1 ▸ H.2.2.2.2.2.2.2)
          have hmem1 : H.1.B ∈ S₁ := Finset.mem_Icc.mpr ⟨hB_ge2, by omega⟩
          refine ⟨Sum.inl ⟨H.1.B, hmem1⟩, ?_⟩
          dsimp only [f]
          rw [← hHorb]
          congr 1
          apply Subtype.ext
          dsimp only
          refine K4EdgeGraph.ext hHA.symm rfl ?_ hHa.symm ?_ hBc'
          · dsimp [graph3d4a1]; omega
          · dsimp [graph3d4a1]; omega
        by_cases hBC : H₂.1.B ≤ H₂.1.C
        · exact mk_a1 H₂ hH₂_orb hH₂A ha2 hBC hcB.symm hbC.symm
        · let H := Equiv.swap (1 : Fin 4) 2 • H₂
          have hHorb : Quotient.mk (MulAction.orbitRel (Equiv.Perm (Fin 4)) (Tnd (3 * d + 4) d)) H =
              Quotient.mk _ G :=
            (Quotient.sound (MulAction.orbitRel_apply.mpr ⟨Equiv.swap 1 2, rfl⟩)).trans hH₂_orb
          have hHcoe : H.1 = Equiv.swap (1 : Fin 4) 2 • H₂.1 := rfl
          rw [swap12_smul] at hHcoe
          exact mk_a1 H hHorb (by rw [hHcoe]; exact hH₂A) (by rw [hHcoe]; exact ha2)
            (by rw [hHcoe]; dsimp; omega) (by rw [hHcoe]; exact hbC.symm)
            (by rw [hHcoe]; exact hcB.symm)
      · have hb_eq : H₂.1.b = d - H₂.1.B := by omega
        have hC_eq : H₂.1.C = d + 1 - H₂.1.B := by omega
        have mk_a2 : ∀ H : Tnd (3 * d + 4) d,
            Quotient.mk (MulAction.orbitRel (Equiv.Perm (Fin 4)) (Tnd (3 * d + 4) d)) H =
              Quotient.mk _ G →
            H.1.A = d → H.1.a = 2 → H.1.B ≤ d / 2 →
            H.1.C = d + 1 - H.1.B → H.1.b = d - H.1.B → H.1.c = H.1.B + 1 →
            ∃ x, f x = Quotient.mk _ G := fun H hHorb hHA hHa hHB hHC hHb hHc ↦ by
          have hmem2 : H.1.B ∈ S₂ := Finset.mem_Icc.mpr ⟨H.1.hB, hHB⟩
          refine ⟨Sum.inr ⟨H.1.B, hmem2⟩, ?_⟩
          dsimp only [f]
          rw [← hHorb]
          congr 1
          apply Subtype.ext
          dsimp only
          exact K4EdgeGraph.ext hHA.symm rfl hHC.symm hHa.symm hHb.symm hHc.symm
        by_cases hle : H₂.1.B ≤ d / 2
        · exact mk_a2 H₂ hH₂_orb hH₂A ha2 hle hC_eq hb_eq hcB1
        · let H := permDoubleSwap • H₂
          have hHorb : Quotient.mk (MulAction.orbitRel (Equiv.Perm (Fin 4)) (Tnd (3 * d + 4) d)) H =
              Quotient.mk _ G :=
            (Quotient.sound (MulAction.orbitRel_apply.mpr ⟨permDoubleSwap, rfl⟩)).trans hH₂_orb
          have hHcoe : H.1 = permDoubleSwap • H₂.1 := rfl
          rw [permDoubleSwap_def, K4EdgeGraph.swap03_swap12_smul] at hHcoe
          have hHA' : H.1.A = d := by rw [hHcoe]; exact hH₂A
          have hHa' : H.1.a = 2 := by rw [hHcoe]; exact ha2
          have hHB' : H.1.B ≤ d / 2 := by rw [hHcoe]; dsimp; omega
          have hHC' : H.1.C = d + 1 - H.1.B := by
            rw [hHcoe]; dsimp; have := H₂.1.hb; omega
          have hHb' : H.1.b = d - H.1.B := by
            rw [hHcoe]; dsimp; have := H₂.1.hb; omega
          have hHc' : H.1.c = H.1.B + 1 := by
            rw [hHcoe]; dsimp; have := H₂.1.hb; omega
          exact mk_a2 H hHorb hHA' hHa' hHB' hHC' hHb' hHc'
  rw [tnd_def, ← Nat.card_congr (Equiv.ofBijective f hbij), Nat.card_sum,
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_coe, Fintype.card_coe]
  dsimp [S₁, S₂]
  rw [Nat.card_Icc, Nat.card_Icc]
  omega

/-! ### 5. Conjecture `e:3d+5` and small evaluations -/

/-- Eventual linear stabilization conjecture for `tnd (3 * d + 5) d`: for all `d ≥ 1111`,
`tnd (3 * d + 5) d = 2 * d + 15`. -/
@[expose] def Conj3dAdd5 : Prop :=
  ∀ d : ℕ, 1111 ≤ d → tnd (3 * d + 5) d = 2 * d + 15

/-- Definitional unfolding of `Conj3dAdd5`. -/
theorem conj3dAdd5_def :
    Conj3dAdd5 = (∀ d : ℕ, 1111 ≤ d → tnd (3 * d + 5) d = 2 * d + 15) := rfl

/-- Initial value at `d = 1`, `n = 8 = 3 * 1 + 5`: `tnd 8 1 = 0`. -/
theorem tnd_eight_one : tnd 8 1 = 0 := by
  rw [← card_algoRepSet_eq_tnd]
  decide

/-- Initial value at `d = 2`, `n = 11 = 3 * 2 + 5`: `tnd 11 2 = 1`. -/
theorem tnd_eleven_two : tnd 11 2 = 1 := by
  rw [← card_algoRepSet_eq_tnd]
  have hF : (baseMarkedTriangles 11 2 ×ˢ baseMarkedTriangles 11 2).filter (algoValidPair 11 2) =
      {((1, 2), (2, 2)), ((2, 1), (2, 2)), ((2, 2), (1, 2)), ((2, 2), (2, 1)),
        ((2, 2), (2, 2))} := by
    decide
  have hset : algoRepSet 11 2 = {toLex (2, 2, 2, 2, 2, 1)} := by
    rw [algoRepSet_def, hF]
    ext x
    rw [@Finset.mem_image _ _ (instDecidableEqLex _)]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨p, rfl | rfl | rfl | rfl | rfl, rfl⟩ <;>
        simp [algoPairKey, pairTupleLexMax, pairTupleList_def, pairTupleKey, lex6Max, tuple6ToLex,
          Prod.Lex.toLex_le_toLex]
    · rintro rfl
      refine ⟨((2, 2), (2, 2)), Or.inr (Or.inr (Or.inr (Or.inr rfl))), ?_⟩
      simp [algoPairKey, pairTupleLexMax, pairTupleList_def, pairTupleKey, lex6Max, tuple6ToLex,
        Prod.Lex.toLex_le_toLex]
  rw [hset, Finset.card_singleton]

end Papers.arxiv_2112_00899
