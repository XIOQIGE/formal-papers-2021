module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tori Braun, James Carzon, Jenna Gorham,
   Kelly Jabbusch, "Classifying toric 3-fold codes of dimensions 4 and 5", arXiv:2103.16763,
   https://arxiv.org/abs/2103.16763. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2103_16763.Defs
public import Papers.arxiv_2103_16763.ExceptionalTriangle

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Minimum Distances of Degenerate Planar Four-Point Toric 3-Fold Codes

This module formalizes the first half of Section 2 of Braun, Carzon, Gorham, and Jabbusch
(*Classifying toric 3-fold codes of dimensions 4 and 5*, `arXiv:2103.16763`):

* Minimum Hamming distances of the four degenerate $4$-dimensional toric $3$-fold codes arising
  from the embedded planar $4$-point polygons $P'^{(1)}_4, P'^{(2)}_4, P'^{(3)}_4, P'^{(4)}_4$
  (`sec. 2`), including the strict Hasse--Weil lower bound
  $d(C_{P'^{(4)}_4}) > (q - 1)^3 - (1 + q + 2\sqrt{q})(q - 1)$ for the exceptional triangle.
  (Section 2.1 and Theorem `thm:mindist4` for White's empty tetrahedra $T(s, t)$ live in
  `Papers.arxiv_2103_16763.Dim4MinDist`.)

## Main declarations

* `Papers.arxiv_2103_16763.hammingMinDist_embeddedFour_zero`,
  `Papers.arxiv_2103_16763.hammingMinDist_embeddedFour_one`,
  `Papers.arxiv_2103_16763.hammingMinDist_embeddedFour_two`,
  `Papers.arxiv_2103_16763.toricZeroCount_planarFour_three_lt`,
  `Papers.arxiv_2103_16763.hammingMinDist_embeddedFour_three_gt`.

## Source correspondence

* `manuscript.tex`:
  * Section 2 (lines 192–273): degenerate $4$-point polygons $P'^{(1)}_4, \dots, P'^{(4)}_4$ and
    their minimum distances.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2103_16763

open MvPolynomial
open scoped IntermediateField Polynomial

/-! ### 1. Planar 4-point polygons and their $\mathbb{R}^3$ embeddings (`sec. 2`) -/

section PlanarFourPolygons

variable (F : Type*) [Field F] [Fintype F] [DecidableEq F]

/-- General zero count of an embedded planar set $S_0 \times \{0\} \subseteq \mathbb{Z}^3$:
every codeword on $S_0 \times \{0\}$ evaluates identically to its restriction on $S_0$, so its
zero count in $(F^*)^3$ is $(|F| - 1)$ times its zero count in $(F^*)^2$. -/
theorem toricZeroCount_embedPlane (S₀ : Finset (Fin 2 → ℤ))
    (c : (S₀.image fun p : Fin 2 → ℤ ↦ (![p 0, p 1, 0] : Fin 3 → ℤ)) → F) :
    let S₁ : Finset (Fin 3 → ℤ) := S₀.image fun p ↦ ![p 0, p 1, 0]
    let c₀ : S₀ → F := fun p ↦ c ⟨![p.1 0, p.1 1, 0], Finset.mem_image_of_mem _ p.2⟩
    toricZeroCount F S₁ c = (Fintype.card F - 1) * toricZeroCount F S₀ c₀ := by
  intro S₁ c₀
  have hinj_emb : Function.Injective (fun p : Fin 2 → ℤ ↦ (![p 0, p 1, 0] : Fin 3 → ℤ)) := by
    intro p q hpq
    ext i
    fin_cases i
    · exact congrFun hpq 0
    · exact congrFun hpq 1
  have heval : ∀ (x y z : Fˣ),
      toricPolyEval F c ![x, y, z] = toricPolyEval F c₀ ![x, y] := by
    intro x y z
    simp only [toricPolyEval_apply]
    have h1 : (∑ p : S₁, c p * toricMonomial F p.1 ![x, y, z]) =
        ∑ q ∈ S₁, if hq : q ∈ S₁ then c ⟨q, hq⟩ * toricMonomial F q ![x, y, z] else 0 := by
      rw [← Finset.sum_attach S₁]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      simp [q.2]
    have h0 : (∑ p : S₀, c₀ p * toricMonomial F p.1 ![x, y]) =
        ∑ q ∈ S₀, if hq : q ∈ S₀ then c₀ ⟨q, hq⟩ * toricMonomial F q ![x, y] else 0 := by
      rw [← Finset.sum_attach S₀]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      simp [q.2]
    rw [h1, h0, Finset.sum_image (fun a _ b _ hab ↦ hinj_emb hab)]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hmem1 : (![p 0, p 1, 0] : Fin 3 → ℤ) ∈ S₁ := Finset.mem_image_of_mem _ hp
    simp only [hmem1, hp, ↓reduceDIte]
    have hmon : toricMonomial F ![p 0, p 1, 0] ![x, y, z] = toricMonomial F p ![x, y] := by
      simp [toricMonomialUnit_def, Fin.prod_univ_three, Fin.prod_univ_two]
    rw [hmon]
  let e3 : (Fin 3 → Fˣ) ≃ (Fin 2 → Fˣ) × Fˣ :=
    { toFun := fun v ↦ (![v 0, v 1], v 2)
      invFun := fun t ↦ ![t.1 0, t.1 1, t.2]
      left_inv := fun v ↦ by ext i; fin_cases i <;> rfl
      right_inv := fun t ↦ by
        rcases t with ⟨xy, z⟩
        ext i
        · fin_cases i <;> rfl
        · rfl }
  simp only [toricZeroCount_def]
  rw [← Finset.card_map e3.toEmbedding, Finset.map_filter]
  have hu : Finset.univ.map e3.toEmbedding =
      (Finset.univ : Finset (Fin 2 → Fˣ)) ×ˢ (Finset.univ : Finset Fˣ) := by
    ext t; simp
  rw [hu, Finset.card_filter, Finset.sum_product]
  have hterm : ∀ xy : Fin 2 → Fˣ,
      (∑ z : Fˣ,
          if ((fun v ↦ toricPolyEval F c v = 0) ∘ e3.symm) (xy, z) then (1 : ℕ) else 0) =
        if toricPolyEval F c₀ xy = 0 then Fintype.card F - 1 else 0 := fun xy ↦ by
    have hxy : ![xy 0, xy 1] = xy := by ext i; fin_cases i <;> rfl
    have hcomp : ∀ z : Fˣ,
        ((fun v ↦ toricPolyEval F c v = 0) ∘ e3.symm) (xy, z) ↔ toricPolyEval F c₀ xy = 0 :=
      fun z ↦ by
        change toricPolyEval F c ![xy 0, xy 1, z] = 0 ↔ _
        rw [heval (xy 0) (xy 1) z, hxy]
    simp_rw [hcomp]
    split_ifs
    · simp [Fintype.card_units]
    · simp
  rw [Finset.sum_congr rfl fun xy _ ↦ hterm xy]
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]

private lemma toricZeroCount_embeddedFour (i : Fin 4) (c : embeddedFourVertices i → F) :
    toricZeroCount F (embeddedFourVertices i) c =
      (Fintype.card F - 1) *
        toricZeroCount F (planarFourVertices i)
          (fun p ↦ c ⟨![p.1 0, p.1 1, 0],
            by rw [embeddedFourVertices_def]; exact Finset.mem_image_of_mem _ p.2⟩) := by
  have h := toricZeroCount_embedPlane F (planarFourVertices i)
    (fun q ↦ c ⟨q.1, by rw [embeddedFourVertices_def]; exact q.2⟩)
  convert h using 1
  rfl

private lemma sum_finset_four {α M : Type*} [DecidableEq α] [AddCommMonoid M]
    (S : Finset α) (p₀ p₁ p₂ p₃ : α) (hS : S = {p₀, p₁, p₂, p₃})
    (h01 : p₀ ∉ ({p₁, p₂, p₃} : Finset α))
    (h12 : p₁ ∉ ({p₂, p₃} : Finset α))
    (h23 : p₂ ≠ p₃) (f : S → M) :
    (∑ p : S, f p) =
      f ⟨p₀, hS ▸ by simp⟩ + f ⟨p₁, hS ▸ by simp⟩ +
        f ⟨p₂, hS ▸ by simp⟩ + f ⟨p₃, hS ▸ by simp⟩ := by
  have hattach : (∑ p : S, f p) = ∑ q ∈ S, if hq : q ∈ S then f ⟨q, hq⟩ else 0 := by
    rw [← Finset.sum_attach S]
    refine Finset.sum_congr rfl fun q _ ↦ by simp [q.2]
  rw [hattach]
  subst hS
  rw [Finset.sum_insert h01, Finset.sum_insert h12, Finset.sum_pair h23]
  simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, ↓reduceDIte]
  ac_rfl

private lemma toricZeroCount_fin2_eq_sum_card (S₀ : Finset (Fin 2 → ℤ)) (c₀ : S₀ → F) :
    toricZeroCount F S₀ c₀ =
      ∑ x : Fˣ, (Finset.univ.filter fun y : Fˣ ↦ toricPolyEval F c₀ ![x, y] = 0).card := by
  let e2 : (Fin 2 → Fˣ) ≃ Fˣ × Fˣ :=
    { toFun := fun v ↦ (v 0, v 1)
      invFun := fun t ↦ ![t.1, t.2]
      left_inv := fun v ↦ by ext i; fin_cases i <;> rfl
      right_inv := fun t ↦ by cases t; rfl }
  simp only [toricZeroCount_def]
  rw [← Finset.card_map e2.toEmbedding, Finset.map_filter]
  have hu : Finset.univ.map e2.toEmbedding =
      (Finset.univ : Finset Fˣ) ×ˢ (Finset.univ : Finset Fˣ) := by ext t; simp
  rw [hu, Finset.card_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.card_filter]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have hxy : ![x, y] = (fun i : Fin 2 ↦ if i = 0 then x else y) := by
    ext i; fin_cases i <;> rfl
  rfl

private lemma toricZeroCount_fin2_eq_card_pair (S₀ : Finset (Fin 2 → ℤ)) (c₀ : S₀ → F) :
    toricZeroCount F S₀ c₀ =
      (Finset.univ.filter fun xy : Fˣ × Fˣ ↦ toricPolyEval F c₀ ![xy.1, xy.2] = 0).card := by
  let e2 : (Fin 2 → Fˣ) ≃ Fˣ × Fˣ :=
    { toFun := fun v ↦ (v 0, v 1)
      invFun := fun t ↦ ![t.1, t.2]
      left_inv := fun v ↦ by ext i; fin_cases i <;> rfl
      right_inv := fun t ↦ by cases t; rfl }
  simp only [toricZeroCount_def]
  rw [← Finset.card_map e2.toEmbedding, Finset.map_filter]
  have hu : Finset.univ.map e2.toEmbedding = Finset.univ := by ext t; simp
  rw [hu]
  refine Finset.card_bij (fun xy _ ↦ xy) (fun xy hxy ↦ ?_) (fun _ _ _ _ h ↦ h)
    (fun xy hxy ↦ ⟨xy, ?_, rfl⟩)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hxy ⊢
    have hxy_eq : ![xy.1, xy.2] = (fun i : Fin 2 ↦ if i = 0 then xy.1 else xy.2) := by
      ext i; fin_cases i <;> rfl
    exact hxy
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hxy ⊢
    exact hxy

/-- A univariate cubic $a + b x + c x^2 + d x^3$ over a field has at most $3$ roots in $F^*$. -/
private lemma card_cubic_roots_units_le_three {a b c d : F}
    (hne : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 ∨ d ≠ 0) :
    (Finset.univ.filter fun x : Fˣ ↦
      a + b * (x : F) + c * (x : F) ^ 2 + d * (x : F) ^ 3 = 0).card ≤ 3 := by
  let P : F[X] :=
    Polynomial.C a + Polynomial.C b * Polynomial.X +
      Polynomial.C c * Polynomial.X ^ 2 + Polynomial.C d * Polynomial.X ^ 3
  have hP_ne : P ≠ 0 := by
    intro h0
    rcases hne with ha | hb | hc | hd
    · have h := congrArg (fun q : F[X] ↦ q.coeff 0) h0
      exact ha (by simpa [P] using h)
    · have h := congrArg (fun q : F[X] ↦ q.coeff 1) h0
      exact hb (by simpa [P] using h)
    · have h := congrArg (fun q : F[X] ↦ q.coeff 2) h0
      exact hc (by simpa [P] using h)
    · have h := congrArg (fun q : F[X] ↦ q.coeff 3) h0
      exact hd (by simpa [P] using h)
  have hdeg : P.natDegree ≤ 3 := by
    dsimp only [P]
    compute_degree!
  have hinj : (Finset.univ.filter fun x : Fˣ ↦
      a + b * (x : F) + c * (x : F) ^ 2 + d * (x : F) ^ 3 = 0).card ≤ P.roots.toFinset.card := by
    refine Finset.card_le_card_of_injOn (fun x : Fˣ ↦ (x : F)) (fun x hx ↦ ?_)
      (fun x₁ _ x₂ _ h ↦ Units.ext h)
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def]
    simp only [P, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_pow]
    exact hx
  exact hinj.trans ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' P |>.trans hdeg))

/-- A univariate quadratic $a + b x + c x^2$ over a field has at most $2$ roots in $F^*$. -/
private lemma card_quad_roots_units_le_two {a b c : F}
    (hne : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) :
    (Finset.univ.filter fun x : Fˣ ↦
      a + b * (x : F) + c * (x : F) ^ 2 = 0).card ≤ 2 := by
  let P : F[X] :=
    Polynomial.C a + Polynomial.C b * Polynomial.X + Polynomial.C c * Polynomial.X ^ 2
  have hP_ne : P ≠ 0 := by
    intro h0
    rcases hne with ha | hb | hc
    · have h := congrArg (fun q : F[X] ↦ q.coeff 0) h0
      exact ha (by simpa [P] using h)
    · have h := congrArg (fun q : F[X] ↦ q.coeff 1) h0
      exact hb (by simpa [P] using h)
    · have h := congrArg (fun q : F[X] ↦ q.coeff 2) h0
      exact hc (by simpa [P] using h)
  have hdeg : P.natDegree ≤ 2 := by
    dsimp only [P]
    compute_degree!
  have hinj : (Finset.univ.filter fun x : Fˣ ↦
      a + b * (x : F) + c * (x : F) ^ 2 = 0).card ≤ P.roots.toFinset.card := by
    refine Finset.card_le_card_of_injOn (fun x : Fˣ ↦ (x : F)) (fun x hx ↦ ?_)
      (fun x₁ _ x₂ _ h ↦ Units.ext h)
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def]
    simp only [P, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_pow]
    exact hx
  exact hinj.trans ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' P |>.trans hdeg))

private lemma card_filter_units_fst_eq (u : Fˣ) :
    (Finset.univ.filter fun xy : Fˣ × Fˣ ↦ xy.1 = u).card = Fintype.card F - 1 := by
  have hbij : (Finset.univ.filter fun xy : Fˣ × Fˣ ↦ xy.1 = u) =
      (Finset.univ : Finset Fˣ).map
        ⟨fun y : Fˣ ↦ (u, y), fun _ _ h ↦ congrArg Prod.snd h⟩ := by
    ext ⟨x, y⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    constructor
    · rintro rfl; exact ⟨y, rfl⟩
    · rintro ⟨_, h⟩; exact (Prod.mk.inj h).1.symm
  rw [hbij, Finset.card_map, Finset.card_univ, Fintype.card_units]

private lemma card_filter_units_snd_eq (v : Fˣ) :
    (Finset.univ.filter fun xy : Fˣ × Fˣ ↦ xy.2 = v).card = Fintype.card F - 1 := by
  have hbij : (Finset.univ.filter fun xy : Fˣ × Fˣ ↦ xy.2 = v) =
      (Finset.univ : Finset Fˣ).map
        ⟨fun x : Fˣ ↦ (x, v), fun _ _ h ↦ congrArg Prod.fst h⟩ := by
    ext ⟨x, y⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    constructor
    · rintro rfl; exact ⟨x, rfl⟩
    · rintro ⟨_, h⟩; exact (Prod.mk.inj h).2.symm
  rw [hbij, Finset.card_map, Finset.card_univ, Fintype.card_units]

private lemma card_filter_units_or_eq (u v : Fˣ) :
    (Finset.univ.filter fun xy : Fˣ × Fˣ ↦ xy.1 = u ∨ xy.2 = v).card =
      2 * Fintype.card F - 3 := by
  have hunion : (Finset.univ.filter fun xy : Fˣ × Fˣ ↦ xy.1 = u ∨ xy.2 = v) =
      (Finset.univ.filter fun xy : Fˣ × Fˣ ↦ xy.1 = u) ∪
        (Finset.univ.filter fun xy : Fˣ × Fˣ ↦ xy.2 = v) := by
    ext xy; simp [Finset.mem_union]
  have hinter : (Finset.univ.filter fun xy : Fˣ × Fˣ ↦ xy.1 = u) ∩
      (Finset.univ.filter fun xy : Fˣ × Fˣ ↦ xy.2 = v) = {(u, v)} := by
    ext ⟨x, y⟩
    simp [Prod.ext_iff]
  have hcard := Finset.card_union_add_card_inter
    (Finset.univ.filter fun xy : Fˣ × Fˣ ↦ xy.1 = u)
    (Finset.univ.filter fun xy : Fˣ × Fˣ ↦ xy.2 = v)
  rw [← hunion, hinter, Finset.card_singleton,
    card_filter_units_fst_eq F u, card_filter_units_snd_eq F v] at hcard
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  omega

/-- **Section 2 (`P'^{(1)}_4`)**: for $q \ge 5$, the toric code of the $4$-point collinear
segment embedded in $\mathbb{R}^3$ has minimum distance $(q - 1)^3 - 3(q - 1)^2$. -/
theorem hammingMinDist_embeddedFour_zero (hq : 5 ≤ Fintype.card F) :
    Set.hammingMinDist
        (toricCode F (embeddedFourVertices 0) : Set ((Fin 3 → Fˣ) → F)) =
      (Fintype.card F - 1) ^ 3 - 3 * (Fintype.card F - 1) ^ 2 := by
  have hS_ne : (embeddedFourVertices 0).Nonempty := ⟨![0, 0, 0], by
    simp [embeddedFourVertices_def, planarFourVertices_def]⟩
  have heval2 : ∀ (c₀ : planarFourVertices 0 → F) (x y : Fˣ), toricPolyEval F c₀ ![x, y] =
      c₀ ⟨![0, 0], by simp [planarFourVertices_def]⟩ +
      c₀ ⟨![1, 0], by simp [planarFourVertices_def]⟩ * (x : F) +
      c₀ ⟨![2, 0], by simp [planarFourVertices_def]⟩ * (x : F) ^ 2 +
      c₀ ⟨![3, 0], by simp [planarFourVertices_def]⟩ * (x : F) ^ 3 := by
    intro c₀ x y
    simp only [toricPolyEval_apply]
    have h01 : (![0, 0] : Fin 2 → ℤ) ∉ ({![1, 0], ![2, 0], ![3, 0]} : Finset _) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      refine ⟨?_, ?_, ?_⟩ <;> intro h <;> exact absurd (congrFun h 0) (by decide)
    have h12 : (![1, 0] : Fin 2 → ℤ) ∉ ({![2, 0], ![3, 0]} : Finset _) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      refine ⟨?_, ?_⟩ <;> intro h <;> exact absurd (congrFun h 0) (by decide)
    have h23 : (![2, 0] : Fin 2 → ℤ) ≠ ![3, 0] := by
      intro h; exact absurd (congrFun h 0) (by decide)
    rw [sum_finset_four _ _ _ _ _ (planarFourVertices_def 0) h01 h12 h23]
    have hm0 : toricMonomial F ![0, 0] ![x, y] = 1 := by
      simp [toricMonomialUnit_def, Fin.prod_univ_two]
    have hm1 : toricMonomial F ![1, 0] ![x, y] = (x : F) := by
      simp [toricMonomialUnit_def, Fin.prod_univ_two]
    have hm2 : toricMonomial F ![2, 0] ![x, y] = (x : F) ^ 2 := by
      simp [toricMonomialUnit_def, Fin.prod_univ_two, zpow_ofNat]
    have hm3 : toricMonomial F ![3, 0] ![x, y] = (x : F) ^ 3 := by
      simp [toricMonomialUnit_def, Fin.prod_univ_two, zpow_ofNat]
    rw [hm0, hm1, hm2, hm3]
    ring
  have hcount2_eq : ∀ c₀ : planarFourVertices 0 → F,
      toricZeroCount F (planarFourVertices 0) c₀ =
        (Finset.univ.filter fun x : Fˣ ↦
          c₀ ⟨![0, 0], by simp [planarFourVertices_def]⟩ +
          c₀ ⟨![1, 0], by simp [planarFourVertices_def]⟩ * (x : F) +
          c₀ ⟨![2, 0], by simp [planarFourVertices_def]⟩ * (x : F) ^ 2 +
          c₀ ⟨![3, 0], by simp [planarFourVertices_def]⟩ * (x : F) ^ 3 = 0).card *
          (Fintype.card F - 1) := by
    intro c₀
    rw [toricZeroCount_fin2_eq_sum_card]
    have hterm : ∀ x : Fˣ,
        (Finset.univ.filter fun y : Fˣ ↦ toricPolyEval F c₀ ![x, y] = 0).card =
          if c₀ ⟨![0, 0], by simp [planarFourVertices_def]⟩ +
            c₀ ⟨![1, 0], by simp [planarFourVertices_def]⟩ * (x : F) +
            c₀ ⟨![2, 0], by simp [planarFourVertices_def]⟩ * (x : F) ^ 2 +
            c₀ ⟨![3, 0], by simp [planarFourVertices_def]⟩ * (x : F) ^ 3 = 0 then
            Fintype.card F - 1 else 0 := fun x ↦ by
      simp_rw [heval2 c₀ x]
      by_cases hx : c₀ ⟨![0, 0], by simp [planarFourVertices_def]⟩ +
          c₀ ⟨![1, 0], by simp [planarFourVertices_def]⟩ * (x : F) +
          c₀ ⟨![2, 0], by simp [planarFourVertices_def]⟩ * (x : F) ^ 2 +
          c₀ ⟨![3, 0], by simp [planarFourVertices_def]⟩ * (x : F) ^ 3 = 0
      · simp [hx, Fintype.card_units]
      · simp [hx]
    simp_rw [hterm]
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
  refine hammingMinDist_toricCode_eq_sub_of_bound F _ hS_ne (3 * (Fintype.card F - 1) ^ 2) ?_ ?_ ?_
  · have hq1 : 3 < Fintype.card F - 1 :=
      Nat.lt_of_lt_of_le (by decide : 3 < 5 - 1) (Nat.sub_le_sub_right hq 1)
    have hpos : 0 < (Fintype.card F - 1) ^ 2 := by positivity
    calc
      3 * (Fintype.card F - 1) ^ 2 < (Fintype.card F - 1) * (Fintype.card F - 1) ^ 2 :=
        Nat.mul_lt_mul_of_pos_right hq1 hpos
      _ = (Fintype.card F - 1) ^ 3 := by ring
  · intro c hc
    rw [toricZeroCount_embeddedFour, hcount2_eq]
    let c₀ : planarFourVertices 0 → F := fun p ↦
      c ⟨![p.1 0, p.1 1, 0], embeddedFourVertices_def 0 ▸ Finset.mem_image_of_mem _ p.2⟩
    have hne : c₀ ⟨![0, 0], by simp [planarFourVertices_def]⟩ ≠ 0 ∨
        c₀ ⟨![1, 0], by simp [planarFourVertices_def]⟩ ≠ 0 ∨
        c₀ ⟨![2, 0], by simp [planarFourVertices_def]⟩ ≠ 0 ∨
        c₀ ⟨![3, 0], by simp [planarFourVertices_def]⟩ ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hc
      ext ⟨q, hq⟩
      simp only [embeddedFourVertices_def, Finset.mem_image] at hq
      obtain ⟨p, hp, rfl⟩ := hq
      simp only [planarFourVertices_def, Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · exact hall.1
      · exact hall.2.1
      · exact hall.2.2.1
      · exact hall.2.2.2
    calc
      (Fintype.card F - 1) *
          ((Finset.univ.filter fun x : Fˣ ↦
            c₀ ⟨![0, 0], by simp [planarFourVertices_def]⟩ +
            c₀ ⟨![1, 0], by simp [planarFourVertices_def]⟩ * (x : F) +
            c₀ ⟨![2, 0], by simp [planarFourVertices_def]⟩ * (x : F) ^ 2 +
            c₀ ⟨![3, 0], by simp [planarFourVertices_def]⟩ * (x : F) ^ 3 = 0).card *
            (Fintype.card F - 1))
          = (Finset.univ.filter fun x : Fˣ ↦
              c₀ ⟨![0, 0], by simp [planarFourVertices_def]⟩ +
              c₀ ⟨![1, 0], by simp [planarFourVertices_def]⟩ * (x : F) +
              c₀ ⟨![2, 0], by simp [planarFourVertices_def]⟩ * (x : F) ^ 2 +
              c₀ ⟨![3, 0], by simp [planarFourVertices_def]⟩ * (x : F) ^ 3 = 0).card *
              (Fintype.card F - 1) ^ 2 := by ring
      _ ≤ 3 * (Fintype.card F - 1) ^ 2 :=
          Nat.mul_le_mul_right _ (card_cubic_roots_units_le_three F hne)
  · have hcard3 : 2 < (Finset.univ : Finset Fˣ).card := by
      rw [Finset.card_univ, Fintype.card_units]; omega
    obtain ⟨u₁, _, u₂, _, u₃, _, h12, h13, h23⟩ := Finset.two_lt_card.mp hcard3
    let cmax : embeddedFourVertices 0 → F := fun q ↦
      if q.1 = ![0, 0, 0] then -(u₁ : F) * (u₂ : F) * (u₃ : F)
      else if q.1 = ![1, 0, 0] then (u₁ : F) * (u₂ : F) + (u₁ : F) * (u₃ : F) + (u₂ : F) * (u₃ : F)
      else if q.1 = ![2, 0, 0] then -((u₁ : F) + (u₂ : F) + (u₃ : F))
      else 1
    refine ⟨cmax, ?_, ?_⟩
    · intro h0
      have h3 := congrFun h0 ⟨![3, 0, 0],
        Finset.mem_image.mpr ⟨![3, 0], by simp [planarFourVertices_def], rfl⟩⟩
      simp [cmax] at h3
    · rw [toricZeroCount_embeddedFour, hcount2_eq]
      let c₀ : planarFourVertices 0 → F := fun p ↦
        cmax ⟨![p.1 0, p.1 1, 0], embeddedFourVertices_def 0 ▸ Finset.mem_image_of_mem _ p.2⟩
      have hval0 : c₀ ⟨![0, 0], by simp [planarFourVertices_def]⟩ =
          -(u₁ : F) * (u₂ : F) * (u₃ : F) := by simp [c₀, cmax]
      have hval1 : c₀ ⟨![1, 0], by simp [planarFourVertices_def]⟩ =
          (u₁ : F) * (u₂ : F) + (u₁ : F) * (u₃ : F) + (u₂ : F) * (u₃ : F) := by simp [c₀, cmax]
      have hval2 : c₀ ⟨![2, 0], by simp [planarFourVertices_def]⟩ =
          -((u₁ : F) + (u₂ : F) + (u₃ : F)) := by simp [c₀, cmax]
      have hval3 : c₀ ⟨![3, 0], by simp [planarFourVertices_def]⟩ = 1 := by simp [c₀, cmax]
      have hroots : (Finset.univ.filter fun x : Fˣ ↦
          c₀ ⟨![0, 0], by simp [planarFourVertices_def]⟩ +
          c₀ ⟨![1, 0], by simp [planarFourVertices_def]⟩ * (x : F) +
          c₀ ⟨![2, 0], by simp [planarFourVertices_def]⟩ * (x : F) ^ 2 +
          c₀ ⟨![3, 0], by simp [planarFourVertices_def]⟩ * (x : F) ^ 3 = 0) = {u₁, u₂, u₃} := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, hval0, hval1, hval2, hval3]
        have hfac : -(u₁ : F) * (u₂ : F) * (u₃ : F) +
            ((u₁ : F) * (u₂ : F) + (u₁ : F) * (u₃ : F) + (u₂ : F) * (u₃ : F)) * (x : F) +
            -((u₁ : F) + (u₂ : F) + (u₃ : F)) * (x : F) ^ 2 + 1 * (x : F) ^ 3 =
            ((x : F) - (u₁ : F)) * ((x : F) - (u₂ : F)) * ((x : F) - (u₃ : F)) := by ring
        rw [hfac, mul_eq_zero, mul_eq_zero, sub_eq_zero, sub_eq_zero, sub_eq_zero,
          Units.ext_iff, Units.ext_iff, Units.ext_iff]
        tauto
      rw [hroots, Finset.card_insert_of_notMem (by simp [h12, h13]), Finset.card_pair h23]
      ring

/-- **Section 2 (`P'^{(2)}_4`)**: for $q \ge 4$, the toric code of $P'^{(2)}_4$ in
$\mathbb{R}^3$ has minimum distance $(q - 1)^3 - 2(q - 1)^2$. -/
theorem hammingMinDist_embeddedFour_one (hq : 4 ≤ Fintype.card F) :
    Set.hammingMinDist
        (toricCode F (embeddedFourVertices 1) : Set ((Fin 3 → Fˣ) → F)) =
      (Fintype.card F - 1) ^ 3 - 2 * (Fintype.card F - 1) ^ 2 := by
  have hS_ne : (embeddedFourVertices 1).Nonempty := ⟨![0, 0, 0], by
    simp [embeddedFourVertices_def, planarFourVertices_def]⟩
  have heval2 : ∀ (c₀ : planarFourVertices 1 → F) (x y : Fˣ), toricPolyEval F c₀ ![x, y] =
      c₀ ⟨![0, 0], by simp [planarFourVertices_def]⟩ +
      c₀ ⟨![1, 0], by simp [planarFourVertices_def]⟩ * (x : F) +
      c₀ ⟨![2, 0], by simp [planarFourVertices_def]⟩ * (x : F) ^ 2 +
      c₀ ⟨![0, 1], by simp [planarFourVertices_def]⟩ * (y : F) := by
    intro c₀ x y
    simp only [toricPolyEval_apply]
    have h01 : (![0, 0] : Fin 2 → ℤ) ∉ ({![1, 0], ![2, 0], ![0, 1]} : Finset _) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      refine ⟨?_, ?_, ?_⟩
      · intro h; exact absurd (congrFun h 0) (by decide)
      · intro h; exact absurd (congrFun h 0) (by decide)
      · intro h; exact absurd (congrFun h 1) (by decide)
    have h12 : (![1, 0] : Fin 2 → ℤ) ∉ ({![2, 0], ![0, 1]} : Finset _) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      refine ⟨?_, ?_⟩
      · intro h; exact absurd (congrFun h 0) (by decide)
      · intro h; exact absurd (congrFun h 0) (by decide)
    have h23 : (![2, 0] : Fin 2 → ℤ) ≠ ![0, 1] := by
      intro h; exact absurd (congrFun h 0) (by decide)
    rw [sum_finset_four _ _ _ _ _ (planarFourVertices_def 1) h01 h12 h23]
    have hm0 : toricMonomial F ![0, 0] ![x, y] = 1 := by
      simp [toricMonomialUnit_def, Fin.prod_univ_two]
    have hm1 : toricMonomial F ![1, 0] ![x, y] = (x : F) := by
      simp [toricMonomialUnit_def, Fin.prod_univ_two]
    have hm2 : toricMonomial F ![2, 0] ![x, y] = (x : F) ^ 2 := by
      simp [toricMonomialUnit_def, Fin.prod_univ_two, zpow_ofNat]
    have hm3 : toricMonomial F ![0, 1] ![x, y] = (y : F) := by
      simp [toricMonomialUnit_def, Fin.prod_univ_two]
    rw [hm0, hm1, hm2, hm3]
    ring
  refine hammingMinDist_toricCode_eq_sub_of_bound F _ hS_ne (2 * (Fintype.card F - 1) ^ 2) ?_ ?_ ?_
  · have hq1 : 2 < Fintype.card F - 1 :=
      Nat.lt_of_lt_of_le (by decide : 2 < 4 - 1) (Nat.sub_le_sub_right hq 1)
    have hpos : 0 < (Fintype.card F - 1) ^ 2 := by positivity
    calc
      2 * (Fintype.card F - 1) ^ 2 < (Fintype.card F - 1) * (Fintype.card F - 1) ^ 2 :=
        Nat.mul_lt_mul_of_pos_right hq1 hpos
      _ = (Fintype.card F - 1) ^ 3 := by ring
  · intro c hc
    rw [toricZeroCount_embeddedFour]
    let c₀ : planarFourVertices 1 → F := fun p ↦
      c ⟨![p.1 0, p.1 1, 0], Finset.mem_image_of_mem _ p.2⟩
    let a := c₀ ⟨![0, 0], by simp [planarFourVertices_def]⟩
    let b := c₀ ⟨![1, 0], by simp [planarFourVertices_def]⟩
    let cc := c₀ ⟨![2, 0], by simp [planarFourVertices_def]⟩
    let d := c₀ ⟨![0, 1], by simp [planarFourVertices_def]⟩
    have hcount2 : toricZeroCount F (planarFourVertices 1) c₀ =
        ∑ x : Fˣ, (Finset.univ.filter fun y : Fˣ ↦
          a + b * (x : F) + cc * (x : F) ^ 2 + d * (y : F) = 0).card := by
      rw [toricZeroCount_fin2_eq_sum_card]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      congr 1; ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, heval2]
      rfl
    rw [hcount2]
    by_cases hd : d = 0
    · have hne : a ≠ 0 ∨ b ≠ 0 ∨ cc ≠ 0 := by
        by_contra hall
        push Not at hall
        apply hc
        ext ⟨q, hq⟩
        simp only [embeddedFourVertices_def, Finset.mem_image] at hq
        obtain ⟨p, hp, rfl⟩ := hq
        simp only [planarFourVertices_def, Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl
        · exact hall.1
        · exact hall.2.1
        · exact hall.2.2
        · exact hd
      have hsum : (∑ x : Fˣ, (Finset.univ.filter fun y : Fˣ ↦
          a + b * (x : F) + cc * (x : F) ^ 2 + d * (y : F) = 0).card) =
          (Finset.univ.filter fun x : Fˣ ↦
            a + b * (x : F) + cc * (x : F) ^ 2 = 0).card * (Fintype.card F - 1) := by
        have hterm : ∀ x : Fˣ,
            (Finset.univ.filter fun y : Fˣ ↦
              a + b * (x : F) + cc * (x : F) ^ 2 + d * (y : F) = 0).card =
              if a + b * (x : F) + cc * (x : F) ^ 2 = 0 then Fintype.card F - 1 else 0 := fun x ↦ by
          simp only [hd, zero_mul, add_zero]
          by_cases hx : a + b * (x : F) + cc * (x : F) ^ 2 = 0
          · simp [hx, Fintype.card_units]
          · simp [hx]
        simp_rw [hterm]
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
      rw [hsum]
      calc
        (Fintype.card F - 1) *
            ((Finset.univ.filter fun x : Fˣ ↦
              a + b * (x : F) + cc * (x : F) ^ 2 = 0).card * (Fintype.card F - 1))
            = (Finset.univ.filter fun x : Fˣ ↦
                a + b * (x : F) + cc * (x : F) ^ 2 = 0).card * (Fintype.card F - 1) ^ 2 := by ring
        _ ≤ 2 * (Fintype.card F - 1) ^ 2 :=
            Nat.mul_le_mul_right _ (card_quad_roots_units_le_two F hne)
    · have hterm_le : ∀ x : Fˣ,
          (Finset.univ.filter fun y : Fˣ ↦
            a + b * (x : F) + cc * (x : F) ^ 2 + d * (y : F) = 0).card ≤ 1 := fun x ↦ by
        rw [Finset.card_le_one]
        intro y₁ hy₁ y₂ hy₂
        have h1 := (Finset.mem_filter.mp hy₁).2
        have h2 := (Finset.mem_filter.mp hy₂).2
        have heq : d * (y₁ : F) = d * (y₂ : F) := by linear_combination h1 - h2
        exact Units.ext (mul_left_cancel₀ hd heq)
      have hsum_le : (∑ x : Fˣ, (Finset.univ.filter fun y : Fˣ ↦
          a + b * (x : F) + cc * (x : F) ^ 2 + d * (y : F) = 0).card) ≤ Fintype.card F - 1 := by
        calc
          ∑ x : Fˣ, (Finset.univ.filter fun y : Fˣ ↦
              a + b * (x : F) + cc * (x : F) ^ 2 + d * (y : F) = 0).card
              ≤ ∑ _x : Fˣ, 1 := Finset.sum_le_sum fun x _ ↦ hterm_le x
          _ = Fintype.card F - 1 := by simp [Fintype.card_units]
      calc
        (Fintype.card F - 1) *
            ∑ x : Fˣ, (Finset.univ.filter fun y : Fˣ ↦
              a + b * (x : F) + cc * (x : F) ^ 2 + d * (y : F) = 0).card
            ≤ (Fintype.card F - 1) * (Fintype.card F - 1) := Nat.mul_le_mul_left _ hsum_le
        _ ≤ 2 * (Fintype.card F - 1) ^ 2 := by
            have : (Fintype.card F - 1) * (Fintype.card F - 1) =
                1 * (Fintype.card F - 1) ^ 2 := by ring
            omega
  · have hcard2 : 1 < (Finset.univ : Finset Fˣ).card := by
      rw [Finset.card_univ, Fintype.card_units]; omega
    obtain ⟨u₁, _, u₂, _, h12⟩ := Finset.one_lt_card.mp hcard2
    let cmax : embeddedFourVertices 1 → F := fun q ↦
      if q.1 = ![0, 0, 0] then (u₁ : F) * (u₂ : F)
      else if q.1 = ![1, 0, 0] then -((u₁ : F) + (u₂ : F))
      else if q.1 = ![2, 0, 0] then 1
      else 0
    refine ⟨cmax, ?_, ?_⟩
    · intro h0
      have h2 := congrFun h0 ⟨![2, 0, 0],
        Finset.mem_image.mpr ⟨![2, 0], by simp [planarFourVertices_def], rfl⟩⟩
      simp [cmax] at h2
    · rw [toricZeroCount_embeddedFour]
      let c₀ : planarFourVertices 1 → F := fun p ↦
        cmax ⟨![p.1 0, p.1 1, 0], Finset.mem_image_of_mem _ p.2⟩
      have hcount2 : toricZeroCount F (planarFourVertices 1) c₀ =
          2 * (Fintype.card F - 1) := by
        rw [toricZeroCount_fin2_eq_sum_card]
        have hterm : ∀ x : Fˣ,
            (Finset.univ.filter fun y : Fˣ ↦ toricPolyEval F c₀ ![x, y] = 0).card =
              if x = u₁ ∨ x = u₂ then Fintype.card F - 1 else 0 := fun x ↦ by
          have heq_f : ∀ y : Fˣ, toricPolyEval F c₀ ![x, y] =
              ((x : F) - (u₁ : F)) * ((x : F) - (u₂ : F)) := fun y ↦ by
            rw [heval2]
            simp only [c₀, cmax, Matrix.cons_val_zero, Matrix.cons_val_one]
            have h10 : (![1, 0, 0] : Fin 3 → ℤ) ≠ ![0, 0, 0] := by
              intro h; exact absurd (congrFun h 0) (by decide)
            have h20 : (![2, 0, 0] : Fin 3 → ℤ) ≠ ![0, 0, 0] := by
              intro h; exact absurd (congrFun h 0) (by decide)
            have h21 : (![2, 0, 0] : Fin 3 → ℤ) ≠ ![1, 0, 0] := by
              intro h; exact absurd (congrFun h 0) (by decide)
            have h01_0 : (![0, 1, 0] : Fin 3 → ℤ) ≠ ![0, 0, 0] := by
              intro h; exact absurd (congrFun h 1) (by decide)
            have h01_1 : (![0, 1, 0] : Fin 3 → ℤ) ≠ ![1, 0, 0] := by
              intro h; exact absurd (congrFun h 0) (by decide)
            have h01_2 : (![0, 1, 0] : Fin 3 → ℤ) ≠ ![2, 0, 0] := by
              intro h; exact absurd (congrFun h 0) (by decide)
            simp only [h10, h20, h21, h01_0, h01_1, h01_2, ↓reduceIte]
            ring
          simp_rw [heq_f]
          by_cases hx : x = u₁ ∨ x = u₂
          · have hzero : ((x : F) - (u₁ : F)) * ((x : F) - (u₂ : F)) = 0 := by
              rcases hx with rfl | rfl <;> simp
            simp [hx, hzero, Fintype.card_units]
          · have hnz : ((x : F) - (u₁ : F)) * ((x : F) - (u₂ : F)) ≠ 0 := by
              rw [mul_ne_zero_iff, sub_ne_zero, sub_ne_zero, ne_eq, ne_eq,
                ← Units.ext_iff, ← Units.ext_iff]
              tauto
            simp [hx, hnz]
        simp_rw [hterm]
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
        have hset : (Finset.univ.filter fun x : Fˣ ↦ x = u₁ ∨ x = u₂) = {u₁, u₂} := by
          ext x; simp
        rw [hset, Finset.card_pair h12]
      rw [hcount2]
      ring

/-- **Section 2 (`P'^{(3)}_4`)**: for $q \ge 3$, the toric code of the unit square $P'^{(3)}_4$
embedded in $\mathbb{R}^3$ has minimum distance $(q - 1)^3 - (2q - 3)(q - 1)$. -/
theorem hammingMinDist_embeddedFour_two (hq : 3 ≤ Fintype.card F) :
    Set.hammingMinDist
        (toricCode F (embeddedFourVertices 2) : Set ((Fin 3 → Fˣ) → F)) =
      (Fintype.card F - 1) ^ 3 - (2 * Fintype.card F - 3) * (Fintype.card F - 1) := by
  have hS_ne : (embeddedFourVertices 2).Nonempty := ⟨![0, 0, 0], by
    simp [embeddedFourVertices_def, planarFourVertices_def]⟩
  have heval2 : ∀ (c₀ : planarFourVertices 2 → F) (x y : Fˣ), toricPolyEval F c₀ ![x, y] =
      c₀ ⟨![0, 0], by simp [planarFourVertices_def]⟩ +
      c₀ ⟨![1, 0], by simp [planarFourVertices_def]⟩ * (x : F) +
      c₀ ⟨![0, 1], by simp [planarFourVertices_def]⟩ * (y : F) +
      c₀ ⟨![1, 1], by simp [planarFourVertices_def]⟩ * (x : F) * (y : F) := by
    intro c₀ x y
    simp only [toricPolyEval_apply]
    have h01 : (![0, 0] : Fin 2 → ℤ) ∉ ({![1, 0], ![0, 1], ![1, 1]} : Finset _) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      refine ⟨?_, ?_, ?_⟩
      · intro h; exact absurd (congrFun h 0) (by decide)
      · intro h; exact absurd (congrFun h 1) (by decide)
      · intro h; exact absurd (congrFun h 0) (by decide)
    have h12 : (![1, 0] : Fin 2 → ℤ) ∉ ({![0, 1], ![1, 1]} : Finset _) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      refine ⟨?_, ?_⟩
      · intro h; exact absurd (congrFun h 0) (by decide)
      · intro h; exact absurd (congrFun h 1) (by decide)
    have h23 : (![0, 1] : Fin 2 → ℤ) ≠ ![1, 1] := by
      intro h; exact absurd (congrFun h 0) (by decide)
    rw [sum_finset_four _ _ _ _ _ (planarFourVertices_def 2) h01 h12 h23]
    have hm0 : toricMonomial F ![0, 0] ![x, y] = 1 := by
      simp [toricMonomialUnit_def, Fin.prod_univ_two]
    have hm1 : toricMonomial F ![1, 0] ![x, y] = (x : F) := by
      simp [toricMonomialUnit_def, Fin.prod_univ_two]
    have hm2 : toricMonomial F ![0, 1] ![x, y] = (y : F) := by
      simp [toricMonomialUnit_def, Fin.prod_univ_two]
    have hm3 : toricMonomial F ![1, 1] ![x, y] = (x : F) * (y : F) := by
      simp [toricMonomialUnit_def, Fin.prod_univ_two]
    rw [hm0, hm1, hm2, hm3]
    ring
  refine hammingMinDist_toricCode_eq_sub_of_bound F _ hS_ne
      ((2 * Fintype.card F - 3) * (Fintype.card F - 1)) ?_ ?_ ?_
  · have hq1 : 2 * Fintype.card F - 3 < (Fintype.card F - 1) ^ 2 := by
      have h2q : 3 ≤ 2 * Fintype.card F := by omega
      have h1q : 1 ≤ Fintype.card F := by omega
      zify [h2q, h1q]
      nlinarith [sq_nonneg ((Fintype.card F : ℤ) - 3)]
    have hpos : 0 < Fintype.card F - 1 := by omega
    calc
      (2 * Fintype.card F - 3) * (Fintype.card F - 1)
          < (Fintype.card F - 1) ^ 2 * (Fintype.card F - 1) :=
        Nat.mul_lt_mul_of_pos_right hq1 hpos
      _ = (Fintype.card F - 1) ^ 3 := by ring
  · intro c hc
    rw [toricZeroCount_embeddedFour, mul_comm]
    refine Nat.mul_le_mul_right _ ?_
    let c₀ : planarFourVertices 2 → F := fun p ↦
      c ⟨![p.1 0, p.1 1, 0], Finset.mem_image_of_mem _ p.2⟩
    let a := c₀ ⟨![0, 0], by simp [planarFourVertices_def]⟩
    let b := c₀ ⟨![1, 0], by simp [planarFourVertices_def]⟩
    let cc := c₀ ⟨![0, 1], by simp [planarFourVertices_def]⟩
    let d := c₀ ⟨![1, 1], by simp [planarFourVertices_def]⟩
    have hcount2 : toricZeroCount F (planarFourVertices 2) c₀ =
        (Finset.univ.filter fun xy : Fˣ × Fˣ ↦
          a + b * (xy.1 : F) + cc * (xy.2 : F) + d * (xy.1 : F) * (xy.2 : F) = 0).card := by
      rw [toricZeroCount_fin2_eq_card_pair]
      congr 1; ext xy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, heval2]
      rfl
    rw [hcount2]
    by_cases hd : d = 0
    · by_cases hbc : b = 0 ∧ cc = 0
      · have ha : a ≠ 0 := by
          intro ha0
          apply hc
          ext ⟨q, hq⟩
          simp only [embeddedFourVertices_def, Finset.mem_image] at hq
          obtain ⟨p, hp, rfl⟩ := hq
          simp only [planarFourVertices_def, Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl | rfl
          · exact ha0
          · exact hbc.1
          · exact hbc.2
          · exact hd
        have hemp : (Finset.univ.filter fun xy : Fˣ × Fˣ ↦
            a + b * (xy.1 : F) + cc * (xy.2 : F) + d * (xy.1 : F) * (xy.2 : F) = 0) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro xy _
          simp [ha, hbc.1, hbc.2, hd]
        rw [hemp, Finset.card_empty]
        exact Nat.zero_le _
      · rw [not_and_or] at hbc
        rcases hbc with hb | hcc
        · have hle : (Finset.univ.filter fun xy : Fˣ × Fˣ ↦
              a + b * (xy.1 : F) + cc * (xy.2 : F) + d * (xy.1 : F) * (xy.2 : F) = 0).card ≤
              Fintype.card F - 1 := by
            refine (Finset.card_le_card_of_injOn Prod.snd (fun _ _ ↦ Finset.mem_univ _)
              (fun xy₁ hxy₁ xy₂ hxy₂ hy ↦ ?_)).trans
              (by rw [Finset.card_univ, Fintype.card_units])
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, hd, zero_mul,
              add_zero] at hxy₁ hxy₂
            have h1 : b * (xy₁.1 : F) = b * (xy₂.1 : F) := by
              rw [hy] at hxy₁
              linear_combination hxy₁ - hxy₂
            exact Prod.ext (Units.ext (mul_left_cancel₀ hb h1)) hy
          omega
        · have hle : (Finset.univ.filter fun xy : Fˣ × Fˣ ↦
              a + b * (xy.1 : F) + cc * (xy.2 : F) + d * (xy.1 : F) * (xy.2 : F) = 0).card ≤
              Fintype.card F - 1 := by
            refine (Finset.card_le_card_of_injOn Prod.fst (fun _ _ ↦ Finset.mem_univ _)
              (fun xy₁ hxy₁ xy₂ hxy₂ hx ↦ ?_)).trans
              (by rw [Finset.card_univ, Fintype.card_units])
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, hd, zero_mul,
              add_zero] at hxy₁ hxy₂
            have h1 : cc * (xy₁.2 : F) = cc * (xy₂.2 : F) := by
              rw [hx] at hxy₁
              linear_combination hxy₁ - hxy₂
            exact Prod.ext hx (Units.ext (mul_left_cancel₀ hcc h1))
          omega
    · by_cases had : a * d = b * cc
      · have hfac : ∀ xy : Fˣ × Fˣ,
            a + b * (xy.1 : F) + cc * (xy.2 : F) + d * (xy.1 : F) * (xy.2 : F) = 0 ↔
              d * (xy.1 : F) + cc = 0 ∨ d * (xy.2 : F) + b = 0 := fun xy ↦ by
          have hid : d * (a + b * (xy.1 : F) + cc * (xy.2 : F) + d * (xy.1 : F) * (xy.2 : F)) =
              (d * (xy.1 : F) + cc) * (d * (xy.2 : F) + b) := by
            linear_combination had
          constructor
          · intro h
            have h0 : (d * (xy.1 : F) + cc) * (d * (xy.2 : F) + b) = 0 := by
              rw [← hid, h, mul_zero]
            exact mul_eq_zero.mp h0
          · intro h
            have h0 : d * (a + b * (xy.1 : F) + cc * (xy.2 : F) +
                d * (xy.1 : F) * (xy.2 : F)) = 0 := by
              rw [hid]
              rcases h with h1 | h2
              · simp [h1]
              · simp [h2]
            exact (mul_eq_zero.mp h0).resolve_left hd
        by_cases hcc : cc = 0
        · have hsub : (Finset.univ.filter fun xy : Fˣ × Fˣ ↦
              a + b * (xy.1 : F) + cc * (xy.2 : F) + d * (xy.1 : F) * (xy.2 : F) = 0).card ≤
              Fintype.card F - 1 := by
            refine (Finset.card_le_card_of_injOn Prod.fst (fun _ _ ↦ Finset.mem_univ _)
              (fun xy₁ hxy₁ xy₂ hxy₂ hx ↦ ?_)).trans
              (by rw [Finset.card_univ, Fintype.card_units])
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hxy₁ hxy₂
            rw [hfac] at hxy₁ hxy₂
            simp only [hcc, add_zero, mul_eq_zero, hd, false_or, Units.ne_zero] at hxy₁ hxy₂
            exact Prod.ext hx (Units.ext (mul_left_cancel₀ hd (by linear_combination hxy₁ - hxy₂)))
          omega
        · by_cases hb : b = 0
          · have hsub : (Finset.univ.filter fun xy : Fˣ × Fˣ ↦
                a + b * (xy.1 : F) + cc * (xy.2 : F) + d * (xy.1 : F) * (xy.2 : F) = 0).card ≤
                Fintype.card F - 1 := by
              refine (Finset.card_le_card_of_injOn Prod.snd (fun _ _ ↦ Finset.mem_univ _)
                (fun xy₁ hxy₁ xy₂ hxy₂ hy ↦ ?_)).trans
                (by rw [Finset.card_univ, Fintype.card_units])
              simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hxy₁ hxy₂
              rw [hfac] at hxy₁ hxy₂
              simp only [hb, add_zero, mul_eq_zero, hd, Units.ne_zero, or_false] at hxy₁ hxy₂
              exact Prod.ext
                (Units.ext (mul_left_cancel₀ hd (by linear_combination hxy₁ - hxy₂))) hy
            omega
          · let u : Fˣ := Units.mk0 (-cc * d⁻¹) (by simp [hcc, hd])
            let v : Fˣ := Units.mk0 (-b * d⁻¹) (by simp [hb, hd])
            have heq_set : (Finset.univ.filter fun xy : Fˣ × Fˣ ↦
                a + b * (xy.1 : F) + cc * (xy.2 : F) + d * (xy.1 : F) * (xy.2 : F) = 0) =
                Finset.univ.filter fun xy : Fˣ × Fˣ ↦ xy.1 = u ∨ xy.2 = v := by
              ext xy
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, hfac, Units.ext_iff, u, v,
                Units.val_mk0]
              constructor
              · rintro (h1 | h2)
                · left
                  have : d * (xy.1 : F) = -cc := by linear_combination h1
                  calc (xy.1 : F) = d⁻¹ * (d * (xy.1 : F)) := by rw [inv_mul_cancel_left₀ hd]
                    _ = -cc * d⁻¹ := by rw [this]; ring
                · right
                  have : d * (xy.2 : F) = -b := by linear_combination h2
                  calc (xy.2 : F) = d⁻¹ * (d * (xy.2 : F)) := by rw [inv_mul_cancel_left₀ hd]
                    _ = -b * d⁻¹ := by rw [this]; ring
              · rintro (h1 | h2)
                · left; rw [h1, mul_comm (-cc) d⁻¹, mul_inv_cancel_left₀ hd]; ring
                · right; rw [h2, mul_comm (-b) d⁻¹, mul_inv_cancel_left₀ hd]; ring
            rw [heq_set, card_filter_units_or_eq]
      · have hle : (Finset.univ.filter fun xy : Fˣ × Fˣ ↦
            a + b * (xy.1 : F) + cc * (xy.2 : F) + d * (xy.1 : F) * (xy.2 : F) = 0).card ≤
            Fintype.card F - 1 := by
          refine (Finset.card_le_card_of_injOn Prod.snd (fun _ _ ↦ Finset.mem_univ _)
            (fun xy₁ hxy₁ xy₂ hxy₂ hy ↦ ?_)).trans
            (by rw [Finset.card_univ, Fintype.card_units])
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hxy₁ hxy₂
          have hbdy : b + d * (xy₁.2 : F) ≠ 0 := by
            intro h0
            have h1 : a + cc * (xy₁.2 : F) = 0 := by
              linear_combination hxy₁ - (xy₁.1 : F) * h0
            apply had
            have hbd : d * (xy₁.2 : F) + b = 0 := by linear_combination h0
            have hcd : d * (a + cc * (xy₁.2 : F)) = 0 := by rw [h1, mul_zero]
            linear_combination hcd - cc * hbd
          have h1 : (b + d * (xy₁.2 : F)) * (xy₁.1 : F) =
              (b + d * (xy₁.2 : F)) * (xy₂.1 : F) := by
            rw [hy] at hxy₁ ⊢
            linear_combination hxy₁ - hxy₂
          exact Prod.ext (Units.ext (mul_left_cancel₀ hbdy h1)) hy
        omega
  · let cmax : embeddedFourVertices 2 → F := fun q ↦
      if q.1 = ![0, 0, 0] then 1
      else if q.1 = ![1, 0, 0] then -1
      else if q.1 = ![0, 1, 0] then -1
      else 1
    refine ⟨cmax, ?_, ?_⟩
    · intro h0
      have h1 := congrFun h0 ⟨![0, 0, 0],
        Finset.mem_image.mpr ⟨![0, 0], by simp [planarFourVertices_def], rfl⟩⟩
      simp [cmax] at h1
    · rw [toricZeroCount_embeddedFour, mul_comm]
      congr 1
      let c₀ : planarFourVertices 2 → F := fun p ↦
        cmax ⟨![p.1 0, p.1 1, 0], Finset.mem_image_of_mem _ p.2⟩
      rw [toricZeroCount_fin2_eq_card_pair]
      have heq_set : (Finset.univ.filter fun xy : Fˣ × Fˣ ↦
          toricPolyEval F c₀ ![xy.1, xy.2] = 0) =
          Finset.univ.filter fun xy : Fˣ × Fˣ ↦ xy.1 = 1 ∨ xy.2 = 1 := by
        ext xy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have h10 : (![1, 0, 0] : Fin 3 → ℤ) ≠ ![0, 0, 0] := by
          intro h; exact absurd (congrFun h 0) (by decide)
        have h01 : (![0, 1, 0] : Fin 3 → ℤ) ≠ ![0, 0, 0] := by
          intro h; exact absurd (congrFun h 1) (by decide)
        have h01_10 : (![0, 1, 0] : Fin 3 → ℤ) ≠ ![1, 0, 0] := by
          intro h; exact absurd (congrFun h 0) (by decide)
        have h11_00 : (![1, 1, 0] : Fin 3 → ℤ) ≠ ![0, 0, 0] := by
          intro h; exact absurd (congrFun h 0) (by decide)
        have h11_10 : (![1, 1, 0] : Fin 3 → ℤ) ≠ ![1, 0, 0] := by
          intro h; exact absurd (congrFun h 1) (by decide)
        have h11_01 : (![1, 1, 0] : Fin 3 → ℤ) ≠ ![0, 1, 0] := by
          intro h; exact absurd (congrFun h 0) (by decide)
        have hev : toricPolyEval F c₀ ![xy.1, xy.2] =
            ((xy.1 : F) - 1) * ((xy.2 : F) - 1) := by
          rw [heval2]
          simp only [c₀, cmax, Matrix.cons_val_zero, Matrix.cons_val_one, h10, h01, h01_10,
            h11_00, h11_10, h11_01, ↓reduceIte]
          ring
        rw [hev, mul_eq_zero, sub_eq_zero, sub_eq_zero, Units.ext_iff, Units.ext_iff, Units.val_one]
      rw [heq_set, card_filter_units_or_eq]

/-- **Section 2 (`P'^{(4)}_4`, exceptional triangle)**: for $q \ge 3$, the toric code of
$P'^{(4)}_4$ in $\mathbb{R}^3$ satisfies the strict minimum-distance bound
$$d(C_{P'^{(4)}_4}) > (q - 1)^3 - (1 + q + 2\sqrt{q})(q - 1).$$ -/
theorem hammingMinDist_embeddedFour_three_gt (hq : 3 ≤ Fintype.card F) :
    ((Fintype.card F - 1 : ℝ) ^ 3 -
        (1 + (Fintype.card F : ℝ) + 2 * Real.sqrt (Fintype.card F)) * (Fintype.card F - 1)) <
      (Set.hammingMinDist
        (toricCode F (embeddedFourVertices 3) : Set ((Fin 3 → Fˣ) → F)) : ℝ) := by
  have hS_ne : (embeddedFourVertices 3).Nonempty := ⟨![0, 0, 0], by
    simp [embeddedFourVertices_def, planarFourVertices_def]⟩
  have hzero_lt_real : ∀ c : embeddedFourVertices 3 → F, c ≠ 0 →
      (toricZeroCount F (embeddedFourVertices 3) c : ℝ) <
        (1 + (Fintype.card F : ℝ) + 2 * Real.sqrt (Fintype.card F)) * (Fintype.card F - 1) := by
    intro c hc
    rw [toricZeroCount_embeddedFour, Nat.cast_mul, mul_comm]
    let c₀ : planarFourVertices 3 → F := fun p ↦
      c ⟨![p.1 0, p.1 1, 0], Finset.mem_image_of_mem _ p.2⟩
    have hc₀ : c₀ ≠ 0 := by
      intro h0
      apply hc
      ext ⟨q, hq⟩
      simp only [embeddedFourVertices_def, Finset.mem_image] at hq
      obtain ⟨p, hp, rfl⟩ := hq
      exact congrFun h0 ⟨p, hp⟩
    have hq1_pos : (0 : ℝ) < (Fintype.card F : ℝ) - 1 := by
      have : (3 : ℝ) ≤ (Fintype.card F : ℝ) := by exact_mod_cast hq
      linarith
    have hq1_cast : ((Fintype.card F - 1 : ℕ) : ℝ) = (Fintype.card F : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    rw [hq1_cast]
    exact mul_lt_mul_of_pos_right (toricZeroCount_planarFour_three_lt F hq c₀ hc₀) hq1_pos
  by_cases hq5 : 5 ≤ Fintype.card F
  · have hzero_lt_cube : ∀ c : embeddedFourVertices 3 → F, c ≠ 0 →
        toricZeroCount F (embeddedFourVertices 3) c < (Fintype.card F - 1) ^ 3 := by
      intro c hc
      have h1 := hzero_lt_real c hc
      have hq_real : (5 : ℝ) ≤ (Fintype.card F : ℝ) := by exact_mod_cast hq5
      have hsqrt_le : Real.sqrt (Fintype.card F) ≤ (Fintype.card F : ℝ) - 1 := by
        rw [Real.sqrt_le_left (by linarith)]
        nlinarith [sq_nonneg ((Fintype.card F : ℝ) - 5)]
      have hq1_pos : (0 : ℝ) < (Fintype.card F : ℝ) - 1 := by linarith
      have h2 : (1 + (Fintype.card F : ℝ) + 2 * Real.sqrt (Fintype.card F)) *
          ((Fintype.card F : ℝ) - 1) ≤ ((Fintype.card F : ℝ) - 1) ^ 3 := by
        nlinarith [sq_nonneg ((Fintype.card F : ℝ) - 5), sq_nonneg (Real.sqrt (Fintype.card F))]
      have hlt_real : (toricZeroCount F (embeddedFourVertices 3) c : ℝ) <
          (((Fintype.card F - 1) ^ 3 : ℕ) : ℝ) := by
        rw [Nat.cast_pow, Nat.cast_sub (by omega), Nat.cast_one]
        exact lt_of_lt_of_le h1 h2
      exact Nat.cast_lt.mp hlt_real
    have hinj : Function.Injective (toricPolyEval F (S := embeddedFourVertices 3)) :=
      injective_toricPolyEval_of_zeroCount_lt F _ hzero_lt_cube
    rw [hammingMinDist_toricCode_eq_sub_sup_zeroCount F _ hS_ne hinj]
    have hNontriv : (Finset.univ.filter fun c : embeddedFourVertices 3 → F ↦ c ≠ 0).Nonempty := by
      obtain ⟨p0, hp0⟩ := hS_ne
      refine ⟨Pi.single ⟨p0, hp0⟩ 1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      intro h0
      have h1 := congrFun h0 ⟨p0, hp0⟩
      simp at h1
    obtain ⟨cmax, hcmax_mem, hcmax_eq⟩ :=
      Finset.exists_mem_eq_sup _ hNontriv (toricZeroCount F (embeddedFourVertices 3))
    rw [hcmax_eq]
    have hsup_le : (toricZeroCount F (embeddedFourVertices 3) cmax) ≤ (Fintype.card F - 1) ^ 3 :=
      (hzero_lt_cube cmax (Finset.mem_filter.mp hcmax_mem).2).le
    rw [Nat.cast_sub hsup_le, Nat.cast_pow, Nat.cast_sub (by omega), Nat.cast_one]
    linarith [hzero_lt_real cmax (Finset.mem_filter.mp hcmax_mem).2]
  · have hnonneg : (0 : ℝ) ≤ (Set.hammingMinDist
        (toricCode F (embeddedFourVertices 3) : Set ((Fin 3 → Fˣ) → F)) : ℝ) :=
      Nat.cast_nonneg _
    have hq_le4 : Fintype.card F ≤ 4 := by omega
    rcases Nat.eq_or_lt_of_le hq_le4 with hq4 | hq_lt4
    · have hsqrt4 : Real.sqrt (4 : ℝ) = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      have hzero_lt_27 : ∀ c : embeddedFourVertices 3 → F, c ≠ 0 →
          toricZeroCount F (embeddedFourVertices 3) c < (4 - 1) ^ 3 := by
        intro c hc
        have h1 := hzero_lt_real c hc
        rw [hq4] at h1
        norm_num [hsqrt4] at h1
        exact Nat.cast_lt.mp h1
      have hzero_lt_cube : ∀ c : embeddedFourVertices 3 → F, c ≠ 0 →
          toricZeroCount F (embeddedFourVertices 3) c < (Fintype.card F - 1) ^ 3 := by
        rw [hq4]; exact hzero_lt_27
      have hinj : Function.Injective (toricPolyEval F (S := embeddedFourVertices 3)) :=
        injective_toricPolyEval_of_zeroCount_lt F _ hzero_lt_cube
      rw [hammingMinDist_toricCode_eq_sub_sup_zeroCount F _ hS_ne hinj]
      have hNontriv :
          (Finset.univ.filter fun c : embeddedFourVertices 3 → F ↦ c ≠ 0).Nonempty := by
        obtain ⟨p0, hp0⟩ := hS_ne
        refine ⟨Pi.single ⟨p0, hp0⟩ 1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
        intro h0
        have h1 := congrFun h0 ⟨p0, hp0⟩
        simp at h1
      obtain ⟨cmax, hcmax_mem, hcmax_eq⟩ :=
        Finset.exists_mem_eq_sup _ hNontriv (toricZeroCount F (embeddedFourVertices 3))
      rw [hcmax_eq]
      have hsup_lt : (toricZeroCount F (embeddedFourVertices 3) cmax) < (Fintype.card F - 1) ^ 3 :=
        hzero_lt_cube cmax (Finset.mem_filter.mp hcmax_mem).2
      have hsup27 : toricZeroCount F (embeddedFourVertices 3) cmax < 27 := by
        rw [hq4] at hsup_lt; exact hsup_lt
      rw [Nat.cast_sub hsup_lt.le, Nat.cast_pow, Nat.cast_sub (by omega), Nat.cast_one, hq4]
      norm_num [hsqrt4]
      exact_mod_cast hsup27
    · have hq3 : Fintype.card F = 3 := by omega
      have hsqrt_pos : (0 : ℝ) < Real.sqrt (3 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
      rw [hq3]
      norm_num
      linarith

end PlanarFourPolygons

end Papers.arxiv_2103_16763
