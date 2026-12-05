module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Habibul Islam, Edgar Martínez-Moro, and Om Prakash, "Cyclic codes over a non-chain ring
R_{e,q} and their application to LCD codes", arXiv:2106.07962 (v1),
https://arxiv.org/abs/2106.07962. Original paper copyright (c) 2021 Habibul Islam, Edgar
Martínez-Moro, and Om Prakash, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2106_07962.CodeParameters

import Mathlib.Algebra.CharP.CharAndCard
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.AdjoinRoot

/-!
# Concrete Cyclic Code Examples over $R_{2,q}$ (Table 1, Rows 11–22)

Formal verification of Table 1, Rows 11–22 (`main.tex:631-654`) of Islam, Martínez-Moro, and
Prakash (`arXiv:2106.07962v1`) with $M = \begin{pmatrix} -2 & 2 \\ 2 & 2 \end{pmatrix}$
($M M^T = 8 I_2$), including repaired Row 13 $[28, 23, 4]$ (prints $24$), repaired Row 14 with
$n = 16$, $[32, 27, 4]$ (prints $n = 14$), and field-polymorphic $\mathbb{F}_9$ Rows 21–22 with
canonical `AdjoinRoot` existence `exists_field_card_nine_root`, under standard Lean axioms.
-/

public section

open Finset Matrix Polynomial
open TauCeti (cyclicCodeOfGenPoly IsCyclicCode)

namespace Papers.arxiv_2106_07962

local instance instFactPrimeThreeCyclicExt : Fact (Nat.Prime 3) := ⟨by decide⟩
local instance instFactPrimeSevenCyclicExt : Fact (Nat.Prime 7) := ⟨by decide⟩

/-! ### Canonical $\mathbb{F}_9$ helpers -/

/-- Any finite field of cardinality $9$ has characteristic $3$, hence $2 \neq 0$. -/
theorem two_ne_zero_of_card_eq_nine {F : Type*} [Field F] [Fintype F]
    (hcard : Fintype.card F = 9) : (2 : F) ≠ 0 := by
  have _ : CharP F 3 :=
    charP_of_card_eq_prime_pow (by rw [hcard]; norm_num : Fintype.card F = 3 ^ 2)
  exact fun h2 ↦ absurd ((CharP.cast_eq_zero_iff F 3 2).mp h2) (by decide)

/-- Canonical existence of a finite field of order $9$ containing a root $w$ of
$X^2 + 2X + 2 \in \mathbb{F}_3[X]$, constructed via `AdjoinRoot`. -/
theorem exists_field_card_nine_root :
    ∃ (F : Type) (_ : Field F) (_ : Fintype F) (w : F),
      Fintype.card F = 9 ∧ w ^ 2 + 2 * w + 2 = 0 := by
  let p : (ZMod 3)[X] := X ^ 2 + C 2 * X + C 2
  have hp_deg : p.natDegree = 2 := by dsimp [p]; compute_degree!
  have hp_irr : Irreducible p :=
    Polynomial.irreducible_of_degree_le_three_of_not_isRoot (by rw [hp_deg]; decide) fun x ↦ by
      simp only [p, Polynomial.IsRoot.def, eval_add, eval_mul, eval_pow, eval_X, eval_C]
      fin_cases x <;> decide
  have _ : Fact (Irreducible p) := ⟨hp_irr⟩
  let pb := AdjoinRoot.powerBasis hp_irr.ne_zero
  let hfin : Fintype (AdjoinRoot p) :=
    Fintype.ofEquiv (Fin pb.dim → ZMod 3) pb.basis.equivFun.toEquiv.symm
  have hcard : Fintype.card (AdjoinRoot p) = 9 := by
    rw [Fintype.card_congr pb.basis.equivFun.toEquiv, Fintype.card_fun,
      Fintype.card_fin, ZMod.card, AdjoinRoot.powerBasis_dim hp_irr.ne_zero, hp_deg]; norm_num
  refine ⟨AdjoinRoot p, inferInstance, hfin, AdjoinRoot.root p, hcard, ?_⟩
  have hroot : Polynomial.aeval (AdjoinRoot.root p) p = 0 := by
    rw [AdjoinRoot.aeval_eq (f := p) p, AdjoinRoot.mk_self]
  simpa only [p, map_add, map_mul, map_pow, aeval_X, aeval_C, map_ofNat] using hroot

/-! ### Private computable $\mathbb{F}_9$ and linear remainder-table checkers -/

private structure GF9 where
  a : ZMod 3
  b : ZMod 3
  deriving DecidableEq
private lemma gf9_ext {x y : GF9} (h1 : x.a = y.a) (h2 : x.b = y.b) : x = y := by
  cases x; cases y; simp_all
private def gf9Prod : GF9 ≃ ZMod 3 × ZMod 3 :=
  ⟨fun x ↦ (x.a, x.b), fun p ↦ ⟨p.1, p.2⟩, fun ⟨_, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
private instance instFintypeGF9 : Fintype GF9 := Fintype.ofEquiv _ gf9Prod.symm
private instance instZeroGF9 : Zero GF9 := ⟨⟨0, 0⟩⟩
private instance instOneGF9 : One GF9 := ⟨⟨1, 0⟩⟩
private instance instAddGF9 : Add GF9 := ⟨fun x y ↦ ⟨x.a + y.a, x.b + y.b⟩⟩
private instance instNegGF9 : Neg GF9 := ⟨fun x ↦ ⟨-x.a, -x.b⟩⟩
private instance instSubGF9 : Sub GF9 := ⟨fun x y ↦ ⟨x.a - y.a, x.b - y.b⟩⟩
private instance instMulGF9 : Mul GF9 :=
  ⟨fun x y ↦ ⟨x.a * y.a + x.b * y.b, x.a * y.b + x.b * y.a + x.b * y.b⟩⟩
private instance instNatCastGF9 : NatCast GF9 := ⟨fun n ↦ ⟨n, 0⟩⟩
private instance instIntCastGF9 : IntCast GF9 := ⟨fun z ↦ ⟨z, 0⟩⟩
private lemma gf9_zero : (0 : GF9) = ⟨0, 0⟩ := rfl
private lemma gf9_one : (1 : GF9) = ⟨1, 0⟩ := rfl
private lemma gf9_add (x y : GF9) : x + y = ⟨x.a + y.a, x.b + y.b⟩ := rfl
private lemma gf9_mul (x y : GF9) :
    x * y = ⟨x.a * y.a + x.b * y.b, x.a * y.b + x.b * y.a + x.b * y.b⟩ := rfl

private instance instCommRingGF9 : CommRing GF9 where
  nsmul := nsmulRec; zsmul := zsmulRec; npow := npowRec
  nsmul_zero _ := rfl; nsmul_succ _ _ := rfl
  zsmul_zero' _ := rfl; zsmul_succ' _ _ := rfl; zsmul_neg' _ _ := rfl
  add_assoc _ _ _ := gf9_ext (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add _ := gf9_ext (zero_add _) (zero_add _)
  add_zero _ := gf9_ext (add_zero _) (add_zero _)
  neg_add_cancel _ := gf9_ext (neg_add_cancel _) (neg_add_cancel _)
  add_comm _ _ := gf9_ext (add_comm _ _) (add_comm _ _)
  sub_eq_add_neg _ _ := gf9_ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
  mul_assoc _ _ _ := by apply gf9_ext <;> simp only [gf9_mul] <;> ring
  one_mul _ := by apply gf9_ext <;> simp only [gf9_one, gf9_mul] <;> ring
  mul_one _ := by apply gf9_ext <;> simp only [gf9_one, gf9_mul] <;> ring
  zero_mul _ := by apply gf9_ext <;> simp only [gf9_zero, gf9_mul] <;> ring
  mul_zero _ := by apply gf9_ext <;> simp only [gf9_zero, gf9_mul] <;> ring
  left_distrib _ _ _ := by apply gf9_ext <;> simp only [gf9_add, gf9_mul] <;> ring
  right_distrib _ _ _ := by apply gf9_ext <;> simp only [gf9_add, gf9_mul] <;> ring
  mul_comm _ _ := by apply gf9_ext <;> simp only [gf9_mul] <;> ring
  natCast_zero := by apply gf9_ext <;> rfl
  natCast_succ n := gf9_ext (Nat.cast_succ n) (add_zero _).symm
  intCast_ofNat _ := by apply gf9_ext <;> rfl
  intCast_negSucc n := gf9_ext (Int.cast_negSucc n) neg_zero.symm

private instance instNontrivialGF9 : Nontrivial GF9 := ⟨⟨1, 0, by decide⟩⟩

private def forceGF9 {α : Type*} (x : GF9) (k : GF9 → α) : α :=
  match x.a.val, x.b.val with
  | 0, 0 => k ⟨0, 0⟩ | 0, 1 => k ⟨0, 1⟩ | 0, 2 => k ⟨0, 2⟩
  | 1, 0 => k ⟨1, 0⟩ | 1, 1 => k ⟨1, 1⟩ | 1, 2 => k ⟨1, 2⟩
  | 2, 0 => k ⟨2, 0⟩ | 2, 1 => k ⟨2, 1⟩ | _, _ => k ⟨2, 2⟩

private lemma forceGF9_eq {α : Type*} (x : GF9) (k : GF9 → α) : forceGF9 x k = k x := by
  rcases x with ⟨a, b⟩; fin_cases a <;> fin_cases b <;> rfl

private noncomputable def gf9Equiv {F : Type*} [Field F] [Fintype F]
    (hcard : Fintype.card F = 9) (w : F) (hw : w ^ 2 + 2 * w + 2 = 0) : GF9 ≃+* F := by
  have _ : CharP F 3 :=
    charP_of_card_eq_prime_pow (by rw [hcard]; norm_num : Fintype.card F = 3 ^ 2)
  let φ : ZMod 3 →+* F := ZMod.castHom (dvd_refl 3) F
  have hφ : Function.Injective φ := RingHom.injective φ
  have h3 : (3 : F) = 0 := CharP.cast_eq_zero F 3
  have hw2 : w ^ 2 = w + 1 := by
    have h1 : w ^ 2 - (w + 1) = (w ^ 2 + 2 * w + 2) - 3 * (w + 1) := by ring
    rw [hw, h3, zero_mul, sub_zero] at h1; exact sub_eq_zero.mp h1
  let f : GF9 →+* F :=
    { toFun := fun x ↦ φ x.a + φ x.b * w
      map_one' := by change φ 1 + φ 0 * w = 1; simp
      map_mul' := fun x y ↦ by
        change φ (x.a * y.a + x.b * y.b) + φ (x.a * y.b + x.b * y.a + x.b * y.b) * w =
          (φ x.a + φ x.b * w) * (φ y.a + φ y.b * w)
        simp only [map_add, map_mul]
        calc _ = φ x.a * φ y.a + (φ x.a * φ y.b + φ x.b * φ y.a) * w +
              φ x.b * φ y.b * (w + 1) := by ring
          _ = _ := by rw [← hw2]; ring
      map_zero' := by change φ 0 + φ 0 * w = 0; simp
      map_add' := fun x y ↦ by
        change φ (x.a + y.a) + φ (x.b + y.b) * w = _; simp only [map_add]; ring }
  have hf_inj : Function.Injective f := fun x y hxy ↦ by
    have hsub : f (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    set z := x - y; change φ z.a + φ z.b * w = 0 at hsub; refine sub_eq_zero.mp ?_
    by_cases hb : z.b = 0
    · rw [hb, map_zero, zero_mul, add_zero] at hsub
      exact gf9_ext (hφ (hsub.trans (map_zero φ).symm)) hb
    · have hφb : φ z.b ≠ 0 := fun h ↦ hb (hφ (h.trans (map_zero φ).symm))
      have hwc : w = φ (-z.b⁻¹ * z.a) := by
        rw [← inv_mul_cancel_left₀ hφb w, eq_neg_of_add_eq_zero_right hsub]
        simp [map_mul, map_neg, map_inv₀]
      have hc0 : φ ((-z.b⁻¹ * z.a) ^ 2 + 2 * (-z.b⁻¹ * z.a) + 2) = 0 := by
        simpa only [map_add, map_mul, map_pow, map_ofNat, ← hwc] using hw
      exact absurd (hφ (hc0.trans (map_zero φ).symm))
        ((by decide : ∀ c : ZMod 3, c ^ 2 + 2 * c + 2 ≠ 0) _)
  exact RingEquiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, by
    rw [Fintype.card_congr gf9Prod, Fintype.card_prod, ZMod.card, hcard]⟩)

private lemma gf9Equiv_w {F : Type*} [Field F] [Fintype F]
    (hcard : Fintype.card F = 9) (w : F) (hw : w ^ 2 + 2 * w + 2 = 0) :
    gf9Equiv hcard w hw ⟨0, 1⟩ = w := by
  have _ : CharP F 3 :=
    charP_of_card_eq_prime_pow (by rw [hcard]; norm_num : Fintype.card F = 3 ^ 2)
  change ZMod.castHom (dvd_refl 3) F 0 + ZMod.castHom (dvd_refl 3) F 1 * w = w; simp

private lemma gf9Equiv_pow {F : Type*} [Field F] [Fintype F] (hcard : Fintype.card F = 9)
    (w : F) (hw : w ^ 2 + 2 * w + 2 = 0) (k : ℕ) (x : GF9)
    (hx : (⟨0, 1⟩ : GF9) ^ k = x := by decide) : gf9Equiv hcard w hw x = w ^ k := by
  rw [← hx, map_pow, gf9Equiv_w]

private lemma gf9Equiv_two {F : Type*} [Field F] [Fintype F] (hcard : Fintype.card F = 9)
    (w : F) (hw : w ^ 2 + 2 * w + 2 = 0) : gf9Equiv hcard w hw ⟨2, 0⟩ = 2 := by
  rw [← (by decide : (2 : GF9) = ⟨2, 0⟩), map_ofNat]

private def shiftList {R : Type*} [Ring R] (t r : List R) : List R :=
  let last := r.getD (t.length - 1) 0; List.zipWith (fun p ti ↦ p - last * ti) (0 :: r) t

private def mapForce {R α : Type*} (f : R → (R → α) → α) : List R → (List R → α) → α
  | [], k => k []
  | x :: xs, k => f x fun y ↦ mapForce f xs fun ys ↦ k (y :: ys)

private def remRevTbl {R : Type*} [Ring R] (f : R → (R → List (List R)) → List (List R))
    (t : List R) : ℕ → List (List R)
  | 0 => [1 :: List.replicate (t.length - 1) 0]
  | k + 1 => match remRevTbl f t k with
    | [] => [] | cur :: rest => mapForce f (shiftList t cur) fun next ↦ next :: cur :: rest

private def remTbl {R : Type*} [Ring R] (n : ℕ) (t : List R) : List (List R) :=
  (remRevTbl (fun x k ↦ k x) t n).reverse

private def dvdTbl {R : Type*} [Ring R] [DecidableEq R] (n : ℕ) (t : List R) : Bool :=
  match remRevTbl (fun x k ↦ k x) t n with
  | [] => false
  | last :: _ => (List.range t.length).all fun l ↦ last.getD l 0 == if l = 0 then 1 else 0

private def noBinTbl {R : Type*} [Ring R] [DecidableEq R] (n : ℕ) (t : List R) : Bool :=
  ((remTbl (n - 1) t).drop 1).all fun r ↦
    (List.range t.length).any fun l ↦ (l != 0) && (r.getD l 0 != 0)

private def noTriPairList {R : Type*} [Ring R] [DecidableEq R] (d : ℕ) (r1 r2 : List R) : Bool :=
  ((List.range d).filter fun m ↦ (m != 0) && (r1.getD m 0 != 0)).all fun m ↦
    ((List.range d).any fun k ↦ (k != 0) &&
      (r1.getD m 0 * r2.getD k 0 != r2.getD m 0 * r1.getD k 0)) ||
      (r1.getD m 0 * r2.getD 0 0 == r2.getD m 0 * r1.getD 0 0)

private def noTriPairs {R : Type*} [Ring R] [DecidableEq R] (d : ℕ) : List (List R) → Bool
  | [] => true
  | r1 :: rest => rest.all (noTriPairList d r1) && noTriPairs d rest

private def noTriTblF {R : Type*} [Ring R] [DecidableEq R]
    (f : R → (R → List (List R)) → List (List R)) (n : ℕ) (t : List R) : Bool :=
  noTriPairs t.length (((remRevTbl f t (n - 1)).reverse).drop 1)

private lemma mapForce_eq {R α : Type*} (f : R → (R → α) → α)
    (hf : ∀ (x : R) (k : R → α), f x k = k x) (L : List R) (k : List R → α) :
    mapForce f L k = k L := by
  induction L generalizing k with | nil => rfl | cons _ _ ih => simp only [mapForce, hf, ih]

private lemma remRevTbl_eq {R : Type*} [Ring R] (f : R → (R → List (List R)) → List (List R))
    (hf : ∀ (x : R) (k : R → List (List R)), f x k = k x) (t : List R) (k : ℕ) :
    remRevTbl f t k = remRevTbl (fun x k ↦ k x) t k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [remRevTbl] at ih ⊢; rw [ih]
    cases remRevTbl (fun x k ↦ k x) t k with
    | nil => rfl | cons _ _ => dsimp only; rw [mapForce_eq f hf, mapForce_eq _ (fun _ _ ↦ rfl)]

private lemma remRevTbl_succ {R : Type*} [Ring R] (t : List R) (k : ℕ) :
    remRevTbl (fun x k ↦ k x) t (k + 1) = match remRevTbl (fun x k ↦ k x) t k with
      | [] => [] | c :: r => shiftList t c :: c :: r := by
  simp only [remRevTbl]; cases remRevTbl (fun x k ↦ k x) t k with
  | nil => rfl | cons _ _ => exact mapForce_eq _ (fun _ _ ↦ rfl) _ _

private lemma remRevTbl_spec {R : Type*} [Ring R] (t : List R) (ht : 0 < t.length) (k : ℕ) :
    ∃ cur rest, remRevTbl (fun x k ↦ k x) t k = cur :: rest ∧
      cur.length = t.length ∧ rest.length = k := by
  induction k with
  | zero => exact ⟨_, [], rfl, by simp; omega, rfl⟩
  | succ k ih =>
    obtain ⟨cur, rest, hcr, hcl, hrl⟩ := ih
    exact ⟨shiftList t cur, cur :: rest, by rw [remRevTbl_succ, hcr],
      by simp [shiftList, hcl], by simp [hrl]⟩

private lemma remTbl_len {R : Type*} [Ring R] (t : List R) (ht : 0 < t.length) (k : ℕ) :
    (remTbl k t).length = k + 1 := by
  obtain ⟨_, _, hcr, _, hrl⟩ := remRevTbl_spec t ht k; simp [remTbl, hcr, hrl]

private lemma remTbl_getD {R : Type*} [Ring R] (t : List R) (ht : 0 < t.length) (n : ℕ) :
    ∀ m (_hm : m ≤ n) (l : Fin t.length),
      ((remTbl n t).getD m []).getD l 0 = polyRemCoeff (fun i : Fin t.length ↦ t[i]) m l := by
  induction n with
  | zero =>
    intro m hm l; obtain rfl : m = 0 := by omega
    rcases l with ⟨_ | l, hl⟩ <;> simp [remTbl, remRevTbl]
    simp [Nat.lt_sub_iff_add_lt.mpr (by omega : l + 1 < t.length)]
  | succ n ih =>
    obtain ⟨cur, rest, hcr, hcl, hrl⟩ := remRevTbl_spec t ht n
    have hlast : (remTbl n t).getD n [] = cur := by
      simp [remTbl, hcr, List.getD_eq_getElem?_getD, hrl]
    intro m hm l; rw [show remTbl (n + 1) t = remTbl n t ++ [shiftList t cur] by
      simp [remTbl, remRevTbl_succ, hcr]]
    by_cases hmn : m ≤ n
    · have hlt : m < (remTbl n t).length := by rw [remTbl_len t ht n]; omega
      simp only [List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_left hlt, ← List.getD_eq_getElem?_getD]; exact ih m hmn l
    · obtain rfl : m = n + 1 := by omega
      simp only [List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_right (by rw [remTbl_len t ht n]), remTbl_len t ht n,
        Nat.sub_self, List.getElem?_cons_zero, Option.getD_some, ← List.getD_eq_getElem?_getD]
      have hzip : (shiftList t cur).getD l.1 0 =
          (0 :: cur)[l.1]'(by simp [hcl]) - cur.getD (t.length - 1) 0 * t[l.1] := by
        simp [shiftList, List.getD_eq_getElem?_getD, List.getElem?_zipWith,
          List.getElem?_eq_getElem (by simp [hcl] : l.1 < (0 :: cur).length)]
      rw [hzip, polyRemCoeff_succ, polyShiftStep_apply,
        ← ih n (le_refl n) ⟨t.length - 1, Nat.sub_lt ht Nat.one_pos⟩, hlast]
      congr 1; rcases l with ⟨_ | l, hl⟩
      · simp
      · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
          Nat.add_sub_cancel, List.getElem_cons_succ]
        have hp := ih n (le_refl n) ⟨l, by omega⟩
        rwa [hlast, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by omega : l < cur.length), Option.getD_some] at hp

private lemma coeff_polyFromDesc_cons_one {R : Type*} [Semiring R] (L : List R)
    (l : Fin L.length) :
    L.reverse[l.1]'(by simp [l.2]) = (polyFromDesc ((1 : R) :: L)).coeff l := by
  rw [coeff_polyFromDesc, List.reverse_cons,
    List.getElem?_append_left (by simp [l.2]), List.getElem?_eq_getElem (by simp [l.2])]; rfl

private lemma remTbl_getD_rev {R : Type*} [Ring R] (L : List R) [NeZero L.length] (n : ℕ)
    {k : ℕ} (hk : k ≤ n) (l : Fin L.length) :
    ((remTbl n L.reverse).getD k []).getD l.1 0 =
      polyRemCoeff (fun i : Fin L.length ↦ L.reverse[i.1]'(by simp [i.2])) k l := by
  have hc : ∀ {d₁ d₂ : ℕ} (h : d₁ = d₂) (t : Fin d₂ → R) (m : ℕ) (i : Fin d₁),
      polyRemCoeff (t ∘ Fin.cast h) m i = polyRemCoeff t m (Fin.cast h i) := fun h ↦ by
    subst h; intros; rfl
  exact (remTbl_getD L.reverse (by simpa using NeZero.pos L.length) n k hk
    (Fin.cast List.length_reverse.symm l)).trans (hc List.length_reverse.symm _ k l).symm

private lemma dvd_X_pow_sub_one_of_tbl {R : Type*} [CommRing R] [Nontrivial R] [DecidableEq R]
    (n : ℕ) (L : List R) [NeZero L.length] (hdvd : dvdTbl n L.reverse = true) :
    polyFromDesc ((1 : R) :: L) ∣ X ^ n - 1 := by
  obtain ⟨last, _, hlr, _, hrl⟩ := remRevTbl_spec L.reverse (by simpa using NeZero.pos L.length) n
  have hget : (remTbl n L.reverse).getD n [] = last := by
    simp [remTbl, hlr, List.getD_eq_getElem?_getD, hrl]
  rw [dvdTbl, hlr] at hdvd; dsimp only at hdvd; rw [List.all_eq_true] at hdvd
  let t : Fin L.length → R := fun i ↦ L.reverse[i.1]'(by simp [i.2])
  have hc : ∀ l : Fin L.length, polyRemCoeff t n l = if l.1 = 0 then 1 else 0 := fun l ↦ by
    have hl := hdvd l.1 (List.mem_range.mpr (by simp))
    rwa [← hget, remTbl_getD_rev L n (le_refl n) l, beq_iff_eq] at hl
  have hsum : ∑ l : Fin L.length, C (polyRemCoeff t n l) * X ^ (l : ℕ) = 1 := by
    rw [Finset.sum_eq_single ⟨0, NeZero.pos L.length⟩]
    · simp [hc 0]
    · exact fun l _ hl0 ↦ by simp [hc l, show (l : ℕ) ≠ 0 from fun h ↦ hl0 (Fin.ext h)]
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  simpa [hsum] using dvd_X_pow_sub_sum_polyRemCoeff (monic_polyFromDesc_cons_one L)
    (natDegree_polyFromDesc_cons one_ne_zero L) t (coeff_polyFromDesc_cons_one L) n

private lemma drop_one_getElem_eq_getD {R : Type*} (L : List (List R)) {k : ℕ}
    (hk1 : 1 ≤ k) (hk : k < L.length) :
    (L.drop 1)[k - 1]'(by simp; omega) = L.getD k [] := by
  simp only [List.getElem_drop, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk,
    Option.getD_some]; congr 1; omega

private lemma noBinomialDvdCheck_of_tbl {R : Type*} [Ring R] [DecidableEq R] (n : ℕ)
    (L : List R) [NeZero L.length] (hbin : noBinTbl n L.reverse = true) :
    noBinomialDvdCheck n (fun i : Fin L.length ↦ L.reverse[i.1]'(by simp [i.2])) = true := by
  have hlen := remTbl_len L.reverse (by simpa using NeZero.pos L.length) (n - 1)
  rw [noBinomialDvdCheck_def, List.all_eq_true]; rw [noBinTbl, List.all_eq_true] at hbin
  intro k hk; rw [List.mem_range] at hk; split_ifs with h0
  · rfl
  · have hmem : (remTbl (n - 1) L.reverse).getD k [] ∈ (remTbl (n - 1) L.reverse).drop 1 :=
      drop_one_getElem_eq_getD _ (k := k) (by omega) (by rw [hlen]; omega) ▸
        List.getElem_mem (by simp [hlen]; omega)
    have hkr := hbin _ hmem
    simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, bne_iff_ne, ne_eq] at hkr ⊢
    obtain ⟨l, hl, hl0, hne⟩ := hkr; have hl' : l < L.length := by simpa using hl
    exact ⟨⟨l, hl'⟩, List.mem_finRange _, hl0,
      by rwa [← remTbl_getD_rev L (n - 1) (by omega) ⟨l, hl'⟩]⟩

private lemma noTriPairs_iff {R : Type*} [Ring R] [DecidableEq R] (d : ℕ) (rs : List (List R)) :
    noTriPairs d rs = true ↔
      ∀ i j (_hi : i < j) (hj : j < rs.length), noTriPairList d rs[i] rs[j] = true := by
  induction rs with
  | nil => simp [noTriPairs]
  | cons r1 rest ih =>
    simp only [noTriPairs, Bool.and_eq_true, List.all_eq_true, ih]
    refine ⟨fun ⟨h1, h2⟩ i j hi hj ↦ ?_, fun h ↦ ⟨fun r2 hr2 ↦ ?_, fun i j hi hj ↦ ?_⟩⟩
    · rcases i with _ | i <;> rcases j with _ | j <;> try omega
      · exact h1 _ (List.getElem_mem (by simpa using hj))
      · exact h2 i j (by omega) (by simpa using hj)
    · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hr2
      exact h 0 (j + 1) (Nat.zero_lt_succ j) (by simpa using hj)
    · exact h (i + 1) (j + 1) (by omega) (by simpa using hj)

private lemma noTrinomialDvdCheck_of_tbl {R : Type*} [Ring R] [DecidableEq R] (n : ℕ)
    (L : List R) [NeZero L.length] (htri : noTriTblF (fun x k ↦ k x) n L.reverse = true) :
    noTrinomialDvdCheck n (fun i : Fin L.length ↦ L.reverse[i.1]'(by simp [i.2])) = true := by
  have hlen := remTbl_len L.reverse (by simpa using NeZero.pos L.length) (n - 1)
  rw [noTriTblF, ← remTbl, noTriPairs_iff] at htri
  rw [noTrinomialDvdCheck_def, noTrinomialRangeCheck_def, List.all_eq_true]
  intro δ hδ; rw [List.mem_range] at hδ; dsimp only; split_ifs with h0
  · rfl
  · rw [List.all_eq_true]; intro ε hε; rw [List.mem_range] at hε
    set i := 1 + δ; set j := i + 1 + ε
    have hp := htri (i - 1) (j - 1) (by omega) (by simp [hlen]; omega)
    rw [drop_one_getElem_eq_getD _ (k := i) (by omega) (by rw [hlen]; omega),
      drop_one_getElem_eq_getD _ (k := j) (by omega) (by rw [hlen]; omega), noTriPairList] at hp
    rw [noTrinomialPairAt_def]; dsimp only
    simp only [List.all_eq_true, List.mem_filter, List.mem_finRange, List.mem_range, true_and,
      Bool.and_eq_true, Bool.or_eq_true, List.any_eq_true, bne_iff_ne, beq_iff_eq, ne_eq,
      and_imp] at hp ⊢
    intro m hm0 hrm
    have hi : ∀ x, ((remTbl (n - 1) L.reverse).getD i []).getD x.1 0 =
        polyRemCoeff (fun i : Fin L.length ↦ L.reverse[i.1]'(by simp [i.2])) i x :=
      fun x ↦ remTbl_getD_rev L (n - 1) (by omega) x
    have hj : ∀ x, ((remTbl (n - 1) L.reverse).getD j []).getD x.1 0 =
        polyRemCoeff (fun i : Fin L.length ↦ L.reverse[i.1]'(by simp [i.2])) j x :=
      fun x ↦ remTbl_getD_rev L (n - 1) (by omega) x
    rcases hp m.1 (by simp) hm0 (by rwa [hi m]) with ⟨k, hk, hk0, hne⟩ | heq
    · have hk' : k < L.length := by simpa using hk
      refine Or.inl ⟨⟨k, hk'⟩, hk0, by rwa [← hi m, ← hj m, ← hi ⟨k, hk'⟩, ← hj ⟨k, hk'⟩]⟩
    · exact Or.inr (by rwa [← hi m, ← hj m, ← hi ⟨0, Fin.pos m⟩, ← hj ⟨0, Fin.pos m⟩])

private lemma polyRemCoeff_map {R S : Type*} [Ring R] [Ring S] (e : R ≃+* S)
    {d : ℕ} (t : Fin d → R) (k : ℕ) (l : Fin d) :
    polyRemCoeff (fun i ↦ e (t i)) k l = e (polyRemCoeff t k l) := by
  induction k generalizing l with
  | zero => rw [polyRemCoeff_zero, polyRemCoeff_zero]; split_ifs <;> simp
  | succ k ih =>
    rw [polyRemCoeff_succ, polyShiftStep_apply, polyRemCoeff_succ, polyShiftStep_apply]
    simp only [map_sub, map_mul]; congr 1
    · split_ifs
      · simp
      · exact ih ⟨l.1 - 1, by omega⟩
    · congr 1; exact ih ⟨d - 1, Nat.sub_lt (Fin.pos l) Nat.one_pos⟩

private lemma noBinomialDvdCheck_ringEquiv {R S : Type*} [Ring R] [Ring S]
    [DecidableEq R] [DecidableEq S] (e : R ≃+* S) (n : ℕ) {d : ℕ} (t : Fin d → R) :
    noBinomialDvdCheck n (fun i ↦ e (t i)) = noBinomialDvdCheck n t := by
  rw [noBinomialDvdCheck_def, noBinomialDvdCheck_def]; congr 1; ext k; split_ifs
  · rfl
  · congr 1; ext l; simp only [polyRemCoeff_map]; congr 1
    exact decide_eq_decide.mpr (not_congr (map_eq_zero_iff e.toRingHom e.injective))

private lemma noTrinomialDvdCheck_ringEquiv {R S : Type*} [Ring R] [Ring S]
    [DecidableEq R] [DecidableEq S] (e : R ≃+* S) (n : ℕ) {d : ℕ} (t : Fin d → R) :
    noTrinomialDvdCheck n (fun i ↦ e (t i)) = noTrinomialDvdCheck n t := by
  rw [noTrinomialDvdCheck_def, noTrinomialDvdCheck_def,
    noTrinomialRangeCheck_def, noTrinomialRangeCheck_def]
  congr 1; ext δ; dsimp only; split_ifs
  · rfl
  · congr 1; ext ε; rw [noTrinomialPairAt_def, noTrinomialPairAt_def]; dsimp only
    have hne : ∀ m, (e (polyRemCoeff t (1 + δ) m) != 0) = (polyRemCoeff t (1 + δ) m != 0) :=
      fun m ↦ decide_eq_decide.mpr (not_congr (map_eq_zero_iff e.toRingHom e.injective))
    simp only [polyRemCoeff_map, hne]; congr 1; ext m; congr 1
    · congr 1; ext k; simp only [← map_mul]; congr 1
      exact decide_eq_decide.mpr (not_congr e.injective.eq_iff)
    · simp only [← map_mul]; exact decide_eq_decide.mpr e.injective.eq_iff

private lemma noBin_cast {R : Type*} [Ring R] [DecidableEq R] {n d₁ d₂ : ℕ} (h : d₁ = d₂)
    (u : Fin d₂ → R) : noBinomialDvdCheck n (u ∘ Fin.cast h) = noBinomialDvdCheck n u := by
  subst h; rfl

private lemma noTri_cast {R : Type*} [Ring R] [DecidableEq R] {n d₁ d₂ : ℕ} (h : d₁ = d₂)
    (u : Fin d₂ → R) : noTrinomialDvdCheck n (u ∘ Fin.cast h) = noTrinomialDvdCheck n u := by
  subst h; rfl

private lemma polyFromDesc_map {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S)
    (L : List R) : (polyFromDesc L).map f = polyFromDesc (L.map f) := by
  have hf : ∀ (acc : R[X]) (M : List R),
      (M.foldl (fun p c ↦ p * X + C c) acc).map f =
        (M.map f).foldl (fun p c ↦ p * X + C c) (acc.map f) := fun acc M ↦ by
    induction M generalizing acc with | nil => simp | cons a M ih => simp [ih]
  rw [polyFromDesc_def, polyFromDesc_def, hf, Polynomial.map_zero]

/-! ### Private Table 1 parameter, cyclicity, and distance helpers -/

private lemma matrix_table1_ok {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) (h8 : (8 : F) ≠ 0) :
    let M : Matrix (Fin 2) (Fin 2) F := Matrix.of ![![-2, 2], ![2, 2]]
    IsUnit M ∧ M * Mᵀ = (8 : F) • (1 : Matrix (Fin 2) (Fin 2) F) ∧
      M 0 0 ≠ 0 ∧ M 0 1 ≠ 0 ∧ M 1 0 ≠ 0 ∧ M 1 1 ≠ 0 := by
  intro M
  have hMMT : M * Mᵀ = (8 : F) • (1 : Matrix (Fin 2) (Fin 2) F) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [M, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  exact ⟨isUnit_of_mul_transpose_eq_smul h8 hMMT, hMMT, neg_ne_zero.mpr h2, h2, h2, h2⟩

private lemma crtPair_mem_and_ne_zero {F : Type*} [Field F] {n : ℕ}
    (α : Fin 2 → F) (hα : Function.Injective α) (hroots : ∀ i : Fin 2, α i ^ 2 = 1)
    {M : Matrix (Fin 2) (Fin 2) F} (hM : IsUnit M) (C₀ C₁ : TauCeti.LinearCode F (Fin n))
    (s₀ s₁ : Fin n → F) (hs₀ : s₀ ∈ C₀) (hs₁ : s₁ ∈ C₁) (hne : s₀ ≠ 0 ∨ s₁ ≠ 0) :
    let v : Fin n → RingR F 2 := fun j ↦ algebraMap F (RingR F 2) (s₀ j) * crtIdempotent α 0 +
      algebraMap F (RingR F 2) (s₁ j) * crtIdempotent α 1
    v ∈ directSumRingCode α hα hroots ![C₀, C₁] ∧ grayMap α hα hroots M n v ≠ 0 := by
  intro v
  refine ⟨(mem_directSumRingCode_iff_exists _ _ _ _ _).mpr ⟨![s₀, s₁],
    fun i ↦ by fin_cases i <;> assumption, funext fun j ↦ by simp [v, Fin.sum_univ_two]⟩,
    fun h0 ↦ ?_⟩
  have hv0 : v = 0 := (grayMap_bijective α hα hroots hM n).injective (h0.trans (map_zero _).symm)
  rcases hne with h | h <;> apply h <;> ext j
  · simpa [v] using congrArg (fun r ↦ ringRCrtEquiv α hα hroots r 0) (congrFun hv0 j)
  · simpa [v] using congrArg (fun r ↦ ringRCrtEquiv α hα hroots r 1) (congrFun hv0 j)

private lemma hammingNorm_polyToCodeword_X_add_C {F : Type*} [Field F] [DecidableEq F]
    {n : ℕ} (hn : 2 ≤ n) {a : F} (ha : a ≠ 0) :
    TauCeti.polyToCodeword n (X + C a) ∈ cyclicCodeOfGenPoly n (X + C a) ∧
      TauCeti.polyToCodeword n (X + C a) ≠ 0 ∧
      hammingNorm (TauCeti.polyToCodeword n (X + C a)) = 2 := by
  set s := TauCeti.polyToCodeword n (X + C a)
  have hdeg : (X + C a : F[X]).degree < (n : WithBot ℕ) := by
    rw [degree_eq_natDegree (X_add_C_ne_zero a), natDegree_X_add_C a]; exact Nat.cast_lt.mpr hn
  have hfilt : (Finset.univ.filter fun j : Fin n ↦ s j ≠ 0) =
      ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin n)) := by
    ext j; simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, s,
      TauCeti.polyToCodeword_apply, Fin.ext_iff]
    by_cases hj0 : (j : ℕ) = 0; · simp [hj0, ha]
    · by_cases hj1 : (j : ℕ) = 1 <;> simp [coeff_X, coeff_C, hj0, hj1, Ne.symm]
  exact ⟨TauCeti.polyToCodeword_mem_cyclicCodeOfGenPoly_of_degree_lt hdeg dvd_rfl,
    fun h ↦ one_ne_zero ((by simp [s, TauCeti.polyToCodeword_apply] : s ⟨1, by omega⟩ = 1) ▸
      congrFun h ⟨1, by omega⟩), by
      change (Finset.univ.filter fun j : Fin n ↦ s j ≠ 0).card = 2
      rw [hfilt, Finset.card_pair (fun h ↦ by simp [Fin.ext_iff] at h)]⟩

private lemma dvd_X_pow_sub_one_of_root {F : Type*} [Field F] (n : ℕ) (a : F)
    (hroot : (-a) ^ n = 1) : (X + C a : F[X]) ∣ X ^ n - 1 := by
  rw [show (X + C a : F[X]) = X - C (-a) by rw [map_neg, sub_neg_eq_add],
    dvd_iff_isRoot, IsRoot.def, eval_sub, eval_pow, eval_X, eval_one, hroot, sub_self]

private lemma zmod3_poly_mul_eq {a b c k : (ZMod 3)[X]} (h : a - b * c = 3 * k) : a = b * c := by
  have h3 : (3 : (ZMod 3)[X]) = 0 := by
    rw [← map_ofNat C 3, (by decide : (3 : ZMod 3) = 0), map_zero]
  rw [h3, zero_mul] at h; exact sub_eq_zero.mp h

private lemma degree_polyFromDesc_lt {R : Type*} [Semiring R] (L : List R) (_hL : 0 < L.length) :
    (polyFromDesc L).degree < (L.length : WithBot ℕ) :=
  (Polynomial.degree_lt_iff_coeff_zero (polyFromDesc L) L.length).mpr fun m hm ↦ by
    rw [coeff_polyFromDesc, List.getElem?_eq_none (by simpa using hm)]; rfl

private noncomputable abbrev GrayDistE2 (F : Type*) [Field F] [DecidableEq F]
    (h2 : (2 : F) ≠ 0) (n : ℕ) (g₁ g₂ : F[X]) : ℕ :=
  (grayImage (twoRoots F) (twoRoots_injective h2) (twoRoots_pow_two F)
    (Matrix.of ![![-2, 2], ![2, 2]]) (directSumRingCode (twoRoots F) (twoRoots_injective h2)
      (twoRoots_pow_two F) ![cyclicCodeOfGenPoly n g₁, cyclicCodeOfGenPoly n g₂]) :
    Set (Fin (2 * n) → F)).hammingMinDist

private abbrev Table1Tail (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (h2 : (2 : F) ≠ 0) (n N k d : ℕ) (g₁ g₂ : F[X]) : Prop :=
  let α := twoRoots F; have hα := twoRoots_injective h2; have hroots := twoRoots_pow_two F
  let M : Matrix (Fin 2) (Fin 2) F := Matrix.of ![![-2, 2], ![2, 2]]
  let code := directSumRingCode α hα hroots ![cyclicCodeOfGenPoly n g₁, cyclicCodeOfGenPoly n g₂]
  2 ≤ 2 ∧ 2 ∣ Fintype.card F - 1 ∧ 1 ≤ n ∧ IsUnit M ∧ M * Mᵀ = (8 : F) • 1 ∧ (8 : F) ≠ 0 ∧
    (∃ c : F, c ≠ 0 ∧ (8 : F) ^ 2 = c ^ 2) ∧ 2 * n = N ∧ g₁ ∣ X ^ n - 1 ∧ g₂ ∣ X ^ n - 1 ∧
    IsCyclicCode code ∧ Module.finrank F (grayImage α hα hroots M code) = k ∧
    (grayImage α hα hroots M code : Set (Fin (2 * n) → F)).hammingMinDist = d

private lemma table1_field_mk {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hdiv : 2 ∣ Fintype.card F - 1) (h2 : (2 : F) ≠ 0) (h8 : (8 : F) ≠ 0)
    (hc8 : ∃ c : F, c ≠ 0 ∧ (8 : F) ^ 2 = c ^ 2) {n N k d : ℕ} [NeZero n] (hN : 2 * n = N)
    (g₁ g₂ : F[X]) (hd1 : g₁ ∣ X ^ n - 1) (hd2 : g₂ ∣ X ^ n - 1)
    (hk : (n - g₁.natDegree) + (n - g₂.natDegree) = k)
    (hdist : GrayDistE2 F h2 n g₁ g₂ = d) : Table1Tail F h2 n N k d g₁ g₂ := by
  obtain ⟨hunit, hMMT, -, -, -, -⟩ := matrix_table1_ok h2 h8
  have hcyc : IsCyclicCode (directSumRingCode (twoRoots F) (twoRoots_injective h2)
      (twoRoots_pow_two F) ![cyclicCodeOfGenPoly n g₁, cyclicCodeOfGenPoly n g₂]) := by
    rw [show ![cyclicCodeOfGenPoly n g₁, cyclicCodeOfGenPoly n g₂] =
        (fun i : Fin 2 ↦ cyclicCodeOfGenPoly n (![g₁, g₂] i)) from
      funext fun i ↦ by fin_cases i <;> rfl]
    exact isCyclicCode_directSum_cyclic _ _ _ ![g₁, g₂] fun i ↦ by fin_cases i <;> assumption
  have hdim := finrank_grayImage_directSum_cyclic_e2 (twoRoots F) (twoRoots_injective h2)
    (twoRoots_pow_two F) hunit hd1 hd2
  exact ⟨le_rfl, hdiv, NeZero.pos n, hunit, hMMT, h8, hc8, hN, hd1, hd2, hcyc, hdim ▸ hk, hdist⟩

private lemma hammingMinDist_d4_pair {F : Type*} [Field F] [DecidableEq F]
    (h2 : (2 : F) ≠ 0) (h8 : (8 : F) ≠ 0) {n : ℕ} (hn2 : 2 ≤ n)
    (g₁ g₂ : F[X]) (a : F) (ha : a ≠ 0)
    (hside : g₁ = polyFromDesc [1, a] ∨ g₂ = polyFromDesc [1, a])
    (hcomp :
      ((∀ v ∈ cyclicCodeOfGenPoly n g₁, v ≠ 0 → 4 ≤ hammingNorm v) ∧
        (∀ v ∈ cyclicCodeOfGenPoly n g₂, v ≠ 0 → 2 ≤ hammingNorm v)) ∨
      ((∀ v ∈ cyclicCodeOfGenPoly n g₁, v ≠ 0 → 2 ≤ hammingNorm v) ∧
        (∀ v ∈ cyclicCodeOfGenPoly n g₂, v ≠ 0 → 4 ≤ hammingNorm v))) :
    GrayDistE2 F h2 n g₁ g₂ = 4 := by
  obtain ⟨hunit, -, h00, h01, h10, h11⟩ := matrix_table1_ok h2 h8
  obtain ⟨hmem, hne0, hnorm⟩ := hammingNorm_polyToCodeword_X_add_C (n := n) hn2 ha
  set s := TauCeti.polyToCodeword n (X + C a)
  have hmem' : s ∈ cyclicCodeOfGenPoly n (polyFromDesc [1, a]) := by simpa using hmem
  have hpair : grayImage (twoRoots F) (twoRoots_injective h2) (twoRoots_pow_two F)
      (Matrix.of ![![-2, 2], ![2, 2]]) (directSumRingCode (twoRoots F) (twoRoots_injective h2)
        (twoRoots_pow_two F) ![cyclicCodeOfGenPoly n g₁, cyclicCodeOfGenPoly n g₂]) ≠ ⊥ ∧
      GrayDistE2 F h2 n g₁ g₂ ≤ 4 := by
    rcases hside with rfl | rfl
    · obtain ⟨hv, hgv⟩ := crtPair_mem_and_ne_zero _ _ _ hunit _ _ s 0
        hmem' (Submodule.zero_mem _) (Or.inl hne0)
      exact hammingMinDist_le_of_mem_ne_zero ((mem_grayImage _ _ _ _ _ _).mpr ⟨_, hv, rfl⟩) hgv
        (by rw [(hammingNorm_grayMap_e2_bounds _ _ _ hunit h00 h01 h10 h11 s 0).2.2.2 rfl, hnorm])
    · obtain ⟨hv, hgv⟩ := crtPair_mem_and_ne_zero _ _ _ hunit _ _ 0 s
        (Submodule.zero_mem _) hmem' (Or.inr hne0)
      exact hammingMinDist_le_of_mem_ne_zero ((mem_grayImage _ _ _ _ _ _).mpr ⟨_, hv, rfl⟩) hgv
        (by rw [(hammingNorm_grayMap_e2_bounds _ _ _ hunit h00 h01 h10 h11 0 s).2.2.1 rfl, hnorm])
  exact Nat.le_antisymm hpair.2 (four_le_hammingMinDist_grayImage_e2_of_comp _ _ _ hunit
    h00 h01 h10 h11 hpair.1 hcomp)

private lemma two_le_of_pair {F : Type*} [Field F] [DecidableEq F] {n : ℕ} (a : F) (ha : a ≠ 0) :
    ∀ v ∈ cyclicCodeOfGenPoly n (polyFromDesc [1, a]), v ≠ 0 → 2 ≤ hammingNorm v :=
  fun _ hv hv0 ↦ two_le_hammingNorm_of_mem_cyclicCodeOfGenPoly
    (by rw [natDegree_polyFromDesc_cons one_ne_zero]; simp)
    (by rw [coeff_polyFromDesc]; exact ha) hv hv0

private lemma zmod_facts {q : ℕ} [NeZero q] (hq : q = 3 ∨ q = 7) :
    q ≠ 2 ∧ 2 ∣ Fintype.card (ZMod q) - 1 ∧ (2 : ZMod q) ≠ 0 ∧ (8 : ZMod q) ≠ 0 ∧
      (∃ c : ZMod q, c ≠ 0 ∧ (8 : ZMod q) ^ 2 = c ^ 2) := by
  rw [ZMod.card]; rcases hq with rfl | rfl <;>
    exact ⟨by decide, by decide, by decide, by decide, 1, by decide, by decide⟩

private lemma table1_zmod_mk {q n N k d : ℕ} [Fact (Nat.Prime q)] [NeZero n]
    (hq : q = 3 ∨ q = 7) (h2q : (2 : ZMod q) ≠ 0) (hN : 2 * n = N) (L₁ L₂ : List (ZMod q))
    (hd1 : polyFromDesc ((1 : ZMod q) :: L₁) ∣ X ^ n - 1)
    (hd2 : polyFromDesc ((1 : ZMod q) :: L₂) ∣ X ^ n - 1)
    (hk : (n - L₁.length) + (n - L₂.length) = k)
    (hdist : GrayDistE2 (ZMod q) h2q n
      (polyFromDesc ((1 : ZMod q) :: L₁)) (polyFromDesc ((1 : ZMod q) :: L₂)) = d) :
    Nat.Prime q ∧ q ≠ 2 ∧ Table1Tail (ZMod q) h2q n N k d
      (polyFromDesc ((1 : ZMod q) :: L₁)) (polyFromDesc ((1 : ZMod q) :: L₂)) := by
  rcases zmod_facts hq with ⟨hq2, hdiv, -, h8, hc8⟩
  exact ⟨Fact.out, hq2, table1_field_mk hdiv h2q h8 hc8 hN _ _ hd1 hd2 (by
    rwa [natDegree_polyFromDesc_cons one_ne_zero L₁,
      natDegree_polyFromDesc_cons one_ne_zero L₂]) hdist⟩

private lemma four_le_of_tbl_zmod {q : ℕ} [Fact (Nat.Prime q)] {n : ℕ} (L : List (ZMod q))
    [NeZero L.length] (hc0 : (L.reverse[0]?).getD 0 ≠ 0) (hbin : noBinTbl n L.reverse = true)
    (htri : noTriTblF (fun x k ↦ k x) n L.reverse = true) :
    ∀ v ∈ cyclicCodeOfGenPoly n (polyFromDesc ((1 : ZMod q) :: L)),
      v ≠ 0 → 4 ≤ hammingNorm v := fun _ hv hv0 ↦
  four_le_hammingNorm_of_dvd (monic_polyFromDesc_cons_one L)
    (natDegree_polyFromDesc_cons one_ne_zero L)
    (by rwa [coeff_polyFromDesc, List.reverse_cons,
      List.getElem?_append_left (by simp [NeZero.pos L.length])])
    _ (coeff_polyFromDesc_cons_one L)
    (noBinomialDvdCheck_of_tbl n L hbin) (noTrinomialDvdCheck_of_tbl n L htri) hv hv0

private lemma table1_zmod_d4_comp0 {q : ℕ} (n N k : ℕ) [Fact (Nat.Prime q)] [NeZero n]
    (hq : q = 3 ∨ q = 7) (L : List (ZMod q)) [NeZero L.length] (a : ZMod q)
    (hn2 : 2 ≤ n := by omega) (hN : 2 * n = N := by rfl) (ha : a ≠ 0 := by decide)
    (hd2 : (-a) ^ n = 1 := by decide) (hc0 : (L.reverse[0]?).getD 0 ≠ 0 := by decide)
    (hd1 : dvdTbl n L.reverse = true := by decide)
    (hbin : noBinTbl n L.reverse = true := by decide)
    (htri : noTriTblF (fun x k ↦ k x) n L.reverse = true := by decide)
    (hk : (n - L.length) + (n - 1) = k := by rfl) :
    Nat.Prime q ∧ q ≠ 2 ∧ Table1Tail (ZMod q) (zmod_facts hq).2.2.1 n N k 4
      (polyFromDesc ((1 : ZMod q) :: L)) (polyFromDesc [1, a]) :=
  table1_zmod_mk hq (zmod_facts hq).2.2.1 hN L [a] (dvd_X_pow_sub_one_of_tbl n L hd1)
    ((by simp : polyFromDesc ([1, a] : List (ZMod q)) = X + C a) ▸
      dvd_X_pow_sub_one_of_root n a hd2) hk
    (hammingMinDist_d4_pair (zmod_facts hq).2.2.1 (zmod_facts hq).2.2.2.1 hn2 _ _ a ha
      (Or.inr rfl) (Or.inl ⟨four_le_of_tbl_zmod L hc0 hbin htri, two_le_of_pair a ha⟩))

private lemma table1_zmod_d4_comp1 {q : ℕ} (n N k : ℕ) [Fact (Nat.Prime q)] [NeZero n]
    (hq : q = 3 ∨ q = 7) (a : ZMod q) (L : List (ZMod q)) [NeZero L.length]
    (hn2 : 2 ≤ n := by omega) (hN : 2 * n = N := by rfl) (ha : a ≠ 0 := by decide)
    (hd1 : (-a) ^ n = 1 := by decide) (hc0 : (L.reverse[0]?).getD 0 ≠ 0 := by decide)
    (hd2 : dvdTbl n L.reverse = true := by decide)
    (hbin : noBinTbl n L.reverse = true := by decide)
    (htri : noTriTblF (fun x k ↦ k x) n L.reverse = true := by decide)
    (hk : (n - 1) + (n - L.length) = k := by rfl) :
    Nat.Prime q ∧ q ≠ 2 ∧ Table1Tail (ZMod q) (zmod_facts hq).2.2.1 n N k 4
      (polyFromDesc [1, a]) (polyFromDesc ((1 : ZMod q) :: L)) :=
  table1_zmod_mk hq (zmod_facts hq).2.2.1 hN [a] L
    ((by simp : polyFromDesc ([1, a] : List (ZMod q)) = X + C a) ▸
      dvd_X_pow_sub_one_of_root n a hd1) (dvd_X_pow_sub_one_of_tbl n L hd2) hk
    (hammingMinDist_d4_pair (zmod_facts hq).2.2.1 (zmod_facts hq).2.2.2.1 hn2 _ _ a ha
      (Or.inl rfl) (Or.inr ⟨two_le_of_pair a ha, four_le_of_tbl_zmod L hc0 hbin htri⟩))

private lemma three_le_of_tbl_zmod3 {n : ℕ} (L : List (ZMod 3)) [NeZero L.length]
    (hc0 : (L.reverse[0]?).getD 0 ≠ 0) (hbin : noBinTbl n L.reverse = true) :
    ∀ v ∈ cyclicCodeOfGenPoly n (polyFromDesc ((1 : ZMod 3) :: L)),
      v ≠ 0 → 3 ≤ hammingNorm v := fun _ hv hv0 ↦
  three_le_hammingNorm_of_dvd (monic_polyFromDesc_cons_one L)
    (natDegree_polyFromDesc_cons one_ne_zero L)
    (by rwa [coeff_polyFromDesc, List.reverse_cons,
      List.getElem?_append_left (by simp [NeZero.pos L.length])])
    _ (coeff_polyFromDesc_cons_one L) (noBinomialDvdCheck_of_tbl n L hbin) hv hv0

private lemma zmod3_X_add_two_dvd (n : ℕ) :
    polyFromDesc ([1, 2] : List (ZMod 3)) ∣ X ^ n - 1 :=
  (by simp : polyFromDesc ([1, 2] : List (ZMod 3)) = X + C 2) ▸
    dvd_X_pow_sub_one_of_root n 2 (by rw [show -(2 : ZMod 3) = 1 by decide, one_pow])

private lemma table1_zmod3_d3 (n N k : ℕ) [NeZero n] (L₁ L₂ : List (ZMod 3))
    (hd1 : polyFromDesc ((1 : ZMod 3) :: L₁) ∣ X ^ n - 1)
    (hd2 : polyFromDesc ((1 : ZMod 3) :: L₂) ∣ X ^ n - 1)
    (P₀ P₁ : List (ZMod 3)) (q₀ q₁ : (ZMod 3)[X])
    (hmul0 : polyFromDesc P₀ = polyFromDesc ((1 : ZMod 3) :: L₁) * q₀)
    (hmul1 : polyFromDesc P₁ = polyFromDesc ((1 : ZMod 3) :: L₂) * q₁)
    (hcomp :
      ((∀ v ∈ cyclicCodeOfGenPoly n (polyFromDesc ((1 : ZMod 3) :: L₁)),
          v ≠ 0 → 3 ≤ hammingNorm v) ∧
        (∀ v ∈ cyclicCodeOfGenPoly n (polyFromDesc ((1 : ZMod 3) :: L₂)),
          v ≠ 0 → 2 ≤ hammingNorm v)) ∨
      ((∀ v ∈ cyclicCodeOfGenPoly n (polyFromDesc ((1 : ZMod 3) :: L₁)),
          v ≠ 0 → 2 ≤ hammingNorm v) ∧
        (∀ v ∈ cyclicCodeOfGenPoly n (polyFromDesc ((1 : ZMod 3) :: L₂)),
          v ≠ 0 → 3 ≤ hammingNorm v)))
    (hN : 2 * n = N := by rfl) (hk : (n - L₁.length) + (n - L₂.length) = k := by rfl)
    (hp0 : 0 < P₀.length ∧ P₀.length ≤ n := by decide)
    (hp1 : 0 < P₁.length ∧ P₁.length ≤ n := by decide)
    (hne : (P₀.reverse[0]?).getD 0 ≠ 0 := by decide)
    (hwt : ∑ j : Fin n, hammingNorm (![(P₀.reverse[j.1]?).getD 0, (P₁.reverse[j.1]?).getD 0] ᵥ*
      (Matrix.of ![![-2, 2], ![2, 2]] : Matrix (Fin 2) (Fin 2) (ZMod 3))) ≤ 3 := by decide) :
    Nat.Prime 3 ∧ 3 ≠ 2 ∧ Table1Tail (ZMod 3) (by decide) n N k 3
      (polyFromDesc ((1 : ZMod 3) :: L₁)) (polyFromDesc ((1 : ZMod 3) :: L₂)) := by
  let v₀ : Fin n → ZMod 3 := fun j ↦ (P₀.reverse[j.1]?).getD 0
  let v₁ : Fin n → ZMod 3 := fun j ↦ (P₁.reverse[j.1]?).getD 0
  have hm0 : v₀ ∈ cyclicCodeOfGenPoly n (polyFromDesc ((1 : ZMod 3) :: L₁)) := by
    rw [show v₀ = TauCeti.polyToCodeword n (polyFromDesc P₀) from
      funext fun j ↦ by simp [v₀, TauCeti.polyToCodeword_apply]]
    exact TauCeti.polyToCodeword_mem_cyclicCodeOfGenPoly_of_degree_lt
      ((degree_polyFromDesc_lt P₀ hp0.1).trans_le (Nat.cast_le.mpr hp0.2)) ⟨q₀, hmul0⟩
  have hm1 : v₁ ∈ cyclicCodeOfGenPoly n (polyFromDesc ((1 : ZMod 3) :: L₂)) := by
    rw [show v₁ = TauCeti.polyToCodeword n (polyFromDesc P₁) from
      funext fun j ↦ by simp [v₁, TauCeti.polyToCodeword_apply]]
    exact TauCeti.polyToCodeword_mem_cyclicCodeOfGenPoly_of_degree_lt
      ((degree_polyFromDesc_lt P₁ hp1.1).trans_le (Nat.cast_le.mpr hp1.2)) ⟨q₁, hmul1⟩
  obtain ⟨hunit, -, h00, h01, h10, h11⟩ :=
    matrix_table1_ok (by decide : (2 : ZMod 3) ≠ 0) (by decide : (8 : ZMod 3) ≠ 0)
  let v : Fin n → RingR (ZMod 3) 2 := fun j ↦
    algebraMap (ZMod 3) (RingR (ZMod 3) 2) (v₀ j) * crtIdempotent (twoRoots (ZMod 3)) 0 +
      algebraMap (ZMod 3) (RingR (ZMod 3) 2) (v₁ j) * crtIdempotent (twoRoots (ZMod 3)) 1
  obtain ⟨hv, hgv⟩ := crtPair_mem_and_ne_zero (twoRoots (ZMod 3))
    (twoRoots_injective (by decide : (2 : ZMod 3) ≠ 0)) (twoRoots_pow_two (ZMod 3)) hunit
    _ _ v₀ v₁ hm0 hm1 (Or.inl fun h ↦ hne (congrFun h ⟨0, NeZero.pos n⟩))
  have hnorm_le : hammingNorm (grayMap (twoRoots (ZMod 3))
      (twoRoots_injective (by decide : (2 : ZMod 3) ≠ 0)) (twoRoots_pow_two (ZMod 3))
      (Matrix.of ![![-2, 2], ![2, 2]]) n v) ≤ 3 := by
    rw [hammingNorm_grayMap, grayWordWeight_def]
    refine le_trans (Finset.sum_le_sum fun j _ ↦ ?_) hwt
    rw [grayWeight_def, grayMapSingle_def, show ringRCrtEquiv (twoRoots (ZMod 3))
      (twoRoots_injective (by decide : (2 : ZMod 3) ≠ 0)) (twoRoots_pow_two (ZMod 3)) (v j) =
      ![v₀ j, v₁ j] from funext fun i ↦ by fin_cases i <;> simp [v]]
  obtain ⟨hne_bot, hle3⟩ := hammingMinDist_le_of_mem_ne_zero
    ((mem_grayImage _ _ _ _ _ _).mpr ⟨v, hv, rfl⟩) hgv hnorm_le
  exact table1_zmod_mk (Or.inl rfl) (by decide) hN L₁ L₂ hd1 hd2 hk (Nat.le_antisymm hle3
    (three_le_hammingMinDist_grayImage_e2_of_comp _ _ _ hunit h00 h01 h10 h11 hne_bot hcomp))

/-! ### Table 1, Rows 11–14 ($q = 7$, `main.tex:631-637`) -/

/-- **Table 1, Row 11 (`main.tex:631`)**: $q = 7$, $n = 8$, $g_1(x) = x^3 + 2x^2 + 5x + 6$,
$g_2(x) = x + 6$, cyclic Gray image $[16, 12, 4]$ over $\mathbb{F}_7$. -/
theorem table1_row11 :
    let α := twoRoots (ZMod 7); have hα := twoRoots_injective (by decide : (2 : ZMod 7) ≠ 0)
    have hroots := twoRoots_pow_two (ZMod 7)
    let M : Matrix (Fin 2) (Fin 2) (ZMod 7) := Matrix.of ![![-2, 2], ![2, 2]]
    let g₁ : (ZMod 7)[X] := polyFromDesc [1, 2, 5, 6]; let g₂ := polyFromDesc [1, 6]
    let code := directSumRingCode α hα hroots
      ![cyclicCodeOfGenPoly 8 g₁, cyclicCodeOfGenPoly 8 g₂]
    Nat.Prime 7 ∧ 7 ≠ 2 ∧ 2 ≤ 2 ∧ 2 ∣ Fintype.card (ZMod 7) - 1 ∧ 1 ≤ 8 ∧ IsUnit M ∧
      M * Mᵀ = (8 : ZMod 7) • 1 ∧ (8 : ZMod 7) ≠ 0 ∧ (∃ c : ZMod 7, c ≠ 0 ∧ 8 ^ 2 = c ^ 2) ∧
      2 * 8 = 16 ∧ g₁ ∣ X ^ 8 - 1 ∧ g₂ ∣ X ^ 8 - 1 ∧ IsCyclicCode code ∧
      Module.finrank (ZMod 7) (grayImage α hα hroots M code) = 12 ∧
      (grayImage α hα hroots M code : Set (Fin (2 * 8) → ZMod 7)).hammingMinDist = 4 :=
  table1_zmod_d4_comp0 8 16 12 (Or.inr rfl) [2, 5, 6] 6

/-- **Table 1, Row 12 (`main.tex:633`)**: $q = 7$, $n = 12$, $g_1(x) = x + 6$,
$g_2(x) = x^4 + 5x^3 + 5x + 6$, cyclic Gray image $[24, 19, 4]$ over $\mathbb{F}_7$. -/
theorem table1_row12 :
    let α := twoRoots (ZMod 7); have hα := twoRoots_injective (by decide : (2 : ZMod 7) ≠ 0)
    have hroots := twoRoots_pow_two (ZMod 7)
    let M : Matrix (Fin 2) (Fin 2) (ZMod 7) := Matrix.of ![![-2, 2], ![2, 2]]
    let g₁ : (ZMod 7)[X] := polyFromDesc [1, 6]; let g₂ := polyFromDesc [1, 5, 0, 5, 6]
    let code := directSumRingCode α hα hroots
      ![cyclicCodeOfGenPoly 12 g₁, cyclicCodeOfGenPoly 12 g₂]
    Nat.Prime 7 ∧ 7 ≠ 2 ∧ 2 ≤ 2 ∧ 2 ∣ Fintype.card (ZMod 7) - 1 ∧ 1 ≤ 12 ∧ IsUnit M ∧
      M * Mᵀ = (8 : ZMod 7) • 1 ∧ (8 : ZMod 7) ≠ 0 ∧ (∃ c : ZMod 7, c ≠ 0 ∧ 8 ^ 2 = c ^ 2) ∧
      2 * 12 = 24 ∧ g₁ ∣ X ^ 12 - 1 ∧ g₂ ∣ X ^ 12 - 1 ∧ IsCyclicCode code ∧
      Module.finrank (ZMod 7) (grayImage α hα hroots M code) = 19 ∧
      (grayImage α hα hroots M code : Set (Fin (2 * 12) → ZMod 7)).hammingMinDist = 4 :=
  table1_zmod_d4_comp1 12 24 19 (Or.inr rfl) 6 [5, 0, 5, 6]

/-- **Table 1, Row 13 (`main.tex:635`, repaired dimension)**: $q = 7$, $n = 14$,
$g_1(x) = x^4 + 5x^3 + 2x + 6$, $g_2(x) = x + 6$, cyclic Gray image $[28, 23, 4]$ over
$\mathbb{F}_7$ (source prints $[28, 24, 4]$). -/
theorem table1_row13 :
    let α := twoRoots (ZMod 7); have hα := twoRoots_injective (by decide : (2 : ZMod 7) ≠ 0)
    have hroots := twoRoots_pow_two (ZMod 7)
    let M : Matrix (Fin 2) (Fin 2) (ZMod 7) := Matrix.of ![![-2, 2], ![2, 2]]
    let g₁ : (ZMod 7)[X] := polyFromDesc [1, 5, 0, 2, 6]; let g₂ := polyFromDesc [1, 6]
    let code := directSumRingCode α hα hroots
      ![cyclicCodeOfGenPoly 14 g₁, cyclicCodeOfGenPoly 14 g₂]
    Nat.Prime 7 ∧ 7 ≠ 2 ∧ 2 ≤ 2 ∧ 2 ∣ Fintype.card (ZMod 7) - 1 ∧ 1 ≤ 14 ∧ IsUnit M ∧
      M * Mᵀ = (8 : ZMod 7) • 1 ∧ (8 : ZMod 7) ≠ 0 ∧ (∃ c : ZMod 7, c ≠ 0 ∧ 8 ^ 2 = c ^ 2) ∧
      2 * 14 = 28 ∧ g₁ ∣ X ^ 14 - 1 ∧ g₂ ∣ X ^ 14 - 1 ∧ IsCyclicCode code ∧
      Module.finrank (ZMod 7) (grayImage α hα hroots M code) = 23 ∧
      (grayImage α hα hroots M code : Set (Fin (2 * 14) → ZMod 7)).hammingMinDist = 4 :=
  table1_zmod_d4_comp0 14 28 23 (Or.inr rfl) [5, 0, 2, 6] 6

/-- **Table 1, Row 14 (`main.tex:637`, repaired length $n = 16$)**: $q = 7$, $n = 16$,
$g_1(x) = x + 6$, $g_2(x) = x^4 + 3x^3 + 5x^2 + 4x + 1$, cyclic Gray image $[32, 27, 4]$ over
$\mathbb{F}_7$ (source prints $n = 14$). -/
theorem table1_row14 :
    let α := twoRoots (ZMod 7); have hα := twoRoots_injective (by decide : (2 : ZMod 7) ≠ 0)
    have hroots := twoRoots_pow_two (ZMod 7)
    let M : Matrix (Fin 2) (Fin 2) (ZMod 7) := Matrix.of ![![-2, 2], ![2, 2]]
    let g₁ : (ZMod 7)[X] := polyFromDesc [1, 6]; let g₂ := polyFromDesc [1, 3, 5, 4, 1]
    let code := directSumRingCode α hα hroots
      ![cyclicCodeOfGenPoly 16 g₁, cyclicCodeOfGenPoly 16 g₂]
    Nat.Prime 7 ∧ 7 ≠ 2 ∧ 2 ≤ 2 ∧ 2 ∣ Fintype.card (ZMod 7) - 1 ∧ 1 ≤ 16 ∧ IsUnit M ∧
      M * Mᵀ = (8 : ZMod 7) • 1 ∧ (8 : ZMod 7) ≠ 0 ∧ (∃ c : ZMod 7, c ≠ 0 ∧ 8 ^ 2 = c ^ 2) ∧
      2 * 16 = 32 ∧ g₁ ∣ X ^ 16 - 1 ∧ g₂ ∣ X ^ 16 - 1 ∧ IsCyclicCode code ∧
      Module.finrank (ZMod 7) (grayImage α hα hroots M code) = 27 ∧
      (grayImage α hα hroots M code : Set (Fin (2 * 16) → ZMod 7)).hammingMinDist = 4 :=
  table1_zmod_d4_comp1 16 32 27 (Or.inr rfl) 6 [3, 5, 4, 1]

/-! ### Table 1, Rows 15–20 ($q = 3$, `main.tex:639-650`) -/

/-- **Table 1, Row 15 (`main.tex:639`)**: $q = 3$, $n = 3$, $g_1(x) = x^2 + x + 1$,
$g_2(x) = x + 2$, cyclic Gray image $[6, 3, 3]$ over $\mathbb{F}_3$. -/
theorem table1_row15 :
    let α := twoRoots (ZMod 3); have hα := twoRoots_injective (by decide : (2 : ZMod 3) ≠ 0)
    have hroots := twoRoots_pow_two (ZMod 3)
    let M : Matrix (Fin 2) (Fin 2) (ZMod 3) := Matrix.of ![![-2, 2], ![2, 2]]
    let g₁ : (ZMod 3)[X] := polyFromDesc [1, 1, 1]; let g₂ := polyFromDesc [1, 2]
    let code := directSumRingCode α hα hroots
      ![cyclicCodeOfGenPoly 3 g₁, cyclicCodeOfGenPoly 3 g₂]
    Nat.Prime 3 ∧ 3 ≠ 2 ∧ 2 ≤ 2 ∧ 2 ∣ Fintype.card (ZMod 3) - 1 ∧ 1 ≤ 3 ∧ IsUnit M ∧
      M * Mᵀ = (8 : ZMod 3) • 1 ∧ (8 : ZMod 3) ≠ 0 ∧ (∃ c : ZMod 3, c ≠ 0 ∧ 8 ^ 2 = c ^ 2) ∧
      2 * 3 = 6 ∧ g₁ ∣ X ^ 3 - 1 ∧ g₂ ∣ X ^ 3 - 1 ∧ IsCyclicCode code ∧
      Module.finrank (ZMod 3) (grayImage α hα hroots M code) = 3 ∧
      (grayImage α hα hroots M code : Set (Fin (2 * 3) → ZMod 3)).hammingMinDist = 3 :=
  table1_zmod3_d3 3 6 3 [1, 1] [2] (dvd_X_pow_sub_one_of_tbl 3 [1, 1] (by decide))
    (zmod3_X_add_two_dvd 3) [1, 1, 1] [2, 2, 2] 1 (polyFromDesc [2, 1]) (mul_one _).symm
    (zmod3_poly_mul_eq (k := -X) (by
      simp only [polyFromDesc_triple, polyFromDesc_pair, map_ofNat, map_one]; ring))
    (Or.inl ⟨three_le_of_tbl_zmod3 [1, 1] (by decide) (by decide), two_le_of_pair 2 (by decide)⟩)

/-- **Table 1, Row 16 (`main.tex:642`)**: $q = 3$, $n = 6$, $g_1(x) = x^3 + 2x^2 + 2x + 1$,
$g_2(x) = x + 2$, cyclic Gray image $[12, 8, 3]$ over $\mathbb{F}_3$. -/
theorem table1_row16 :
    let α := twoRoots (ZMod 3); have hα := twoRoots_injective (by decide : (2 : ZMod 3) ≠ 0)
    have hroots := twoRoots_pow_two (ZMod 3)
    let M : Matrix (Fin 2) (Fin 2) (ZMod 3) := Matrix.of ![![-2, 2], ![2, 2]]
    let g₁ : (ZMod 3)[X] := polyFromDesc [1, 2, 2, 1]; let g₂ := polyFromDesc [1, 2]
    let code := directSumRingCode α hα hroots
      ![cyclicCodeOfGenPoly 6 g₁, cyclicCodeOfGenPoly 6 g₂]
    Nat.Prime 3 ∧ 3 ≠ 2 ∧ 2 ≤ 2 ∧ 2 ∣ Fintype.card (ZMod 3) - 1 ∧ 1 ≤ 6 ∧ IsUnit M ∧
      M * Mᵀ = (8 : ZMod 3) • 1 ∧ (8 : ZMod 3) ≠ 0 ∧ (∃ c : ZMod 3, c ≠ 0 ∧ 8 ^ 2 = c ^ 2) ∧
      2 * 6 = 12 ∧ g₁ ∣ X ^ 6 - 1 ∧ g₂ ∣ X ^ 6 - 1 ∧ IsCyclicCode code ∧
      Module.finrank (ZMod 3) (grayImage α hα hroots M code) = 8 ∧
      (grayImage α hα hroots M code : Set (Fin (2 * 6) → ZMod 3)).hammingMinDist = 3 :=
  table1_zmod3_d3 6 12 8 [2, 2, 1] [2] (dvd_X_pow_sub_one_of_tbl 6 [2, 2, 1] (by decide))
    (zmod3_X_add_two_dvd 6) [1, 0, 1, 0, 1] [1, 0, 1, 0, 1] (X + 1) ((X + 1) * (X ^ 2 + 2))
    (zmod3_poly_mul_eq (k := -X ^ 3 - X ^ 2 - X) (by
      simp only [polyFromDesc_quint, polyFromDesc_quad, map_ofNat, map_one, map_zero]; ring))
    (zmod3_poly_mul_eq (k := -X ^ 3 - X ^ 2 - 2 * X - 1) (by
      simp only [polyFromDesc_quint, polyFromDesc_pair, map_ofNat, map_one, map_zero]; ring))
    (Or.inl ⟨three_le_of_tbl_zmod3 [2, 2, 1] (by decide) (by decide),
      two_le_of_pair 2 (by decide)⟩)

/-- **Table 1, Row 17 (`main.tex:644`)**: $q = 3$, $n = 6$, $g_1(x) = x^4 + x^3 + 2x + 2$,
$g_2(x) = x + 2$, cyclic Gray image $[12, 7, 4]$ over $\mathbb{F}_3$. -/
theorem table1_row17 :
    let α := twoRoots (ZMod 3); have hα := twoRoots_injective (by decide : (2 : ZMod 3) ≠ 0)
    have hroots := twoRoots_pow_two (ZMod 3)
    let M : Matrix (Fin 2) (Fin 2) (ZMod 3) := Matrix.of ![![-2, 2], ![2, 2]]
    let g₁ : (ZMod 3)[X] := polyFromDesc [1, 1, 0, 2, 2]; let g₂ := polyFromDesc [1, 2]
    let code := directSumRingCode α hα hroots
      ![cyclicCodeOfGenPoly 6 g₁, cyclicCodeOfGenPoly 6 g₂]
    Nat.Prime 3 ∧ 3 ≠ 2 ∧ 2 ≤ 2 ∧ 2 ∣ Fintype.card (ZMod 3) - 1 ∧ 1 ≤ 6 ∧ IsUnit M ∧
      M * Mᵀ = (8 : ZMod 3) • 1 ∧ (8 : ZMod 3) ≠ 0 ∧ (∃ c : ZMod 3, c ≠ 0 ∧ 8 ^ 2 = c ^ 2) ∧
      2 * 6 = 12 ∧ g₁ ∣ X ^ 6 - 1 ∧ g₂ ∣ X ^ 6 - 1 ∧ IsCyclicCode code ∧
      Module.finrank (ZMod 3) (grayImage α hα hroots M code) = 7 ∧
      (grayImage α hα hroots M code : Set (Fin (2 * 6) → ZMod 3)).hammingMinDist = 4 :=
  table1_zmod_d4_comp0 6 12 7 (Or.inl rfl) [1, 0, 2, 2] 2

/-- **Table 1, Row 18 (`main.tex:646`)**: $q = 3$, $n = 8$, $g_1(x) = x + 2$,
$g_2(x) = x^4 + x^3 + x + 2$, cyclic Gray image $[16, 11, 4]$ over $\mathbb{F}_3$. -/
theorem table1_row18 :
    let α := twoRoots (ZMod 3); have hα := twoRoots_injective (by decide : (2 : ZMod 3) ≠ 0)
    have hroots := twoRoots_pow_two (ZMod 3)
    let M : Matrix (Fin 2) (Fin 2) (ZMod 3) := Matrix.of ![![-2, 2], ![2, 2]]
    let g₁ : (ZMod 3)[X] := polyFromDesc [1, 2]; let g₂ := polyFromDesc [1, 1, 0, 1, 2]
    let code := directSumRingCode α hα hroots
      ![cyclicCodeOfGenPoly 8 g₁, cyclicCodeOfGenPoly 8 g₂]
    Nat.Prime 3 ∧ 3 ≠ 2 ∧ 2 ≤ 2 ∧ 2 ∣ Fintype.card (ZMod 3) - 1 ∧ 1 ≤ 8 ∧ IsUnit M ∧
      M * Mᵀ = (8 : ZMod 3) • 1 ∧ (8 : ZMod 3) ≠ 0 ∧ (∃ c : ZMod 3, c ≠ 0 ∧ 8 ^ 2 = c ^ 2) ∧
      2 * 8 = 16 ∧ g₁ ∣ X ^ 8 - 1 ∧ g₂ ∣ X ^ 8 - 1 ∧ IsCyclicCode code ∧
      Module.finrank (ZMod 3) (grayImage α hα hroots M code) = 11 ∧
      (grayImage α hα hroots M code : Set (Fin (2 * 8) → ZMod 3)).hammingMinDist = 4 :=
  table1_zmod_d4_comp1 8 16 11 (Or.inl rfl) 2 [1, 0, 1, 2]

/-- **Table 1, Row 19 (`main.tex:648`)**: $q = 3$, $n = 8$, $g_1(x) = x + 2$,
$g_2(x) = x^3 + 2x^2 + 2$, cyclic Gray image $[16, 12, 3]$ over $\mathbb{F}_3$. -/
theorem table1_row19 :
    let α := twoRoots (ZMod 3); have hα := twoRoots_injective (by decide : (2 : ZMod 3) ≠ 0)
    have hroots := twoRoots_pow_two (ZMod 3)
    let M : Matrix (Fin 2) (Fin 2) (ZMod 3) := Matrix.of ![![-2, 2], ![2, 2]]
    let g₁ : (ZMod 3)[X] := polyFromDesc [1, 2]; let g₂ := polyFromDesc [1, 2, 0, 2]
    let code := directSumRingCode α hα hroots
      ![cyclicCodeOfGenPoly 8 g₁, cyclicCodeOfGenPoly 8 g₂]
    Nat.Prime 3 ∧ 3 ≠ 2 ∧ 2 ≤ 2 ∧ 2 ∣ Fintype.card (ZMod 3) - 1 ∧ 1 ≤ 8 ∧ IsUnit M ∧
      M * Mᵀ = (8 : ZMod 3) • 1 ∧ (8 : ZMod 3) ≠ 0 ∧ (∃ c : ZMod 3, c ≠ 0 ∧ 8 ^ 2 = c ^ 2) ∧
      2 * 8 = 16 ∧ g₁ ∣ X ^ 8 - 1 ∧ g₂ ∣ X ^ 8 - 1 ∧ IsCyclicCode code ∧
      Module.finrank (ZMod 3) (grayImage α hα hroots M code) = 12 ∧
      (grayImage α hα hroots M code : Set (Fin (2 * 8) → ZMod 3)).hammingMinDist = 3 :=
  table1_zmod3_d3 8 16 12 [2] [2, 0, 2] (zmod3_X_add_two_dvd 8)
    (dvd_X_pow_sub_one_of_tbl 8 [2, 0, 2] (by decide)) [1, 1, 0, 1] [1, 2, 0, 2]
    (polyFromDesc [1, 2, 2]) 1 (zmod3_poly_mul_eq (k := -X ^ 2 - 2 * X - 1) (by
      simp only [polyFromDesc_quad, polyFromDesc_triple, polyFromDesc_pair,
        map_ofNat, map_one, map_zero]; ring))
    (mul_one _).symm
    (Or.inr ⟨two_le_of_pair 2 (by decide),
      three_le_of_tbl_zmod3 [2, 0, 2] (by decide) (by decide)⟩)

/-- **Table 1, Row 20 (`main.tex:650`)**: $q = 3$, $n = 13$, $g_1(x) = x^3 + 2x + 2$,
$g_2(x) = x + 2$, cyclic Gray image $[26, 22, 3]$ over $\mathbb{F}_3$. -/
theorem table1_row20 :
    let α := twoRoots (ZMod 3); have hα := twoRoots_injective (by decide : (2 : ZMod 3) ≠ 0)
    have hroots := twoRoots_pow_two (ZMod 3)
    let M : Matrix (Fin 2) (Fin 2) (ZMod 3) := Matrix.of ![![-2, 2], ![2, 2]]
    let g₁ : (ZMod 3)[X] := polyFromDesc [1, 0, 2, 2]; let g₂ := polyFromDesc [1, 2]
    let code := directSumRingCode α hα hroots
      ![cyclicCodeOfGenPoly 13 g₁, cyclicCodeOfGenPoly 13 g₂]
    Nat.Prime 3 ∧ 3 ≠ 2 ∧ 2 ≤ 2 ∧ 2 ∣ Fintype.card (ZMod 3) - 1 ∧ 1 ≤ 13 ∧ IsUnit M ∧
      M * Mᵀ = (8 : ZMod 3) • 1 ∧ (8 : ZMod 3) ≠ 0 ∧ (∃ c : ZMod 3, c ≠ 0 ∧ 8 ^ 2 = c ^ 2) ∧
      2 * 13 = 26 ∧ g₁ ∣ X ^ 13 - 1 ∧ g₂ ∣ X ^ 13 - 1 ∧ IsCyclicCode code ∧
      Module.finrank (ZMod 3) (grayImage α hα hroots M code) = 22 ∧
      (grayImage α hα hroots M code : Set (Fin (2 * 13) → ZMod 3)).hammingMinDist = 3 :=
  table1_zmod3_d3 13 26 22 [0, 2, 2] [2] (dvd_X_pow_sub_one_of_tbl 13 [0, 2, 2] (by decide))
    (zmod3_X_add_two_dvd 13) [1, 0, 2, 2] [1, 0, 1, 1] 1 (polyFromDesc [1, 1, 2])
    (mul_one _).symm (zmod3_poly_mul_eq (k := -X ^ 2 - X - 1) (by
      simp only [polyFromDesc_quad, polyFromDesc_triple, polyFromDesc_pair,
        map_ofNat, map_one, map_zero]; ring))
    (Or.inl ⟨three_le_of_tbl_zmod3 [0, 2, 2] (by decide) (by decide),
      two_le_of_pair 2 (by decide)⟩)

/-! ### Table 1, Rows 21–22 ($q = 9$, field-polymorphic, `main.tex:652-654`) -/

private lemma table1_gf9_d4_comp0 {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hcard : Fintype.card F = 9) (w : F) (hw : w ^ 2 + 2 * w + 2 = 0)
    (n N k : ℕ) [NeZero n] (L₀ : List GF9) [NeZero L₀.length] (a₀ : GF9)
    (L : List F) [NeZero L.length] (a : F) (hc0 : (polyFromDesc ((1 : F) :: L)).coeff 0 ≠ 0)
    (hL : L = L₀.map (gf9Equiv hcard w hw)) (ha : a = gf9Equiv hcard w hw a₀)
    (hn2 : 2 ≤ n := by omega) (hN : 2 * n = N := by rfl) (ha₀ : a₀ ≠ 0 := by decide)
    (hd2₀ : (-a₀) ^ n = 1 := by decide) (hd1₀ : dvdTbl n L₀.reverse = true := by decide)
    (hbin₀ : noBinTbl n L₀.reverse = true := by decide)
    (htri₀ : noTriTblF forceGF9 n L₀.reverse = true := by decide)
    (hk : (n - L.length) + (n - 1) = k := by rfl) :
    Fintype.card F ≠ 2 ∧ Table1Tail F (two_ne_zero_of_card_eq_nine hcard) n N k 4
      (polyFromDesc ((1 : F) :: L)) (polyFromDesc [1, a]) := by
  have _ : CharP F 3 :=
    charP_of_card_eq_prime_pow (by rw [hcard]; norm_num : Fintype.card F = 3 ^ 2)
  have h3 : (3 : F) = 0 := CharP.cast_eq_zero F 3
  have h2 : (2 : F) ≠ 0 := two_ne_zero_of_card_eq_nine hcard
  have h8 : (8 : F) ≠ 0 := by
    rw [show (8 : F) = 3 + 3 + 2 by norm_num, h3, zero_add, zero_add]; exact h2
  have h8sq : (8 : F) ^ 2 = (1 : F) ^ 2 := by
    have h : (8 : F) ^ 2 - (1 : F) ^ 2 = 3 * 21 := by norm_num
    rw [h3, zero_mul] at h; exact sub_eq_zero.mp h
  let e : GF9 ≃+* F := gf9Equiv hcard w hw
  have hg1_map : (polyFromDesc ((1 : GF9) :: L₀)).map (e : GF9 →+* F) =
      polyFromDesc ((1 : F) :: L) := by rw [polyFromDesc_map]; simp [hL, e]
  have hd1 : polyFromDesc ((1 : F) :: L) ∣ X ^ n - 1 := by
    have h := Polynomial.map_dvd (e : GF9 →+* F) (dvd_X_pow_sub_one_of_tbl n L₀ hd1₀)
    rwa [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one,
      hg1_map] at h
  have hd2 : polyFromDesc ([1, a] : List F) ∣ X ^ n - 1 :=
    (by simp : polyFromDesc ([1, a] : List F) = X + C a) ▸
      dvd_X_pow_sub_one_of_root n a (by rw [ha, ← map_neg, ← map_pow, hd2₀, map_one])
  have hLen : L.length = L₀.length := by rw [hL, List.length_map]
  let t₀ : Fin L₀.length → GF9 := fun i ↦ L₀.reverse[i.1]'(by simp [i.2])
  let t : Fin L.length → F := fun l ↦ e (t₀ (Fin.cast hLen l))
  have ht : ∀ l : Fin L.length, t l = (polyFromDesc ((1 : F) :: L)).coeff l := fun l ↦ by
    have hcoeff : (polyFromDesc ((1 : F) :: L)).coeff l =
        e ((polyFromDesc ((1 : GF9) :: L₀)).coeff l) := by
      rw [← hg1_map, Polynomial.coeff_map]; rfl
    rw [hcoeff, ← Fin.val_cast hLen l, ← coeff_polyFromDesc_cons_one L₀ (Fin.cast hLen l)]
  have hbin : noBinomialDvdCheck n t = true := by
    change noBinomialDvdCheck n (fun l ↦ e ((t₀ ∘ Fin.cast hLen) l)) = true
    rw [noBinomialDvdCheck_ringEquiv e n (t₀ ∘ Fin.cast hLen), noBin_cast hLen]
    exact noBinomialDvdCheck_of_tbl n L₀ hbin₀
  have htri : noTrinomialDvdCheck n t = true := by
    change noTrinomialDvdCheck n (fun l ↦ e ((t₀ ∘ Fin.cast hLen) l)) = true
    rw [noTrinomialDvdCheck_ringEquiv e n (t₀ ∘ Fin.cast hLen), noTri_cast hLen]
    rw [noTriTblF, remRevTbl_eq forceGF9 forceGF9_eq] at htri₀
    exact noTrinomialDvdCheck_of_tbl n L₀ htri₀
  have ha_ne : a ≠ 0 := by rw [ha]; exact (map_ne_zero_iff (e : GF9 →+* F) e.injective).mpr ha₀
  refine ⟨by omega, table1_field_mk (by rw [hcard]; decide) h2 h8 ⟨1, one_ne_zero, h8sq⟩ hN _ _
    hd1 hd2 (by rw [natDegree_polyFromDesc_cons one_ne_zero L,
      show (polyFromDesc ([1, a] : List F)).natDegree = 1 by simp]; exact hk)
    (hammingMinDist_d4_pair h2 h8 hn2 _ _ a ha_ne (Or.inr rfl)
      (Or.inl ⟨fun v hv hv0 ↦ four_le_hammingNorm_of_dvd (monic_polyFromDesc_cons_one L)
        (natDegree_polyFromDesc_cons one_ne_zero L) hc0 t ht hbin htri hv hv0,
      two_le_of_pair a ha_ne⟩))⟩

/-- **Table 1, Row 21 (`main.tex:652`)**: for any finite field $F$ of order $9$ and root $w$ of
$X^2 + 2X + 2 = 0$, $n = 8$, $g_1(x) = x^3 + w x^2 + w^5 x + 2$, $g_2(x) = x + w^6$,
cyclic Gray image $[16, 12, 4]$ over $F$. -/
theorem table1_row21 {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hcard : Fintype.card F = 9) (w : F) (hw : w ^ 2 + 2 * w + 2 = 0) :
    let α := twoRoots F; have hα := twoRoots_injective (two_ne_zero_of_card_eq_nine hcard)
    have hroots := twoRoots_pow_two F
    let M : Matrix (Fin 2) (Fin 2) F := Matrix.of ![![-2, 2], ![2, 2]]
    let g₁ : F[X] := polyFromDesc [1, w, w ^ 5, 2]; let g₂ := polyFromDesc [1, w ^ 6]
    let code := directSumRingCode α hα hroots
      ![cyclicCodeOfGenPoly 8 g₁, cyclicCodeOfGenPoly 8 g₂]
    Fintype.card F ≠ 2 ∧ 2 ≤ 2 ∧ 2 ∣ Fintype.card F - 1 ∧ 1 ≤ 8 ∧ IsUnit M ∧
      M * Mᵀ = (8 : F) • 1 ∧ (8 : F) ≠ 0 ∧ (∃ c : F, c ≠ 0 ∧ 8 ^ 2 = c ^ 2) ∧
      2 * 8 = 16 ∧ g₁ ∣ X ^ 8 - 1 ∧ g₂ ∣ X ^ 8 - 1 ∧ IsCyclicCode code ∧
      Module.finrank F (grayImage α hα hroots M code) = 12 ∧
      (grayImage α hα hroots M code : Set (Fin (2 * 8) → F)).hammingMinDist = 4 :=
  table1_gf9_d4_comp0 hcard w hw 8 16 12 [⟨0, 1⟩, ⟨0, 2⟩, ⟨2, 0⟩] ⟨2, 2⟩ [w, w ^ 5, 2] (w ^ 6)
    (by rw [coeff_polyFromDesc]; simp [two_ne_zero_of_card_eq_nine hcard])
    (by simp [gf9Equiv_w hcard w hw, gf9Equiv_pow hcard w hw 5 ⟨0, 2⟩, gf9Equiv_two hcard w hw])
    (gf9Equiv_pow hcard w hw 6 ⟨2, 2⟩).symm

/-- **Table 1, Row 22 (`main.tex:654`)**: for any finite field $F$ of order $9$ and root $w$ of
$X^2 + 2X + 2 = 0$, $n = 10$, $g_1(x) = x^3 + w^2 x^2 + w^6 x + 2$, $g_2(x) = x + 2$,
cyclic Gray image $[20, 16, 4]$ over $F$. -/
theorem table1_row22 {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hcard : Fintype.card F = 9) (w : F) (hw : w ^ 2 + 2 * w + 2 = 0) :
    let α := twoRoots F; have hα := twoRoots_injective (two_ne_zero_of_card_eq_nine hcard)
    have hroots := twoRoots_pow_two F
    let M : Matrix (Fin 2) (Fin 2) F := Matrix.of ![![-2, 2], ![2, 2]]
    let g₁ : F[X] := polyFromDesc [1, w ^ 2, w ^ 6, 2]; let g₂ := polyFromDesc [1, 2]
    let code := directSumRingCode α hα hroots
      ![cyclicCodeOfGenPoly 10 g₁, cyclicCodeOfGenPoly 10 g₂]
    Fintype.card F ≠ 2 ∧ 2 ≤ 2 ∧ 2 ∣ Fintype.card F - 1 ∧ 1 ≤ 10 ∧ IsUnit M ∧
      M * Mᵀ = (8 : F) • 1 ∧ (8 : F) ≠ 0 ∧ (∃ c : F, c ≠ 0 ∧ 8 ^ 2 = c ^ 2) ∧
      2 * 10 = 20 ∧ g₁ ∣ X ^ 10 - 1 ∧ g₂ ∣ X ^ 10 - 1 ∧ IsCyclicCode code ∧
      Module.finrank F (grayImage α hα hroots M code) = 16 ∧
      (grayImage α hα hroots M code : Set (Fin (2 * 10) → F)).hammingMinDist = 4 :=
  table1_gf9_d4_comp0 hcard w hw 10 20 16 [⟨1, 1⟩, ⟨2, 2⟩, ⟨2, 0⟩] ⟨2, 0⟩ [w ^ 2, w ^ 6, 2] 2
    (by rw [coeff_polyFromDesc]; simp [two_ne_zero_of_card_eq_nine hcard])
    (by simp [gf9Equiv_pow hcard w hw 2 ⟨1, 1⟩, gf9Equiv_pow hcard w hw 6 ⟨2, 2⟩,
      gf9Equiv_two hcard w hw])
    (gf9Equiv_two hcard w hw).symm

end Papers.arxiv_2106_07962
