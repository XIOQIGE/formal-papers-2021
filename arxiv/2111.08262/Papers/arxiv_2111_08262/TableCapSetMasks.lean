module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthias Christandl, Omar Fawzi, Hoang Ta,
   Jeroen Zuiddam, "Larger Corner-Free Sets from Combinatorial Degenerations", arXiv:2111.08262,
   https://arxiv.org/abs/2111.08262, DOI: https://doi.org/10.4230/LIPIcs.ITCS.2022.48. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_08262.InducedMatchings

/-!
# Table 1, Part Ia: `AGL(2, 3)` Slice Pair Bounds for Cap Set Power `n = 3`

This auxiliary module establishes the finite sumset and unique-matching bounds on subsets
`X, Y ⊆ Fin 2 → ZMod 3` with `5 ≤ X.card ≤ 8`, `2 ≤ Y.card`, and `X.card + Y.card ≤ 10`, used
to prove `Q_{\mathrm{IM}}(H_{\capset}^{\boxtimes 3}) \le 9` in `TableCapSet.lean`.

## Main declarations

* `Papers.«arxiv-2111.08262».sumSet`, `Papers.«arxiv-2111.08262».uniqSet`,
  `Papers.«arxiv-2111.08262».uxSet`, `Papers.«arxiv-2111.08262».uySet`,
  `Papers.«arxiv-2111.08262».umCount`, `Papers.«arxiv-2111.08262».missCount`:
  sumset, unique-representation set, endpoint covers, and missing-sum count on
  `Fin 2 → ZMod 3`.
* `Papers.«arxiv-2111.08262».capPairBounds_of_five_le_card`: verified arithmetic constraints for
  all `5 ≤ X.card ≤ 8`, `2 ≤ Y.card`, `X.card + Y.card ≤ 10` via `AGL(2, 3)` orbit reduction to
  six canonical representatives.

## Source correspondence

* `larger-corner-free-sets-itcs-arxiv.tex`, Section 1.3 Table 1
  (`\label{tab:max_induced_matching}`, L564).

-/

public section

namespace Papers.arxiv_2111_08262

private lemma zmod3_add_self_self_2 {x : Fin 2 → ZMod 3} : x + x + x = 0 := by
  ext i
  have h : ∀ c : ZMod 3, c + c + c = 0 := by decide
  exact h (x i)

private def e9 : Fin 9 ≃ (Fin 2 → ZMod 3) where
  toFun i := ![((i.val / 3 : ℕ) : ZMod 3), ((i.val % 3 : ℕ) : ZMod 3)]
  invFun x := ⟨3 * (x 0).val + (x 1).val, by
    have := ZMod.val_lt (x 0); have := ZMod.val_lt (x 1); omega⟩
  left_inv i := by fin_cases i <;> decide
  right_inv x := by
    have h : ∀ u : Fin 2 → ZMod 3,
        ![(((3 * (u 0).val + (u 1).val) / 3 : ℕ) : ZMod 3),
          (((3 * (u 0).val + (u 1).val) % 3 : ℕ) : ZMod 3)] = u := by decide
    exact h x

private def add9F (x y : Fin 9) : Fin 9 := e9.symm (e9 x + e9 y)

private def sub9F (z x : Fin 9) : Fin 9 := e9.symm (e9 z - e9 x)

private def row9 (a0 a1 a2 a3 a4 a5 a6 a7 a8 : Fin 9) : Fin 9 → Fin 9
  | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3 | 4 => a4
  | 5 => a5 | 6 => a6 | 7 => a7 | 8 => a8

private def add9Tab : Fin 9 → Fin 9 → Fin 9
  | 0 => row9 0 1 2 3 4 5 6 7 8
  | 1 => row9 1 2 0 4 5 3 7 8 6
  | 2 => row9 2 0 1 5 3 4 8 6 7
  | 3 => row9 3 4 5 6 7 8 0 1 2
  | 4 => row9 4 5 3 7 8 6 1 2 0
  | 5 => row9 5 3 4 8 6 7 2 0 1
  | 6 => row9 6 7 8 0 1 2 3 4 5
  | 7 => row9 7 8 6 1 2 0 4 5 3
  | 8 => row9 8 6 7 2 0 1 5 3 4

private def sub9Tab : Fin 9 → Fin 9 → Fin 9
  | 0 => row9 0 2 1 6 8 7 3 5 4
  | 1 => row9 1 0 2 7 6 8 4 3 5
  | 2 => row9 2 1 0 8 7 6 5 4 3
  | 3 => row9 3 5 4 0 2 1 6 8 7
  | 4 => row9 4 3 5 1 0 2 7 6 8
  | 5 => row9 5 4 3 2 1 0 8 7 6
  | 6 => row9 6 8 7 3 5 4 0 2 1
  | 7 => row9 7 6 8 4 3 5 1 0 2
  | 8 => row9 8 7 6 5 4 3 2 1 0

private lemma add9F_eq_iff (x y z : Fin 9) : add9F x y = z ↔ y = sub9F z x := by
  revert x y z; decide

private lemma add9F_eq_tab (x y : Fin 9) : add9F x y = add9Tab x y := by
  revert x y; decide

private lemma sub9F_eq_tab (z x : Fin 9) : sub9F z x = sub9Tab z x := by
  revert z x; decide

private structure Mask9 where
  (b0 b1 b2 b3 b4 b5 b6 b7 b8 : Bool)
  deriving DecidableEq

private def Mask9.get (m : Mask9) : Fin 9 → Bool
  | 0 => m.b0 | 1 => m.b1 | 2 => m.b2
  | 3 => m.b3 | 4 => m.b4 | 5 => m.b5
  | 6 => m.b6 | 7 => m.b7 | 8 => m.b8

private def Mask9.ofFun (f : Fin 9 → Bool) : Mask9 :=
  ⟨f 0, f 1, f 2, f 3, f 4, f 5, f 6, f 7, f 8⟩

private lemma Mask9.get_ofFun (f : Fin 9 → Bool) (y : Fin 9) :
    (Mask9.ofFun f).get y = f y := by
  fin_cases y <;> rfl

private lemma Mask9.ext {m₁ m₂ : Mask9} (h : ∀ y : Fin 9, m₁.get y = m₂.get y) : m₁ = m₂ := by
  cases m₁; cases m₂
  have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3; have h4 := h 4
  have h5 := h 5; have h6 := h 6; have h7 := h 7; have h8 := h 8
  dsimp only [Mask9.get] at h0 h1 h2 h3 h4 h5 h6 h7 h8
  congr

private def Mask9.empty : Mask9 :=
  ⟨false, false, false, false, false, false, false, false, false⟩

private def Mask9.set (m : Mask9) : ℕ → Mask9
  | 0 => { m with b0 := true } | 1 => { m with b1 := true } | 2 => { m with b2 := true }
  | 3 => { m with b3 := true } | 4 => { m with b4 := true } | 5 => { m with b5 := true }
  | 6 => { m with b6 := true } | 7 => { m with b7 := true } | _ => { m with b8 := true }

private lemma Mask9.set_get (m : Mask9) {n : ℕ} (hn : n < 9) (j : Fin 9) :
    (m.set n).get j = (decide (j.val = n) || m.get j) := by
  rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨
      n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> fin_cases j <;> rfl

private def b2n (b : Bool) : ℕ :=
  match b with
  | true => 1
  | false => 0

private def sum9 (a0 a1 a2 a3 a4 a5 a6 a7 a8 : ℕ) : ℕ :=
  Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add
    (Nat.add a0 a1) a2) a3) a4) a5) a6) a7) a8

private lemma sum9_eq (a0 a1 a2 a3 a4 a5 a6 a7 a8 : ℕ) :
    sum9 a0 a1 a2 a3 a4 a5 a6 a7 a8 =
      a0 + a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8 := rfl

private def Mask9.card (m : Mask9) : ℕ :=
  sum9 (b2n m.b0) (b2n m.b1) (b2n m.b2) (b2n m.b3) (b2n m.b4)
    (b2n m.b5) (b2n m.b6) (b2n m.b7) (b2n m.b8)

private lemma fin_sum_univ_nine (f : Fin 9 → ℕ) :
    ∑ i : Fin 9, f i =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 := by
  have h : (Finset.univ : Finset (Fin 9)) = {0, 1, 2, 3, 4, 5, 6, 7, 8} := by decide
  rw [h, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton]
  ac_rfl

private lemma card_filter_fin9 (f : Fin 9 → Bool) :
    (Finset.univ.filter fun x : Fin 9 ↦ f x = true).card = ∑ x : Fin 9, b2n (f x) := by
  rw [Finset.card_filter]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  cases f x <;> rfl

private lemma Mask9.card_eq (m : Mask9) :
    m.card = (Finset.univ.filter fun y : Fin 9 ↦ m.get y = true).card := by
  rw [card_filter_fin9, fin_sum_univ_nine]; rfl

private def any9 (a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 a7 b7 a8 b8 : Bool) : Bool :=
  (a0 && b0) || (a1 && b1) || (a2 && b2) ||
  (a3 && b3) || (a4 && b4) || (a5 && b5) ||
  (a6 && b6) || (a7 && b7) || (a8 && b8)

private def cnt9 (a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 a7 b7 a8 b8 : Bool) : ℕ :=
  sum9 (b2n (a0 && b0)) (b2n (a1 && b1)) (b2n (a2 && b2))
    (b2n (a3 && b3)) (b2n (a4 && b4)) (b2n (a5 && b5))
    (b2n (a6 && b6)) (b2n (a7 && b7)) (b2n (a8 && b8))

private def pack9 (c0 c1 c2 c3 c4 c5 c6 c7 c8 : ℕ) : ℕ :=
  c0 + 16 * (c1 + 16 * (c2 + 16 * (c3 + 16 * (c4 + 16 *
    (c5 + 16 * (c6 + 16 * (c7 + 16 * c8)))))))

private def repZ (mx my : Mask9) (z : Fin 9) : ℕ :=
  sum9
    (b2n (mx.get 0 && my.get (sub9Tab z 0)))
    (b2n (mx.get 1 && my.get (sub9Tab z 1)))
    (b2n (mx.get 2 && my.get (sub9Tab z 2)))
    (b2n (mx.get 3 && my.get (sub9Tab z 3)))
    (b2n (mx.get 4 && my.get (sub9Tab z 4)))
    (b2n (mx.get 5 && my.get (sub9Tab z 5)))
    (b2n (mx.get 6 && my.get (sub9Tab z 6)))
    (b2n (mx.get 7 && my.get (sub9Tab z 7)))
    (b2n (mx.get 8 && my.get (sub9Tab z 8)))

private def repPack (mx my : Mask9) : ℕ :=
  pack9 (repZ mx my 0) (repZ mx my 1) (repZ mx my 2)
    (repZ mx my 3) (repZ mx my 4) (repZ mx my 5)
    (repZ mx my 6) (repZ mx my 7) (repZ mx my 8)

private def addStep9 (mx : Mask9) (y : Fin 9) : ℕ :=
  pack9
    (b2n (mx.get (sub9Tab 0 y)))
    (b2n (mx.get (sub9Tab 1 y)))
    (b2n (mx.get (sub9Tab 2 y)))
    (b2n (mx.get (sub9Tab 3 y)))
    (b2n (mx.get (sub9Tab 4 y)))
    (b2n (mx.get (sub9Tab 5 y)))
    (b2n (mx.get (sub9Tab 6 y)))
    (b2n (mx.get (sub9Tab 7 y)))
    (b2n (mx.get (sub9Tab 8 y)))

private structure Weights9 where
  (w0 w1 w2 w3 w4 w5 w6 w7 w8 : ℕ)

private def Weights9.get (w : Weights9) : ℕ → ℕ
  | 0 => w.w0 | 1 => w.w1 | 2 => w.w2
  | 3 => w.w3 | 4 => w.w4 | 5 => w.w5
  | 6 => w.w6 | 7 => w.w7 | _ => w.w8

private def mkWeights9 (mx : Mask9) : Weights9 :=
  ⟨addStep9 mx 0, addStep9 mx 1, addStep9 mx 2,
   addStep9 mx 3, addStep9 mx 4, addStep9 mx 5,
   addStep9 mx 6, addStep9 mx 7, addStep9 mx 8⟩

private lemma sub9Tab_eq_iff (z x y : Fin 9) : sub9Tab z x = y ↔ x = sub9Tab z y := by
  revert z x y; decide

private lemma repZ_le_nine (mx my : Mask9) (z : Fin 9) : repZ mx my z ≤ 9 := by
  have hle : ∀ b : Bool, b2n b ≤ 1 := fun b ↦ by cases b <;> decide
  dsimp only [repZ]
  rw [sum9_eq]
  have h0 := hle (mx.get 0 && my.get (sub9Tab z 0))
  have h1 := hle (mx.get 1 && my.get (sub9Tab z 1))
  have h2 := hle (mx.get 2 && my.get (sub9Tab z 2))
  have h3 := hle (mx.get 3 && my.get (sub9Tab z 3))
  have h4 := hle (mx.get 4 && my.get (sub9Tab z 4))
  have h5 := hle (mx.get 5 && my.get (sub9Tab z 5))
  have h6 := hle (mx.get 6 && my.get (sub9Tab z 6))
  have h7 := hle (mx.get 7 && my.get (sub9Tab z 7))
  have h8 := hle (mx.get 8 && my.get (sub9Tab z 8))
  omega

private lemma repZ_set_false (mx my : Mask9) {n : ℕ} (hn : n < 9)
    (hmy : my.get ⟨n, hn⟩ = false) (z : Fin 9) :
    repZ mx (my.set n) z = repZ mx my z + b2n (mx.get (sub9Tab z ⟨n, hn⟩)) := by
  have hsum : ∀ m : Mask9, repZ mx m z = ∑ x : Fin 9, b2n (mx.get x && m.get (sub9Tab z x)) :=
    fun m ↦ by rw [fin_sum_univ_nine]; rfl
  rw [hsum (my.set n), hsum my]
  let x₀ := sub9Tab z ⟨n, hn⟩
  have hsingle : ∀ x : Fin 9,
      b2n (mx.get x && (my.set n).get (sub9Tab z x)) =
        b2n (mx.get x && my.get (sub9Tab z x)) +
          if x = x₀ then b2n (mx.get x₀) else 0 := fun x ↦ by
    rw [Mask9.set_get my hn (sub9Tab z x)]
    by_cases hx : x = x₀
    · subst hx
      have hsub : sub9Tab z x₀ = ⟨n, hn⟩ := (sub9Tab_eq_iff z x₀ ⟨n, hn⟩).mpr rfl
      rw [hsub, hmy]
      simp only [decide_true, Bool.true_or, Bool.and_true, Bool.and_false, b2n, ↓reduceIte,
        zero_add]
    · have hne : (sub9Tab z x).val ≠ n := fun hval ↦
        hx ((sub9Tab_eq_iff z x ⟨n, hn⟩).mp (Fin.ext hval))
      simp only [hne, decide_false, Bool.false_or, ite_eq_right_iff.mpr fun h ↦ absurd h hx,
        add_zero]
  rw [Finset.sum_congr rfl fun x _ ↦ hsingle x, Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ite_true]
  rfl

private lemma repPack_set_false (mx my : Mask9) {n : ℕ} (hn : n < 9)
    (hmy : my.get ⟨n, hn⟩ = false) :
    repPack mx (my.set n) = repPack mx my + (mkWeights9 mx).get n := by
  have hw : (mkWeights9 mx).get n = addStep9 mx ⟨n, hn⟩ := by
    rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨
        n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  simp only [repPack, repZ_set_false mx my hn hmy, hw, addStep9, pack9]
  ring

private lemma mod_pack9 {a r : ℕ} (ha : a < 16) : (a + 16 * r) % 16 = a := by
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]

private lemma div_pack9 {a r : ℕ} (ha : a < 16) : (a + 16 * r) / 16 = r := by
  rw [Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt ha, Nat.zero_add]

private lemma unpack9_eq (c0 c1 c2 c3 c4 c5 c6 c7 c8 : ℕ)
    (h0 : c0 < 16) (h1 : c1 < 16) (h2 : c2 < 16) (h3 : c3 < 16) (h4 : c4 < 16)
    (h5 : c5 < 16) (h6 : c6 < 16) (h7 : c7 < 16)
    (f : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool) :
    (let p := pack9 c0 c1 c2 c3 c4 c5 c6 c7 c8
     let d0 := Nat.mod p 16; let q0 := Nat.div p 16
     let d1 := Nat.mod q0 16; let q1 := Nat.div q0 16
     let d2 := Nat.mod q1 16; let q2 := Nat.div q1 16
     let d3 := Nat.mod q2 16; let q3 := Nat.div q2 16
     let d4 := Nat.mod q3 16; let q4 := Nat.div q3 16
     let d5 := Nat.mod q4 16; let q5 := Nat.div q4 16
     let d6 := Nat.mod q5 16; let q6 := Nat.div q5 16
     let d7 := Nat.mod q6 16; let d8 := Nat.div q6 16
     f d0 d1 d2 d3 d4 d5 d6 d7 d8) = f c0 c1 c2 c3 c4 c5 c6 c7 c8 := by
  have hmod : ∀ x y : ℕ, Nat.mod x y = x % y := fun _ _ ↦ rfl
  have hdiv : ∀ x y : ℕ, Nat.div x y = x / y := fun _ _ ↦ rfl
  dsimp only [pack9]
  simp only [hmod, hdiv,
    mod_pack9 h0, div_pack9 h0, mod_pack9 h1, div_pack9 h1,
    mod_pack9 h2, div_pack9 h2, mod_pack9 h3, div_pack9 h3,
    mod_pack9 h4, div_pack9 h4, mod_pack9 h5, div_pack9 h5,
    mod_pack9 h6, div_pack9 h6, mod_pack9 h7, div_pack9 h7]

private def um1Count (mx my mu : Mask9) : ℕ :=
  sum9
    (b2n (mx.b0 && any9 my.b0 mu.b0 my.b1 mu.b1 my.b2 mu.b2
      my.b3 mu.b3 my.b4 mu.b4 my.b5 mu.b5 my.b6 mu.b6 my.b7 mu.b7 my.b8 mu.b8))
    (b2n (mx.b1 && any9 my.b0 mu.b1 my.b1 mu.b2 my.b2 mu.b0
      my.b3 mu.b4 my.b4 mu.b5 my.b5 mu.b3 my.b6 mu.b7 my.b7 mu.b8 my.b8 mu.b6))
    (b2n (mx.b2 && any9 my.b0 mu.b2 my.b1 mu.b0 my.b2 mu.b1
      my.b3 mu.b5 my.b4 mu.b3 my.b5 mu.b4 my.b6 mu.b8 my.b7 mu.b6 my.b8 mu.b7))
    (b2n (mx.b3 && any9 my.b0 mu.b3 my.b1 mu.b4 my.b2 mu.b5
      my.b3 mu.b6 my.b4 mu.b7 my.b5 mu.b8 my.b6 mu.b0 my.b7 mu.b1 my.b8 mu.b2))
    (b2n (mx.b4 && any9 my.b0 mu.b4 my.b1 mu.b5 my.b2 mu.b3
      my.b3 mu.b7 my.b4 mu.b8 my.b5 mu.b6 my.b6 mu.b1 my.b7 mu.b2 my.b8 mu.b0))
    (b2n (mx.b5 && any9 my.b0 mu.b5 my.b1 mu.b3 my.b2 mu.b4
      my.b3 mu.b8 my.b4 mu.b6 my.b5 mu.b7 my.b6 mu.b2 my.b7 mu.b0 my.b8 mu.b1))
    (b2n (mx.b6 && any9 my.b0 mu.b6 my.b1 mu.b7 my.b2 mu.b8
      my.b3 mu.b0 my.b4 mu.b1 my.b5 mu.b2 my.b6 mu.b3 my.b7 mu.b4 my.b8 mu.b5))
    (b2n (mx.b7 && any9 my.b0 mu.b7 my.b1 mu.b8 my.b2 mu.b6
      my.b3 mu.b1 my.b4 mu.b2 my.b5 mu.b0 my.b6 mu.b4 my.b7 mu.b5 my.b8 mu.b3))
    (b2n (mx.b8 && any9 my.b0 mu.b8 my.b1 mu.b6 my.b2 mu.b7
      my.b3 mu.b2 my.b4 mu.b0 my.b5 mu.b1 my.b6 mu.b5 my.b7 mu.b3 my.b8 mu.b4))

private def okCapPair (a b um d : ℕ) : Bool :=
  if b < 2 then true
  else
    let mOk :=
      if a == 5 && b == 5 then um ≤ 2
      else if a == 5 && b == 4 then um ≤ 2
      else if a == 6 && b == 4 then um ≤ 1
      else if a == 7 && b == 3 then um ≤ 1
      else um ≤ b
    let dOk :=
      if a + b ≥ 10 then d == 0
      else if a == 5 && b == 4 then (if 2 ≤ um then d == 0 else d ≤ 1)
      else if a == 5 && b == 3 then (if 1 ≤ um then d ≤ 1 else d ≤ 3)
      else if a == 5 && b == 2 then d ≤ 3
      else if a == 6 && b == 3 then (if 1 ≤ um then d == 0 else d ≤ 3)
      else if a == 6 && b == 2 then (if 1 ≤ um then d ≤ 1 else d ≤ 3)
      else if a == 7 && b == 2 then (if 2 ≤ um then d == 0 else d ≤ 1)
      else false
    mOk && dOk

private lemma okCapPair_mono {a b m₁ m₂ d₁ d₂ : ℕ} (hm : m₁ ≤ m₂) (hd : d₁ ≤ d₂)
    (h : okCapPair a b m₂ d₂ = true) : okCapPair a b m₁ d₁ = true := by
  dsimp only [okCapPair] at h ⊢
  by_cases hb : b < 2
  · simp only [hb, ↓reduceIte]
  · simp only [hb, ↓reduceIte, Bool.and_eq_true] at h ⊢
    rcases h with ⟨hm2, hd2⟩
    refine ⟨?_, ?_⟩
    · split_ifs at hm2 ⊢ <;>
        simp only [decide_eq_true_eq] at hm2 ⊢ <;> omega
    · split_ifs at hd2 ⊢ <;>
        simp only [decide_eq_true_eq, beq_iff_eq] at hd2 ⊢ <;> omega

private def okCapPairB (a b um d : ℕ) : Bool :=
  Nat.ble b 1 ||
    (let mOk :=
       bif Nat.beq a 5 && Nat.beq b 5 then Nat.ble um 2
       else bif Nat.beq a 5 && Nat.beq b 4 then Nat.ble um 2
       else bif Nat.beq a 6 && Nat.beq b 4 then Nat.ble um 1
       else bif Nat.beq a 7 && Nat.beq b 3 then Nat.ble um 1
       else Nat.ble um b
     let dOk :=
       bif Nat.ble 10 (Nat.add a b) then Nat.beq d 0
       else bif Nat.beq a 5 && Nat.beq b 4 then
         (bif Nat.ble 2 um then Nat.beq d 0 else Nat.ble d 1)
       else bif Nat.beq a 5 && Nat.beq b 3 then
         (bif Nat.ble 1 um then Nat.ble d 1 else Nat.ble d 3)
       else bif Nat.beq a 5 && Nat.beq b 2 then Nat.ble d 3
       else bif Nat.beq a 6 && Nat.beq b 3 then
         (bif Nat.ble 1 um then Nat.beq d 0 else Nat.ble d 3)
       else bif Nat.beq a 6 && Nat.beq b 2 then
         (bif Nat.ble 1 um then Nat.ble d 1 else Nat.ble d 3)
       else bif Nat.beq a 7 && Nat.beq b 2 then
         (bif Nat.ble 2 um then Nat.beq d 0 else Nat.ble d 1)
       else false
     mOk && dOk)

private lemma okCapPairB_eq (a b um d : ℕ) : okCapPairB a b um d = okCapPair a b um d := by
  have hble (x y : ℕ) : Nat.ble x y = decide (x ≤ y) := by
    rw [Bool.eq_iff_iff, Nat.ble_eq, decide_eq_true_eq]
  have hbeq (x y : ℕ) : Nat.beq x y = (x == y) := rfl
  have hadd : Nat.add a b = a + b := rfl
  have hor (p q : Bool) : (p || q) = if p then true else q := by cases p <;> rfl
  have hdec : ∀ {c : Prop} [Decidable c] {p q : Prop} [Decidable p] [Decidable q],
      decide (if c then p else q) = if c then decide p else decide q := by
    intro c _ p _ q _; split_ifs <;> rfl
  rw [okCapPairB, okCapPair, hor, hble b 1, hadd]
  simp only [Bool.cond_eq_ite, hble, hbeq, decide_eq_true_eq, hdec, ge_iff_le]
  by_cases hb : b ≤ 1
  · simp only [hb, ↓reduceIte, show b < 2 by omega]
  · simp only [hb, ↓reduceIte, show ¬ (b < 2) by omega]

private def checkUnpacked (mx : Mask9) (a : ℕ) (my : Mask9)
    (b c0 c1 c2 c3 c4 c5 c6 c7 c8 : ℕ) : Bool :=
  let sCount :=
    sum9 (b2n (Nat.ble 1 c0)) (b2n (Nat.ble 1 c1)) (b2n (Nat.ble 1 c2))
      (b2n (Nat.ble 1 c3)) (b2n (Nat.ble 1 c4)) (b2n (Nat.ble 1 c5))
      (b2n (Nat.ble 1 c6)) (b2n (Nat.ble 1 c7)) (b2n (Nat.ble 1 c8))
  let miss := Nat.sub 9 sCount
  let mu : Mask9 := ⟨Nat.beq c0 1, Nat.beq c1 1, Nat.beq c2 1, Nat.beq c3 1,
    Nat.beq c4 1, Nat.beq c5 1, Nat.beq c6 1, Nat.beq c7 1, Nat.beq c8 1⟩
  let ucnt :=
    sum9 (b2n mu.b0) (b2n mu.b1) (b2n mu.b2) (b2n mu.b3) (b2n mu.b4)
      (b2n mu.b5) (b2n mu.b6) (b2n mu.b7) (b2n mu.b8)
  let u0 := bif Nat.ble ucnt b then ucnt else b
  okCapPairB a b u0 miss ||
    (let u1 := um1Count mx my mu
     let um1 := bif Nat.ble u0 u1 then u0 else u1
     okCapPairB a b um1 miss ||
       (let u2 := um1Count my mx mu
        okCapPairB a b (bif Nat.ble um1 u2 then um1 else u2) miss))

private def checkPairC (mx : Mask9) (a : ℕ) (my : Mask9) (b counts : ℕ) : Bool :=
  Nat.ble b 1 ||
    (let c0 := Nat.mod counts 16; let q0 := Nat.div counts 16
     let c1 := Nat.mod q0 16; let q1 := Nat.div q0 16
     let c2 := Nat.mod q1 16; let q2 := Nat.div q1 16
     let c3 := Nat.mod q2 16; let q3 := Nat.div q2 16
     let c4 := Nat.mod q3 16; let q4 := Nat.div q3 16
     let c5 := Nat.mod q4 16; let q5 := Nat.div q4 16
     let c6 := Nat.mod q5 16; let q6 := Nat.div q5 16
     let c7 := Nat.mod q6 16; let c8 := Nat.div q6 16
     checkUnpacked mx a my b c0 c1 c2 c3 c4 c5 c6 c7 c8)

private def checkPairM (mx : Mask9) (a : ℕ) (my : Mask9) (b : ℕ) : Bool :=
  Nat.ble b 1 ||
    (let c0 := cnt9 mx.b0 my.b0 mx.b1 my.b2 mx.b2 my.b1
       mx.b3 my.b6 mx.b4 my.b8 mx.b5 my.b7 mx.b6 my.b3 mx.b7 my.b5 mx.b8 my.b4
     let c1 := cnt9 mx.b0 my.b1 mx.b1 my.b0 mx.b2 my.b2
       mx.b3 my.b7 mx.b4 my.b6 mx.b5 my.b8 mx.b6 my.b4 mx.b7 my.b3 mx.b8 my.b5
     let c2 := cnt9 mx.b0 my.b2 mx.b1 my.b1 mx.b2 my.b0
       mx.b3 my.b8 mx.b4 my.b7 mx.b5 my.b6 mx.b6 my.b5 mx.b7 my.b4 mx.b8 my.b3
     let c3 := cnt9 mx.b0 my.b3 mx.b1 my.b5 mx.b2 my.b4
       mx.b3 my.b0 mx.b4 my.b2 mx.b5 my.b1 mx.b6 my.b6 mx.b7 my.b8 mx.b8 my.b7
     let c4 := cnt9 mx.b0 my.b4 mx.b1 my.b3 mx.b2 my.b5
       mx.b3 my.b1 mx.b4 my.b0 mx.b5 my.b2 mx.b6 my.b7 mx.b7 my.b6 mx.b8 my.b8
     let c5 := cnt9 mx.b0 my.b5 mx.b1 my.b4 mx.b2 my.b3
       mx.b3 my.b2 mx.b4 my.b1 mx.b5 my.b0 mx.b6 my.b8 mx.b7 my.b7 mx.b8 my.b6
     let c6 := cnt9 mx.b0 my.b6 mx.b1 my.b8 mx.b2 my.b7
       mx.b3 my.b3 mx.b4 my.b5 mx.b5 my.b4 mx.b6 my.b0 mx.b7 my.b2 mx.b8 my.b1
     let c7 := cnt9 mx.b0 my.b7 mx.b1 my.b6 mx.b2 my.b8
       mx.b3 my.b4 mx.b4 my.b3 mx.b5 my.b5 mx.b6 my.b1 mx.b7 my.b0 mx.b8 my.b2
     let c8 := cnt9 mx.b0 my.b8 mx.b1 my.b7 mx.b2 my.b6
       mx.b3 my.b5 mx.b4 my.b4 mx.b5 my.b3 mx.b6 my.b2 mx.b7 my.b1 mx.b8 my.b0
     checkUnpacked mx a my b c0 c1 c2 c3 c4 c5 c6 c7 c8)

private lemma checkPairC_eq (mx : Mask9) (a : ℕ) (my : Mask9) (b : ℕ) :
    checkPairC mx a my b (repPack mx my) = checkPairM mx a my b := by
  have hlt : ∀ z : Fin 9, repZ mx my z < 16 :=
    fun z ↦ Nat.lt_of_le_of_lt (repZ_le_nine mx my z) (by decide)
  dsimp only [checkPairC, checkPairM, repPack]
  rw [unpack9_eq _ _ _ _ _ _ _ _ _ (hlt 0) (hlt 1) (hlt 2) (hlt 3) (hlt 4)
    (hlt 5) (hlt 6) (hlt 7) (checkUnpacked mx a my b)]
  rfl

private def checkMasks9C (w : Weights9) (p : Mask9 → ℕ → ℕ → Bool) :
    ℕ → ℕ → Mask9 → ℕ → ℕ → Bool
  | 0, _, mask, b, counts => p mask b counts
  | n + 1, rem, mask, b, counts =>
    checkMasks9C w p n rem mask b counts &&
      match rem with
      | 0 => true
      | rem' + 1 =>
        checkMasks9C w p n rem' (mask.set n) (Nat.succ b) (Nat.add counts (w.get n))

private def subMask9 (target : Mask9) (n : ℕ) : Mask9 :=
  Mask9.ofFun fun j ↦ decide (n ≤ j.val) && target.get j

private def countAbove (target : Mask9) (n : ℕ) : ℕ :=
  (Finset.univ.filter fun j : Fin 9 ↦ n ≤ j.val ∧ target.get j = true).card

private def countBelow (target : Mask9) (n : ℕ) : ℕ :=
  (Finset.univ.filter fun j : Fin 9 ↦ j.val < n ∧ target.get j = true).card

private lemma checkMasks9C_sound (mx : Mask9) {p : Mask9 → ℕ → ℕ → Bool} {n rem : ℕ}
    (hn : n ≤ 9) (target : Mask9) (hrem : countBelow target n ≤ rem)
    (hok : checkMasks9C (mkWeights9 mx) p n rem (subMask9 target n)
      (countAbove target n) (repPack mx (subMask9 target n)) = true) :
    p target target.card (repPack mx target) = true := by
  induction n generalizing rem with
  | zero =>
    have hsm : subMask9 target 0 = target := Mask9.ext fun j ↦ by
      rw [subMask9, Mask9.get_ofFun]
      simp only [Nat.zero_le, decide_true, Bool.true_and]
    have hca : countAbove target 0 = target.card := by
      rw [countAbove, Mask9.card_eq]
      exact congr_arg Finset.card (by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.zero_le])
    rw [checkMasks9C] at hok
    rwa [hsm, hca] at hok
  | succ n ih =>
    have hn9 : n ≤ 9 := Nat.le_of_succ_le hn
    have hlt9 : n < 9 := hn
    let jn : Fin 9 := ⟨n, hlt9⟩
    simp only [checkMasks9C, Bool.and_eq_true] at hok
    by_cases hget : target.get jn = true
    · have hbel : countBelow target (n + 1) = countBelow target n + 1 := by
        have hsub : (Finset.univ.filter fun j : Fin 9 ↦ j.val < n + 1 ∧ target.get j = true) =
            insert jn (Finset.univ.filter fun j : Fin 9 ↦ j.val < n ∧ target.get j = true) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          constructor
          · intro ⟨hj1, hj2⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hj1 with h | h
            · exact Or.inr ⟨h, hj2⟩
            · exact Or.inl (Fin.ext h)
          · rintro (rfl | ⟨h1, h2⟩)
            · exact ⟨Nat.lt_succ_self _, hget⟩
            · exact ⟨Nat.lt_succ_of_lt h1, h2⟩
        have hnin : jn ∉ Finset.univ.filter fun j : Fin 9 ↦
            j.val < n ∧ target.get j = true := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and]
          intro hlt; exact absurd hlt (lt_irrefl n)
        rw [countBelow, countBelow, hsub, Finset.card_insert_of_notMem hnin]
      obtain ⟨rem', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : rem ≠ 0)
      have hsub_eq : (subMask9 target (n + 1)).set n = subMask9 target n := by
        refine Mask9.ext fun j ↦ ?_
        rw [Mask9.set_get _ hlt9, subMask9, subMask9, Mask9.get_ofFun, Mask9.get_ofFun]
        rcases Nat.lt_trichotomy j.val n with h | h | h
        · simp only [show j.val ≠ n by omega, decide_false, Bool.false_or,
            show ¬ (n + 1 ≤ j.val) by omega, Bool.false_and, show ¬ (n ≤ j.val) by omega]
        · have hj : j = jn := Fin.ext h
          rw [hj]
          simp only [jn, decide_true, Bool.true_or, le_refl, Bool.true_and]
          exact hget.symm
        · simp only [show j.val ≠ n by omega, decide_false, Bool.false_or,
            show n + 1 ≤ j.val by omega, decide_true, Bool.true_and,
            show n ≤ j.val by omega]
      have hsub_false : (subMask9 target (n + 1)).get jn = false := by
        rw [subMask9, Mask9.get_ofFun]
        simp only [jn, Nat.not_succ_le_self, decide_false, Bool.false_and]
      have hpack_eq : Nat.add (repPack mx (subMask9 target (n + 1))) ((mkWeights9 mx).get n) =
          repPack mx (subMask9 target n) := by
        rw [← hsub_eq]
        exact (repPack_set_false mx (subMask9 target (n + 1)) hlt9 hsub_false).symm
      have habv : countAbove target n = countAbove target (n + 1) + 1 := by
        have hsub : (Finset.univ.filter fun j : Fin 9 ↦ n ≤ j.val ∧ target.get j = true) =
            insert jn (Finset.univ.filter fun j : Fin 9 ↦
              n + 1 ≤ j.val ∧ target.get j = true) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          constructor
          · intro ⟨hj1, hj2⟩
            rcases Nat.eq_or_lt_of_le hj1 with h | h
            · exact Or.inl (Fin.ext h.symm)
            · exact Or.inr ⟨h, hj2⟩
          · rintro (rfl | ⟨h1, h2⟩)
            · exact ⟨le_rfl, hget⟩
            · exact ⟨Nat.le_of_succ_le h1, h2⟩
        have hnin : jn ∉ Finset.univ.filter fun j : Fin 9 ↦
            n + 1 ≤ j.val ∧ target.get j = true := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and]
          intro hle; exact absurd hle (Nat.not_succ_le_self n)
        rw [countAbove, countAbove, hsub, Finset.card_insert_of_notMem hnin]
      have hok2 : checkMasks9C (mkWeights9 mx) p n rem' (subMask9 target n)
          (countAbove target n) (repPack mx (subMask9 target n)) = true := by
        have h2 : checkMasks9C (mkWeights9 mx) p n rem' ((subMask9 target (n + 1)).set n)
            (countAbove target (n + 1) + 1)
            (Nat.add (repPack mx (subMask9 target (n + 1))) ((mkWeights9 mx).get n)) = true :=
          hok.2
        rwa [hsub_eq, ← habv, hpack_eq] at h2
      exact ih hn9 (by omega) hok2
    · have hgf : target.get jn = false := Bool.eq_false_iff.mpr hget
      have hsub_eq : subMask9 target (n + 1) = subMask9 target n := by
        refine Mask9.ext fun j ↦ ?_
        rw [subMask9, subMask9, Mask9.get_ofFun, Mask9.get_ofFun]
        rcases Nat.lt_trichotomy j.val n with h | h | h
        · simp only [show ¬ (n + 1 ≤ j.val) by omega, decide_false, Bool.false_and,
            show ¬ (n ≤ j.val) by omega]
        · have hj : j = jn := Fin.ext h
          rw [hj]
          simp only [jn, Nat.not_succ_le_self, decide_false, Bool.false_and,
            le_refl, decide_true, Bool.true_and, hgf]
        · simp only [show n + 1 ≤ j.val by omega, decide_true, Bool.true_and,
            show n ≤ j.val by omega]
      have habv : countAbove target (n + 1) = countAbove target n := by
        rw [countAbove, countAbove]; congr 1; ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro ⟨h1, h2⟩; exact ⟨Nat.le_of_succ_le h1, h2⟩
        · intro ⟨h1, h2⟩
          refine ⟨?_, h2⟩
          rcases Nat.eq_or_lt_of_le h1 with h | h
          · have : j = jn := Fin.ext h.symm; rw [this, hgf] at h2; cases h2
          · exact h
      have hbel : countBelow target (n + 1) = countBelow target n := by
        rw [countBelow, countBelow]; congr 1; ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro ⟨h1, h2⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp h1 with h | h
          · exact ⟨h, h2⟩
          · have : j = jn := Fin.ext h; rw [this, hgf] at h2; cases h2
        · intro ⟨h1, h2⟩; exact ⟨Nat.lt_succ_of_lt h1, h2⟩
      exact ih hn9 (by omega) (hsub_eq ▸ habv ▸ hok.1)

private lemma checkMasks9_top {mx : Mask9} {a rem : ℕ}
    (hok : checkMasks9C (mkWeights9 mx) (checkPairC mx a) 9 rem Mask9.empty 0 0 = true)
    (target : Mask9) (hcard : target.card ≤ rem) :
    checkPairM mx a target target.card = true := by
  have hsm : subMask9 target 9 = Mask9.empty := Mask9.ext fun j ↦ by
    rw [subMask9, Mask9.get_ofFun]
    have hlt : ¬ (9 ≤ j.val) := Nat.not_le.mpr j.isLt
    have he : Mask9.empty.get j = false := by fin_cases j <;> rfl
    simp only [hlt, decide_false, Bool.false_and, he]
  have hca : countAbove target 9 = 0 := by
    rw [countAbove, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro j hj; exact Nat.not_le.mpr j.isLt (Finset.mem_filter.mp hj).2.1
  have hcb : countBelow target 9 = target.card := by
    rw [countBelow, Mask9.card_eq]
    exact congr_arg Finset.card (by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, j.isLt])
  have hpk : repPack mx Mask9.empty = 0 := by
    have hm0 : ∀ j : Fin 9, Mask9.empty.get j = false := fun j ↦ by fin_cases j <;> rfl
    have hz : ∀ z : Fin 9, repZ mx Mask9.empty z = 0 := fun z ↦ by
      rw [repZ]; simp only [hm0, Bool.and_false]; rfl
    simp only [repPack, hz]; rfl
  rw [← checkPairC_eq]
  have hpk' : repPack mx (subMask9 target 9) = 0 := (congrArg (repPack mx) hsm).trans hpk
  have hcongr :
      checkMasks9C (mkWeights9 mx) (checkPairC mx a) 9 rem (subMask9 target 9)
        (countAbove target 9) (repPack mx (subMask9 target 9)) =
      checkMasks9C (mkWeights9 mx) (checkPairC mx a) 9 rem Mask9.empty 0 0 :=
    congr (congr (congrArg (checkMasks9C (mkWeights9 mx) (checkPairC mx a) 9 rem) hsm) hca) hpk'
  exact checkMasks9C_sound mx le_rfl target (hcb ▸ hcard) (hcongr.trans hok)

private def m510 : Mask9 := ⟨false, true, true, true, true, true, true, true, true⟩
private def m502 : Mask9 := ⟨false, true, true, false, true, true, true, true, true⟩
private def m438 : Mask9 := ⟨false, true, true, false, true, true, false, true, true⟩
private def m500 : Mask9 := ⟨false, false, true, false, true, true, true, true, true⟩
private def m436 : Mask9 := ⟨false, false, true, false, true, true, false, true, true⟩
private def m484 : Mask9 := ⟨false, false, true, false, false, true, true, true, true⟩

private lemma decide_m510 :
    checkMasks9C (mkWeights9 m510) (checkPairC m510 8) 9 2 Mask9.empty 0 0 = true := rfl
private lemma decide_m502 :
    checkMasks9C (mkWeights9 m502) (checkPairC m502 7) 9 3 Mask9.empty 0 0 = true := rfl
private lemma decide_m438 :
    checkMasks9C (mkWeights9 m438) (checkPairC m438 6) 9 4 Mask9.empty 0 0 = true := rfl
private lemma decide_m500 :
    checkMasks9C (mkWeights9 m500) (checkPairC m500 6) 9 4 Mask9.empty 0 0 = true := rfl
private lemma decide_m436 :
    checkMasks9C (mkWeights9 m436) (checkPairC m436 5) 9 5 Mask9.empty 0 0 = true := rfl
private lemma decide_m484 :
    checkMasks9C (mkWeights9 m484) (checkPairC m484 5) 9 5 Mask9.empty 0 0 = true := rfl

/-- Sumset `X + Y` inside `Fin 2 → ZMod 3`. -/
def sumSet (X Y : Finset (Fin 2 → ZMod 3)) : Finset (Fin 2 → ZMod 3) :=
  (X ×ˢ Y).image fun p ↦ p.1 + p.2

/-- Elements `z : Fin 2 → ZMod 3` with a unique representation `z = x + y` (`x ∈ X, y ∈ Y`). -/
def uniqSet (X Y : Finset (Fin 2 → ZMod 3)) : Finset (Fin 2 → ZMod 3) :=
  Finset.univ.filter fun z ↦ ((X ×ˢ Y).filter fun p ↦ p.1 + p.2 = z).card = 1

/-- Elements `x ∈ X` participating in at least one unique sum in `uniqSet X Y`. -/
def uxSet (X Y : Finset (Fin 2 → ZMod 3)) : Finset (Fin 2 → ZMod 3) :=
  X.filter fun x ↦ ∃ y ∈ Y, x + y ∈ uniqSet X Y

/-- Elements `y ∈ Y` participating in at least one unique sum in `uniqSet X Y`. -/
def uySet (X Y : Finset (Fin 2 → ZMod 3)) : Finset (Fin 2 → ZMod 3) :=
  Y.filter fun y ↦ ∃ x ∈ X, x + y ∈ uniqSet X Y

/-- Upper bound on the size of any induced matching between `X` and `Y`. -/
def umCount (X Y : Finset (Fin 2 → ZMod 3)) : ℕ :=
  min (uniqSet X Y).card (min (uxSet X Y).card (uySet X Y).card)

/-- Number of elements of `Fin 2 → ZMod 3` omitted from `sumSet X Y`. -/
def missCount (X Y : Finset (Fin 2 → ZMod 3)) : ℕ :=
  9 - (sumSet X Y).card

theorem sumSet_def (X Y : Finset (Fin 2 → ZMod 3)) :
    sumSet X Y = (X ×ˢ Y).image fun p ↦ p.1 + p.2 := by rfl

theorem uniqSet_def (X Y : Finset (Fin 2 → ZMod 3)) :
    uniqSet X Y =
      Finset.univ.filter fun z ↦ ((X ×ˢ Y).filter fun p ↦ p.1 + p.2 = z).card = 1 := by rfl

theorem uxSet_def (X Y : Finset (Fin 2 → ZMod 3)) :
    uxSet X Y = X.filter fun x ↦ ∃ y ∈ Y, x + y ∈ uniqSet X Y := by rfl

theorem uySet_def (X Y : Finset (Fin 2 → ZMod 3)) :
    uySet X Y = Y.filter fun y ↦ ∃ x ∈ X, x + y ∈ uniqSet X Y := by rfl

theorem umCount_def (X Y : Finset (Fin 2 → ZMod 3)) :
    umCount X Y = min (uniqSet X Y).card (min (uxSet X Y).card (uySet X Y).card) := by rfl

theorem missCount_def (X Y : Finset (Fin 2 → ZMod 3)) :
    missCount X Y = 9 - (sumSet X Y).card := by rfl

private lemma umCount_le_card_right (X Y : Finset (Fin 2 → ZMod 3)) : umCount X Y ≤ Y.card := by
  have hsub : uySet X Y ⊆ Y := Finset.filter_subset _ _
  have := Finset.card_le_card hsub
  rw [umCount]
  omega

private def any9Fn (f : Fin 9 → Bool) : Bool :=
  f 0 || f 1 || f 2 || f 3 || f 4 || f 5 || f 6 || f 7 || f 8

private lemma any9Fn_eq_true (f : Fin 9 → Bool) :
    any9Fn f = true ↔ ∃ y : Fin 9, f y = true := by
  constructor
  · intro h
    simp only [any9Fn, Bool.or_eq_true] at h
    rcases h with (((((((h | h) | h) | h) | h) | h) | h) | h) | h <;> exact ⟨_, h⟩
  · rintro ⟨y, hy⟩
    have hcases : y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3 ∨ y = 4 ∨
        y = 5 ∨ y = 6 ∨ y = 7 ∨ y = 8 :=
      (by decide : ∀ i : Fin 9, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨
        i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8) y
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [any9Fn, hy, Bool.true_or, Bool.or_true]

private lemma um1Count_eq (mx my mu : Mask9) (X Y U : Finset (Fin 2 → ZMod 3))
    (hX : ∀ i : Fin 9, mx.get i = true ↔ e9 i ∈ X)
    (hY : ∀ j : Fin 9, my.get j = true ↔ e9 j ∈ Y)
    (hU : ∀ z : Fin 9, mu.get z = true ↔ e9 z ∈ U) :
    (X.filter fun x ↦ ∃ y ∈ Y, x + y ∈ U).card = um1Count mx my mu := by
  have hbij : (X.filter fun x ↦ ∃ y ∈ Y, x + y ∈ U).card = (Finset.univ.filter fun x : Fin 9 ↦
      (mx.get x && any9Fn fun y ↦ my.get y && mu.get (add9F x y)) = true).card := by
    refine Finset.card_bij (fun x _ ↦ e9.symm x) (fun x hx ↦ ?_)
      (fun _ _ _ _ h ↦ e9.symm.injective h) (fun x hx ↦ ?_)
    · rw [Finset.mem_filter] at hx
      obtain ⟨y, hy, hxy⟩ := hx.2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Bool.and_eq_true _ _).mpr
        ⟨(hX _).mpr (by rw [e9.apply_symm_apply]; exact hx.1), (any9Fn_eq_true _).mpr ⟨e9.symm y,
          (Bool.and_eq_true _ _).mpr ⟨(hY _).mpr (by rw [e9.apply_symm_apply]; exact hy),
            (hU _).mpr (by simp only [add9F, e9.apply_symm_apply]; exact hxy)⟩⟩⟩⟩
    · rw [Finset.mem_filter, Bool.and_eq_true, any9Fn_eq_true] at hx
      obtain ⟨y, hyu⟩ := hx.2.2
      rw [Bool.and_eq_true] at hyu
      refine ⟨e9 x, Finset.mem_filter.mpr ⟨(hX x).mp hx.2.1, e9 y, (hY y).mp hyu.1, ?_⟩,
        e9.symm_apply_apply x⟩
      have hadd := (hU (add9F x y)).mp hyu.2
      rwa [add9F, e9.apply_symm_apply] at hadd
  rw [hbij, card_filter_fin9, fin_sum_univ_nine]
  simp only [any9Fn, add9F_eq_tab, add9Tab, row9, Mask9.get, um1Count, any9]
  rfl

private lemma checkPairM_sound (mx : Mask9) (X Y : Finset (Fin 2 → ZMod 3))
    (hX : ∀ i : Fin 9, mx.get i = true ↔ e9 i ∈ X) (hb2 : 2 ≤ Y.card)
    (hok : checkPairM mx X.card (Mask9.ofFun fun j ↦ decide (e9 j ∈ Y)) Y.card = true) :
    okCapPair X.card Y.card (umCount X Y) (missCount X Y) = true := by
  let my : Mask9 := Mask9.ofFun fun j ↦ decide (e9 j ∈ Y)
  have hY : ∀ j : Fin 9, my.get j = true ↔ e9 j ∈ Y := fun j ↦ by
    rw [Mask9.get_ofFun, decide_eq_true_eq]
  let repF (z : Fin 9) : ℕ := ((X ×ˢ Y).filter fun p ↦ p.1 + p.2 = e9 z).card
  have hrep_eq : ∀ z : Fin 9, repF z = ∑ x : Fin 9, b2n (mx.get x && my.get (sub9F z x)) := by
    intro z
    rw [← card_filter_fin9]
    refine Finset.card_bij (fun p _ ↦ e9.symm p.1) (fun p hp ↦ ?_) (fun p₁ h1 p₂ h2 heq ↦ ?_)
      (fun x hx ↦ ?_)
    · rw [Finset.mem_filter, Finset.mem_product] at hp
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Bool.and_eq_true _ _).mpr
        ⟨(hX _).mpr (by rw [e9.apply_symm_apply]; exact hp.1.1), (hY _).mpr ?_⟩⟩
      have hsum : add9F (e9.symm p.1) (e9.symm p.2) = z := by
        rw [add9F, e9.apply_symm_apply, e9.apply_symm_apply, hp.2, e9.symm_apply_apply]
      rw [← (add9F_eq_iff _ _ _).mp hsum, e9.apply_symm_apply]
      exact hp.1.2
    · rw [Finset.mem_filter] at h1 h2
      have hp1 : p₁.1 = p₂.1 := e9.symm.injective heq
      have hp2 : p₁.2 = p₂.2 := add_left_cancel (by rw [h1.2, ← h2.2, hp1])
      exact Prod.ext hp1 hp2
    · rw [Finset.mem_filter, Bool.and_eq_true] at hx
      refine ⟨(e9 x, e9 (sub9F z x)), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨(hX x).mp hx.2.1, (hY _).mp hx.2.2⟩, ?_⟩, e9.symm_apply_apply x⟩
      have hadd := congr_arg e9 ((add9F_eq_iff x (sub9F z x) z).mpr rfl)
      rwa [add9F, e9.apply_symm_apply] at hadd
  have hb2n : ¬ Y.card ≤ 1 := by omega
  have hmin : ∀ x y : ℕ, (bif Nat.ble x y then x else y) = min x y := fun x y ↦ by
    by_cases h : x ≤ y
    · simp only [Nat.ble_eq.mpr h, Bool.cond_true, min_eq_left h]
    · simp only [Bool.eq_false_iff.mpr (mt Nat.ble_eq.mp h), Bool.cond_false,
        min_eq_right (Nat.le_of_not_ge h)]
  have hor : ∀ p q : Bool, (p || q) = if p then true else q := fun p q ↦ by cases p <;> rfl
  dsimp only [checkPairM] at hok
  rw [show Nat.ble Y.card 1 = false from Bool.eq_false_iff.mpr (mt Nat.ble_eq.mp hb2n),
    Bool.false_or] at hok
  have hc_eq :
      repF 0 = cnt9 mx.b0 my.b0 mx.b1 my.b2 mx.b2 my.b1
        mx.b3 my.b6 mx.b4 my.b8 mx.b5 my.b7 mx.b6 my.b3 mx.b7 my.b5 mx.b8 my.b4 ∧
      repF 1 = cnt9 mx.b0 my.b1 mx.b1 my.b0 mx.b2 my.b2
        mx.b3 my.b7 mx.b4 my.b6 mx.b5 my.b8 mx.b6 my.b4 mx.b7 my.b3 mx.b8 my.b5 ∧
      repF 2 = cnt9 mx.b0 my.b2 mx.b1 my.b1 mx.b2 my.b0
        mx.b3 my.b8 mx.b4 my.b7 mx.b5 my.b6 mx.b6 my.b5 mx.b7 my.b4 mx.b8 my.b3 ∧
      repF 3 = cnt9 mx.b0 my.b3 mx.b1 my.b5 mx.b2 my.b4
        mx.b3 my.b0 mx.b4 my.b2 mx.b5 my.b1 mx.b6 my.b6 mx.b7 my.b8 mx.b8 my.b7 ∧
      repF 4 = cnt9 mx.b0 my.b4 mx.b1 my.b3 mx.b2 my.b5
        mx.b3 my.b1 mx.b4 my.b0 mx.b5 my.b2 mx.b6 my.b7 mx.b7 my.b6 mx.b8 my.b8 ∧
      repF 5 = cnt9 mx.b0 my.b5 mx.b1 my.b4 mx.b2 my.b3
        mx.b3 my.b2 mx.b4 my.b1 mx.b5 my.b0 mx.b6 my.b8 mx.b7 my.b7 mx.b8 my.b6 ∧
      repF 6 = cnt9 mx.b0 my.b6 mx.b1 my.b8 mx.b2 my.b7
        mx.b3 my.b3 mx.b4 my.b5 mx.b5 my.b4 mx.b6 my.b0 mx.b7 my.b2 mx.b8 my.b1 ∧
      repF 7 = cnt9 mx.b0 my.b7 mx.b1 my.b6 mx.b2 my.b8
        mx.b3 my.b4 mx.b4 my.b3 mx.b5 my.b5 mx.b6 my.b1 mx.b7 my.b0 mx.b8 my.b2 ∧
      repF 8 = cnt9 mx.b0 my.b8 mx.b1 my.b7 mx.b2 my.b6
        mx.b3 my.b5 mx.b4 my.b4 mx.b5 my.b3 mx.b6 my.b2 mx.b7 my.b1 mx.b8 my.b0 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals rw [hrep_eq, fin_sum_univ_nine]
    all_goals simp only [sub9F_eq_tab, sub9Tab, row9, Mask9.get, cnt9]
    all_goals rfl
  let c0 := repF 0; let c1 := repF 1; let c2 := repF 2
  let c3 := repF 3; let c4 := repF 4; let c5 := repF 5
  let c6 := repF 6; let c7 := repF 7; let c8 := repF 8
  have hsum_card : (sumSet X Y).card =
      b2n (0 < c0) + b2n (0 < c1) + b2n (0 < c2) + b2n (0 < c3) + b2n (0 < c4) +
      b2n (0 < c5) + b2n (0 < c6) + b2n (0 < c7) + b2n (0 < c8) := by
    have hbij : (sumSet X Y).card =
        (Finset.univ.filter fun z : Fin 9 ↦ decide (0 < repF z) = true).card := by
      refine Finset.card_bij (fun z _ ↦ e9.symm z) (fun z hz ↦ ?_)
        (fun _ _ _ _ h ↦ e9.symm.injective h) (fun z hz ↦ ?_)
      · obtain ⟨⟨x, y⟩, hxy, rfl⟩ := Finset.mem_image.mp hz
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, decide_eq_true (Finset.card_pos.mpr
          ⟨(x, y), by rw [Finset.mem_filter, e9.apply_symm_apply]; exact ⟨hxy, rfl⟩⟩)⟩
      · rw [Finset.mem_filter, decide_eq_true_eq] at hz
        obtain ⟨⟨x, y⟩, hxy⟩ := Finset.card_pos.mp hz.2
        rw [Finset.mem_filter] at hxy
        exact ⟨e9 z, Finset.mem_image.mpr ⟨(x, y), hxy.1, hxy.2⟩, e9.symm_apply_apply z⟩
    rw [hbij, card_filter_fin9 (fun z ↦ decide (0 < repF z)), fin_sum_univ_nine]
  have hmiss : missCount X Y =
      9 - (b2n (0 < c0) + b2n (0 < c1) + b2n (0 < c2) + b2n (0 < c3) + b2n (0 < c4) +
        b2n (0 < c5) + b2n (0 < c6) + b2n (0 < c7) + b2n (0 < c8)) := by
    rw [missCount, hsum_card]
  have huniq_card : (uniqSet X Y).card =
      b2n (c0 == 1) + b2n (c1 == 1) + b2n (c2 == 1) + b2n (c3 == 1) + b2n (c4 == 1) +
      b2n (c5 == 1) + b2n (c6 == 1) + b2n (c7 == 1) + b2n (c8 == 1) := by
    have hbij : (uniqSet X Y).card =
        (Finset.univ.filter fun z : Fin 9 ↦ (repF z == 1) = true).card :=
      Finset.card_bij (fun z _ ↦ e9.symm z)
        (fun z hz ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rw [beq_iff_eq]
          have hzf := (Finset.mem_filter.mp hz).2
          dsimp only [repF]; rwa [e9.apply_symm_apply]⟩)
        (fun _ _ _ _ h ↦ e9.symm.injective h)
        (fun z hz ↦ ⟨e9 z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          have := (Finset.mem_filter.mp hz).2
          rwa [beq_iff_eq] at this⟩, e9.symm_apply_apply z⟩)
    rw [hbij, card_filter_fin9 (fun z ↦ repF z == 1), fin_sum_univ_nine]
  let uMask : Mask9 := ⟨c0 == 1, c1 == 1, c2 == 1, c3 == 1, c4 == 1,
    c5 == 1, c6 == 1, c7 == 1, c8 == 1⟩
  have hu : ∀ z : Fin 9, uMask.get z = true ↔ e9 z ∈ uniqSet X Y := fun z ↦ by
    have hget : uMask.get z = (repF z == 1) := by fin_cases z <;> rfl
    rw [hget, beq_iff_eq]
    simp only [repF, uniqSet, Finset.mem_filter, Finset.mem_univ, true_and]
  have hux_eq : (uxSet X Y).card = um1Count mx my uMask :=
    um1Count_eq mx my uMask X Y (uniqSet X Y) hX hY hu
  have huy_eq : (uySet X Y).card = um1Count my mx uMask := by
    have huy_comm : uySet X Y = Y.filter fun y ↦ ∃ x ∈ X, y + x ∈ uniqSet X Y := by
      ext y; simp only [uySet, Finset.mem_filter, add_comm]
    rw [huy_comm]
    exact um1Count_eq my mx uMask Y X (uniqSet X Y) hY hX hu
  have hsub : ∀ x y : ℕ, Nat.sub x y = x - y := fun _ _ ↦ rfl
  have hble1 : ∀ c : ℕ, Nat.ble 1 c = decide (0 < c) := fun c ↦ by
    rw [Bool.eq_iff_iff, Nat.ble_eq, decide_eq_true_eq]; omega
  have hbeq1 : ∀ c : ℕ, Nat.beq c 1 = (c == 1) := fun _ ↦ rfl
  rw [← hc_eq.1, ← hc_eq.2.1, ← hc_eq.2.2.1, ← hc_eq.2.2.2.1, ← hc_eq.2.2.2.2.1,
    ← hc_eq.2.2.2.2.2.1, ← hc_eq.2.2.2.2.2.2.1, ← hc_eq.2.2.2.2.2.2.2.1,
    ← hc_eq.2.2.2.2.2.2.2.2] at hok
  dsimp only [checkUnpacked] at hok
  simp only [hble1, hbeq1, hmin, okCapPairB_eq, hor, sum9_eq, hsub] at hok
  rw [← huniq_card, ← hmiss] at hok
  change (if okCapPair X.card Y.card (min (uniqSet X Y).card Y.card) (missCount X Y) then true
    else if okCapPair X.card Y.card
        (min (min (uniqSet X Y).card Y.card) (um1Count mx my uMask))
        (missCount X Y) then true
    else okCapPair X.card Y.card
        (min (min (min (uniqSet X Y).card Y.card) (um1Count mx my uMask))
          (um1Count my mx uMask))
        (missCount X Y)) = true at hok
  rw [← hux_eq, ← huy_eq] at hok
  have hum_u0 : umCount X Y ≤ min (uniqSet X Y).card Y.card :=
    le_min (by rw [umCount]; exact min_le_left _ _) (umCount_le_card_right X Y)
  have hum_ux : umCount X Y ≤ (uxSet X Y).card := by
    rw [umCount]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hum_uy : umCount X Y ≤ (uySet X Y).card := by
    rw [umCount]; exact (min_le_right _ _).trans (min_le_right _ _)
  split_ifs at hok with h1 h2
  · exact okCapPair_mono hum_u0 le_rfl h1
  · exact okCapPair_mono (le_min hum_u0 hum_ux) le_rfl h2
  · exact okCapPair_mono (le_min (le_min hum_u0 hum_ux) hum_uy) le_rfl hok

private lemma umCount_missCount_affine_eq {X X' Y Y' : Finset (Fin 2 → ZMod 3)}
    (L : (Fin 2 → ZMod 3) ≃+ (Fin 2 → ZMod 3)) (v : Fin 2 → ZMod 3)
    (hX : X = X'.image fun x' ↦ L x' + v) (hY : Y' = Y.image L.symm) :
    Y'.card = Y.card ∧ umCount X Y = umCount X' Y' ∧ missCount X Y = missCount X' Y' := by
  have hYc : Y'.card = Y.card := hY ▸ Finset.card_image_of_injective _ L.symm.injective
  have hrep : ∀ z : Fin 2 → ZMod 3,
      ((X ×ˢ Y).filter fun p ↦ p.1 + p.2 = L z + v).card =
        ((X' ×ˢ Y').filter fun p ↦ p.1 + p.2 = z).card := fun z ↦ by
    refine Finset.card_bij (fun p _ ↦ (L.symm (p.1 - v), L.symm p.2))
      (fun p hp ↦ ?_) (fun p₁ _ p₂ _ h ↦ ?_) (fun p' hp' ↦ ?_)
    · rw [Finset.mem_filter, Finset.mem_product, hX, Finset.mem_image] at hp
      obtain ⟨⟨x', hx', hxv⟩, hp2⟩ := hp.1
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_,
        hY ▸ Finset.mem_image.mpr ⟨p.2, hp2, rfl⟩⟩, ?_⟩
      · rw [← hxv, add_sub_cancel_right, L.symm_apply_apply]; exact hx'
      · have : p.1 - v + p.2 = L z := by rw [sub_add_eq_add_sub, hp.2, add_sub_cancel_right]
        rw [← map_add, this, L.symm_apply_apply]
    · have h1 : p₁.1 = p₂.1 := by
        have := L.symm.injective (congr_arg Prod.fst h); exact sub_left_injective this
      exact Prod.ext h1 (L.symm.injective (congr_arg Prod.snd h))
    · rw [Finset.mem_filter, Finset.mem_product] at hp'
      obtain ⟨hx', hy'⟩ := hp'.1
      rw [hY, Finset.mem_image] at hy'
      obtain ⟨y, hy, hy_eq⟩ := hy'
      refine ⟨(L p'.1 + v, y), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨hX ▸ Finset.mem_image.mpr ⟨p'.1, hx', rfl⟩, hy⟩, ?_⟩,
        Prod.ext (by rw [add_sub_cancel_right, L.symm_apply_apply]) hy_eq⟩
      calc (L p'.1 + v) + y = L p'.1 + L (L.symm y) + v := by rw [L.apply_symm_apply]; abel
        _ = L (p'.1 + p'.2) + v := by rw [← hy_eq, map_add]
        _ = L z + v := by rw [hp'.2]
  have hsum_eq : (sumSet X Y).card = (sumSet X' Y').card := by
    refine Finset.card_bij (fun w _ ↦ L.symm (w - v)) (fun w hw ↦ ?_)
      (fun _ _ _ _ h ↦ sub_left_injective (L.symm.injective h)) (fun z hz ↦ ?_)
    · obtain ⟨⟨x, y⟩, hxy, rfl⟩ := Finset.mem_image.mp hw
      rw [Finset.mem_product, hX, Finset.mem_image] at hxy
      obtain ⟨x', hx', hxv⟩ := hxy.1
      refine Finset.mem_image.mpr ⟨(x', L.symm y), Finset.mem_product.mpr
        ⟨hx', hY ▸ Finset.mem_image.mpr ⟨y, hxy.2, rfl⟩⟩, ?_⟩
      calc x' + L.symm y = L.symm (L x' + y) := by rw [map_add, L.symm_apply_apply]
        _ = L.symm ((L x' + v) + y - v) := by congr 1; abel
        _ = L.symm (x + y - v) := by rw [hxv]
    · obtain ⟨⟨x', y'⟩, hxy', rfl⟩ := Finset.mem_image.mp hz
      rw [Finset.mem_product] at hxy'
      obtain ⟨y, hy, hy_eq⟩ := Finset.mem_image.mp (hY ▸ hxy'.2)
      refine ⟨L x' + v + y, Finset.mem_image.mpr ⟨(L x' + v, y), Finset.mem_product.mpr
        ⟨hX ▸ Finset.mem_image.mpr ⟨x', hxy'.1, rfl⟩, hy⟩, rfl⟩, ?_⟩
      calc L.symm (L x' + v + y - v) = L.symm (L x' + y) := by congr 1; abel
        _ = x' + y' := by rw [map_add, L.symm_apply_apply, hy_eq]
  have huniq : uniqSet X Y = (uniqSet X' Y').image fun z ↦ L z + v := by
    ext w
    rw [uniqSet, Finset.mem_filter, Finset.mem_image]
    constructor
    · intro ⟨_, hw⟩
      refine ⟨L.symm (w - v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
        by rw [L.apply_symm_apply, sub_add_cancel]⟩
      rw [← hrep, L.apply_symm_apply, sub_add_cancel]; exact hw
    · rintro ⟨z, hz, rfl⟩
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [hrep]; exact (Finset.mem_filter.mp hz).2
  have hux : uxSet X Y = (uxSet X' Y').image fun x' ↦ L x' + v := by
    ext w
    simp only [uxSet, Finset.mem_filter, Finset.mem_image, huniq]
    constructor
    · rintro ⟨hwX, y, hyY, z, hz, hwy⟩
      obtain ⟨x', hx', rfl⟩ := Finset.mem_image.mp (hX ▸ hwX)
      refine ⟨x', ⟨hx', L.symm y, hY ▸ Finset.mem_image.mpr ⟨y, hyY, rfl⟩, ?_⟩, rfl⟩
      have hzeq : x' + L.symm y = z := L.injective (by
        rw [map_add, L.apply_symm_apply]
        exact add_right_cancel (b := v) (by
          calc L x' + y + v = L x' + v + y := by abel
            _ = L z + v := hwy.symm))
      rwa [hzeq]
    · rintro ⟨x', ⟨hx', y', hy', hyu⟩, rfl⟩
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp (hY ▸ hy')
      refine ⟨hX ▸ Finset.mem_image.mpr ⟨x', hx', rfl⟩, y, hy, x' + L.symm y, hyu, ?_⟩
      rw [map_add, L.apply_symm_apply]; abel
  have huy : uySet X Y = (uySet X' Y').image L := by
    ext w
    simp only [uySet, Finset.mem_filter, Finset.mem_image, huniq]
    constructor
    · rintro ⟨hwY, x, hxX, z, hz, hxy⟩
      obtain ⟨x', hx', rfl⟩ := Finset.mem_image.mp (hX ▸ hxX)
      refine ⟨L.symm w, ⟨hY ▸ Finset.mem_image.mpr ⟨w, hwY, rfl⟩, x', hx', ?_⟩,
        L.apply_symm_apply w⟩
      have hzeq : x' + L.symm w = z := L.injective (by
        rw [map_add, L.apply_symm_apply]
        exact add_right_cancel (b := v) (by
          calc L x' + w + v = L x' + v + w := by abel
            _ = L z + v := hxy.symm))
      rwa [hzeq]
    · rintro ⟨y', ⟨hy', x', hx', hxu⟩, rfl⟩
      obtain ⟨y, hy, hyw⟩ := Finset.mem_image.mp (hY ▸ hy')
      refine ⟨by rw [← hyw, L.apply_symm_apply]; exact hy, L x' + v,
        hX ▸ Finset.mem_image.mpr ⟨x', hx', rfl⟩, x' + y', hxu, ?_⟩
      rw [map_add]; abel
  have hinjLv : Function.Injective fun a ↦ L a + v := fun a b h ↦ L.injective (add_right_cancel h)
  have huc1 : (uniqSet X Y).card = (uniqSet X' Y').card := by
    rw [huniq, Finset.card_image_of_injective _ hinjLv]
  have huc2 : (uxSet X Y).card = (uxSet X' Y').card := by
    rw [hux, Finset.card_image_of_injective _ hinjLv]
  have huc3 : (uySet X Y).card = (uySet X' Y').card := by
    rw [huy, Finset.card_image_of_injective _ L.injective]
  exact ⟨hYc, by simp only [umCount, huc1, huc2, huc3], by simp only [missCount, hsum_eq]⟩

private lemma zmod3_two_smul (v : Fin 2 → ZMod 3) : (2 : ZMod 3) • v = -v := by
  rw [show (2 : ZMod 3) = -1 by decide, neg_smul, one_smul]

private noncomputable def mkBasis2 (v₀ v₁ : Fin 2 → ZMod 3)
    (hv₀ : v₀ ≠ 0) (hv₁ : v₁ ∉ ({0, v₀, -v₀} : Finset (Fin 2 → ZMod 3))) :
    (Fin 2 → ZMod 3) ≃+ (Fin 2 → ZMod 3) :=
  let f : (Fin 2 → ZMod 3) →+ (Fin 2 → ZMod 3) :=
    { toFun := fun t ↦ t 0 • v₀ + t 1 • v₁
      map_zero' := by simp only [Pi.zero_apply, zero_smul, add_zero]
      map_add' := fun x y ↦ by simp only [Pi.add_apply, add_smul]; abel }
  have hfinj : Function.Injective f := fun x y h ↦ by
    have hsub : f (x - y) = 0 := by rw [map_sub, h, sub_self]
    have ht : (x - y) 0 • v₀ + (x - y) 1 • v₁ = 0 := hsub
    have hz3 : ∀ c : ZMod 3, c = 0 ∨ c = 1 ∨ c = 2 := by decide
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv₁
    have ht0 : x - y = 0 := by
      rcases hz3 ((x - y) 0) with c0 | c0 | c0 <;> rcases hz3 ((x - y) 1) with c1 | c1 | c1
      · ext i; fin_cases i <;> assumption
      all_goals simp only [c0, c1, zero_smul, one_smul, zmod3_two_smul, zero_add, add_zero] at ht
      · exact absurd ht hv₁.1
      · exact absurd (neg_eq_zero.mp ht) hv₁.1
      · exact absurd ht hv₀
      · exact absurd (eq_neg_of_add_eq_zero_right ht) hv₁.2.2
      · exact absurd (sub_eq_zero.mp (by rw [sub_eq_add_neg]; exact ht)).symm hv₁.2.1
      · exact absurd (neg_eq_zero.mp ht) hv₀
      · exact absurd (eq_of_sub_eq_zero (by rw [sub_eq_add_neg, add_comm, ht])) hv₁.2.1
      · exact absurd (neg_injective (eq_neg_of_add_eq_zero_right ht)) hv₁.2.2
    exact sub_eq_zero.mp ht0
  AddEquiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hfinj, rfl⟩)

private lemma mkBasis2_apply (v₀ v₁ : Fin 2 → ZMod 3)
    (hv₀ : v₀ ≠ 0) (hv₁ : v₁ ∉ ({0, v₀, -v₀} : Finset (Fin 2 → ZMod 3)))
    (t : Fin 2 → ZMod 3) :
    mkBasis2 v₀ v₁ hv₀ hv₁ t = t 0 • v₀ + t 1 • v₁ := rfl

private lemma exists_addEquiv_basis (v₀ v₁ : Fin 2 → ZMod 3)
    (hv₀ : v₀ ≠ 0) (hv₁ : v₁ ∉ ({0, v₀, -v₀} : Finset (Fin 2 → ZMod 3))) :
    ∃ L : (Fin 2 → ZMod 3) ≃+ (Fin 2 → ZMod 3), ∀ t, L t = t 0 • v₀ + t 1 • v₁ :=
  ⟨mkBasis2 v₀ v₁ hv₀ hv₁, mkBasis2_apply v₀ v₁ hv₀ hv₁⟩

private lemma basis_eval_add_eq_iff {L : (Fin 2 → ZMod 3) ≃+ (Fin 2 → ZMod 3)}
    {v₀ v₁ : Fin 2 → ZMod 3} (hL : ∀ s, L s = s 0 • v₀ + s 1 • v₁)
    {u x : Fin 2 → ZMod 3} (t t₀ : Fin 2 → ZMod 3)
    (hx : t₀ 0 • v₀ + t₀ 1 • v₁ + u = x) :
    L t + u = x ↔ t = t₀ := by
  rw [← hx, ← hL t₀, add_left_inj, L.injective.eq_iff]

private lemma basis_eval_add_eq_iff_01 {L : (Fin 2 → ZMod 3) ≃+ (Fin 2 → ZMod 3)}
    {v₀ v₁ : Fin 2 → ZMod 3} (hL : ∀ s, L s = s 0 • v₀ + s 1 • v₁)
    (u t : Fin 2 → ZMod 3) :
    (L t + u = u ↔ t = ![0, 0]) ∧
    (L t + u = u + v₀ ↔ t = ![1, 0]) ∧
    (L t + u = u + v₁ ↔ t = ![0, 1]) ∧
    (L t + u = u + (v₀ + v₁) ↔ t = ![1, 1]) ∧
    (L t + u = u + (-v₀) ↔ t = ![2, 0]) := by
  refine ⟨basis_eval_add_eq_iff hL t ![0, 0]
      (by simp only [Matrix.cons_val_zero, Matrix.cons_val_one, zero_smul, add_zero, zero_add]),
    basis_eval_add_eq_iff hL t ![1, 0] (by
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_smul, zero_smul, add_zero]
      exact add_comm _ u),
    basis_eval_add_eq_iff hL t ![0, 1] (by
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, zero_smul, one_smul, zero_add]
      exact add_comm _ u),
    basis_eval_add_eq_iff hL t ![1, 1] (by
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_smul]; exact add_comm _ u),
    basis_eval_add_eq_iff hL t ![2, 0] (by
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, zmod3_two_smul, zero_smul, add_zero]
      exact add_comm _ u)⟩

private lemma exists_notin_line (v₀ : Fin 2 → ZMod 3) :
    ∃ w : Fin 2 → ZMod 3, w ∉ ({0, v₀, -v₀} : Finset (Fin 2 → ZMod 3)) := by
  by_contra h; push Not at h
  have hle := Finset.card_le_card (fun w _ ↦ h w : Finset.univ ⊆ ({0, v₀, -v₀} : Finset _))
  have huniv : (Finset.univ : Finset (Fin 2 → ZMod 3)).card = 9 := by
    rw [Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]; norm_num
  have h3 : ({0, v₀, -v₀} : Finset (Fin 2 → ZMod 3)).card ≤ 3 := Finset.card_le_three
  omega

private lemma zmod3_fin2_q_cases (t : Fin 2 → ZMod 3)
    (h00 : t ≠ ![0, 0]) (h10 : t ≠ ![1, 0]) (h01 : t ≠ ![0, 1])
    (h20 : t ≠ ![2, 0]) (h02 : t ≠ ![0, 2]) (h22 : t ≠ ![2, 2]) :
    t = ![1, 1] ∨ t = ![1, 2] ∨ t = ![2, 1] := by
  have hz3 : ∀ c : ZMod 3, c = 0 ∨ c = 1 ∨ c = 2 := by decide
  have ht : t = ![t 0, t 1] := by ext i; fin_cases i <;> rfl
  rcases hz3 (t 0) with c0 | c0 | c0 <;> rcases hz3 (t 1) with c1 | c1 | c1
  · exact absurd (by rw [ht, c0, c1]) h00
  · exact absurd (by rw [ht, c0, c1]) h01
  · exact absurd (by rw [ht, c0, c1]) h02
  · exact absurd (by rw [ht, c0, c1]) h10
  · exact Or.inl (by rw [ht, c0, c1])
  · exact Or.inr (Or.inl (by rw [ht, c0, c1]))
  · exact absurd (by rw [ht, c0, c1]) h20
  · exact Or.inr (Or.inr (by rw [ht, c0, c1]))
  · exact absurd (by rw [ht, c0, c1]) h22

private lemma m510_get_false (i : Fin 9) : m510.get i = false ↔ e9 i = 0 := by
  fin_cases i <;> decide

private lemma m502_get_false (i : Fin 9) :
    m502.get i = false ↔ e9 i = ![0, 0] ∨ e9 i = ![1, 0] := by
  fin_cases i <;> decide

private lemma m438_get_false (i : Fin 9) :
    m438.get i = false ↔ e9 i = ![0, 0] ∨ e9 i = ![1, 0] ∨ e9 i = ![2, 0] := by
  fin_cases i <;> decide

private lemma m500_get_false (i : Fin 9) :
    m500.get i = false ↔ e9 i = ![0, 0] ∨ e9 i = ![1, 0] ∨ e9 i = ![0, 1] := by
  fin_cases i <;> decide

private lemma m436_get_false (i : Fin 9) :
    m436.get i = false ↔
      e9 i = ![0, 0] ∨ e9 i = ![1, 0] ∨ e9 i = ![2, 0] ∨ e9 i = ![0, 1] := by
  fin_cases i <;> decide

private lemma m484_get_false (i : Fin 9) :
    m484.get i = false ↔
      e9 i = ![0, 0] ∨ e9 i = ![1, 0] ∨ e9 i = ![0, 1] ∨ e9 i = ![1, 1] := by
  fin_cases i <;> decide

private lemma m484_case {X U : Finset (Fin 2 → ZMod 3)} {u₀ a b c : Fin 2 → ZMod 3}
    (hX_from_U : ∀ (L : (Fin 2 → ZMod 3) ≃+ (Fin 2 → ZMod 3)) (v : Fin 2 → ZMod 3) (m : Mask9),
      (∀ i : Fin 9, m.get i = false ↔ L (e9 i) + v ∈ U) →
      X = (Finset.univ.filter fun i : Fin 9 ↦ m.get i = true).image (fun i ↦ L (e9 i) + v))
    (hU_full : ∀ x : Fin 2 → ZMod 3, x ∈ U ↔
      x = u₀ ∨ x = u₀ + a ∨ x = u₀ + b ∨ x = u₀ + c)
    (ha0 : a ≠ 0) (hb_lin : b ∉ ({0, a, -a} : Finset (Fin 2 → ZMod 3))) (hc_eq : c = a + b) :
    ∃ (L : (Fin 2 → ZMod 3) ≃+ (Fin 2 → ZMod 3)) (v : Fin 2 → ZMod 3),
      ∃ m ∈ ([m510, m502, m438, m500, m436, m484] : List Mask9),
        X = (Finset.univ.filter fun i : Fin 9 ↦ m.get i = true).image
          (fun i ↦ L (e9 i) + v) := by
  obtain ⟨L, hL⟩ := exists_addEquiv_basis a b ha0 hb_lin
  refine ⟨L, u₀, m484, by simp only [List.mem_cons, true_or, or_true],
    hX_from_U L u₀ m484 fun i ↦ ?_⟩
  have hUmem : ∀ t : Fin 2 → ZMod 3, L t + u₀ ∈ U ↔
      t = ![0, 0] ∨ t = ![1, 0] ∨ t = ![0, 1] ∨ t = ![1, 1] := fun t ↦ by
    obtain ⟨e0, e1, e2, e3, -⟩ := basis_eval_add_eq_iff_01 hL u₀ t
    rw [hU_full, hc_eq, e0, e1, e2, e3]
  rw [hUmem]
  exact m484_get_false i

private lemma affine_rep_of_card_ge_five_le_eight {X : Finset (Fin 2 → ZMod 3)}
    (h5 : 5 ≤ X.card) (h8 : X.card ≤ 8) :
    ∃ (L : (Fin 2 → ZMod 3) ≃+ (Fin 2 → ZMod 3)) (v : Fin 2 → ZMod 3),
      ∃ m ∈ ([m510, m502, m438, m500, m436, m484] : List Mask9),
        X = (Finset.univ.filter fun i : Fin 9 ↦ m.get i = true).image (fun i ↦ L (e9 i) + v) := by
  let U : Finset (Fin 2 → ZMod 3) := Finset.univ \ X
  have huniv9 : (Finset.univ : Finset (Fin 2 → ZMod 3)).card = 9 := by
    rw [Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]; norm_num
  have hUcard : U.card = 9 - X.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), huniv9]
  have hX_from_U : ∀ (L : (Fin 2 → ZMod 3) ≃+ (Fin 2 → ZMod 3)) (v : Fin 2 → ZMod 3) (m : Mask9),
      (∀ i : Fin 9, m.get i = false ↔ L (e9 i) + v ∈ U) →
      X = (Finset.univ.filter fun i : Fin 9 ↦ m.get i = true).image (fun i ↦ L (e9 i) + v) := by
    intro L v m hm
    ext w
    have hbij : ∃ i : Fin 9, L (e9 i) + v = w :=
      ⟨e9.symm (L.symm (w - v)), by rw [e9.apply_symm_apply, L.apply_symm_apply, sub_add_cancel]⟩
    obtain ⟨i, rfl⟩ := hbij
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hw
      refine ⟨i, Bool.eq_true_of_not_eq_false fun hf ↦ ?_, rfl⟩
      exact (Finset.mem_sdiff.mp ((hm i).mp hf)).2 hw
    · rintro ⟨j, hj, hij⟩
      have he : j = i := e9.injective (L.injective (add_right_cancel hij))
      subst he
      by_contra hnx
      have hU : L (e9 j) + v ∈ U := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnx⟩
      have hf := (hm j).mpr hU
      rw [hj] at hf; cases hf
  rcases (by omega : U.card = 1 ∨ U.card = 2 ∨ U.card = 3 ∨ U.card = 4) with
    hU1 | hU2 | hU3 | hU4
  · obtain ⟨u₀, hu₀⟩ := Finset.card_eq_one.mp hU1
    refine ⟨AddEquiv.refl _, u₀, m510, List.mem_cons_self,
      hX_from_U _ _ m510 fun i ↦ ?_⟩
    rw [hu₀, Finset.mem_singleton, AddEquiv.refl_apply, add_eq_right]
    exact m510_get_false i
  · obtain ⟨u₀, u₁, h01, hu⟩ := Finset.card_eq_two.mp hU2
    let d₁ := u₁ - u₀
    have hd1 : d₁ ≠ 0 := sub_ne_zero.mpr h01.symm
    obtain ⟨d₂, hd2⟩ := exists_notin_line d₁
    obtain ⟨L, hL⟩ := exists_addEquiv_basis d₁ d₂ hd1 hd2
    have hu1 : u₁ = u₀ + d₁ := by dsimp only [d₁]; abel
    refine ⟨L, u₀, m502, List.mem_cons.mpr (Or.inr List.mem_cons_self),
      hX_from_U L u₀ m502 fun i ↦ ?_⟩
    have hUmem : ∀ t : Fin 2 → ZMod 3, L t + u₀ ∈ U ↔ t = ![0, 0] ∨ t = ![1, 0] := fun t ↦ by
      obtain ⟨e0, e1, -, -, -⟩ := basis_eval_add_eq_iff_01 hL u₀ t
      rw [hu, Finset.mem_insert, Finset.mem_singleton, hu1, e0, e1]
    rw [hUmem]
    exact m502_get_false i
  · obtain ⟨u₀, u₁, u₂, h01, h02, h12, hu⟩ := Finset.card_eq_three.mp hU3
    let d₁ := u₁ - u₀; let d₂ := u₂ - u₀
    have hd1 : d₁ ≠ 0 := sub_ne_zero.mpr h01.symm
    have hd2_0 : d₂ ≠ 0 := sub_ne_zero.mpr h02.symm
    have hd12 : d₂ ≠ d₁ := fun h ↦ h12 (sub_left_injective h).symm
    have hu1 : u₁ = u₀ + d₁ := by dsimp only [d₁]; abel
    by_cases hcol : d₂ = -d₁
    · obtain ⟨w, hw⟩ := exists_notin_line d₁
      obtain ⟨L, hL⟩ := exists_addEquiv_basis d₁ w hd1 hw
      have hu2 : u₂ = u₀ + (-d₁) := by rw [← hcol]; dsimp only [d₂]; abel
      refine ⟨L, u₀, m438,
        List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr List.mem_cons_self))),
        hX_from_U L u₀ m438 fun i ↦ ?_⟩
      have hUmem : ∀ t : Fin 2 → ZMod 3, L t + u₀ ∈ U ↔
          t = ![0, 0] ∨ t = ![1, 0] ∨ t = ![2, 0] := fun t ↦ by
        obtain ⟨e0, e1, -, -, e4⟩ := basis_eval_add_eq_iff_01 hL u₀ t
        rw [hu, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton, hu1, hu2, e0, e1, e4]
      rw [hUmem]
      exact m438_get_false i
    · have hd2_mem : d₂ ∉ ({0, d₁, -d₁} : Finset (Fin 2 → ZMod 3)) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨hd2_0, hd12, hcol⟩
      obtain ⟨L, hL⟩ := exists_addEquiv_basis d₁ d₂ hd1 hd2_mem
      have hu2 : u₂ = u₀ + d₂ := by dsimp only [d₂]; abel
      refine ⟨L, u₀, m500,
        List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr
          (Or.inr List.mem_cons_self))))),
        hX_from_U L u₀ m500 fun i ↦ ?_⟩
      have hUmem : ∀ t : Fin 2 → ZMod 3, L t + u₀ ∈ U ↔
          t = ![0, 0] ∨ t = ![1, 0] ∨ t = ![0, 1] := fun t ↦ by
        obtain ⟨e0, e1, e2, -, -⟩ := basis_eval_add_eq_iff_01 hL u₀ t
        rw [hu, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton, hu1, hu2, e0, e1, e2]
      rw [hUmem]
      exact m500_get_false i
  · by_cases hline : ∃ a ∈ U, ∃ b ∈ U, ∃ c ∈ U, a ≠ b ∧ a + b + c = 0
    · obtain ⟨a, ha, b, hb, c, hc, hab, hsum⟩ := hline
      have hbc : b ≠ c := fun h ↦ hab (by
        rw [h] at hsum
        calc a = (a + c + c) + c - (c + c + c) := by abel
          _ = b := by rw [hsum, zmod3_add_self_self_2, zero_add, sub_zero, h])
      have hac : a ≠ c := fun h ↦ hab (by
        rw [← h] at hsum
        calc a = (a + a + a) - (a + b + a) + b := by abel
          _ = b := by rw [zmod3_add_self_self_2, hsum, sub_zero, zero_add])
      have h3sub : ({a, b, c} : Finset (Fin 2 → ZMod 3)) ⊆ U := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> assumption
      have h3card : ({a, b, c} : Finset (Fin 2 → ZMod 3)).card = 3 := by
        rw [Finset.card_insert_of_notMem
            (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hab, hac⟩),
          Finset.card_insert_of_notMem (by simp only [Finset.mem_singleton]; exact hbc),
          Finset.card_singleton]
      have hrem1 : (U \ {a, b, c}).card = 1 := by
        rw [Finset.card_sdiff_of_subset h3sub, hU4, h3card]
      obtain ⟨d, hd⟩ := Finset.card_eq_one.mp hrem1
      have hdn : d ∉ ({a, b, c} : Finset (Fin 2 → ZMod 3)) :=
        (Finset.mem_sdiff.mp (hd ▸ Finset.mem_singleton_self d)).2
      have hU_eq : U = {a, b, c, d} := by
        rw [← Finset.union_eq_left.mpr h3sub, ← Finset.sdiff_union_self_eq_union]
        ext x; simp only [Finset.mem_union, hd, Finset.mem_singleton, Finset.mem_insert]; tauto
      let d₁ := b - a; let d₂ := d - a
      have hd1 : d₁ ≠ 0 := sub_ne_zero.mpr hab.symm
      have hca_eq : c - a = -d₁ := by
        dsimp only [d₁]
        calc c - a = (c - a) + (a + a + a) - (a + b + c) := by
              rw [hsum, zmod3_add_self_self_2, add_zero, sub_zero]
          _ = -(b - a) := by abel
      have hd2_mem : d₂ ∉ ({0, d₁, -d₁} : Finset (Fin 2 → ZMod 3)) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        refine ⟨sub_ne_zero.mpr fun he ↦ hdn (by simp only [Finset.mem_insert, he, true_or]),
          fun h ↦ hdn (by rw [sub_left_injective h]
                          simp only [Finset.mem_insert, true_or, or_true]),
          fun h ↦ hdn (by rw [← hca_eq] at h; rw [sub_left_injective h]
                          simp only [Finset.mem_insert, Finset.mem_singleton, or_true])⟩
      obtain ⟨L, hL⟩ := exists_addEquiv_basis d₁ d₂ hd1 hd2_mem
      have hb_eq : b = a + d₁ := by dsimp only [d₁]; abel
      have hc_eq : c = a + (-d₁) := by rw [← hca_eq]; abel
      have hd_eq : d = a + d₂ := by dsimp only [d₂]; abel
      refine ⟨L, a, m436, by simp only [List.mem_cons, true_or, or_true],
        hX_from_U L a m436 fun i ↦ ?_⟩
      have hUmem : ∀ t : Fin 2 → ZMod 3, L t + a ∈ U ↔
          t = ![0, 0] ∨ t = ![1, 0] ∨ t = ![2, 0] ∨ t = ![0, 1] := fun t ↦ by
        obtain ⟨e0, e1, e2, -, e4⟩ := basis_eval_add_eq_iff_01 hL a t
        rw [hU_eq, Finset.mem_insert, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton,
          hb_eq, hc_eq, hd_eq, e0, e1, e4, e2]
      rw [hUmem]
      exact m436_get_false i
    · push Not at hline
      obtain ⟨u₀, hu₀⟩ := Finset.card_pos.mp (by omega : 0 < U.card)
      let U₁ := U.image (· - u₀)
      have hU₁_card : U₁.card = 4 :=
        (Finset.card_image_of_injective U (sub_left_injective)).trans hU4
      have h0_mem : (0 : Fin 2 → ZMod 3) ∈ U₁ := Finset.mem_image.mpr ⟨u₀, hu₀, sub_self u₀⟩
      have hcap₁ : ∀ a ∈ U₁, ∀ b ∈ U₁, ∀ c ∈ U₁, a ≠ b → a + b + c ≠ 0 := by
        intro a ha b hb c hc hab hsum
        obtain ⟨a', ha', rfl⟩ := Finset.mem_image.mp ha
        obtain ⟨b', hb', rfl⟩ := Finset.mem_image.mp hb
        obtain ⟨c', hc', rfl⟩ := Finset.mem_image.mp hc
        apply hline a' ha' b' hb' c' hc' (fun h ↦ hab (congr_arg (· - u₀) h))
        calc a' + b' + c' = (a' - u₀) + (b' - u₀) + (c' - u₀) + (u₀ + u₀ + u₀) := by abel
          _ = 0 := by rw [hsum, zmod3_add_self_self_2, add_zero]
      obtain ⟨u₁, u₂, u₃, h12, h13, h23, hU₁_eq⟩ := Finset.card_eq_three.mp
        (by rw [Finset.card_erase_of_mem h0_mem, hU₁_card] : (U₁.erase 0).card = 3)
      have hmem : ∀ x ∈ U₁.erase 0, x ≠ 0 ∧ x ∈ U₁ := fun x hx ↦ Finset.mem_erase.mp hx
      have ⟨hu1_0, hu1_m⟩ := hmem u₁ (by rw [hU₁_eq]; exact Finset.mem_insert_self _ _)
      have ⟨hu2_0, hu2_m⟩ := hmem u₂
        (by rw [hU₁_eq]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      have ⟨hu3_0, hu3_m⟩ := hmem u₃
        (by rw [hU₁_eq]; simp only [Finset.mem_insert, Finset.mem_singleton, or_true])
      have hU₁_full : U₁ = {0, u₁, u₂, u₃} := by rw [← Finset.insert_erase h0_mem, hU₁_eq]
      have hU_full : ∀ x : Fin 2 → ZMod 3, x ∈ U ↔
          x = u₀ ∨ x = u₀ + u₁ ∨ x = u₀ + u₂ ∨ x = u₀ + u₃ := fun x ↦ by
        have hx : x ∈ U ↔ x - u₀ ∈ U₁ := ⟨fun h ↦ Finset.mem_image.mpr ⟨x, h, rfl⟩,
          fun h ↦ by obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp h
                     rwa [← sub_left_injective hyx]⟩
        rw [hx, hU₁_full]
        simp only [Finset.mem_insert, Finset.mem_singleton, sub_eq_iff_eq_add, zero_add]
        rw [add_comm u₁ u₀, add_comm u₂ u₀, add_comm u₃ u₀]
      have h12_lin : u₂ ∉ ({0, u₁, -u₁} : Finset (Fin 2 → ZMod 3)) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        refine ⟨hu2_0, h12.symm, fun h ↦ hcap₁ 0 h0_mem u₁ hu1_m u₂ hu2_m hu1_0.symm
          (by rw [zero_add, h, add_neg_cancel])⟩
      obtain ⟨T, hT⟩ := exists_addEquiv_basis u₁ u₂ hu1_0 h12_lin
      let q := T.symm u₃
      have hTq : q 0 • u₁ + q 1 • u₂ = u₃ := by rw [← hT q, T.apply_symm_apply u₃]
      have hev : ∀ c0 c1 : ZMod 3,
          (![c0, c1] 0 • u₁ + ![c0, c1] 1 • u₂) = c0 • u₁ + c1 • u₂ := fun _ _ ↦ rfl
      have hq00 : q ≠ ![0, 0] := fun h ↦ hu3_0 (by
        rw [h, hev, zero_smul, zero_smul, add_zero] at hTq; exact hTq.symm)
      have hq10 : q ≠ ![1, 0] := fun h ↦ h13.symm (by
        rw [h, hev, one_smul, zero_smul, add_zero] at hTq; exact hTq.symm)
      have hq01 : q ≠ ![0, 1] := fun h ↦ h23.symm (by
        rw [h, hev, zero_smul, one_smul, zero_add] at hTq; exact hTq.symm)
      have hq20 : q ≠ ![2, 0] := fun h ↦ hcap₁ 0 h0_mem u₁ hu1_m u₃ hu3_m hu1_0.symm (by
        rw [h, hev, zmod3_two_smul, zero_smul, add_zero] at hTq
        rw [zero_add, ← hTq, add_neg_cancel])
      have hq02 : q ≠ ![0, 2] := fun h ↦ hcap₁ 0 h0_mem u₂ hu2_m u₃ hu3_m hu2_0.symm (by
        rw [h, hev, zmod3_two_smul, zero_smul, zero_add] at hTq
        rw [zero_add, ← hTq, add_neg_cancel])
      have hq22 : q ≠ ![2, 2] := fun h ↦ hcap₁ u₁ hu1_m u₂ hu2_m u₃ hu3_m h12 (by
        rw [h, hev, zmod3_two_smul, zmod3_two_smul] at hTq; rw [← hTq]; abel)
      rcases zmod3_fin2_q_cases q hq00 hq10 hq01 hq20 hq02 hq22 with hq | hq | hq
      · have hu3_eq : u₃ = u₁ + u₂ := by
          rw [hq, hev, one_smul, one_smul] at hTq; exact hTq.symm
        exact m484_case hX_from_U hU_full hu1_0 h12_lin hu3_eq
      · have hu1_eq : u₁ = u₂ + u₃ := by
          rw [hq, hev, one_smul, zmod3_two_smul] at hTq
          calc u₁ = u₂ + (u₁ + -u₂) := by abel
            _ = u₂ + u₃ := by rw [hTq]
        have h23_lin : u₃ ∉ ({0, u₂, -u₂} : Finset (Fin 2 → ZMod 3)) := by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          refine ⟨hu3_0, h23.symm, fun h ↦ hcap₁ 0 h0_mem u₂ hu2_m u₃ hu3_m hu2_0.symm
            (by rw [zero_add, h, add_neg_cancel])⟩
        have hU_full' : ∀ x : Fin 2 → ZMod 3, x ∈ U ↔
            x = u₀ ∨ x = u₀ + u₂ ∨ x = u₀ + u₃ ∨ x = u₀ + u₁ := fun x ↦ by
          rw [hU_full]; simp only [or_left_comm, or_comm]
        exact m484_case hX_from_U hU_full' hu2_0 h23_lin hu1_eq
      · have hu2_eq : u₂ = u₁ + u₃ := by
          rw [hq, hev, zmod3_two_smul, one_smul] at hTq
          calc u₂ = u₁ + (-u₁ + u₂) := by abel
            _ = u₁ + u₃ := by rw [hTq]
        have h13_lin : u₃ ∉ ({0, u₁, -u₁} : Finset (Fin 2 → ZMod 3)) := by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          refine ⟨hu3_0, h13.symm, fun h ↦ hcap₁ 0 h0_mem u₁ hu1_m u₃ hu3_m hu1_0.symm
            (by rw [zero_add, h, add_neg_cancel])⟩
        have hU_full' : ∀ x : Fin 2 → ZMod 3, x ∈ U ↔
            x = u₀ ∨ x = u₀ + u₁ ∨ x = u₀ + u₃ ∨ x = u₀ + u₂ := fun x ↦ by
          rw [hU_full]; simp only [or_comm]
        exact m484_case hX_from_U hU_full' hu1_0 h13_lin hu2_eq

private lemma okCapPair_of_five_le_card {X Y : Finset (Fin 2 → ZMod 3)}
    (h5 : 5 ≤ X.card) (h8 : X.card ≤ 8) (hb2 : 2 ≤ Y.card) (hsum : X.card + Y.card ≤ 10)
    {m d : ℕ} (hm : m ≤ umCount X Y) (hd : d ≤ missCount X Y) :
    okCapPair X.card Y.card m d = true := by
  obtain ⟨L, v, mx, hmx_mem, hX_eq⟩ := affine_rep_of_card_ge_five_le_eight h5 h8
  let X' : Finset (Fin 2 → ZMod 3) :=
    (Finset.univ.filter fun i : Fin 9 ↦ mx.get i = true).image e9
  let Y' : Finset (Fin 2 → ZMod 3) := Y.image L.symm
  have hX' : X = X'.image fun x' ↦ L x' + v := by
    rw [hX_eq]; ext w
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, X']
    constructor
    · rintro ⟨i, hi, rfl⟩; exact ⟨e9 i, ⟨i, hi, rfl⟩, rfl⟩
    · rintro ⟨x', ⟨i, hi, rfl⟩, rfl⟩; exact ⟨i, hi, rfl⟩
  have hX'_card : X'.card = X.card := by
    rw [hX', Finset.card_image_of_injective _ fun a b h ↦ L.injective (add_right_cancel h)]
  have hmx_X' : ∀ i : Fin 9, mx.get i = true ↔ e9 i ∈ X' := fun i ↦ by
    simp only [X', Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      e9.injective.eq_iff, exists_eq_right]
  have hmx_eq : mx.card = X'.card := by
    rw [Mask9.card_eq]
    exact (Finset.card_image_of_injective _ e9.injective).symm
  obtain ⟨hYc, hum_eq, hmiss_eq⟩ := umCount_missCount_affine_eq (Y := Y) (Y' := Y') L v hX' rfl
  let my := Mask9.ofFun fun j ↦ decide (e9 j ∈ Y')
  have hmy_card : my.card = Y'.card := by
    rw [Mask9.card_eq]
    refine Finset.card_bij (fun j _ ↦ e9 j) (fun j hj ↦ ?_)
      (fun _ _ _ _ h ↦ e9.injective h) (fun y hy ↦ ⟨e9.symm y, ?_, e9.apply_symm_apply y⟩)
    · rw [Finset.mem_filter, Mask9.get_ofFun, decide_eq_true_eq] at hj; exact hj.2
    · rw [Finset.mem_filter, Mask9.get_ofFun, decide_eq_true_eq, e9.apply_symm_apply]
      exact ⟨Finset.mem_univ _, hy⟩
  have hle : my.card ≤ 10 - X'.card := by omega
  have hcheck : checkPairM mx X'.card my Y'.card = true := by
    rw [← hmy_card]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmx_mem
    rcases hmx_mem with rfl | rfl | rfl | rfl | rfl | rfl
    · have hc : X'.card = 8 := by rw [← hmx_eq]; decide
      rw [hc] at hle ⊢; exact checkMasks9_top decide_m510 my hle
    · have hc : X'.card = 7 := by rw [← hmx_eq]; decide
      rw [hc] at hle ⊢; exact checkMasks9_top decide_m502 my hle
    · have hc : X'.card = 6 := by rw [← hmx_eq]; decide
      rw [hc] at hle ⊢; exact checkMasks9_top decide_m438 my hle
    · have hc : X'.card = 6 := by rw [← hmx_eq]; decide
      rw [hc] at hle ⊢; exact checkMasks9_top decide_m500 my hle
    · have hc : X'.card = 5 := by rw [← hmx_eq]; decide
      rw [hc] at hle ⊢; exact checkMasks9_top decide_m436 my hle
    · have hc : X'.card = 5 := by rw [← hmx_eq]; decide
      rw [hc] at hle ⊢; exact checkMasks9_top decide_m484 my hle
  have hok' := checkPairM_sound mx X' Y' hmx_X' (hYc ▸ hb2) hcheck
  rw [hX'_card, hYc, ← hum_eq, ← hmiss_eq] at hok'
  exact okCapPair_mono hm hd hok'

private lemma okCapPair_destr {a b um d : ℕ} (hb : ¬ b < 2)
    (h : okCapPair a b um d = true) :
    ((a = 5 ∧ b = 5 → um ≤ 2) ∧ (a = 5 ∧ b = 4 → um ≤ 2) ∧
     (a = 6 ∧ b = 4 → um ≤ 1) ∧ (a = 7 ∧ b = 3 → um ≤ 1)) ∧
    ((10 ≤ a + b → d = 0) ∧
     (a = 5 ∧ b = 4 → (2 ≤ um → d = 0) ∧ d ≤ 1) ∧
     (a = 5 ∧ b = 3 → (1 ≤ um → d ≤ 1) ∧ d ≤ 3) ∧
     (a = 5 ∧ b = 2 → d ≤ 3) ∧
     (a = 6 ∧ b = 3 → (1 ≤ um → d = 0) ∧ d ≤ 3) ∧
     (a = 6 ∧ b = 2 → (1 ≤ um → d ≤ 1) ∧ d ≤ 3) ∧
     (a = 7 ∧ b = 2 → (2 ≤ um → d = 0) ∧ d ≤ 1)) := by
  dsimp only [okCapPair] at h
  have pt : ∀ {α : Sort _} {c : Prop} [Decidable c] {t e : α}, c → (if c then t else e) = t :=
    fun hc ↦ ite_eq_left_iff.mpr fun hn ↦ absurd hc hn
  have pf : ∀ {α : Sort _} {c : Prop} [Decidable c] {t e : α}, ¬ c → (if c then t else e) = e :=
    fun hc ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hc
  rw [pf hb, Bool.and_eq_true] at h
  rcases h with ⟨hm, hd⟩
  rw [decide_eq_true_eq] at hm
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rintro ⟨rfl, rfl⟩; rwa [pt (by decide)] at hm
  · rintro ⟨rfl, rfl⟩; rwa [pf (by decide), pt (by decide)] at hm
  · rintro ⟨rfl, rfl⟩; rwa [pf (by decide), pf (by decide), pt (by decide)] at hm
  · rintro ⟨rfl, rfl⟩; rwa [pf (by decide), pf (by decide), pf (by decide), pt (by decide)] at hm
  · intro h10; rw [pt h10, beq_iff_eq] at hd; exact hd
  · rintro ⟨rfl, rfl⟩; rw [pf (by decide), pt (by decide)] at hd
    split_ifs at hd <;> simp only [decide_eq_true_eq, beq_iff_eq] at hd <;> omega
  · rintro ⟨rfl, rfl⟩; rw [pf (by decide), pf (by decide), pt (by decide)] at hd
    split_ifs at hd <;> simp only [decide_eq_true_eq] at hd <;> omega
  · rintro ⟨rfl, rfl⟩
    rw [pf (by decide), pf (by decide), pf (by decide), pt (by decide), decide_eq_true_eq] at hd
    exact hd
  · rintro ⟨rfl, rfl⟩
    rw [pf (by decide), pf (by decide), pf (by decide), pf (by decide), pt (by decide)] at hd
    split_ifs at hd <;> simp only [decide_eq_true_eq, beq_iff_eq] at hd <;> omega
  · rintro ⟨rfl, rfl⟩
    rw [pf (by decide), pf (by decide), pf (by decide), pf (by decide),
      pf (by decide), pt (by decide)] at hd
    split_ifs at hd <;> simp only [decide_eq_true_eq] at hd <;> omega
  · rintro ⟨rfl, rfl⟩
    rw [pf (by decide), pf (by decide), pf (by decide), pf (by decide),
      pf (by decide), pf (by decide), pt (by decide)] at hd
    split_ifs at hd <;> simp only [decide_eq_true_eq, beq_iff_eq] at hd <;> omega

/-- Verified sumset and unique-matching constraints on pairs `(X, Y)` in `Fin 2 → ZMod 3`
with `5 ≤ X.card ≤ 8`, `2 ≤ Y.card`, and `X.card + Y.card ≤ 10`. -/
theorem capPairBounds_of_five_le_card {X Y : Finset (Fin 2 → ZMod 3)}
    (h5 : 5 ≤ X.card) (h8 : X.card ≤ 8) (hb2 : 2 ≤ Y.card) (hsum : X.card + Y.card ≤ 10)
    {m d : ℕ} (hm : m ≤ umCount X Y) (hd : d ≤ missCount X Y) :
    (X.card = 8 → Y.card = 2 → d = 0) ∧
    (X.card = 7 → 6 * m + (m + d) ≤ 2 * Y.card + 10) ∧
    (X.card = 6 → Y.card + 3 * (m + d) ≤ 13) ∧
    (X.card = 5 →
      (Y.card = 5 → m ≤ 2 ∧ d = 0) ∧
      (Y.card = 4 → m ≤ 2 ∧ d ≤ 1 ∧ m + d ≤ 2) ∧
      (Y.card = 3 → d ≤ 3 ∧ (1 ≤ m → d ≤ 1)) ∧
      (Y.card = 2 → d ≤ 3)) := by
  have hok := okCapPair_of_five_le_card h5 h8 hb2 hsum hm hd
  have hm_b : m ≤ Y.card := hm.trans (umCount_le_card_right X Y)
  obtain ⟨⟨hm55, hm54, hm64, hm73⟩, ⟨hd10, hd54, hd53, hd52, hd63, hd62, hd72⟩⟩ :=
    okCapPair_destr (by omega) hok
  refine ⟨fun ha hb ↦ hd10 (by omega), fun ha ↦ ?_, fun ha ↦ ?_,
    fun ha ↦ ⟨fun hb ↦ ⟨hm55 ⟨ha, hb⟩, hd10 (by omega)⟩, fun hb ↦ ?_, fun hb ↦ ?_,
      fun hb ↦ hd52 ⟨ha, hb⟩⟩⟩
  · rcases (by omega : Y.card = 2 ∨ Y.card = 3) with hb | hb
    · have := hd72 ⟨ha, hb⟩; omega
    · have := hm73 ⟨ha, hb⟩; have := hd10 (by omega); omega
  · rcases (by omega : Y.card = 2 ∨ Y.card = 3 ∨ Y.card = 4) with hb | hb | hb
    · have := hd62 ⟨ha, hb⟩; omega
    · have := hd63 ⟨ha, hb⟩; omega
    · have := hm64 ⟨ha, hb⟩; have := hd10 (by omega); omega
  · have := hm54 ⟨ha, hb⟩; have := hd54 ⟨ha, hb⟩; omega
  · have := hd53 ⟨ha, hb⟩; omega

end Papers.arxiv_2111_08262
