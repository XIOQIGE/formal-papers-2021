module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiao-Tao Lü, Jin Chen, Zhi-Xiong Wen,
   and Wen Wu, "On the 2-binomial complexity of the generalized Thue-Morse words",
   arXiv:2112.05347, https://arxiv.org/abs/2112.05347
   (DOI: https://doi.org/10.1016/j.tcs.2023.114342).
   Original paper copyright (c) 2021-2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import Papers.arxiv_2112_05347.BinomialEquiv

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Length-$\ge m^2$ Refinement of the $2$-Binomial Equivalence Characterization

This module proves the small-factor refinement `bordered_binomialEquiv_two_iff_of_sq_le` used in
Section 4 for $m = 3$, $n \in \{9, 10, 11\}$ (where one of the inner factors $u', v'$ has length
$2$ rather than $\ge 3$).

## Main declarations

- `Papers.arxiv_2112_05347.bordered_binomialEquiv_two_iff_of_sq_le`: length-$\ge m^2$ equivalence
  criterion for bordered factors $\alpha \sigma_m(u') \beta$ and $\alpha' \sigma_m(v') \beta'$ of
  $\mathbf{t}_m$ ($m \ge 3$).

## Source correspondence

Corresponds to the length-$\ge m^2$ extension of Theorem `\label{main:result}` needed in Section 4
of `main.tex` (`arXiv:2112.05347`, proofs of Theorems
`\label{2:n:0}` and `\label{2:n:r}` at $m = 3$).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2112_05347

section SmallLengthEquiv

variable {m : ℕ}

private theorem surrounding_ne_three {a b w : List (ZMod 3)}
    (ha : a ∈ properSuffixSet 3) (hw2 : 2 ≤ w.length)
    (hfac : a ++ sigmaExpand 3 w ++ b ∈ InfiniteWord.oneSidedWordFactors (word 3))
    {x : ZMod 3} (hwx : w = [x, x]) :
    (a ≠ [] → ∀ c : ZMod 3, a <:+ sigmaWord 3 c → c ≠ x) ∧
    (b ≠ [] → ∀ d : ZMod 3, b <+: sigmaWord 3 d → d ≠ x) := by
  have hm2 : 2 ≤ 3 := by omega
  obtain ⟨i, hi⟩ := hfac
  have hmid : InfiniteWord.infSlice (word 3) (i + a.length) (3 * w.length) = sigmaExpand 3 w := by
    have hdrop := congrArg (List.drop a.length) hi
    rw [InfiniteWord.infSlice_drop, List.append_assoc, List.drop_left] at hdrop
    have htake := congrArg (List.take (3 * w.length)) hdrop
    rw [InfiniteWord.infSlice_take, ← length_sigmaExpand 3 w, List.take_left] at htake
    have hlen_hi :
        (sigmaExpand 3 w).length ≤ (a ++ (sigmaExpand 3 w ++ b)).length - a.length := by
      simp only [List.length_append, length_sigmaExpand]; omega
    rw [Nat.min_eq_left hlen_hi, length_sigmaExpand] at htake
    exact htake
  obtain ⟨hdvd, hw_eq⟩ := dvd_and_eq_infSlice_of_infSlice_eq_sigmaExpand hm2 hw2 hmid
  set q := (i + a.length) / 3
  have hia : i + a.length = 3 * q := (Nat.mul_div_cancel' hdvd).symm
  have hw0 : word 3 q = x := by
    have h := congrArg (·[0]?) hw_eq
    have h0_lt : 0 < w.length := by rw [hwx]; simp
    have hs0 : 0 < (InfiniteWord.infSlice (word 3) q w.length).length := by simpa using h0_lt
    rw [List.getElem?_eq_getElem h0_lt, List.getElem?_eq_getElem hs0, Option.some.injEq,
      InfiniteWord.getElem_infSlice, Nat.add_zero] at h
    have hwx0 : w[0]'h0_lt = x := by simp [hwx]
    rw [hwx0] at h
    exact h.symm
  have hw1 : word 3 (q + 1) = x := by
    have h := congrArg (·[1]?) hw_eq
    have h1_lt : 1 < w.length := by rw [hwx]; simp
    have hs1 : 1 < (InfiniteWord.infSlice (word 3) q w.length).length := by simpa using h1_lt
    rw [List.getElem?_eq_getElem h1_lt, List.getElem?_eq_getElem hs1, Option.some.injEq,
      InfiniteWord.getElem_infSlice] at h
    have hwx1 : w[1]'h1_lt = x := by simp [hwx]
    rw [hwx1] at h
    exact h.symm
  constructor
  · intro ha_ne c hc
    have ha_pos : 0 < a.length := List.length_pos_of_ne_nil ha_ne
    have hq_pos : 1 ≤ q := by have := ha.2; omega
    have ha_slice : a = InfiniteWord.infSlice (word 3) i a.length := by
      have htake := congrArg (List.take a.length) hi
      rw [InfiniteWord.infSlice_take, List.append_assoc, List.take_left,
        Nat.min_eq_left (by simp [List.length_append])] at htake
      exact htake.symm
    have hlast_a : a[a.length - 1]'(by omega) = c - 1 := by
      have ha_arc := eq_cyclicArc_of_suffix_sigmaWord hc
      have hlen_arc : (cyclicArc 3 (c - (a.length : ZMod 3)) a.length).length = a.length := by
        simp
      have hlt_arc : a.length - 1 <
          (cyclicArc 3 (c - (a.length : ZMod 3)) a.length).length := by omega
      have hget : a[a.length - 1]'(by omega) =
          (cyclicArc 3 (c - (a.length : ZMod 3)) a.length)[a.length - 1]'hlt_arc := by
        congr 1
      rw [hget, getElem_cyclicArc, Nat.cast_sub ha_pos, Nat.cast_one]
      ring
    have hlast_t : a[a.length - 1]'(by omega) = word 3 (q - 1) - 1 := by
      have hget := congrArg (·[a.length - 1]?) ha_slice
      rw [List.getElem?_eq_getElem (by omega),
        List.getElem?_eq_getElem (by simp; omega), Option.some.injEq,
        InfiniteWord.getElem_infSlice] at hget
      have hidx : i + (a.length - 1) = 3 * (q - 1) + 2 := by omega
      rw [hidx, word_mul_add hm2 (q - 1) (by omega : 2 < 3)] at hget
      have h2 : ((2 : ℕ) : ZMod 3) = -1 := by decide
      rw [h2] at hget
      simpa [sub_eq_add_neg] using hget
    have hcq : c = word 3 (q - 1) := sub_left_inj.mp (hlast_a.symm.trans hlast_t)
    intro hcx
    have h3consec := not_three_consec hm2 (q - 1)
    rw [show q - 1 + 1 = q by omega, show q - 1 + 2 = q + 1 by omega] at h3consec
    exact h3consec ⟨(hcq.symm.trans hcx).trans hw0.symm, hw0.trans hw1.symm⟩
  · intro hb_ne d hd
    have hb_pos : 0 < b.length := List.length_pos_of_ne_nil hb_ne
    have hb_slice : b = InfiniteWord.infSlice (word 3) (3 * (q + 2)) b.length := by
      have hdrop := congrArg (List.drop (a.length + 3 * w.length)) hi
      have hlen_sub :
          (a ++ sigmaExpand 3 w ++ b).length - (a.length + 3 * w.length) = b.length := by
        simp [List.length_append, length_sigmaExpand]; omega
      have hlen_ab : (a ++ sigmaExpand 3 w).length = a.length + 3 * w.length := by simp
      rw [InfiniteWord.infSlice_drop, hlen_sub, ← hlen_ab, List.drop_left, hlen_ab] at hdrop
      have hidx : i + (a.length + 3 * w.length) = 3 * (q + 2) := by
        rw [hwx]; simp only [List.length_cons, List.length_nil]; omega
      rw [hidx] at hdrop
      exact hdrop.symm
    have hfirst_b : b[0]'hb_pos = d := by
      have hb_arc := eq_cyclicArc_of_prefix_sigmaWord hd
      have hlt_arc : 0 < (cyclicArc 3 d b.length).length := by
        simp only [length_cyclicArc]; exact hb_pos
      have hget : b[0]'hb_pos = (cyclicArc 3 d b.length)[0]'hlt_arc := by
        congr 1
      rw [hget, getElem_cyclicArc, Nat.cast_zero, add_zero]
    have hfirst_t : b[0]'hb_pos = word 3 (q + 2) := by
      have hget := congrArg (·[0]?) hb_slice
      rw [List.getElem?_eq_getElem hb_pos,
        List.getElem?_eq_getElem (by simp only [InfiniteWord.length_infSlice]; exact hb_pos),
        Option.some.injEq, InfiniteWord.getElem_infSlice, Nat.add_zero, word_mul hm2] at hget
      exact hget
    have hdq : d = word 3 (q + 2) := hfirst_b.symm.trans hfirst_t
    intro hdx
    exact not_three_consec hm2 q ⟨hw0.trans hw1.symm, hw1.trans (hdq.symm.trans hdx).symm⟩

private theorem eq_pair_of_count_two_three {w : List (ZMod 3)} (hw : w.length = 2) {x : ZMod 3}
    (hc : w.count x = 2) : w = [x, x] := by
  match w, hw with
  | [w0, w1], _ =>
    have hall : ∀ y ∈ ([w0, w1] : List (ZMod 3)), y = x := fun y hy ↦
      (List.count_eq_length.mp hc y hy).symm
    rw [hall w0 (by simp), hall w1 (by simp)]

private theorem eq_singleton_three {w : List (ZMod 3)} {z : ZMod 3}
    (hw : w.length = 1) (hc : w.count z = 1) : w = [z] := by
  match w, hw with
  | [w0], _ =>
    have h := (List.count_eq_length.mp hc) w0 (by simp)
    rw [h]

private theorem zmod3_cases (t z : ZMod 3) : t = z ∨ t = z + 1 ∨ t = z + 2 := by
  have hlt3 := ZMod.val_lt (t - z)
  rcases (by omega : (t - z).val = 0 ∨ (t - z).val = 1 ∨ (t - z).val = 2) with h0 | h1 | h2
  · left
    have htz : t - z = 0 := by rw [← ZMod.natCast_zmod_val (t - z), h0]; rfl
    exact sub_eq_zero.mp htz
  · right; left
    have htz : t - z = 1 := by rw [← ZMod.natCast_zmod_val (t - z), h1]; rfl
    exact eq_add_of_sub_eq' htz
  · right; right
    have htz : t - z = 2 := by rw [← ZMod.natCast_zmod_val (t - z), h2]; rfl
    exact eq_add_of_sub_eq' htz

private theorem ne_add_two_three (z : ZMod 3) : z ≠ z + 2 := by
  intro h
  have h0 : (2 : ZMod 3) = 0 := by linear_combination -h
  revert h0; decide

private theorem eq_pair_arc_three {w : List (ZMod 3)} {c z : ZMod 3}
    (hw : w <:+: sigmaWord 3 c) (hlen2 : w.length = 2) (hz1 : w.count z = 1)
    (hz2 : w.count (z + 1) = 1) : w = [z, z + 1] := by
  have hm2 : 2 ≤ 3 := by omega
  have hcomp : List.BinomialEquiv 1 w [z, z + 1] := by
    rw [List.binomialEquiv_one_iff_count_eq]
    intro t
    have hne1 : z ≠ z + 1 := ne_add_one hm2 z
    have hne2 : z ≠ z + 2 := ne_add_two_three z
    have hne12 : z + 1 ≠ z + 2 := fun h ↦ hne1 (by linear_combination h)
    rcases zmod3_cases t z with rfl | rfl | rfl
    · rw [hz1]; simp
    · rw [hz2]; simp [hne1]
    · have hsum_w := sum_count_univ w
      rw [hlen2] at hsum_w
      have h3elts : (Finset.univ : Finset (ZMod 3)) = {z, z + 1, z + 2} := by
        ext u; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
        exact zmod3_cases u z
      rw [h3elts, Finset.sum_insert (by simp [hne1, hne2]),
        Finset.sum_insert (by simp [hne12]), Finset.sum_singleton, hz1, hz2] at hsum_w
      have hz3 : w.count (z + 2) = 0 := by omega
      rw [hz3]; simp [hne2, hne12]
  have hpair_eq : ([z, z + 1] : List (ZMod 3)) = cyclicArc 3 z 2 := by
    simp [cyclicArc_def, List.range_succ]
  exact (eq_of_binomialEquiv_one_of_infix_sigmaWord hw
    (hpair_eq ▸ (cyclicArc_isPrefix_sigmaWord z (by omega)).isInfix)
    (by omega) (by simp)).mp hcomp

private theorem elim_succ_three {a₁ b₁ a₂ b₂ : List (ZMod 3)} {z : ZMod 3}
    (ha₁ : a₁ ∈ properSuffixSet 3) (hb₁ : b₁ ∈ properPrefixSet 3)
    (ha₂ : a₂ ∈ properSuffixSet 3) (hb₂ : b₂ ∈ properPrefixSet 3)
    (h3₁ : a₁.length + b₁.length = 3) (h3₂ : a₂.length + b₂.length = 3)
    (h1 : a₁.count (z + 1) = 1) (h2' : b₁.count z = 1)
    (h3 : a₂.count z = 1) (h4 : b₂.count (z + 2) = 1)
    (hs1 : a₁.length = 2 → a₁.count z = 1) (hp1 : b₁.length = 2 → b₁.count (z + 2) = 1)
    (hs2 : a₂.length = 2 → a₂.count (z + 1) = 1) (hp2 : b₂.length = 2 → b₂.count z = 1)
    (hsim2 : List.BinomialEquiv 2 (a₁ ++ b₁) (a₂ ++ b₂)) : False := by
  have hm2 : 2 ≤ 3 := by omega
  have ha₁_in : a₁ <:+: sigmaWord 3 ha₁.1.choose := ha₁.1.choose_spec.isInfix
  have hb₁_in : b₁ <:+: sigmaWord 3 hb₁.1.choose := hb₁.1.choose_spec.isInfix
  have ha₂_in : a₂ <:+: sigmaWord 3 ha₂.1.choose := ha₂.1.choose_spec.isInfix
  have hb₂_in : b₂ <:+: sigmaWord 3 hb₂.1.choose := hb₂.1.choose_spec.isInfix
  have hne1 : z ≠ z + 1 := ne_add_one hm2 z
  have h3z : (3 : ZMod 3) = 0 := by decide
  have hne2 : z ≠ z + 2 := ne_add_two_three z
  have hne12 : z + 1 ≠ z + 2 := fun h ↦ hne1 (by linear_combination h)
  have hstep2 : z + 2 + 1 = z := by
    calc z + 2 + 1 = z + 3 := by ring
      _ = z := by rw [h3z, add_zero]
  rcases (by have := ha₁.2; have := hb₁.2; omega :
      (a₁.length = 1 ∧ b₁.length = 2) ∨ (a₁.length = 2 ∧ b₁.length = 1)) with
    ⟨ha₁1, hb₁2⟩ | ⟨ha₁2, hb₁1⟩ <;>
  rcases (by have := ha₂.2; have := hb₂.2; omega :
      (a₂.length = 1 ∧ b₂.length = 2) ∨ (a₂.length = 2 ∧ b₂.length = 1)) with
    ⟨ha₂1, hb₂2⟩ | ⟨ha₂2, hb₂1⟩
  · have ha₁_eq := eq_singleton_three ha₁1 h1
    have hb₁_eq := eq_pair_arc_three hb₁_in hb₁2 (hp1 hb₁2) (by rw [hstep2]; exact h2')
    have ha₂_eq := eq_singleton_three ha₂1 h3
    have hb₂_eq := eq_pair_arc_three hb₂_in hb₂2 h4 (by rw [hstep2]; exact hp2 hb₂2)
    have hc := hsim2.count_eq (by omega) (z + 1)
    rw [ha₁_eq, hb₁_eq, ha₂_eq, hb₂_eq, hstep2] at hc
    simp [hne1, hne12.symm] at hc
  · have ha₁_eq := eq_singleton_three ha₁1 h1
    have hb₁_eq := eq_pair_arc_three hb₁_in hb₁2 (hp1 hb₁2) (by rw [hstep2]; exact h2')
    have ha₂_eq := eq_pair_arc_three ha₂_in ha₂2 h3 (hs2 ha₂2)
    have hb₂_eq := eq_singleton_three hb₂1 h4
    have hp := (List.binomialEquiv_two_iff.mp hsim2).2 (z + 1) z
    rw [ha₁_eq, hb₁_eq, ha₂_eq, hb₂_eq, hstep2] at hp
    simp [List.wordBinom_cons_cons, List.wordBinom_singleton,
      hne1, hne2, hne2.symm, hne12.symm] at hp
  · have ha₁_eq := eq_pair_arc_three ha₁_in ha₁2 (hs1 ha₁2) h1
    have hb₁_eq := eq_singleton_three hb₁1 h2'
    have ha₂_eq := eq_singleton_three ha₂1 h3
    have hb₂_eq := eq_pair_arc_three hb₂_in hb₂2 h4 (by rw [hstep2]; exact hp2 hb₂2)
    have hc := hsim2.count_eq (by omega) (z + 1)
    rw [ha₁_eq, hb₁_eq, ha₂_eq, hb₂_eq, hstep2] at hc
    simp [hne1, hne1.symm, hne12.symm] at hc
  · have ha₁_eq := eq_pair_arc_three ha₁_in ha₁2 (hs1 ha₁2) h1
    have hb₁_eq := eq_singleton_three hb₁1 h2'
    have ha₂_eq := eq_pair_arc_three ha₂_in ha₂2 h3 (hs2 ha₂2)
    have hb₂_eq := eq_singleton_three hb₂1 h4
    have hc := hsim2.count_eq (by omega) (z + 2)
    rw [ha₁_eq, hb₁_eq, ha₂_eq, hb₂_eq] at hc
    simp [hne2, hne2.symm, hne12, hne12.symm] at hc

private theorem zmod3_suffix2_count {a : List (ZMod 3)} {c z : ZMod 3}
    (hc : a <:+ sigmaWord 3 c) (ha2 : a.length = 2) (hc_ne : c ≠ z) :
    a.count z = 1 := by
  rw [eq_cyclicArc_of_suffix_sigmaWord hc, ha2, count_cyclicArc _ z (by omega), ite_eq_left]
  have hne : z - c ≠ 0 := sub_ne_zero.mpr hc_ne.symm
  have hlt3 := ZMod.val_lt (z - c)
  have hpos : 0 < (z - c).val := Nat.pos_of_ne_zero fun h0 ↦
    hne (by rw [← ZMod.natCast_zmod_val (z - c), h0, Nat.cast_zero])
  have hsub : z - (c - ((2 : ℕ) : ZMod 3)) = (((z - c).val - 1 : ℕ) : ZMod 3) := by
    rw [Nat.cast_sub hpos, ZMod.natCast_zmod_val, Nat.cast_one]
    have h3z : (3 : ZMod 3) = 0 := by decide
    calc z - (c - ((2 : ℕ) : ZMod 3)) = z - c + 2 := by norm_num; ring
      _ = z - c + (3 - 1) := by ring
      _ = z - c + (0 - 1) := by rw [h3z]
      _ = z - c - 1 := by ring
  rw [hsub, ZMod.val_natCast_of_lt (by omega)]
  omega

private theorem zmod3_prefix2_count_pred {b : List (ZMod 3)} {d z : ZMod 3}
    (hd : b <+: sigmaWord 3 d) (hb2 : b.length = 2) (hd_ne : d ≠ z) :
    b.count (z - 1) = 1 := by
  rw [eq_cyclicArc_of_prefix_sigmaWord hd, hb2, count_cyclicArc _ (z - 1) (by omega), ite_eq_left]
  have h3z : (3 : ZMod 3) = 0 := ZMod.natCast_self 3
  have hne : (z - 1) - d ≠ 2 := fun h ↦ hd_ne (by
    calc d = (z - 1) - 2 := by rw [← h]; ring
      _ = z - 3 := by ring
      _ = z := by rw [h3z, sub_zero])
  have hlt3 := ZMod.val_lt ((z - 1) - d)
  by_contra hge2
  have hv2 : ((z - 1) - d).val = 2 := by omega
  exact hne (by rw [← ZMod.natCast_zmod_val ((z - 1) - d), hv2]; rfl)

private theorem no_bordered_23_three {a₁ b₁ a₂ b₂ w₁ w₂ : List (ZMod 3)}
    (ha₁ : a₁ ∈ properSuffixSet 3) (hb₁ : b₁ ∈ properPrefixSet 3)
    (ha₂ : a₂ ∈ properSuffixSet 3) (hb₂ : b₂ ∈ properPrefixSet 3)
    (hf₁ : a₁ ++ sigmaExpand 3 w₁ ++ b₁ ∈ InfiniteWord.oneSidedWordFactors (word 3))
    (hf₂ : a₂ ++ sigmaExpand 3 w₂ ++ b₂ ∈ InfiniteWord.oneSidedWordFactors (word 3))
    (hw₁3 : w₁.length = 3) (hw₂2 : w₂.length = 2)
    (hsim : List.BinomialEquiv 2
      (a₁ ++ sigmaExpand 3 w₁ ++ b₁) (a₂ ++ sigmaExpand 3 w₂ ++ b₂)) : False := by
  have hm2 : 2 ≤ 3 := by omega
  have hl := hsim.length_eq (by omega)
  simp only [List.length_append, length_sigmaExpand, hw₁3, hw₂2] at hl
  have ha₁_lt : a₁.length < 3 := ha₁.2
  have hb₁_lt : b₁.length < 3 := hb₁.2
  have ha₂_lt : a₂.length < 3 := ha₂.2
  have hb₂_lt : b₂.length < 3 := hb₂.2
  have ha₂_ne : a₂ ≠ [] := by intro h; simp [h] at hl; omega
  have hb₂_ne : b₂ ≠ [] := by intro h; simp [h] at hl; omega
  have hw₁_mem : w₁ ∈ InfiniteWord.oneSidedLanguageOfLength (word 3) 3 := by
    simpa [hw₁3] using mem_language_of_append_sigmaExpand_mem_language hm2 (by omega) hf₁
  have hw₂_mem : w₂ ∈ InfiniteWord.oneSidedLanguageOfLength (word 3) 2 := by
    simpa [hw₂2] using mem_language_of_append_sigmaExpand_mem_language hm2 (by omega) hf₂
  by_cases ha₁0 : a₁ = []
  · by_cases hb₁0 : b₁ = []
    · rw [ha₁0, hb₁0, List.nil_append, List.append_nil] at hsim
      have hw₁_ne : w₁ ≠ [] := fun h ↦ by simp [h] at hw₁3
      have h1_ab : List.BinomialEquiv 1 (a₂ ++ b₂) (sigmaWord 3 (w₁.getLast hw₁_ne)) := by
        rw [List.binomialEquiv_one_iff_count_eq]
        intro x
        have hx := hsim.count_eq (by omega) x
        have hw1eq : w₁ = w₁.dropLast ++ [w₁.getLast hw₁_ne] :=
          (List.dropLast_append_getLast _).symm
        have hdl : w₁.dropLast.length = 2 := by
          have := congrArg List.length hw1eq
          simp only [List.length_append, List.length_singleton] at this; omega
        rw [hw1eq, sigmaExpand_append, sigmaExpand_singleton] at hx
        simp only [List.count_append, count_sigmaExpand, count_sigmaWord, hdl, hw₂2] at hx ⊢
        omega
      obtain ⟨⟨a, ha⟩, _⟩ := ha₂
      obtain ⟨⟨b, hb⟩, _⟩ := hb₂
      have hab_eq : a = b := by
        have hlen_ab : a₂.length + b₂.length = 3 := by
          have := h1_ab.length_eq le_rfl
          simpa [List.length_append, length_sigmaWord] using this
        have hcomp : List.BinomialEquiv 1 b₂ (cyclicArc 3 a b₂.length) := by
          rw [List.binomialEquiv_one_iff_count_eq]
          intro x
          have hx := h1_ab.count_eq le_rfl x
          rw [List.count_append, count_sigmaWord, eq_cyclicArc_of_suffix_sigmaWord ha,
            count_cyclicArc _ x ha₂_lt.le] at hx
          rw [count_cyclicArc a x hb₂_lt.le]
          have hcompl : (x - (a - (a₂.length : ZMod 3))).val < a₂.length ↔
              ¬ ((x - a).val < b₂.length) := by
            have h1' : x - (a - (a₂.length : ZMod 3)) = (x - a) + (a₂.length : ZMod 3) := by ring
            rw [h1']
            by_cases hlt : (x - a).val < b₂.length
            · have hval : ((x - a) + (a₂.length : ZMod 3)).val = (x - a).val + a₂.length := by
                have heq :
                    (x - a) + (a₂.length : ZMod 3) = (((x - a).val + a₂.length : ℕ) : ZMod 3) := by
                  rw [Nat.cast_add, ZMod.natCast_zmod_val]
                rw [heq, ZMod.val_natCast_of_lt (by omega)]
              rw [hval]; omega
            · have hge : b₂.length ≤ (x - a).val := Nat.le_of_not_lt hlt
              have hltm := ZMod.val_lt (x - a)
              have hval : ((x - a) + (a₂.length : ZMod 3)).val = (x - a).val - b₂.length := by
                have heq :
                    (x - a) + (a₂.length : ZMod 3) = (((x - a).val - b₂.length : ℕ) : ZMod 3) := by
                  rw [Nat.cast_sub hge, ZMod.natCast_zmod_val]
                  have hcast : ((a₂.length + b₂.length : ℕ) : ZMod 3) = 0 := by
                    rw [hlen_ab, ZMod.natCast_self]
                  rw [Nat.cast_add] at hcast
                  rw [eq_neg_of_add_eq_zero_left hcast]; ring
                rw [heq, ZMod.val_natCast_of_lt (by omega)]
              rw [hval]; omega
          by_cases h : (x - a).val < b₂.length
          · rw [ite_eq_left h]; rw [ite_eq_right (mt hcompl.mp (not_not.mpr h))] at hx; omega
          · rw [ite_eq_right h]; rw [ite_eq_left (hcompl.mpr h)] at hx; omega
        have hb₂_eq := (eq_of_binomialEquiv_one_of_infix_sigmaWord hb.isInfix
          (cyclicArc_isPrefix_sigmaWord a hb₂_lt.le).isInfix hb₂_lt
          (by simpa using hb₂_lt)).mp hcomp
        have hb₂_pos : 0 < b₂.length := List.length_pos_of_ne_nil hb₂_ne
        have h0 := congrArg (·[0]?) ((eq_cyclicArc_of_prefix_sigmaWord hb).symm.trans hb₂_eq)
        rw [List.getElem?_eq_getElem (by simpa using hb₂_pos),
          List.getElem?_eq_getElem (by simpa using hb₂_pos), Option.some.injEq,
          getElem_cyclicArc, getElem_cyclicArc, Nat.cast_zero, add_zero, add_zero] at h0
        exact h0.symm
      let d : ZMod 3 := a - 1
      let e : ZMod 3 := a
      have hed : e ≠ d := ne_sub_one hm2 a
      have ha₂e0 : a₂.count e = 0 := by
        rw [eq_cyclicArc_of_suffix_sigmaWord ha, count_cyclicArc _ e ha₂_lt.le, ite_eq_right]
        have hsub : e - (a - (a₂.length : ZMod 3)) = (a₂.length : ZMod 3) := by
          simp only [e]; ring
        rw [hsub, ZMod.val_natCast_of_lt ha₂_lt]; exact lt_irrefl _
      have hb₂d0 : b₂.count d = 0 := by
        rw [eq_cyclicArc_of_prefix_sigmaWord hb, ← hab_eq, count_cyclicArc _ d hb₂_lt.le,
          ite_eq_right]
        have hsub : d - a = ((2 : ℕ) : ZMod 3) := by
          rw [show (2 : ℕ) = 3 - 1 by rfl, Nat.cast_sub (by omega : 1 ≤ 3),
            ZMod.natCast_self, Nat.cast_one]; simp only [d]; ring
        rw [hsub, ZMod.val_natCast_of_lt (by omega)]; omega
      have hab_ed0 : List.wordBinom (a₂ ++ b₂) [e, d] = 0 := by
        rw [List.wordBinom_pair_append, ha₂e0, zero_mul, add_zero]
        have h1' : List.wordBinom a₂ [e, d] = 0 := by
          have := List.wordBinom_pair_add_swap a₂ hed; rw [ha₂e0, zero_mul] at this; omega
        have h2' : List.wordBinom b₂ [e, d] = 0 := by
          have := List.wordBinom_pair_add_swap b₂ hed; rw [hb₂d0, mul_zero] at this; omega
        omega
      have hpair := (List.binomialEquiv_two_iff.mp hsim.symm).2 e d
      rw [wordBinom_pair_bordered_of_ne a₂ w₂ b₂ hed, wordBinom_pair_sigmaExpand w₁ hed,
        hab_ed0, ha₂e0, hb₂d0, cyclicIoc_sub_one hm2 a, Finset.sum_singleton,
        Finset.sum_singleton, hw₁3, hw₂2, show (3 : ℕ).choose 2 = 3 by decide,
        show (2 : ℕ).choose 2 = 1 by decide] at hpair
      have ha₂_in : a₂ ∈ properSuffixSet 3 := ⟨⟨a, ha⟩, ha₂_lt⟩
      have hw₂e_lt : w₂.count e < 2 := by
        have hle : w₂.count e ≤ 2 := hw₂2 ▸ List.count_le_length
        refine lt_of_le_of_ne hle fun heq2 ↦ ?_
        have hw₂_ee := eq_pair_of_count_two_three hw₂2 heq2
        have hb' : b₂ <+: sigmaWord 3 e := by simpa [e, hab_eq] using hb
        exact (surrounding_ne_three ha₂_in (by omega) hf₂ hw₂_ee).2 hb₂_ne e hb' rfl
      have hw₁e_le : w₁.count e ≤ 3 :=
        calc w₁.count e ≤ w₁.length := List.count_le_length
          _ = 3 := hw₁3
      have ha_e : e = a := rfl
      rw [← ha_e] at hpair
      omega
    · have hb₁_pos : 0 < b₁.length := List.length_pos_of_ne_nil hb₁0
      have hb₁1 : b₁.length = 1 := by omega
      have ha₂2 : a₂.length = 2 := by omega
      have hb₂2 : b₂.length = 2 := by omega
      rw [ha₁0, List.nil_append] at hsim hf₁
      have hw₁_ne : w₁ ≠ [] := fun h ↦ by simp [h] at hw₁3
      let a₀ := w₁.head hw₁_ne
      let u' := w₁.tail
      have hw₁_eq : w₁ = a₀ :: u' := (List.cons_head_tail hw₁_ne).symm
      have hu'2 : u'.length = 2 := by
        have := congrArg List.length hw₁_eq; simp only [List.length_cons] at this; omega
      have h1_ab : List.BinomialEquiv 1 (sigmaWord 3 a₀ ++ b₁) (a₂ ++ b₂) := by
        rw [List.binomialEquiv_one_iff_count_eq]
        intro x
        have hx := hsim.count_eq (by omega) x
        rw [hw₁_eq, sigmaExpand_cons, List.append_assoc] at hx
        simp only [List.count_append, count_sigmaExpand, count_sigmaWord, hu'2, hw₂2] at hx ⊢
        omega
      obtain ⟨⟨b, hb⟩, _⟩ := hb₁
      obtain ⟨⟨a', ha'⟩, _⟩ := ha₂
      obtain ⟨⟨b', hb'⟩, _⟩ := hb₂
      have hcnt_eq : ∀ x, 1 + b₁.count x = a₂.count x + b₂.count x := fun x ↦ by
        simpa [List.count_append, count_sigmaWord] using h1_ab.count_eq le_rfl x
      have hrew : sigmaExpand 3 w₁ ++ b₁ = sigmaWord 3 a₀ ++ sigmaExpand 3 u' ++ b₁ := by
        rw [hw₁_eq, sigmaExpand_cons, List.append_assoc]
      have ha₂_le := count_le_one_of_infix_sigmaWord ha'.isInfix
      have hb₂_le := count_le_one_of_infix_sigmaWord hb'.isInfix
      by_cases hbb' : b = b'
      · let d : ZMod 3 := b + 1
        have hbd : b ≠ d := ne_add_one hm2 b
        have hb₁b1 : b₁.count b = 1 := by
          rw [eq_cyclicArc_of_prefix_sigmaWord hb, hb₁1]; simp
        have hb₁d0 : b₁.count d = 0 := by
          rw [eq_cyclicArc_of_prefix_sigmaWord hb, hb₁1, count_cyclicArc b d (by omega),
            ite_eq_right]
          have : d - b = 1 := by simp only [d]; ring
          rw [this, ZMod.val_one'' (by decide)]; omega
        have hb₂d1 : b₂.count d = 1 := by
          rw [eq_cyclicArc_of_prefix_sigmaWord hb', ← hbb', hb₂2,
            count_cyclicArc b d (by omega), ite_eq_left]
          have : d - b = 1 := by simp only [d]; ring
          rw [this, ZMod.val_one'' (by decide)]; omega
        have ha₂b1 : a₂.count b = 1 := by
          have := hcnt_eq b; have := ha₂_le b; have := hb₂_le b; omega
        have hb₂bd1 : List.wordBinom b₂ [b, d] = 1 := by
          rw [eq_cyclicArc_of_prefix_sigmaWord hb', ← hbb', hb₂2,
            wordBinom_pair_cyclicArc b (by omega) hbd, ite_eq_left]
          have : d - b = 1 := by simp only [d]; ring
          rw [sub_self, ZMod.val_zero, this, ZMod.val_one'' (by decide)]; omega
        have hwb1 : List.wordBinom (sigmaWord 3 a₀ ++ b₁) [b, d] ≤ 1 := by
          rw [List.wordBinom_pair_append, hb₁d0, mul_zero, add_zero]
          have hb₁bd0 : List.wordBinom b₁ [b, d] = 0 := by
            have := List.wordBinom_pair_add_swap b₁ hbd; rw [hb₁d0, mul_zero] at this; omega
          have hsig_le : List.wordBinom (sigmaWord 3 a₀) [b, d] ≤ 1 := by
            rw [wordBinom_pair_sigmaWord a₀ hbd]; split_ifs <;> omega
          omega
        have hwb2 : 2 ≤ List.wordBinom (a₂ ++ b₂) [b, d] := by
          rw [List.wordBinom_pair_append, ha₂b1, hb₂d1, hb₂bd1]; omega
        have hstrict := wordBinom_bordered_gt_of_step (α := a₂) (β := b₂)
          (α' := sigmaWord 3 a₀) (β' := b₁) (u := w₂) (u' := u') (hw₂2.trans hu'2.symm)
          hbd (by omega) (by rw [count_sigmaWord, ha₂b1, hb₂d1, hb₁d0])
        have hpair := (List.binomialEquiv_two_iff.mp hsim).2 b d
        rw [hrew] at hpair; omega
      · let e : ZMod 3 := b - 1
        have heb : e ≠ b := (ne_sub_one hm2 b).symm
        have hb₁b1 : b₁.count b = 1 := by
          rw [eq_cyclicArc_of_prefix_sigmaWord hb, hb₁1]; simp
        have hb₂b1 : b₂.count b = 1 := by
          have := hcnt_eq b; have := ha₂_le b; have := hb₂_le b; omega
        have hbb'_pos : 0 < (b - b').val := Nat.pos_of_ne_zero fun h0 ↦
          hbb' (sub_eq_zero.mp (by rw [← ZMod.natCast_zmod_val (b - b'), h0, Nat.cast_zero]))
        have hbb'_lt : (b - b').val < 2 := by
          rw [eq_cyclicArc_of_prefix_sigmaWord hb', hb₂2, count_cyclicArc b' b (by omega)] at hb₂b1
          by_contra h; rw [ite_eq_right h] at hb₂b1; omega
        have heb'_val : (e - b').val = (b - b').val - 1 := by
          have h1' : e - b' = (((b - b').val - 1 : ℕ) : ZMod 3) := by
            rw [Nat.cast_sub hbb'_pos, ZMod.natCast_zmod_val, Nat.cast_one]; simp only [e]; ring
          rw [h1', ZMod.val_natCast_of_lt (by have := ZMod.val_lt (b - b'); omega)]
        have hb₂e1 : b₂.count e = 1 := by
          rw [eq_cyclicArc_of_prefix_sigmaWord hb', hb₂2, count_cyclicArc b' e (by omega),
            heb'_val, ite_eq_left (by omega)]
        have hb₁e0 : b₁.count e = 0 := by
          rw [eq_cyclicArc_of_prefix_sigmaWord hb, hb₁1, count_cyclicArc b e (by omega),
            ite_eq_right]
          have h1' : e - b = ((2 : ℕ) : ZMod 3) := by
            rw [show (2 : ℕ) = 3 - 1 by rfl, Nat.cast_sub (by omega : 1 ≤ 3),
              ZMod.natCast_self, Nat.cast_one]; simp only [e]; ring
          rw [h1', ZMod.val_natCast_of_lt (by omega)]; omega
        have ha₂e0 : a₂.count e = 0 := by have := hcnt_eq e; omega
        have hwb1 : 1 ≤ List.wordBinom (sigmaWord 3 a₀ ++ b₁) [e, b] := by
          rw [List.wordBinom_pair_append, count_sigmaWord, hb₁b1]; omega
        have hwb2 : List.wordBinom (a₂ ++ b₂) [e, b] ≤ 1 := by
          rw [List.wordBinom_pair_append, ha₂e0, zero_mul, add_zero]
          have ha₂eb0 : List.wordBinom a₂ [e, b] = 0 := by
            have := List.wordBinom_pair_add_swap a₂ heb; rw [ha₂e0, zero_mul] at this; omega
          have hb₂eb_le : List.wordBinom b₂ [e, b] ≤ 1 := by
            have := List.wordBinom_pair_add_swap b₂ heb; rw [hb₂e1, hb₂b1] at this; omega
          omega
        have hu'b_lt : u'.count b < 2 := by
          have hle : u'.count b ≤ 2 := hu'2 ▸ List.count_le_length
          refine lt_of_le_of_ne hle fun heq2 ↦ ?_
          have hu'_bb := eq_pair_of_count_two_three hu'2 heq2
          have hfac_u' : [] ++ sigmaExpand 3 u' ++ b₁ ∈
              InfiniteWord.oneSidedWordFactors (word 3) := by
            obtain ⟨i, hi⟩ := hf₁
            refine ⟨i + 3, ?_⟩
            have hdrop := congrArg (List.drop 3) hi
            have hlen10 : (sigmaExpand 3 w₁ ++ b₁).length = 10 := by simp [hw₁3, hb₁1]
            have hlen7 : (sigmaExpand 3 u' ++ b₁).length = 7 := by simp [hu'2, hb₁1]
            rw [InfiniteWord.infSlice_drop, hlen10, hrew, List.append_assoc,
              show 10 - 3 = (sigmaExpand 3 u' ++ b₁).length by omega] at hdrop
            have hdropl : List.drop 3 (sigmaWord 3 a₀ ++ (sigmaExpand 3 u' ++ b₁)) =
                sigmaExpand 3 u' ++ b₁ := by
              simp [length_sigmaWord]
            rw [hdropl] at hdrop
            simpa [hlen7] using hdrop
          have hnil : ([] : List (ZMod 3)) ∈ properSuffixSet 3 :=
            ⟨⟨0, List.nil_suffix⟩, by simp⟩
          exact (surrounding_ne_three hnil (by omega) hfac_u' hu'_bb).2 hb₁0 b hb rfl
        have hpair := (List.binomialEquiv_two_iff.mp hsim).2 e b
        rw [hrew, wordBinom_pair_bordered_of_ne (sigmaWord 3 a₀) u' b₁ heb,
          wordBinom_pair_bordered_of_ne a₂ w₂ b₂ heb, count_sigmaWord, hb₁b1, ha₂e0, hb₂b1,
          hu'2, hw₂2, show (2 : ℕ).choose 2 = 1 by decide] at hpair
        have hsum_w₂ : ∑ x ∈ cyclicIoc 3 b e, w₂.count x ≤ 2 := by
          simpa [hw₂2] using sum_count_le_length w₂ (cyclicIoc 3 b e)
        have hsum_u' : 0 < ∑ x ∈ cyclicIoc 3 b e, u'.count x := by
          rw [cyclicIoc_self_sub_one hm2 b]
          have htot := sum_count_univ u'
          have hadd := Finset.add_sum_erase Finset.univ (fun x ↦ u'.count x) (Finset.mem_univ b)
          omega
        omega
  · have ha₁_pos : 0 < a₁.length := List.length_pos_of_ne_nil ha₁0
    have ha₁1 : a₁.length = 1 := by omega
    have hb₁0 : b₁ = [] := List.length_eq_zero_iff.mp (by omega)
    have ha₂2 : a₂.length = 2 := by omega
    have hb₂2 : b₂.length = 2 := by omega
    rw [hb₁0, List.append_nil] at hsim hf₁
    have hw₁_ne : w₁ ≠ [] := fun h ↦ by simp [h] at hw₁3
    let u' := w₁.dropLast
    let b₀ := w₁.getLast hw₁_ne
    have hw₁_eq : w₁ = u' ++ [b₀] := (List.dropLast_append_getLast hw₁_ne).symm
    have hu'2 : u'.length = 2 := by
      have := congrArg List.length hw₁_eq
      simp only [List.length_append, List.length_singleton] at this; omega
    have h1_ab : List.BinomialEquiv 1 (a₁ ++ sigmaWord 3 b₀) (a₂ ++ b₂) := by
      rw [List.binomialEquiv_one_iff_count_eq]
      intro x
      have hx := hsim.count_eq (by omega) x
      rw [hw₁_eq, sigmaExpand_append, sigmaExpand_singleton] at hx
      simp only [List.count_append, count_sigmaExpand, count_sigmaWord, hu'2, hw₂2] at hx ⊢
      omega
    obtain ⟨⟨a, ha⟩, _⟩ := ha₁
    obtain ⟨⟨a', ha'⟩, _⟩ := ha₂
    obtain ⟨⟨b', hb'⟩, _⟩ := hb₂
    have hcnt_eq : ∀ x, a₁.count x + 1 = a₂.count x + b₂.count x := fun x ↦ by
      simpa [List.count_append, count_sigmaWord] using h1_ab.count_eq le_rfl x
    have hrew : a₁ ++ sigmaExpand 3 w₁ = a₁ ++ sigmaExpand 3 u' ++ sigmaWord 3 b₀ := by
      rw [hw₁_eq, sigmaExpand_append, sigmaExpand_singleton, List.append_assoc]
    have ha₂_le := count_le_one_of_infix_sigmaWord ha'.isInfix
    have hb₂_le := count_le_one_of_infix_sigmaWord hb'.isInfix
    let c : ZMod 3 := a - 1
    let c' : ZMod 3 := a' - 2
    by_cases hcc' : c = c'
    · let e : ZMod 3 := a
      have hce : c ≠ e := (ne_sub_one hm2 a).symm
      have ha₁_arc' : a₁ = cyclicArc 3 c 1 := by
        rw [eq_cyclicArc_of_suffix_sigmaWord ha, ha₁1]; rfl
      have ha₂_arc' : a₂ = cyclicArc 3 c 2 := by
        have hsub : a' - ((2 : ℕ) : ZMod 3) = c := by simpa [c'] using hcc'.symm
        rw [eq_cyclicArc_of_suffix_sigmaWord ha', ha₂2, hsub]
      have ha₁c1 : a₁.count c = 1 := by
        rw [ha₁_arc']; simp
      have ha₁e0 : a₁.count e = 0 := by
        rw [ha₁_arc', count_cyclicArc c e (by omega), ite_eq_right]
        have h1' : e - c = (1 : ZMod 3) := by simp only [e, c]; ring
        rw [h1', ZMod.val_one'' (by decide)]; omega
      have ha₂e1 : a₂.count e = 1 := by
        rw [ha₂_arc', count_cyclicArc c e (by omega), ite_eq_left]
        have h1' : e - c = (1 : ZMod 3) := by simp only [e, c]; ring
        rw [h1', ZMod.val_one'' (by decide)]; omega
      have ha₂c1 : a₂.count c = 1 := by
        have := hcnt_eq c; have := ha₂_le c; have := hb₂_le c; omega
      have hb₂e0 : b₂.count e = 0 := by have := hcnt_eq e; omega
      have hwb1 : 1 ≤ List.wordBinom (a₁ ++ sigmaWord 3 b₀) [c, e] := by
        rw [List.wordBinom_pair_append, ha₁c1, count_sigmaWord]; omega
      have hwb2 : List.wordBinom (a₂ ++ b₂) [c, e] ≤ 1 := by
        rw [List.wordBinom_pair_append, hb₂e0, mul_zero, add_zero]
        have hb₂ce0 : List.wordBinom b₂ [c, e] = 0 := by
          have := List.wordBinom_pair_add_swap b₂ hce; rw [hb₂e0, mul_zero] at this; omega
        have ha₂ce_le : List.wordBinom a₂ [c, e] ≤ 1 := by
          have := List.wordBinom_pair_add_swap a₂ hce; rw [ha₂c1, ha₂e1] at this; omega
        omega
      have hu'e_lt : u'.count e < 2 := by
        have hle : u'.count e ≤ 2 := hu'2 ▸ List.count_le_length
        refine lt_of_le_of_ne hle fun heq2 ↦ ?_
        have hu'_ee := eq_pair_of_count_two_three hu'2 heq2
        have hfac_u' : a₁ ++ sigmaExpand 3 u' ++ [] ∈
            InfiniteWord.oneSidedWordFactors (word 3) := by
          obtain ⟨i, hi⟩ := hf₁
          refine ⟨i, ?_⟩
          have htake := congrArg (List.take 7) hi
          have hlen10 : (a₁ ++ sigmaExpand 3 w₁).length = 10 := by simp [ha₁1, hw₁3]
          have hlen7 : (a₁ ++ sigmaExpand 3 u').length = 7 := by simp [ha₁1, hu'2]
          rw [InfiniteWord.infSlice_take, hlen10, Nat.min_eq_left (by omega), hrew,
            ← hlen7, List.take_left] at htake
          simpa [ha₁1, hu'2] using htake
        have ha₁_in : a₁ ∈ properSuffixSet 3 := ⟨⟨a, ha⟩, ha₁_lt⟩
        exact (surrounding_ne_three ha₁_in (by omega) hfac_u' hu'_ee).1 ha₁0 a ha rfl
      have hpair := (List.binomialEquiv_two_iff.mp hsim).2 c e
      rw [hrew, wordBinom_pair_bordered_of_ne a₁ u' (sigmaWord 3 b₀) hce,
        wordBinom_pair_bordered_of_ne a₂ w₂ b₂ hce, ha₁c1, count_sigmaWord, ha₂c1, hb₂e0,
        hu'2, hw₂2, show (2 : ℕ).choose 2 = 1 by decide] at hpair
      have hsum_w₂ : ∑ x ∈ cyclicIoc 3 e c, w₂.count x ≤ 2 := by
        simpa [hw₂2] using sum_count_le_length w₂ (cyclicIoc 3 e c)
      have hsum_u' : 0 < ∑ x ∈ cyclicIoc 3 e c, u'.count x := by
        have hsub_ioc : cyclicIoc 3 e c = Finset.univ.erase e := by
          simpa [e, c] using cyclicIoc_self_sub_one hm2 a
        rw [hsub_ioc]
        have htot := sum_count_univ u'
        have hadd := Finset.add_sum_erase Finset.univ (fun x ↦ u'.count x) (Finset.mem_univ e)
        omega
      have ha₁ce_le : List.wordBinom (a₁ ++ sigmaWord 3 b₀) [c, e] ≤ 3 := by
        rw [List.wordBinom_pair_append, ha₁c1, count_sigmaWord]
        have h1' : List.wordBinom a₁ [c, e] = 0 := by
          have := List.wordBinom_pair_add_swap a₁ hce; rw [ha₁e0, mul_zero] at this; omega
        have h2' : List.wordBinom (sigmaWord 3 b₀) [c, e] ≤ 1 := by
          rw [wordBinom_pair_sigmaWord b₀ hce]; split_ifs <;> omega
        omega
      omega
    · let e : ZMod 3 := c - 1
      have hec : e ≠ c := (ne_sub_one hm2 c).symm
      have ha₁c1 : a₁.count c = 1 := by
        rw [eq_cyclicArc_of_suffix_sigmaWord ha, ha₁1]; simp [c]
      have ha₂c1 : a₂.count c = 1 := by
        have := hcnt_eq c; have := ha₂_le c; have := hb₂_le c; omega
      have hb₂c1 : b₂.count c = 1 := by
        have := hcnt_eq c; have := ha₂_le c; have := hb₂_le c; omega
      have hcc'_pos : 0 < (c - c').val := Nat.pos_of_ne_zero fun h0 ↦
        hcc' (sub_eq_zero.mp (by rw [← ZMod.natCast_zmod_val (c - c'), h0, Nat.cast_zero]))
      have ha₂_arc' : a₂ = cyclicArc 3 c' 2 := by
        rw [eq_cyclicArc_of_suffix_sigmaWord ha', ha₂2]; rfl
      have ha₁_arc' : a₁ = cyclicArc 3 c 1 := by
        rw [eq_cyclicArc_of_suffix_sigmaWord ha, ha₁1]; rfl
      have hcc'_lt : (c - c').val < 2 := by
        rw [ha₂_arc', count_cyclicArc c' c (by omega)] at ha₂c1
        by_contra h; rw [ite_eq_right h] at ha₂c1; omega
      have hec'_val : (e - c').val = (c - c').val - 1 := by
        have h1' : e - c' = (((c - c').val - 1 : ℕ) : ZMod 3) := by
          rw [Nat.cast_sub hcc'_pos, ZMod.natCast_zmod_val, Nat.cast_one]; simp only [e]; ring
        rw [h1', ZMod.val_natCast_of_lt (by have := ZMod.val_lt (c - c'); omega)]
      have ha₂e1 : a₂.count e = 1 := by
        rw [ha₂_arc', count_cyclicArc c' e (by omega), hec'_val, ite_eq_left (by omega)]
      have ha₁e0 : a₁.count e = 0 := by
        rw [ha₁_arc', count_cyclicArc c e (by omega), ite_eq_right]
        have h1' : e - c = ((2 : ℕ) : ZMod 3) := by
          rw [show (2 : ℕ) = 3 - 1 by rfl, Nat.cast_sub (by omega : 1 ≤ 3),
            ZMod.natCast_self, Nat.cast_one]; simp only [e]; ring
        rw [h1', ZMod.val_natCast_of_lt (by omega)]; omega
      have ha₂ec1 : List.wordBinom a₂ [e, c] = 1 := by
        rw [ha₂_arc', wordBinom_pair_cyclicArc c' (by omega) hec, hec'_val, ite_eq_left (by omega)]
      have hwb1 : List.wordBinom (a₁ ++ sigmaWord 3 b₀) [e, c] ≤ 1 := by
        rw [List.wordBinom_pair_append, ha₁e0, zero_mul, add_zero]
        have ha₁ec0 : List.wordBinom a₁ [e, c] = 0 := by
          have := List.wordBinom_pair_add_swap a₁ hec; rw [ha₁e0, zero_mul] at this; omega
        have hsig_le : List.wordBinom (sigmaWord 3 b₀) [e, c] ≤ 1 := by
          rw [wordBinom_pair_sigmaWord b₀ hec]; split_ifs <;> omega
        omega
      have hwb2 : 2 ≤ List.wordBinom (a₂ ++ b₂) [e, c] := by
        rw [List.wordBinom_pair_append, ha₂ec1, ha₂e1, hb₂c1]; omega
      have hstrict := wordBinom_bordered_gt_of_step (α := a₂) (β := b₂)
        (α' := a₁) (β' := sigmaWord 3 b₀) (u := w₂) (u' := u') (hw₂2.trans hu'2.symm)
        hec (by omega) (by rw [ha₂e1, hb₂c1, ha₁e0, count_sigmaWord])
      have hpair := (List.binomialEquiv_two_iff.mp hsim).2 e c
      rw [hrew] at hpair; omega

/-- Length-$\ge m^2$ characterization of $2$-binomial equivalence for factors of $\mathbf{t}_m$
($m \ge 3$): whenever $u = \alpha \sigma_m(u') \beta$ and $v = \alpha' \sigma_m(v') \beta'$ are
factors of $\mathbf{t}_m$ with $(\alpha, \beta), (\alpha', \beta') \in \mathcal{S} \times
\mathcal{P}$ and $|u|, |v| \ge m^2$, we have
$u \sim_2 v \iff \alpha = \alpha' \wedge \beta = \beta' \wedge u' \sim_1 v'$.
(For $m \ge 4$ every factor of length $\ge m^2$ already has $|u'|, |v'| \ge 3$; for $m = 3$ the
remaining cases with $|u'| = 2$ or $|v'| = 2$ occur at lengths $9, 10, 11$ and follow from the
absence of $aaa$ in $\mathbf{t}_3$.) -/
theorem bordered_binomialEquiv_two_iff_of_sq_le [NeZero m] (hm : 3 ≤ m)
    {α β α' β' u' v' : List (ZMod m)}
    (hα : α ∈ properSuffixSet m) (hβ : β ∈ properPrefixSet m)
    (hα' : α' ∈ properSuffixSet m) (hβ' : β' ∈ properPrefixSet m)
    (hu_fac : α ++ sigmaExpand m u' ++ β ∈ InfiniteWord.oneSidedWordFactors (word m))
    (hv_fac : α' ++ sigmaExpand m v' ++ β' ∈ InfiniteWord.oneSidedWordFactors (word m))
    (hu_sq : m * m ≤ (α ++ sigmaExpand m u' ++ β).length)
    (hv_sq : m * m ≤ (α' ++ sigmaExpand m v' ++ β').length) :
    List.BinomialEquiv 2 (α ++ sigmaExpand m u' ++ β) (α' ++ sigmaExpand m v' ++ β') ↔
      α = α' ∧ β = β' ∧ List.BinomialEquiv 1 u' v' := by
  have hm2 : 2 ≤ m := by omega
  by_cases hm4 : 4 ≤ m
  · have hlen_ge3 : ∀ {a b w : List (ZMod m)}, a ∈ properSuffixSet m → b ∈ properPrefixSet m →
        m * m ≤ (a ++ sigmaExpand m w ++ b).length → 3 ≤ w.length := by
      intro a b w ha hb hsq
      simp only [List.length_append, length_sigmaExpand] at hsq
      have := ha.2; have := hb.2
      by_contra hlt
      have : w.length ≤ 2 := by omega
      nlinarith
    exact bordered_binomialEquiv_two_iff hm hα hβ hα' hβ' hu_fac hv_fac
      (hlen_ge3 hα hβ hu_sq) (hlen_ge3 hα' hβ' hv_sq)
  · have hm3 : m = 3 := by omega
    subst hm3
    refine ⟨fun h2 ↦ ?_, fun ⟨h1, h2, h3⟩ ↦ h1 ▸ h2 ▸ bordered_binomialEquiv_two_of_eq hm2 h3⟩
    by_cases hge3 : 3 ≤ u'.length ∧ 3 ≤ v'.length
    · exact (bordered_binomialEquiv_two_iff (by omega) hα hβ hα' hβ' hu_fac hv_fac
        hge3.1 hge3.2).mp h2
    · have hlen_ge2 : ∀ {a b w : List (ZMod 3)}, a ∈ properSuffixSet 3 → b ∈ properPrefixSet 3 →
          9 ≤ (a ++ sigmaExpand 3 w ++ b).length → 2 ≤ w.length := by
        intro a b w ha hb hsq
        simp only [List.length_append, length_sigmaExpand] at hsq
        have := ha.2; have := hb.2; omega
      have hu'2 : 2 ≤ u'.length := hlen_ge2 hα hβ hu_sq
      have hv'2 : 2 ≤ v'.length := hlen_ge2 hα' hβ' hv_sq
      have hlen_eq : (α ++ sigmaExpand 3 u' ++ β).length =
          (α' ++ sigmaExpand 3 v' ++ β').length := h2.length_eq (by omega)
      simp only [List.length_append, length_sigmaExpand] at hlen_eq hu_sq hv_sq
      have hα_lt := hα.2; have hβ_lt := hβ.2; have hα'_lt := hα'.2; have hβ'_lt := hβ'.2
      by_cases hlen_uv : u'.length = v'.length
      · have hu2 : u'.length = 2 := by omega
        have hv2 : v'.length = 2 := by omega
        have hne_ab : 1 ≤ α.length + β.length := by omega
        by_cases hab2 : List.BinomialEquiv 2 (α ++ β) (α' ++ β')
        · by_cases hlt : (∀ c : ZMod 3, u'.count c < u'.length) ∧
              (∀ c : ZMod 3, v'.count c < v'.length)
          · exact eq_of_bordered_binomialEquiv_two_aux hm2 hα hβ hα' hβ' hne_ab hlen_uv
              (by omega) hlt.1 hlt.2 h2 hab2
          · have hmod_eq : ∀ c : ZMod 3,
                2 * (α.count c + β.count (c - 1)) + u'.count c =
                  2 * (α'.count c + β'.count (c - 1)) + v'.count c := by
              intro c
              have hpair := (List.binomialEquiv_two_iff.mp h2).2 c (c - 1)
              have hab_p := (List.binomialEquiv_two_iff.mp hab2).2 c (c - 1)
              rw [wordBinom_pair_bordered_of_ne α u' β (ne_sub_one hm2 c),
                wordBinom_pair_bordered_of_ne α' v' β' (ne_sub_one hm2 c),
                cyclicIoc_sub_one hm2 c, Finset.sum_singleton, Finset.sum_singleton,
                hab_p, hu2, hv2] at hpair
              omega
            have huv1 : List.BinomialEquiv 1 u' v' := by
              by_contra hne1
              have hpar : ∀ c : ZMod 3, u'.count c % 2 = v'.count c % 2 := fun c ↦ by
                have := hmod_eq c; omega
              have hex : ∃ c : ZMod 3, u'.count c ≠ v'.count c := by
                by_contra hall; push Not at hall
                exact hne1 (List.binomialEquiv_one_iff_count_eq.mpr hall)
              obtain ⟨x, hxne⟩ := hex
              have hule : ∀ c, u'.count c ≤ 2 := fun c ↦ hu2 ▸ List.count_le_length
              have hvle : ∀ c, v'.count c ≤ 2 := fun c ↦ hv2 ▸ List.count_le_length
              have hcases : (u'.count x = 2 ∧ v'.count x = 0) ∨
                  (u'.count x = 0 ∧ v'.count x = 2) := by
                have := hpar x; have := hule x; have := hvle x; omega
              have hboth : ∃ x₀ y₀ : ZMod 3, x₀ ≠ y₀ ∧ u' = [x₀, x₀] ∧ v' = [y₀, y₀] := by
                rcases hcases with ⟨hux2, hvx0⟩ | ⟨hux0, hvx2⟩
                · have hu_eq : u' = [x, x] := eq_pair_of_count_two_three hu2 hux2
                  have hsum_v : ∑ c : ZMod 3, v'.count c = 2 := by rw [sum_count_univ, hv2]
                  have hex_y : ∃ y : ZMod 3, y ≠ x ∧ v'.count y = 2 := by
                    by_contra hall; push Not at hall
                    have hv0 : ∀ c : ZMod 3, v'.count c = 0 := by
                      intro c
                      by_cases hcx : c = x
                      · exact hcx ▸ hvx0
                      · have hu0 : u'.count c = 0 := by
                          rw [hu_eq]; simp [Ne.symm hcx]
                        have := hpar c; have := hvle c; have := hall c hcx; omega
                    simp [hv0] at hsum_v
                  obtain ⟨y, hyx, hvy2⟩ := hex_y
                  exact ⟨x, y, hyx.symm, hu_eq, eq_pair_of_count_two_three hv2 hvy2⟩
                · have hv_eq : v' = [x, x] := eq_pair_of_count_two_three hv2 hvx2
                  have hsum_u : ∑ c : ZMod 3, u'.count c = 2 := by rw [sum_count_univ, hu2]
                  have hex_y : ∃ y : ZMod 3, y ≠ x ∧ u'.count y = 2 := by
                    by_contra hall; push Not at hall
                    have hu0 : ∀ c : ZMod 3, u'.count c = 0 := by
                      intro c
                      by_cases hcx : c = x
                      · exact hcx ▸ hux0
                      · have hv0 : v'.count c = 0 := by
                          rw [hv_eq]; simp [Ne.symm hcx]
                        have := hpar c; have := hule c; have := hall c hcx; omega
                    simp [hu0] at hsum_u
                  obtain ⟨y, hyx, huy2⟩ := hex_y
                  exact ⟨y, x, hyx, eq_pair_of_count_two_three hu2 huy2, hv_eq⟩
              obtain ⟨x₀, y₀, hxy, hu_eq, hv_eq⟩ := hboth
              have hge1 : ∀ {a b w : List (ZMod 3)} {z : ZMod 3},
                  a ∈ properSuffixSet 3 → b ∈ properPrefixSet 3 →
                  3 ≤ a.length + b.length →
                  a ++ sigmaExpand 3 w ++ b ∈ InfiniteWord.oneSidedWordFactors (word 3) →
                  w = [z, z] → 1 ≤ a.count z + b.count (z - 1) := by
                intro a b w z ha hb h3 hfac hwz
                obtain ⟨⟨c₁, hc₁⟩, ha_lt⟩ := ha
                obtain ⟨⟨d₁, hd₁⟩, _⟩ := hb
                have hsur := surrounding_ne_three ⟨⟨c₁, hc₁⟩, ha_lt⟩ (by simp [hwz]) hfac hwz
                have hc₁_ne : c₁ ≠ z := hsur.1 (by intro h; simp [h] at h3; omega) c₁ hc₁
                have hd₁_ne : d₁ ≠ z := hsur.2 (by intro h; simp [h] at h3; omega) d₁ hd₁
                rcases (by omega : a.length = 2 ∨ b.length = 2) with ha2 | hb2
                · have := zmod3_suffix2_count hc₁ ha2 hc₁_ne; omega
                · have := zmod3_prefix2_count_pred hd₁ hb2 hd₁_ne; omega
              have h1x := hge1 hα hβ (by omega) hu_fac hu_eq
              have h1y := hge1 hα' hβ' (by omega) hv_fac hv_eq
              have hα_le : ∀ z, α.count z ≤ 1 :=
                count_le_one_of_infix_sigmaWord hα.1.choose_spec.isInfix
              have hβ_le : ∀ z, β.count z ≤ 1 :=
                count_le_one_of_infix_sigmaWord hβ.1.choose_spec.isInfix
              have hα'_le : ∀ z, α'.count z ≤ 1 :=
                count_le_one_of_infix_sigmaWord hα'.1.choose_spec.isInfix
              have hβ'_le : ∀ z, β'.count z ≤ 1 :=
                count_le_one_of_infix_sigmaWord hβ'.1.choose_spec.isInfix
              have hux0 : u'.count x₀ = 2 := by rw [hu_eq]; simp
              have hvx0 : v'.count x₀ = 0 := by rw [hv_eq]; simp [hxy.symm]
              have huy0 : u'.count y₀ = 0 := by rw [hu_eq]; simp [hxy]
              have hvy0 : v'.count y₀ = 2 := by rw [hv_eq]; simp
              have hmx := hmod_eq x₀
              have hmy := hmod_eq y₀
              rw [hux0, hvx0] at hmx
              rw [huy0, hvy0] at hmy
              have hα'x1 : α'.count x₀ = 1 := by
                have := hα'_le x₀; have := hβ'_le (x₀ - 1); omega
              have hβ'x1 : β'.count (x₀ - 1) = 1 := by
                have := hα'_le x₀; have := hβ'_le (x₀ - 1); omega
              have hαy1 : α.count y₀ = 1 := by
                have := hα_le y₀; have := hβ_le (y₀ - 1); omega
              have hβy1 : β.count (y₀ - 1) = 1 := by
                have := hα_le y₀; have := hβ_le (y₀ - 1); omega
              have hsur_u := surrounding_ne_three hα (by simp [hu_eq]) hu_fac hu_eq
              have hsur_v := surrounding_ne_three hα' (by simp [hv_eq]) hv_fac hv_eq
              let c₁ := hα.1.choose
              let d₁ := hβ.1.choose
              let c₂ := hα'.1.choose
              let d₂ := hβ'.1.choose
              have hc₁ : α <:+ sigmaWord 3 c₁ := hα.1.choose_spec
              have hd₁ : β <+: sigmaWord 3 d₁ := hβ.1.choose_spec
              have hc₂ : α' <:+ sigmaWord 3 c₂ := hα'.1.choose_spec
              have hd₂ : β' <+: sigmaWord 3 d₂ := hβ'.1.choose_spec
              have hc₁_ne : c₁ ≠ x₀ := hsur_u.1 (by intro h; simp [h] at hu_sq; omega) c₁ hc₁
              have hd₁_ne : d₁ ≠ x₀ := hsur_u.2 (by intro h; simp [h] at hu_sq; omega) d₁ hd₁
              have hc₂_ne : c₂ ≠ y₀ := hsur_v.1 (by intro h; simp [h] at hv_sq; omega) c₂ hc₂
              have hd₂_ne : d₂ ≠ y₀ := hsur_v.2 (by intro h; simp [h] at hv_sq; omega) d₂ hd₂
              have hs1_imp : α.length = 2 → α.count x₀ = 1 := fun h2' ↦
                zmod3_suffix2_count hc₁ h2' hc₁_ne
              have hp1_imp : β.length = 2 → β.count (x₀ - 1) = 1 := fun h2' ↦
                zmod3_prefix2_count_pred hd₁ h2' hd₁_ne
              have hs2_imp : α'.length = 2 → α'.count y₀ = 1 := fun h2' ↦
                zmod3_suffix2_count hc₂ h2' hc₂_ne
              have hp2_imp : β'.length = 2 → β'.count (y₀ - 1) = 1 := fun h2' ↦
                zmod3_prefix2_count_pred hd₂ h2' hd₂_ne
              have hsum3 : α.length + β.length = 3 := by
                by_contra hne3
                have h4 : α.length = 2 ∧ β.length = 2 := by omega
                have := hs1_imp h4.1; have := hp1_imp h4.2
                have := hα'_le x₀; have := hβ'_le (x₀ - 1); omega
              have hsum3' : α'.length + β'.length = 3 := by
                have := hab2.length_eq (by omega)
                simp only [List.length_append] at this; omega
              have hxy_cases : y₀ = x₀ + 1 ∨ y₀ = x₀ + 2 := by
                rcases zmod3_cases y₀ x₀ with rfl | h1 | h2
                · exact absurd rfl hxy
                · exact Or.inl h1
                · exact Or.inr h2
              have h3z : (3 : ZMod 3) = 0 := ZMod.natCast_self 3
              rcases hxy_cases with hy1 | hy2
              · have hx_sub : x₀ - 1 = x₀ + 2 := by
                  calc x₀ - 1 = x₀ + 3 - 1 := by rw [h3z, add_zero]
                    _ = x₀ + 2 := by ring
                have hy_sub : y₀ - 1 = x₀ := by rw [hy1]; ring
                exact elim_succ_three hα hβ hα' hβ' hsum3 hsum3'
                  (hy1 ▸ hαy1) (hy_sub ▸ hβy1) hα'x1 (hx_sub ▸ hβ'x1)
                  hs1_imp (hx_sub ▸ hp1_imp) (hy1 ▸ hs2_imp) (hy_sub ▸ hp2_imp) hab2
              · have hx_eq : x₀ = y₀ + 1 := by
                  calc x₀ = x₀ + 3 := by rw [h3z, add_zero]
                    _ = x₀ + 2 + 1 := by ring
                    _ = y₀ + 1 := by rw [← hy2]
                have hy_sub : y₀ - 1 = y₀ + 2 := by
                  calc y₀ - 1 = y₀ + 3 - 1 := by rw [h3z, add_zero]
                    _ = y₀ + 2 := by ring
                have hx_sub : x₀ - 1 = y₀ := by rw [hx_eq]; ring
                exact elim_succ_three hα' hβ' hα hβ hsum3' hsum3
                  (hx_eq ▸ hα'x1) (hx_sub ▸ hβ'x1) hαy1 (hy_sub ▸ hβy1)
                  hs2_imp (hy_sub ▸ hp2_imp) (hx_eq ▸ hs1_imp) (hx_sub ▸ hp1_imp) hab2.symm
            have hsig : List.BinomialEquiv 2 (sigmaExpand 3 u') (sigmaExpand 3 v') :=
              (sigmaExpand_binomialEquiv_two_iff hm2 u' v').mpr huv1
            have hsum_eq : ∀ c d : ZMod 3, α.count c + β.count d = α'.count c + β'.count d := by
              intro c d
              have hpair := (List.binomialEquiv_two_iff.mp h2).2 c d
              have hab_pair := (List.binomialEquiv_two_iff.mp hab2).2 c d
              have hsig_pair := (List.binomialEquiv_two_iff.mp hsig).2 c d
              rw [wordBinom_pair_bordered, wordBinom_pair_bordered, hab_pair, hsig_pair,
                hu2, hv2] at hpair
              omega
            have hsum3_u : α.length + β.length = α'.length + β'.length := by
              have hlen2 := h2.length_eq (by omega)
              simp only [List.length_append, length_sigmaExpand, hu2, hv2] at hlen2
              omega
            have hα_pos : 0 < α.length := by
              have hlt1 : α'.length < 3 := hα'_lt
              have hlt2 : β'.length < 3 := hβ'_lt
              have hlt3 : β.length < 3 := hβ_lt
              have hlt4 : α.length < 3 := hα_lt
              omega
            have hβ_pos : 0 < β.length := by
              have hlt1 : α'.length < 3 := hα'_lt
              have hlt2 : β'.length < 3 := hβ'_lt
              have hlt3 : α.length < 3 := hα_lt
              have hlt4 : β.length < 3 := hβ_lt
              omega
            have hα_ne : α ≠ [] := fun h ↦ by simp [h] at hα_pos
            have hβ_ne : β ≠ [] := fun h ↦ by simp [h] at hβ_pos
            have hα_le : ∀ c, α.count c ≤ 1 :=
              count_le_one_of_infix_sigmaWord hα.1.choose_spec.isInfix
            have hβ_le : ∀ d, β.count d ≤ 1 :=
              count_le_one_of_infix_sigmaWord hβ.1.choose_spec.isInfix
            have hα'_le : ∀ c, α'.count c ≤ 1 :=
              count_le_one_of_infix_sigmaWord hα'.1.choose_spec.isInfix
            have hβ'_le : ∀ d, β'.count d ≤ 1 :=
              count_le_one_of_infix_sigmaWord hβ'.1.choose_spec.isInfix
            let c₀ := α.head hα_ne
            let d₀ := β.head hβ_ne
            have hαc₀ : α.count c₀ = 1 := by
              have h1 := List.count_pos_iff.mpr (List.head_mem hα_ne)
              have h2' := hα_le c₀
              exact Nat.le_antisymm h2' h1
            have hβd₀ : β.count d₀ = 1 := by
              have h1 := List.count_pos_iff.mpr (List.head_mem hβ_ne)
              have h2' := hβ_le d₀
              exact Nat.le_antisymm h2' h1
            have h2_0 := hsum_eq c₀ d₀
            rw [hαc₀, hβd₀] at h2_0
            have hα'c₀ : α'.count c₀ = 1 := by
              have := hα'_le c₀; have := hβ'_le d₀; omega
            have hβ'd₀ : β'.count d₀ = 1 := by
              have := hα'_le c₀; have := hβ'_le d₀; omega
            have hα_sim : List.BinomialEquiv 1 α α' := List.binomialEquiv_one_iff_count_eq.mpr
              fun c ↦ by have := hsum_eq c d₀; rw [hβd₀, hβ'd₀] at this; omega
            have hβ_sim : List.BinomialEquiv 1 β β' := List.binomialEquiv_one_iff_count_eq.mpr
              fun d ↦ by have := hsum_eq c₀ d; rw [hαc₀, hα'c₀] at this; omega
            exact ⟨(eq_of_binomialEquiv_one_of_infix_sigmaWord hα.1.choose_spec.isInfix
                hα'.1.choose_spec.isInfix hα_lt hα'_lt).mp hα_sim,
              (eq_of_binomialEquiv_one_of_infix_sigmaWord hβ.1.choose_spec.isInfix
                hβ'.1.choose_spec.isInfix hβ_lt hβ'_lt).mp hβ_sim, huv1⟩
        · exact absurd h2
            (not_bordered_binomialEquiv_two_of_not_border_equiv hα hβ hα' hβ' hab2 hlen_uv)
      · have hdiff1 : u'.length = 3 ∧ v'.length = 2 ∨ u'.length = 2 ∧ v'.length = 3 := by
          omega
        rcases hdiff1 with ⟨hu3, hv2⟩ | ⟨hu2, hv3⟩
        · exact absurd h2 (no_bordered_23_three hα hβ hα' hβ' hu_fac hv_fac hu3 hv2)
        · exact absurd h2.symm (no_bordered_23_three hα' hβ' hα hβ hv_fac hu_fac hv3 hu2)

end SmallLengthEquiv

end Papers.arxiv_2112_05347
