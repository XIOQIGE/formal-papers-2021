module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefano Della Fiore and Marco Dalai,
   "A note on $\overline{2}$-separable codes and $B_2$ codes", arXiv:2106.13196 (v1),
   https://arxiv.org/abs/2106.13196. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.SeparableCode.Basic
public import PaperLib.InformationTheory.Coding.SeparableCode.EntropyBound

/-!
# Upper Bounds on the Rate of $q$-ary $\overline{2}$-Separable Codes

This module formalizes the Della Fiore–Dalai information-theoretic upper bound on the asymptotic
rate of $q$-ary $\overline{2}$-separable block codes (`arXiv:2106.13196v1`, Section 2):

1. **Off-diagonal collision alphabet and symbol map**: defines the $(q(q - 1) + 1)$-element
   collision alphabet `Papers.arxiv_2106_13196.SeparableCollisionAlphabet` representing
   $D = \{(x, y) \in [0, q - 1]^2 : x \neq y\} \cup \{0\}$ and the coordinate collision map
   `Papers.arxiv_2106_13196.separableCollisionPhi` sending equal symbol pairs to `none` and
   distinct symbol pairs to `some ⟨(x, y), h⟩`, together with cardinality formulas and cross-pair
   descendant equality (`Papers.arxiv_2106_13196.pair_eq_of_separableCollisionPhi_eq`).
2. **Coordinatewise suffix collision map and off-diagonal injectivity**: defines
   `Papers.arxiv_2106_13196.separableCollisionMap` on length-$f$ suffix pairs and proves that for
   every $q$-ary $\overline{2}$-separable code `C`, the induced suffix map is injective across all
   off-diagonal same-prefix codeword pairs
   (`Papers.arxiv_2106_13196.injOn_separableCollisionMap_samePrefixPairs`) as well as within each
   individual prefix bucket (`Papers.arxiv_2106_13196.injOn_separableCollisionMap_prefixBucket`),
   and that at least a $1 / q$ fraction of same-prefix pairs collide at every suffix coordinate
   (`Papers.arxiv_2106_13196.card_samePrefixPairs_le_mul_filter_separableCollisionMap_none`).
3. **Constrained maximum entropy and finite-length cardinality bounds**: evaluates the maximizing
   off-collision atom mass $1 / q^2$
   (`Papers.arxiv_2106_13196.one_sub_div_card_separableCollisionAlphabet`), computes the
   closed-form constrained maximum entropy $((2q - 1) / q) \log q$ in nats and bits
   (`Papers.arxiv_2106_13196.constrainedMaxEntropy_separableCollisionAlphabet`,
   `Papers.arxiv_2106_13196.constrainedMaxEntropy_separableCollisionAlphabet_div_log_two`), and
   derives explicit finite-$n$ upper bounds on $\log |S|$ and $\log_q |C|$
   (`Papers.arxiv_2106_13196.log_card_samePrefixPairs_le_of_isSeparableCode_two`,
   `Papers.arxiv_2106_13196.logb_card_le_of_isSeparableCode_two`).
4. **Asymptotic rate bound and binary specialization**: defines
   `Papers.arxiv_2106_13196.separableRateBound` ($R_s(q) = (2q - 1) / (3q - 1)$) and proves the
   eventual and `limsup` rate bounds $(2q - 1) / (3q - 1)$ for `Finset` and `Set` families of
   $q$-ary $\overline{2}$-separable codes
   (`Papers.arxiv_2106_13196.eventually_codeRate_le_of_isSeparableCode_two`,
   `Papers.arxiv_2106_13196.limsup_codeRate_le_of_isSeparableCode_two`,
   `Papers.arxiv_2106_13196.limsup_setCodeRate_le_of_isSeparableCode_two`,
   `Papers.arxiv_2106_13196.limsup_div_logb_ncard_le_of_isSeparableCode_two`), recovering
   Lindström's binary bound $3 / 5$ at $q = 2$
   (`Papers.arxiv_2106_13196.limsup_setCodeRate_le_three_fifths_of_isSeparableCode_two`).

## Main declarations

* `Papers.arxiv_2106_13196.SeparableCollisionAlphabet`,
  `Papers.arxiv_2106_13196.card_separableCollisionAlphabet`,
  `Papers.arxiv_2106_13196.le_card_separableCollisionAlphabet`: collision alphabet $D$ of size
  $q(q - 1) + 1$.
* `Papers.arxiv_2106_13196.separableCollisionPhi`,
  `Papers.arxiv_2106_13196.separableCollisionPhi_def`,
  `Papers.arxiv_2106_13196.separableCollisionPhi_self`,
  `Papers.arxiv_2106_13196.separableCollisionPhi_of_ne`,
  `Papers.arxiv_2106_13196.separableCollisionPhi_eq_none_iff`,
  `Papers.arxiv_2106_13196.pair_eq_of_separableCollisionPhi_eq`: coordinate collision map $\phi$
  and cross-pair set equality $\{x_1, x_4\} = \{x_2, x_3\}$.
* `Papers.arxiv_2106_13196.separableCollisionMap`,
  `Papers.arxiv_2106_13196.separableCollisionMap_def`,
  `Papers.arxiv_2106_13196.separableCollisionMap_apply`,
  `Papers.arxiv_2106_13196.separableCollisionMap_eq_const_none_iff`,
  `Papers.arxiv_2106_13196.injOn_separableCollisionMap_samePrefixPairs`,
  `Papers.arxiv_2106_13196.injOn_separableCollisionMap_prefixBucket`,
  `Papers.arxiv_2106_13196.card_samePrefixPairs_le_mul_filter_separableCollisionMap_none`:
  vector collision map $\Phi$, off-diagonal same-prefix injectivity, and per-coordinate collision
  frequency lower bound.
* `Papers.arxiv_2106_13196.one_sub_div_card_separableCollisionAlphabet`,
  `Papers.arxiv_2106_13196.constrainedMaxEntropy_separableCollisionAlphabet`,
  `Papers.arxiv_2106_13196.constrainedMaxEntropy_separableCollisionAlphabet_div_log_two`,
  `Papers.arxiv_2106_13196.log_card_samePrefixPairs_le_of_isSeparableCode_two`,
  `Papers.arxiv_2106_13196.logb_card_le_of_isSeparableCode_two`: closed-form constrained maximum
  entropy and finite-$n$ cardinality bounds.
* `Papers.arxiv_2106_13196.separableRateBound`,
  `Papers.arxiv_2106_13196.separableRateBound_def`,
  `Papers.arxiv_2106_13196.separableRateBound_two`,
  `Papers.arxiv_2106_13196.separableRateBound_pos`,
  `Papers.arxiv_2106_13196.separableRateBound_lt_two_thirds`,
  `Papers.arxiv_2106_13196.separableRateBound_lt_one`,
  `Papers.arxiv_2106_13196.eventually_codeRate_le_of_isSeparableCode_two`,
  `Papers.arxiv_2106_13196.limsup_codeRate_le_of_isSeparableCode_two`,
  `Papers.arxiv_2106_13196.limsup_setCodeRate_le_of_isSeparableCode_two`,
  `Papers.arxiv_2106_13196.limsup_div_logb_ncard_le_of_isSeparableCode_two`,
  `Papers.arxiv_2106_13196.limsup_setCodeRate_le_three_fifths_of_isSeparableCode_two`: main
  asymptotic rate upper bound $(2q - 1) / (3q - 1)$ and binary $3 / 5$ specialization.

## Source correspondence

Section `` of `unformat_2_separable_codes.tex`
(`arXiv:2106.13196v1`):
* `` (collision alphabet $D$, coordinate map $\phi$, vector map $\Phi$, and
  off-diagonal same-prefix injectivity):
  `Papers.arxiv_2106_13196.SeparableCollisionAlphabet`,
  `Papers.arxiv_2106_13196.card_separableCollisionAlphabet`,
  `Papers.arxiv_2106_13196.le_card_separableCollisionAlphabet`,
  `Papers.arxiv_2106_13196.separableCollisionPhi`,
  `Papers.arxiv_2106_13196.separableCollisionPhi_def`,
  `Papers.arxiv_2106_13196.separableCollisionPhi_self`,
  `Papers.arxiv_2106_13196.separableCollisionPhi_of_ne`,
  `Papers.arxiv_2106_13196.separableCollisionPhi_eq_none_iff`,
  `Papers.arxiv_2106_13196.pair_eq_of_separableCollisionPhi_eq`,
  `Papers.arxiv_2106_13196.separableCollisionMap`,
  `Papers.arxiv_2106_13196.separableCollisionMap_def`,
  `Papers.arxiv_2106_13196.separableCollisionMap_apply`,
  `Papers.arxiv_2106_13196.separableCollisionMap_eq_const_none_iff`,
  `Papers.arxiv_2106_13196.injOn_separableCollisionMap_samePrefixPairs`,
  `Papers.arxiv_2106_13196.injOn_separableCollisionMap_prefixBucket`,
  `Papers.arxiv_2106_13196.card_samePrefixPairs_le_mul_filter_separableCollisionMap_none`.
* ``, ``, `` (constrained maximum entropy and
  finite-$n$ bounds): `Papers.arxiv_2106_13196.one_sub_div_card_separableCollisionAlphabet`,
  `Papers.arxiv_2106_13196.constrainedMaxEntropy_separableCollisionAlphabet`,
  `Papers.arxiv_2106_13196.constrainedMaxEntropy_separableCollisionAlphabet_div_log_two`,
  `Papers.arxiv_2106_13196.log_card_samePrefixPairs_le_of_isSeparableCode_two`,
  `Papers.arxiv_2106_13196.logb_card_le_of_isSeparableCode_two`.
* `` (asymptotic rate upper bound for $q$-ary $\overline{2}$-separable codes and
  binary $q = 2$ specialization): `Papers.arxiv_2106_13196.separableRateBound`,
  `Papers.arxiv_2106_13196.separableRateBound_def`,
  `Papers.arxiv_2106_13196.separableRateBound_two`,
  `Papers.arxiv_2106_13196.separableRateBound_pos`,
  `Papers.arxiv_2106_13196.separableRateBound_lt_two_thirds`,
  `Papers.arxiv_2106_13196.separableRateBound_lt_one`,
  `Papers.arxiv_2106_13196.eventually_codeRate_le_of_isSeparableCode_two`,
  `Papers.arxiv_2106_13196.limsup_codeRate_le_of_isSeparableCode_two`,
  `Papers.arxiv_2106_13196.limsup_setCodeRate_le_of_isSeparableCode_two`,
  `Papers.arxiv_2106_13196.limsup_div_logb_ncard_le_of_isSeparableCode_two`,
  `Papers.arxiv_2106_13196.limsup_setCodeRate_le_three_fifths_of_isSeparableCode_two`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Set
export PaperLib.Set (IsSeparableCode)
end Set

namespace Papers.arxiv_2106_13196

open PaperLib.InformationTheory
open InformationTheory

/-! ### 1. Off-diagonal collision alphabet and coordinate collision map -/

section CollisionAlphabet

/-- Off-diagonal collision alphabet $D = \{(x, y) \in [0, q - 1]^2 : x \neq y\} \cup \{0\}$ for
$q$-ary $\overline{2}$-separable codes, represented as `Option {p : Fin q × Fin q // p.1 ≠ p.2}`
with `none` for the collision symbol `0` and `some ⟨(x, y), h⟩` for a distinct symbol pair. -/
abbrev SeparableCollisionAlphabet (q : ℕ) : Type :=
  Option {p : Fin q × Fin q // p.1 ≠ p.2}

/-- The collision alphabet `SeparableCollisionAlphabet q` has cardinality `q * (q - 1) + 1`. -/
theorem card_separableCollisionAlphabet (q : ℕ) :
    Fintype.card (SeparableCollisionAlphabet q) = q * (q - 1) + 1 := by
  rw [Fintype.card_option, Fintype.card_subtype]
  have hunion :
      ((Finset.univ : Finset (Fin q × Fin q)).filter fun p ↦ p.1 = p.2) ∪
        ((Finset.univ : Finset (Fin q × Fin q)).filter fun p ↦ p.1 ≠ p.2) = Finset.univ := by
    ext p
    by_cases h : p.1 = p.2 <;> simp [h]
  have hdisj : Disjoint
      ((Finset.univ : Finset (Fin q × Fin q)).filter fun p ↦ p.1 = p.2)
      ((Finset.univ : Finset (Fin q × Fin q)).filter fun p ↦ p.1 ≠ p.2) :=
    Finset.disjoint_left.mpr fun p hp1 hp2 ↦
      (Finset.mem_filter.mp hp2).2 (Finset.mem_filter.mp hp1).2
  have hpart :
      ((Finset.univ : Finset (Fin q × Fin q)).filter fun p ↦ p.1 = p.2).card +
        ((Finset.univ : Finset (Fin q × Fin q)).filter fun p ↦ p.1 ≠ p.2).card = q * q := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
    simp
  have hdiag_eq :
      ((Finset.univ : Finset (Fin q × Fin q)).filter fun p ↦ p.1 = p.2) =
        Finset.univ.image fun x : Fin q ↦ (x, x) := by
    ext ⟨x, y⟩
    simp [eq_comm]
  have hdiag : ((Finset.univ : Finset (Fin q × Fin q)).filter fun p ↦ p.1 = p.2).card = q := by
    rw [hdiag_eq, Finset.card_image_of_injective _ fun _ _ h ↦ (Prod.mk.inj h).1]
    simp
  rw [hdiag] at hpart
  have hoff : ((Finset.univ : Finset (Fin q × Fin q)).filter fun p ↦ p.1 ≠ p.2).card =
      q * (q - 1) := by
    rw [Nat.mul_sub, mul_one]
    omega
  exact congrArg (· + 1) hoff

/-- For alphabet size `2 ≤ q`, `SeparableCollisionAlphabet q` has at least `q` symbols. -/
theorem le_card_separableCollisionAlphabet {q : ℕ} (hq : 2 ≤ q) :
    q ≤ Fintype.card (SeparableCollisionAlphabet q) := by
  rw [card_separableCollisionAlphabet]
  have hmul : q * 1 ≤ q * (q - 1) := Nat.mul_le_mul_left q (by omega)
  omega

/-- Coordinate collision map $\phi : [0, q - 1]^2 \to D$ sending equal symbols `(x, x)` to `none`
and distinct symbols `(x, y)` with `x ≠ y` to `some ⟨(x, y), h⟩`. -/
def separableCollisionPhi {q : ℕ} (x y : Fin q) : SeparableCollisionAlphabet q :=
  if h : x = y then none else some ⟨(x, y), h⟩

/-- Definitional unfolding of `separableCollisionPhi`. -/
theorem separableCollisionPhi_def {q : ℕ} (x y : Fin q) :
    separableCollisionPhi x y = if h : x = y then none else some ⟨(x, y), h⟩ :=
  rfl

/-- Equal symbols map to the collision symbol `none` under `separableCollisionPhi`. -/
@[simp, grind =]
theorem separableCollisionPhi_self {q : ℕ} (x : Fin q) :
    separableCollisionPhi x x = none :=
  dite_eq_left rfl

/-- Distinct symbols `x ≠ y` map to `some ⟨(x, y), h⟩` under `separableCollisionPhi`. -/
theorem separableCollisionPhi_of_ne {q : ℕ} {x y : Fin q} (h : x ≠ y) :
    separableCollisionPhi x y = some ⟨(x, y), h⟩ :=
  dite_eq_right h

/-- `separableCollisionPhi x y` equals `none` if and only if `x = y`. -/
@[simp, grind =]
theorem separableCollisionPhi_eq_none_iff {q : ℕ} {x y : Fin q} :
    separableCollisionPhi x y = none ↔ x = y := by
  by_cases h : x = y <;> simp [separableCollisionPhi_def, h]

/-- If two symbol pairs have equal `separableCollisionPhi` values, then the cross-coalition symbol
sets `{x₁, x₄}` and `{x₂, x₃}` coincide. -/
theorem pair_eq_of_separableCollisionPhi_eq {q : ℕ} {x₁ x₂ x₃ x₄ : Fin q}
    (h : separableCollisionPhi x₁ x₂ = separableCollisionPhi x₃ x₄) :
    ({x₁, x₄} : Set (Fin q)) = {x₂, x₃} := by
  by_cases h12 : x₁ = x₂
  · subst h12
    rw [separableCollisionPhi_self, eq_comm, separableCollisionPhi_eq_none_iff] at h
    subst h
    rfl
  · by_cases h34 : x₃ = x₄
    · subst h34
      rw [separableCollisionPhi_self, separableCollisionPhi_eq_none_iff] at h
      exact absurd h h12
    · rw [separableCollisionPhi_of_ne h12, separableCollisionPhi_of_ne h34] at h
      have hpair : (x₁, x₂) = (x₃, x₄) := congrArg Subtype.val (Option.some.inj h)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
      exact Set.pair_comm x₁ x₂

end CollisionAlphabet

/-! ### 2. Vector collision map and off-diagonal same-prefix injectivity -/

section VectorCollisionMap

/-- Coordinatewise collision map $\Phi : [0, q - 1]^f \times [0, q - 1]^f \to D^f$ applying
`separableCollisionPhi` at each coordinate `j : Fin f`. -/
def separableCollisionMap {q f : ℕ} (w₁ w₂ : Fin f → Fin q) :
    Fin f → SeparableCollisionAlphabet q :=
  fun j ↦ separableCollisionPhi (w₁ j) (w₂ j)

/-- Definitional unfolding of `separableCollisionMap`. -/
theorem separableCollisionMap_def {q f : ℕ} (w₁ w₂ : Fin f → Fin q) :
    separableCollisionMap w₁ w₂ = fun j ↦ separableCollisionPhi (w₁ j) (w₂ j) :=
  rfl

/-- Coordinate evaluation of `separableCollisionMap`. -/
@[simp, grind =]
theorem separableCollisionMap_apply {q f : ℕ} (w₁ w₂ : Fin f → Fin q) (j : Fin f) :
    separableCollisionMap w₁ w₂ j = separableCollisionPhi (w₁ j) (w₂ j) :=
  rfl

/-- `separableCollisionMap w₁ w₂` equals the all-`none` vector if and only if `w₁ = w₂`. -/
@[simp]
theorem separableCollisionMap_eq_const_none_iff {q f : ℕ} {w₁ w₂ : Fin f → Fin q} :
    (separableCollisionMap w₁ w₂ = fun _ ↦ none) ↔ w₁ = w₂ := by
  simp [funext_iff]

/-- **Off-diagonal same-prefix injectivity**: for any $q$-ary $\overline{2}$-separable code
`C : Finset (Fin n → Fin q)` and prefix length `e ≤ n`, the suffix collision map
`p ↦ separableCollisionMap (suffixRestrict he p.1) (suffixRestrict he p.2)` is injective on the set
of off-diagonal codeword pairs sharing a common length-`e` prefix (across all prefix buckets). -/
theorem injOn_separableCollisionMap_samePrefixPairs {q n e : ℕ} (he : e ≤ n)
    (C : Finset (Fin n → Fin q)) (hC : (C : Set (Fin n → Fin q)).IsSeparableCode 2) :
    Set.InjOn
      (fun p : (Fin n → Fin q) × (Fin n → Fin q) ↦
        separableCollisionMap (suffixRestrict he p.1) (suffixRestrict he p.2))
      {p ∈ (samePrefixPairs he C : Set _) | p.1 ≠ p.2} := by
  rintro ⟨c₁, c₂⟩ hp₁ ⟨c₃, c₄⟩ hp₂ hΦ
  obtain ⟨hmem₁, hne₁₂⟩ := hp₁
  obtain ⟨hmem₂, -⟩ := hp₂
  dsimp only at hne₁₂ hΦ
  rw [Finset.mem_coe, mem_samePrefixPairs] at hmem₁ hmem₂
  obtain ⟨⟨hc₁, hc₂⟩, hpref₁₂⟩ := hmem₁
  obtain ⟨⟨hc₃, hc₄⟩, hpref₃₄⟩ := hmem₂
  have hdesc : ∀ k : Fin n,
      PaperLib.Set.coordDescendant ({c₁, c₄} : Set (Fin n → Fin q)) k =
        PaperLib.Set.coordDescendant ({c₂, c₃} : Set (Fin n → Fin q)) k := by
    intro k
    rw [PaperLib.Set.coordDescendant_pair, PaperLib.Set.coordDescendant_pair]
    by_cases hk : k.1 < e
    · have h12 : c₁ k = c₂ k := by simpa using congrFun hpref₁₂ ⟨k.1, hk⟩
      have h34 : c₃ k = c₄ k := by simpa using congrFun hpref₃₄ ⟨k.1, hk⟩
      rw [h12, h34]
    · let j : Fin (n - e) := ⟨k.1 - e, by omega⟩
      have hkj : (⟨e + j.1, by omega⟩ : Fin n) = k := by
        ext
        dsimp [j]
        omega
      have hj := congrFun hΦ j
      simp only [separableCollisionMap_apply, suffixRestrict_apply, hkj] at hj
      exact pair_eq_of_separableCollisionPhi_eq hj
  have hcoalition_eq : ({c₁, c₄} : Set (Fin n → Fin q)) = {c₂, c₃} := by
    by_contra hne_set
    have hsub₁ : ({c₁, c₄} : Set (Fin n → Fin q)) ⊆ (C : Set (Fin n → Fin q)) :=
      Set.pair_subset hc₁ hc₄
    have hsub₂ : ({c₂, c₃} : Set (Fin n → Fin q)) ⊆ (C : Set (Fin n → Fin q)) :=
      Set.pair_subset hc₂ hc₃
    have hfin₁ : ({c₁, c₄} : Set (Fin n → Fin q)).Finite := (Set.finite_singleton c₄).insert c₁
    have hfin₂ : ({c₂, c₃} : Set (Fin n → Fin q)).Finite := (Set.finite_singleton c₃).insert c₂
    have h1₁ : 1 ≤ ({c₁, c₄} : Set (Fin n → Fin q)).ncard := Set.one_le_ncard_insert c₁ {c₄}
    have h1₂ : 1 ≤ ({c₂, c₃} : Set (Fin n → Fin q)).ncard := Set.one_le_ncard_insert c₂ {c₃}
    have hle₁ : ({c₁, c₄} : Set (Fin n → Fin q)).ncard ≤ 2 :=
      (Set.ncard_insert_le c₁ {c₄}).trans (by simp)
    have hle₂ : ({c₂, c₃} : Set (Fin n → Fin q)).ncard ≤ 2 :=
      (Set.ncard_insert_le c₂ {c₃}).trans (by simp)
    obtain ⟨k, hk⟩ :=
      PaperLib.Set.isSeparableCode_iff.mp hC hsub₁ hsub₂ hfin₁ hfin₂ h1₁ hle₁ h1₂ hle₂ hne_set
    exact hk (hdesc k)
  rcases Set.pair_eq_pair_iff.mp hcoalition_eq with ⟨h12, -⟩ | ⟨h13, h42⟩
  · exact absurd h12 hne₁₂
  · exact Prod.ext h13 h42.symm

/-- Single-bucket specialization of `injOn_separableCollisionMap_samePrefixPairs`: for any $q$-ary
$\overline{2}$-separable code `C` and fixed length-`e` prefix `l : Fin e → Fin q`, the suffix
collision map is injective on off-diagonal codeword pairs in
`prefixBucket he C l ×ˢ prefixBucket he C l`. -/
theorem injOn_separableCollisionMap_prefixBucket {q n e : ℕ} (he : e ≤ n)
    (C : Finset (Fin n → Fin q)) (hC : (C : Set (Fin n → Fin q)).IsSeparableCode 2)
    (l : Fin e → Fin q) :
    Set.InjOn
      (fun p : (Fin n → Fin q) × (Fin n → Fin q) ↦
        separableCollisionMap (suffixRestrict he p.1) (suffixRestrict he p.2))
      {p ∈ ((prefixBucket he C l ×ˢ prefixBucket he C l) : Set _) | p.1 ≠ p.2} := by
  refine (injOn_separableCollisionMap_samePrefixPairs he C hC).mono ?_
  rintro ⟨c₁, c₂⟩ ⟨hp, hne⟩
  rw [Set.mem_prod, Finset.mem_coe, Finset.mem_coe, mem_prefixBucket, mem_prefixBucket] at hp
  exact ⟨Finset.mem_coe.mpr (mem_samePrefixPairs.mpr ⟨⟨hp.1.1, hp.2.1⟩, hp.1.2.trans hp.2.2.symm⟩),
    hne⟩

/-- At every suffix coordinate `j : Fin (n - e)`, at least a `1 / q` fraction of same-prefix
ordered pairs in `C` map to the collision symbol `none` under `separableCollisionMap`. -/
theorem card_samePrefixPairs_le_mul_filter_separableCollisionMap_none {q n e : ℕ} (he : e ≤ n)
    (C : Finset (Fin n → Fin q)) (j : Fin (n - e)) :
    (samePrefixPairs he C).card ≤
      q * ((samePrefixPairs he C).filter
        fun p ↦ separableCollisionMap (suffixRestrict he p.1) (suffixRestrict he p.2) j =
          none).card := by
  have hcs := card_samePrefixPairs_le_card_mul_suffix_eq he C j
  rw [Fintype.card_fin] at hcs
  refine hcs.trans_eq ?_
  congr 2
  exact Finset.filter_congr fun _ _ ↦ separableCollisionPhi_eq_none_iff.symm

end VectorCollisionMap

/-! ### 3. Constrained maximum entropy and finite-length cardinality bounds -/

noncomputable section

section EntropyAndFiniteBounds

private lemma card_separableCollisionAlphabet_sub_one_cast {q : ℕ} (hq : 2 ≤ q) :
    ((Fintype.card (SeparableCollisionAlphabet q) : ℝ) - 1) = (q : ℝ) * ((q : ℝ) - 1) := by
  rw [card_separableCollisionAlphabet, Nat.cast_add, Nat.cast_mul,
    Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
  ring

/-- When the collision symbol `none` carries probability mass `1 / q`, the remaining `q * (q - 1)`
off-diagonal symbols of `SeparableCollisionAlphabet q` share uniform probability mass `1 / q ^ 2`
each. -/
theorem one_sub_div_card_separableCollisionAlphabet {q : ℕ} (hq : 2 ≤ q) :
    (1 - 1 / (q : ℝ)) / ((Fintype.card (SeparableCollisionAlphabet q) : ℝ) - 1) =
      1 / (q : ℝ) ^ 2 := by
  have hq_r : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hq_ne : (q : ℝ) ≠ 0 := by linarith
  have hq1_ne : (q : ℝ) - 1 ≠ 0 := by linarith
  rw [card_separableCollisionAlphabet_sub_one_cast hq]
  field_simp [hq_ne, hq1_ne]

private lemma sepcode_beta_eq {q : ℕ} (hq : 2 ≤ q) :
    (1 + ((q : ℝ) - 1) *
      Real.logb q
        ((q : ℝ) * ((Fintype.card (SeparableCollisionAlphabet q) : ℝ) - 1) /
          ((q : ℝ) - 1))) / (q : ℝ) =
      (2 * (q : ℝ) - 1) / (q : ℝ) := by
  have hq1 : (1 : ℝ) < q := by exact_mod_cast (by omega : 1 < q)
  have hq1_ne : (q : ℝ) - 1 ≠ 0 := by linarith
  have harg : (q : ℝ) * ((Fintype.card (SeparableCollisionAlphabet q) : ℝ) - 1) /
      ((q : ℝ) - 1) = (q : ℝ) ^ (2 : ℕ) := by
    rw [card_separableCollisionAlphabet_sub_one_cast hq]
    field_simp [hq1_ne]
  rw [harg, Real.logb_pow, Real.logb_self_eq_one hq1]
  ring

private lemma sepcode_beta_div_add_one {q : ℕ} (hq : 2 ≤ q) :
    ((2 * (q : ℝ) - 1) / (q : ℝ)) / ((2 * (q : ℝ) - 1) / (q : ℝ) + 1) =
      (2 * (q : ℝ) - 1) / (3 * (q : ℝ) - 1) := by
  have hq_r : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hq_ne : (q : ℝ) ≠ 0 := by linarith
  have h3q_ne : 3 * (q : ℝ) - 1 ≠ 0 := by linarith
  field_simp [hq_ne, h3q_ne]
  ring

/-- Closed-form constrained maximum entropy (in nats) over `SeparableCollisionAlphabet q` subject to
collision mass at least `1 / q`: for `2 ≤ q`, it equals `((2 * q - 1) / q) * Real.log q`. -/
theorem constrainedMaxEntropy_separableCollisionAlphabet {q : ℕ} (hq : 2 ≤ q) :
    constrainedMaxEntropy (Fintype.card (SeparableCollisionAlphabet q)) (1 / (q : ℝ)) =
      ((2 * (q : ℝ) - 1) / (q : ℝ)) * Real.log q := by
  rw [constrainedMaxEntropy_inv_natCast hq (le_card_separableCollisionAlphabet hq),
    sepcode_beta_eq hq]

/-- Base-$2$ counterpart of `constrainedMaxEntropy_separableCollisionAlphabet`: in bits, the
constrained maximum entropy over `SeparableCollisionAlphabet q` with collision mass at least `1 / q`
equals `Real.logb 2 q * ((2 * q - 1) / q)`. -/
theorem constrainedMaxEntropy_separableCollisionAlphabet_div_log_two {q : ℕ} (hq : 2 ≤ q) :
    constrainedMaxEntropy (Fintype.card (SeparableCollisionAlphabet q)) (1 / (q : ℝ)) /
      Real.log 2 =
      Real.logb 2 q * ((2 * (q : ℝ) - 1) / (q : ℝ)) := by
  rw [constrainedMaxEntropy_separableCollisionAlphabet hq, Real.logb]
  ring

/-- Finite-length entropy upper bound on the number of same-prefix codeword pairs of a nonempty
$q$-ary $\overline{2}$-separable code `C : Finset (Fin n → Fin q)` for `2 ≤ q` and `e ≤ n`. -/
theorem log_card_samePrefixPairs_le_of_isSeparableCode_two {q n e : ℕ} (hq : 2 ≤ q)
    (he : e ≤ n) (C : Finset (Fin n → Fin q)) (hC_ne : C.Nonempty)
    (hC : (C : Set (Fin n → Fin q)).IsSeparableCode 2) :
    Real.log ((samePrefixPairs he C).card : ℝ) ≤
      (n - e : ℝ) * (((2 * (q : ℝ) - 1) / (q : ℝ)) * Real.log q) +
        ((q : ℝ) ^ e / C.card) * Real.log C.card := by
  have hle := log_card_samePrefixPairs_le hq (le_card_separableCollisionAlphabet hq) none
    separableCollisionPhi (fun _ _ ↦ separableCollisionPhi_eq_none_iff) he C hC_ne
    (injOn_separableCollisionMap_samePrefixPairs he C hC)
  rwa [constrainedMaxEntropy_separableCollisionAlphabet hq] at hle

/-- Explicit finite-$n$ upper bound on `Real.logb q C.card` for any $q$-ary $\overline{2}$-separable
code `C : Finset (Fin n → Fin q)` with `2 ≤ q` and `4 ≤ C.card`. -/
theorem logb_card_le_of_isSeparableCode_two {q n : ℕ} (hq : 2 ≤ q)
    (C : Finset (Fin n → Fin q)) (hM : 4 ≤ C.card)
    (hC : (C : Set (Fin n → Fin q)).IsSeparableCode 2) :
    Real.logb q C.card ≤
      ((2 * (q : ℝ) - 1) / (3 * (q : ℝ) - 1)) * n +
        (((q : ℝ) - 1) * (Real.logb q (Real.logb 2 C.card) + 1) +
          2 * (q : ℝ) * Real.logb q 2) / (3 * (q : ℝ) - 1) := by
  have hle := logb_card_le_of_samePrefix_injOn hq (le_card_separableCollisionAlphabet hq) none
    separableCollisionPhi (fun _ _ ↦ separableCollisionPhi_eq_none_iff) C hM
    (fun e he ↦ injOn_separableCollisionMap_samePrefixPairs he C hC)
  dsimp only at hle
  rw [sepcode_beta_eq hq, sepcode_beta_div_add_one hq] at hle
  refine hle.trans_eq ?_
  have hq_r : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hq_ne : (q : ℝ) ≠ 0 := by linarith
  have h3q_ne : 3 * (q : ℝ) - 1 ≠ 0 := by linarith
  have hden_pos : 0 < (2 * (q : ℝ) - 1) / (q : ℝ) + 1 :=
    add_pos (div_pos (by linarith) (by linarith)) one_pos
  congr 1
  field_simp [hq_ne, h3q_ne, hden_pos.ne']
  ring

end EntropyAndFiniteBounds

/-! ### 4. Asymptotic rate upper bound for $q$-ary $\overline{2}$-separable codes -/

section AsymptoticRateBound

/-- Della Fiore–Dalai asymptotic rate upper bound `(2 * q - 1) / (3 * q - 1)` for $q$-ary
$\overline{2}$-separable codes. -/
def separableRateBound (q : ℕ) : ℝ :=
  (2 * (q : ℝ) - 1) / (3 * (q : ℝ) - 1)

/-- Definitional unfolding of `separableRateBound`. -/
theorem separableRateBound_def (q : ℕ) :
    separableRateBound q = (2 * (q : ℝ) - 1) / (3 * (q : ℝ) - 1) :=
  rfl

/-- At `q = 2`, `separableRateBound 2 = 3 / 5`, coinciding with Lindström's binary bound. -/
@[simp, grind =]
theorem separableRateBound_two : separableRateBound 2 = 3 / 5 := by
  norm_num [separableRateBound_def]

/-- For alphabet size `2 ≤ q`, `separableRateBound q` is strictly positive. -/
theorem separableRateBound_pos {q : ℕ} (hq : 2 ≤ q) : 0 < separableRateBound q := by
  have hq_r : (2 : ℝ) ≤ q := by exact_mod_cast hq
  rw [separableRateBound_def]
  exact div_pos (by linarith) (by linarith)

/-- For alphabet size `2 ≤ q`, `separableRateBound q < 2 / 3`. -/
theorem separableRateBound_lt_two_thirds {q : ℕ} (hq : 2 ≤ q) :
    separableRateBound q < 2 / 3 := by
  have hq_r : (2 : ℝ) ≤ q := by exact_mod_cast hq
  rw [separableRateBound_def, div_lt_div_iff₀ (by linarith) (by norm_num)]
  linarith

/-- For alphabet size `2 ≤ q`, `separableRateBound q < 1` (strictly improving the trivial rate bound
`1`). -/
theorem separableRateBound_lt_one {q : ℕ} (hq : 2 ≤ q) : separableRateBound q < 1 :=
  (separableRateBound_lt_two_thirds hq).trans (by norm_num)

/-- Eventual upper bound on the base-$q$ rate of any `Finset` family of $q$-ary
$\overline{2}$-separable codes for `2 ≤ q`: for every `ε > 0`, eventually
`codeRate q (C n) ≤ (2 * q - 1) / (3 * q - 1) + ε`. -/
theorem eventually_codeRate_le_of_isSeparableCode_two {q : ℕ} (hq : 2 ≤ q)
    (C : ∀ n : ℕ, Finset (Fin n → Fin q))
    (hC : ∀ n : ℕ, (C n : Set (Fin n → Fin q)).IsSeparableCode 2) :
    ∀ ε > 0, ∀ᶠ n in Filter.atTop,
      codeRate q (C n) ≤ (2 * (q : ℝ) - 1) / (3 * (q : ℝ) - 1) + ε := by
  intro ε hε
  have hev := eventually_codeRate_le_of_samePrefix_injOn hq
    (le_card_separableCollisionAlphabet hq) none separableCollisionPhi
    (fun _ _ ↦ separableCollisionPhi_eq_none_iff) C
    (fun n e he ↦ injOn_separableCollisionMap_samePrefixPairs he (C n) (hC n)) hε
  dsimp only at hev
  rwa [sepcode_beta_eq hq, sepcode_beta_div_add_one hq] at hev

/-- Asymptotic `limsup` rate upper bound for any `Finset` family of $q$-ary $\overline{2}$-separable
codes with `2 ≤ q`: `limsup (codeRate q (C n)) ≤ (2 * q - 1) / (3 * q - 1)`. -/
theorem limsup_codeRate_le_of_isSeparableCode_two {q : ℕ} (hq : 2 ≤ q)
    (C : ∀ n : ℕ, Finset (Fin n → Fin q))
    (hC : ∀ n : ℕ, (C n : Set (Fin n → Fin q)).IsSeparableCode 2) :
    Filter.limsup (fun n ↦ codeRate q (C n)) Filter.atTop ≤
      (2 * (q : ℝ) - 1) / (3 * (q : ℝ) - 1) :=
  limsup_codeRate_le_of_eventually hq (eventually_codeRate_le_of_isSeparableCode_two hq C hC)

/-- Asymptotic `limsup` rate upper bound for any `Set` family of $q$-ary $\overline{2}$-separable
codes with `2 ≤ q`: `limsup (setCodeRate q (C n)) ≤ (2 * q - 1) / (3 * q - 1)`. -/
theorem limsup_setCodeRate_le_of_isSeparableCode_two {q : ℕ} (hq : 2 ≤ q)
    (C : ∀ n : ℕ, Set (Fin n → Fin q))
    (hC : ∀ n : ℕ, (C n).IsSeparableCode 2) :
    Filter.limsup (fun n ↦ setCodeRate q (C n)) Filter.atTop ≤
      (2 * (q : ℝ) - 1) / (3 * (q : ℝ) - 1) := by
  let F : ∀ n : ℕ, Finset (Fin n → Fin q) := fun n ↦ (C n).toFinite.toFinset
  have hrate : (fun n ↦ setCodeRate q (C n)) = fun n ↦ codeRate q (F n) := by
    ext n
    rw [← (C n).toFinite.coe_toFinset, setCodeRate_coe]
  have hF : ∀ n : ℕ, (F n : Set (Fin n → Fin q)).IsSeparableCode 2 := fun n ↦ by
    rw [(C n).toFinite.coe_toFinset]
    exact hC n
  rw [hrate]
  exact limsup_codeRate_le_of_isSeparableCode_two hq F hF

/-- **Della Fiore–Dalai rate bound for $q$-ary $\overline{2}$-separable codes**: for every integer
`q ≥ 2` and every family `C` of $q$-ary $\overline{2}$-separable codes of block length `n`,
$\limsup_{n \to \infty} \frac{1}{n} \log_q |C_n| \le \frac{2q - 1}{3q - 1}$. -/
theorem limsup_div_logb_ncard_le_of_isSeparableCode_two {q : ℕ} (hq : 2 ≤ q)
    (C : ∀ n : ℕ, Set (Fin n → Fin q))
    (hC : ∀ n : ℕ, (C n).IsSeparableCode 2) :
    Filter.limsup (fun n : ℕ ↦ (1 / (n : ℝ)) * Real.logb q (C n).ncard) Filter.atTop ≤
      (2 * (q : ℝ) - 1) / (3 * (q : ℝ) - 1) := by
  have hfn : (fun n : ℕ ↦ (1 / (n : ℝ)) * Real.logb q (C n).ncard) =
      fun n : ℕ ↦ setCodeRate q (C n) := by
    ext n
    rw [setCodeRate_def, one_div_mul_eq_div]
  rw [hfn]
  exact limsup_setCodeRate_le_of_isSeparableCode_two hq C hC

/-- Binary specialization ($q = 2$, recovering Lindström's bound): every family `C` of binary
$\overline{2}$-separable codes satisfies
$\limsup_{n \to \infty} \frac{1}{n} \log_2 |C_n| \le \frac{3}{5}$. -/
theorem limsup_setCodeRate_le_three_fifths_of_isSeparableCode_two
    (C : ∀ n : ℕ, Set (Fin n → Fin 2))
    (hC : ∀ n : ℕ, (C n).IsSeparableCode 2) :
    Filter.limsup (fun n : ℕ ↦ (1 / (n : ℝ)) * Real.logb 2 (C n).ncard) Filter.atTop ≤
      3 / 5 := by
  refine (limsup_div_logb_ncard_le_of_isSeparableCode_two (by decide : 2 ≤ 2) C hC).trans_eq ?_
  norm_num

end AsymptoticRateBound

end

end Papers.arxiv_2106_13196
