module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Claudemir Fidelis, Plamen Koshlukov,
   "Z-graded identities of the Lie algebras U_1 in characteristic 2", arXiv:2112.15048,
   https://arxiv.org/abs/2112.15048, DOI: https://doi.org/10.1017/s0305004122000123. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2112_15048.WittDerivations
public import Papers.arxiv_2112_15048.BasisDefs

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.CharP.Two

/-!
# $\mathbb{Z}$-Graded Polynomial Identities of $U_1$ and $W_1$ in Characteristic $2$

This module establishes the classification of the $\mathbb{Z}$-graded polynomial identities of the
Witt Lie algebras $U_1 = \mathrm{Der}_K(K[t, t^{-1}])$ and $W_1 = \mathrm{Der}_K(K[t])$ over a
field `K` of characteristic $2$ (`arXiv:2112.15048`, Sections 2 and 3).

1. **Results valid over any field `K` of characteristic $2$**:
   * Every same-parity commutator $[x_1^a, x_2^b]$ ($a \equiv b \pmod 2$) is a $\mathbb{Z}$-graded
     identity of $U_1$, so `u1Ideal K ≤ zGradedIdentities K (laurentWittGrade K)` (and analogously
     `w1Ideal K ≤ zGradedIdentities K (polyWittGrade K)`).
   * Every Lie monomial identity of $U_1$ lies in `u1Ideal K`.
   * Modulo `u1Ideal K`, every non-identity Lie monomial of length $\ge 2$ can be rewritten with a
     unique odd-degree leading variable followed by even-degree variables in nondecreasing
     $\mathbb{Z}$-degree order.
   * Remark on complete linearization in characteristic $2$: $[x_1^g, x_2^h, x_1^g]$ arises from
     $[x_1^g, x_2^h, x_3^g]$ via $x_3^g \mapsto x_1^g$, whereas the complete linearization
     $[x_1^g, x_2^h, x_3^g] + [x_3^g, x_2^h, x_1^g]$ specializes to $0$.
   * Every multilinear identity of $U_1$ (resp. $W_1$) lies in `u1Ideal K` (resp. `w1Ideal K`).
2. **Repaired infinite-field theorems (`[Infinite K]`)**:
   * Over any infinite field `K`, both `zGradedIdentities K (laurentWittGrade K)` and
     `zGradedIdentities K (polyWittGrade K)` are generated as $T_{\mathbb{Z}}$-ideals by their
     multihomogeneous elements and hence by their multilinear elements.
   * Consequently, over any infinite field `K` of characteristic $2$, `u1BasisSet K` is a basis of
     `zGradedIdentities K (laurentWittGrade K)` and `w1BasisSet K` is a basis of
     `zGradedIdentities K (polyWittGrade K)`.

## Main declarations

All declarations live in `namespace Papers.arxiv_2112_15048`:

* `sameParityComm_mem_zGradedIdentities_laurentWitt`, `u1Ideal_le_zGradedIdentities_laurentWitt`
* `monomial_mem_u1Ideal_of_mem_zGradedIdentities_laurentWitt`
* `leftNormedVar_perm_sub_mem_u1Ideal`, `exists_sorted_mod_u1Ideal_of_not_mem_zGradedIdentities`
* `remark_completeLinearization_vanishes_charTwo`
* `zGradedIdentities_laurentWitt_eq_tzIdealClosure_multihomogeneous`,
  `zGradedIdentities_laurentWitt_eq_tzIdealClosure_multilinear`
* `mem_u1Ideal_of_multilinear_mem_zGradedIdentities_laurentWitt`,
  `u1Ideal_eq_zGradedIdentities_laurentWitt`, `isBasisOfTZIdeal_u1BasisSet_laurentWitt`
* `w1Ideal_le_zGradedIdentities_polyWitt`,
  `zGradedIdentities_polyWitt_eq_tzIdealClosure_multihomogeneous`,
  `zGradedIdentities_polyWitt_eq_tzIdealClosure_multilinear`,
  `mem_w1Ideal_of_multilinear_mem_zGradedIdentities_polyWitt`,
  `w1Ideal_eq_zGradedIdentities_polyWitt`, `isBasisOfTZIdeal_w1BasisSet_polyWitt`

## Source correspondence

* Section 2: Theorem
  (`isBasisOfTZIdeal_u1BasisSet_laurentWitt`) and Theorem
  (`isBasisOfTZIdeal_w1BasisSet_polyWitt`), repaired with `[Infinite K]`.
* Section 3: Lemma
  (`sameParityComm_mem_zGradedIdentities_laurentWitt`,
  `u1Ideal_le_zGradedIdentities_laurentWitt`),
  Proposition  (`monomial_mem_u1Ideal_of_mem_zGradedIdentities_laurentWitt`),
  Lemma  (`exists_sorted_mod_u1Ideal_of_not_mem_zGradedIdentities`), Lemma
   (`zGradedIdentities_laurentWitt_eq_tzIdealClosure_multihomogeneous`),
  Corollary  (`zGradedIdentities_laurentWitt_eq_tzIdealClosure_multilinear`),
  and the unnumbered Remark on complete linearization
  (`remark_completeLinearization_vanishes_charTwo`).

## Formalization Notes

Over finite fields of characteristic $2$, Lemma , Corollary
, Theorem , and Theorem  fail as stated in
`arXiv:2112.15048`; this module establishes the sharp repaired statements under `[Infinite K]`
while retaining arbitrary `[Field K] [CharP K 2]` for all results that hold over finite fields.
See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2112_15048

/-! ### Part 1: Parity rules, monomial identities, sorting modulo `u1Ideal`, and linearization -/

section AnyCharTwoField

private noncomputable def stdLaurentSubst (R : Type*) [CommRing R] :
    GradedVar → LaurentWitt R :=
  fun u ↦ laurentWittBasisElem R u.2

private lemma isAdmissibleSubst_stdLaurentSubst (R : Type*) [CommRing R] :
    IsAdmissibleSubst (laurentWittGrade R) (stdLaurentSubst R) :=
  fun u ↦ laurentWittBasisElem_mem_laurentWittGrade u.2

private lemma evalGradedSubst_smul_word {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    (e : GradedVar → L) (c : GradedVar → R) (w : FreeMagma GradedVar) :
    evalGradedSubst R (fun v ↦ c v • e v) (TauCeti.FreeLieAlgebra.word R w) =
      ((wordMultideg w).prod fun v k ↦ c v ^ k) •
        evalGradedSubst R e (TauCeti.FreeLieAlgebra.word R w) := by
  induction w with
  | ih1 v =>
    rw [wordMultideg_of, Finsupp.prod_single_index (h := fun v k ↦ c v ^ k) (pow_zero _), pow_one,
      TauCeti.FreeLieAlgebra.word_of, evalGradedSubst_def, evalGradedSubst_def,
      FreeLieAlgebra.lift_of_apply, FreeLieAlgebra.lift_of_apply]
  | ih2 u w hu hw =>
    rw [TauCeti.FreeLieAlgebra.word_mul, LieHom.map_lie, LieHom.map_lie, hu, hw,
      wordMultideg_mul,
      Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _),
      smul_lie, lie_smul, smul_smul]

private lemma evalGradedSubst_smul_of_mem_multihomogeneous {R L : Type*} [CommRing R] [LieRing L]
    [LieAlgebra R L] (e : GradedVar → L) (c : GradedVar → R) {m : GradedVar →₀ ℕ}
    {f : FreeZGradedLie R} (hf : f ∈ multihomogeneousSubmodule R m) :
    evalGradedSubst R (fun v ↦ c v • e v) f =
      (m.prod fun v k ↦ c v ^ k) • evalGradedSubst R e f := by
  rw [multihomogeneousSubmodule_def] at hf
  induction hf using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨w, hw, rfl⟩
    have hw' : wordMultideg w = m := hw
    rw [← hw']
    exact evalGradedSubst_smul_word e c w
  | zero => simp
  | add _ _ _ _ hx hy => rw [map_add, map_add, hx, hy, smul_add]
  | smul r _ _ hx => rw [map_smul, map_smul, hx, smul_comm]

private lemma mem_zGradedIdentities_of_eval_eq_zero_of_multihomogeneous {R L : Type*} [CommRing R]
    [LieRing L] [LieAlgebra R L] {ℒ : ℤ → Submodule R L} (e : ℤ → L)
    (hℒ : ∀ d, ℒ d = R ∙ e d) {m : GradedVar →₀ ℕ} {f : FreeZGradedLie R}
    (hf : f ∈ multihomogeneousSubmodule R m)
    (heval : evalGradedSubst R (fun v ↦ e v.2) f = 0) :
    f ∈ zGradedIdentities R ℒ := by
  intro ψ hψ
  have hex : ∀ v : GradedVar, ∃ c : R, c • e v.2 = ψ v := fun v ↦ by
    have hv := hψ v
    rw [hℒ v.2, Submodule.mem_span_singleton] at hv
    exact hv
  choose c hc using hex
  have hfun : ψ = fun v ↦ c v • e v.2 := funext fun v ↦ (hc v).symm
  rw [hfun, evalGradedSubst_smul_of_mem_multihomogeneous (fun v ↦ e v.2) c hf, heval, smul_zero]

private lemma eval_stdLaurentSubst_leftNormedVar_dichotomy {K : Type*} [Field K] [CharP K 2]
    {l : List GradedVar} (hl : l ≠ []) :
    evalGradedSubst K (stdLaurentSubst K) (leftNormedVar K l) = 0 ∨
      evalGradedSubst K (stdLaurentSubst K) (leftNormedVar K l) =
        laurentWittBasisElem K (l.map Prod.snd).sum := by
  induction l using List.reverseRecOn with
  | nil => exact absurd rfl hl
  | append_singleton l' v ih =>
    by_cases hl' : l' = []
    · subst hl'
      right
      simp [stdLaurentSubst]
    · rw [leftNormedVar_append_singleton hl', LieHom.map_lie, evalGradedSubst_xGen]
      rcases ih hl' with h0 | hval
      · left
        rw [h0, zero_lie]
      · rw [hval, stdLaurentSubst]
        by_cases hmod : (l'.map Prod.snd).sum ≡ v.2 [ZMOD 2]
        · left
          exact lie_laurentWittBasisElem_eq_zero_of_modEq hmod
        · right
          rw [lie_laurentWittBasisElem_of_not_modEq hmod, List.map_append, List.sum_append,
            List.map_singleton, List.sum_singleton]

private lemma leftNormedVar_append_mem_ideal {R : Type*} [CommRing R]
    {I : LieIdeal R (FreeZGradedLie R)} {p : List GradedVar} (hp : p ≠ [])
    (hmem : leftNormedVar R p ∈ I) (q : List GradedVar) :
    leftNormedVar R (p ++ q) ∈ I := by
  induction q using List.reverseRecOn with
  | nil => simpa using hmem
  | append_singleton q' u ih =>
    rw [← List.append_assoc, leftNormedVar_append_singleton (by simp [hp]), ← lie_skew]
    exact neg_mem (I.lie_mem ih)

private lemma leftNormedVar_append_sub_mem_ideal {R : Type*} [CommRing R]
    {I : LieIdeal R (FreeZGradedLie R)} {p₁ p₂ : List GradedVar}
    (hp₁ : p₁ ≠ []) (hp₂ : p₂ ≠ [])
    (hmem : leftNormedVar R p₁ - leftNormedVar R p₂ ∈ I) (q : List GradedVar) :
    leftNormedVar R (p₁ ++ q) - leftNormedVar R (p₂ ++ q) ∈ I := by
  induction q using List.reverseRecOn with
  | nil => simpa using hmem
  | append_singleton q' u ih =>
    rw [← List.append_assoc, ← List.append_assoc,
      leftNormedVar_append_singleton (by simp [hp₁]),
      leftNormedVar_append_singleton (by simp [hp₂]), ← sub_lie, ← lie_skew]
    exact neg_mem (I.lie_mem ih)

/-- Over any field of characteristic `2`, each commutator `[x_1^a, x_2^b]` with
`a ≡ b [ZMOD 2]` is a $\mathbb{Z}$-graded identity of `LaurentWitt K` (`U_1`). -/
theorem sameParityComm_mem_zGradedIdentities_laurentWitt {K : Type*} [Field K] [CharP K 2]
    {a b : ℤ} (hab : a ≡ b [ZMOD 2]) :
    sameParityComm K a b ∈ zGradedIdentities K (laurentWittGrade K) := by
  intro ψ hψ
  rw [sameParityComm_def, LieHom.map_lie, evalGradedSubst_xGen, evalGradedSubst_xGen]
  obtain ⟨c₁, hc₁⟩ := mem_laurentWittGrade_iff.mp (hψ (1, a))
  obtain ⟨c₂, hc₂⟩ := mem_laurentWittGrade_iff.mp (hψ (2, b))
  rw [← hc₁, ← hc₂, smul_lie, lie_smul, lie_laurentWittBasisElem_eq_zero_of_modEq hab,
    smul_zero, smul_zero]

/-- Over any field of characteristic `2`, the $T_{\mathbb{Z}}$-ideal `u1Ideal K` is contained in
`zGradedIdentities K (laurentWittGrade K)`. -/
theorem u1Ideal_le_zGradedIdentities_laurentWitt {K : Type*} [Field K] [CharP K 2] :
    u1Ideal K ≤ zGradedIdentities K (laurentWittGrade K) := by
  rw [u1Ideal_def, tzIdealClosure_le_iff (isTZIdeal_zGradedIdentities K (laurentWittGrade K))]
  intro f hf
  rcases mem_u1BasisSet_iff.mp hf with ⟨a, b, hab, rfl⟩
  exact sameParityComm_mem_zGradedIdentities_laurentWitt hab

/-- Over any field of characteristic `2`, every Lie monomial identity of `LaurentWitt K` (`U_1`)
belongs to `u1Ideal K`. -/
theorem monomial_mem_u1Ideal_of_mem_zGradedIdentities_laurentWitt {K : Type*} [Field K]
    [CharP K 2] {f : FreeZGradedLie K} (hmon : IsLieMonomial K f)
    (hid : f ∈ zGradedIdentities K (laurentWittGrade K)) :
    f ∈ u1Ideal K := by
  rcases isLieMonomial_iff.mp hmon with ⟨l, hl, rfl⟩
  clear hmon
  induction l using List.reverseRecOn with
  | nil => exact absurd rfl hl
  | append_singleton l' v ih =>
    by_cases hl' : l' = []
    · subst hl'
      have h0 : evalGradedSubst K (stdLaurentSubst K) (leftNormedVar K [v]) = 0 :=
        hid (stdLaurentSubst K) (isAdmissibleSubst_stdLaurentSubst K)
      simp only [leftNormedVar_singleton, evalGradedSubst_xGen, stdLaurentSubst] at h0
      exact absurd h0 (laurentWittBasisElem_ne_zero v.2)
    · rcases eval_stdLaurentSubst_leftNormedVar_dichotomy (K := K) hl' with h0 | hval
      · have hl'_id : leftNormedVar K l' ∈ zGradedIdentities K (laurentWittGrade K) :=
          mem_zGradedIdentities_of_eval_eq_zero_of_multihomogeneous (laurentWittBasisElem K)
            (laurentWittGrade_def K) (leftNormedVar_mem_multihomogeneousSubmodule K l') h0
        have hl'_mem : leftNormedVar K l' ∈ u1Ideal K := ih hl' hl'_id
        rw [leftNormedVar_append_singleton hl', ← lie_skew]
        exact neg_mem ((u1Ideal K).lie_mem hl'_mem)
      · have h0 : evalGradedSubst K (stdLaurentSubst K) (leftNormedVar K (l' ++ [v])) = 0 :=
          hid (stdLaurentSubst K) (isAdmissibleSubst_stdLaurentSubst K)
        rw [leftNormedVar_append_singleton hl', LieHom.map_lie, evalGradedSubst_xGen,
          hval, stdLaurentSubst] at h0
        have hmod : (l'.map Prod.snd).sum ≡ v.2 [ZMOD 2] :=
          (lie_laurentWittBasisElem_eq_zero_iff _ _).mp h0
        rw [leftNormedVar_append_singleton hl']
        exact lie_mem_u1Ideal_of_modEq hmod (leftNormedVar_mem_freeZGrade K l')
          (xGen_mem_freeZGrade v.1 v.2)

private lemma modEq_two_of_even_of_even {a b : ℤ} (ha : Even a) (hb : Even b) :
    a ≡ b [ZMOD 2] := by
  rw [Int.modEq_iff_dvd]
  obtain ⟨k, rfl⟩ := ha
  obtain ⟨m, rfl⟩ := hb
  exact ⟨m - k, by ring⟩

private lemma modEq_two_of_odd_of_odd {a b : ℤ} (ha : Odd a) (hb : Odd b) :
    a ≡ b [ZMOD 2] := by
  rw [Int.modEq_iff_dvd]
  obtain ⟨k, rfl⟩ := ha
  obtain ⟨m, rfl⟩ := hb
  exact ⟨m - k, by ring⟩

private lemma not_modEq_two_of_odd_of_even {a b : ℤ} (ha : Odd a) (hb : Even b) :
    ¬ a ≡ b [ZMOD 2] := by
  rw [Int.modEq_iff_dvd]
  obtain ⟨k, rfl⟩ := ha
  obtain ⟨m, rfl⟩ := hb
  rintro ⟨r, hr⟩
  omega

private lemma leftNormedVar_append_perm_sub_mem_u1Ideal {R : Type*} [CommRing R]
    {ws₁ ws₂ : List GradedVar} (hperm : ws₁.Perm ws₂) :
    ∀ (p : List GradedVar), p ≠ [] → (∀ v ∈ ws₁, Even v.2) →
      leftNormedVar R (p ++ ws₁) - leftNormedVar R (p ++ ws₂) ∈ u1Ideal R := by
  induction hperm with
  | nil =>
    intro p _ _
    simp
  | cons a h12 ih =>
    intro p hp heven
    simpa [List.append_assoc] using
      ih (p ++ [a]) (by simp) fun v hv ↦ heven v (List.mem_cons_of_mem a hv)
  | swap a b l =>
    intro p hp heven
    have hb : Even b.2 := heven b List.mem_cons_self
    have ha : Even a.2 := heven a (List.mem_cons_of_mem b List.mem_cons_self)
    have hstep :
        leftNormedVar R ((p ++ [b]) ++ [a]) - leftNormedVar R ((p ++ [a]) ++ [b]) ∈
          u1Ideal R := by
      rw [leftNormedVar_append_singleton (by simp), leftNormedVar_append_singleton hp,
        leftNormedVar_append_singleton (by simp), leftNormedVar_append_singleton hp]
      exact lie_lie_sub_comm_mem_u1Ideal (modEq_two_of_even_of_even hb ha) (leftNormedVar R p)
        (xGen_mem_freeZGrade b.1 b.2) (xGen_mem_freeZGrade a.1 a.2)
    simpa [List.append_assoc] using
      leftNormedVar_append_sub_mem_ideal (by simp) (by simp) hstep l
  | @trans _ l₂ _ h12 _ ih12 ih23 =>
    intro p hp heven₁
    have heven₂ : ∀ v ∈ l₂, Even v.2 := fun v hv ↦ heven₁ v (h12.mem_iff.mpr hv)
    have hadd := add_mem (ih12 p hp heven₁) (ih23 p hp heven₂)
    simpa only [sub_add_sub_cancel] using hadd

/-- Permuting trailing variables of even $\mathbb{Z}$-degree leaves a left-normed monomial
unchanged modulo `u1Ideal R`. -/
theorem leftNormedVar_perm_sub_mem_u1Ideal {R : Type*} [CommRing R] (v₀ : GradedVar)
    {ws₁ ws₂ : List GradedVar} (hperm : ws₁.Perm ws₂) (heven : ∀ v ∈ ws₁, Even v.2) :
    leftNormedVar R (v₀ :: ws₁) - leftNormedVar R (v₀ :: ws₂) ∈ u1Ideal R :=
  leftNormedVar_append_perm_sub_mem_u1Ideal hperm [v₀] (List.cons_ne_nil _ _) heven

private lemma leftNormedVar_swap_head_charTwo {K : Type*} [Field K] [CharP K 2]
    (v₀ v₁ : GradedVar) (vs : List GradedVar) :
    leftNormedVar K (v₀ :: v₁ :: vs) = leftNormedVar K (v₁ :: v₀ :: vs) := by
  rw [leftNormedVar_def, leftNormedVar_def, List.map_cons, List.map_cons, List.map_cons,
    List.map_cons, leftNormedComm_cons_cons, leftNormedComm_cons_cons]
  have hneg :
      ⁅xGen K v₀.1 v₀.2, xGen K v₁.1 v₁.2⁆ = ⁅xGen K v₁.1 v₁.2, xGen K v₀.1 v₀.2⁆ := by
    rw [← lie_skew, ← neg_one_smul K, CharTwo.neg_eq, one_smul]
  rw [hneg]

private lemma leftNormedVar_append_mem_u1Ideal_of_odd_sum_of_exists_odd {R : Type*} [CommRing R]
    {rest : List GradedVar} (hodd : ∃ v ∈ rest, Odd v.2) :
    ∀ {p : List GradedVar}, p ≠ [] → Odd (p.map Prod.snd).sum →
      leftNormedVar R (p ++ rest) ∈ u1Ideal R := by
  induction rest with
  | nil =>
    rcases hodd with ⟨_, hmem, _⟩
    exact absurd hmem List.not_mem_nil
  | cons u us ih =>
    intro p hp hp_odd
    rcases Int.even_or_odd u.2 with hu_even | hu_odd
    · have hodd_us : ∃ v ∈ us, Odd v.2 := by
        rcases hodd with ⟨v, hv, hv_odd⟩
        rcases List.mem_cons.mp hv with rfl | hv_us
        · exact absurd hv_odd (Int.not_odd_iff_even.mpr hu_even)
        · exact ⟨v, hv_us, hv_odd⟩
      have hsum_odd : Odd ((p ++ [u]).map Prod.snd).sum := by
        rw [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
        exact hp_odd.add_even hu_even
      simpa [List.append_assoc] using ih hodd_us (by simp) hsum_odd
    · have hmem : leftNormedVar R (p ++ [u]) ∈ u1Ideal R := by
        rw [leftNormedVar_append_singleton hp]
        exact lie_mem_u1Ideal_of_modEq (modEq_two_of_odd_of_odd hp_odd hu_odd)
          (leftNormedVar_mem_freeZGrade R p) (xGen_mem_freeZGrade u.1 u.2)
      simpa [List.append_assoc] using leftNormedVar_append_mem_ideal (by simp) hmem us

private lemma even_sum_snd_of_forall_even {ws : List GradedVar} (hws : ∀ v ∈ ws, Even v.2) :
    Even (ws.map Prod.snd).sum := by
  induction ws with
  | nil => exact ⟨0, rfl⟩
  | cons a as ih =>
    rw [List.map_cons, List.sum_cons]
    exact (hws a List.mem_cons_self).add (ih fun u hu ↦ hws u (List.mem_cons_of_mem a hu))

private lemma eval_stdLaurentSubst_of_odd_head_even_tail {K : Type*} [Field K] [CharP K 2]
    {w₀ : GradedVar} (hw₀ : Odd w₀.2) {ws : List GradedVar} (hws : ∀ v ∈ ws, Even v.2) :
    evalGradedSubst K (stdLaurentSubst K) (leftNormedVar K (w₀ :: ws)) =
      laurentWittBasisElem K ((w₀ :: ws).map Prod.snd).sum := by
  induction ws using List.reverseRecOn with
  | nil =>
    simp [stdLaurentSubst]
  | append_singleton ws' v ih =>
    have hws' : ∀ u ∈ ws', Even u.2 := fun u hu ↦ hws u (List.mem_append_left _ hu)
    have hv : Even v.2 := hws v (List.mem_append_right _ (List.mem_singleton_self v))
    have hodd_sum : Odd ((w₀ :: ws').map Prod.snd).sum := by
      rw [List.map_cons, List.sum_cons]
      exact hw₀.add_even (even_sum_snd_of_forall_even hws')
    have hcons : w₀ :: (ws' ++ [v]) = (w₀ :: ws') ++ [v] := rfl
    rw [hcons, leftNormedVar_append_singleton (List.cons_ne_nil _ _), LieHom.map_lie,
      evalGradedSubst_xGen, ih hws', stdLaurentSubst,
      lie_laurentWittBasisElem_of_not_modEq (not_modEq_two_of_odd_of_even hodd_sum hv),
      List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]

/-- Over any field of characteristic `2`, every non-identity left-normed monomial of length at
least `2` can be rewritten modulo `u1Ideal K` with an odd-degree leading variable followed by
even-degree variables ordered by nondecreasing $\mathbb{Z}$-degree. -/
theorem exists_sorted_mod_u1Ideal_of_not_mem_zGradedIdentities {K : Type*} [Field K]
    [CharP K 2] (v₀ v₁ : GradedVar) (vs : List GradedVar)
    (hnot : leftNormedVar K (v₀ :: v₁ :: vs) ∉ zGradedIdentities K (laurentWittGrade K)) :
    ∃ (w₀ : GradedVar) (ws : List GradedVar),
      (w₀ :: ws).Perm (v₀ :: v₁ :: vs) ∧
      Odd w₀.2 ∧
      (∀ v ∈ ws, Even v.2) ∧
      (ws.map Prod.snd).Pairwise (· ≤ ·) ∧
      leftNormedVar K (v₀ :: v₁ :: vs) - leftNormedVar K (w₀ :: ws) ∈ u1Ideal K := by
  have hnot_mod : ¬ v₀.2 ≡ v₁.2 [ZMOD 2] := by
    intro hmod
    have hpair : leftNormedVar K [v₀, v₁] ∈ u1Ideal K := by
      rw [leftNormedVar_pair]
      exact lie_xGen_mem_u1Ideal_of_modEq v₀.1 v₁.1 hmod
    have hmem : leftNormedVar K (v₀ :: v₁ :: vs) ∈ u1Ideal K :=
      leftNormedVar_append_mem_ideal (List.cons_ne_nil _ _) hpair vs
    exact hnot (u1Ideal_le_zGradedIdentities_laurentWitt hmem)
  have hchoose : ∃ (w₀ : GradedVar) (rest : List GradedVar),
      (w₀ :: rest).Perm (v₀ :: v₁ :: vs) ∧ Odd w₀.2 ∧
      leftNormedVar K (v₀ :: v₁ :: vs) = leftNormedVar K (w₀ :: rest) := by
    rcases Int.even_or_odd v₀.2 with hv₀_even | hv₀_odd
    · rcases Int.even_or_odd v₁.2 with hv₁_even | hv₁_odd
      · exact absurd (modEq_two_of_even_of_even hv₀_even hv₁_even) hnot_mod
      · exact ⟨v₁, v₀ :: vs, List.Perm.swap v₀ v₁ vs, hv₁_odd,
          leftNormedVar_swap_head_charTwo v₀ v₁ vs⟩
    · exact ⟨v₀, v₁ :: vs, List.Perm.refl _, hv₀_odd, rfl⟩
  rcases hchoose with ⟨w₀, rest, hperm_rest, hw₀_odd, heq_rest⟩
  have hrest_even : ∀ v ∈ rest, Even v.2 := by
    intro v hv
    rcases Int.even_or_odd v.2 with hv_even | hv_odd
    · exact hv_even
    · exfalso
      have hmem : leftNormedVar K (w₀ :: rest) ∈ u1Ideal K :=
        leftNormedVar_append_mem_u1Ideal_of_odd_sum_of_exists_odd ⟨v, hv, hv_odd⟩
          (List.cons_ne_nil w₀ []) (by simpa using hw₀_odd)
      exact hnot (heq_rest ▸ u1Ideal_le_zGradedIdentities_laurentWitt hmem)
  let leVar : GradedVar → GradedVar → Bool := fun a b ↦ decide (a.2 ≤ b.2)
  let ws : List GradedVar := rest.mergeSort leVar
  have hws_perm : ws.Perm rest := List.mergeSort_perm rest leVar
  have hws_sorted : ws.Pairwise (fun a b ↦ leVar a b = true) :=
    List.pairwise_mergeSort (le := leVar)
      (fun a b c hab hbc ↦
        decide_eq_true (le_trans (of_decide_eq_true hab) (of_decide_eq_true hbc)))
      (fun a b ↦ by
        rcases le_total a.2 b.2 with h | h <;> simp [leVar, h])
      rest
  refine ⟨w₀, ws, (hws_perm.cons w₀).trans hperm_rest, hw₀_odd,
    fun v hv ↦ hrest_even v (hws_perm.mem_iff.mp hv), ?_, ?_⟩
  · rw [List.pairwise_map]
    exact hws_sorted.imp fun h ↦ of_decide_eq_true h
  · rw [heq_rest]
    exact leftNormedVar_perm_sub_mem_u1Ideal w₀ hws_perm.symm hrest_even

/-- In characteristic `2`, the specialization `x_3^g ↦ x_1^g` recovers `[x_1^g, x_2^h, x_1^g]`
from `[x_1^g, x_2^h, x_3^g]`, while annihilating its complete linearization
`[x_1^g, x_2^h, x_3^g] + [x_3^g, x_2^h, x_1^g]`. -/
theorem remark_completeLinearization_vanishes_charTwo {K : Type*} [Field K] [CharP K 2]
    (g h : ℤ) :
    let θ : FreeZGradedLie K →ₗ⁅K⁆ FreeZGradedLie K :=
      FreeLieAlgebra.lift K fun v ↦ if v = (3, g) then xGen K 1 g else FreeLieAlgebra.of K v
    IsZGradedEndo K θ ∧
      θ (leftNormedVar K [(1, g), (2, h), (3, g)]) =
        leftNormedVar K [(1, g), (2, h), (1, g)] ∧
      θ (leftNormedVar K [(1, g), (2, h), (3, g)] +
        leftNormedVar K [(3, g), (2, h), (1, g)]) = 0 := by
  intro θ
  have hθ_endo : IsZGradedEndo K θ := by
    refine isZGradedEndo_lift fun ⟨k, d⟩ ↦ ?_
    by_cases hv : (k, d) = (3, g)
    · rcases Prod.mk.inj hv with ⟨_, rfl⟩
      rw [ite_eq_left hv]
      exact xGen_mem_freeZGrade 1 d
    · rw [ite_eq_right hv]
      exact xGen_mem_freeZGrade k d
  have hne1 : ((1 : ℕ), g) ≠ ((3 : ℕ), g) := by simp
  have hne2 : ((2 : ℕ), h) ≠ ((3 : ℕ), g) := by simp
  have h1 : θ (leftNormedVar K [(1, g), (2, h), (3, g)]) =
      leftNormedVar K [(1, g), (2, h), (1, g)] := by
    simp [θ, leftNormedVar_def, hne1, hne2, xGen_def]
  have h2 : θ (leftNormedVar K [(3, g), (2, h), (1, g)]) =
      leftNormedVar K [(1, g), (2, h), (1, g)] := by
    simp [θ, leftNormedVar_def, hne1, hne2, xGen_def]
  refine ⟨hθ_endo, h1, ?_⟩
  rw [map_add, h1, h2]
  have hadd : ∀ x : FreeZGradedLie K, x + x = 0 := fun x ↦ by
    calc x + x = (1 : K) • x + (1 : K) • x := by rw [one_smul]
      _ = ((1 : K) + 1) • x := (add_smul 1 1 x).symm
      _ = (2 : K) • x := by rw [one_add_one_eq_two]
      _ = 0 := by rw [CharTwo.two_eq_zero, zero_smul]
  exact hadd _

end AnyCharTwoField

/-! ### Part 2: Multilinearization of multihomogeneous identities and `U_1` basis theorem -/

section MultilinearizationAndU1

private def linearizeWordAux (M : ℕ) :
    FreeMagma GradedVar → (GradedVar → ℕ) → FreeMagma GradedVar × (GradedVar → ℕ)
  | .of v, cnt =>
    (.of (v.1 + cnt v * M, v.2), Function.update cnt v (cnt v + 1))
  | .mul u w, cnt =>
    let r₁ := linearizeWordAux M u cnt
    let r₂ := linearizeWordAux M w r₁.2
    (.mul r₁.1 r₂.1, r₂.2)

private lemma linearizeWordAux_snd (M : ℕ) (w : FreeMagma GradedVar) (cnt : GradedVar → ℕ)
    (v : GradedVar) :
    (linearizeWordAux M w cnt).2 v = cnt v + wordMultideg w v := by
  induction w generalizing cnt with
  | ih1 u =>
    simp only [linearizeWordAux, wordMultideg_of]
    by_cases h : v = u
    · subst h
      simp
    · simp [Function.update_of_ne h, Finsupp.single_eq_of_ne h]
  | ih2 u w hu hw =>
    simp only [linearizeWordAux, wordMultideg_mul, Finsupp.add_apply]
    rw [hw, hu, Nat.add_assoc]

private lemma wordMultideg_support_mul_left (u w : FreeMagma GradedVar) :
    (wordMultideg u).support ⊆ (wordMultideg (u * w)).support := by
  intro v hv
  rw [wordMultideg_mul, Finsupp.mem_support_iff, Finsupp.add_apply]
  have hv' := Finsupp.mem_support_iff.mp hv
  omega

private lemma wordMultideg_support_mul_right (u w : FreeMagma GradedVar) :
    (wordMultideg w).support ⊆ (wordMultideg (u * w)).support := by
  intro v hv
  rw [wordMultideg_mul, Finsupp.mem_support_iff, Finsupp.add_apply]
  have hv' := Finsupp.mem_support_iff.mp hv
  omega

private lemma wordMultideg_linearizeWordAux (M : ℕ) (w : FreeMagma GradedVar)
    (cnt : GradedVar → ℕ) (t : Finset GradedVar) (ht : (wordMultideg w).support ⊆ t) :
    wordMultideg (linearizeWordAux M w cnt).1 =
      ∑ v ∈ t, ∑ j ∈ Finset.Ico (cnt v) (cnt v + wordMultideg w v),
        Finsupp.single (v.1 + j * M, v.2) 1 := by
  induction w generalizing cnt with
  | ih1 u =>
    have hu : u ∈ t := ht (by simp)
    rw [linearizeWordAux, wordMultideg_of]
    symm
    rw [Finset.sum_eq_single u]
    · simp
    · intro v _ hvu
      rw [wordMultideg_of, Finsupp.single_eq_of_ne hvu]
      simp
    · intro hnot
      exact absurd hu hnot
  | ih2 u w hu hw =>
    have htu : (wordMultideg u).support ⊆ t := (wordMultideg_support_mul_left u w).trans ht
    have htw : (wordMultideg w).support ⊆ t := (wordMultideg_support_mul_right u w).trans ht
    change wordMultideg
      ((linearizeWordAux M u cnt).1 * (linearizeWordAux M w (linearizeWordAux M u cnt).2).1) = _
    rw [wordMultideg_mul, hu cnt htu, hw (linearizeWordAux M u cnt).2 htw,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [linearizeWordAux_snd, wordMultideg_mul, Finsupp.add_apply, ← Nat.add_assoc]
    exact Finset.sum_Ico_consecutive _ (Nat.le_add_right _ _) (Nat.le_add_right _ _)

private def freshVarFinset (m : GradedVar →₀ ℕ) : Finset GradedVar :=
  let M := m.support.sup Prod.fst + 1
  m.support.biUnion fun v ↦ (Finset.range (m v)).image fun j ↦ (v.1 + j * M, v.2)

private lemma wordMultideg_linearizeWord_eq_freshVarFinset {m : GradedVar →₀ ℕ}
    {w : FreeMagma GradedVar} (hw : wordMultideg w = m) :
    wordMultideg (linearizeWordAux (m.support.sup Prod.fst + 1) w (fun _ ↦ 0)).1 =
      (freshVarFinset m).sum fun u ↦ Finsupp.single u 1 := by
  let M := m.support.sup Prod.fst + 1
  have hMpos : 0 < M := Nat.succ_pos _
  rw [wordMultideg_linearizeWordAux M w (fun _ ↦ 0) m.support (hw ▸ Finset.Subset.refl _), hw]
  symm
  rw [freshVarFinset, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [Finset.sum_image]
    · simp only [Nat.zero_add, Nat.Ico_zero_eq_range]
      rfl
    · intro j₁ _ j₂ _ hEq
      have h1 : v.1 + j₁ * M = v.1 + j₂ * M := (Prod.mk.inj hEq).1
      exact Nat.eq_of_mul_eq_mul_right hMpos (Nat.add_left_cancel h1)
  · intro v₁ hv₁ v₂ hv₂ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro x hx₁ hx₂
    rcases Finset.mem_image.mp hx₁ with ⟨j₁, _, rfl⟩
    rcases Finset.mem_image.mp hx₂ with ⟨j₂, _, hEq⟩
    have h1 : v₁.1 < M := Nat.lt_succ_of_le (Finset.le_sup (f := Prod.fst) hv₁)
    have h2 : v₂.1 < M := Nat.lt_succ_of_le (Finset.le_sup (f := Prod.fst) hv₂)
    have hfst : v₂.1 + j₂ * M = v₁.1 + j₁ * M := (Prod.mk.inj hEq).1
    have hsnd : v₂.2 = v₁.2 := (Prod.mk.inj hEq).2
    have hmod := congrArg (· % M) hfst
    rw [Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right,
      Nat.mod_eq_of_lt h2, Nat.mod_eq_of_lt h1] at hmod
    exact hne (Prod.ext hmod.symm hsnd.symm)

private lemma lift_linearizeWordAux {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    (M : ℕ) {φ ψ : GradedVar → L} (w : FreeMagma GradedVar) (cnt : GradedVar → ℕ)
    (h : ∀ v ∈ (wordMultideg w).support, ∀ j : ℕ, φ (v.1 + j * M, v.2) = ψ v) :
    FreeLieAlgebra.lift R φ (TauCeti.FreeLieAlgebra.word R (linearizeWordAux M w cnt).1) =
      FreeLieAlgebra.lift R ψ (TauCeti.FreeLieAlgebra.word R w) := by
  induction w generalizing cnt with
  | ih1 v =>
    simp only [linearizeWordAux, TauCeti.FreeLieAlgebra.word_of, FreeLieAlgebra.lift_of_apply]
    exact h v (by simp) (cnt v)
  | ih2 u w hu hw =>
    change FreeLieAlgebra.lift R φ
      (TauCeti.FreeLieAlgebra.word R
        ((linearizeWordAux M u cnt).1 *
          (linearizeWordAux M w (linearizeWordAux M u cnt).2).1)) = _
    rw [TauCeti.FreeLieAlgebra.word_mul, TauCeti.FreeLieAlgebra.word_mul,
      LieHom.map_lie, LieHom.map_lie,
      hu cnt (fun v hv ↦ h v (wordMultideg_support_mul_left u w hv)),
      hw _ (fun v hv ↦ h v (wordMultideg_support_mul_right u w hv))]

private lemma exists_multilinear_of_multihomogeneous_mem_zGradedIdentities
    {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    {ℒ : ℤ → Submodule R L} (e : ℤ → L) (hℒ : ∀ d, ℒ d = R ∙ e d)
    {m : GradedVar →₀ ℕ} {f : FreeZGradedLie R}
    (hf_m : f ∈ multihomogeneousSubmodule R m)
    (hf_id : f ∈ zGradedIdentities R ℒ) :
    ∃ h : FreeZGradedLie R,
      IsMultilinear R h ∧
      h ∈ zGradedIdentities R ℒ ∧
      ∃ θ : FreeZGradedLie R →ₗ⁅R⁆ FreeZGradedLie R, IsZGradedEndo R θ ∧ θ h = f := by
  classical
  rw [multihomogeneousSubmodule_def, Finsupp.mem_span_image_iff_linearCombination] at hf_m
  rcases hf_m with ⟨c, hc_supp, hc_eq⟩
  have hcw : ∀ w ∈ c.support, wordMultideg w = m := fun w hw ↦
    hc_supp (Finset.mem_coe.mpr hw)
  have hf_sum : f = ∑ w ∈ c.support, c w • TauCeti.FreeLieAlgebra.word R w := by
    rw [← hc_eq, Finsupp.linearCombination_apply, Finsupp.sum]
  let M : ℕ := m.support.sup Prod.fst + 1
  let h : FreeZGradedLie R :=
    ∑ w ∈ c.support,
      c w • TauCeti.FreeLieAlgebra.word R (linearizeWordAux M w (fun _ ↦ 0)).1
  have hh_ml_mem : h ∈ multilinearSpace R (freshVarFinset m) := by
    refine Submodule.sum_mem _ fun w hw ↦ Submodule.smul_mem _ (c w) ?_
    rw [multilinearSpace_def, multihomogeneousSubmodule_def]
    exact Submodule.subset_span
      ⟨(linearizeWordAux M w (fun _ ↦ 0)).1,
        wordMultideg_linearizeWord_eq_freshVarFinset (hcw w hw), rfl⟩
  let θ : FreeZGradedLie R →ₗ⁅R⁆ FreeZGradedLie R :=
    FreeLieAlgebra.lift R fun u ↦ xGen R (u.1 % M) u.2
  have hθ_endo : IsZGradedEndo R θ :=
    isZGradedEndo_lift fun u ↦ xGen_mem_freeZGrade (u.1 % M) u.2
  have hθ_apply : θ h = f := by
    rw [map_sum, hf_sum]
    refine Finset.sum_congr rfl fun w hw ↦ ?_
    rw [map_smul]
    congr 1
    have hmod : ∀ v ∈ (wordMultideg w).support, ∀ j : ℕ,
        xGen R ((v.1 + j * M) % M) v.2 = FreeLieAlgebra.of R v := by
      intro v hv j
      have hv_lt : v.1 < M :=
        Nat.lt_succ_of_le (Finset.le_sup (f := Prod.fst) (hcw w hw ▸ hv))
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hv_lt, xGen_def]
    have hid : FreeLieAlgebra.lift R (FreeLieAlgebra.of R) =
        (LieHom.id : FreeZGradedLie R →ₗ⁅R⁆ FreeZGradedLie R) := by
      ext v
      simp
    have hstep := lift_linearizeWordAux (R := R) (φ := fun u ↦ xGen R (u.1 % M) u.2)
      (ψ := FreeLieAlgebra.of R) M w (fun _ ↦ 0) hmod
    simpa [θ, hid] using hstep
  have hh_eval : evalGradedSubst R (fun u ↦ e u.2) h = 0 := by
    have heq : evalGradedSubst R (fun u ↦ e u.2) h = evalGradedSubst R (fun v ↦ e v.2) f := by
      rw [map_sum, hf_sum, map_sum]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [map_smul, map_smul]
      congr 1
      exact lift_linearizeWordAux M w (fun _ ↦ 0) fun _ _ _ ↦ rfl
    rw [heq]
    exact hf_id (fun v ↦ e v.2) fun v ↦ by
      rw [hℒ v.2]
      exact Submodule.subset_span (Set.mem_singleton _)
  have hh_id : h ∈ zGradedIdentities R ℒ :=
    mem_zGradedIdentities_of_eval_eq_zero_of_multihomogeneous e hℒ hh_ml_mem hh_eval
  exact ⟨h, ⟨freshVarFinset m, hh_ml_mem⟩, hh_id, θ, hθ_endo, hθ_apply⟩

private lemma eq_tzIdealClosure_multilinear_of_cyclic_grades {K L : Type*} [Field K] [Infinite K]
    [LieRing L] [LieAlgebra K L] {ℒ : ℤ → Submodule K L} [SetLike.GradedBracket ℒ ℒ]
    (e : ℤ → L) (hℒ : ∀ d, ℒ d = K ∙ e d) :
    tzIdealClosure K {f | f ∈ zGradedIdentities K ℒ ∧ IsMultilinear K f} =
      zGradedIdentities K ℒ := by
  refine le_antisymm
    ((tzIdealClosure_le_iff (isTZIdeal_zGradedIdentities K ℒ)).mpr fun _ hf ↦ hf.1) ?_
  conv_lhs =>
    rw [← eq_tzIdealClosure_multihomogeneous_of_isTZIdeal (isTZIdeal_zGradedIdentities K ℒ)]
  rw [tzIdealClosure_le_iff (isTZIdeal_tzIdealClosure K _)]
  rintro f ⟨hf_id, m, hf_m⟩
  obtain ⟨h, hh_ml, hh_id, θ, hθ, rfl⟩ :=
    exists_multilinear_of_multihomogeneous_mem_zGradedIdentities e hℒ hf_m hf_id
  exact isTZIdeal_tzIdealClosure K _ θ hθ h (mem_tzIdealClosure_of_mem ⟨hh_id, hh_ml⟩)

/-- Over any infinite field `K`, the $T_{\mathbb{Z}}$-ideal of graded identities of
`LaurentWitt K` (`U_1`) is generated by its multihomogeneous identities. -/
theorem zGradedIdentities_laurentWitt_eq_tzIdealClosure_multihomogeneous {K : Type*} [Field K]
    [Infinite K] :
    tzIdealClosure K
        {f | f ∈ zGradedIdentities K (laurentWittGrade K) ∧ IsMultihomogeneous K f} =
      zGradedIdentities K (laurentWittGrade K) :=
  eq_tzIdealClosure_multihomogeneous_of_isTZIdeal
    (isTZIdeal_zGradedIdentities K (laurentWittGrade K))

/-- Over any infinite field `K`, the $T_{\mathbb{Z}}$-ideal of graded identities of
`LaurentWitt K` (`U_1`) is generated by its multilinear identities. -/
theorem zGradedIdentities_laurentWitt_eq_tzIdealClosure_multilinear {K : Type*} [Field K]
    [Infinite K] :
    tzIdealClosure K {f | f ∈ zGradedIdentities K (laurentWittGrade K) ∧ IsMultilinear K f} =
      zGradedIdentities K (laurentWittGrade K) :=
  eq_tzIdealClosure_multilinear_of_cyclic_grades (laurentWittBasisElem K) (laurentWittGrade_def K)

private lemma wordMultideg_ne_zero (w : FreeMagma GradedVar) : wordMultideg w ≠ 0 := by
  induction w with
  | ih1 v =>
    intro h
    have h1 := congrArg (fun f : GradedVar →₀ ℕ ↦ f v) h
    simp at h1
  | ih2 u w hu _ =>
    intro h
    have h1 : ∀ v, wordMultideg u v = 0 := fun v ↦ by
      have hv := congrArg (fun f : GradedVar →₀ ℕ ↦ f v) h
      simp only [wordMultideg_mul, Finsupp.add_apply, Finsupp.zero_apply] at hv
      omega
    exact hu (Finsupp.ext h1)

private lemma multilinearSpace_empty (R : Type*) [CommRing R] :
    multilinearSpace R ∅ = ⊥ := by
  rw [multilinearSpace_def, Finset.sum_empty, multihomogeneousSubmodule_def]
  have hempty : {w : FreeMagma GradedVar | wordMultideg w = 0} = ∅ := by
    ext w
    simp [wordMultideg_ne_zero w]
  rw [hempty, Set.image_empty, Submodule.span_empty]

/-- Over any field of characteristic `2`, every multilinear $\mathbb{Z}$-graded identity of
`LaurentWitt K` (`U_1`) lies in `u1Ideal K`. -/
theorem mem_u1Ideal_of_multilinear_mem_zGradedIdentities_laurentWitt {K : Type*} [Field K]
    [CharP K 2] {s : Finset GradedVar} {f : FreeZGradedLie K}
    (hf_ml : f ∈ multilinearSpace K s)
    (hf_id : f ∈ zGradedIdentities K (laurentWittGrade K)) :
    f ∈ u1Ideal K := by
  classical
  by_cases hs : s = ∅
  · subst hs
    rw [multilinearSpace_empty] at hf_ml
    rw [(Submodule.mem_bot K).mp hf_ml]
    exact zero_mem _
  · by_cases hcard1 : s.card = 1
    · obtain ⟨v₀, rfl⟩ := Finset.card_eq_one.mp hcard1
      have hv₀ : v₀ ∈ ({v₀} : Finset GradedVar) := Finset.mem_singleton_self v₀
      rw [multilinearSpace_eq_span_leftNormedVar K {v₀} hv₀] at hf_ml
      have hsub :
          {g | ∃ l : List GradedVar,
              l.Perm (({v₀} : Finset GradedVar).erase v₀).toList ∧
              g = leftNormedVar K (v₀ :: l)} ⊆ {xGen K v₀.1 v₀.2} := by
        rintro _ ⟨l, hl, rfl⟩
        have hl_nil : l = [] := by
          simpa using hl
        subst hl_nil
        simp
      have hspan : f ∈ Submodule.span K ({xGen K v₀.1 v₀.2} : Set (FreeZGradedLie K)) :=
        Submodule.span_mono hsub hf_ml
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hspan
      have h0 : evalGradedSubst K (stdLaurentSubst K) (c • xGen K v₀.1 v₀.2) = 0 :=
        hf_id (stdLaurentSubst K) (isAdmissibleSubst_stdLaurentSubst K)
      rw [map_smul, evalGradedSubst_xGen, stdLaurentSubst, smul_eq_zero] at h0
      rcases h0 with rfl | hne
      · simp
      · exact absurd hne (laurentWittBasisElem_ne_zero v₀.2)
    · have hcard2 : 2 ≤ s.card := by
        have hpos : 0 < s.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hs)
        omega
      let oddSet : Finset GradedVar := s.filter fun v ↦ Odd v.2
      by_cases hodd0 : oddSet.card = 0
      · have hall_even : ∀ v ∈ s, Even v.2 := by
          intro v hv
          rcases Int.even_or_odd v.2 with he | ho
          · exact he
          · exfalso
            have hv_odd : v ∈ oddSet := Finset.mem_filter.mpr ⟨hv, ho⟩
            exact absurd (Finset.card_pos.mpr ⟨v, hv_odd⟩) (by omega)
        obtain ⟨v₀, hv₀⟩ := Finset.nonempty_iff_ne_empty.mpr hs
        rw [multilinearSpace_eq_span_leftNormedVar K s hv₀] at hf_ml
        have hle :
            Submodule.span K {g | ∃ l : List GradedVar,
                l.Perm (s.erase v₀).toList ∧ g = leftNormedVar K (v₀ :: l)} ≤
              (u1Ideal K).toSubmodule := by
          rw [Submodule.span_le]
          rintro _ ⟨l, hl, rfl⟩
          have hl_ne : l ≠ [] := by
            intro hnil
            have hlen := hl.length_eq
            rw [hnil, List.length_nil, Finset.length_toList, Finset.card_erase_of_mem hv₀] at hlen
            omega
          obtain ⟨v₁, l', rfl⟩ := List.exists_cons_of_ne_nil hl_ne
          have hv₁_s : v₁ ∈ s :=
            Finset.mem_of_mem_erase (Finset.mem_toList.mp (hl.mem_iff.mp List.mem_cons_self))
          have hpair : leftNormedVar K [v₀, v₁] ∈ u1Ideal K := by
            rw [leftNormedVar_pair]
            exact lie_xGen_mem_u1Ideal_of_modEq v₀.1 v₁.1
              (modEq_two_of_even_of_even (hall_even v₀ hv₀) (hall_even v₁ hv₁_s))
          exact leftNormedVar_append_mem_ideal (List.cons_ne_nil _ _) hpair l'
        exact hle hf_ml
      · by_cases hodd1 : oddSet.card = 1
        · obtain ⟨v₀, hv₀_eq⟩ := Finset.card_eq_one.mp hodd1
          have hv₀_mem : v₀ ∈ oddSet := hv₀_eq ▸ Finset.mem_singleton_self v₀
          have hv₀_s : v₀ ∈ s := (Finset.mem_filter.mp hv₀_mem).1
          have hv₀_odd : Odd v₀.2 := (Finset.mem_filter.mp hv₀_mem).2
          have herase_even : ∀ v ∈ s.erase v₀, Even v.2 := by
            intro v hv
            rcases Int.even_or_odd v.2 with he | ho
            · exact he
            · exfalso
              have hv_odd : v ∈ oddSet := Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase hv, ho⟩
              rw [hv₀_eq, Finset.mem_singleton] at hv_odd
              exact Finset.ne_of_mem_erase hv hv_odd
          let l₀ : List GradedVar := (s.erase v₀).toList
          have hl₀_even : ∀ v ∈ l₀, Even v.2 := fun v hv ↦ herase_even v (Finset.mem_toList.mp hv)
          let b := multilinearBasis K s hv₀_s
          let c := b.repr ⟨f, hf_ml⟩
          have hf_repr :
              f = ∑ l ∈ c.support, c l • leftNormedVar K (v₀ :: l.1) := by
            have hsum := congrArg Subtype.val (b.linearCombination_repr ⟨f, hf_ml⟩)
            rw [Finsupp.linearCombination_apply, Finsupp.sum, AddSubmonoidClass.coe_finsetSum]
              at hsum
            simpa [b, c] using hsum.symm
          let lam : K := ∑ l ∈ c.support, c l
          have hdiff_mem : f - lam • leftNormedVar K (v₀ :: l₀) ∈ u1Ideal K := by
            have hdiff_eq :
                f - lam • leftNormedVar K (v₀ :: l₀) =
                  ∑ l ∈ c.support,
                    c l • (leftNormedVar K (v₀ :: l.1) - leftNormedVar K (v₀ :: l₀)) := by
              rw [hf_repr, Finset.sum_smul, ← Finset.sum_sub_distrib]
              exact Finset.sum_congr rfl fun l _ ↦ (smul_sub _ _ _).symm
            rw [hdiff_eq]
            refine Submodule.sum_mem (u1Ideal K).toSubmodule fun l _ ↦
              (u1Ideal K).smul_mem (c l) ?_
            exact leftNormedVar_perm_sub_mem_u1Ideal v₀ l.2
              fun v hv ↦ hl₀_even v (l.2.mem_iff.mp hv)
          have hlam_id :
              lam • leftNormedVar K (v₀ :: l₀) ∈ zGradedIdentities K (laurentWittGrade K) := by
            have hsub_eq :
                lam • leftNormedVar K (v₀ :: l₀) =
                  f - (f - lam • leftNormedVar K (v₀ :: l₀)) := by abel
            rw [hsub_eq]
            exact sub_mem hf_id (u1Ideal_le_zGradedIdentities_laurentWitt hdiff_mem)
          have h0 :
              evalGradedSubst K (stdLaurentSubst K) (lam • leftNormedVar K (v₀ :: l₀)) = 0 :=
            hlam_id (stdLaurentSubst K) (isAdmissibleSubst_stdLaurentSubst K)
          rw [map_smul, eval_stdLaurentSubst_of_odd_head_even_tail hv₀_odd hl₀_even,
            smul_eq_zero] at h0
          rcases h0 with hlam0 | hne
          · simpa [hlam0] using hdiff_mem
          · exact absurd hne (laurentWittBasisElem_ne_zero _)
        · have hodd2 : 2 ≤ oddSet.card := by omega
          obtain ⟨v₀, hv₀_odd_mem⟩ := Finset.card_pos.mp (by omega : 0 < oddSet.card)
          have hv₀_s : v₀ ∈ s := (Finset.mem_filter.mp hv₀_odd_mem).1
          have hv₀_odd : Odd v₀.2 := (Finset.mem_filter.mp hv₀_odd_mem).2
          have hcard_erase : 0 < (oddSet.erase v₀).card := by
            rw [Finset.card_erase_of_mem hv₀_odd_mem]
            omega
          obtain ⟨v₁, hv₁_mem⟩ := Finset.card_pos.mp hcard_erase
          have hv₁_ne : v₁ ≠ v₀ := Finset.ne_of_mem_erase hv₁_mem
          have hv₁_odd_mem : v₁ ∈ oddSet := Finset.mem_of_mem_erase hv₁_mem
          have hv₁_s : v₁ ∈ s := (Finset.mem_filter.mp hv₁_odd_mem).1
          have hv₁_odd : Odd v₁.2 := (Finset.mem_filter.mp hv₁_odd_mem).2
          rw [multilinearSpace_eq_span_leftNormedVar K s hv₀_s] at hf_ml
          have hle :
              Submodule.span K {g | ∃ l : List GradedVar,
                  l.Perm (s.erase v₀).toList ∧ g = leftNormedVar K (v₀ :: l)} ≤
                (u1Ideal K).toSubmodule := by
            rw [Submodule.span_le]
            rintro _ ⟨l, hl, rfl⟩
            have hv₁_l : v₁ ∈ l :=
              hl.mem_iff.mpr (Finset.mem_toList.mpr (Finset.mem_erase.mpr ⟨hv₁_ne, hv₁_s⟩))
            exact leftNormedVar_append_mem_u1Ideal_of_odd_sum_of_exists_odd
              ⟨v₁, hv₁_l, hv₁_odd⟩ (List.cons_ne_nil v₀ []) (by simpa using hv₀_odd)
          exact hle hf_ml

/-- Over an infinite field of characteristic `2`, the $T_{\mathbb{Z}}$-ideal `u1Ideal K` equals
`zGradedIdentities K (laurentWittGrade K)`. -/
theorem u1Ideal_eq_zGradedIdentities_laurentWitt {K : Type*} [Field K] [CharP K 2] [Infinite K] :
    u1Ideal K = zGradedIdentities K (laurentWittGrade K) := by
  refine le_antisymm u1Ideal_le_zGradedIdentities_laurentWitt ?_
  rw [← zGradedIdentities_laurentWitt_eq_tzIdealClosure_multilinear,
    tzIdealClosure_le_iff (isTZIdeal_u1Ideal K)]
  rintro f ⟨hf_id, s, hf_ml⟩
  exact mem_u1Ideal_of_multilinear_mem_zGradedIdentities_laurentWitt hf_ml hf_id

/-- Over an infinite field of characteristic `2`, the set `u1BasisSet K` of same-parity
commutators `{[x_1^a, x_2^b] | a ≡ b [ZMOD 2]}` is a basis for `zGradedIdentities K
(laurentWittGrade K)`. -/
theorem isBasisOfTZIdeal_u1BasisSet_laurentWitt {K : Type*} [Field K] [CharP K 2] [Infinite K] :
    IsBasisOfTZIdeal K (u1BasisSet K) (zGradedIdentities K (laurentWittGrade K)) := by
  rw [isBasisOfTZIdeal_iff, ← u1Ideal_def]
  exact u1Ideal_eq_zGradedIdentities_laurentWitt

end MultilinearizationAndU1

/-! ### Part 3: $\mathbb{Z}$-Graded identities of $W_1$ -/

section IdentitiesW1

/-- Over any field of characteristic `2`, the $T_{\mathbb{Z}}$-ideal `w1Ideal K` is contained in
`zGradedIdentities K (polyWittGrade K)`. -/
theorem w1Ideal_le_zGradedIdentities_polyWitt {K : Type*} [Field K] [CharP K 2] :
    w1Ideal K ≤ zGradedIdentities K (polyWittGrade K) := by
  rw [w1Ideal_def, tzIdealClosure_le_iff (isTZIdeal_zGradedIdentities K (polyWittGrade K))]
  intro f hf
  rcases mem_w1BasisSet_iff.mp hf with ⟨c, hc, rfl⟩ | ⟨a, b, _, _, hab, rfl⟩
  · intro ψ hψ
    rw [evalGradedSubst_xGen]
    have hmem := hψ (1, c)
    rw [polyWittGrade_eq_bot_of_le hc] at hmem
    exact (Submodule.mem_bot K).mp hmem
  · intro ψ hψ
    rw [sameParityComm_def, LieHom.map_lie, evalGradedSubst_xGen, evalGradedSubst_xGen]
    obtain ⟨c₁, hc₁⟩ := mem_polyWittGrade_iff.mp (hψ (1, a))
    obtain ⟨c₂, hc₂⟩ := mem_polyWittGrade_iff.mp (hψ (2, b))
    rw [← hc₁, ← hc₂, smul_lie, lie_smul, lie_polyWittBasisElem_eq_zero_of_modEq hab,
      smul_zero, smul_zero]

/-- Over any infinite field `K`, the $T_{\mathbb{Z}}$-ideal of graded identities of
`PolyWitt K` (`W_1`) is generated by its multihomogeneous identities. -/
theorem zGradedIdentities_polyWitt_eq_tzIdealClosure_multihomogeneous {K : Type*} [Field K]
    [Infinite K] :
    tzIdealClosure K {f | f ∈ zGradedIdentities K (polyWittGrade K) ∧ IsMultihomogeneous K f} =
      zGradedIdentities K (polyWittGrade K) :=
  eq_tzIdealClosure_multihomogeneous_of_isTZIdeal
    (isTZIdeal_zGradedIdentities K (polyWittGrade K))

/-- Over any infinite field `K`, the $T_{\mathbb{Z}}$-ideal of graded identities of
`PolyWitt K` (`W_1`) is generated by its multilinear identities. -/
theorem zGradedIdentities_polyWitt_eq_tzIdealClosure_multilinear {K : Type*} [Field K]
    [Infinite K] :
    tzIdealClosure K {f | f ∈ zGradedIdentities K (polyWittGrade K) ∧ IsMultilinear K f} =
      zGradedIdentities K (polyWittGrade K) :=
  eq_tzIdealClosure_multilinear_of_cyclic_grades (polyWittBasisElem K) (polyWittGrade_def K)

private lemma varSupport_subset_of_mem_multilinearSpace {R : Type*} [CommRing R]
    {s : Finset GradedVar} {f : FreeZGradedLie R} (hf : f ∈ multilinearSpace R s) :
    varSupport R f ⊆ s := by
  intro v hv
  have hsub := varSupport_subset_of_mem_multihomogeneousSubmodule hf hv
  by_contra hnot
  rw [Finsupp.mem_support_iff, Finsupp.finsetSum_apply] at hsub
  apply hsub
  refine Finset.sum_eq_zero fun u hu ↦ ?_
  exact Finsupp.single_eq_of_ne fun hEq ↦ hnot (hEq ▸ hu)

/-- Over any field of characteristic `2`, every multilinear $\mathbb{Z}$-graded identity of
`PolyWitt K` (`W_1`) lies in `w1Ideal K`. -/
theorem mem_w1Ideal_of_multilinear_mem_zGradedIdentities_polyWitt {K : Type*} [Field K]
    [CharP K 2] {s : Finset GradedVar} {f : FreeZGradedLie K}
    (hf_ml : f ∈ multilinearSpace K s)
    (hf_id : f ∈ zGradedIdentities K (polyWittGrade K)) :
    f ∈ w1Ideal K := by
  by_cases hneg : ∃ v ∈ s, v.2 ≤ -2
  · rcases hneg with ⟨v₀, hv₀_s, hv₀_le⟩
    have hx1 : xGen K 1 v₀.2 ∈ w1Ideal K := by
      rw [w1Ideal_def]
      exact mem_tzIdealClosure_of_mem (mem_w1BasisSet_iff.mpr (Or.inl ⟨v₀.2, hv₀_le, rfl⟩))
    have hxv₀ : xGen K v₀.1 v₀.2 ∈ w1Ideal K := by
      rw [w1Ideal_def] at hx1 ⊢
      exact freeZGrade_le_tzIdealClosure_of_xGen_mem hx1 (xGen_mem_freeZGrade v₀.1 v₀.2)
    rw [multilinearSpace_eq_span_leftNormedVar K s hv₀_s] at hf_ml
    have hle :
        Submodule.span K {g | ∃ l : List GradedVar,
            l.Perm (s.erase v₀).toList ∧ g = leftNormedVar K (v₀ :: l)} ≤
          (w1Ideal K).toSubmodule := by
      rw [Submodule.span_le]
      rintro _ ⟨l, _, rfl⟩
      exact leftNormedVar_append_mem_ideal (List.cons_ne_nil v₀ [])
        (by simpa using hxv₀) l
    exact hle hf_ml
  · have hge : ∀ v ∈ s, -1 ≤ v.2 := by
      intro v hv
      have hnot_le : ¬ v.2 ≤ -2 := fun hle ↦ hneg ⟨v, hv, hle⟩
      omega
    have hf_u1 : f ∈ zGradedIdentities K (laurentWittGrade K) := by
      intro ψ hψ
      have hex : ∀ v : GradedVar, ∃ c : K, c • laurentWittBasisElem K v.2 = ψ v := fun v ↦
        mem_laurentWittGrade_iff.mp (hψ v)
      choose c hc using hex
      let ψ' : GradedVar → PolyWitt K := fun v ↦ c v • polyWittBasisElem K v.2
      have hψ' : IsAdmissibleSubst (polyWittGrade K) ψ' := fun v ↦
        mem_polyWittGrade_iff.mpr ⟨c v, rfl⟩
      have hcomp :
          (polyToLaurentWitt K).comp (evalGradedSubst K ψ') =
            evalGradedSubst K (fun v ↦ polyToLaurentWitt K (ψ' v)) := by
        apply hom_ext_xGen
        intro k d
        simp
      have heqOn :
          ∀ v ∈ varSupport K f, ψ v = polyToLaurentWitt K (ψ' v) := by
        intro v hv
        have hv_s : v ∈ s := varSupport_subset_of_mem_multilinearSpace hf_ml hv
        rw [← hc v, map_smul, polyToLaurentWitt_polyWittBasisElem_of_ge (hge v hv_s)]
      rw [evalGradedSubst_eq_of_eqOn_varSupport heqOn, ← DFunLike.congr_fun hcomp f,
        LieHom.comp_apply, hf_id ψ' hψ', map_zero]
    exact u1Ideal_le_w1Ideal K
      (mem_u1Ideal_of_multilinear_mem_zGradedIdentities_laurentWitt hf_ml hf_u1)

/-- Over an infinite field of characteristic `2`, the $T_{\mathbb{Z}}$-ideal `w1Ideal K` equals
`zGradedIdentities K (polyWittGrade K)`. -/
theorem w1Ideal_eq_zGradedIdentities_polyWitt {K : Type*} [Field K] [CharP K 2] [Infinite K] :
    w1Ideal K = zGradedIdentities K (polyWittGrade K) := by
  refine le_antisymm w1Ideal_le_zGradedIdentities_polyWitt ?_
  rw [← zGradedIdentities_polyWitt_eq_tzIdealClosure_multilinear,
    tzIdealClosure_le_iff (isTZIdeal_w1Ideal K)]
  rintro f ⟨hf_id, s, hf_ml⟩
  exact mem_w1Ideal_of_multilinear_mem_zGradedIdentities_polyWitt hf_ml hf_id

/-- Over an infinite field of characteristic `2`, the set `w1BasisSet K` is a basis for
`zGradedIdentities K (polyWittGrade K)`. -/
theorem isBasisOfTZIdeal_w1BasisSet_polyWitt {K : Type*} [Field K] [CharP K 2] [Infinite K] :
    IsBasisOfTZIdeal K (w1BasisSet K) (zGradedIdentities K (polyWittGrade K)) := by
  rw [isBasisOfTZIdeal_iff, ← w1Ideal_def]
  exact w1Ideal_eq_zGradedIdentities_polyWitt

end IdentitiesW1

end Papers.arxiv_2112_15048
