module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chia-An Hsu, Hsu-Lin Chien, Han-Chun Chan,
   Bin-Shun Sun, Yuan-Ting Huang, "On the Refinement of Certain Statistics on Alternating
   Words", arXiv:2106.06864v1, https://arxiv.org/abs/2106.06864. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import Papers.arxiv_2106_06864.GeneratingFunctionPolynomials
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Tactic

/-!
# Generating Function Recursions and Explicit `3`-Plate Rational Formula

This module formalizes Theorem 3.6 and Example 3.7 of Chia-An Hsu, Hsu-Lin Chien, Han-Chun Chan,
Bin-Shun Sun, and Yuan-Ting Huang, *"On the Refinement of Certain Statistics on Alternating Words"*
(`arXiv:2106.06864v1`), under standard Lean axioms. (Theorem 3.8 is formalized in
`Papers.arxiv_2106_06864.PathCountRecursion`.)

Decomposing `(m + 2)`-plate paths at their first visit to the topmost plate `m + 2` establishes
the recursive rational identity expressing `D^n_1` in terms of `nu(D^{n-1}_1)`, `de(D^{n-1}_1)`,
and `(D^n_1)'`. Specializing to `n = 3` yields the explicit rational generating function
`D^3_1 = (1 + t_2 + t_3 - t_2^2 t_3) / (1 - t_1 t_2 - t_2 t_3 - t_3 t_1 + t_1 t_2^2 t_3)`.

## Main declarations

* `Papers.arxiv_2106_06864.genSeries_mul_dePoly_pred_int`,
  `Papers.arxiv_2106_06864.genSeries_mul_dePoly_pred`,
  `Papers.arxiv_2106_06864.genSeries_eq_mul_inv_pred`,
  `Papers.arxiv_2106_06864.genSeries_eq_div_pred`: recursive generating function identity
  `de(D^{n-1}_1) · D^n_1 = nu(D^{n-1}_1) + t_n (D^n_1)'` and its explicit inverse / fraction-field
  forms for `n ≥ 2`.
* `Papers.arxiv_2106_06864.nuPoly_two`, `Papers.arxiv_2106_06864.dePoly_two`,
  `Papers.arxiv_2106_06864.nuPoly_three`, `Papers.arxiv_2106_06864.dePoly_three`,
  `Papers.arxiv_2106_06864.genSeries_three_step`,
  `Papers.arxiv_2106_06864.revSeries_genSeries_three_step`,
  `Papers.arxiv_2106_06864.dePoly_three_mul_genSeries`,
  `Papers.arxiv_2106_06864.genSeries_three_eq_div`: explicit reduced numerator, denominator, and
  rational generating function for `3` glass plates.

## Source correspondence

* Section 3, Theorem 3.6: `genSeries_mul_dePoly_pred_int`,
  `genSeries_mul_dePoly_pred`, `genSeries_eq_mul_inv_pred`, `genSeries_eq_div_pred`.
* Section 3, Example 3.7: `nuPoly_three`, `dePoly_three`,
  `genSeries_three_step`, `revSeries_genSeries_three_step`, `dePoly_three_mul_genSeries`,
  `genSeries_three_eq_div`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2106_06864
/-! ### Theorem 3.6: Recursive Generating Function Identity for `D^n_1` -/

private def notLastBool {m : ℕ} (x : Fin (m + 2)) : Bool :=
  decide (x ≠ Fin.last (m + 1))

private lemma notLastBool_eq_true_iff {m : ℕ} (x : Fin (m + 2)) :
    notLastBool x = true ↔ x.val < m + 1 := by
  simp only [notLastBool, decide_eq_true_eq, ne_eq, Fin.ext_iff, Fin.val_last]
  have := x.isLt
  omega

private lemma notLastBool_eq_false_iff {m : ℕ} (x : Fin (m + 2)) :
    notLastBool x = false ↔ x = Fin.last (m + 1) := by
  simp [notLastBool]

private def unmapCastSucc {m : ℕ} :
    ∀ (w : List (Fin (m + 2))), (∀ x ∈ w, x.val < m + 1) → List (Fin (m + 1))
  | [], _ => []
  | a :: rest, hw =>
    ⟨a.val, hw a List.mem_cons_self⟩ ::
      unmapCastSucc rest (fun x hx ↦ hw x (List.mem_cons_of_mem a hx))

private lemma unmapCastSucc_map {m : ℕ} :
    ∀ (w : List (Fin (m + 2))) (hw : ∀ x ∈ w, x.val < m + 1),
      (unmapCastSucc w hw).map Fin.castSucc = w
  | [], _ => rfl
  | a :: rest, hw => by
    have ih := unmapCastSucc_map rest (fun x hx ↦ hw x (List.mem_cons_of_mem a hx))
    have ha : Fin.castSucc (⟨a.val, hw a List.mem_cons_self⟩ : Fin (m + 1)) = a := Fin.ext rfl
    simp only [unmapCastSucc, List.map_cons, ha, ih]

private lemma map_unmapCastSucc {m : ℕ} (w' : List (Fin (m + 1)))
    (hw : ∀ x ∈ w'.map Fin.castSucc, x.val < m + 1) :
    unmapCastSucc (w'.map Fin.castSucc) hw = w' :=
  List.map_injective_iff.mpr (Fin.castSucc_injective (m + 1)) (unmapCastSucc_map _ hw)

private lemma list_count_map_castSucc {m : ℕ} (w' : List (Fin (m + 1))) (k : Fin (m + 1)) :
    (w'.map Fin.castSucc).count (Fin.castSucc k) = w'.count k := by
  induction w' with
  | nil => simp
  | cons a tail ih =>
    by_cases h : a = k
    · subst h; simp [ih]
    · have hne : Fin.castSucc a ≠ Fin.castSucc k :=
        fun heq ↦ h (Fin.castSucc_injective (m + 1) heq)
      simp [h, hne, ih]

private lemma list_count_map_castSucc_last {m : ℕ} (w' : List (Fin (m + 1))) :
    (w'.map Fin.castSucc).count (Fin.last (m + 1)) = 0 := by
  rw [List.count_eq_zero]
  intro hmem
  rcases List.mem_map.mp hmem with ⟨x, _, hx⟩
  have hval := congr_arg Fin.val hx
  simp only [Fin.val_castSucc, Fin.val_last] at hval
  omega

private lemma list_count_map_finRev_gen {n : ℕ} (w : List (Fin n)) (k : Fin n) :
    (w.map Fin.rev).count k = w.count (Fin.rev k) := by
  induction w with
  | nil => simp
  | cons a tail ih =>
    by_cases h : Fin.rev a = k
    · have ha : a = Fin.rev k := by rw [← h, Fin.rev_rev]
      simp [ha, ih]
    · have ha : a ≠ Fin.rev k := fun heq ↦ h (by rw [heq, Fin.rev_rev])
      simp [h, ha, ih]

private lemma list_map_finRev_finRev_gen {n : ℕ} (w : List (Fin n)) :
    (w.map Fin.rev).map Fin.rev = w := by
  induction w with
  | nil => rfl
  | cons a tail ih => simp [Fin.rev_rev, ih]

private def natVecToFinsupp {n : ℕ} (d : Fin n →₀ ℕ) : Fin n → ℤ :=
  fun k ↦ (d k : ℤ)

private def castSuccEmb (m : ℕ) : Fin (m + 1) ↪ Fin (m + 2) :=
  ⟨Fin.castSucc, Fin.castSucc_injective (m + 1)⟩

private lemma embDomain_castSucc_apply {m : ℕ} (d : Fin (m + 1) →₀ ℕ) (k : Fin (m + 2)) :
    Finsupp.embDomain (castSuccEmb m) d k =
      if hk : k.val < m + 1 then d ⟨k.val, hk⟩ else 0 := by
  by_cases hk : k.val < m + 1
  · have hkeq : k = (castSuccEmb m) ⟨k.val, hk⟩ := Fin.ext rfl
    rw [dite_eq_left hk]
    conv_lhs => rw [hkeq]
    exact Finsupp.embDomain_apply_self _ _ _
  · rw [dite_eq_right hk, Finsupp.embDomain_of_notMem_range]
    rintro ⟨j, hj⟩
    have hval := congr_arg Fin.val hj
    simp only [castSuccEmb, Function.Embedding.coeFn_mk, Fin.val_castSucc] at hval
    omega

private lemma coeff_rename_castSucc {R : Type*} [CommSemiring R] {m : ℕ}
    (F : MvPowerSeries (Fin (m + 1)) R) (d : Fin (m + 2) →₀ ℕ) :
    MvPowerSeries.coeff d (MvPowerSeries.rename Fin.castSucc F) =
      if d (Fin.last (m + 1)) = 0 then
        MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm fun k ↦ d (Fin.castSucc k)) F
      else 0 := by
  by_cases hlast : d (Fin.last (m + 1)) = 0
  · rw [ite_eq_left hlast]
    let d₀ : Fin (m + 1) →₀ ℕ := Finsupp.equivFunOnFinite.symm fun k ↦ d (Fin.castSucc k)
    have hd : Finsupp.embDomain (castSuccEmb m) d₀ = d := by
      ext k
      rw [embDomain_castSucc_apply]
      split_ifs with hk
      · simp [d₀, Fin.castSucc]
      · have hkeq : k = Fin.last (m + 1) := by ext; simp only [Fin.val_last]; omega
        rw [hkeq, hlast]
    have hcoeff := MvPowerSeries.coeff_embDomain_rename (e := castSuccEmb m) F d₀
    rw [hd] at hcoeff
    exact hcoeff
  · rw [ite_eq_right hlast]
    refine MvPowerSeries.coeff_rename_eq_zero Fin.castSucc F ?_
    rintro ⟨d₀, hd₀⟩
    have hk := congr_arg (fun f : Fin (m + 2) →₀ ℕ ↦ f (Fin.last (m + 1))) hd₀
    have hmap : Finsupp.mapDomain Fin.castSucc d₀ = Finsupp.embDomain (castSuccEmb m) d₀ := by
      rw [Finsupp.embDomain_eq_mapDomain]
      rfl
    rw [hmap, embDomain_castSucc_apply] at hk
    have hnot : ¬ (Fin.last (m + 1)).val < m + 1 := by simp
    rw [dite_eq_right hnot] at hk
    exact hlast hk.symm

private lemma list_getElem_congr {α : Type*} {l₁ l₂ : List α} (h : l₁ = l₂) (i : ℕ)
    (hi : i < l₁.length) : l₁[i] = l₂[i]'(h ▸ hi) := by
  subst h; rfl

private abbrev SplitHasLast (m : ℕ) (d : Fin (m + 2) →₀ ℕ) :=
  {P : GlassPath (m + 2) // P.CorrespondsToVec (natVecToFinsupp d) ∧ Fin.last (m + 1) ∈ P.plates}

private abbrev SplitValidPair (m : ℕ) (d : Fin (m + 2) →₀ ℕ) :=
  {p : (Fin (m + 2) →₀ ℕ) × (Fin (m + 2) →₀ ℕ) //
    p ∈ (Finset.antidiagonal d).filter
      (fun p ↦ p.1 (Fin.last (m + 1)) = 0 ∧
        Even (∑ k : Fin (m + 1), p.1 (Fin.castSucc k)) ∧
        1 ≤ p.2 (Fin.last (m + 1)))}

private abbrev SplitPiece (m : ℕ) (d : Fin (m + 2) →₀ ℕ) (p : SplitValidPair m d) :=
  {P₁ : GlassPath (m + 1) //
    P₁.CorrespondsToVec (fun k : Fin (m + 1) ↦ (p.1.1 (Fin.castSucc k) : ℤ))} ×
  {Q : GlassPath (m + 2) //
    Q.CorrespondsToVec (revVec (fun k : Fin (m + 2) ↦
      ((p.1.2 - Finsupp.single (Fin.last (m + 1)) (1 : ℕ)) k : ℤ)))}

private noncomputable def splitLastFwd (m : ℕ) (d : Fin (m + 2) →₀ ℕ) :
    SplitHasLast m d → Σ p : SplitValidPair m d, SplitPiece m d p := fun ⟨P, hP, hmem⟩ ↦ by
  classical
  have hex : ∃ x ∈ P.plates, notLastBool x = false :=
    ⟨Fin.last (m + 1), hmem, (notLastBool_eq_false_iff _).mpr rfl⟩
  let pre := (P.plates.span notLastBool).1
  let tail := (P.plates.span notLastBool).2
  have hspec := list_span_first_hit notLastBool P.plates hex
  have hpre_lt : ∀ x ∈ pre, x.val < m + 1 := fun x hx ↦ by
    rcases hspec with ⟨pre', b', suf', hsp, _, hpre', _⟩
    have hpre_eq : pre = pre' := congr_arg Prod.fst hsp
    rw [hpre_eq] at hx
    exact (notLastBool_eq_true_iff x).mp (hpre' x hx)
  let w₁ := unmapCastSucc pre hpre_lt
  have hw₁_map : w₁.map Fin.castSucc = pre := unmapCastSucc_map pre hpre_lt
  have htail_cons : ∃ suf, tail = Fin.last (m + 1) :: suf ∧
      P.plates = pre ++ Fin.last (m + 1) :: suf := by
    rcases hspec with ⟨pre', b', suf', hsp, heq, _, hpb⟩
    have hpre_eq : pre = pre' := congr_arg Prod.fst hsp
    have htail_eq : tail = b' :: suf' := congr_arg Prod.snd hsp
    have hb_eq : b' = Fin.last (m + 1) := (notLastBool_eq_false_iff b').mp hpb
    subst hb_eq
    exact ⟨suf', htail_eq, by rw [hpre_eq, heq]⟩
  let suf := Classical.choose htail_cons
  have hsuf : tail = Fin.last (m + 1) :: suf ∧ P.plates = pre ++ Fin.last (m + 1) :: suf :=
    Classical.choose_spec htail_cons
  have hpre_even : Even pre.length := by
    cases hpre_nil : pre with
    | nil => simp
    | cons a₀ pre_rest =>
      have hprefix_alt : IsAlternatingWord (pre ++ [Fin.last (m + 1)]) := by
        rw [isAlternatingWord_def]
        intro k hk
        simp only [List.length_append, List.length_singleton] at hk
        have hlen_lt : k + 1 < P.plates.length := by
          rw [hsuf.2]
          simp only [List.length_append, List.length_cons]
          omega
        have hstep := (isAlternatingWord_def P.plates).mp P.isAlternating k hlen_lt
        have h0 : (pre ++ [Fin.last (m + 1)])[k] = P.plates[k] := by
          rw [list_getElem_congr hsuf.2, List.getElem_append_left (by omega),
            List.getElem_append_left (by omega)]
        have h1 : (pre ++ [Fin.last (m + 1)])[k + 1] = P.plates[k + 1] := by
          rw [list_getElem_congr hsuf.2]
          by_cases hk1 : k + 1 < pre.length
          · rw [List.getElem_append_left hk1, List.getElem_append_left hk1]
          · have hk1_eq : k + 1 = pre.length := by omega
            rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
            simp [hk1_eq]
        rwa [h0, h1]
      have hne_pre : pre ≠ [] := by simp [hpre_nil]
      have hlast_mem := List.getLast_mem hne_pre
      have hlast_lt : pre.getLast hne_pre < Fin.last (m + 1) :=
        Fin.lt_def.mpr (hpre_lt _ hlast_mem)
      have hc := (isAlternatingWord_concat_iff pre (Fin.last (m + 1))).mp hprefix_alt
      have hcond := hc.2 (pre.getLast hne_pre) (List.getLast?_eq_some_getLast hne_pre)
      split_ifs at hcond with he
      · rwa [hpre_nil] at he
      · exfalso; exact Nat.not_lt_of_ge (Fin.le_last _) hcond
  have hsplit_alt := (isAlternatingWord_append_of_even hpre_even).mp (hsuf.2 ▸ P.isAlternating)
  have halt₁ : IsAlternatingWord w₁ :=
    (isAlternatingWord_map_strictMono_iff (fun _ _ ↦ Fin.castSucc_lt_castSucc_iff) w₁).mp
      (hw₁_map.symm ▸ hsplit_alt.1)
  have hcons_alt := (isAlternatingWord_cons_finRev_iff (Fin.last (m + 1)) suf).mp hsplit_alt.2.1
  have hP' := (GlassPath.correspondsToVec_iff P (natVecToFinsupp d)).mp hP
  let d₁ : Fin (m + 2) →₀ ℕ := Finsupp.equivFunOnFinite.symm fun k ↦ pre.count k
  let d₂ : Fin (m + 2) →₀ ℕ :=
    Finsupp.equivFunOnFinite.symm fun k ↦ (Fin.last (m + 1) :: suf).count k
  have hd_add : d₁ + d₂ = d := by
    ext k
    have hd1k : d₁ k = pre.count k := rfl
    have hd2k : d₂ k = (Fin.last (m + 1) :: suf).count k := rfl
    rw [Finsupp.add_apply, hd1k, hd2k, ← List.count_append, ← hsuf.2]
    have hc := congr_fun hP'.2 k
    simp only [GlassPath.reflectionVec_apply, natVecToFinsupp] at hc
    exact Int.ofNat.inj hc
  have hd₁_last : d₁ (Fin.last (m + 1)) = 0 := by
    change pre.count (Fin.last (m + 1)) = 0
    rw [← hw₁_map]
    exact list_count_map_castSucc_last w₁
  have hd₁_even : Even (∑ k : Fin (m + 1), d₁ (Fin.castSucc k)) := by
    have hsum : (∑ k : Fin (m + 1), d₁ (Fin.castSucc k)) = pre.length := by
      have hd1c : ∀ k : Fin (m + 1), d₁ (Fin.castSucc k) = w₁.count k := fun k ↦ by
        change pre.count (Fin.castSucc k) = w₁.count k
        rw [← hw₁_map, list_count_map_castSucc]
      simp_rw [hd1c]
      have hlen : w₁.length = pre.length := by rw [← hw₁_map, List.length_map]
      rw [← hlen]
      induction w₁ with
      | nil => simp
      | cons a t ih =>
        have hcons : ∀ k : Fin (m + 1),
            (a :: t).count k = t.count k + (if k = a then 1 else 0) := by
          intro k; by_cases hka : k = a
          · subst hka; simp
          · simp [Ne.symm hka, hka]
        simp_rw [hcons]; rw [Finset.sum_add_distrib, ih]; simp
    rwa [hsum]
  have hd₂_last : 1 ≤ d₂ (Fin.last (m + 1)) := by
    change 1 ≤ (Fin.last (m + 1) :: suf).count (Fin.last (m + 1))
    simp
  refine ⟨⟨(d₁, d₂), Finset.mem_filter.mpr
      ⟨Finset.mem_antidiagonal.mpr hd_add, hd₁_last, hd₁_even, hd₂_last⟩⟩,
    ⟨⟨w₁, halt₁⟩, (GlassPath.correspondsToVec_iff _ _).mpr ⟨?_, ?_⟩⟩,
    ⟨⟨suf.map Fin.rev, hcons_alt.2⟩, (GlassPath.correspondsToVec_iff _ _).mpr ⟨?_, ?_⟩⟩⟩
  · rw [GlassPath.startsAtFirstPlate_mk]
    cases hw₁_nil : w₁ with
    | nil => simp
    | cons a rest =>
      intro x hx
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hx
      subst hx
      have hpre_head : P.plates.head? = some (Fin.castSucc a) := by
        rw [hsuf.2, ← hw₁_map, hw₁_nil]; simp
      exact (GlassPath.startsAtFirstPlate_def P).mp hP'.1 (Fin.castSucc a) hpre_head
  · ext k
    simp only [GlassPath.reflectionVec_apply]
    change (w₁.count k : ℤ) = (pre.count (Fin.castSucc k) : ℤ)
    rw [← hw₁_map, list_count_map_castSucc]
  · rw [GlassPath.startsAtFirstPlate_mk]
    cases hsuf_nil : suf with
    | nil => simp
    | cons b rest =>
      intro x hx
      simp only [List.map_cons, List.head?_cons, Option.mem_def, Option.some.injEq] at hx
      subst hx
      have hb_lt := hcons_alt.1 b (by simp [hsuf_nil])
      have hrev_lt : Fin.rev (Fin.last (m + 1)) < Fin.rev b := Fin.rev_lt_rev.mpr hb_lt
      simpa [Fin.lt_def] using hrev_lt
  · ext k
    simp only [GlassPath.reflectionVec_apply, list_count_map_finRev_gen, revVec_apply,
      Finsupp.tsub_apply]
    change (suf.count (Fin.rev k) : ℤ) =
      (((Fin.last (m + 1) :: suf).count (Fin.rev k) -
        Finsupp.single (Fin.last (m + 1)) (1 : ℕ) (Fin.rev k) : ℕ) : ℤ)
    rw [List.count_cons]
    by_cases hk : Fin.rev k = Fin.last (m + 1)
    · have hk0 : k = 0 := by
        have := congr_arg Fin.rev hk
        simpa using this
      subst hk0
      simp
    · rw [Finsupp.single_eq_of_ne hk]
      simp [beq_false_of_ne (Ne.symm hk)]

private def splitLastBwd (m : ℕ) (d : Fin (m + 2) →₀ ℕ) :
    (Σ p : SplitValidPair m d, SplitPiece m d p) → SplitHasLast m d :=
  fun ⟨⟨⟨d₁, d₂⟩, hp⟩, ⟨P₁, hP₁⟩, ⟨Q, hQ⟩⟩ ↦ by
    have hp_mem := Finset.mem_filter.mp hp
    have hd_add : d₁ + d₂ = d := Finset.mem_antidiagonal.mp hp_mem.1
    have hd₁_last : d₁ (Fin.last (m + 1)) = 0 := hp_mem.2.1
    have hd₁_even : Even (∑ k : Fin (m + 1), d₁ (Fin.castSucc k)) := hp_mem.2.2.1
    have hP₁' := (GlassPath.correspondsToVec_iff P₁ _).mp hP₁
    have hQ' := (GlassPath.correspondsToVec_iff Q _).mp hQ
    let pre := P₁.plates.map Fin.castSucc
    let suf := Q.plates.map Fin.rev
    have hpre_even : Even pre.length := by
      have hlen : pre.length = ∑ k : Fin (m + 1), d₁ (Fin.castSucc k) := by
        simp only [pre, List.length_map]
        have hsum := P₁.sum_reflectionVec
        rw [hP₁'.2, GlassPath.length_def] at hsum
        exact Int.ofNat.inj (by simpa using hsum.symm)
      rwa [hlen]
    have hpre_alt : IsAlternatingWord pre :=
      (isAlternatingWord_map_strictMono_iff
        (fun _ _ ↦ Fin.castSucc_lt_castSucc_iff) P₁.plates).mpr P₁.isAlternating
    have hcons_alt : IsAlternatingWord (Fin.last (m + 1) :: suf) := by
      rw [isAlternatingWord_cons_finRev_iff, list_map_finRev_finRev_gen]
      refine ⟨fun b hb ↦ ?_, Q.isAlternating⟩
      cases hQh : Q.plates with
      | nil => simp [suf, hQh] at hb
      | cons c rest =>
        simp only [suf, hQh, List.map_cons, List.head?_cons, Option.mem_def,
          Option.some.injEq] at hb
        subst hb
        have hc_pos : (0 : Fin (m + 2)) < c :=
          Fin.lt_def.mpr ((GlassPath.startsAtFirstPlate_def Q).mp hQ'.1 c (by simp [hQh]))
        simpa using Fin.rev_lt_rev.mpr hc_pos
    have halt : IsAlternatingWord (pre ++ Fin.last (m + 1) :: suf) := by
      rw [isAlternatingWord_append_of_even hpre_even]
      refine ⟨hpre_alt, hcons_alt, fun x hx y hy ↦ ?_⟩
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
      subst hy
      have hx_mem := List.mem_of_getLast? hx
      rcases List.mem_map.mp hx_mem with ⟨a, _, rfl⟩
      exact Fin.lt_def.mpr a.isLt
    refine ⟨⟨pre ++ Fin.last (m + 1) :: suf, halt⟩,
      (GlassPath.correspondsToVec_iff _ _).mpr ⟨?_, ?_⟩,
      List.mem_append_right _ List.mem_cons_self⟩
    · rw [GlassPath.startsAtFirstPlate_mk]
      cases hP₁p : P₁.plates with
      | nil =>
        rintro x hx
        simp only [pre, hP₁p, List.map_nil, List.nil_append, List.head?_cons, Option.mem_def,
          Option.some.injEq] at hx
        subst hx
        exact Nat.succ_pos m
      | cons a rest =>
        intro x hx
        simp only [pre, hP₁p, List.map_cons, List.cons_append, List.head?_cons, Option.mem_def,
          Option.some.injEq] at hx
        subst hx
        exact (GlassPath.startsAtFirstPlate_def P₁).mp hP₁'.1 a (by simp [hP₁p])
    · ext k
      simp only [GlassPath.reflectionVec_apply, List.count_append, List.count_cons, natVecToFinsupp]
      have hd_k : (d₁ k : ℤ) + (d₂ k : ℤ) = (d k : ℤ) := by
        exact_mod_cast congr_arg (fun f : Fin (m + 2) →₀ ℕ ↦ f k) hd_add
      rw [← hd_k]
      have hc_pre : (pre.count k : ℤ) = (d₁ k : ℤ) := by
        by_cases hk : k.val < m + 1
        · let k₀ : Fin (m + 1) := ⟨k.val, hk⟩
          have hkeq : k = Fin.castSucc k₀ := Fin.ext rfl
          rw [hkeq]
          simp only [pre, list_count_map_castSucc]
          simpa only [GlassPath.reflectionVec_apply] using congr_fun hP₁'.2 k₀
        · have hkeq : k = Fin.last (m + 1) := by ext; simp only [Fin.val_last]; omega
          rw [hkeq, hd₁_last]
          simp [pre, list_count_map_castSucc_last]
      have hc_suf : (suf.count k : ℤ) + (if Fin.last (m + 1) = k then 1 else 0) = (d₂ k : ℤ) := by
        have hQk := congr_fun hQ'.2 (Fin.rev k)
        simp only [GlassPath.reflectionVec_apply, revVec_apply, Fin.rev_rev,
          Finsupp.tsub_apply] at hQk
        rw [list_count_map_finRev_gen]
        by_cases hk : k = Fin.last (m + 1)
        · subst hk
          have hle : 1 ≤ d₂ (Fin.last (m + 1)) := hp_mem.2.2.2
          rw [Finsupp.single_eq_same] at hQk
          have hnat : Q.plates.count 0 = d₂ (Fin.last (m + 1)) - 1 := by
            simpa using Int.ofNat.inj hQk
          have hsum_nat : Q.plates.count 0 + 1 = d₂ (Fin.last (m + 1)) := by omega
          simp only [Fin.rev_last, ↓reduceIte]
          exact_mod_cast hsum_nat
        · have hkne : Fin.last (m + 1) ≠ k := Ne.symm hk
          rw [Finsupp.single_eq_of_ne hk, Nat.sub_zero] at hQk
          simp only [hQk, ite_eq_right hkne, add_zero]
      push_cast
      simp only [beq_iff_eq]
      rw [← add_assoc, hc_pre, add_assoc, hc_suf]

private lemma splitLast_left_inv (m : ℕ) (d : Fin (m + 2) →₀ ℕ) (x : SplitHasLast m d) :
    splitLastBwd m d (splitLastFwd m d x) = x := by
  rcases x with ⟨P, hP, hmem⟩
  apply Subtype.ext; apply GlassPath.ext
  have hex : ∃ x ∈ P.plates, notLastBool x = false :=
    ⟨Fin.last (m + 1), hmem, (notLastBool_eq_false_iff _).mpr rfl⟩
  have hspec := list_span_first_hit notLastBool P.plates hex
  let pre := (P.plates.span notLastBool).1
  let tail := (P.plates.span notLastBool).2
  have hpre_lt : ∀ x ∈ pre, x.val < m + 1 := fun x hx ↦ by
    rcases hspec with ⟨pre', b', suf', hsp, _, hpre', _⟩
    have hpre_eq : pre = pre' := congr_arg Prod.fst hsp
    rw [hpre_eq] at hx
    exact (notLastBool_eq_true_iff x).mp (hpre' x hx)
  have htail_cons : ∃ suf, tail = Fin.last (m + 1) :: suf ∧
      P.plates = pre ++ Fin.last (m + 1) :: suf := by
    rcases hspec with ⟨pre', b', suf', hsp, heq, _, hpb⟩
    have hpre_eq : pre = pre' := congr_arg Prod.fst hsp
    have htail_eq : tail = b' :: suf' := congr_arg Prod.snd hsp
    have hb_eq : b' = Fin.last (m + 1) := (notLastBool_eq_false_iff b').mp hpb
    subst hb_eq
    exact ⟨suf', htail_eq, by rw [hpre_eq, heq]⟩
  let suf := Classical.choose htail_cons
  have hsuf := Classical.choose_spec htail_cons
  change (unmapCastSucc pre hpre_lt).map Fin.castSucc ++
    Fin.last (m + 1) :: (suf.map Fin.rev).map Fin.rev = P.plates
  rw [unmapCastSucc_map, list_map_finRev_finRev_gen, ← hsuf.2]

private lemma splitLast_right_inv (m : ℕ) (d : Fin (m + 2) →₀ ℕ)
    (y : Σ p : SplitValidPair m d, SplitPiece m d p) :
    splitLastFwd m d (splitLastBwd m d y) = y := by
  rcases y with ⟨⟨⟨d₁, d₂⟩, hp⟩, ⟨P₁, hP₁⟩, ⟨Q, hQ⟩⟩
  have hP₁' := (GlassPath.correspondsToVec_iff P₁ _).mp hP₁
  have hQ' := (GlassPath.correspondsToVec_iff Q _).mp hQ
  let pre := P₁.plates.map Fin.castSucc
  let suf := Q.plates.map Fin.rev
  have hpre_true : ∀ x ∈ pre, notLastBool x = true := by
    intro x hx
    rcases List.mem_map.mp hx with ⟨a, _, rfl⟩
    exact (notLastBool_eq_true_iff _).mpr a.isLt
  have hspan : (pre ++ Fin.last (m + 1) :: suf).span notLastBool =
      (pre, Fin.last (m + 1) :: suf) :=
    list_span_append_cons notLastBool pre (Fin.last (m + 1)) suf hpre_true
      ((notLastBool_eq_false_iff _).mpr rfl)
  have hpre_lt : ∀ x ∈ (pre ++ Fin.last (m + 1) :: suf).span notLastBool |>.1,
      x.val < m + 1 := fun x hx ↦ by
    rw [hspan] at hx
    exact (notLastBool_eq_true_iff x).mp (hpre_true x hx)
  have hw₁_eq : unmapCastSucc ((pre ++ Fin.last (m + 1) :: suf).span notLastBool).1 hpre_lt =
      P₁.plates := by
    have h1 : ((pre ++ Fin.last (m + 1) :: suf).span notLastBool).1 = pre :=
      congr_arg Prod.fst hspan
    have h2 : ∀ x ∈ pre, x.val < m + 1 :=
      fun x hx ↦ (notLastBool_eq_true_iff x).mp (hpre_true x hx)
    have h3 : unmapCastSucc ((pre ++ Fin.last (m + 1) :: suf).span notLastBool).1 hpre_lt =
        unmapCastSucc pre h2 := by
      generalize ((pre ++ Fin.last (m + 1) :: suf).span notLastBool).1 = l at h1 hpre_lt ⊢
      subst h1
      rfl
    rw [h3]
    exact map_unmapCastSucc P₁.plates h2
  have htail_cons : ∃ suf', ((pre ++ Fin.last (m + 1) :: suf).span notLastBool).2 =
      Fin.last (m + 1) :: suf' ∧
      pre ++ Fin.last (m + 1) :: suf =
        ((pre ++ Fin.last (m + 1) :: suf).span notLastBool).1 ++ Fin.last (m + 1) :: suf' := by
    refine ⟨suf, congr_arg Prod.snd hspan, ?_⟩
    rw [congr_arg Prod.fst hspan]
  have hsuf_eq : Classical.choose htail_cons = suf := by
    have h1 := (Classical.choose_spec htail_cons).1
    have h2 : ((pre ++ Fin.last (m + 1) :: suf).span notLastBool).2 =
        Fin.last (m + 1) :: suf := congr_arg Prod.snd hspan
    exact (List.cons.inj (h1.symm.trans h2)).2
  have hd₁_eq : (Finsupp.equivFunOnFinite.symm fun k ↦
      ((pre ++ Fin.last (m + 1) :: suf).span notLastBool).1.count k) = d₁ := by
    ext k
    change ((pre ++ Fin.last (m + 1) :: suf).span notLastBool).1.count k = d₁ k
    rw [congr_arg Prod.fst hspan]
    by_cases hk : k.val < m + 1
    · let k₀ : Fin (m + 1) := ⟨k.val, hk⟩
      have hkeq : k = Fin.castSucc k₀ := Fin.ext rfl
      rw [hkeq]
      simp only [pre, list_count_map_castSucc]
      exact Nat.cast_injective
        (by simpa only [GlassPath.reflectionVec_apply] using congr_fun hP₁'.2 k₀)
    · have hkeq : k = Fin.last (m + 1) := by ext; simp only [Fin.val_last]; omega
      rw [hkeq, (Finset.mem_filter.mp hp).2.1]
      simp [pre, list_count_map_castSucc_last]
  have hd₂_eq : (Finsupp.equivFunOnFinite.symm fun k ↦
      (Fin.last (m + 1) :: Classical.choose htail_cons).count k) = d₂ := by
    ext k
    change (Fin.last (m + 1) :: Classical.choose htail_cons).count k = d₂ k
    rw [hsuf_eq, List.count_cons]
    have hQk := congr_fun hQ'.2 (Fin.rev k)
    simp only [GlassPath.reflectionVec_apply, revVec_apply, Fin.rev_rev,
      Finsupp.tsub_apply] at hQk
    rw [list_count_map_finRev_gen]
    by_cases hk : k = Fin.last (m + 1)
    · subst hk
      have hle : 1 ≤ d₂ (Fin.last (m + 1)) := (Finset.mem_filter.mp hp).2.2.2
      rw [Finsupp.single_eq_same] at hQk
      have hnat : Q.plates.count 0 = d₂ (Fin.last (m + 1)) - 1 := by
        simpa using Int.ofNat.inj hQk
      simp
      omega
    · have hkne : Fin.last (m + 1) ≠ k := Ne.symm hk
      rw [Finsupp.single_eq_of_ne hk, Nat.sub_zero] at hQk
      simp only [beq_false_of_ne hkne, Bool.false_eq_true, ↓reduceIte, add_zero]
      exact Nat.cast_injective hQk
  rcases hy : splitLastFwd m d (splitLastBwd m d ⟨⟨(d₁, d₂), hp⟩, ⟨P₁, hP₁⟩, ⟨Q, hQ⟩⟩) with
    ⟨p', P₁', Q'⟩
  have hp' : p' = ⟨(d₁, d₂), hp⟩ := by
    apply Subtype.ext
    apply Prod.ext
    · exact (congr_arg (fun x ↦ x.1.1.1) hy).symm.trans hd₁_eq
    · exact (congr_arg (fun x ↦ x.1.1.2) hy).symm.trans hd₂_eq
  subst hp'
  refine Sigma.ext rfl (heq_of_eq (Prod.ext (Subtype.ext (GlassPath.ext ?_))
    (Subtype.ext (GlassPath.ext ?_))))
  · exact (congr_arg (fun x ↦ x.2.1.1.plates) hy).symm.trans hw₁_eq
  · have hq := congr_arg (fun x ↦ x.2.2.1.plates) hy
    refine hq.symm.trans ?_
    dsimp only [splitLastFwd]
    convert list_map_finRev_finRev_gen Q.plates
    exact hsuf_eq

private lemma pathCount_split_last (m : ℕ) (d : Fin (m + 2) →₀ ℕ) :
    pathCount (natVecToFinsupp d) =
      (if d (Fin.last (m + 1)) = 0 then
        pathCount (fun k : Fin (m + 1) ↦ (d (Fin.castSucc k) : ℤ))
      else 0) +
      ∑ p ∈ (Finset.antidiagonal d).filter
          (fun p ↦ p.1 (Fin.last (m + 1)) = 0 ∧
            Even (∑ k : Fin (m + 1), p.1 (Fin.castSucc k)) ∧
            1 ≤ p.2 (Fin.last (m + 1))),
        pathCount (fun k : Fin (m + 1) ↦ (p.1 (Fin.castSucc k) : ℤ)) *
          pathCount (revVec (fun k : Fin (m + 2) ↦
            ((p.2 - Finsupp.single (Fin.last (m + 1)) (1 : ℕ)) k : ℤ))) := by
  classical
  rw [pathCount_def]
  let Total := {P : GlassPath (m + 2) // P.CorrespondsToVec (natVecToFinsupp d)}
  let NoLast := {P : GlassPath (m + 2) //
    P.CorrespondsToVec (natVecToFinsupp d) ∧ Fin.last (m + 1) ∉ P.plates}
  have eSplit : Total ≃ NoLast ⊕ SplitHasLast m d :=
    { toFun := fun ⟨P, hP⟩ ↦
        if hm : Fin.last (m + 1) ∈ P.plates then Sum.inr ⟨P, hP, hm⟩
        else Sum.inl ⟨P, hP, hm⟩
      invFun := fun s ↦ match s with
        | Sum.inl ⟨P, hP, _⟩ => ⟨P, hP⟩
        | Sum.inr ⟨P, hP, _⟩ => ⟨P, hP⟩
      left_inv := fun ⟨P, hP⟩ ↦ by dsimp only; split_ifs <;> rfl
      right_inv := fun s ↦ by
        rcases s with ⟨P, hP, hm⟩ | ⟨P, hP, hm⟩ <;> simp [hm] }
  have hNoLast : Nat.card NoLast =
      if d (Fin.last (m + 1)) = 0 then
        pathCount (fun k : Fin (m + 1) ↦ (d (Fin.castSucc k) : ℤ))
      else 0 := by
    by_cases hlast : d (Fin.last (m + 1)) = 0
    · rw [ite_eq_left hlast]
      have hsnoc := pathCount_snoc_zero (natVecToFinsupp d) (by simp [natVecToFinsupp, hlast])
      change Nat.card NoLast = pathCount (fun k ↦ natVecToFinsupp d k.castSucc)
      rw [← hsnoc, pathCount_def]
      refine Nat.card_congr (Equiv.subtypeEquivRight fun P ↦ ?_)
      refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, ?_⟩⟩
      have hP' := (GlassPath.correspondsToVec_iff P (natVecToFinsupp d)).mp h
      have hc := congr_fun hP'.2 (Fin.last (m + 1))
      simp only [GlassPath.reflectionVec_apply, natVecToFinsupp, hlast, Nat.cast_zero] at hc
      exact List.count_eq_zero.mp (Int.ofNat.inj hc)
    · rw [ite_eq_right hlast]
      refine Nat.card_eq_zero.mpr (Or.inl ⟨fun ⟨P, hP, hnot⟩ ↦ hlast ?_⟩)
      have hP' := (GlassPath.correspondsToVec_iff P (natVecToFinsupp d)).mp hP
      have hc := congr_fun hP'.2 (Fin.last (m + 1))
      simp only [GlassPath.reflectionVec_apply, natVecToFinsupp,
        List.count_eq_zero.mpr hnot, Nat.cast_zero] at hc
      exact Int.ofNat.inj hc.symm
  have eHasLast : SplitHasLast m d ≃ Σ p : SplitValidPair m d, SplitPiece m d p :=
    { toFun := splitLastFwd m d
      invFun := splitLastBwd m d
      left_inv := splitLast_left_inv m d
      right_inv := splitLast_right_inv m d }
  have _ : Finite NoLast :=
    Finite.of_injective (fun P ↦ (⟨P.1, P.2.1⟩ : Total)) fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)
  have _ : Finite (SplitHasLast m d) :=
    Finite.of_injective (fun P ↦ (⟨P.1, P.2.1⟩ : Total)) fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)
  have _ : Fintype (SplitValidPair m d) := Finset.fintypeCoeSort _
  rw [Nat.card_congr eSplit, Nat.card_sum, hNoLast, Nat.card_congr eHasLast, Nat.card_sigma]
  congr 1
  have hpiece : ∀ p : SplitValidPair m d,
      Nat.card (SplitPiece m d p) =
        pathCount (fun k : Fin (m + 1) ↦ (p.1.1 (Fin.castSucc k) : ℤ)) *
          pathCount (revVec (fun k : Fin (m + 2) ↦
            ((p.1.2 - Finsupp.single (Fin.last (m + 1)) (1 : ℕ)) k : ℤ))) := fun p ↦ by
    dsimp only [SplitPiece]
    rw [Nat.card_prod, pathCount_def, pathCount_def]
  simp_rw [hpiece]
  symm
  exact Finset.sum_subtype _ (fun _ ↦ Iff.rfl) _

private lemma genSeries_succ_succ_eq (m : ℕ) :
    genSeries ℤ (m + 2) 0 =
      MvPowerSeries.rename Fin.castSucc (genSeries ℤ (m + 1) 0) +
        MvPowerSeries.rename Fin.castSucc (evenSeries (genSeries ℤ (m + 1) 0)) *
          MvPowerSeries.X (Fin.last (m + 1)) * revSeries (genSeries ℤ (m + 2) 0) := by
  classical
  ext d
  have h0_eq : (0 : Fin (m + 2)) = ⟨0, Nat.succ_pos (m + 1)⟩ := rfl
  have h0_eq' : (0 : Fin (m + 1)) = ⟨0, Nat.succ_pos m⟩ := rfl
  rw [coeff_genSeries, map_add, coeff_rename_castSucc, mul_assoc, MvPowerSeries.coeff_mul]
  conv_lhs => rw [h0_eq, ← pathCount_eq_pathCountFrom_zero (Nat.succ_pos (m + 1))]
  change ((pathCount (natVecToFinsupp d) : ℕ) : ℤ) = _
  rw [pathCount_split_last m d, Nat.cast_add, Nat.cast_sum]
  congr 1
  · split_ifs with hlast
    · rw [coeff_genSeries, h0_eq', ← pathCount_eq_pathCountFrom_zero (Nat.succ_pos m)]
      congr 2
    · simp
  · let S := (Finset.antidiagonal d).filter
        (fun p ↦ p.1 (Fin.last (m + 1)) = 0 ∧
          Even (∑ k : Fin (m + 1), p.1 (Fin.castSucc k)) ∧
          1 ≤ p.2 (Fin.last (m + 1)))
    have hsum_anti :
        (∑ p ∈ Finset.antidiagonal d,
            MvPowerSeries.coeff p.1
                (MvPowerSeries.rename Fin.castSucc (evenSeries (genSeries ℤ (m + 1) 0))) *
              MvPowerSeries.coeff p.2
                (MvPowerSeries.X (Fin.last (m + 1)) * revSeries (genSeries ℤ (m + 2) 0))) =
          ∑ p ∈ S,
            MvPowerSeries.coeff p.1
                (MvPowerSeries.rename Fin.castSucc (evenSeries (genSeries ℤ (m + 1) 0))) *
              MvPowerSeries.coeff p.2
                (MvPowerSeries.X (Fin.last (m + 1)) * revSeries (genSeries ℤ (m + 2) 0)) := by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.antidiagonal d)
        (fun p ↦ p.1 (Fin.last (m + 1)) = 0 ∧
          Even (∑ k : Fin (m + 1), p.1 (Fin.castSucc k)) ∧
          1 ≤ p.2 (Fin.last (m + 1)))]
      have hzero :
          (∑ p ∈ (Finset.antidiagonal d).filter (fun p ↦ ¬ (p.1 (Fin.last (m + 1)) = 0 ∧
              Even (∑ k : Fin (m + 1), p.1 (Fin.castSucc k)) ∧
              1 ≤ p.2 (Fin.last (m + 1)))),
            MvPowerSeries.coeff p.1
                (MvPowerSeries.rename Fin.castSucc (evenSeries (genSeries ℤ (m + 1) 0))) *
              MvPowerSeries.coeff p.2
                (MvPowerSeries.X (Fin.last (m + 1)) * revSeries (genSeries ℤ (m + 2) 0))) = 0 := by
        refine Finset.sum_eq_zero fun p hp ↦ ?_
        rw [Finset.mem_filter] at hp
        by_cases h1 : p.1 (Fin.last (m + 1)) = 0
        · by_cases hev : Even (∑ k : Fin (m + 1), p.1 (Fin.castSucc k))
          · have h2 : ¬ 1 ≤ p.2 (Fin.last (m + 1)) := fun hle ↦ hp.2 ⟨h1, hev, hle⟩
            have h2_zero : p.2 (Fin.last (m + 1)) = 0 := by omega
            rw [MvPowerSeries.X_def, MvPowerSeries.coeff_monomial_mul, ite_eq_right, mul_zero]
            intro hle
            have hlast_le := hle (Fin.last (m + 1))
            simp [h2_zero] at hlast_le
          · rw [coeff_rename_castSucc, ite_eq_left h1, coeff_evenSeries]
            have hnot_even : ¬ Even (∑ k : Fin (m + 1),
                (Finsupp.equivFunOnFinite.symm fun k : Fin (m + 1) ↦ p.1 (Fin.castSucc k)) k) :=
              hev
            rw [ite_eq_right hnot_even, zero_mul]
        · rw [coeff_rename_castSucc, ite_eq_right h1, zero_mul]
      rw [hzero, add_zero]
    rw [hsum_anti]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hp_mem := Finset.mem_filter.mp hp
    rw [coeff_rename_castSucc, ite_eq_left hp_mem.2.1, coeff_evenSeries]
    have hev : Even (∑ k : Fin (m + 1),
        (Finsupp.equivFunOnFinite.symm fun k : Fin (m + 1) ↦ p.1 (Fin.castSucc k)) k) :=
      hp_mem.2.2.1
    rw [ite_eq_left hev, coeff_genSeries, h0_eq',
      ← pathCount_eq_pathCountFrom_zero (Nat.succ_pos m)]
    have h1_arg : (fun k : Fin (m + 1) ↦
        (((Finsupp.equivFunOnFinite.symm fun k : Fin (m + 1) ↦ p.1 (Fin.castSucc k)) k : ℕ) : ℤ)) =
        fun k : Fin (m + 1) ↦ (p.1 (Fin.castSucc k) : ℤ) := rfl
    rw [h1_arg]
    have hle : Finsupp.single (Fin.last (m + 1)) 1 ≤ p.2 := by
      intro k
      by_cases hk : k = Fin.last (m + 1)
      · subst hk; simp [hp_mem.2.2.2]
      · simp [hk]
    rw [MvPowerSeries.X_def, MvPowerSeries.coeff_monomial_mul, ite_eq_left hle, one_mul,
      coeff_revSeries, coeff_genSeries, h0_eq,
      ← pathCount_eq_pathCountFrom_zero (Nat.succ_pos (m + 1))]
    rw [Nat.cast_mul]
    congr 3
    ext k
    simp only [revVec_apply]
    exact congr_arg Nat.cast
      (Finsupp.mapDomain_equiv_apply (f := Fin.revPerm)
        (p.2 - Finsupp.single (Fin.last (m + 1)) (1 : ℕ)) k).symm

private lemma coe_mvPolynomial_rename_castLE {n : ℕ} (hn : 2 ≤ n)
    (p : MvPolynomial (Fin (n - 1)) ℤ) :
    ((MvPolynomial.rename (Fin.castLE (by omega : n - 1 ≤ n)) p : MvPolynomial (Fin n) ℤ) :
        MvPowerSeries (Fin n) ℤ) =
      MvPowerSeries.rename (Fin.castLE (by omega : n - 1 ≤ n))
        ((p : MvPolynomial (Fin (n - 1)) ℤ) : MvPowerSeries (Fin (n - 1)) ℤ) := by
  let f : Fin (n - 1) → Fin n := Fin.castLE (by omega : n - 1 ≤ n)
  let lhs : MvPolynomial (Fin (n - 1)) ℤ →+* MvPowerSeries (Fin n) ℤ :=
    MvPolynomial.coeToMvPowerSeries.ringHom.comp (MvPolynomial.rename f).toRingHom
  let rhs : MvPolynomial (Fin (n - 1)) ℤ →+* MvPowerSeries (Fin n) ℤ :=
    (MvPowerSeries.rename f).toRingHom.comp MvPolynomial.coeToMvPowerSeries.ringHom
  change lhs p = rhs p
  have hhom : lhs = rhs := by
    refine MvPolynomial.ringHom_ext (fun c ↦ ?_) (fun i ↦ ?_)
    · simp [lhs, rhs]
    · simp [lhs, rhs]
  exact DFunLike.congr_fun hhom p

/-- Recursive clearing-denominators identity over `ℤ` for `D^n_1` (`n ≥ 2`):
`de(D^{n-1}_1) · D^n_1 = nu(D^{n-1}_1) + t_n (D^n_1)'` in `ℤ⟦t_1, ..., t_n⟧`. -/
theorem genSeries_mul_dePoly_pred_int {n : ℕ} (hn : 2 ≤ n) :
    ((MvPolynomial.rename (Fin.castLE (by omega : n - 1 ≤ n)) (dePoly (n - 1)) :
        MvPolynomial (Fin n) ℤ) : MvPowerSeries (Fin n) ℤ) *
      genSeries ℤ n ⟨0, by omega⟩ =
      ((MvPolynomial.rename (Fin.castLE (by omega : n - 1 ≤ n)) (nuPoly (n - 1)) :
          MvPolynomial (Fin n) ℤ) : MvPowerSeries (Fin n) ℤ) +
        MvPowerSeries.X ⟨n - 1, by omega⟩ * revSeries (genSeries ℤ n ⟨0, by omega⟩) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have h0 : (⟨0, by omega⟩ : Fin (m + 2)) = 0 := rfl
  have hlast : (⟨m + 2 - 1, by omega⟩ : Fin (m + 2)) = Fin.last (m + 1) := by
    ext; simp
  rw [coe_mvPolynomial_rename_castLE hn, coe_mvPolynomial_rename_castLE hn, h0, hlast]
  have hde_cast :
      MvPowerSeries.rename (Fin.castLE (by omega : m + 2 - 1 ≤ m + 2))
        ((dePoly (m + 2 - 1) : MvPolynomial (Fin (m + 2 - 1)) ℤ) :
          MvPowerSeries (Fin (m + 2 - 1)) ℤ) =
      MvPowerSeries.rename Fin.castSucc
        ((dePoly (m + 1) : MvPolynomial (Fin (m + 1)) ℤ) : MvPowerSeries (Fin (m + 1)) ℤ) := rfl
  have hnu_cast :
      MvPowerSeries.rename (Fin.castLE (by omega : m + 2 - 1 ≤ m + 2))
        ((nuPoly (m + 2 - 1) : MvPolynomial (Fin (m + 2 - 1)) ℤ) :
          MvPowerSeries (Fin (m + 2 - 1)) ℤ) =
      MvPowerSeries.rename Fin.castSucc
        ((nuPoly (m + 1) : MvPolynomial (Fin (m + 1)) ℤ) : MvPowerSeries (Fin (m + 1)) ℤ) := rfl
  rw [hde_cast, hnu_cast]
  conv_lhs => rw [genSeries_succ_succ_eq m]
  rw [mul_add]
  have h1 :
      MvPowerSeries.rename Fin.castSucc
          ((dePoly (m + 1) : MvPolynomial (Fin (m + 1)) ℤ) : MvPowerSeries (Fin (m + 1)) ℤ) *
        MvPowerSeries.rename Fin.castSucc (genSeries ℤ (m + 1) 0) =
      MvPowerSeries.rename Fin.castSucc
        ((nuPoly (m + 1) : MvPolynomial (Fin (m + 1)) ℤ) : MvPowerSeries (Fin (m + 1)) ℤ) := by
    rw [← map_mul]
    exact congr_arg (MvPowerSeries.rename Fin.castSucc)
      (dePoly_mul_genSeries (n := m + 1) (Nat.succ_pos m))
  have h2 :
      MvPowerSeries.rename Fin.castSucc
          ((dePoly (m + 1) : MvPolynomial (Fin (m + 1)) ℤ) : MvPowerSeries (Fin (m + 1)) ℤ) *
        (MvPowerSeries.rename Fin.castSucc (evenSeries (genSeries ℤ (m + 1) 0)) *
          MvPowerSeries.X (Fin.last (m + 1)) * revSeries (genSeries ℤ (m + 2) 0)) =
      MvPowerSeries.X (Fin.last (m + 1)) * revSeries (genSeries ℤ (m + 2) 0) := by
    have hev_eq :
        MvPowerSeries.rename Fin.castSucc
            (evenSeries (genSeries ℤ (m + 1) 0) *
              ((dePoly (m + 1) : MvPolynomial (Fin (m + 1)) ℤ) :
                MvPowerSeries (Fin (m + 1)) ℤ)) = 1 := by
      rw [← map_one (MvPowerSeries.rename Fin.castSucc)]
      exact congr_arg (MvPowerSeries.rename Fin.castSucc)
        (evenSeries_genSeries_mul_dePoly (n := m + 1) (Nat.succ_pos m))
    calc
      _ = (MvPowerSeries.rename Fin.castSucc
            (evenSeries (genSeries ℤ (m + 1) 0) *
              ((dePoly (m + 1) : MvPolynomial (Fin (m + 1)) ℤ) :
                MvPowerSeries (Fin (m + 1)) ℤ))) *
          (MvPowerSeries.X (Fin.last (m + 1)) * revSeries (genSeries ℤ (m + 2) 0)) := by
            rw [map_mul]; ring
      _ = MvPowerSeries.X (Fin.last (m + 1)) * revSeries (genSeries ℤ (m + 2) 0) := by
            rw [hev_eq, one_mul]
  rw [h1, h2]

private lemma coe_mvPolynomial_map_int (R : Type*) [CommRing R] {σ : Type*}
    (p : MvPolynomial σ ℤ) :
    ((MvPolynomial.map (Int.castRingHom R) p : MvPolynomial σ R) : MvPowerSeries σ R) =
      MvPowerSeries.map (Int.castRingHom R) ((p : MvPolynomial σ ℤ) : MvPowerSeries σ ℤ) := by
  ext d
  rw [MvPolynomial.coeff_coe, MvPowerSeries.coeff_map, MvPolynomial.coeff_coe,
    MvPolynomial.coeff_map, eq_intCast]

private lemma map_revSeries_int (R : Type*) [CommRing R] {n : ℕ}
    (F : MvPowerSeries (Fin n) ℤ) :
    MvPowerSeries.map (Int.castRingHom R) (revSeries F) =
      revSeries (MvPowerSeries.map (Int.castRingHom R) F) := by
  ext d
  simp [coeff_revSeries]

/-- Recursive clearing-denominators identity over any commutative ring `R` for `D^n_1` (`n ≥ 2`):
`de(D^{n-1}_1) · D^n_1 = nu(D^{n-1}_1) + t_n (D^n_1)'` in `R⟦t_1, ..., t_n⟧`. -/
theorem genSeries_mul_dePoly_pred (R : Type*) [CommRing R] {n : ℕ} (hn : 2 ≤ n) :
    ((MvPolynomial.map (Int.castRingHom R)
        (MvPolynomial.rename (Fin.castLE (by omega : n - 1 ≤ n)) (dePoly (n - 1))) :
          MvPolynomial (Fin n) R) : MvPowerSeries (Fin n) R) *
      genSeries R n ⟨0, by omega⟩ =
      ((MvPolynomial.map (Int.castRingHom R)
          (MvPolynomial.rename (Fin.castLE (by omega : n - 1 ≤ n)) (nuPoly (n - 1))) :
            MvPolynomial (Fin n) R) : MvPowerSeries (Fin n) R) +
        MvPowerSeries.X ⟨n - 1, by omega⟩ * revSeries (genSeries R n ⟨0, by omega⟩) := by
  have h := congr_arg (MvPowerSeries.map (Int.castRingHom R)) (genSeries_mul_dePoly_pred_int hn)
  simp only [map_mul, map_add, MvPowerSeries.map_X, map_genSeries, map_revSeries_int,
    ← coe_mvPolynomial_map_int] at h
  exact h

private lemma isUnit_coe_dePoly_pred (R : Type*) [CommRing R] {n : ℕ} (hn : 2 ≤ n) :
    IsUnit ((MvPolynomial.map (Int.castRingHom R)
      (MvPolynomial.rename (Fin.castLE (by omega : n - 1 ≤ n)) (dePoly (n - 1))) :
        MvPolynomial (Fin n) R) : MvPowerSeries (Fin n) R) := by
  rw [MvPowerSeries.isUnit_iff_constantCoeff]
  have hc : MvPowerSeries.constantCoeff
      ((MvPolynomial.map (Int.castRingHom R)
        (MvPolynomial.rename (Fin.castLE (by omega : n - 1 ≤ n)) (dePoly (n - 1))) :
          MvPolynomial (Fin n) R) : MvPowerSeries (Fin n) R) = 1 := by
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff, MvPolynomial.coeff_coe,
      ← MvPolynomial.constantCoeff_eq, MvPolynomial.constantCoeff_map,
      MvPolynomial.constantCoeff_rename, constantCoeff_dePoly, map_one]
  rw [hc]
  exact isUnit_one

/-- Power-series unit-inverse form of Theorem 3.6 over any commutative ring `R` (`n ≥ 2`). -/
theorem genSeries_eq_mul_inv_pred (R : Type*) [CommRing R] {n : ℕ} (hn : 2 ≤ n) :
    genSeries R n ⟨0, by omega⟩ =
      (((MvPolynomial.map (Int.castRingHom R)
          (MvPolynomial.rename (Fin.castLE (by omega : n - 1 ≤ n)) (nuPoly (n - 1))) :
            MvPolynomial (Fin n) R) : MvPowerSeries (Fin n) R) +
        MvPowerSeries.X ⟨n - 1, by omega⟩ * revSeries (genSeries R n ⟨0, by omega⟩)) *
      Ring.inverse ((MvPolynomial.map (Int.castRingHom R)
        (MvPolynomial.rename (Fin.castLE (by omega : n - 1 ≤ n)) (dePoly (n - 1))) :
          MvPolynomial (Fin n) R) : MvPowerSeries (Fin n) R) := by
  obtain ⟨u, hu⟩ := isUnit_coe_dePoly_pred R hn
  have h1 := genSeries_mul_dePoly_pred R hn
  rw [← hu] at h1
  rw [← h1, ← hu, Ring.inverse_unit, mul_comm (u : MvPowerSeries (Fin n) R) _,
    mul_assoc, Units.mul_inv, mul_one]

/-- Fraction-field recursive formula of Theorem 3.6 (`n ≥ 2`):
`D^n_1 = (nu(D^{n-1}_1) + t_n (D^n_1)') / de(D^{n-1}_1)` in `Frac(R⟦t_1, ..., t_n⟧)`. -/
theorem genSeries_eq_div_pred (R : Type*) [CommRing R] [IsDomain R] {n : ℕ} (hn : 2 ≤ n) :
    algebraMap (MvPowerSeries (Fin n) R) (FractionRing (MvPowerSeries (Fin n) R))
        (genSeries R n ⟨0, by omega⟩) =
      (algebraMap (MvPowerSeries (Fin n) R) (FractionRing (MvPowerSeries (Fin n) R))
          ((MvPolynomial.map (Int.castRingHom R)
            (MvPolynomial.rename (Fin.castLE (by omega : n - 1 ≤ n)) (nuPoly (n - 1))) :
              MvPolynomial (Fin n) R) : MvPowerSeries (Fin n) R) +
        algebraMap (MvPowerSeries (Fin n) R) (FractionRing (MvPowerSeries (Fin n) R))
          (MvPowerSeries.X ⟨n - 1, by omega⟩ * revSeries (genSeries R n ⟨0, by omega⟩))) /
      algebraMap (MvPowerSeries (Fin n) R) (FractionRing (MvPowerSeries (Fin n) R))
        ((MvPolynomial.map (Int.castRingHom R)
          (MvPolynomial.rename (Fin.castLE (by omega : n - 1 ≤ n)) (dePoly (n - 1))) :
            MvPolynomial (Fin n) R) : MvPowerSeries (Fin n) R) := by
  have hu := isUnit_coe_dePoly_pred R hn
  have hne : algebraMap (MvPowerSeries (Fin n) R) (FractionRing (MvPowerSeries (Fin n) R))
      ((MvPolynomial.map (Int.castRingHom R)
        (MvPolynomial.rename (Fin.castLE (by omega : n - 1 ≤ n)) (dePoly (n - 1))) :
          MvPolynomial (Fin n) R) : MvPowerSeries (Fin n) R) ≠ 0 :=
    (hu.map (algebraMap _ _)).ne_zero
  rw [eq_div_iff hne, mul_comm, ← map_mul, ← map_add, genSeries_mul_dePoly_pred R hn]

/-! ### Example 3.7: Explicit `3`-Plate Rational Generating Function `D^3_1` -/

private lemma add_X_zero_mul_isUnit (R : Type*) [CommRing R] {n : ℕ} (hn : 0 < n)
    (F : MvPowerSeries (Fin n) R) :
    IsUnit (1 + MvPowerSeries.X ⟨0, hn⟩ * F) := by
  rw [MvPowerSeries.isUnit_iff_constantCoeff, map_add, map_one, map_mul,
    MvPowerSeries.constantCoeff_X, zero_mul, add_zero]
  exact isUnit_one

private lemma coe_mvPolynomial_inj {σ R : Type*} [CommSemiring R] {p q : MvPolynomial σ R}
    (h : ((p : MvPolynomial σ R) : MvPowerSeries σ R) =
      ((q : MvPolynomial σ R) : MvPowerSeries σ R)) : p = q := by
  ext d
  simpa using congr_arg (MvPowerSeries.coeff d) h

/-- Explicit reduced numerator polynomial `nu(D^2_1) = 1 + t_2` for `2` glass plates. -/
theorem nuPoly_two : nuPoly 2 = 1 + MvPolynomial.X 1 := by
  have hsucc : dePoly 2 = 1 - MvPolynomial.X 0 * (nuPoly 2 - 1) := by
    have h := dePoly_succ_eq (m := 1) le_rfl
    rw [dePoly_one, map_one] at h
    exact h
  have hmul1 : ((dePoly 2 : MvPolynomial (Fin 2) ℤ) : MvPowerSeries (Fin 2) ℤ) *
      genSeries ℤ 2 0 = ((nuPoly 2 : MvPolynomial (Fin 2) ℤ) : MvPowerSeries (Fin 2) ℤ) :=
    dePoly_mul_genSeries (n := 2) (by decide)
  rw [hsucc] at hmul1
  simp only [← MvPolynomial.coeToMvPowerSeries.ringHom_apply, map_sub, map_mul, map_one] at hmul1
  simp only [MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.coe_X] at hmul1
  have hmul2 := one_sub_mul_genSeries_two ℤ
  have hdiff :
      (((nuPoly 2 - (1 + MvPolynomial.X 1) : MvPolynomial (Fin 2) ℤ) : MvPowerSeries (Fin 2) ℤ)) *
        (1 + MvPowerSeries.X 0 * genSeries ℤ 2 0) = 0 := by
    have hcoe :
        (((nuPoly 2 - (1 + MvPolynomial.X 1) : MvPolynomial (Fin 2) ℤ) : MvPowerSeries (Fin 2) ℤ)) =
          ((nuPoly 2 : MvPolynomial (Fin 2) ℤ) : MvPowerSeries (Fin 2) ℤ) -
            (1 + MvPowerSeries.X 1) := by
      simp only [← MvPolynomial.coeToMvPowerSeries.ringHom_apply, map_sub, map_add, map_one]
      simp [MvPolynomial.coeToMvPowerSeries.ringHom_apply]
    rw [hcoe]
    linear_combination hmul2 - hmul1
  have hu := add_X_zero_mul_isUnit ℤ (by decide : 0 < 2) (genSeries ℤ 2 0)
  have hzero : ((nuPoly 2 - (1 + MvPolynomial.X 1) : MvPolynomial (Fin 2) ℤ) :
      MvPowerSeries (Fin 2) ℤ) = 0 := hu.mul_left_eq_zero.mp hdiff
  exact sub_eq_zero.mp (coe_mvPolynomial_inj (by simpa using hzero))

/-- Explicit reduced denominator polynomial `de(D^2_1) = 1 - t_1 t_2` for `2` glass plates. -/
theorem dePoly_two : dePoly 2 = 1 - MvPolynomial.X 0 * MvPolynomial.X 1 := by
  have hsucc : dePoly 2 = 1 - MvPolynomial.X 0 * (nuPoly 2 - 1) := by
    have h := dePoly_succ_eq (m := 1) le_rfl
    rw [dePoly_one, map_one] at h
    exact h
  rw [hsucc, nuPoly_two]
  ring

/-- First recursive relation for `3` glass plates (`\eqref{D^3_1}`):
`(1 - t_1 t_2) D^3_1 = 1 + t_2 + t_3 (D^3_1)'`. -/
theorem genSeries_three_step (R : Type*) [CommRing R] :
    (1 - MvPowerSeries.X 0 * MvPowerSeries.X 1) * genSeries R 3 0 =
      1 + MvPowerSeries.X 1 + MvPowerSeries.X 2 * revSeries (genSeries R 3 0) := by
  have h := genSeries_mul_dePoly_pred R (n := 3) (by decide)
  have hde :
      ((MvPolynomial.map (Int.castRingHom R)
          (MvPolynomial.rename (Fin.castLE (by omega : 3 - 1 ≤ 3)) (dePoly (3 - 1))) :
            MvPolynomial (Fin 3) R) : MvPowerSeries (Fin 3) R) =
        1 - MvPowerSeries.X 0 * MvPowerSeries.X 1 := by
    have h1 : MvPolynomial.rename (Fin.castLE (by omega : 3 - 1 ≤ 3)) (dePoly (3 - 1)) =
        1 - MvPolynomial.X 0 * MvPolynomial.X 1 := by
      have : dePoly (3 - 1) = 1 - MvPolynomial.X 0 * MvPolynomial.X 1 := dePoly_two
      rw [this, map_sub, map_one, map_mul, MvPolynomial.rename_X, MvPolynomial.rename_X]
      rfl
    rw [h1]
    simp only [← MvPolynomial.coeToMvPowerSeries.ringHom_apply, map_sub, map_one, map_mul]
    simp [MvPolynomial.coeToMvPowerSeries.ringHom_apply]
  have hnu :
      ((MvPolynomial.map (Int.castRingHom R)
          (MvPolynomial.rename (Fin.castLE (by omega : 3 - 1 ≤ 3)) (nuPoly (3 - 1))) :
            MvPolynomial (Fin 3) R) : MvPowerSeries (Fin 3) R) =
        1 + MvPowerSeries.X 1 := by
    have h1 : MvPolynomial.rename (Fin.castLE (by omega : 3 - 1 ≤ 3)) (nuPoly (3 - 1)) =
        1 + MvPolynomial.X 1 := by
      have : nuPoly (3 - 1) = 1 + MvPolynomial.X 1 := nuPoly_two
      rw [this, map_add, map_one, MvPolynomial.rename_X]
      rfl
    rw [h1]
    simp only [← MvPolynomial.coeToMvPowerSeries.ringHom_apply, map_add, map_one]
    simp [MvPolynomial.coeToMvPowerSeries.ringHom_apply]
  rw [hde, hnu] at h
  exact h

/-- Reversed recursive relation for `3` glass plates (`\eqref{D^3_1'}`):
`(1 - t_3 t_2) (D^3_1)' = 1 + t_2 + t_1 D^3_1`. -/
theorem revSeries_genSeries_three_step (R : Type*) [CommRing R] :
    (1 - MvPowerSeries.X 2 * MvPowerSeries.X 1) * revSeries (genSeries R 3 0) =
      1 + MvPowerSeries.X 1 + MvPowerSeries.X 0 * genSeries R 3 0 := by
  have h := congr_arg revSeries (genSeries_three_step R)
  rw [revSeries_mul, revSeries_sub, revSeries_one, revSeries_mul, revSeries_X, revSeries_X,
    revSeries_add, revSeries_add, revSeries_one, revSeries_X, revSeries_mul, revSeries_X,
    revSeries_revSeries] at h
  have hr0 : Fin.rev (0 : Fin 3) = (2 : Fin 3) := by decide
  have hr1 : Fin.rev (1 : Fin 3) = (1 : Fin 3) := by decide
  have hr2 : Fin.rev (2 : Fin 3) = (0 : Fin 3) := by decide
  rwa [hr0, hr1, hr2] at h

/-- Ring-cleared `3`-plate generating function identity:
`(1 - t_1 t_2 - t_2 t_3 - t_3 t_1 + t_1 t_2^2 t_3) D^3_1 = 1 + t_2 + t_3 - t_2^2 t_3`. -/
theorem dePoly_three_mul_genSeries (R : Type*) [CommRing R] :
    (1 - MvPowerSeries.X 0 * MvPowerSeries.X 1 - MvPowerSeries.X 1 * MvPowerSeries.X 2 -
        MvPowerSeries.X 2 * MvPowerSeries.X 0 +
        MvPowerSeries.X 0 * MvPowerSeries.X 1 ^ 2 * MvPowerSeries.X 2) *
      genSeries R 3 0 =
      1 + MvPowerSeries.X 1 + MvPowerSeries.X 2 - MvPowerSeries.X 1 ^ 2 * MvPowerSeries.X 2 := by
  have h1 := genSeries_three_step R
  have h2 := revSeries_genSeries_three_step R
  linear_combination (1 - MvPowerSeries.X 2 * MvPowerSeries.X 1) * h1 + MvPowerSeries.X 2 * h2

/-- Explicit reduced numerator polynomial `nu(D^3_1) = 1 + t_2 + t_3 - t_2^2 t_3` for `3` plates. -/
theorem nuPoly_three :
    nuPoly 3 =
      1 + MvPolynomial.X 1 + MvPolynomial.X 2 - MvPolynomial.X 1 ^ 2 * MvPolynomial.X 2 := by
  have hsucc : dePoly 3 = 1 - MvPolynomial.X 1 * MvPolynomial.X 2 -
      MvPolynomial.X 0 * (nuPoly 3 - 1) := by
    have h := dePoly_succ_eq (m := 2) (by decide)
    rw [dePoly_two, map_sub, map_one, map_mul, MvPolynomial.rename_X, MvPolynomial.rename_X] at h
    exact h
  have hmul1 : ((dePoly 3 : MvPolynomial (Fin 3) ℤ) : MvPowerSeries (Fin 3) ℤ) *
      genSeries ℤ 3 0 = ((nuPoly 3 : MvPolynomial (Fin 3) ℤ) : MvPowerSeries (Fin 3) ℤ) :=
    dePoly_mul_genSeries (n := 3) (by decide)
  rw [hsucc] at hmul1
  simp only [← MvPolynomial.coeToMvPowerSeries.ringHom_apply, map_sub, map_mul, map_one] at hmul1
  simp only [MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.coe_X] at hmul1
  have hmul2 := dePoly_three_mul_genSeries ℤ
  let target : MvPolynomial (Fin 3) ℤ :=
    1 + MvPolynomial.X 1 + MvPolynomial.X 2 - MvPolynomial.X 1 ^ 2 * MvPolynomial.X 2
  have hdiff :
      (((nuPoly 3 - target : MvPolynomial (Fin 3) ℤ) : MvPowerSeries (Fin 3) ℤ)) *
        (1 + MvPowerSeries.X 0 * genSeries ℤ 3 0) = 0 := by
    have hcoe :
        (((nuPoly 3 - target : MvPolynomial (Fin 3) ℤ) : MvPowerSeries (Fin 3) ℤ)) =
          ((nuPoly 3 : MvPolynomial (Fin 3) ℤ) : MvPowerSeries (Fin 3) ℤ) -
            (1 + MvPowerSeries.X 1 + MvPowerSeries.X 2 -
              MvPowerSeries.X 1 ^ 2 * MvPowerSeries.X 2) := by
      simp only [target, ← MvPolynomial.coeToMvPowerSeries.ringHom_apply, map_sub, map_add,
        map_one, map_mul, map_pow]
      simp [MvPolynomial.coeToMvPowerSeries.ringHom_apply]
    rw [hcoe]
    linear_combination hmul2 - hmul1
  have hu := add_X_zero_mul_isUnit ℤ (by decide : 0 < 3) (genSeries ℤ 3 0)
  have hzero : ((nuPoly 3 - target : MvPolynomial (Fin 3) ℤ) : MvPowerSeries (Fin 3) ℤ) = 0 :=
    hu.mul_left_eq_zero.mp hdiff
  exact sub_eq_zero.mp (coe_mvPolynomial_inj (by simpa using hzero))

/-- Explicit reduced denominator polynomial
`de(D^3_1) = 1 - t_1 t_2 - t_2 t_3 - t_3 t_1 + t_1 t_2^2 t_3` for `3` glass plates. -/
theorem dePoly_three :
    dePoly 3 = 1 - MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.X 1 * MvPolynomial.X 2 -
      MvPolynomial.X 2 * MvPolynomial.X 0 +
      MvPolynomial.X 0 * MvPolynomial.X 1 ^ 2 * MvPolynomial.X 2 := by
  have hsucc : dePoly 3 = 1 - MvPolynomial.X 1 * MvPolynomial.X 2 -
      MvPolynomial.X 0 * (nuPoly 3 - 1) := by
    have h := dePoly_succ_eq (m := 2) (by decide)
    rw [dePoly_two, map_sub, map_one, map_mul, MvPolynomial.rename_X, MvPolynomial.rename_X] at h
    exact h
  rw [hsucc, nuPoly_three]
  ring

/-- Explicit rational generating function for `3` glass plates (Example 3.7):
`D^3_1 = (1 + t_2 + t_3 - t_2^2 t_3) / (1 - t_1 t_2 - t_2 t_3 - t_3 t_1 + t_1 t_2^2 t_3)`. -/
theorem genSeries_three_eq_div (R : Type*) [CommRing R] [IsDomain R] :
    algebraMap (MvPowerSeries (Fin 3) R) (FractionRing (MvPowerSeries (Fin 3) R))
        (genSeries R 3 0) =
      algebraMap (MvPowerSeries (Fin 3) R) (FractionRing (MvPowerSeries (Fin 3) R))
          (1 + MvPowerSeries.X 1 + MvPowerSeries.X 2 -
            MvPowerSeries.X 1 ^ 2 * MvPowerSeries.X 2) /
        algebraMap (MvPowerSeries (Fin 3) R) (FractionRing (MvPowerSeries (Fin 3) R))
          (1 - MvPowerSeries.X 0 * MvPowerSeries.X 1 -
            MvPowerSeries.X 1 * MvPowerSeries.X 2 - MvPowerSeries.X 2 * MvPowerSeries.X 0 +
            MvPowerSeries.X 0 * MvPowerSeries.X 1 ^ 2 * MvPowerSeries.X 2) := by
  have hu : IsUnit (1 - MvPowerSeries.X 0 * MvPowerSeries.X 1 -
      MvPowerSeries.X 1 * MvPowerSeries.X 2 - MvPowerSeries.X 2 * MvPowerSeries.X 0 +
      MvPowerSeries.X 0 * MvPowerSeries.X 1 ^ 2 * MvPowerSeries.X 2 : MvPowerSeries (Fin 3) R) := by
    rw [MvPowerSeries.isUnit_iff_constantCoeff]
    have hc : MvPowerSeries.constantCoeff
        (1 - MvPowerSeries.X 0 * MvPowerSeries.X 1 - MvPowerSeries.X 1 * MvPowerSeries.X 2 -
          MvPowerSeries.X 2 * MvPowerSeries.X 0 +
          MvPowerSeries.X 0 * MvPowerSeries.X 1 ^ 2 * MvPowerSeries.X 2 :
            MvPowerSeries (Fin 3) R) = 1 := by
      simp
    rw [hc]
    exact isUnit_one
  have hne : algebraMap (MvPowerSeries (Fin 3) R) (FractionRing (MvPowerSeries (Fin 3) R))
      (1 - MvPowerSeries.X 0 * MvPowerSeries.X 1 - MvPowerSeries.X 1 * MvPowerSeries.X 2 -
        MvPowerSeries.X 2 * MvPowerSeries.X 0 +
        MvPowerSeries.X 0 * MvPowerSeries.X 1 ^ 2 * MvPowerSeries.X 2) ≠ 0 :=
    (hu.map (algebraMap _ _)).ne_zero
  rw [eq_div_iff hne, mul_comm, ← map_mul, dePoly_three_mul_genSeries R]


end Papers.arxiv_2106_06864
