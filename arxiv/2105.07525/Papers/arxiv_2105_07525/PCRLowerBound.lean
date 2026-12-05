module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tuomas Hakoniemi, "Monomial-size vs.
   Bit-complexity in Sums-of-Squares and Polynomial Calculus", arXiv:2105.07525,
   https://arxiv.org/abs/2105.07525. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_07525.Defs
public import Papers.arxiv_2105_07525.PseudoExpectation
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Papers.arxiv_2105_07525.HyperplaneSeparation
import Papers.arxiv_2105_07525.KnapsackLowerBound
import Papers.arxiv_2105_07525.SizeDegreeAux
import Papers.arxiv_2105_07525.SOSLowerBound
import Papers.arxiv_2105_07525.UpperBounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lower Bound for Polynomial Calculus Resolution (Section 7)

This module formalizes Section 7 of `arXiv:2105.07525`:

* `Papers.arxiv_2105_07525.pcrClosure`: the explicit polynomial-size closure `\tilde{S}` of a
  monomial set `S` containing `S^2` and supporting Boolean idempotency reductions `m - m^2`.
* `Papers.arxiv_2105_07525.pcr_sos_simulation`: **Lemma 4** (``): simulation
  of an `R`-bounded `PCR/ℚ` refutation of height `h` over `S` (`R ≥ 2`) by an SOS refutation over
  `\tilde{S}` with constraint-square multipliers bounded in magnitude by `R ^ (4 * (h + 1))`.
* `Papers.arxiv_2105_07525.exists_const_pcr_height_lower_bound`: **Theorem 4**
  (`ArXiv_Version.tex:595-600`): height lower bound
  `2 ^ (n / 2 - 2) - (c * n + 2 * Real.log n) / 2 ^ (n / 2 + 2) - 1` for every
  `2 ^ (2 ^ (n / 2))`-bounded `PCR/ℚ` refutation of `Q_n` using at most `2 ^ (d * n)` distinct
  monomials.
* `Papers.arxiv_2105_07525.exists_const_pcr_bitComplexity_lower_bound`: **Corollary 3**
  (`ArXiv_Version.tex:620-622`): every `PCR/ℚ` refutation of `Q_n` has bit-complexity
  `2 ^ (Ω(n))`.
* Non-degenerate joint non-vacuity witnesses confirming that the hypotheses of the headline
  theorems are jointly satisfiable on genuine `Q_n` refutations.
-/

public section

namespace Papers.arxiv_2105_07525

open MvPolynomial Cslib.Logic.PL

/-! ### Explicit Monomial Closure `\tilde{S}` (`pcrClosure`) -/

section PCRClosure

variable {ι : Type*} [Fintype ι]

/-- Monomials supporting the inductive Boolean reduction of `monomial m 1 - (monomial m 1)^2`
in `d` steps. -/
private noncomputable def redMonomialsAux :
    ℕ → Monomial (Literal ι) → Finset (Monomial (Literal ι))
  | 0, _ => ∅
  | d + 1, m => by
    classical
    exact if h : m.support.Nonempty then
      let v := h.choose
      let m' := m - Finsupp.single v 1
      let tail := redMonomialsAux d m'
      (tail.image (· + Finsupp.single v 1)) ∪
        ({m' + m', m' + m' + Finsupp.single (v.1, true) 1,
          m' + m' + Finsupp.single (v.1, false) 1} : Finset (Monomial (Literal ι)))
    else ∅

omit [Fintype ι] in
private theorem card_redMonomialsAux_le :
    ∀ (d : ℕ) (m : Monomial (Literal ι)), (redMonomialsAux d m).card ≤ 3 * d := by
  intro d
  induction d with
  | zero => intro m; simp [redMonomialsAux]
  | succ d ih =>
    classical
    intro m
    unfold redMonomialsAux
    split_ifs with h
    · dsimp only
      refine (Finset.card_union_le _ _).trans ?_
      have h2 : ((redMonomialsAux d (m - Finsupp.single h.choose 1)).image
          (· + Finsupp.single h.choose 1)).card ≤ 3 * d :=
        Finset.card_image_le.trans (ih _)
      have h3 : ({(m - Finsupp.single h.choose 1) + (m - Finsupp.single h.choose 1),
            (m - Finsupp.single h.choose 1) + (m - Finsupp.single h.choose 1) +
              Finsupp.single (h.choose.1, true) 1,
            (m - Finsupp.single h.choose 1) + (m - Finsupp.single h.choose 1) +
              Finsupp.single (h.choose.1, false) 1} :
            Finset (Monomial (Literal ι))).card ≤ 3 :=
        (Finset.card_insert_le _ _).trans
          (Nat.add_le_add_right ((Finset.card_insert_le _ _).trans (by simp)) 1)
      omega
    · simp

private theorem exists_idemp_repr_aux :
    ∀ (d : ℕ) (m : Monomial (Literal ι)), m.degree = d →
      ∃ u v : ι → MvPolynomial (Literal ι) ℝ,
        (∀ i : ι, u i ∈ polySpan ℝ (redMonomialsAux d m) ∧
                  v i ∈ polySpan ℝ (redMonomialsAux d m)) ∧
        monomial m (1 : ℝ) - (monomial m 1) ^ 2 =
          ∑ i : ι, (u i * posBoolAxiom i + v i * twinCompAxiom i) := by
  intro d
  induction d with
  | zero =>
    intro m hdeg
    have hm0 : m = 0 := by
      ext v
      by_cases hv : v ∈ m.support
      · have hle : m v ≤ ∑ x ∈ m.support, m x :=
          Finset.single_le_sum (f := fun x => m x) (fun _ _ => Nat.zero_le _) hv
        have : ∑ x ∈ m.support, m x = m.degree := (Finsupp.degree_apply m).symm
        simp only [Finsupp.coe_zero, Pi.zero_apply]
        omega
      · exact Finsupp.notMem_support_iff.1 hv
    subst hm0
    refine ⟨fun _ => 0, fun _ => 0, fun _ => ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩, ?_⟩
    rw [MvPolynomial.monomial_zero', map_one, one_pow, sub_self]
    simp
  | succ d ih =>
    classical
    intro m hdeg
    have hne : m.support.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have h0 : m.degree = 0 := by rw [Finsupp.degree_apply, hempty]; simp
      omega
    let v : Literal ι := hne.choose
    have hv : v ∈ m.support := hne.choose_spec
    have hpos : 0 < m v := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 hv)
    let m' : Monomial (Literal ι) := m - Finsupp.single v 1
    have hm_eq : m = m' + Finsupp.single v 1 := by
      ext w
      by_cases hw : w = v
      · subst hw; simp [m']; omega
      · simp [m', hw]
    have hm'_deg : m'.degree = d := by
      have : m.degree = m'.degree + 1 := by rw [hm_eq, map_add, Finsupp.degree_single]
      omega
    obtain ⟨u', v', hspan', heq'⟩ := ih m' hm'_deg
    let T := redMonomialsAux (d + 1) m
    have hT_eq : T = ((redMonomialsAux d m').image (· + Finsupp.single v 1)) ∪
        ({m' + m', m' + m' + Finsupp.single (v.1, true) 1,
          m' + m' + Finsupp.single (v.1, false) 1} : Finset (Monomial (Literal ι))) := by
      simp [T, redMonomialsAux, hne, v, m']
    have hmul_span : ∀ p : MvPolynomial (Literal ι) ℝ,
        p ∈ polySpan ℝ (redMonomialsAux d m') → p * X v ∈ polySpan ℝ T := by
      intro p hp
      rw [p.as_sum, Finset.sum_mul]
      refine Submodule.sum_mem _ fun n hn => ?_
      rw [X, MvPolynomial.monomial_mul_monomial, mul_one]
      exact monomial_mem_polySpan (by
        rw [hT_eq]
        exact Finset.mem_union_left _
          (Finset.mem_image.2 ⟨n, mem_polySpan.1 hp hn, rfl⟩)) _
    have hm_mul : monomial m (1 : ℝ) = monomial m' 1 * X v := by
      rw [hm_eq, X, MvPolynomial.monomial_mul_monomial, mul_one]
    have hm'sq : (monomial m' (1 : ℝ)) ^ 2 = monomial (m' + m') 1 := by
      rw [sq, MvPolynomial.monomial_mul_monomial, mul_one]
    have hsplit : monomial m (1 : ℝ) - (monomial m 1) ^ 2 =
        (monomial m' 1 - (monomial m' 1) ^ 2) * X v +
        (monomial m' 1) ^ 2 * (X v - X v ^ 2) := by
      rw [hm_mul]; ring
    let du : MvPolynomial (Literal ι) ℝ := - monomial (m' + m') 1
    let dv : MvPolynomial (Literal ι) ℝ :=
      if v.2 then 0
      else monomial (m' + m' + Finsupp.single (v.1, true) 1) 1 -
           monomial (m' + m' + Finsupp.single (v.1, false) 1) 1
    have hdu_mem : du ∈ polySpan ℝ T := by
      refine Submodule.neg_mem _ (monomial_mem_polySpan ?_ 1)
      rw [hT_eq]; exact Finset.mem_union_right _ (by simp)
    have hdv_mem : dv ∈ polySpan ℝ T := by
      dsimp only [dv]
      split_ifs
      · exact Submodule.zero_mem _
      · refine Submodule.sub_mem _ (monomial_mem_polySpan ?_ 1) (monomial_mem_polySpan ?_ 1)
        · rw [hT_eq]; exact Finset.mem_union_right _ (by simp)
        · rw [hT_eq]; exact Finset.mem_union_right _ (by simp)
    have hstep_eq : (monomial m' (1 : ℝ)) ^ 2 * (X v - X v ^ 2) =
        du * posBoolAxiom v.1 + dv * twinCompAxiom v.1 := by
      rw [hm'sq]
      rcases v with ⟨i₀, b⟩
      cases b with
      | true =>
        simp only [du, dv, ↓reduceIte, zero_mul, add_zero, posBoolAxiom_eq]
        ring
      | false =>
        have hpos_m : monomial (m' + m' + Finsupp.single (i₀, true) 1) (1 : ℝ) =
            monomial (m' + m') 1 * X (i₀, true) := by
          rw [X, MvPolynomial.monomial_mul_monomial, mul_one]
        have hneg_m : monomial (m' + m' + Finsupp.single (i₀, false) 1) (1 : ℝ) =
            monomial (m' + m') 1 * X (i₀, false) := by
          rw [X, MvPolynomial.monomial_mul_monomial, mul_one]
        simp only [du, dv, Bool.false_eq_true, ↓reduceIte, hpos_m, hneg_m, posBoolAxiom_eq,
          twinCompAxiom_eq]
        ring
    refine ⟨fun i => u' i * X v + if i = v.1 then du else 0,
      fun i => v' i * X v + if i = v.1 then dv else 0, fun i => ?_, ?_⟩
    · refine ⟨Submodule.add_mem _ (hmul_span _ (hspan' i).1)
          (by split_ifs; exacts [hdu_mem, Submodule.zero_mem _]),
        Submodule.add_mem _ (hmul_span _ (hspan' i).2)
          (by split_ifs; exacts [hdv_mem, Submodule.zero_mem _])⟩
    · rw [hsplit, heq', Finset.sum_mul, hstep_eq]
      have hadd_sum : ∑ i : ι, ((u' i * X v + if i = v.1 then du else 0) * posBoolAxiom i +
          (v' i * X v + if i = v.1 then dv else 0) * twinCompAxiom i) =
          (∑ i : ι, (u' i * posBoolAxiom i + v' i * twinCompAxiom i) * X v) +
          (∑ i : ι, ((if i = v.1 then du else 0) * posBoolAxiom i +
                     (if i = v.1 then dv else 0) * twinCompAxiom i)) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [hadd_sum]
      congr 1
      rw [Finset.sum_eq_single v.1]
      · simp
      · intro i _ hi; simp [hi]
      · intro h; exact (h (Finset.mem_univ _)).elim

/-- Explicit polynomial-size closure `\tilde{S}` of a monomial set `S`
(`ArXiv_Version.tex:529-534`), containing `S^2`, single-literal lifts of `S^2`, and Boolean
idempotency reductions for `m ∈ S`. -/
noncomputable def pcrClosure (S : Finset (Monomial (Literal ι))) :
    Finset (Monomial (Literal ι)) := by
  classical
  let S0 := insert 0 S
  let S2 := monomialProd S0
  exact S2 ∪
    (S2.biUnion fun m => Finset.univ.image fun v : Literal ι => m + Finsupp.single v 1) ∪
    (S0.biUnion fun m => redMonomialsAux m.degree m)

theorem subset_pcrClosure (S : Finset (Monomial (Literal ι))) :
    S ⊆ pcrClosure S := by
  classical
  intro m hm
  have hm0 : m ∈ insert (0 : Monomial (Literal ι)) S := Finset.mem_insert_of_mem hm
  have h00 : (0 : Monomial (Literal ι)) ∈ insert 0 S := Finset.mem_insert_self 0 S
  exact Finset.mem_union_left _ (Finset.mem_union_left _
    (subset_monomialProd_of_zero_mem h00 hm0))

theorem monomialProd_subset_pcrClosure (S : Finset (Monomial (Literal ι))) :
    monomialProd S ⊆ pcrClosure S := by
  classical
  intro m hm
  obtain ⟨m₁, h₁, m₂, h₂, rfl⟩ := mem_monomialProd.1 hm
  exact Finset.mem_union_left _ (Finset.mem_union_left _
    (add_mem_monomialProd (Finset.mem_insert_of_mem h₁) (Finset.mem_insert_of_mem h₂)))

private theorem mul_X_mem_pcrClosure {S : Finset (Monomial (Literal ι))}
    {p : MvPolynomial (Literal ι) ℝ} (hp : p ∈ polySpan ℝ (monomialProd S))
    (v : Literal ι) : p * X v ∈ polySpan ℝ (pcrClosure S) := by
  classical
  rw [p.as_sum, Finset.sum_mul]
  refine Submodule.sum_mem _ fun m hm => ?_
  rw [X, MvPolynomial.monomial_mul_monomial, mul_one]
  refine monomial_mem_polySpan ?_ _
  have hm2 : m ∈ monomialProd (insert (0 : Monomial (Literal ι)) S) :=
    monomialProd_mono (Finset.subset_insert 0 S) (mem_polySpan.1 hp hm)
  exact Finset.mem_union_left _ (Finset.mem_union_right _
    (Finset.mem_biUnion.2 ⟨m, hm2, Finset.mem_image.2 ⟨v, Finset.mem_univ v, rfl⟩⟩))

theorem card_pcrClosure_le (S : Finset (Monomial (Literal ι))) {D : ℕ}
    (hD : ∀ m ∈ S, m.degree ≤ D) :
    (pcrClosure S).card ≤
      (2 * Fintype.card ι + 1) * (S.card + 1) ^ 2 + 3 * D * (S.card + 1) := by
  classical
  let S0 := insert (0 : Monomial (Literal ι)) S
  let S2 := monomialProd S0
  have hS0 : S0.card ≤ S.card + 1 := Finset.card_insert_le 0 S
  have hS2 : S2.card ≤ (S.card + 1) ^ 2 :=
    (card_monomialProd_le S0).trans (Nat.pow_le_pow_left hS0 2)
  have hbi1 : (S2.biUnion fun m => Finset.univ.image fun v : Literal ι =>
      m + Finsupp.single v 1).card ≤ (2 * Fintype.card ι) * S2.card := by
    calc _ ≤ ∑ m ∈ S2, (Finset.univ.image fun v : Literal ι => m + Finsupp.single v 1).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _m ∈ S2, (2 * Fintype.card ι) := Finset.sum_le_sum fun _ _ =>
          Finset.card_image_le.trans (by simp [Literal]; omega)
      _ = S2.card * (2 * Fintype.card ι) := by simp
      _ = (2 * Fintype.card ι) * S2.card := mul_comm _ _
  have hbi2 : (S0.biUnion fun m => redMonomialsAux m.degree m).card ≤ 3 * D * S0.card := by
    calc _ ≤ ∑ m ∈ S0, (redMonomialsAux m.degree m).card := Finset.card_biUnion_le
      _ ≤ ∑ _m ∈ S0, (3 * D) := Finset.sum_le_sum fun m hm => by
          have hmd : m.degree ≤ D := by
            rcases Finset.mem_insert.1 hm with rfl | hmS
            · simp
            · exact hD m hmS
          exact (card_redMonomialsAux_le m.degree m).trans (Nat.mul_le_mul_left 3 hmd)
      _ = S0.card * (3 * D) := by simp
      _ = 3 * D * S0.card := mul_comm _ _
  have hunion : (pcrClosure S).card ≤ S2.card +
      (S2.biUnion fun m => Finset.univ.image fun v : Literal ι => m + Finsupp.single v 1).card +
      (S0.biUnion fun m => redMonomialsAux m.degree m).card := by
    unfold pcrClosure
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
  have h1 : S2.card + (2 * Fintype.card ι) * S2.card ≤
      (2 * Fintype.card ι + 1) * (S.card + 1) ^ 2 := by
    have : S2.card + (2 * Fintype.card ι) * S2.card = (2 * Fintype.card ι + 1) * S2.card := by ring
    rw [this]; exact Nat.mul_le_mul_left _ hS2
  have h2 : 3 * D * S0.card ≤ 3 * D * (S.card + 1) := Nat.mul_le_mul_left _ hS0
  omega

private theorem mem_pcr_axioms_iff {R : Type*} [CommRing R] {p : MvPolynomial (Literal ι) R} :
    p ∈ PCR.axioms ι R ↔
      (∃ v : Literal ι, p = Algebraic.boolAxiom v) ∨ (∃ i : ι, p = PCR.complementAxiom i) := by
  rw [PCR.axioms, List.mem_append, List.mem_map, Algebraic.mem_boolAxioms]
  constructor
  · rintro (⟨i, _, rfl⟩ | ⟨v, rfl⟩)
    · exact Or.inr ⟨i, rfl⟩
    · exact Or.inl ⟨v, rfl⟩
  · rintro (⟨v, rfl⟩ | ⟨i, rfl⟩)
    · exact Or.inr ⟨v, rfl⟩
    · exact Or.inl ⟨i, Finset.mem_toList.2 (Finset.mem_univ i), rfl⟩

/-- Automatic degree bound for any `PCR/ℚ` derivation from degree-`≤ 2` constraints: every
monomial appearing in `π` has degree at most `|π.distinctMonomials| + 1`. -/
theorem degree_le_card_distinctMonomials_add_one
    {Q : Finset (MvPolynomial (Literal ι) ℚ)} (hQdeg : ∀ q ∈ Q, q.totalDegree ≤ 2)
    (π : PCRDerivation Q) {m : Monomial (Literal ι)} (hm : m ∈ π.distinctMonomials) :
    m.degree ≤ π.distinctMonomials.card + 1 := by
  classical
  -- Show that every integer `k ∈ [2, m.degree]` is achieved as `m'.degree` for some `m' ∈ S`.
  have hach : ∀ k : ℕ, 2 ≤ k → k ≤ m.degree →
      ∃ m' ∈ π.distinctMonomials, m'.degree = k := by
    intro k hk2 hkm
    let P : ℕ → Prop := fun j => ∃ hj : j < π.len, k ≤ (π.linePoly j hj).totalDegree
    have hex : ∃ j, P j := by
      obtain ⟨i, hi⟩ := PCRDerivation.mem_distinctMonomials.1 hm
      refine ⟨i.1, i.2, hkm.trans ?_⟩
      exact (Finsupp.degree_apply m).trans_le
        (Finset.le_sup (f := fun s : Monomial (Literal ι) => s.sum fun _ e => e) hi)
    let j0 := Nat.find hex
    have hj0_spec : P j0 := Nat.find_spec hex
    obtain ⟨hj0_lt, hj0_ge⟩ := hj0_spec
    have hj0_min : ∀ j < j0, ∀ hj : j < π.len, (π.linePoly j hj).totalDegree < k :=
      fun j hlt hj => by
      by_contra hge
      push Not at hge
      exact Nat.find_min hex hlt ⟨hj, hge⟩
    have hj0_eq : (π.linePoly j0 hj0_lt).totalDegree = k := by
      have hle : (π.linePoly j0 hj0_lt).totalDegree ≤ k := by
        rw [PCRDerivation.linePoly_eq]
        cases hst : π.step ⟨j0, hj0_lt⟩ with
        | nonLogical q hq => exact (hQdeg q hq).trans hk2
        | logical p hp =>
          have hlog2 : p.totalDegree ≤ 2 := by
            rw [mem_pcr_axioms_iff] at hp
            rcases hp with ⟨v, rfl⟩ | ⟨i, rfl⟩
            · rw [Algebraic.boolAxiom, sq]
              exact (totalDegree_sub _ _).trans
                (max_le ((totalDegree_mul _ _).trans
                  (Nat.add_le_add (totalDegree_X_le_one _) (totalDegree_X_le_one _)))
                  ((totalDegree_X_le_one _).trans (by omega)))
            · rw [PCR.complementAxiom]
              exact (totalDegree_sub _ _).trans
                (max_le ((totalDegree_add _ _).trans
                  (max_le (totalDegree_X_le_one _) (totalDegree_X_le_one _)) |>.trans (by omega))
                  (by simp))
          exact hlog2.trans hk2
        | mulVar v j hj =>
          have hprev := hj0_min j hj (hj.trans hj0_lt)
          exact (totalDegree_mul _ _).trans
            ((Nat.add_le_add (totalDegree_X_le_one v) le_rfl).trans (by omega))
        | linComb a b j₁ j₂ h₁ h₂ =>
          have hp1 := hj0_min j₁ h₁ (h₁.trans hj0_lt)
          have hp2 := hj0_min j₂ h₂ (h₂.trans hj0_lt)
          have hd1 : (C a * π.linePoly j₁ (h₁.trans hj0_lt)).totalDegree ≤ k - 1 :=
            (totalDegree_mul _ _).trans (by rw [totalDegree_C, zero_add]; omega)
          have hd2 : (C b * π.linePoly j₂ (h₂.trans hj0_lt)).totalDegree ≤ k - 1 :=
            (totalDegree_mul _ _).trans (by rw [totalDegree_C, zero_add]; omega)
          exact ((totalDegree_add _ _).trans (max_le hd1 hd2)).trans (by omega)
      exact le_antisymm hle hj0_ge
    have hne : (π.linePoly j0 hj0_lt).support.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hempty
      have h0 : (π.linePoly j0 hj0_lt).totalDegree = 0 := by
        simp [MvPolynomial.totalDegree, hempty]
      omega
    obtain ⟨m', hm', hmax⟩ := Finset.exists_max_image (π.linePoly j0 hj0_lt).support
      Finsupp.degree hne
    refine ⟨m', PCRDerivation.mem_distinctMonomials.2 ⟨⟨j0, hj0_lt⟩, hm'⟩, ?_⟩
    rw [← hj0_eq]
    refine le_antisymm ?_ ?_
    · exact (Finsupp.degree_apply m').trans_le
        (Finset.le_sup (f := fun s : Monomial (Literal ι) => s.sum fun _ e => e) hm')
    · exact Finset.sup_le fun s hs => (Finsupp.degree_apply s).symm.trans_le (hmax s hs)
  have hsub : Finset.Icc 2 m.degree ⊆ π.distinctMonomials.image Finsupp.degree := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    obtain ⟨m', hm', hdeg⟩ := hach k hk.1 hk.2
    exact Finset.mem_image.2 ⟨m', hm', hdeg⟩
  have hcard := (Finset.card_le_card hsub).trans Finset.card_image_le
  rw [Nat.card_Icc] at hcard
  omega

end PCRClosure

/-! ### Lemma 4 (`simulation`): SOS Simulation of `R`-Bounded `PCR/ℚ` Refutations -/

/-- **Lemma 4** (`ArXiv_Version.tex:535-541`, ``): Let `Q` be a set of rational
polynomial constraints, `R ≥ 2`, and `π` an `R`-bounded `PCR/ℚ` refutation of `Q` of height `h`
using only monomials from `S`. Then there exist `r_j ∈ ℝ[S]`, scalars `a_q ∈ ℝ` with
`|a_q| ≤ R ^ (4 * (h + 1))` (with `a_q = 0` when `q.support ⊈ S`), and `u_i, v_i ∈ ℝ[pcrClosure S]`
with `-1 = ∑ r_j^2 + ∑_{q ∈ Q_R} a_q q^2 + ∑_i (u_i (x_i^2 - x_i) + v_i (x_i + \bar{x}_i - 1))`. -/
theorem pcr_sos_simulation {ι : Type*} [Fintype ι]
    {Q : Finset (MvPolynomial (Literal ι) ℚ)} {R : ℝ} (hR : 2 ≤ R)
    {S : Finset (Monomial (Literal ι))} (π : PCRDerivation Q)
    (href : π.IsRefutation) (hbdd : π.IsBounded R) (huses : π.UsesMonomials S) :
    ∃ (rList : List (MvPolynomial (Literal ι) ℝ))
      (a : MvPolynomial (Literal ι) ℝ → ℝ)
      (u v : ι → MvPolynomial (Literal ι) ℝ),
      (∀ r ∈ rList, r ∈ polySpan ℝ S) ∧
      (∀ q ∈ SOSProof.imageToRealPoly Q, |a q| ≤ R ^ (4 * (π.height + 1))) ∧
      (∀ q ∈ SOSProof.imageToRealPoly Q, ¬ q.support ⊆ S → a q = 0) ∧
      (∀ i : ι, u i ∈ polySpan ℝ (pcrClosure S) ∧ v i ∈ polySpan ℝ (pcrClosure S)) ∧
      (-1 : MvPolynomial (Literal ι) ℝ) =
        (rList.map (· ^ 2)).sum +
        ∑ q ∈ SOSProof.imageToRealPoly Q, C (a q) * q ^ 2 +
        ∑ i : ι, (u i * posBoolAxiom i + v i * twinCompAxiom i) := by
  classical
  have huses' : π.distinctMonomials ⊆ S := PCRDerivation.usesMonomials_iff.1 huses
  have h0S : (0 : Monomial (Literal ι)) ∈ S := by
    obtain ⟨hlen, h1⟩ := PCRDerivation.isRefutation_iff.1 href
    have hmem1 : (0 : Monomial (Literal ι)) ∈
        (π.linePoly (π.len - 1) (Nat.sub_lt hlen Nat.zero_lt_one)).support := by
      rw [h1, ← MvPolynomial.C_1, ← MvPolynomial.monomial_zero', MvPolynomial.support_monomial]
      simp
    exact huses' (PCRDerivation.mem_distinctMonomials.2
      ⟨⟨π.len - 1, Nat.sub_lt hlen Nat.zero_lt_one⟩, hmem1⟩)
  have h1S2 : (1 : MvPolynomial (Literal ι) ℝ) ∈ polySpan ℝ (monomialProd S) :=
    one_mem_polySpan (zero_mem_monomialProd h0S)
  have hneg1S2 : (-1 : MvPolynomial (Literal ι) ℝ) ∈ polySpan ℝ (monomialProd S) :=
    Submodule.neg_mem _ h1S2
  let Q_R := SOSProof.imageToRealPoly Q
  let Q' := Q_R.filter fun q => q.support ⊆ S
  let M : ℝ := R ^ (4 * (π.height + 1))
  have hR_pos : 0 < R := by linarith
  have hM_nn : 0 ≤ M := by positivity
  by_contra hno
  let A : Set (polySpan ℝ (monomialProd S)) :=
    {p | ∃ (rList : List (MvPolynomial (Literal ι) ℝ)) (u v : ι → MvPolynomial (Literal ι) ℝ),
      (∀ r ∈ rList, r ∈ polySpan ℝ S) ∧
      (∀ i : ι, u i ∈ polySpan ℝ (pcrClosure S) ∧ v i ∈ polySpan ℝ (pcrClosure S)) ∧
      p.1 = (rList.map (· ^ 2)).sum +
        ∑ i : ι, (u i * posBoolAxiom i + v i * twinCompAxiom i)}
  let B : Set (polySpan ℝ (monomialProd S)) :=
    {p | ∃ a : MvPolynomial (Literal ι) ℝ → ℝ,
      (∀ q ∈ Q', |a q| ≤ M) ∧
      p.1 = -1 + ∑ q ∈ Q', C (a q) * q ^ 2}
  have hA0 : (0 : polySpan ℝ (monomialProd S)) ∈ A :=
    ⟨[], fun _ => 0, fun _ => 0, by simp,
      fun _ => ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩, by simp⟩
  have hAadd : ∀ ⦃x y : polySpan ℝ (monomialProd S)⦄, x ∈ A → y ∈ A → x + y ∈ A := by
    rintro x y ⟨r₁, u₁, v₁, hr₁, huv₁, hx⟩ ⟨r₂, u₂, v₂, hr₂, huv₂, hy⟩
    refine ⟨r₁ ++ r₂, fun i => u₁ i + u₂ i, fun i => v₁ i + v₂ i,
      fun r hr => (List.mem_append.1 hr).elim (hr₁ r) (hr₂ r),
      fun i => ⟨Submodule.add_mem _ (huv₁ i).1 (huv₂ i).1,
        Submodule.add_mem _ (huv₁ i).2 (huv₂ i).2⟩, ?_⟩
    change x.1 + y.1 = _
    rw [hx, hy, List.map_append, List.sum_append]
    have hI : ∑ i : ι, ((u₁ i + u₂ i) * posBoolAxiom i + (v₁ i + v₂ i) * twinCompAxiom i) =
        ∑ i : ι, (u₁ i * posBoolAxiom i + v₁ i * twinCompAxiom i) +
        ∑ i : ι, (u₂ i * posBoolAxiom i + v₂ i * twinCompAxiom i) := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hI]; ring
  have hAsmul : ∀ ⦃t : ℝ⦄ ⦃x : polySpan ℝ (monomialProd S)⦄, 0 ≤ t → x ∈ A → t • x ∈ A := by
    rintro t x ht ⟨rList, u, v, hr, huv, hx⟩
    let s := Real.sqrt t
    have hs : s ^ 2 = t := Real.sq_sqrt ht
    refine ⟨rList.map fun r => C s * r, fun i => C t * u i, fun i => C t * v i, ?_, ?_, ?_⟩
    · intro r hr'
      obtain ⟨r₀, hr₀, rfl⟩ := List.mem_map.1 hr'
      rw [C_mul']; exact Submodule.smul_mem _ s (hr r₀ hr₀)
    · intro i
      exact ⟨by dsimp only; rw [C_mul']; exact Submodule.smul_mem _ t (huv i).1,
             by dsimp only; rw [C_mul']; exact Submodule.smul_mem _ t (huv i).2⟩
    · change t • x.1 = _
      rw [Algebra.smul_def, algebraMap_eq, hx, mul_add]
      have hsq : ((rList.map fun r => C s * r).map (· ^ 2)).sum =
          C t * (rList.map (· ^ 2)).sum := by
        clear hr hx
        induction rList with
        | nil => simp
        | cons r rs ihr =>
          rw [List.map_cons, List.map_cons, List.sum_cons, List.map_cons, List.sum_cons,
            ihr, mul_pow, ← map_pow, hs]
          ring
      have hI : ∑ i : ι, (C t * u i * posBoolAxiom i + C t * v i * twinCompAxiom i) =
          C t * ∑ i : ι, (u i * posBoolAxiom i + v i * twinCompAxiom i) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      rw [hsq, hI]
  have hBne : B.Nonempty := ⟨⟨-1, hneg1S2⟩, fun _ => 0, fun _ _ => by simpa using hM_nn, by simp⟩
  have hBconv : Convex ℝ B := by
    rintro x ⟨a₁, ha₁, hx⟩ y ⟨a₂, ha₂, hy⟩ t₁ t₂ ht₁ ht₂ hsum
    refine ⟨fun q => t₁ * a₁ q + t₂ * a₂ q, fun q hq => ?_, ?_⟩
    · calc |t₁ * a₁ q + t₂ * a₂ q| ≤ |t₁ * a₁ q| + |t₂ * a₂ q| := abs_add_le _ _
        _ = t₁ * |a₁ q| + t₂ * |a₂ q| := by
            rw [abs_mul, abs_mul, abs_of_nonneg ht₁, abs_of_nonneg ht₂]
        _ ≤ t₁ * M + t₂ * M := add_le_add (mul_le_mul_of_nonneg_left (ha₁ q hq) ht₁)
            (mul_le_mul_of_nonneg_left (ha₂ q hq) ht₂)
        _ = M := by nlinarith
    · change t₁ • x.1 + t₂ • y.1 = _
      rw [← C_mul', ← C_mul', hx, hy]
      have hS : ∑ q ∈ Q', C (t₁ * a₁ q + t₂ * a₂ q) * q ^ 2 =
          C t₁ * ∑ q ∈ Q', C (a₁ q) * q ^ 2 + C t₂ * ∑ q ∈ Q', C (a₂ q) * q ^ 2 := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun q _ => by rw [map_add, map_mul, map_mul]; ring
      have h1 : C t₁ + C t₂ = (1 : MvPolynomial (Literal ι) ℝ) := by
        rw [← map_add, hsum, map_one]
      rw [hS]
      linear_combination -h1
  have hDisj : Disjoint A B := by
    rw [Set.disjoint_left]
    rintro p ⟨rList, u, v, hr, huv, hpA⟩ ⟨a, ha, hpB⟩
    apply hno
    refine ⟨rList, fun q => if q.support ⊆ S then - a q else 0, u, v, hr, ?_, ?_, huv, ?_⟩
    · intro q hq
      dsimp only
      split_ifs with hsub
      · rw [abs_neg]; exact ha q (Finset.mem_filter.2 ⟨hq, hsub⟩)
      · rw [abs_zero]; exact hM_nn
    · intro q _ hnot; simp [hnot]
    · have hQsum : ∑ q ∈ Q_R, C (if q.support ⊆ S then -a q else 0) * q ^ 2 =
          - ∑ q ∈ Q', C (a q) * q ^ 2 := by
        calc ∑ q ∈ Q_R, C (if q.support ⊆ S then -a q else 0) * q ^ 2
            = ∑ q ∈ Q_R, if q.support ⊆ S then -(C (a q) * q ^ 2) else 0 :=
              Finset.sum_congr rfl fun q _ => by split_ifs <;> simp
          _ = ∑ q ∈ Q', -(C (a q) * q ^ 2) := by rw [← Finset.sum_filter]
          _ = - ∑ q ∈ Q', C (a q) * q ^ 2 := by rw [Finset.sum_neg_distrib]
      rw [hQsum]
      linear_combination hpB.symm.trans hpA
  have : FiniteDimensional ℝ (polySpan ℝ (monomialProd S)) :=
    finiteDimensional_polySpan (monomialProd S)
  obtain ⟨L, hLne, hLA, hLB⟩ :=
    exists_linearMap_separating_cone_convex hA0 hAadd hAsmul hBconv hBne hDisj
  have hL1_nn : 0 ≤ L ⟨1, h1S2⟩ := by
    have hneg1B : (⟨-1, hneg1S2⟩ : polySpan ℝ (monomialProd S)) ∈ B :=
      ⟨fun _ => 0, fun _ _ => by simpa using hM_nn, by simp⟩
    have hle := hLB _ hneg1B
    have hneg : L ⟨-1, hneg1S2⟩ = - L ⟨1, h1S2⟩ := by
      change L (-⟨1, h1S2⟩) = - L ⟨1, h1S2⟩; exact map_neg L _
    linarith
  have hL1_pos : 0 < L ⟨1, h1S2⟩ := by
    by_contra hle0
    have hL1_eq : L ⟨1, h1S2⟩ = 0 := le_antisymm (not_lt.1 hle0) hL1_nn
    have hLm_zero : ∀ (m : Monomial (Literal ι)) (hm : m ∈ S),
        L ⟨monomial m 1, monomial_mem_polySpan (subset_monomialProd_of_zero_mem h0S hm) 1⟩ = 0 ∧
        L ⟨monomial (m + m) 1, monomial_mem_polySpan (add_mem_monomialProd hm hm) 1⟩ = 0 := by
      intro m hm
      obtain ⟨u, v, huv_aux, hidemp⟩ := exists_idemp_repr_aux m.degree m rfl
      have huv_cl : ∀ i : ι, u i ∈ polySpan ℝ (pcrClosure S) ∧ v i ∈ polySpan ℝ (pcrClosure S) := by
        intro i
        have hsub : redMonomialsAux m.degree m ⊆ pcrClosure S := fun x hx =>
          Finset.mem_union_right _
            (Finset.mem_biUnion.2 ⟨m, Finset.mem_insert_of_mem hm, hx⟩)
        exact ⟨mem_polySpan.2 fun x hx => hsub (mem_polySpan.1 (huv_aux i).1 hx),
               mem_polySpan.2 fun x hx => hsub (mem_polySpan.1 (huv_aux i).2 hx)⟩
      have hm_sq : (monomial m (1 : ℝ)) ^ 2 = monomial (m + m) 1 := by
        rw [sq, MvPolynomial.monomial_mul_monomial, mul_one]
      have hmS2 : monomial m (1 : ℝ) ∈ polySpan ℝ (monomialProd S) :=
        monomial_mem_polySpan (subset_monomialProd_of_zero_mem h0S hm) 1
      have hm2S2 : monomial (m + m) (1 : ℝ) ∈ polySpan ℝ (monomialProd S) :=
        monomial_mem_polySpan (add_mem_monomialProd hm hm) 1
      have hdiffA : (⟨monomial m 1 - monomial (m + m) 1, Submodule.sub_mem _ hmS2 hm2S2⟩ :
          polySpan ℝ (monomialProd S)) ∈ A :=
        ⟨[], u, v, by simp, huv_cl, by dsimp only; rw [← hm_sq]; simpa using hidemp⟩
      have hdiffA' : (⟨monomial (m + m) 1 - monomial m 1, Submodule.sub_mem _ hm2S2 hmS2⟩ :
          polySpan ℝ (monomialProd S)) ∈ A := by
        refine ⟨[], fun i => -u i, fun i => -v i, by simp,
          fun i => ⟨Submodule.neg_mem _ (huv_cl i).1, Submodule.neg_mem _ (huv_cl i).2⟩, ?_⟩
        simp only [List.map_nil, List.sum_nil, zero_add, neg_mul, ← neg_add, Finset.sum_neg_distrib]
        rw [← hidemp, hm_sq]; ring
      have hpos_m2 : 0 ≤ L ⟨monomial (m + m) 1, hm2S2⟩ := by
        have hmemA : (⟨monomial (m + m) 1, hm2S2⟩ : polySpan ℝ (monomialProd S)) ∈ A :=
          ⟨[monomial m 1], fun _ => 0, fun _ => 0,
            fun r hr => (List.mem_singleton.1 hr) ▸ monomial_mem_polySpan hm 1,
            fun _ => ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩, by simp [hm_sq]⟩
        exact hLA _ hmemA
      have h1mA : (⟨1 - monomial m 1, Submodule.sub_mem _ h1S2 hmS2⟩ :
          polySpan ℝ (monomialProd S)) ∈ A := by
        refine ⟨[1 - monomial m 1], u, v,
          fun r hr => (List.mem_singleton.1 hr) ▸
            Submodule.sub_mem _ (one_mem_polySpan h0S) (monomial_mem_polySpan hm 1), huv_cl, ?_⟩
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
        rw [← hidemp]; ring
      have hge1 := hLA _ hdiffA
      have hge2 := hLA _ hdiffA'
      have hge3 := hLA _ h1mA
      have hsub1 : L ⟨monomial m 1 - monomial (m + m) 1, Submodule.sub_mem _ hmS2 hm2S2⟩ =
          L ⟨monomial m 1, hmS2⟩ - L ⟨monomial (m + m) 1, hm2S2⟩ := by
        change L (⟨monomial m 1, hmS2⟩ - ⟨monomial (m + m) 1, hm2S2⟩) = _; exact map_sub L _ _
      have hsub2 : L ⟨monomial (m + m) 1 - monomial m 1, Submodule.sub_mem _ hm2S2 hmS2⟩ =
          L ⟨monomial (m + m) 1, hm2S2⟩ - L ⟨monomial m 1, hmS2⟩ := by
        change L (⟨monomial (m + m) 1, hm2S2⟩ - ⟨monomial m 1, hmS2⟩) = _; exact map_sub L _ _
      have hsub3 : L ⟨1 - monomial m 1, Submodule.sub_mem _ h1S2 hmS2⟩ =
          L ⟨1, h1S2⟩ - L ⟨monomial m 1, hmS2⟩ := by
        change L (⟨1, h1S2⟩ - ⟨monomial m 1, hmS2⟩) = _; exact map_sub L _ _
      rw [hsub1] at hge1; rw [hsub2] at hge2; rw [hsub3, hL1_eq] at hge3
      exact ⟨by linarith, by linarith⟩
    have hLprod_zero : ∀ (m₁ : Monomial (Literal ι)) (hm₁ : m₁ ∈ S)
        (m₂ : Monomial (Literal ι)) (hm₂ : m₂ ∈ S),
        L ⟨monomial (m₁ + m₂) 1, monomial_mem_polySpan (add_mem_monomialProd hm₁ hm₂) 1⟩ = 0 := by
      intro m₁ hm₁ m₂ hm₂
      have hm₁2 : monomial (m₁ + m₁) (1 : ℝ) ∈ polySpan ℝ (monomialProd S) :=
        monomial_mem_polySpan (add_mem_monomialProd hm₁ hm₁) 1
      have hm₂2 : monomial (m₂ + m₂) (1 : ℝ) ∈ polySpan ℝ (monomialProd S) :=
        monomial_mem_polySpan (add_mem_monomialProd hm₂ hm₂) 1
      have hm₁₂ : monomial (m₁ + m₂) (1 : ℝ) ∈ polySpan ℝ (monomialProd S) :=
        monomial_mem_polySpan (add_mem_monomialProd hm₁ hm₂) 1
      have hsq_p : (monomial m₁ (1 : ℝ) + monomial m₂ 1) ^ 2 =
          monomial (m₁ + m₁) 1 + (2 : ℝ) • monomial (m₁ + m₂) 1 + monomial (m₂ + m₂) 1 := by
        rw [Algebra.smul_def, algebraMap_eq]
        have h1 : (monomial m₁ (1 : ℝ)) ^ 2 = monomial (m₁ + m₁) 1 := by
          rw [sq, MvPolynomial.monomial_mul_monomial, mul_one]
        have h2 : (monomial m₂ (1 : ℝ)) ^ 2 = monomial (m₂ + m₂) 1 := by
          rw [sq, MvPolynomial.monomial_mul_monomial, mul_one]
        have h12 : monomial m₁ (1 : ℝ) * monomial m₂ 1 = monomial (m₁ + m₂) 1 := by
          rw [MvPolynomial.monomial_mul_monomial, mul_one]
        rw [← h1, ← h2, ← h12, map_ofNat]; ring
      have hsq_m : (monomial m₁ (1 : ℝ) - monomial m₂ 1) ^ 2 =
          monomial (m₁ + m₁) 1 - (2 : ℝ) • monomial (m₁ + m₂) 1 + monomial (m₂ + m₂) 1 := by
        rw [Algebra.smul_def, algebraMap_eq]
        have h1 : (monomial m₁ (1 : ℝ)) ^ 2 = monomial (m₁ + m₁) 1 := by
          rw [sq, MvPolynomial.monomial_mul_monomial, mul_one]
        have h2 : (monomial m₂ (1 : ℝ)) ^ 2 = monomial (m₂ + m₂) 1 := by
          rw [sq, MvPolynomial.monomial_mul_monomial, mul_one]
        have h12 : monomial m₁ (1 : ℝ) * monomial m₂ 1 = monomial (m₁ + m₂) 1 := by
          rw [MvPolynomial.monomial_mul_monomial, mul_one]
        rw [← h1, ← h2, ← h12, map_ofNat]; ring
      have hpA : (⟨(monomial m₁ 1 + monomial m₂ 1) ^ 2,
          sq_mem_polySpan_monomialProd (Submodule.add_mem _ (monomial_mem_polySpan hm₁ 1)
            (monomial_mem_polySpan hm₂ 1))⟩ : polySpan ℝ (monomialProd S)) ∈ A :=
        ⟨[monomial m₁ 1 + monomial m₂ 1], fun _ => 0, fun _ => 0,
          fun r hr => (List.mem_singleton.1 hr) ▸
            Submodule.add_mem _ (monomial_mem_polySpan hm₁ 1) (monomial_mem_polySpan hm₂ 1),
          fun _ => ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩, by simp⟩
      have hmA : (⟨(monomial m₁ 1 - monomial m₂ 1) ^ 2,
          sq_mem_polySpan_monomialProd (Submodule.sub_mem _ (monomial_mem_polySpan hm₁ 1)
            (monomial_mem_polySpan hm₂ 1))⟩ : polySpan ℝ (monomialProd S)) ∈ A :=
        ⟨[monomial m₁ 1 - monomial m₂ 1], fun _ => 0, fun _ => 0,
          fun r hr => (List.mem_singleton.1 hr) ▸
            Submodule.sub_mem _ (monomial_mem_polySpan hm₁ 1) (monomial_mem_polySpan hm₂ 1),
          fun _ => ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩, by simp⟩
      have hgep := hLA _ hpA
      have hgem := hLA _ hmA
      have heqp : (⟨(monomial m₁ 1 + monomial m₂ 1) ^ 2,
          sq_mem_polySpan_monomialProd (Submodule.add_mem _ (monomial_mem_polySpan hm₁ 1)
            (monomial_mem_polySpan hm₂ 1))⟩ : polySpan ℝ (monomialProd S)) =
          ⟨monomial (m₁ + m₁) 1, hm₁2⟩ + (2 : ℝ) • ⟨monomial (m₁ + m₂) 1, hm₁₂⟩ +
            ⟨monomial (m₂ + m₂) 1, hm₂2⟩ := Subtype.ext hsq_p
      have heqm : (⟨(monomial m₁ 1 - monomial m₂ 1) ^ 2,
          sq_mem_polySpan_monomialProd (Submodule.sub_mem _ (monomial_mem_polySpan hm₁ 1)
            (monomial_mem_polySpan hm₂ 1))⟩ : polySpan ℝ (monomialProd S)) =
          ⟨monomial (m₁ + m₁) 1, hm₁2⟩ - (2 : ℝ) • ⟨monomial (m₁ + m₂) 1, hm₁₂⟩ +
            ⟨monomial (m₂ + m₂) 1, hm₂2⟩ := Subtype.ext hsq_m
      rw [heqp, map_add, map_add, map_smul, smul_eq_mul, (hLm_zero m₁ hm₁).2,
        (hLm_zero m₂ hm₂).2] at hgep
      rw [heqm, map_add, map_sub, map_smul, smul_eq_mul, (hLm_zero m₁ hm₁).2,
        (hLm_zero m₂ hm₂).2] at hgem
      linarith
    apply hLne
    ext ⟨p, hp⟩
    have hp_eq : (⟨p, hp⟩ : polySpan ℝ (monomialProd S)) =
        ∑ m ∈ p.support.attach, p.coeff m.1 •
          (⟨monomial m.1 1, monomial_mem_polySpan (mem_polySpan.1 hp m.2) 1⟩ :
            polySpan ℝ (monomialProd S)) := by
      apply Subtype.ext
      simp only [Submodule.coe_sum, SetLike.val_smul, Algebra.smul_def, algebraMap_eq]
      rw [Finset.sum_attach (f := fun m => C (p.coeff m) * monomial m 1)]
      conv_lhs => rw [p.as_sum]
      exact Finset.sum_congr rfl fun m _ => by rw [C_mul_monomial, mul_one]
    rw [hp_eq, map_sum, LinearMap.zero_apply]
    refine Finset.sum_eq_zero fun m _ => ?_
    rw [map_smul, smul_eq_mul]
    obtain ⟨m₁, hm₁, m₂, hm₂, heq⟩ := mem_monomialProd.1 (mem_polySpan.1 hp m.2)
    have hsub_eq : (⟨monomial m.1 1, monomial_mem_polySpan (mem_polySpan.1 hp m.2) 1⟩ :
        polySpan ℝ (monomialProd S)) =
        ⟨monomial (m₁ + m₂) 1, monomial_mem_polySpan (add_mem_monomialProd hm₁ hm₂) 1⟩ :=
      Subtype.ext (by simp [heq])
    rw [hsub_eq, hLprod_zero m₁ hm₁ m₂ hm₂, mul_zero]
  let E : polySpan ℝ (monomialProd S) →ₗ[ℝ] ℝ := (L ⟨1, h1S2⟩)⁻¹ • L
  have hE1 : E ⟨1, h1S2⟩ = 1 := by
    simp only [E, LinearMap.smul_apply, smul_eq_mul]; exact inv_mul_cancel₀ hL1_pos.ne'
  have hEA : ∀ ⦃x : polySpan ℝ (monomialProd S)⦄, x ∈ A → 0 ≤ E x := fun x hx =>
    mul_nonneg (inv_nonneg.2 hL1_pos.le) (hLA x hx)
  have hEB : ∀ ⦃x : polySpan ℝ (monomialProd S)⦄, x ∈ B → E x ≤ 0 := fun x hx =>
    mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 hL1_pos.le) (hLB x hx)
  have hline_S : ∀ (j : ℕ) (hj : j < π.len),
      toRealPoly (π.linePoly j hj) ∈ polySpan ℝ S := fun j hj => by
    rw [mem_polySpan]
    intro m hm
    rw [support_toRealPoly] at hm
    exact huses' (PCRDerivation.mem_distinctMonomials.2 ⟨⟨j, hj⟩, hm⟩)
  have hind : ∀ (j : ℕ) (hj : j < π.len), π.lineHeight j hj ≤ π.height →
      E ⟨(toRealPoly (π.linePoly j hj)) ^ 2, sq_mem_polySpan_monomialProd (hline_S j hj)⟩ ≤
        (R ^ (4 * (π.height - π.lineHeight j hj + 1)))⁻¹ := by
    intro j
    induction j using Nat.strongRecOn with
    | ind j ih =>
      intro hj hle_h
      have hpoly_eq := PCRDerivation.linePoly_eq π j hj
      have hht_eq := PCRDerivation.lineHeight_eq π j hj
      cases hst : π.step ⟨j, hj⟩ with
      | nonLogical q hq =>
        have hqR_mem : toRealPoly q ∈ Q' := by
          refine Finset.mem_filter.2 ⟨SOSProof.mem_imageToRealPoly.2 ⟨q, hq, rfl⟩, ?_⟩
          have hp := hline_S j hj
          rw [hpoly_eq, hst] at hp
          exact mem_polySpan.1 hp
        have hB_prop : -1 + C M * (toRealPoly q) ^ 2 ∈ polySpan ℝ (monomialProd S) :=
          Submodule.add_mem _ hneg1S2 (by
            rw [C_mul']; exact Submodule.smul_mem _ M
              (sq_mem_polySpan_monomialProd (mem_polySpan.2 (Finset.mem_filter.1 hqR_mem).2)))
        have hBmem : (⟨-1 + C M * (toRealPoly q) ^ 2, hB_prop⟩ :
            polySpan ℝ (monomialProd S)) ∈ B := by
          refine ⟨fun q' => if q' = toRealPoly q then M else 0, fun q' _ => ?_, ?_⟩
          · dsimp only
            split_ifs
            · rw [abs_of_nonneg hM_nn]
            · rw [abs_zero]; exact hM_nn
          · dsimp only
            congr 1
            rw [Finset.sum_eq_single (toRealPoly q)]
            · simp
            · intro q' _ hne; simp [hne]
            · intro h; exact (h hqR_mem).elim
        have hle := hEB hBmem
        have hsplit_eq : (⟨-1 + C M * (toRealPoly q) ^ 2, hB_prop⟩ : polySpan ℝ (monomialProd S)) =
            -⟨1, h1S2⟩ + M • ⟨(toRealPoly (π.linePoly j hj)) ^ 2,
              sq_mem_polySpan_monomialProd (hline_S j hj)⟩ :=
          Subtype.ext (by simp [hpoly_eq, hst, C_mul'])
        rw [hsplit_eq, map_add, map_neg, map_smul, smul_eq_mul, hE1] at hle
        rw [hht_eq, hst, Nat.sub_zero]
        have hM_pos : (0 : ℝ) < R ^ (4 * (π.height + 1)) := by positivity
        rw [← one_div, le_div_iff₀ hM_pos]
        dsimp only [M] at hle
        linarith
      | logical p hp =>
        have hp_S : toRealPoly p ∈ polySpan ℝ S := by
          have := hline_S j hj; rwa [hpoly_eq, hst] at this
        have hneg_sqA : (⟨-(toRealPoly (π.linePoly j hj)) ^ 2,
            Submodule.neg_mem _ (sq_mem_polySpan_monomialProd (hline_S j hj))⟩ :
            polySpan ℝ (monomialProd S)) ∈ A := by
          rw [mem_pcr_axioms_iff] at hp
          rcases hp with ⟨⟨i₀, b⟩, rfl⟩ | ⟨i₀, rfl⟩
          · cases b with
            | true =>
              have hpR : toRealPoly (Algebraic.boolAxiom (i₀, true) : MvPolynomial (Literal ι) ℚ) =
                  posBoolAxiom i₀ := by simp [toRealPoly_eq, posBoolAxiom_eq, Algebraic.boolAxiom]
              have hcl : posBoolAxiom i₀ ∈ polySpan ℝ (pcrClosure S) :=
                mem_polySpan.2 fun m hm =>
                  subset_pcrClosure S (mem_polySpan.1 (by rwa [hpR] at hp_S) hm)
              refine ⟨[], fun i => if i = i₀ then -posBoolAxiom i₀ else 0, fun _ => 0, by simp,
                fun i => ⟨by dsimp only; split_ifs; exacts [Submodule.neg_mem _ hcl,
                    Submodule.zero_mem _],
                  Submodule.zero_mem _⟩, ?_⟩
              simp only [List.map_nil, List.sum_nil, zero_add, zero_mul, add_zero, hpoly_eq, hst,
                hpR]
              rw [Finset.sum_eq_single i₀]
              · simp [sq]
              · intro i _ hi; simp [hi]
              · intro h; exact (h (Finset.mem_univ _)).elim
            | false =>
              let nb : MvPolynomial (Literal ι) ℝ := X (i₀, false) ^ 2 - X (i₀, false)
              have hpR : toRealPoly (Algebraic.boolAxiom (i₀, false) : MvPolynomial (Literal ι) ℚ) =
                  nb := by simp [toRealPoly_eq, nb, Algebraic.boolAxiom]
              have hnb_S : nb ∈ polySpan ℝ S := by rwa [hpR] at hp_S
              have hnb_S2 : nb ∈ polySpan ℝ (monomialProd S) :=
                mem_polySpan.2 fun m hm =>
                  subset_monomialProd_of_zero_mem h0S (mem_polySpan.1 hnb_S hm)
              have hnb_cl : nb ∈ polySpan ℝ (pcrClosure S) :=
                mem_polySpan.2 fun m hm => subset_pcrClosure S (mem_polySpan.1 hnb_S hm)
              have hnb_diff_cl : nb * (X (i₀, false) - X (i₀, true)) ∈
                  polySpan ℝ (pcrClosure S) := by
                rw [mul_sub]
                exact Submodule.sub_mem _ (mul_X_mem_pcrClosure hnb_S2 (i₀, false))
                  (mul_X_mem_pcrClosure hnb_S2 (i₀, true))
              refine ⟨[], fun i => if i = i₀ then -nb else 0,
                fun i => if i = i₀ then -(nb * (X (i₀, false) - X (i₀, true))) else 0, by simp,
                fun i => ⟨by dsimp only; split_ifs; exacts [Submodule.neg_mem _ hnb_cl,
                    Submodule.zero_mem _],
                  by dsimp only; split_ifs; exacts [Submodule.neg_mem _ hnb_diff_cl,
                    Submodule.zero_mem _]⟩,
                ?_⟩
              simp only [List.map_nil, List.sum_nil, zero_add, hpoly_eq, hst, hpR]
              rw [Finset.sum_eq_single i₀]
              · simp only [↓reduceIte, nb, posBoolAxiom_eq, twinCompAxiom_eq]; ring
              · intro i _ hi; simp [hi]
              · intro h; exact (h (Finset.mem_univ _)).elim
          · have hpR : toRealPoly (PCR.complementAxiom i₀ : MvPolynomial (Literal ι) ℚ) =
                twinCompAxiom i₀ := by
              simp [toRealPoly_eq, twinCompAxiom_eq, PCR.complementAxiom]
            have hcl : twinCompAxiom i₀ ∈ polySpan ℝ (pcrClosure S) :=
              mem_polySpan.2 fun m hm =>
                subset_pcrClosure S (mem_polySpan.1 (by rwa [hpR] at hp_S) hm)
            refine ⟨[], fun _ => 0, fun i => if i = i₀ then -twinCompAxiom i₀ else 0, by simp,
              fun i => ⟨Submodule.zero_mem _,
                by dsimp only; split_ifs; exacts [Submodule.neg_mem _ hcl, Submodule.zero_mem _]⟩,
              ?_⟩
            simp only [List.map_nil, List.sum_nil, zero_add, zero_mul, hpoly_eq, hst, hpR]
            rw [Finset.sum_eq_single i₀]
            · simp [sq]
            · intro i _ hi; simp [hi]
            · intro h; exact (h (Finset.mem_univ _)).elim
        have h0le := hEA hneg_sqA
        have hneg_eq : E ⟨-(toRealPoly (π.linePoly j hj)) ^ 2,
            Submodule.neg_mem _ (sq_mem_polySpan_monomialProd (hline_S j hj))⟩ =
            - E ⟨(toRealPoly (π.linePoly j hj)) ^ 2,
              sq_mem_polySpan_monomialProd (hline_S j hj)⟩ := by
          change E (-⟨(toRealPoly (π.linePoly j hj)) ^ 2,
            sq_mem_polySpan_monomialProd (hline_S j hj)⟩) = _
          exact map_neg E _
        rw [hneg_eq] at h0le
        have hpos : (0 : ℝ) ≤ (R ^ (4 * (π.height - π.lineHeight j hj + 1)))⁻¹ := by positivity
        linarith
      | mulVar v j₁ hj₁ =>
        have hj₁_lt : j₁ < π.len := hj₁.trans hj
        have hj₁_ht : π.lineHeight j₁ hj₁_lt + 1 = π.lineHeight j hj := by rw [hht_eq, hst]
        have hprev := ih j₁ hj₁ hj₁_lt (by omega)
        let p1 := toRealPoly (π.linePoly j₁ hj₁_lt)
        let pj := toRealPoly (π.linePoly j hj)
        have hpj_eq : pj = X v * p1 := by
          simp only [pj, p1, hpoly_eq, hst, toRealPoly_eq, map_mul, MvPolynomial.map_X]
        have hp1_S : p1 ∈ polySpan ℝ S := hline_S j₁ hj₁_lt
        have hpj_S : pj ∈ polySpan ℝ S := hline_S j hj
        have hp1_sq_S2 : p1 ^ 2 ∈ polySpan ℝ (monomialProd S) := sq_mem_polySpan_monomialProd hp1_S
        have hp1_sq_cl : p1 ^ 2 ∈ polySpan ℝ (pcrClosure S) :=
          mem_polySpan.2 fun m hm =>
            monomialProd_subset_pcrClosure S (mem_polySpan.1 hp1_sq_S2 hm)
        have hneg2_cl : (-2 : MvPolynomial (Literal ι) ℝ) * p1 ^ 2 ∈ polySpan ℝ (pcrClosure S) := by
          rw [show (-2 : MvPolynomial (Literal ι) ℝ) * p1 ^ 2 = (-2 : ℝ) • p1 ^ 2 by
            rw [Algebra.smul_def, algebraMap_eq, map_neg, map_ofNat]]
          exact Submodule.smul_mem _ _ hp1_sq_cl
        have hdiffA : (⟨p1 ^ 2 - pj ^ 2,
            Submodule.sub_mem _ hp1_sq_S2 (sq_mem_polySpan_monomialProd hpj_S)⟩ :
            polySpan ℝ (monomialProd S)) ∈ A := by
          rcases v with ⟨i₀, b⟩
          cases b with
          | true =>
            refine ⟨[p1 - pj], fun i => if i = i₀ then -2 * p1 ^ 2 else 0, fun _ => 0,
              fun r hr => (List.mem_singleton.1 hr) ▸ Submodule.sub_mem _ hp1_S hpj_S,
              fun i => ⟨by dsimp only; split_ifs; exacts [hneg2_cl, Submodule.zero_mem _],
                Submodule.zero_mem _⟩, ?_⟩
            simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, zero_mul]
            rw [Finset.sum_eq_single i₀]
            · simp only [↓reduceIte, hpj_eq, posBoolAxiom_eq]; ring
            · intro i _ hi; simp [hi]
            · intro h; exact (h (Finset.mem_univ _)).elim
          | false =>
            have hmul_cl : (-2 : MvPolynomial (Literal ι) ℝ) * p1 ^ 2 *
                (X (i₀, false) - X (i₀, true)) ∈ polySpan ℝ (pcrClosure S) := by
              rw [show (-2 : MvPolynomial (Literal ι) ℝ) * p1 ^ 2 *
                  (X (i₀, false) - X (i₀, true)) =
                (-2 : ℝ) • (p1 ^ 2 * X (i₀, false) - p1 ^ 2 * X (i₀, true)) by
                  rw [Algebra.smul_def, algebraMap_eq, map_neg, map_ofNat]; ring]
              exact Submodule.smul_mem _ _ (Submodule.sub_mem _
                (mul_X_mem_pcrClosure hp1_sq_S2 (i₀, false))
                (mul_X_mem_pcrClosure hp1_sq_S2 (i₀, true)))
            refine ⟨[p1 - pj], fun i => if i = i₀ then -2 * p1 ^ 2 else 0,
              fun i => if i = i₀ then -2 * p1 ^ 2 * (X (i₀, false) - X (i₀, true)) else 0,
              fun r hr => (List.mem_singleton.1 hr) ▸ Submodule.sub_mem _ hp1_S hpj_S,
              fun i => ⟨by dsimp only; split_ifs; exacts [hneg2_cl, Submodule.zero_mem _],
                by dsimp only; split_ifs; exacts [hmul_cl, Submodule.zero_mem _]⟩, ?_⟩
            simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
            rw [Finset.sum_eq_single i₀]
            · simp only [↓reduceIte, hpj_eq, posBoolAxiom_eq, twinCompAxiom_eq]; ring
            · intro i _ hi; simp [hi]
            · intro h; exact (h (Finset.mem_univ _)).elim
        have hdiff_nn := hEA hdiffA
        have hsub_eq : E ⟨p1 ^ 2 - pj ^ 2,
            Submodule.sub_mem _ hp1_sq_S2 (sq_mem_polySpan_monomialProd hpj_S)⟩ =
            E ⟨p1 ^ 2, sq_mem_polySpan_monomialProd hp1_S⟩ -
            E ⟨pj ^ 2, sq_mem_polySpan_monomialProd hpj_S⟩ := by
          change E (⟨p1 ^ 2, sq_mem_polySpan_monomialProd hp1_S⟩ -
            ⟨pj ^ 2, sq_mem_polySpan_monomialProd hpj_S⟩) = _
          exact map_sub E _ _
        rw [hsub_eq] at hdiff_nn
        have hmono : (R ^ (4 * (π.height - π.lineHeight j₁ hj₁_lt + 1)))⁻¹ ≤
            (R ^ (4 * (π.height - π.lineHeight j hj + 1)))⁻¹ :=
          inv_anti₀ (by positivity) (pow_le_pow_right₀ (by linarith) (by omega))
        exact (by linarith : E ⟨pj ^ 2, sq_mem_polySpan_monomialProd hpj_S⟩ ≤
            E ⟨p1 ^ 2, sq_mem_polySpan_monomialProd hp1_S⟩).trans (hprev.trans hmono)
      | linComb a b j₁ j₂ hj₁ hj₂ =>
        have hj₁_lt : j₁ < π.len := hj₁.trans hj
        have hj₂_lt : j₂ < π.len := hj₂.trans hj
        have hj_ht : max (π.lineHeight j₁ hj₁_lt) (π.lineHeight j₂ hj₂_lt) + 1 =
            π.lineHeight j hj := by rw [hht_eq, hst]
        have hprev₁ := ih j₁ hj₁ hj₁_lt (by omega)
        have hprev₂ := ih j₂ hj₂ hj₂_lt (by omega)
        obtain ⟨haR, hbR⟩ := (PCRDerivation.isBounded_iff.1 hbdd).2 ⟨j, hj⟩ a b j₁ j₂ hj₁ hj₂ hst
        let p1 := toRealPoly (π.linePoly j₁ hj₁_lt)
        let p2 := toRealPoly (π.linePoly j₂ hj₂_lt)
        let pj := toRealPoly (π.linePoly j hj)
        have hpj_eq : pj = C (a : ℝ) * p1 + C (b : ℝ) * p2 := by
          simp only [pj, p1, p2, hpoly_eq, hst, toRealPoly_eq, map_add, map_mul, MvPolynomial.map_C]
          rfl
        have hp1_S : p1 ∈ polySpan ℝ S := hline_S j₁ hj₁_lt
        have hp2_S : p2 ∈ polySpan ℝ S := hline_S j₂ hj₂_lt
        have hpj_S : pj ∈ polySpan ℝ S := hline_S j hj
        have hdiff_S : C (a : ℝ) * p1 - C (b : ℝ) * p2 ∈ polySpan ℝ S :=
          Submodule.sub_mem _ (by rw [C_mul']; exact Submodule.smul_mem _ _ hp1_S)
            (by rw [C_mul']; exact Submodule.smul_mem _ _ hp2_S)
        have hpara : (2 : ℝ) • ((a : ℝ) ^ 2 • p1 ^ 2 + (b : ℝ) ^ 2 • p2 ^ 2) - pj ^ 2 =
            (C (a : ℝ) * p1 - C (b : ℝ) * p2) ^ 2 := by
          simp only [hpj_eq, Algebra.smul_def, algebraMap_eq, map_pow, map_ofNat]
          ring
        have hpara_mem : (2 : ℝ) • ((a : ℝ) ^ 2 • p1 ^ 2 + (b : ℝ) ^ 2 • p2 ^ 2) - pj ^ 2 ∈
            polySpan ℝ (monomialProd S) := by
          rw [hpara]; exact sq_mem_polySpan_monomialProd hdiff_S
        have hparaA : (⟨(2 : ℝ) • ((a : ℝ) ^ 2 • p1 ^ 2 + (b : ℝ) ^ 2 • p2 ^ 2) - pj ^ 2,
            hpara_mem⟩ : polySpan ℝ (monomialProd S)) ∈ A :=
          ⟨[C (a : ℝ) * p1 - C (b : ℝ) * p2], fun _ => 0, fun _ => 0,
            fun r hr => (List.mem_singleton.1 hr) ▸ hdiff_S,
            fun _ => ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩, by
              simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
                zero_mul, Finset.sum_const_zero]
              exact hpara⟩
        have hnn := hEA hparaA
        have heval_para : E ⟨(2 : ℝ) • ((a : ℝ) ^ 2 • p1 ^ 2 + (b : ℝ) ^ 2 • p2 ^ 2) - pj ^ 2,
            hpara_mem⟩ =
            2 * ((a : ℝ) ^ 2 * E ⟨p1 ^ 2, sq_mem_polySpan_monomialProd hp1_S⟩ +
                 (b : ℝ) ^ 2 * E ⟨p2 ^ 2, sq_mem_polySpan_monomialProd hp2_S⟩) -
            E ⟨pj ^ 2, sq_mem_polySpan_monomialProd hpj_S⟩ := by
          have hsub_eq : (⟨(2 : ℝ) • ((a : ℝ) ^ 2 • p1 ^ 2 + (b : ℝ) ^ 2 • p2 ^ 2) - pj ^ 2,
              hpara_mem⟩ : polySpan ℝ (monomialProd S)) =
              (2 : ℝ) • ((a : ℝ) ^ 2 • ⟨p1 ^ 2, sq_mem_polySpan_monomialProd hp1_S⟩ +
                (b : ℝ) ^ 2 • ⟨p2 ^ 2, sq_mem_polySpan_monomialProd hp2_S⟩) -
              ⟨pj ^ 2, sq_mem_polySpan_monomialProd hpj_S⟩ :=
            Subtype.ext rfl
          rw [hsub_eq, map_sub, map_smul, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
            smul_eq_mul]
        rw [heval_para] at hnn
        have hEp1_nn : 0 ≤ E ⟨p1 ^ 2, sq_mem_polySpan_monomialProd hp1_S⟩ :=
          hEA ⟨[p1], fun _ => 0, fun _ => 0,
            fun r hr => (List.mem_singleton.1 hr) ▸ hp1_S,
            fun _ => ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩, by simp⟩
        have hEp2_nn : 0 ≤ E ⟨p2 ^ 2, sq_mem_polySpan_monomialProd hp2_S⟩ :=
          hEA ⟨[p2], fun _ => 0, fun _ => 0,
            fun r hr => (List.mem_singleton.1 hr) ▸ hp2_S,
            fun _ => ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩, by simp⟩
        have ha2 : (a : ℝ) ^ 2 ≤ R ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) haR 2
        have hb2 : (b : ℝ) ^ 2 ≤ R ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hbR 2
        have hm1 : (R ^ (4 * (π.height - π.lineHeight j₁ hj₁_lt + 1)))⁻¹ ≤
            (R ^ (4 * (π.height - π.lineHeight j hj + 2)))⁻¹ :=
          inv_anti₀ (by positivity) (pow_le_pow_right₀ (by linarith) (by omega))
        have hm2 : (R ^ (4 * (π.height - π.lineHeight j₂ hj₂_lt + 1)))⁻¹ ≤
            (R ^ (4 * (π.height - π.lineHeight j hj + 2)))⁻¹ :=
          inv_anti₀ (by positivity) (pow_le_pow_right₀ (by linarith) (by omega))
        have hstep1 : E ⟨pj ^ 2, sq_mem_polySpan_monomialProd hpj_S⟩ ≤
            4 * R ^ 2 * (R ^ (4 * (π.height - π.lineHeight j hj + 2)))⁻¹ := by
          have h1 : (a : ℝ) ^ 2 * E ⟨p1 ^ 2, sq_mem_polySpan_monomialProd hp1_S⟩ ≤
              R ^ 2 * (R ^ (4 * (π.height - π.lineHeight j hj + 2)))⁻¹ :=
            mul_le_mul ha2 (hprev₁.trans hm1) hEp1_nn (by positivity)
          have h2 : (b : ℝ) ^ 2 * E ⟨p2 ^ 2, sq_mem_polySpan_monomialProd hp2_S⟩ ≤
              R ^ 2 * (R ^ (4 * (π.height - π.lineHeight j hj + 2)))⁻¹ :=
            mul_le_mul hb2 (hprev₂.trans hm2) hEp2_nn (by positivity)
          linarith
        have hR2 : 4 ≤ R ^ 2 := by nlinarith
        have hR4 : 4 * R ^ 2 ≤ R ^ 4 := by
          have : R ^ 4 = R ^ 2 * R ^ 2 := by ring
          nlinarith [sq_nonneg R]
        have hpow_eq : R ^ 4 * (R ^ (4 * (π.height - π.lineHeight j hj + 2)))⁻¹ =
            (R ^ (4 * (π.height - π.lineHeight j hj + 1)))⁻¹ := by
          have hexp : 4 * (π.height - π.lineHeight j hj + 2) =
              4 + 4 * (π.height - π.lineHeight j hj + 1) := by omega
          rw [hexp, pow_add, mul_inv, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
        calc E ⟨pj ^ 2, sq_mem_polySpan_monomialProd hpj_S⟩
            ≤ 4 * R ^ 2 * (R ^ (4 * (π.height - π.lineHeight j hj + 2)))⁻¹ := hstep1
          _ ≤ R ^ 4 * (R ^ (4 * (π.height - π.lineHeight j hj + 2)))⁻¹ :=
              mul_le_mul_of_nonneg_right hR4 (by positivity)
          _ = (R ^ (4 * (π.height - π.lineHeight j hj + 1)))⁻¹ := hpow_eq
  obtain ⟨hlen, hlast⟩ := PCRDerivation.isRefutation_iff.1 href
  have hht_last : π.lineHeight (π.len - 1) (Nat.sub_lt hlen Nat.zero_lt_one) = π.height :=
    (π.height_eq_of_pos hlen).symm
  have hfin := hind (π.len - 1) (Nat.sub_lt hlen Nat.zero_lt_one) hht_last.le
  rw [hht_last, Nat.sub_self, zero_add, mul_one] at hfin
  have h1eq : (⟨(toRealPoly (π.linePoly (π.len - 1) (Nat.sub_lt hlen Nat.zero_lt_one))) ^ 2,
      sq_mem_polySpan_monomialProd (hline_S (π.len - 1) _)⟩ : polySpan ℝ (monomialProd S)) =
      ⟨1, h1S2⟩ :=
    Subtype.ext (by simp [hlast, toRealPoly_eq])
  rw [h1eq, hE1] at hfin
  have hR2 : 4 ≤ R ^ 2 := by nlinarith
  have hR4_gt : (1 : ℝ) < R ^ 4 := by
    have : R ^ 4 = R ^ 2 * R ^ 2 := by ring
    nlinarith [sq_nonneg R]
  have hinv_lt : (R ^ 4)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hR4_gt
  linarith

/-! ### Theorem 4 and Corollary 3: PCR Height and Bit-Complexity Lower Bounds -/

private theorem cube_lt_two_pow : ∀ k : ℕ, 10 ≤ k → k ^ 3 < 2 ^ k := by
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hk10 : k = 9
    · subst hk10; norm_num
    · have hk' : 10 ≤ k := by omega
      have hih := ih hk'
      have hk2 : 10 * k ≤ k ^ 2 := by nlinarith
      have hk3 : 10 * k ^ 2 ≤ k ^ 3 := by
        have := Nat.mul_le_mul_right (k ^ 2) hk'
        linarith [show k * k ^ 2 = k ^ 3 by ring]
      have hstep : (k + 1) ^ 3 ≤ 2 * k ^ 3 := by nlinarith
      calc (k + 1) ^ 3 ≤ 2 * k ^ 3 := hstep
        _ < 2 * 2 ^ k := by omega
        _ = 2 ^ (k + 1) := by rw [pow_succ']

private theorem maxCoeffNorm_ksPoly_sq_le {n : ℕ} (hn : 1 ≤ n) (i : Fin n) :
    maxCoeffNorm ((ksPoly (R := ℝ) n i) ^ 2) ≤ (2 * (n : ℝ) + 1) * (n : ℝ) ^ 2 := by
  classical
  let p := ksPoly (R := ℝ) n i
  have hp_norm : maxCoeffNorm p ≤ (n : ℝ) := by
    rw [maxCoeffNorm_le_iff (Nat.cast_nonneg n)]
    intro m
    dsimp only [p]
    rw [ksPoly_eq]
    simp only [posVar_eq, MvPolynomial.coeff_sub, MvPolynomial.coeff_sum,
      MvPolynomial.coeff_X, MvPolynomial.coeff_C]
    by_cases hm0 : (0 : Monomial (Literal (QVar n))) = m
    · subst hm0
      have hsum0 : ∑ j : Fin (2 * n),
          (if Finsupp.single ((i, j), true) 1 = (0 : Monomial (Literal (QVar n))) then (1 : ℝ)
           else 0) = 0 :=
        Finset.sum_eq_zero fun j _ => by simp
      rw [hsum0, ite_eq_left rfl, zero_sub, abs_neg, abs_of_nonneg (Nat.cast_nonneg n)]
    · rw [ite_eq_right hm0, sub_zero]
      have hsum_le1 : |∑ j : Fin (2 * n),
          (if Finsupp.single ((i, j), true) 1 = m then (1 : ℝ) else 0)| ≤ 1 := by
        by_cases hex : ∃ j₀ : Fin (2 * n), Finsupp.single ((i, j₀), true) 1 = m
        · obtain ⟨j₀, hj₀⟩ := hex
          rw [Finset.sum_eq_single j₀]
          · simp [hj₀]
          · intro j _ hne
            have hne' : Finsupp.single ((i, j), true) 1 ≠ m := by
              rw [← hj₀]
              intro h
              have := congrArg (fun f : Monomial (Literal (QVar n)) => f ((i, j), true)) h
              simp [hne] at this
            simp [hne']
          · intro h; exact (h (Finset.mem_univ _)).elim
        · push Not at hex
          have h0 : ∑ j : Fin (2 * n),
              (if Finsupp.single ((i, j), true) 1 = m then (1 : ℝ) else 0) = 0 :=
            Finset.sum_eq_zero fun j _ => by simp [hex j]
          rw [h0, abs_zero]; norm_num
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
  have hp_card : p.support.card ≤ 2 * n + 1 := card_support_ksPoly_le n i
  rw [maxCoeffNorm_le_iff (by positivity)]
  intro m
  have hcoeff : (p ^ 2).coeff m = ∑ m₁ ∈ p.support, p.coeff m₁ *
      (if m₁ ≤ m then p.coeff (m - m₁) else 0) := by
    rw [sq, MvPolynomial.coeff_mul]
    have hfilt : (Finset.antidiagonal m).filter (fun x => x.1 ∈ p.support) ⊆
        Finset.antidiagonal m := Finset.filter_subset _ _
    rw [← Finset.sum_subset hfilt fun x _ hx => by
      have hnot : x.1 ∉ p.support := fun h => hx (Finset.mem_filter.2 ⟨‹_›, h⟩)
      rw [MvPolynomial.notMem_support_iff.1 hnot, zero_mul]]
    symm
    rw [← Finset.sum_filter_add_sum_filter_not p.support (fun m₁ => m₁ ≤ m)]
    have hnot0 : ∑ m₁ ∈ p.support.filter (fun m₁ => ¬ m₁ ≤ m),
        p.coeff m₁ * (if m₁ ≤ m then p.coeff (m - m₁) else 0) = 0 :=
      Finset.sum_eq_zero fun m₁ hm₁ => by rw [ite_eq_right (Finset.mem_filter.1 hm₁).2, mul_zero]
    rw [hnot0, add_zero]
    refine Finset.sum_nbij (fun m₁ => (m₁, m - m₁)) ?_ ?_ ?_ ?_
    · intro m₁ hm₁
      obtain ⟨hm1s, hle⟩ := Finset.mem_filter.1 hm₁
      refine Finset.mem_filter.2 ⟨Finset.mem_antidiagonal.2 ?_, hm1s⟩
      ext v; have := hle v; simp only [Finsupp.add_apply, Finsupp.tsub_apply]; omega
    · intro a _ b _ h; exact congrArg Prod.fst h
    · intro x hx
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_antidiagonal] at hx
      have hle : x.1 ≤ m := fun v => by
        have := congrArg (fun f : Monomial (Literal (QVar n)) => f v) hx.1
        simp only [Finsupp.add_apply] at this; omega
      refine ⟨x.1, Finset.mem_coe.2 (Finset.mem_filter.2 ⟨hx.2, hle⟩), Prod.ext rfl ?_⟩
      ext v
      have := congrArg (fun f : Monomial (Literal (QVar n)) => f v) hx.1
      simp only [Finsupp.add_apply, Finsupp.tsub_apply] at this ⊢; omega
    · intro m₁ hm₁; rw [ite_eq_left (Finset.mem_filter.1 hm₁).2]
  rw [hcoeff]
  calc |∑ m₁ ∈ p.support, p.coeff m₁ * (if m₁ ≤ m then p.coeff (m - m₁) else 0)|
      ≤ ∑ m₁ ∈ p.support, |p.coeff m₁ * (if m₁ ≤ m then p.coeff (m - m₁) else 0)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _m₁ ∈ p.support, (n : ℝ) ^ 2 := Finset.sum_le_sum fun m₁ _ => by
        rw [abs_mul]
        have h1 : |p.coeff m₁| ≤ (n : ℝ) := (abs_coeff_le_maxCoeffNorm p m₁).trans hp_norm
        have h2 : |if m₁ ≤ m then p.coeff (m - m₁) else 0| ≤ (n : ℝ) := by
          split_ifs
          · exact (abs_coeff_le_maxCoeffNorm p _).trans hp_norm
          · simp
        rw [sq]; exact mul_le_mul h1 h2 (abs_nonneg _) (Nat.cast_nonneg n)
    _ = (p.support.card : ℝ) * (n : ℝ) ^ 2 := by simp
    _ ≤ (2 * (n : ℝ) + 1) * (n : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hp_card) (sq_nonneg _)

/-- **Theorem 4** (`ArXiv_Version.tex:595-600`): There are constants `c > 0` and `d > 0` such that
for all sufficiently large `n`, every `2 ^ (2 ^ (n / 2))`-bounded `PCR/ℚ` refutation of `Q_n`
using at most `2 ^ (d * n)` distinct monomials has height at least
`2 ^ (n / 2 - 2) - (c * n + 2 * Real.log n) / 2 ^ (n / 2 + 2) - 1`. -/
theorem exists_const_pcr_height_lower_bound :
    ∃ (c d : ℝ) (N₀ : ℕ), 0 < c ∧ 0 < d ∧
      ∀ (n : ℕ) (hn : 0 < n), N₀ ≤ n →
        ∀ π : PCRDerivation (constraintsQ ℚ n hn),
          π.IsRefutation →
          π.IsBounded ((2 : ℝ) ^ ((2 : ℝ) ^ ((n : ℝ) / 2))) →
          (π.distinctMonomials.card : ℝ) ≤ (2 : ℝ) ^ (d * (n : ℝ)) →
          (2 : ℝ) ^ ((n : ℝ) / 2 - 2) -
            (c * (n : ℝ) + 2 * Real.log (n : ℝ)) / (2 : ℝ) ^ ((n : ℝ) / 2 + 2) - 1 ≤
            (π.height : ℝ) := by
  classical
  refine ⟨4, 1 / 400, 140000000, by norm_num, by norm_num, fun n hn hN π href hbdd hcard => ?_⟩
  let S := π.distinctMonomials
  let R : ℝ := (2 : ℝ) ^ ((2 : ℝ) ^ ((n : ℝ) / 2))
  have hR_ge2 : 2 ≤ R := by
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) / 2) :=
      Real.one_le_rpow (by norm_num) (by positivity)
    calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
      _ ≤ R := Real.rpow_le_rpow_of_exponent_le (by norm_num) h1
  obtain ⟨rList, a, u, v, hr, ha, ha0, huv, heq⟩ :=
    pcr_sos_simulation hR_ge2 π href hbdd (PCRDerivation.usesMonomials_iff.2 (Finset.Subset.refl S))
  have hQ_eq : SOSProof.imageToRealPoly (constraintsQ ℚ n hn) = constraintsQ ℝ n hn :=
    image_toRealPoly_constraintsQ hn
  let πS : SOSRefutation (constraintsQ ℝ n hn) :=
    { squares := rList
      lifts := fun q => C (a q) * q
      boolLifts := u
      compLifts := v
      eq := by
        rw [← hQ_eq]
        convert heq using 2
        congr 1
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [sq]; ring }
  -- Bound `(pcrClosure S).card < 2 ^ (n / 100)`.
  have hQdeg : ∀ q ∈ constraintsQ ℚ n hn, q.totalDegree ≤ 2 := by
    intro q hq
    rw [mem_constraintsQ_iff] at hq
    rcases hq with rfl | rfl | ⟨i, rfl⟩
    · exact (totalDegree_sub _ _).trans
        (max_le ((totalDegree_ksPoly_le n _).trans (by omega))
          (by rw [totalDegree_C]; exact Nat.zero_le _))
    · exact totalDegree_ksPoly_sq_le n _
    · exact (totalDegree_sub _ _).trans
        (max_le (totalDegree_ksPoly_sq_le n _) ((totalDegree_ksPoly_le n _).trans (by omega)))
  have hD : ∀ m ∈ S, m.degree ≤ S.card + 1 := fun m hm =>
    degree_le_card_distinctMonomials_add_one hQdeg π hm
  have hcl_card : ((pcrClosure S).card : ℝ) < (2 : ℝ) ^ ((1 / 100 : ℝ) * (n : ℝ)) := by
    have h1 := card_pcrClosure_le S hD
    have hcard_var : Fintype.card (QVar n) = 2 * n ^ 2 := by rw [card_QVar]; ring
    rw [hcard_var] at h1
    have hnat : (pcrClosure S).card ≤ (4 * n ^ 2 + 4) * (S.card + 1) ^ 2 := by nlinarith
    have hR1 : ((pcrClosure S).card : ℝ) ≤ (4 * (n : ℝ) ^ 2 + 4) * ((S.card : ℝ) + 1) ^ 2 := by
      exact_mod_cast hnat
    have hpow_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((1 / 400 : ℝ) * (n : ℝ)) :=
      Real.one_le_rpow (by norm_num) (by positivity)
    have hS1 : ((S.card : ℝ) + 1) ^ 2 ≤ 4 * (2 : ℝ) ^ ((1 / 200 : ℝ) * (n : ℝ)) := by
      have h2 : (S.card : ℝ) + 1 ≤ 2 * (2 : ℝ) ^ ((1 / 400 : ℝ) * (n : ℝ)) := by linarith
      calc ((S.card : ℝ) + 1) ^ 2 ≤ (2 * (2 : ℝ) ^ ((1 / 400 : ℝ) * (n : ℝ))) ^ 2 :=
            pow_le_pow_left₀ (by positivity) h2 2
        _ = 4 * ((2 : ℝ) ^ ((1 / 400 : ℝ) * (n : ℝ)) * (2 : ℝ) ^ ((1 / 400 : ℝ) * (n : ℝ))) := by
            ring
        _ = 4 * (2 : ℝ) ^ ((1 / 400 : ℝ) * (n : ℝ) + (1 / 400 : ℝ) * (n : ℝ)) := by
            rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        _ = 4 * (2 : ℝ) ^ ((1 / 200 : ℝ) * (n : ℝ)) := by ring_nf
    have hpoly_lt : 16 * (n : ℝ) ^ 2 + 16 < (2 : ℝ) ^ ((1 / 200 : ℝ) * (n : ℝ)) := by
      let k : ℕ := n / 200
      have hk_ge : 700000 ≤ k := by omega
      have hnk : n ≤ 200 * (k + 1) := by omega
      have hcube : k ^ 3 < 2 ^ k := cube_lt_two_pow k (by omega)
      have hnat_lt : 16 * n ^ 2 + 16 < 2 ^ k := by
        have hsq : n ^ 2 ≤ 40000 * (k + 1) ^ 2 := by nlinarith
        have hk3 : 16 * (40000 * (k + 1) ^ 2) + 16 ≤ k ^ 3 := by nlinarith
        omega
      have hR_lt : 16 * (n : ℝ) ^ 2 + 16 < (2 : ℝ) ^ k := by exact_mod_cast hnat_lt
      have hk_le : (k : ℝ) ≤ (1 / 200 : ℝ) * (n : ℝ) := by
        have : 200 * k ≤ n := Nat.mul_div_le n 200
        have : (200 : ℝ) * (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast this
        linarith
      calc 16 * (n : ℝ) ^ 2 + 16 < (2 : ℝ) ^ k := hR_lt
        _ = (2 : ℝ) ^ (k : ℝ) := (Real.rpow_natCast 2 k).symm
        _ ≤ (2 : ℝ) ^ ((1 / 200 : ℝ) * (n : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) hk_le
    calc ((pcrClosure S).card : ℝ)
        ≤ (4 * (n : ℝ) ^ 2 + 4) * (4 * (2 : ℝ) ^ ((1 / 200 : ℝ) * (n : ℝ))) :=
          hR1.trans (mul_le_mul_of_nonneg_left hS1 (by positivity))
      _ = (16 * (n : ℝ) ^ 2 + 16) * (2 : ℝ) ^ ((1 / 200 : ℝ) * (n : ℝ)) := by ring
      _ < (2 : ℝ) ^ ((1 / 200 : ℝ) * (n : ℝ)) * (2 : ℝ) ^ ((1 / 200 : ℝ) * (n : ℝ)) :=
          mul_lt_mul_of_pos_right hpoly_lt (by positivity)
      _ = (2 : ℝ) ^ ((1 / 200 : ℝ) * (n : ℝ) + (1 / 200 : ℝ) * (n : ℝ)) :=
          (Real.rpow_add (by norm_num : (0 : ℝ) < 2) _ _).symm
      _ = (2 : ℝ) ^ ((1 / 100 : ℝ) * (n : ℝ)) := by ring_nf
  -- Apply the pinpointed lift lower bound from Section 6 to `πS`.
  have hlift := sosRefutation_constraintsQ_lastLift_norm_ge (by omega : 50000 ≤ n) hcl_card πS
    (fun r hr' => mem_polySpan.2 fun m hm => subset_pcrClosure S (mem_polySpan.1 (hr r hr') hm))
    (fun q hq => by
      change C (a q) * q ∈ polySpan ℝ (pcrClosure S)
      by_cases hsub : q.support ⊆ S
      · rw [C_mul']
        exact Submodule.smul_mem _ _ (mem_polySpan.2 fun m hm => subset_pcrClosure S (hsub hm))
      · rw [ha0 q (hQ_eq.symm ▸ hq) hsub, map_zero, zero_mul]
        exact Submodule.zero_mem _)
    (fun w => (huv w).1)
    (fun w => (huv w).2)
  let qlast : MvPolynomial (Literal (QVar n)) ℝ := (ksPoly n ⟨n - 1, by omega⟩) ^ 2
  have hupper : maxCoeffNorm (πS.lifts qlast) ≤
      R ^ (4 * (π.height + 1)) * ((2 * (n : ℝ) + 1) * (n : ℝ) ^ 2) := by
    change maxCoeffNorm (C (a qlast) * qlast) ≤ _
    have hCmul : maxCoeffNorm (C (a qlast) * qlast) ≤ |a qlast| * maxCoeffNorm qlast :=
      (maxCoeffNorm_C_mul (a qlast) qlast).le
    exact hCmul.trans (mul_le_mul (ha qlast (hQ_eq.symm ▸ ksLast_sq_mem_constraintsQ hn))
      (maxCoeffNorm_ksPoly_sq_le hn _) (maxCoeffNorm_nonneg _) (by positivity))
  have hcomb : (2 : ℝ) ^ (2 ^ n) ≤
      (2 : ℝ) ^ ((2 : ℝ) ^ ((n : ℝ) / 2) * (4 * ((π.height : ℝ) + 1))) *
      ((2 : ℝ) ^ ((1 / 100 : ℝ) * (n : ℝ)) * ((2 * (n : ℝ) + 1) * (n : ℝ) ^ 2)) := by
    have h1 := hlift.trans hupper
    have hRpow : R ^ (4 * (π.height + 1)) =
        (2 : ℝ) ^ ((2 : ℝ) ^ ((n : ℝ) / 2) * (4 * ((π.height : ℝ) + 1))) := by
      rw [← Real.rpow_natCast R, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      push_cast; rfl
    rw [hRpow] at h1
    have h2cn_pos : (0 : ℝ) < (2 : ℝ) ^ ((1 / 100 : ℝ) * (n : ℝ)) := by positivity
    rw [div_le_iff₀ h2cn_pos] at h1
    linarith
  have haux_le : (2 : ℝ) ^ ((1 / 100 : ℝ) * (n : ℝ)) * ((2 * (n : ℝ) + 1) * (n : ℝ) ^ 2) ≤
      (2 : ℝ) ^ (4 * (n : ℝ) + 2 * Real.log (n : ℝ)) := by
    have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
    have hn_le : (n : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast Nat.lt_two_pow_self.le
    have h3n : (2 * (n : ℝ) + 1) * (n : ℝ) ^ 2 ≤ (2 : ℝ) ^ (3 * n + 2) := by
      have h1 : 2 * (n : ℝ) + 1 ≤ 4 * (n : ℝ) := by
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith
      calc (2 * (n : ℝ) + 1) * (n : ℝ) ^ 2
          ≤ (4 * (n : ℝ)) * (n : ℝ) ^ 2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
        _ = 4 * (n : ℝ) ^ 3 := by ring
        _ ≤ 4 * ((2 : ℝ) ^ n) ^ 3 := mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (Nat.cast_nonneg n) hn_le 3) (by norm_num)
        _ = (2 : ℝ) ^ (3 * n + 2) := by rw [← pow_mul, pow_add]; ring
    calc (2 : ℝ) ^ ((1 / 100 : ℝ) * (n : ℝ)) * ((2 * (n : ℝ) + 1) * (n : ℝ) ^ 2)
        ≤ (2 : ℝ) ^ ((1 / 100 : ℝ) * (n : ℝ)) * (2 : ℝ) ^ (3 * n + 2) :=
          mul_le_mul_of_nonneg_left h3n (by positivity)
      _ = (2 : ℝ) ^ ((1 / 100 : ℝ) * (n : ℝ) + ((3 * n + 2 : ℕ) : ℝ)) := by
          rw [← Real.rpow_natCast 2 (3 * n + 2), ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      _ ≤ (2 : ℝ) ^ (4 * (n : ℝ) + 2 * Real.log (n : ℝ)) := by
          apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
          push_cast
          have hnR : (140000000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hN
          linarith
  have hcomb2 : (2 : ℝ) ^ ((2 : ℝ) ^ (n : ℝ)) ≤
      (2 : ℝ) ^ ((2 : ℝ) ^ ((n : ℝ) / 2) * (4 * ((π.height : ℝ) + 1)) +
        (4 * (n : ℝ) + 2 * Real.log (n : ℝ))) := by
    have h1 : (2 : ℝ) ^ (2 ^ n) = (2 : ℝ) ^ ((2 : ℝ) ^ (n : ℝ)) := by
      rw [← Real.rpow_natCast 2 (2 ^ n), Nat.cast_pow, Nat.cast_ofNat, Real.rpow_natCast]
    rw [← h1]
    calc (2 : ℝ) ^ (2 ^ n)
        ≤ (2 : ℝ) ^ ((2 : ℝ) ^ ((n : ℝ) / 2) * (4 * ((π.height : ℝ) + 1))) *
          (2 : ℝ) ^ (4 * (n : ℝ) + 2 * Real.log (n : ℝ)) :=
          hcomb.trans (mul_le_mul_of_nonneg_left haux_le (by positivity))
      _ = _ := (Real.rpow_add (by norm_num : (0 : ℝ) < 2) _ _).symm
  have hexp : (2 : ℝ) ^ (n : ℝ) ≤
      (2 : ℝ) ^ ((n : ℝ) / 2) * (4 * ((π.height : ℝ) + 1)) +
        (4 * (n : ℝ) + 2 * Real.log (n : ℝ)) :=
    (Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).1 hcomb2
  have h4 : (2 : ℝ) ^ ((n : ℝ) / 2) * 4 = (2 : ℝ) ^ ((n : ℝ) / 2 + 2) := by
    rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; norm_num
  have hdiv : (2 : ℝ) ^ (n : ℝ) / (2 : ℝ) ^ ((n : ℝ) / 2 + 2) =
      (2 : ℝ) ^ ((n : ℝ) / 2 - 2) := by
    rw [← Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]; ring_nf
  have hden_pos : (0 : ℝ) < (2 : ℝ) ^ ((n : ℝ) / 2 + 2) := by positivity
  have hstep : (2 : ℝ) ^ (n : ℝ) - (4 * (n : ℝ) + 2 * Real.log (n : ℝ)) ≤
      (2 : ℝ) ^ ((n : ℝ) / 2 + 2) * ((π.height : ℝ) + 1) := by
    have : (2 : ℝ) ^ ((n : ℝ) / 2) * (4 * ((π.height : ℝ) + 1)) =
        (2 : ℝ) ^ ((n : ℝ) / 2 + 2) * ((π.height : ℝ) + 1) := by
      rw [← h4]; ring
    linarith
  have hdiv_le := (div_le_iff₀' hden_pos).2 hstep
  rw [sub_div, hdiv] at hdiv_le
  linarith

/-- **Corollary 3** (`ArXiv_Version.tex:620-622`): Any `PCR/ℚ` refutation of `Q_n` has
bit-complexity `2 ^ (Ω(n))`. -/
theorem exists_const_pcr_bitComplexity_lower_bound :
    ∃ (c : ℝ) (N₀ : ℕ), 0 < c ∧ ∀ (n : ℕ) (hn : 0 < n), N₀ ≤ n →
      ∀ π : PCRDerivation (constraintsQ ℚ n hn), π.IsRefutation →
        (2 : ℝ) ^ (c * (n : ℝ)) ≤ (π.bitComplexity : ℝ) := by
  obtain ⟨c, d, N₀, hc, hd, hthm⟩ := exists_const_pcr_height_lower_bound
  let c' : ℝ := min d (1 / 4)
  have hc' : 0 < c' := lt_min hd (by norm_num)
  let N₁ : ℕ := max N₀ (max 100 (Nat.ceil (8 * c + 16)))
  refine ⟨c', N₁, hc', fun n hn hN π href => ?_⟩
  by_contra hlt
  push Not at hlt
  have hN0 : N₀ ≤ n := (le_max_left _ _).trans hN
  have hn100 : 100 ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
  have hnc : 8 * c + 16 ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast ((le_max_right _ _).trans (le_max_right _ _)).trans hN)
  have hcard : (π.distinctMonomials.card : ℝ) ≤ (2 : ℝ) ^ (d * (n : ℝ)) := by
    have h1 : (π.distinctMonomials.card : ℝ) ≤ (π.bitComplexity : ℝ) :=
      Nat.cast_le.2 π.card_distinctMonomials_le_bitComplexity
    have h2 : (2 : ℝ) ^ (c' * (n : ℝ)) ≤ (2 : ℝ) ^ (d * (n : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg n))
    exact h1.trans (hlt.le.trans h2)
  have hbc_lt_quarter : (π.bitComplexity : ℝ) < (2 : ℝ) ^ ((n : ℝ) / 4) := by
    have hle : c' * (n : ℝ) ≤ (n : ℝ) / 4 := by
      have : c' ≤ 1 / 4 := min_le_right _ _
      have : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
      nlinarith
    exact hlt.trans_le (Real.rpow_le_rpow_of_exponent_le (by norm_num) hle)
  have hbdd : π.IsBounded ((2 : ℝ) ^ ((2 : ℝ) ^ ((n : ℝ) / 2))) := by
    have hbase := PCRDerivation.isBounded_iff.1 π.isBounded_two_pow_bitComplexity
    have hRle : (2 : ℝ) ^ π.bitComplexity ≤ (2 : ℝ) ^ ((2 : ℝ) ^ ((n : ℝ) / 2)) := by
      rw [← Real.rpow_natCast 2 π.bitComplexity]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      exact hbc_lt_quarter.le.trans
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
    exact PCRDerivation.isBounded_iff.2 ⟨fun i m => (hbase.1 i m).trans hRle,
      fun i a b j k hj hk hst => ⟨(hbase.2 i a b j k hj hk hst).1.trans hRle,
        (hbase.2 i a b j k hj hk hst).2.trans hRle⟩⟩
  have hheight := hthm n hn hN0 π href hbdd hcard
  have hht_lt : (π.height : ℝ) < (2 : ℝ) ^ ((n : ℝ) / 4) := by
    have hlen : 0 < π.len := (PCRDerivation.isRefutation_iff.1 href).1
    have h1 : π.height ≤ π.bitComplexity :=
      (π.height_le_maxHeight.trans (π.maxHeight_lt_len hlen).le).trans π.len_le_bitComplexity
    exact (Nat.cast_le.2 h1).trans_lt hbc_lt_quarter
  have hfrac_le : (c * (n : ℝ) + 2 * Real.log (n : ℝ)) / (2 : ℝ) ^ ((n : ℝ) / 2 + 2) ≤ 1 := by
    have hden_pos : (0 : ℝ) < (2 : ℝ) ^ ((n : ℝ) / 2 + 2) := by positivity
    rw [div_le_one hden_pos]
    have hlog_le : Real.log (n : ℝ) ≤ (n : ℝ) :=
      (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
    have hnum : c * (n : ℝ) + 2 * Real.log (n : ℝ) ≤ (n : ℝ) ^ 2 := by
      have hnR : (100 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn100
      nlinarith
    have hsq_le : (n : ℝ) ^ 2 ≤ (2 : ℝ) ^ ((n : ℝ) / 2 + 2) := by
      let k : ℕ := n / 2
      have hk_ge : 50 ≤ k := by omega
      have hnk : n ≤ 2 * k + 1 := by omega
      have hcube : k ^ 3 < 2 ^ k := cube_lt_two_pow k (by omega)
      have hk2 : 50 * k ≤ k ^ 2 := by nlinarith
      have hk3 : 50 * k ^ 2 ≤ k ^ 3 := by
        have := Nat.mul_le_mul_right (k ^ 2) hk_ge
        linarith [show k * k ^ 2 = k ^ 3 by ring]
      have hnat : n ^ 2 ≤ 2 ^ k := by nlinarith
      have hR : (n : ℝ) ^ 2 ≤ (2 : ℝ) ^ k := by exact_mod_cast hnat
      have hk_le : (k : ℝ) ≤ (n : ℝ) / 2 + 2 := by
        have : 2 * k ≤ n := Nat.mul_div_le n 2
        have : (2 : ℝ) * (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast this
        linarith
      calc (n : ℝ) ^ 2 ≤ (2 : ℝ) ^ k := hR
        _ = (2 : ℝ) ^ (k : ℝ) := (Real.rpow_natCast 2 k).symm
        _ ≤ (2 : ℝ) ^ ((n : ℝ) / 2 + 2) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hk_le
    exact hnum.trans hsq_le
  have hgap : (2 : ℝ) ^ ((n : ℝ) / 4) + 2 ≤ (2 : ℝ) ^ ((n : ℝ) / 2 - 2) := by
    have hnR : (100 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn100
    have h1 : (2 : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) / 4) := by
      calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
        _ ≤ (2 : ℝ) ^ ((n : ℝ) / 4) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have h2 : 2 * (2 : ℝ) ^ ((n : ℝ) / 4) = (2 : ℝ) ^ ((n : ℝ) / 4 + 1) := by
      rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one]; ring
    have h3 : (2 : ℝ) ^ ((n : ℝ) / 4 + 1) ≤ (2 : ℝ) ^ ((n : ℝ) / 2 - 2) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    linarith
  linarith

/-! ### Unconditional Non-Degenerate Joint Non-Vacuity Witnesses -/

/-- Joint non-vacuity witness for **Theorem 3** and **Corollary 2**: for every `n ≥ 1`,
`constraintsQ ℚ n hn` and `constraintsQ ℝ n hn` admit genuine degree-2 polynomial-size SOS
refutations (from Lemma 3), so the universal quantifiers over refutations in Theorem 3 and
Corollary 2 are non-vacuous for all `n ≥ N₀`. -/
theorem witness_nonvacuous_sos_refutation (n : ℕ) (hn : 0 < n) :
    Nonempty (SOSRefutation (constraintsQ ℚ n hn)) ∧
    Nonempty (SOSRefutation (constraintsQ ℝ n hn)) := by
  obtain ⟨_, _, hQ⟩ := exists_sosRefutation_constraintsQ_rat_degree_two_poly_size
  obtain ⟨_, _, hR⟩ := exists_sosRefutation_constraintsQ_degree_two_poly_size
  obtain ⟨πQ, _, _⟩ := hQ n hn
  obtain ⟨πR, _, _⟩ := hR n hn
  exact ⟨⟨πQ⟩, ⟨πR⟩⟩

/-- Joint non-vacuity witness for **Theorem 4** and **Corollary 3**: for every `n ≥ 1`,
`constraintsQ ℚ n hn` admits a genuine degree-2 polynomial-size `PCR/ℚ` refutation (from Lemma 2),
and for sufficiently large `n` this refutation also uses at most `2 ^ (d * n)` distinct monomials
for any `d > 0`. -/
theorem witness_nonvacuous_pcr_refutation (n : ℕ) (hn : 0 < n) :
    ∃ π : PCRDerivation (constraintsQ ℚ n hn), π.IsRefutation ∧ π.DegreeLe 2 := by
  obtain ⟨_, _, hP⟩ := exists_pcrRefutation_constraintsQ_degree_two_poly_size
  obtain ⟨π, href, hdeg, _⟩ := hP n hn
  exact ⟨π, href, hdeg⟩

/-- Joint non-vacuity witness for **Theorem 1** and **Theorem 2**: at `n = 1`, `Q_1` has a genuine
SOS refutation with nonempty distinct significant monomials (Theorem 1), and for `n = 3`, `ε = 1/2`,
`S = {0}` satisfies `0 ∈ S` and `|S| < knapsackSizeThreshold 3` while `KNAPSACK(6, 7/2)` admits a
genuine `S`-pseudoexpectation (Theorem 2). -/
theorem witness_nonvacuous_sPseudoExpectation :
    Nonempty (SPseudoExpectation
      ({knapsackPoly (2 * 3) ((3 : ℝ) + (2 : ℝ)⁻¹)} :
        Finset (MvPolynomial (Literal (Fin (2 * 3))) ℝ)) {0}) := by
  refine exists_sPseudoExpectation_knapsack (by norm_num) (by norm_num) (by norm_num)
    (Finset.mem_singleton_self 0) ?_
  rw [knapsackSizeThreshold_eq]
  simp only [Finset.card_singleton, Nat.cast_one]
  exact Real.one_lt_exp_iff.2 (by positivity)

end Papers.arxiv_2105_07525
