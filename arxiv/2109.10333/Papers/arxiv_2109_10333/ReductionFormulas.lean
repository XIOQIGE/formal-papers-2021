module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Lampis, Valia Mitsou, "Fine-grained
   Meta-Theorems for Vertex Integrity", arXiv:2109.10333, https://arxiv.org/abs/2109.10333, DOI:
   https://doi.org/10.46298/lmcs-20(4:18)2024. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/


public import Papers.arxiv_2109_10333.ReductionGraph

/-!
# Section 4 FO Formulas and Semantics (`lem:reduction` Properties 3–5)

This module defines the FO formulas `φ_W`, `φ_{Y1}`, `φ_{Y2}`, `φ_S`, `φ_{WY}`, and `φ_{adj}`
from Section 4 of Lampis and Mitsou, *Fine-grained Meta-Theorems for Vertex Integrity*
(`arXiv:2109.10333`, LMCS 2024, `vimeta.tex:797-843`) and proves Properties 3, 4, and 5 of
Lemma `lem:reduction`, together with the counterexample `literal_phiS_contains_leaves`.

## Main definitions

* `phiAtLeastLeaves`, `phiHasDegOne`: leaf-counting and degree-1 FO helper formulas.
* `phiS`, `phiW`, `phiY1`, `phiY2`: FO formulas defining `S`, `W`, `Y¹`, and `Y²`.
* `phiSLiteral`: literal `¬ φ_1(x_1)` formula from `vimeta.tex:808` (for counterexample).
* `phiWYAlpha`, `phiWY`, `phiAdj`: FO formulas for `W_i`–`Y_j^α` matching and `G`-adjacency.

## Main results

* `literal_phiS_contains_leaves`: counterexample showing `¬ φ_1(x_1)` accepts all leaf vertices.
* `models_phiW`, `models_phiY1`, `models_phiY2`, `models_phiS`: Property 3 of Lemma `lem:reduction`.
* `models_phiWY`: Property 4 of Lemma `lem:reduction`.
* `models_phiAdj`: Property 5 of Lemma `lem:reduction`.
-/

public section

namespace Papers.arxiv_2109_10333

open Triplet MSOFormula

private theorem updateLabel_eq_mk {V : Type*} (T : Triplet V) (i : ℕ) (v : V) :
    T.updateLabel i v = ⟨T.graph, Function.update T.label i (some v), T.color⟩ := by
  ext <;> simp

/-! ### FO Formulas of Lemma `lem:reduction` (`vimeta.tex:797-843`) -/

/-- Helper: FO formula expressing that `v` has at least `c` distinct degree-1 neighbors (leaves)
attached to it (`vimeta.tex:803-807`), using bound variables `base, …, base + c`. -/
@[expose] def phiAtLeastLeaves (c : ℕ) (v : AtomTerm) (base : ℕ) : MSOFormula :=
  let body :=
    and
      (conjList ((List.range c).map fun r ↦ adj (.var (base + r)) v))
      (and
        (conjList ((List.range c).flatMap fun r ↦
          ((List.range c).filter fun s ↦ r < s).map fun s ↦
            ne (.var (base + r)) (.var (base + s))))
        (forallV (base + c) (or (eq (.var (base + c)) v)
            (conjList ((List.range c).map fun r ↦ neg (adj (.var (base + c)) (.var (base + r))))))))
  (List.range c).foldr (fun r acc ↦ existsV (base + r) acc) body

/-- FO formula expressing that `v` has degree exactly `1`
(`∃ x_b. x_b ~ v ∧ ∀ x_{b+1}. x_{b+1} ~ v → x_{b+1} = x_b`). -/
@[expose] def phiHasDegOne (v : AtomTerm) (base : ℕ) : MSOFormula :=
  existsV base
    (and (adj (.var base) v)
      (forallV (base + 1) (imp (adj (.var (base + 1)) v) (eq (.var (base + 1)) (.var base)))))

/-- Repaired FO formula `φ_S(x_1)` (`vimeta.tex:808`): `v` has `0` leaves attached and does not
have degree `1` (the paper's literal `¬ φ_1(x_1)` also accepts all leaf vertices). -/
@[expose] def phiS (v : AtomTerm) (base : ℕ) : MSOFormula :=
  and (neg (phiAtLeastLeaves 1 v base)) (neg (phiHasDegOne v (base + 2)))

/-- Paper's literal FO formula `φ_S^{lit}(x_1) := ¬ φ_1(x_1)` (`vimeta.tex:808`), retained to prove
the compiling counterexample in `## Formalization Notes`. -/
@[expose] def phiSLiteral (v : AtomTerm) (base : ℕ) : MSOFormula :=
  neg (phiAtLeastLeaves 1 v base)

/-- FO formula `φ_W(x_1)` (`vimeta.tex:808-809`): `v` has exactly `1` leaf attached. -/
@[expose] def phiW (v : AtomTerm) (base : ℕ) : MSOFormula :=
  and (phiAtLeastLeaves 1 v base) (neg (phiAtLeastLeaves 2 v (base + 2)))

/-- FO formula `φ_{Y1}(x_1)` (`vimeta.tex:809`): `v` has exactly `2` leaves attached. -/
@[expose] def phiY1 (v : AtomTerm) (base : ℕ) : MSOFormula :=
  and (phiAtLeastLeaves 2 v base) (neg (phiAtLeastLeaves 3 v (base + 3)))

/-- FO formula `φ_{Y2}(x_1)` (`vimeta.tex:810`): `v` has exactly `3` leaves attached. -/
@[expose] def phiY2 (v : AtomTerm) (base : ℕ) : MSOFormula :=
  and (phiAtLeastLeaves 3 v base) (neg (phiAtLeastLeaves 4 v (base + 4)))

/-- FO formula `φ_{WYα}(x_1, x_2)` (`vimeta.tex:815-819`, repairing the `φ_{Y1}(x_4)` typo in
`vimeta.tex:817` to `φ_{Yα}(x_4)`): `v₁ ∈ W_i`, `v₂ ∈ Y_j^α`, and every vertex in `W_i` shares its
`S`-neighborhood with some vertex in `Y_j^α`. -/
@[expose] def phiWYAlpha (useY2 : Bool) (v₁ v₂ : AtomTerm) (base : ℕ) : MSOFormula :=
  let phiY := if useY2 then phiY2 else phiY1
  and (phiW v₁ (base + 10))
    (and (phiY v₂ (base + 20))
      (forallV base
        (or (neg (phiW (.var base) (base + 30)))
          (or (and (neg (adj (.var base) v₁)) (neg (eq (.var base) v₁))) (existsV (base + 1)
              (and (phiY (.var (base + 1)) (base + 40))
                (and (or (adj (.var (base + 1)) v₂) (eq (.var (base + 1)) v₂))
                  (forallV (base + 2) (imp (phiS (.var (base + 2)) (base + 50))
                      (iff (adj (.var (base + 2)) (.var base))
                        (adj (.var (base + 2)) (.var (base + 1)))))))))))))

/-- FO formula `φ_{WY}(x_1, x_2) := φ_{WY1}(x_1, x_2) ∨ φ_{WY2}(x_1, x_2)` (`vimeta.tex:812`). -/
@[expose] def phiWY (v₁ v₂ : AtomTerm) (base : ℕ) : MSOFormula :=
  or (phiWYAlpha false v₁ v₂ base) (phiWYAlpha true v₁ v₂ (base + 60))

/-- FO formula `φ_{adj}(x_1, x_2)` (`vimeta.tex:831-835`, with intended quantifier scoping). -/
@[expose] def phiAdj (v₁ v₂ : AtomTerm) (base : ℕ) : MSOFormula :=
  and (phiW v₁ (base + 10))
    (and (phiW v₂ (base + 20))
      (existsV base
        (existsV (base + 1) (and
            (or (and (phiY1 (.var base) (base + 30)) (phiY2 (.var (base + 1)) (base + 40)))
              (and (phiY1 (.var (base + 1)) (base + 50)) (phiY2 (.var base) (base + 60))))
            (and (phiWY v₁ (.var base) (base + 70))
              (and (phiWY v₂ (.var (base + 1)) (base + 200)) (existsV (base + 2)
                  (and (neg (phiS (.var (base + 2)) (base + 330)))
                    (and (adj (.var base) (.var (base + 2)))
                      (adj (.var (base + 1)) (.var (base + 2))))))))))))

theorem phiS_eq (v : AtomTerm) (b : ℕ) :
    phiS v b = and (neg (phiAtLeastLeaves 1 v b)) (neg (phiHasDegOne v (b + 2))) := rfl
theorem phiW_eq (v : AtomTerm) (b : ℕ) :
    phiW v b = and (phiAtLeastLeaves 1 v b) (neg (phiAtLeastLeaves 2 v (b + 2))) := rfl
theorem phiY1_eq (v : AtomTerm) (b : ℕ) :
    phiY1 v b = and (phiAtLeastLeaves 2 v b) (neg (phiAtLeastLeaves 3 v (b + 3))) := rfl
theorem phiY2_eq (v : AtomTerm) (b : ℕ) :
    phiY2 v b = and (phiAtLeastLeaves 3 v b) (neg (phiAtLeastLeaves 4 v (b + 4))) := rfl
theorem phiWY_eq (v₁ v₂ : AtomTerm) (b : ℕ) :
    phiWY v₁ v₂ b = or (phiWYAlpha false v₁ v₂ b) (phiWYAlpha true v₁ v₂ (b + 60)) := rfl
theorem phiWYAlpha_eq (u : Bool) (v₁ v₂ : AtomTerm) (b : ℕ) :
    phiWYAlpha u v₁ v₂ b =
      let pY := if u then phiY2 else phiY1
      and (phiW v₁ (b + 10)) (and (pY v₂ (b + 20)) (forallV b (or (neg (phiW (.var b) (b + 30)))
        (or (and (neg (adj (.var b) v₁)) (neg (eq (.var b) v₁)))
          (existsV (b + 1) (and (pY (.var (b + 1)) (b + 40))
            (and (or (adj (.var (b + 1)) v₂) (eq (.var (b + 1)) v₂))
              (forallV (b + 2) (imp (phiS (.var (b + 2)) (b + 50))
                (MSOFormula.iff (adj (.var (b + 2)) (.var b))
                  (adj (.var (b + 2)) (.var (b + 1))))))))))))) := rfl
theorem phiAdj_eq (v₁ v₂ : AtomTerm) (b : ℕ) :
    phiAdj v₁ v₂ b =
      and (phiW v₁ (b + 10)) (and (phiW v₂ (b + 20)) (existsV b (existsV (b + 1) (and
        (or (and (phiY1 (.var b) (b + 30)) (phiY2 (.var (b + 1)) (b + 40)))
          (and (phiY1 (.var (b + 1)) (b + 50)) (phiY2 (.var b) (b + 60))))
        (and (phiWY v₁ (.var b) (b + 70)) (and (phiWY v₂ (.var (b + 1)) (b + 200))
          (existsV (b + 2) (and (neg (phiS (.var (b + 2)) (b + 330)))
            (and (adj (.var b) (.var (b + 2))) (adj (.var (b + 1)) (.var (b + 2)))))))))))) := rfl

/-! ### Substitutions and Exact Semantics of Leaf-Counting -/

/-- Helper: substituting a sequence of fresh variables `base, …, base + c - 1` by constants. -/
private def substVRange (base : ℕ) : ℕ → MSOFormula → MSOFormula
  | 0, φ => φ
  | c + 1, φ => (substVRange base c φ).substV (base + c) (base + c)

/-- Helper: updating a labeling on indices `base, …, base + c - 1` by `f : Fin c → V`. -/
private def updateLabelRange {V : Type*} (T : Triplet V) (base : ℕ) :
    ∀ (c : ℕ), (Fin c → V) → Triplet V
  | 0, _ => T
  | c + 1, f =>
    (updateLabelRange T base c (fun i ↦ f i.castSucc)).updateLabel (base + c) (f (Fin.last c))

private theorem updateLabelRange_graph {V : Type*} (T : Triplet V) (base c : ℕ) (f : Fin c → V) :
    (updateLabelRange T base c f).graph = T.graph := by
  induction c with
  | zero => rfl
  | succ c ih => exact ih _

private theorem updateLabelRange_label_of_lt {V : Type*} (T : Triplet V) (base c : ℕ)
    (f : Fin c → V) {t : ℕ} (ht : t < base) :
    (updateLabelRange T base c f).label t = T.label t := by
  induction c with
  | zero => rfl
  | succ c ih =>
    simp only [updateLabelRange, Triplet.updateLabel_label, Function.update_of_ne (by omega : t ≠
      base + c)]
    exact ih _

private theorem updateLabelRange_label_of_mem {V : Type*} (T : Triplet V) (base c : ℕ)
    (f : Fin c → V) (r : Fin c) :
    (updateLabelRange T base c f).label (base + r.1) = some (f r) := by
  induction c with
  | zero => exact r.elim0
  | succ c ih =>
    by_cases hrc : r.1 = c
    · have hr : r = Fin.last c := Fin.ext hrc
      subst hr
      simp [updateLabelRange]
    · have hlt : r.1 < c := by omega
      simp only [updateLabelRange, Triplet.updateLabel_label,
        Function.update_of_ne (by omega : base + r.1 ≠ base + c)]
      exact ih (fun i ↦ f i.castSucc) ⟨r.1, hlt⟩

theorem substV_iff (i k : ℕ) (φ ψ : MSOFormula) :
    (MSOFormula.iff φ ψ).substV i k = MSOFormula.iff (φ.substV i k) (ψ.substV i k) := rfl

private theorem substV_foldr_existsV (i k base c : ℕ) (hi : i < base ∨ base + c ≤ i)
    (ψ : MSOFormula) :
    ((List.range c).foldr (fun r acc ↦ existsV (base + r) acc) ψ).substV i k =
      (List.range c).foldr (fun r acc ↦ existsV (base + r) acc) (ψ.substV i k) := by
  induction c with
  | zero => rfl
  | succ c ih =>
    rw [List.range_succ, List.foldr_append, List.foldr_cons, List.foldr_nil]
    have hne : base + c ≠ i := by omega
    have hpull : ∀ (l : List ℕ) (a : MSOFormula), (∀ r ∈ l, base + r ≠ i) →
        (l.foldr (fun r acc ↦ existsV (base + r) acc) a).substV i k =
          l.foldr (fun r acc ↦ existsV (base + r) acc) (a.substV i k) := by
      intro l a hl
      induction l with
      | nil => rfl
      | cons r rs ihrs =>
        simp only [List.foldr_cons, substV_existsV, hl r (by simp), ite_false,
          ihrs (fun x hx ↦ hl x (by simp [hx]))]
    rw [hpull _ _ (fun r hr ↦ by rw [List.mem_range] at hr; omega)]
    simp only [substV_existsV, hne, ite_false, List.foldr_append, List.foldr_cons, List.foldr_nil]

private theorem substV_conjList (i k : ℕ) (l : List MSOFormula) :
    (conjList l).substV i k = conjList (l.map (MSOFormula.substV i k)) := by
  induction l with
  | nil => simp [conjList]
  | cons a as ih =>
    cases as with
    | nil => simp [conjList]
    | cons b bs =>
      simp only [List.map_cons, conjList, substV_and] at ih ⊢
      rw [ih]

private theorem substVRange_existsV_of_le (base d j : ℕ) (hd : d ≤ j) (ψ : MSOFormula) :
    substVRange base d (existsV (base + j) ψ) = existsV (base + j) (substVRange base d ψ) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    simp only [substVRange, ih (by omega), substV_existsV, show base + j ≠
      base + d by omega, ite_false]

private theorem substVRange_forallV_of_le (base d j : ℕ) (hd : d ≤ j) (ψ : MSOFormula) :
    substVRange base d (forallV (base + j) ψ) = forallV (base + j) (substVRange base d ψ) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [substVRange, ih (by omega)]
    simp only [substV_forallV, show base + j ≠ base + d by omega, ite_false]
    rfl

private theorem models_foldr_existsV {V : Type*} (T : Triplet V) (base c : ℕ) (ψ : MSOFormula) :
    Models T ((List.range c).foldr (fun r acc ↦ existsV (base + r) acc) ψ) ↔
      ∃ f : Fin c → V, Models (updateLabelRange T base c f) (substVRange base c ψ) := by
  induction c generalizing T ψ with
  | zero =>
    simp [updateLabelRange, substVRange]
  | succ c ih =>
    rw [List.range_succ, List.foldr_append, List.foldr_cons, List.foldr_nil]
    rw [ih T (existsV (base + c) ψ), substVRange_existsV_of_le base c c le_rfl ψ]
    constructor
    · rintro ⟨f₀, h⟩
      rw [models_existsV] at h
      obtain ⟨v, hv⟩ := h
      refine ⟨Fin.snoc f₀ v, ?_⟩
      simpa [updateLabelRange, substVRange, Fin.snoc_castSucc, Fin.snoc_last] using hv
    · rintro ⟨f, hf⟩
      refine ⟨fun i ↦ f i.castSucc, ?_⟩
      rw [models_existsV]
      exact ⟨f (Fin.last c), hf⟩

/-- Exact semantics of `phiHasDegOne`: for `t < base` with `T.label t = some v`, `phiHasDegOne`
holds iff `v` has degree exactly `1` in `T.graph`. -/
theorem models_phiHasDegOne_iff {V : Type*} {T : Triplet V} {t base : ℕ} {v : V}
    (ht : t < base) (hl : T.label t = some v) :
    Models T (phiHasDegOne (.const t) base) ↔
      ∃ u : V, T.graph.Adj u v ∧ ∀ w : V, T.graph.Adj w v → w = u := by
  simp only [phiHasDegOne, models_existsV, substV_and, substV_forallV, substV_imp, substV_eq,
    substV_adj, show base + 1 ≠ base by omega, ite_false, ite_true, show (AtomTerm.const t =
      .var base) ↔ False by simp, show (AtomTerm.var (base + 1) = .var base) ↔
        False by simp [AtomTerm.var.injEq], show (AtomTerm.const t = .var (base + 1)) ↔
          False by simp, show (AtomTerm.const base = .var (base + 1)) ↔
            False by simp, models_and, models_forallV, models_imp]
  constructor
  · rintro ⟨u, hu_adj, hu_uniq⟩
    simp only [Models, Triplet.updateLabel_graph, Triplet.updateLabel_label, Function.update_self,
      Function.update_of_ne (by omega : t ≠ base), hl, Option.some.injEq] at hu_adj
    obtain ⟨_, _, rfl, rfl, hadj⟩ := hu_adj
    refine ⟨u, hadj, fun w hw ↦ ?_⟩
    specialize hu_uniq w
    simp only [Models, Triplet.updateLabel_graph, Triplet.updateLabel_label, Function.update_self,
      Function.update_of_ne (by omega : base ≠ base + 1), Function.update_of_ne (by omega : t ≠
        base + 1), Function.update_of_ne (by omega : t ≠ base), hl, Option.some.injEq] at hu_uniq
    obtain ⟨_, _, rfl, rfl, heq⟩ := hu_uniq ⟨w, v, rfl, rfl, hw⟩
    exact heq
  · rintro ⟨u, hadj, huniq⟩
    refine ⟨u, ?_, fun w ↦ ?_⟩
    · simp only [Models, Triplet.updateLabel_graph, Triplet.updateLabel_label, Function.update_self,
      Function.update_of_ne (by omega : t ≠ base), hl]
      exact ⟨u, v, rfl, rfl, hadj⟩
    · simp only [Models, Triplet.updateLabel_graph, Triplet.updateLabel_label, Function.update_self,
      Function.update_of_ne (by omega : base ≠ base + 1), Function.update_of_ne (by omega : t ≠
        base + 1), Function.update_of_ne (by omega : t ≠ base), hl, Option.some.injEq]
      rintro ⟨_, _, rfl, rfl, hw⟩
      exact ⟨w, u, rfl, rfl, huniq w hw⟩

/-- Exact semantics of `phiAtLeastLeaves`: for `t < base` with `T.label t = some v`,
`phiAtLeastLeaves c (.const t) base` holds iff `v` has at least `c` distinct leaves attached. -/
theorem models_phiAtLeastLeaves_iff {V : Type*} {T : Triplet V} {c t base : ℕ} {v : V}
    (ht : t < base) (hl : T.label t = some v) :
    Models T (phiAtLeastLeaves c (.const t) base) ↔
      ∃ f : Fin c → V, Function.Injective f ∧ ∀ r : Fin c, IsLeafOf T.graph (f r) v := by
  unfold phiAtLeastLeaves
  rw [models_foldr_existsV]
  have hsubst_var : ∀ (d r : ℕ), r < d →
      (if (AtomTerm.var (base + r)) = .var (base + d) then AtomTerm.const (base + d)
        else .var (base + r)) = .var (base + r) := by
    intro d r hr; simp [AtomTerm.var.injEq]; omega
  have hsubst_adj_var_const : ∀ (d r : ℕ), r < d →
      substVRange base d (adj (.var (base + r)) (.const t)) =
        adj (.const (base + r)) (.const t) := by
    intro d r hr
    induction d with
    | zero => omega
    | succ d ih =>
      by_cases hrd : r = d
      · subst hrd
        have hnot : ∀ m : ℕ, m ≤ r → substVRange base m (adj (.var (base + r)) (.const t)) =
              adj (.var (base + r)) (.const t) := by intro m hm; induction m with
          | zero => rfl
          | succ m ihm =>
            simp only [substVRange, ihm (by omega), substV_adj, show (AtomTerm.var (base + r) =
              .var (base + m)) ↔ False by
                simp [AtomTerm.var.injEq]; omega, show (AtomTerm.const t = .var (base + m)) ↔
                  False by simp, ite_false]
        simp [substVRange, hnot r le_rfl]
      · simp only [substVRange, ih (by omega), substV_adj, show (AtomTerm.const (base + r) =
        .var (base + d)) ↔ False by simp, show (AtomTerm.const t = .var (base + d)) ↔
          False by simp, ite_false]
  have hsubst_ne : ∀ (d r s : ℕ), r < d → s < d →
      substVRange base d (ne (.var (base + r)) (.var (base + s))) =
        ne (.const (base + r)) (.const (base + s)) := by
    intro d r s hr hs
    have hstep : ∀ (d : ℕ) (u₁ u₂ : AtomTerm), substVRange base d (ne u₁ u₂) =
          ne (match u₁ with | .var j => if base ≤ j ∧ j < base + d then .const j else .var j
                            | c => c)
             (match u₂ with | .var j => if base ≤ j ∧ j < base + d then .const j else .var j
                            | c => c) := by
      intro d u₁ u₂
      induction d with
      | zero =>
        have hnot : ∀ j : ℕ, ¬ (base ≤ j ∧ j < base) := fun j h ↦ by omega
        cases u₁ <;> cases u₂ <;> simp [substVRange, hnot]
      | succ d ih =>
        rw [substVRange, ih]
        simp only [ne, substV_eq, substV_neg]
        congr 2
        · cases u₁ with
          | const _ => simp
          | var j =>
            by_cases h1 : base ≤ j ∧ j < base + d
            · simp [h1, show j < base + (d + 1) by omega]
            · by_cases h2 : j = base + d
              · subst h2; simp
              · simp [h1, h2, show ¬ (base ≤ j ∧ j < base + (d + 1)) by omega]
        · cases u₂ with
          | const _ => simp
          | var j =>
            by_cases h1 : base ≤ j ∧ j < base + d
            · simp [h1, show j < base + (d + 1) by omega]
            · by_cases h2 : j = base + d
              · subst h2; simp
              · simp [h1, h2, show ¬ (base ≤ j ∧ j < base + (d + 1)) by omega]
    rw [hstep]
    simp [show base ≤ base + r ∧ base + r < base + d by omega, show base ≤ base + s ∧
      base + s < base + d by omega]
  have hsubst_neg_adj : ∀ (r : ℕ), r < c →
      substVRange base c (neg (adj (.var (base + c)) (.var (base + r)))) =
        neg (adj (.var (base + c)) (.const (base + r))) := by
    intro r hr
    have hstep : ∀ (m : ℕ) (hm : m ≤
      c) (u₂ : AtomTerm), substVRange base m (neg (adj (.var (base + c)) u₂)) =
          neg (adj (.var (base + c))
            (match u₂ with | .var j => if base ≤ j ∧ j < base + m then .const j else .var j
                           | x => x)) := by
      intro m hm u₂
      induction m with
      | zero =>
        have hnot : ∀ j : ℕ, ¬ (base ≤ j ∧ j < base) := fun j h ↦ by omega
        cases u₂ <;> simp [substVRange, hnot]
      | succ m ihm =>
        rw [substVRange, ihm (by omega)]
        simp only [substV_adj, substV_neg, show (AtomTerm.var (base + c) = .var (base + m)) ↔
          False by simp [AtomTerm.var.injEq]; omega, ite_false]
        congr 2
        cases u₂ with
        | const _ => simp
        | var j =>
          by_cases h1 : base ≤ j ∧ j < base + m
          · simp [h1, show j < base + (m + 1) by omega]
          · by_cases h2 : j = base + m
            · subst h2; simp
            · simp [h1, h2, show ¬ (base ≤ j ∧ j < base + (m + 1)) by omega]
    rw [hstep c le_rfl]
    simp [show base ≤ base + r ∧ base + r < base + c by omega]
  -- Rewrite the body cleanly.
  have hsr_and : ∀ d φ ψ, substVRange base d (MSOFormula.and φ ψ) =
      MSOFormula.and (substVRange base d φ) (substVRange base d ψ) := by
    intro d φ ψ; induction d with
    | zero => rfl
    | succ d ih => simp only [substVRange, ih, substV_and]
  have hsr_or : ∀ d φ ψ, substVRange base d (or φ ψ) =
      or (substVRange base d φ) (substVRange base d ψ) := by
    intro d φ ψ; induction d with
    | zero => rfl
    | succ d ih => simp [substVRange, ih]
  have hsr_neg : ∀ d φ, substVRange base d (neg φ) = neg (substVRange base d φ) := by
    intro d φ; induction d with
    | zero => rfl
    | succ d ih => simp [substVRange, ih]
  have hsr_conj : ∀ d (l : List MSOFormula), substVRange base d (conjList l) =
    conjList (l.map (substVRange base d)) := by
    intro d l; induction d with
    | zero => simp [substVRange]
    | succ d ih =>
      rw [substVRange, ih]
      clear ih
      induction l with
      | nil => simp [conjList, substV_top]
      | cons a as ihas =>
        cases as with
        | nil => simp [conjList]; rfl
        | cons b bs => simp only [List.map_cons, conjList, substV_and] at ihas ⊢; rw [ihas]; rfl
  have hsr_eq_const : ∀ d, d ≤ c →
      substVRange base d (eq (.var (base + c)) (.const t)) = eq (.var (base + c)) (.const t) := by
    intro d hd; induction d with
    | zero => rfl
    | succ d ih =>
      simp only [substVRange, ih (by omega), substV_eq, show (AtomTerm.var (base + c) =
        .var (base + d)) ↔ False by
          simp [AtomTerm.var.injEq]; omega, show (AtomTerm.const t = .var (base + d)) ↔
            False by simp, ite_false]
  -- Now simplify `Models (updateLabelRange T base c f) (substVRange base c body)`.
  have hbody : ∀ f : Fin c → V, Models (updateLabelRange T base c f)
        (substVRange base c (and
            (conjList ((List.range c).map fun r ↦ adj (.var (base + r)) (.const t))) (and
              (conjList ((List.range c).flatMap fun r ↦
                ((List.range c).filter fun s ↦ r < s).map fun s ↦
                  ne (.var (base + r)) (.var (base + s)))) (forallV (base + c)
                (or (eq (.var (base + c)) (.const t)) (conjList ((List.range c).map fun r ↦
                    neg (adj (.var (base + c)) (.var (base + r)))))))))) ↔
      Function.Injective f ∧ ∀ r : Fin c, IsLeafOf T.graph (f r) v := by
    intro f
    rw [hsr_and, hsr_and, substVRange_forallV_of_le base c c le_rfl, hsr_or, hsr_eq_const c le_rfl,
      hsr_conj, hsr_conj, hsr_conj]
    simp only [models_and, models_conjList, models_forallV, List.mem_map, List.mem_flatMap,
      List.mem_filter, List.mem_range, decide_eq_true_eq]
    constructor
    · rintro ⟨hadj, hne, hleaf⟩
      have hadj' : ∀ r : Fin c, T.graph.Adj (f r) v := by
        intro r
        have h := hadj _ ⟨_, ⟨r.1, r.2, rfl⟩, rfl⟩
        rw [hsubst_adj_var_const c r.1 r.2] at h
        simp only [Models, updateLabelRange_graph, updateLabelRange_label_of_mem,
          updateLabelRange_label_of_lt _ _ _ _ ht, hl, Option.some.injEq] at h
        obtain ⟨_, _, rfl, rfl, h⟩ := h
        exact h
      have hinj : Function.Injective f := by
        intro r s hrs
        by_contra hne_rs
        rcases Nat.lt_or_gt_of_ne (fun h ↦ hne_rs (Fin.ext h)) with hlt | hgt
        · have h := hne _ ⟨_, ⟨r.1, r.2, s.1, ⟨s.2, hlt⟩, rfl⟩, rfl⟩
          rw [hsubst_ne c r.1 s.1 r.2 s.2] at h
          simp only [models_ne, Models, updateLabelRange_label_of_mem, Option.some.injEq] at h
          exact h ⟨f r, f s, rfl, rfl, hrs⟩
        · have h := hne _ ⟨_, ⟨s.1, s.2, r.1, ⟨r.2, hgt⟩, rfl⟩, rfl⟩
          rw [hsubst_ne c s.1 r.1 s.2 r.2] at h
          simp only [models_ne, Models, updateLabelRange_label_of_mem, Option.some.injEq] at h
          exact h ⟨f s, f r, rfl, rfl, hrs.symm⟩
      refine ⟨hinj, fun r ↦ ⟨hadj' r, fun w hw ↦ ?_⟩⟩
      specialize hleaf w
      simp only [substV_eq, substV_or, substV_conjList, ite_true, show (AtomTerm.const t =
        .var (base + c)) ↔ False by simp, ite_false, models_or, models_conjList, List.mem_map,
            List.mem_range] at hleaf
      rcases hleaf with heq | hnotadj
      · simp only [Models, Triplet.updateLabel_label, Function.update_self,
        Function.update_of_ne (by omega : t ≠
          base + c), updateLabelRange_label_of_lt _ _ _ _ ht, hl, Option.some.injEq] at heq
        obtain ⟨_, _, rfl, rfl, h⟩ := heq
        exact h
      · exfalso
        have h := hnotadj _ ⟨_, ⟨_, ⟨r.1, r.2, rfl⟩, rfl⟩, rfl⟩
        rw [hsubst_neg_adj r.1 r.2] at h
        simp only [substV_adj, substV_neg, ite_true, show (AtomTerm.const (base + r.1) =
          .var (base + c)) ↔
            False by simp, ite_false, models_neg, Models, Triplet.updateLabel_graph,
              Triplet.updateLabel_label, Function.update_self,
                Function.update_of_ne (by omega : base + r.1 ≠
                  base + c), updateLabelRange_graph, updateLabelRange_label_of_mem,
                    Option.some.injEq] at h
        exact h ⟨w, f r, rfl, rfl, hw⟩
    · rintro ⟨hinj, hleaf⟩
      refine ⟨?_, ?_, ?_⟩
      · rintro _ ⟨_, ⟨r, hr, rfl⟩, rfl⟩
        rw [hsubst_adj_var_const c r hr]
        simp only [Models, updateLabelRange_graph, updateLabelRange_label_of_mem _ _ _ _ ⟨r, hr⟩,
          updateLabelRange_label_of_lt _ _ _ _ ht, hl]
        exact ⟨f ⟨r, hr⟩, v, rfl, rfl, (hleaf ⟨r, hr⟩).1⟩
      · rintro _ ⟨_, ⟨r, hr, s, ⟨hs, hrs⟩, rfl⟩, rfl⟩
        rw [hsubst_ne c r s hr hs]
        simp only [models_ne, Models, updateLabelRange_label_of_mem _ _ _ _ ⟨r, hr⟩,
          updateLabelRange_label_of_mem _ _ _ _ ⟨s, hs⟩, Option.some.injEq]
        rintro ⟨_, _, rfl, rfl, heq⟩
        have := congrArg Fin.val (hinj heq)
        dsimp only at this
        omega
      · intro w
        simp only [substV_eq, substV_or, substV_conjList, ite_true, show (AtomTerm.const t =
          .var (base + c)) ↔
            False by simp, ite_false, models_or, models_conjList, List.mem_map, List.mem_range]
        by_cases hwv : w = v
        · subst hwv; left
          simp only [Models, Triplet.updateLabel_label, Function.update_self,
            Function.update_of_ne (by omega : t ≠
              base + c), updateLabelRange_label_of_lt _ _ _ _ ht, hl]
          exact ⟨w, w, rfl, rfl, rfl⟩
        · right; rintro _ ⟨_, ⟨_, ⟨r, hr, rfl⟩, rfl⟩, rfl⟩; rw [hsubst_neg_adj r hr]
          simp only [substV_adj, substV_neg, ite_true, show (AtomTerm.const (base + r) =
            .var (base + c)) ↔
              False by simp, ite_false, models_neg, Models, Triplet.updateLabel_graph,
                Triplet.updateLabel_label, Function.update_self,
                  Function.update_of_ne (by omega : base + r ≠
                    base + c), updateLabelRange_graph, updateLabelRange_label_of_mem _ _ _ _ ⟨r,
                      hr⟩, Option.some.injEq]
          rintro ⟨_, _, rfl, rfl, hadj⟩
          exact hwv ((hleaf ⟨r, hr⟩).2 w hadj)
  simp only [hbody]

/-- Counterexample 1 for `## Formalization Notes`: the paper's literal formula
`φ_S^{lit}(x_1) := ¬ φ_1(x_1)` (`vimeta.tex:808`) evaluates to `True` on every leaf vertex
`wLeaf i β` (since its unique neighbor `wVert i β` has degree `≥ 2`), falsifying Property 3
(and therefore Properties 4 and 5) of Lemma `lem:reduction`. -/
theorem literal_phiS_contains_leaves {n m k : ℕ} (edges : Fin m → Fin n × Fin n)
    (i : Fin n) (β : Fin k) (𝒞 : ℕ → Option (Set (RedVert n m k))) :
    Models ⟨redGraph edges, Function.update (fun _ ↦ none) 1 (some (.wLeaf i β)), 𝒞⟩
      (phiSLiteral (.const 1) 2) := by
  rw [phiSLiteral, models_neg, models_phiAtLeastLeaves_iff (v := .wLeaf i β)
      (T := ⟨redGraph edges, Function.update (fun _ ↦ none) 1 (some (.wLeaf i β)), 𝒞⟩)
      (by omega) (by simp)]
  rintro ⟨f, -, hf⟩
  obtain ⟨hadj, huniq⟩ := hf 0
  have hu_eq : f 0 = .wVert i β := by
    rw [redGraph_adj_iff] at hadj
    rcases hadj.2 with h | h
    · cases h0 : f 0 <;> rw [h0] at h <;> simp only [redAdjDir_sep, redAdjDir_wLeaf,
      redAdjDir_y1Leaf, redAdjDir_y2Leaf, redAdjDir_yApexLeaf, redAdjDir_wVert_wLeaf,
        redAdjDir_y1Vert_wLeaf, redAdjDir_y2Vert_wLeaf, redAdjDir_yApex_wLeaf] at h
      exact congrArg₂ RedVert.wVert h.1 h.2
    · simp only [redAdjDir_wLeaf] at h
  have hsep_adj : (redGraph edges).Adj (.sep ⟨β.1, by omega⟩) (.wVert i β) := by
    rw [redGraph_adj_iff]; exact ⟨by simp, Or.inr (by simp [sepWAdj_eq_ite, β.2])⟩
  have heq := huniq (.sep ⟨β.1, by omega⟩) (hu_eq ▸ hsep_adj)
  simp at heq

/-! #### Exact Classification of Leaves and Properties 3, 4, 5 of Lemma `lem:reduction` -/

/-- Exact leaf classification in `redGraph edges` under `NoSepDegOne edges` and `1 ≤ k`. -/
theorem isLeafOf_redGraph_iff {n m k : ℕ} (hk : 1 ≤ k) {edges : Fin m → Fin n × Fin n}
    (hno : NoSepDegOne (k := k) edges) (u v : RedVert n m k) :
    IsLeafOf (redGraph edges) u v ↔
      (∃ i β, v = .wVert i β ∧ u = .wLeaf i β) ∨
      (∃ j β r, v = .y1Vert j β ∧ u = .y1Leaf j β r) ∨
      (∃ j β r, v = .y2Vert j β ∧ u = .y2Leaf j β r) ∨
      (∃ j r, v = .yApex j ∧ u = .yApexLeaf j r) := by
  constructor
  · rintro ⟨hadj, huniq⟩
    have hnot_deg2 : ∀ (w₁ w₂ : RedVert n m k), w₁ ≠ w₂ → (redGraph edges).Adj w₁ u →
      (redGraph edges).Adj w₂ u → False := by
      intro w₁ w₂ hne h1 h2
      exact hne ((huniq w₁ h1).trans (huniq w₂ h2).symm)
    cases u with
    | sep idx =>
      exact (hno idx ⟨v, hadj, fun w hw ↦ huniq w hw.symm⟩).elim
    | wVert i β =>
      exfalso
      have h1 : (redGraph edges).Adj (.wLeaf i β) (.wVert i β) := by
        rw [redGraph_adj_iff]; exact ⟨by simp, Or.inr ⟨rfl, rfl⟩⟩
      have h2 : (redGraph edges).Adj (.sep ⟨β.1, by omega⟩) (.wVert i β) := by
        rw [redGraph_adj_iff]; exact ⟨by simp, Or.inr (by simp [sepWAdj_eq_ite, β.2])⟩
      exact hnot_deg2 _ _ (by simp) h1 h2
    | wLeaf i β =>
      have hv : v = .wVert i β := by
        rw [redGraph_adj_iff] at hadj
        rcases hadj.2 with h | h
        · simp only [redAdjDir_wLeaf] at h
        · cases v <;> simp only [redAdjDir_sep, redAdjDir_wLeaf, redAdjDir_y1Leaf, redAdjDir_y2Leaf,
          redAdjDir_yApexLeaf, redAdjDir_wVert_wLeaf, redAdjDir_y1Vert_wLeaf,
            redAdjDir_y2Vert_wLeaf, redAdjDir_yApex_wLeaf] at h; rw [h.1, h.2]
      exact Or.inl ⟨i, β, hv, rfl⟩
    | y1Vert j β =>
      exfalso
      have h1 : (redGraph edges).Adj (.y1Leaf j β 0) (.y1Vert j β) := by
        rw [redGraph_adj_iff]; exact ⟨by simp, Or.inr ⟨rfl, rfl⟩⟩
      have h2 : (redGraph edges).Adj (.yApex j) (.y1Vert j β) := by
        rw [redGraph_adj_iff]; exact ⟨by simp, Or.inr rfl⟩
      exact hnot_deg2 _ _ (by simp) h1 h2
    | y1Leaf j β r =>
      have hv : v = .y1Vert j β := by
        rw [redGraph_adj_iff] at hadj
        rcases hadj.2 with h | h
        · simp only [redAdjDir_y1Leaf] at h
        · cases v <;> simp only [redAdjDir_sep, redAdjDir_wLeaf, redAdjDir_y1Leaf, redAdjDir_y2Leaf,
          redAdjDir_yApexLeaf, redAdjDir_wVert_y1Leaf, redAdjDir_y1Vert_y1Leaf,
            redAdjDir_y2Vert_y1Leaf, redAdjDir_yApex_y1Leaf] at h; rw [h.1, h.2]
      exact Or.inr (Or.inl ⟨j, β, r, hv, rfl⟩)
    | y2Vert j β =>
      exfalso
      have h1 : (redGraph edges).Adj (.y2Leaf j β 0) (.y2Vert j β) := by
        rw [redGraph_adj_iff]; exact ⟨by simp, Or.inr ⟨rfl, rfl⟩⟩
      have h2 : (redGraph edges).Adj (.yApex j) (.y2Vert j β) := by
        rw [redGraph_adj_iff]; exact ⟨by simp, Or.inr rfl⟩
      exact hnot_deg2 _ _ (by simp) h1 h2
    | y2Leaf j β r =>
      have hv : v = .y2Vert j β := by
        rw [redGraph_adj_iff] at hadj
        rcases hadj.2 with h | h
        · simp only [redAdjDir_y2Leaf] at h
        · cases v <;> simp only [redAdjDir_sep, redAdjDir_wLeaf, redAdjDir_y1Leaf, redAdjDir_y2Leaf,
          redAdjDir_yApexLeaf, redAdjDir_wVert_y2Leaf, redAdjDir_y1Vert_y2Leaf,
            redAdjDir_y2Vert_y2Leaf, redAdjDir_yApex_y2Leaf] at h; rw [h.1, h.2]
      exact Or.inr (Or.inr (Or.inl ⟨j, β, r, hv, rfl⟩))
    | yApex j =>
      exfalso
      have h1 : (redGraph (k := k) edges).Adj (.yApexLeaf j 0) (.yApex j) := by
        rw [redGraph_adj_iff]; exact ⟨by simp, Or.inr rfl⟩
      have h2 : (redGraph (k := k) edges).Adj (.yApexLeaf j 1) (.yApex j) := by
        rw [redGraph_adj_iff]; exact ⟨by simp, Or.inr rfl⟩
      exact hnot_deg2 _ _ (by simp) h1 h2
    | yApexLeaf j r =>
      have hv : v = .yApex j := by
        rw [redGraph_adj_iff] at hadj
        rcases hadj.2 with h | h
        · simp only [redAdjDir_yApexLeaf] at h
        · cases v <;> simp only [redAdjDir_sep, redAdjDir_wLeaf, redAdjDir_y1Leaf, redAdjDir_y2Leaf,
          redAdjDir_yApexLeaf, redAdjDir_wVert_yApexLeaf, redAdjDir_y1Vert_yApexLeaf,
            redAdjDir_y2Vert_yApexLeaf, redAdjDir_yApex_yApexLeaf] at h; rw [h]
      exact Or.inr (Or.inr (Or.inr ⟨j, r, hv, rfl⟩))
  · rintro (⟨i, β, rfl, rfl⟩ | ⟨j, β, r, rfl, rfl⟩ | ⟨j, β, r, rfl, rfl⟩ | ⟨j, r, rfl, rfl⟩)
    · refine ⟨by rw [redGraph_adj_iff]; exact ⟨by simp, Or.inr ⟨rfl, rfl⟩⟩, fun w hw ↦ ?_⟩
      rw [redGraph_adj_iff] at hw
      rcases hw.2 with h | h
      · cases w <;> simp only [redAdjDir_sep, redAdjDir_wLeaf, redAdjDir_y1Leaf, redAdjDir_y2Leaf,
        redAdjDir_yApexLeaf, redAdjDir_wVert_wLeaf, redAdjDir_y1Vert_wLeaf, redAdjDir_y2Vert_wLeaf,
          redAdjDir_yApex_wLeaf] at h; rw [h.1, h.2]
      · simp only [redAdjDir_wLeaf] at h
    · refine ⟨by rw [redGraph_adj_iff]; exact ⟨by simp, Or.inr ⟨rfl, rfl⟩⟩, fun w hw ↦ ?_⟩
      rw [redGraph_adj_iff] at hw
      rcases hw.2 with h | h
      · cases w <;> simp only [redAdjDir_sep, redAdjDir_wLeaf, redAdjDir_y1Leaf, redAdjDir_y2Leaf,
        redAdjDir_yApexLeaf, redAdjDir_wVert_y1Leaf, redAdjDir_y1Vert_y1Leaf,
          redAdjDir_y2Vert_y1Leaf, redAdjDir_yApex_y1Leaf] at h; rw [h.1, h.2]
      · simp only [redAdjDir_y1Leaf] at h
    · refine ⟨by rw [redGraph_adj_iff]; exact ⟨by simp, Or.inr ⟨rfl, rfl⟩⟩, fun w hw ↦ ?_⟩
      rw [redGraph_adj_iff] at hw
      rcases hw.2 with h | h
      · cases w <;> simp only [redAdjDir_sep, redAdjDir_wLeaf, redAdjDir_y1Leaf, redAdjDir_y2Leaf,
        redAdjDir_yApexLeaf, redAdjDir_wVert_y2Leaf, redAdjDir_y1Vert_y2Leaf,
          redAdjDir_y2Vert_y2Leaf, redAdjDir_yApex_y2Leaf] at h; rw [h.1, h.2]
      · simp only [redAdjDir_y2Leaf] at h
    · refine ⟨by rw [redGraph_adj_iff]; exact ⟨by simp, Or.inr rfl⟩, fun w hw ↦ ?_⟩
      rw [redGraph_adj_iff] at hw
      rcases hw.2 with h | h
      · cases w <;> simp only [redAdjDir_sep, redAdjDir_wLeaf, redAdjDir_y1Leaf, redAdjDir_y2Leaf,
        redAdjDir_yApexLeaf, redAdjDir_wVert_yApexLeaf, redAdjDir_y1Vert_yApexLeaf,
          redAdjDir_y2Vert_yApexLeaf, redAdjDir_yApex_yApexLeaf] at h; rw [h]
      · simp only [redAdjDir_yApexLeaf] at h

/-- Property 3a of Lemma `lem:reduction`: `φ_W` characterizes `⋃_i W_i`. -/
theorem models_phiW_iff {n m k : ℕ} (hk : 1 ≤ k) {edges : Fin m → Fin n × Fin n}
    (hno : NoSepDegOne (k := k) edges) {ℓ : ℕ → Option (RedVert n m k)}
    {𝒞 : ℕ → Option (Set (RedVert n m k))} {t base : ℕ} {v : RedVert n m k}
    (ht : t < base) (hl : ℓ t = some v) :
    Models ⟨redGraph edges, ℓ, 𝒞⟩ (phiW (.const t) base) ↔ ∃ i β, v = .wVert i β := by
  simp only [phiW, models_and, models_neg, models_phiAtLeastLeaves_iff (T :=
    ⟨redGraph edges, ℓ, 𝒞⟩) ht hl, models_phiAtLeastLeaves_iff (T :=
      ⟨redGraph edges, ℓ, 𝒞⟩) (show t < base + 2 by omega) hl, isLeafOf_redGraph_iff hk hno]
  cases v with
  | wVert i β =>
    refine ⟨fun _ ↦ ⟨i, β, rfl⟩, fun _ ↦ ⟨⟨fun _ ↦ .wLeaf i β, fun a b _ ↦ Subsingleton.elim a b,
      fun _ ↦ Or.inl ⟨i, β, rfl, rfl⟩⟩, ?_⟩⟩
    rintro ⟨f, hinj, hf⟩
    have h0 := hf 0; have h1 := hf 1
    simp at h0 h1
    exact absurd (hinj (h0.trans h1.symm)) (by simp)
  | y1Vert j β =>
    refine ⟨fun ⟨_, hnot2⟩ ↦ (hnot2 ⟨fun r ↦ .y1Leaf j β r, fun a b h ↦ by simpa using h,
      fun r ↦ Or.inr (Or.inl ⟨j, β, r, rfl, rfl⟩)⟩).elim, fun ⟨_, _, h⟩ ↦ by simp at h⟩
  | y2Vert j β =>
    refine ⟨fun ⟨_, hnot2⟩ ↦ (hnot2 ⟨fun r ↦ .y2Leaf j β ⟨r.1, by omega⟩,
      fun a b h ↦ Fin.ext (by simpa using h), fun r ↦ Or.inr (Or.inr (Or.inl ⟨j, β, ⟨r.1, by omega⟩,
        rfl, rfl⟩))⟩).elim, fun ⟨_, _, h⟩ ↦ by simp at h⟩
  | yApex j =>
    refine ⟨fun ⟨_, hnot2⟩ ↦ (hnot2 ⟨fun r ↦ .yApexLeaf j ⟨r.1, by omega⟩,
      fun a b h ↦ Fin.ext (by simpa using h), fun r ↦ Or.inr (Or.inr (Or.inr ⟨j, ⟨r.1, by omega⟩,
        rfl, rfl⟩))⟩).elim, fun ⟨_, _, h⟩ ↦ by simp at h⟩
  | sep _ | wLeaf _ _ | y1Leaf _ _ _ | y2Leaf _ _ _ | yApexLeaf _ _ =>
    refine ⟨fun ⟨⟨f, _, hf⟩, _⟩ ↦ ?_, fun ⟨_, _, h⟩ ↦ by simp at h⟩
    have h0 := hf 0
    simp at h0

/-- Property 3b of Lemma `lem:reduction`: `φ_{Y1}` characterizes `⋃_j Y_j^1`. -/
theorem models_phiY1_iff {n m k : ℕ} (hk : 1 ≤ k) {edges : Fin m → Fin n × Fin n}
    (hno : NoSepDegOne (k := k) edges) {ℓ : ℕ → Option (RedVert n m k)}
    {𝒞 : ℕ → Option (Set (RedVert n m k))} {t base : ℕ} {v : RedVert n m k}
    (ht : t < base) (hl : ℓ t = some v) :
    Models ⟨redGraph edges, ℓ, 𝒞⟩ (phiY1 (.const t) base) ↔ ∃ j β, v = .y1Vert j β := by
  simp only [phiY1, models_and, models_neg, models_phiAtLeastLeaves_iff (T :=
    ⟨redGraph edges, ℓ, 𝒞⟩) ht hl, models_phiAtLeastLeaves_iff (T :=
      ⟨redGraph edges, ℓ, 𝒞⟩) (show t < base + 3 by omega) hl, isLeafOf_redGraph_iff hk hno]
  cases v with
  | y1Vert j β =>
    refine ⟨fun _ ↦ ⟨j, β, rfl⟩, fun _ ↦ ⟨⟨fun r ↦ .y1Leaf j β r, fun a b h ↦ by simpa using h,
      fun r ↦ Or.inr (Or.inl ⟨j, β, r, rfl, rfl⟩)⟩, ?_⟩⟩
    rintro ⟨f, hinj, hf⟩
    have hmem : ∀ r : Fin 3, ∃ s : Fin 2, f r = .y1Leaf j β s := fun r ↦ by
      rcases hf r with ⟨_, _, h, _⟩ | ⟨_, _, s, h, hs⟩ | ⟨_, _, _, h, _⟩ | ⟨_, _, h, _⟩
      · cases h
      · obtain ⟨rfl, rfl⟩ := RedVert.y1Vert.inj h; exact ⟨s, hs⟩
      · cases h
      · cases h
    choose s hs using hmem
    have hsinj : Function.Injective s := fun a b hab ↦
      hinj ((hs a).trans ((hs b).symm ▸ congrArg _ hab))
    have := Fintype.card_le_of_injective s hsinj
    simp at this
  | y2Vert j β =>
    refine ⟨fun ⟨_, hnot3⟩ ↦ (hnot3 ⟨fun r ↦ .y2Leaf j β r, fun a b h ↦ by simpa using h,
      fun r ↦ Or.inr (Or.inr (Or.inl ⟨j, β, r, rfl, rfl⟩))⟩).elim, fun ⟨_, _, h⟩ ↦ by simp at h⟩
  | yApex j =>
    refine ⟨fun ⟨_, hnot3⟩ ↦ (hnot3 ⟨fun r ↦ .yApexLeaf j ⟨r.1, by omega⟩,
      fun a b h ↦ Fin.ext (by simpa using h), fun r ↦ Or.inr (Or.inr (Or.inr ⟨j, ⟨r.1, by omega⟩,
        rfl, rfl⟩))⟩).elim, fun ⟨_, _, h⟩ ↦ by simp at h⟩
  | wVert i β =>
    refine ⟨fun ⟨⟨f, hinj, hf⟩, _⟩ ↦ ?_, fun ⟨_, _, h⟩ ↦ by simp at h⟩
    have h0 := hf 0; have h1 := hf 1
    simp at h0 h1
    have := hinj (h0.trans h1.symm); simp at this
  | sep _ | wLeaf _ _ | y1Leaf _ _ _ | y2Leaf _ _ _ | yApexLeaf _ _ =>
    refine ⟨fun ⟨⟨f, _, hf⟩, _⟩ ↦ ?_, fun ⟨_, _, h⟩ ↦ by simp at h⟩
    have h0 := hf 0; simp at h0

/-- Property 3c of Lemma `lem:reduction`: `φ_{Y2}` characterizes `⋃_j Y_j^2`. -/
theorem models_phiY2_iff {n m k : ℕ} (hk : 1 ≤ k) {edges : Fin m → Fin n × Fin n}
    (hno : NoSepDegOne (k := k) edges) {ℓ : ℕ → Option (RedVert n m k)}
    {𝒞 : ℕ → Option (Set (RedVert n m k))} {t base : ℕ} {v : RedVert n m k}
    (ht : t < base) (hl : ℓ t = some v) :
    Models ⟨redGraph edges, ℓ, 𝒞⟩ (phiY2 (.const t) base) ↔ ∃ j β, v = .y2Vert j β := by
  simp only [phiY2, models_and, models_neg, models_phiAtLeastLeaves_iff (T :=
    ⟨redGraph edges, ℓ, 𝒞⟩) ht hl, models_phiAtLeastLeaves_iff (T :=
      ⟨redGraph edges, ℓ, 𝒞⟩) (show t < base + 4 by omega) hl, isLeafOf_redGraph_iff hk hno]
  cases v with
  | y2Vert j β =>
    refine ⟨fun _ ↦ ⟨j, β, rfl⟩, fun _ ↦ ⟨⟨fun r ↦ .y2Leaf j β r, fun a b h ↦ by simpa using h,
      fun r ↦ Or.inr (Or.inr (Or.inl ⟨j, β, r, rfl, rfl⟩))⟩, ?_⟩⟩
    rintro ⟨f, hinj, hf⟩
    have hmem : ∀ r : Fin 4, ∃ s : Fin 3, f r = .y2Leaf j β s := fun r ↦ by
      rcases hf r with ⟨_, _, h, _⟩ | ⟨_, _, _, h, _⟩ | ⟨_, _, s, h, hs⟩ | ⟨_, _, h, _⟩
      · cases h
      · cases h
      · obtain ⟨rfl, rfl⟩ := RedVert.y2Vert.inj h; exact ⟨s, hs⟩
      · cases h
    choose s hs using hmem
    have hsinj : Function.Injective s := fun a b hab ↦
      hinj ((hs a).trans ((hs b).symm ▸ congrArg _ hab))
    have := Fintype.card_le_of_injective s hsinj
    simp at this
  | yApex j =>
    refine ⟨fun ⟨_, hnot4⟩ ↦ (hnot4 ⟨fun r ↦ .yApexLeaf j r, fun a b h ↦ by simpa using h,
      fun r ↦ Or.inr (Or.inr (Or.inr ⟨j, r, rfl, rfl⟩))⟩).elim, fun ⟨_, _, h⟩ ↦ by simp at h⟩
  | wVert i β =>
    refine ⟨fun ⟨⟨f, hinj, hf⟩, _⟩ ↦ ?_, fun ⟨_, _, h⟩ ↦ by simp at h⟩
    have h0 := hf 0; have h1 := hf 1; simp at h0 h1
    have := hinj (h0.trans h1.symm); simp at this
  | y1Vert j β =>
    refine ⟨fun ⟨⟨f, hinj, hf⟩, _⟩ ↦ ?_, fun ⟨_, _, h⟩ ↦ by simp at h⟩
    have hmem : ∀ r : Fin 3, ∃ s : Fin 2, f r = .y1Leaf j β s := fun r ↦ by
      rcases hf r with ⟨_, _, h, _⟩ | ⟨_, _, s, h, hs⟩ | ⟨_, _, _, h, _⟩ | ⟨_, _, h, _⟩
      · cases h
      · obtain ⟨rfl, rfl⟩ := RedVert.y1Vert.inj h; exact ⟨s, hs⟩
      · cases h
      · cases h
    choose s hs using hmem
    have hsinj : Function.Injective s := fun a b hab ↦
      hinj ((hs a).trans ((hs b).symm ▸ congrArg _ hab))
    have := Fintype.card_le_of_injective s hsinj
    simp at this
  | sep _ | wLeaf _ _ | y1Leaf _ _ _ | y2Leaf _ _ _ | yApexLeaf _ _ =>
    refine ⟨fun ⟨⟨f, _, hf⟩, _⟩ ↦ ?_, fun ⟨_, _, h⟩ ↦ by simp at h⟩
    have h0 := hf 0; simp at h0

/-- Property 3d of Lemma `lem:reduction`: repaired `φ_S` characterizes `S`. -/
theorem models_phiS_iff {n m k : ℕ} (hk : 1 ≤ k) {edges : Fin m → Fin n × Fin n}
    (hno : NoSepDegOne (k := k) edges) {ℓ : ℕ → Option (RedVert n m k)}
    {𝒞 : ℕ → Option (Set (RedVert n m k))} {t base : ℕ} {v : RedVert n m k}
    (ht : t < base) (hl : ℓ t = some v) :
    Models ⟨redGraph edges, ℓ, 𝒞⟩ (phiS (.const t) base) ↔ ∃ idx, v = .sep idx := by
  simp only [phiS, models_and, models_neg, models_phiAtLeastLeaves_iff (T :=
    ⟨redGraph edges, ℓ, 𝒞⟩) ht hl, models_phiHasDegOne_iff (T :=
      ⟨redGraph edges, ℓ, 𝒞⟩) (show t < base + 2 by omega) hl, isLeafOf_redGraph_iff hk hno]
  cases v with
  | sep idx =>
    refine ⟨fun _ ↦ ⟨idx, rfl⟩, fun _ ↦ ⟨?_, fun ⟨u, hu, huniq⟩ ↦
      hno idx ⟨u, hu.symm, fun w hw ↦ huniq w hw.symm⟩⟩⟩
    rintro ⟨f, _, hf⟩
    have h0 := hf 0; simp at h0
  | wVert i β =>
    refine ⟨fun ⟨hnot1, _⟩ ↦ (hnot1 ⟨fun _ ↦ .wLeaf i β, fun a b _ ↦ Subsingleton.elim a b,
      fun _ ↦ Or.inl ⟨i, β, rfl, rfl⟩⟩).elim, fun ⟨_, h⟩ ↦ by simp at h⟩
  | y1Vert j β =>
    refine ⟨fun ⟨hnot1, _⟩ ↦ (hnot1 ⟨fun _ ↦ .y1Leaf j β 0, fun a b _ ↦ Subsingleton.elim a b,
      fun _ ↦ Or.inr (Or.inl ⟨j, β, 0, rfl, rfl⟩)⟩).elim, fun ⟨_, h⟩ ↦ by simp at h⟩
  | y2Vert j β =>
    refine ⟨fun ⟨hnot1, _⟩ ↦ (hnot1 ⟨fun _ ↦ .y2Leaf j β 0, fun a b _ ↦ Subsingleton.elim a b,
      fun _ ↦ Or.inr (Or.inr (Or.inl ⟨j, β, 0, rfl, rfl⟩))⟩).elim, fun ⟨_, h⟩ ↦ by simp at h⟩
  | yApex j =>
    refine ⟨fun ⟨hnot1, _⟩ ↦ (hnot1 ⟨fun _ ↦ .yApexLeaf j 0, fun a b _ ↦ Subsingleton.elim a b,
      fun _ ↦ Or.inr (Or.inr (Or.inr ⟨j, 0, rfl, rfl⟩))⟩).elim, fun ⟨_, h⟩ ↦ by simp at h⟩
  | wLeaf i β =>
    refine ⟨fun ⟨_, hnotdeg⟩ ↦ (hnotdeg ⟨.wVert i β, by rw [redGraph_adj_iff]; exact ⟨by simp,
      Or.inl ⟨rfl, rfl⟩⟩, fun w hw ↦ ?_⟩).elim, fun ⟨_, h⟩ ↦ by simp at h⟩
    rw [redGraph_adj_iff] at hw; rcases hw.2 with h | h
    · cases w <;> simp only [redAdjDir_sep, redAdjDir_wLeaf, redAdjDir_y1Leaf, redAdjDir_y2Leaf,
      redAdjDir_yApexLeaf, redAdjDir_wVert_wLeaf, redAdjDir_y1Vert_wLeaf, redAdjDir_y2Vert_wLeaf,
        redAdjDir_yApex_wLeaf] at h; rw [h.1, h.2]
    · simp only [redAdjDir_wLeaf] at h
  | y1Leaf j β r =>
    refine ⟨fun ⟨_, hnotdeg⟩ ↦ (hnotdeg ⟨.y1Vert j β, by rw [redGraph_adj_iff]; exact ⟨by simp,
      Or.inl ⟨rfl, rfl⟩⟩, fun w hw ↦ ?_⟩).elim, fun ⟨_, h⟩ ↦ by simp at h⟩
    rw [redGraph_adj_iff] at hw; rcases hw.2 with h | h
    · cases w <;> simp only [redAdjDir_sep, redAdjDir_wLeaf, redAdjDir_y1Leaf, redAdjDir_y2Leaf,
      redAdjDir_yApexLeaf, redAdjDir_wVert_y1Leaf, redAdjDir_y1Vert_y1Leaf, redAdjDir_y2Vert_y1Leaf,
        redAdjDir_yApex_y1Leaf] at h; rw [h.1, h.2]
    · simp only [redAdjDir_y1Leaf] at h
  | y2Leaf j β r =>
    refine ⟨fun ⟨_, hnotdeg⟩ ↦ (hnotdeg ⟨.y2Vert j β, by rw [redGraph_adj_iff]; exact ⟨by simp,
      Or.inl ⟨rfl, rfl⟩⟩, fun w hw ↦ ?_⟩).elim, fun ⟨_, h⟩ ↦ by simp at h⟩
    rw [redGraph_adj_iff] at hw; rcases hw.2 with h | h
    · cases w <;> simp only [redAdjDir_sep, redAdjDir_wLeaf, redAdjDir_y1Leaf, redAdjDir_y2Leaf,
      redAdjDir_yApexLeaf, redAdjDir_wVert_y2Leaf, redAdjDir_y1Vert_y2Leaf, redAdjDir_y2Vert_y2Leaf,
        redAdjDir_yApex_y2Leaf] at h; rw [h.1, h.2]
    · simp only [redAdjDir_y2Leaf] at h
  | yApexLeaf j r =>
    refine ⟨fun ⟨_, hnotdeg⟩ ↦ (hnotdeg ⟨.yApex j, by rw [redGraph_adj_iff]; exact ⟨by simp,
      Or.inl rfl⟩, fun w hw ↦ ?_⟩).elim, fun ⟨_, h⟩ ↦ by simp at h⟩
    rw [redGraph_adj_iff] at hw; rcases hw.2 with h | h
    · cases w <;> simp only [redAdjDir_sep, redAdjDir_wLeaf, redAdjDir_y1Leaf, redAdjDir_y2Leaf,
      redAdjDir_yApexLeaf, redAdjDir_wVert_yApexLeaf, redAdjDir_y1Vert_yApexLeaf,
                                                            redAdjDir_y2Vert_yApexLeaf,
                        redAdjDir_yApex_yApexLeaf] at h; rw [h]
    · simp only [redAdjDir_yApexLeaf] at h

private theorem substV_phiAtLeastLeaves (i k c base : ℕ) (v : AtomTerm) (hi : i < base) :
    (phiAtLeastLeaves c v base).substV i k =
      phiAtLeastLeaves c (if v = .var i then .const k else v) base := by
  unfold phiAtLeastLeaves
  rw [substV_foldr_existsV i k base c (Or.inl hi)]
  congr 1
  simp only [substV_and, substV_forallV, substV_eq, substV_or, substV_conjList, List.map_map]
  have hne_c : base + c ≠ i := by omega
  have hvar_c : (AtomTerm.var (base + c) = .var i) ↔ False := by
    simp [AtomTerm.var.injEq]; omega
  simp only [hne_c, ite_false, hvar_c]
  refine congrArg₂ MSOFormula.and ?_ (congrArg₂ MSOFormula.and ?_
    (congrArg (forallV _) (congrArg (MSOFormula.or _) ?_)))
  · congr 1
    refine List.map_congr_left fun r hr ↦ ?_
    rw [List.mem_range] at hr
    have : (AtomTerm.var (base + r) = .var i) ↔ False := by simp [AtomTerm.var.injEq]; omega
    simp [Function.comp, this]
  · congr 1
    rw [List.map_congr_left (g := id) fun p hp ↦ ?_, List.map_id]
    simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range] at hp
    obtain ⟨r, hr, s, ⟨hs, _⟩, rfl⟩ := hp
    have h1 : (AtomTerm.var (base + r) = .var i) ↔ False := by simp [AtomTerm.var.injEq]; omega
    have h2 : (AtomTerm.var (base + s) = .var i) ↔ False := by simp [AtomTerm.var.injEq]; omega
    simp [substV_ne, h1, h2]
  · congr 1
    refine List.map_congr_left fun r hr ↦ ?_
    rw [List.mem_range] at hr
    have : (AtomTerm.var (base + r) = .var i) ↔ False := by simp [AtomTerm.var.injEq]; omega
    simp [Function.comp, this, hvar_c]

private theorem substV_phiHasDegOne (i k base : ℕ) (v : AtomTerm) (hi : i < base) :
    (phiHasDegOne v base).substV i k =
      phiHasDegOne (if v = .var i then .const k else v) base := by
  have h1 : base ≠ i := by omega
  have h2 : base + 1 ≠ i := by omega
  have hv1 : (AtomTerm.var base = .var i) ↔ False := by simp [AtomTerm.var.injEq]; omega
  have hv2 : (AtomTerm.var (base + 1) = .var i) ↔ False := by simp [AtomTerm.var.injEq]; omega
  simp [phiHasDegOne, substV_and, substV_forallV, substV_imp, h1, h2, hv1, hv2]

theorem substV_phiS (i k base : ℕ) (v : AtomTerm) (hi : i < base) :
    (phiS v base).substV i k = phiS (if v = .var i then .const k else v) base := by
  simp [phiS, substV_and, substV_phiAtLeastLeaves i k 1 base v hi, substV_phiHasDegOne i k (base +
    2) v (by omega)]

theorem substV_phiW (i k base : ℕ) (v : AtomTerm) (hi : i < base) :
    (phiW v base).substV i k = phiW (if v = .var i then .const k else v) base := by
  simp [phiW, substV_and, substV_phiAtLeastLeaves i k 1 base v hi,
    substV_phiAtLeastLeaves i k 2 (base + 2) v (by omega)]

theorem substV_phiY1 (i k base : ℕ) (v : AtomTerm) (hi : i < base) :
    (phiY1 v base).substV i k = phiY1 (if v = .var i then .const k else v) base := by
  simp [phiY1, substV_and, substV_phiAtLeastLeaves i k 2 base v hi,
    substV_phiAtLeastLeaves i k 3 (base + 3) v (by omega)]

theorem substV_phiY2 (i k base : ℕ) (v : AtomTerm) (hi : i < base) :
    (phiY2 v base).substV i k = phiY2 (if v = .var i then .const k else v) base := by
  simp [phiY2, substV_and, substV_phiAtLeastLeaves i k 3 base v hi,
    substV_phiAtLeastLeaves i k 4 (base + 4) v (by omega)]

theorem substV_phiWYAlpha (i k : ℕ) (useY2 : Bool) (v₁ v₂ : AtomTerm) (base : ℕ)
    (hi : i < base) :
    (phiWYAlpha useY2 v₁ v₂ base).substV i k =
      phiWYAlpha useY2 (if v₁ = .var i then .const k else v₁)
        (if v₂ = .var i then .const k else v₂) base := by
  have h0 : base ≠ i := by omega
  have h1 : base + 1 ≠ i := by omega
  have h2 : base + 2 ≠ i := by omega
  have hv0 : (AtomTerm.var base = .var i) ↔ False := by simp [AtomTerm.var.injEq]; omega
  have hv1 : (AtomTerm.var (base + 1) = .var i) ↔ False := by simp [AtomTerm.var.injEq]; omega
  have hv2 : (AtomTerm.var (base + 2) = .var i) ↔ False := by simp [AtomTerm.var.injEq]; omega
  cases useY2 <;>
    simp [phiWYAlpha, substV_and, substV_imp, substV_iff, substV_forallV, h0, h1, h2, hv0, hv1, hv2,
      substV_phiW i k (base + 10) v₁ (by omega), substV_phiW i k (base +
        30) (.var base) (by omega), substV_phiY1 i k (base +
          20) v₂ (by omega), substV_phiY1 i k (base + 40) (.var (base +
            1)) (by omega), substV_phiY2 i k (base + 20) v₂ (by omega), substV_phiY2 i k (base +
              40) (.var (base + 1)) (by omega), substV_phiS i k (base + 50) (.var (base +
                2)) (by omega)]

theorem substV_phiWY (i k : ℕ) (v₁ v₂ : AtomTerm) (base : ℕ) (hi : i < base) :
    (phiWY v₁ v₂ base).substV i k =
      phiWY (if v₁ = .var i then .const k else v₁) (if v₂ = .var i then .const k else v₂) base := by
  simp [phiWY, substV_phiWYAlpha i k false v₁ v₂ base hi, substV_phiWYAlpha i k true v₁ v₂ (base +
    60) (by omega)]

/-- Property 4 of Lemma `lem:reduction` (`vimeta.tex:769-772`): `φ_{WY}` characterizes matching
`S`-neighborhoods between `W_i` and `Y_j^α`. -/
theorem models_phiWY_iff {n m k : ℕ} (hn : n ≤ 2 ^ (k ^ 2)) (hk : 1 ≤ k)
    {edges : Fin m → Fin n × Fin n} (hno : NoSepDegOne (k := k) edges)
    {ℓ : ℕ → Option (RedVert n m k)} {𝒞 : ℕ → Option (Set (RedVert n m k))}
    {t₁ t₂ base : ℕ} {v₁ v₂ : RedVert n m k}
    (ht₁ : t₁ < base) (ht₂ : t₂ < base) (hl₁ : ℓ t₁ = some v₁) (hl₂ : ℓ t₂ = some v₂) :
    Models ⟨redGraph edges, ℓ, 𝒞⟩ (phiWY (.const t₁) (.const t₂) base) ↔
      ∃ (i : Fin n) (j : Fin m) (β₁ β₂ : Fin k), v₁ = .wVert i β₁ ∧
        ((v₂ = .y1Vert j β₂ ∧ (edges j).1 = i) ∨ (v₂ = .y2Vert j β₂ ∧ (edges j).2 = i)) := by
  set T0 : Triplet (RedVert n m k) := ⟨redGraph edges, ℓ, 𝒞⟩
  have hAlpha : ∀ (useY2 : Bool) (b : ℕ), t₁ < b → t₂ < b →
      (Models T0 (phiWYAlpha useY2 (.const t₁) (.const t₂) b) ↔
        ∃ (i : Fin n) (j : Fin m) (β₁ β₂ : Fin k), v₁ = .wVert i β₁ ∧
          if useY2 then v₂ = .y2Vert j β₂ ∧ (edges j).2 = i
          else v₂ = .y1Vert j β₂ ∧ (edges j).1 = i) := by
    intro useY2 b htb1 htb2
    simp only [phiWYAlpha, models_and, models_forallV, models_or, models_neg, models_existsV,
      models_imp, models_iff, substV_and, substV_forallV, substV_imp, substV_iff,         substV_eq,
        substV_adj, substV_or, substV_neg, substV_existsV, show b + 1 ≠
          b by omega, show b + 2 ≠ b by omega, show b + 2 ≠
            b + 1 by omega, substV_phiW b b (b + 30) _ (by omega), substV_phiS (b + 2) (b + 2) (b +
              50) _ (by omega), substV_phiS b b (b + 50) _ (by omega), substV_phiS (b + 1) (b +
                1) (b + 50) _ (by omega), ite_true, show (AtomTerm.const t₁ = .var b) ↔
                  False by simp, show (AtomTerm.const t₂ = .var b) ↔
                    False by simp, show (AtomTerm.const b = .var (b + 1)) ↔
                      False by simp, show (AtomTerm.const t₂ = .var (b + 1)) ↔
                        False by simp, show (AtomTerm.var (b + 1) = .var b) ↔
                          False by simp [AtomTerm.var.injEq], show (AtomTerm.var (b + 2) = .var b) ↔
                            False by simp [AtomTerm.var.injEq], show (AtomTerm.var (b + 2) =
                              .var (b + 1)) ↔
                                False by simp [AtomTerm.var.injEq], show (AtomTerm.const b =
                                  .var (b + 2)) ↔
                                    False by simp, show (AtomTerm.const (b + 1) = .var (b + 2)) ↔
                                      False by simp, ite_false]
    rw [models_phiW_iff hk hno (show t₁ < b + 10 by omega) hl₁]
    have hY_iff : Models T0 ((if useY2 then phiY2 else phiY1) (.const t₂) (b + 20)) ↔
        ∃ j β₂, if useY2 then v₂ = .y2Vert j β₂ else v₂ = .y1Vert j β₂ := by
      cases useY2
      · simpa using models_phiY1_iff hk hno (show t₂ < b + 20 by omega) hl₂
      · simpa using models_phiY2_iff hk hno (show t₂ < b + 20 by omega) hl₂
    rw [hY_iff]
    constructor
    · rintro ⟨⟨i, β₁, rfl⟩, ⟨j, β₂, hv2⟩, hmatch⟩
      refine ⟨i, j, β₁, β₂, rfl, ?_⟩
      cases useY2
      · simp only [Bool.false_eq_true, ite_false] at hv2 hmatch ⊢
        subst hv2
        refine ⟨rfl, ?_⟩
        by_contra hne
        obtain ⟨β, hβ⟩ := redGraph_distinguish_W hn hk edges (Ne.symm hne)
        specialize hmatch (.wVert i β)
        let T1 := T0.updateLabel b (.wVert i β)
        have hl_b : T1.label b = some (.wVert i β) := by simp [T1]
        have hl_t1 : T1.label t₁ = some (.wVert i β₁) := by
          simp [T1, T0, Function.update_of_ne (by omega : t₁ ≠ b), hl₁]
        have hl_t2 : T1.label t₂ = some (.y1Vert j β₂) := by
          simp [T1, T0, Function.update_of_ne (by omega : t₂ ≠ b), hl₂]
        simp only [T1, T0, updateLabel_eq_mk] at hmatch hl_b
        rw [models_phiW_iff hk hno (show b < b + 30 by omega) hl_b] at hmatch
        have hnot_out : ¬ (¬ Models T1 (adj (.const b) (.const t₁)) ∧
            ¬ Models T1 (eq (.const b) (.const t₁))) := by
          intro ⟨hna, hne'⟩
          by_cases hβeq : β = β₁
          · subst hβeq; exact hne' (by unfold Models; exact ⟨_, _, hl_b, hl_t1, rfl⟩)
          · apply hna; unfold Models; simp only [T1, T0, updateLabel_eq_mk]
            exact ⟨_, _, hl_b, hl_t1, by rw [redGraph_adj_iff]; exact ⟨by simp [hβeq], Or.inl ⟨rfl,
              hβeq⟩⟩⟩
        rcases hmatch with hnotW | hnotadj | ⟨u₄, hu₄⟩
        · exact hnotW ⟨i, β, rfl⟩
        · exact hnot_out hnotadj
        · rcases hu₄ with ⟨hu₄Y, hu₄cl, hu₄S⟩
          let T2 := T1.updateLabel (b + 1) u₄
          have hl4 : T2.label (b + 1) = some u₄ := by simp [T2]
          have hlb' : T2.label b = some (.wVert i β) := by simp [T2, T1]
          have hlt2' : T2.label t₂ = some (.y1Vert j β₂) := by
            simp [T2, Function.update_of_ne (by omega : t₂ ≠ b + 1), hl_t2]
          simp only [substV_phiY1 (b + 1) (b + 1) (b + 40) _ (by omega), substV_phiY1 b b (b +
            40) _ (by omega), show (AtomTerm.var (b + 1) = .var b) ↔
              False by simp [AtomTerm.var.injEq], ite_true, ite_false] at hu₄Y
          simp only [T2, T1, T0, updateLabel_eq_mk] at hl4 hlb' hlt2'
          rw [models_phiY1_iff hk hno (show b + 1 < b + 40 by omega) hl4] at hu₄Y
          obtain ⟨j', β', rfl⟩ := hu₄Y
          have hj' : j' = j := by
            rcases hu₄cl with hadj | heq
            · unfold Models at hadj; simp only [] at hadj
              obtain ⟨_, _, h1, h2, hadj⟩ := hadj; rw [hl4] at h1; rw [hlt2'] at h2
              obtain ⟨rfl⟩ := Option.some.inj h1; obtain ⟨rfl⟩ := Option.some.inj h2
              rw [redGraph_adj_iff] at hadj
              rcases hadj.2 with h | h <;> simp only [redAdjDir_y1Vert_y1Vert] at h
              · exact h.1
              · exact h.1.symm
            · unfold Models at heq; simp only [] at heq
              obtain ⟨_, _, h1, h2, heq⟩ := heq; rw [hl4] at h1; rw [hlt2'] at h2
              obtain ⟨rfl⟩ := Option.some.inj h1; obtain ⟨rfl⟩ := Option.some.inj h2
              exact (RedVert.y1Vert.inj heq).1
          rcases hj' with rfl; obtain ⟨idx, hidx⟩ := hβ β'
          specialize hu₄S (.sep idx)
          let T3 := T2.updateLabel (b + 2) (.sep idx)
          have hl5 : T3.label (b + 2) = some (.sep idx) := by simp [T3]
          have hlb'' : T3.label b = some (.wVert i β) := by simp [T3, T2, T1]
          have hl4'' : T3.label (b + 1) = some (.y1Vert j' β') := by simp [T3, T2]
          simp only [T3, T2, T1, T0, updateLabel_eq_mk] at hl5 hlb'' hl4''
          rw [models_phiS_iff hk hno (show b + 2 < b + 50 by omega) hl5] at hu₄S
          have hiff := hu₄S ⟨idx, rfl⟩
          have hright : (redGraph edges).Adj (.sep idx) (.y1Vert j' β') ↔
              (redGraph edges).Adj (.wVert (edges j').1 β') (.sep idx) := by
            simp [redGraph_adj_iff]
          apply hidx; constructor
          · intro h; have h1 : Models T3 (adj (.const (b + 2)) (.const b)) := by
              unfold Models; exact ⟨_, _, hl5, hlb'', h.symm⟩
            have h2 := hiff.mp h1; unfold Models at h2
            simp only [] at h2
            obtain ⟨_, _, h5', h4', hadj'⟩ := h2; rw [hl5] at h5'; rw [hl4''] at h4'
            obtain ⟨rfl⟩ := Option.some.inj h5'; obtain ⟨rfl⟩ := Option.some.inj h4'
            exact hright.mp hadj'
          · intro h; have h1 : Models T3 (adj (.const (b + 2)) (.const (b + 1))) := by
              unfold Models; exact ⟨_, _, hl5, hl4'', hright.mpr h⟩
            have h2 := hiff.mpr h1; unfold Models at h2
            simp only [] at h2
            obtain ⟨_, _, h5', hb', hadj'⟩ := h2; rw [hl5] at h5'; rw [hlb''] at hb'
            obtain ⟨rfl⟩ := Option.some.inj h5'; obtain ⟨rfl⟩ := Option.some.inj hb'
            exact hadj'.symm
      · simp only [ite_true] at hv2 hmatch ⊢
        subst hv2
        refine ⟨rfl, ?_⟩
        by_contra hne
        obtain ⟨β, hβ⟩ := redGraph_distinguish_W hn hk edges (Ne.symm hne)
        specialize hmatch (.wVert i β)
        let T1 := T0.updateLabel b (.wVert i β)
        have hl_b : T1.label b = some (.wVert i β) := by simp [T1]
        have hl_t1 : T1.label t₁ = some (.wVert i β₁) := by
          simp [T1, T0, Function.update_of_ne (by omega : t₁ ≠ b), hl₁]
        have hl_t2 : T1.label t₂ = some (.y2Vert j β₂) := by
          simp [T1, T0, Function.update_of_ne (by omega : t₂ ≠ b), hl₂]
        simp only [T1, T0, updateLabel_eq_mk] at hmatch hl_b
        rw [models_phiW_iff hk hno (show b < b + 30 by omega) hl_b] at hmatch
        have hnot_out : ¬ (¬ Models T1 (adj (.const b) (.const t₁)) ∧
            ¬ Models T1 (eq (.const b) (.const t₁))) := by
          intro ⟨hna, hne'⟩
          by_cases hβeq : β = β₁
          · subst hβeq; exact hne' (by unfold Models; exact ⟨_, _, hl_b, hl_t1, rfl⟩)
          · apply hna; unfold Models; simp only [T1, T0, updateLabel_eq_mk]
            exact ⟨_, _, hl_b, hl_t1, by rw [redGraph_adj_iff]; exact ⟨by simp [hβeq], Or.inl ⟨rfl,
              hβeq⟩⟩⟩
        rcases hmatch with hnotW | hnotadj | ⟨u₄, hu₄⟩
        · exact hnotW ⟨i, β, rfl⟩
        · exact hnot_out hnotadj
        · rcases hu₄ with ⟨hu₄Y, hu₄cl, hu₄S⟩
          let T2 := T1.updateLabel (b + 1) u₄
          have hl4 : T2.label (b + 1) = some u₄ := by simp [T2]
          have hlb' : T2.label b = some (.wVert i β) := by simp [T2, T1]
          have hlt2' : T2.label t₂ = some (.y2Vert j β₂) := by
            simp [T2, Function.update_of_ne (by omega : t₂ ≠ b + 1), hl_t2]
          simp only [substV_phiY2 (b + 1) (b + 1) (b + 40) _ (by omega), substV_phiY2 b b (b +
            40) _ (by omega), show (AtomTerm.var (b + 1) = .var b) ↔
              False by simp [AtomTerm.var.injEq], ite_true, ite_false] at hu₄Y
          simp only [T2, T1, T0, updateLabel_eq_mk] at hl4 hlb' hlt2'
          rw [models_phiY2_iff hk hno (show b + 1 < b + 40 by omega) hl4] at hu₄Y
          obtain ⟨j', β', rfl⟩ := hu₄Y
          have hj' : j' = j := by
            rcases hu₄cl with hadj | heq
            · unfold Models at hadj; simp only [] at hadj
              obtain ⟨_, _, h1, h2, hadj⟩ := hadj; rw [hl4] at h1; rw [hlt2'] at h2
              obtain ⟨rfl⟩ := Option.some.inj h1; obtain ⟨rfl⟩ := Option.some.inj h2
              rw [redGraph_adj_iff] at hadj
              rcases hadj.2 with h | h <;> simp only [redAdjDir_y2Vert_y2Vert] at h
              · exact h.1
              · exact h.1.symm
            · unfold Models at heq; simp only [] at heq
              obtain ⟨_, _, h1, h2, heq⟩ := heq; rw [hl4] at h1; rw [hlt2'] at h2
              obtain ⟨rfl⟩ := Option.some.inj h1; obtain ⟨rfl⟩ := Option.some.inj h2
              exact (RedVert.y2Vert.inj heq).1
          rcases hj' with rfl; obtain ⟨idx, hidx⟩ := hβ β'
          specialize hu₄S (.sep idx)
          let T3 := T2.updateLabel (b + 2) (.sep idx)
          have hl5 : T3.label (b + 2) = some (.sep idx) := by simp [T3]
          have hlb'' : T3.label b = some (.wVert i β) := by simp [T3, T2, T1]
          have hl4'' : T3.label (b + 1) = some (.y2Vert j' β') := by simp [T3, T2]
          simp only [T3, T2, T1, T0, updateLabel_eq_mk] at hl5 hlb'' hl4''
          rw [models_phiS_iff hk hno (show b + 2 < b + 50 by omega) hl5] at hu₄S
          have hiff := hu₄S ⟨idx, rfl⟩
          have hright : (redGraph edges).Adj (.sep idx) (.y2Vert j' β') ↔
              (redGraph edges).Adj (.wVert (edges j').2 β') (.sep idx) := by
            simp [redGraph_adj_iff]
          apply hidx; constructor
          · intro h; have h1 : Models T3 (adj (.const (b + 2)) (.const b)) := by
              unfold Models; exact ⟨_, _, hl5, hlb'', h.symm⟩
            have h2 := hiff.mp h1; unfold Models at h2
            simp only [] at h2
            obtain ⟨_, _, h5', h4', hadj'⟩ := h2; rw [hl5] at h5'; rw [hl4''] at h4'
            obtain ⟨rfl⟩ := Option.some.inj h5'; obtain ⟨rfl⟩ := Option.some.inj h4'
            exact hright.mp hadj'
          · intro h; have h1 : Models T3 (adj (.const (b + 2)) (.const (b + 1))) := by
              unfold Models; exact ⟨_, _, hl5, hl4'', hright.mpr h⟩
            have h2 := hiff.mpr h1; unfold Models at h2
            simp only [] at h2
            obtain ⟨_, _, h5', hb', hadj'⟩ := h2; rw [hl5] at h5'; rw [hlb''] at hb'
            obtain ⟨rfl⟩ := Option.some.inj h5'; obtain ⟨rfl⟩ := Option.some.inj hb'
            exact hadj'.symm
    · rintro ⟨i, j, β₁, β₂, rfl, hcase⟩
      refine ⟨⟨i, β₁, rfl⟩, ⟨j, β₂, by cases useY2 <;>
            simp only [Bool.false_eq_true, ite_false, ite_true] at hcase ⊢ <;>
            exact hcase.1⟩, fun u₃ ↦ ?_⟩
      let T1 := T0.updateLabel b u₃
      have hl_b : T1.label b = some u₃ := by simp [T1]
      have hl_t1 : T1.label t₁ = some (.wVert i β₁) := by
        simp [T1, T0, Function.update_of_ne (by omega : t₁ ≠ b), hl₁]
      have hl_t2 : T1.label t₂ = some v₂ := by
        simp [T1, T0, Function.update_of_ne (by omega : t₂ ≠ b), hl₂]
      simp only [T1, T0, updateLabel_eq_mk] at hl_b ⊢
      rw [models_phiW_iff hk hno (show b < b + 30 by omega) hl_b]
      by_cases hu₃W : ∃ i' β', u₃ = .wVert i' β'
      · obtain ⟨i', β', rfl⟩ := hu₃W
        by_cases hii' : i' = i
        · rcases hii' with rfl; right; right; cases useY2
          · simp only [Bool.false_eq_true, ite_false] at hcase ⊢; obtain ⟨rfl, hedge⟩ := hcase
            refine ⟨.y1Vert j β', ?_, ?_, fun u₅ ↦ ?_⟩
            · let T2 := T1.updateLabel (b + 1) (.y1Vert j β')
              have hl4 : T2.label (b + 1) = some (.y1Vert j β') := by simp [T2]
              simp only [substV_phiY1 (b + 1) (b + 1) (b + 40) _ (by omega), substV_phiY1 b b (b +
                40) _ (by omega), show (AtomTerm.var (b + 1) = .var b) ↔
                  False by simp [AtomTerm.var.injEq], ite_true, ite_false]
              simp only [T2, T1, T0, updateLabel_eq_mk] at hl4
              rw [models_phiY1_iff hk hno (show b + 1 < b + 40 by omega) hl4]; exact ⟨j, β', rfl⟩
            · let T2 := T1.updateLabel (b + 1) (.y1Vert j β')
              have hl4 : T2.label (b + 1) = some (.y1Vert j β') := by simp [T2]
              have hlt2' : T2.label t₂ = some (.y1Vert j β₂) := by
                simp [T2, Function.update_of_ne (by omega : t₂ ≠ b + 1), hl_t2]
              by_cases hβeq : β' = β₂
              · subst hβeq; right; unfold Models; exact ⟨_, _, hl4, hlt2', rfl⟩
              · left; unfold Models; simp only [T2, T1, T0, updateLabel_eq_mk] at hl4 hlt2' ⊢
                exact ⟨_, _, hl4, hlt2', by rw [redGraph_adj_iff]; exact ⟨by simp [hβeq],
                  Or.inl ⟨rfl, hβeq⟩⟩⟩
            · let T3 := (T1.updateLabel (b + 1) (.y1Vert j β')).updateLabel (b + 2) u₅
              have hl5 : T3.label (b + 2) = some u₅ := by simp [T3]
              have hlb'' : T3.label b = some (.wVert i' β') := by simp [T3, T1]
              have hl4'' : T3.label (b + 1) = some (.y1Vert j β') := by simp [T3]
              simp only [T3, T1, T0, updateLabel_eq_mk] at hl5 hlb'' hl4''
              rw [models_phiS_iff hk hno (show b + 2 < b + 50 by omega) hl5]; rintro ⟨idx, rfl⟩
              simp only [Models, hl5, hlb'', hl4'', Option.some.injEq]; constructor
              · rintro ⟨_, _, rfl, rfl, hadj⟩; refine ⟨.sep idx, .y1Vert j β', rfl, rfl, ?_⟩
                rw [redGraph_adj_iff] at hadj ⊢; simpa [hedge] using hadj
              · rintro ⟨_, _, rfl, rfl, hadj⟩; refine ⟨.sep idx, .wVert i' β', rfl, rfl, ?_⟩
                rw [redGraph_adj_iff] at hadj ⊢; simpa [hedge] using hadj
          · simp only [ite_true] at hcase ⊢; obtain ⟨rfl, hedge⟩ := hcase
            refine ⟨.y2Vert j β', ?_, ?_, fun u₅ ↦ ?_⟩
            · let T2 := T1.updateLabel (b + 1) (.y2Vert j β')
              have hl4 : T2.label (b + 1) = some (.y2Vert j β') := by simp [T2]
              simp only [substV_phiY2 (b + 1) (b + 1) (b + 40) _ (by omega), substV_phiY2 b b (b +
                40) _ (by omega), show (AtomTerm.var (b + 1) = .var b) ↔
                  False by simp [AtomTerm.var.injEq], ite_true, ite_false]
              simp only [T2, T1, T0, updateLabel_eq_mk] at hl4
              rw [models_phiY2_iff hk hno (show b + 1 < b + 40 by omega) hl4]; exact ⟨j, β', rfl⟩
            · let T2 := T1.updateLabel (b + 1) (.y2Vert j β')
              have hl4 : T2.label (b + 1) = some (.y2Vert j β') := by simp [T2]
              have hlt2' : T2.label t₂ = some (.y2Vert j β₂) := by
                simp [T2, Function.update_of_ne (by omega : t₂ ≠ b + 1), hl_t2]
              by_cases hβeq : β' = β₂
              · subst hβeq; right; unfold Models; exact ⟨_, _, hl4, hlt2', rfl⟩
              · left; unfold Models; simp only [T2, T1, T0, updateLabel_eq_mk] at hl4 hlt2' ⊢
                exact ⟨_, _, hl4, hlt2', by rw [redGraph_adj_iff]; exact ⟨by simp [hβeq],
                  Or.inl ⟨rfl, hβeq⟩⟩⟩
            · let T3 := (T1.updateLabel (b + 1) (.y2Vert j β')).updateLabel (b + 2) u₅
              have hl5 : T3.label (b + 2) = some u₅ := by simp [T3]
              have hlb'' : T3.label b = some (.wVert i' β') := by simp [T3, T1]
              have hl4'' : T3.label (b + 1) = some (.y2Vert j β') := by simp [T3]
              simp only [T3, T1, T0, updateLabel_eq_mk] at hl5 hlb'' hl4''
              rw [models_phiS_iff hk hno (show b + 2 < b + 50 by omega) hl5]; rintro ⟨idx, rfl⟩
              simp only [Models, hl5, hlb'', hl4'', Option.some.injEq]; constructor
              · rintro ⟨_, _, rfl, rfl, hadj⟩; refine ⟨.sep idx, .y2Vert j β', rfl, rfl, ?_⟩
                rw [redGraph_adj_iff] at hadj ⊢; simpa [hedge] using hadj
              · rintro ⟨_, _, rfl, rfl, hadj⟩; refine ⟨.sep idx, .wVert i' β', rfl, rfl, ?_⟩
                rw [redGraph_adj_iff] at hadj ⊢; simpa [hedge] using hadj
        · right; left; simp only [T1, T0, updateLabel_eq_mk] at hl_t1; refine ⟨?_, ?_⟩
          · intro hadj; unfold Models at hadj; simp only [] at hadj
            obtain ⟨_, _, h1, h2, hadj⟩ := hadj; rw [hl_b] at h1; rw [hl_t1] at h2
            obtain ⟨rfl⟩ := Option.some.inj h1; obtain ⟨rfl⟩ := Option.some.inj h2
            rw [redGraph_adj_iff] at hadj
            rcases hadj.2 with h | h <;> simp only [redAdjDir_wVert_wVert] at h
            · exact hii' h.1
            · exact hii' h.1.symm
          · intro heq; unfold Models at heq; simp only [] at heq
            obtain ⟨_, _, h1, h2, heq⟩ := heq; rw [hl_b] at h1; rw [hl_t1] at h2
            obtain ⟨rfl⟩ := Option.some.inj h1; obtain ⟨rfl⟩ := Option.some.inj h2
            exact hii' (RedVert.wVert.inj heq).1
      · left; exact hu₃W
  simp only [phiWY, models_or]
  rw [hAlpha false base ht₁ ht₂, hAlpha true (base + 60) (by omega) (by omega)]
  exact ⟨fun | .inl ⟨i, j, β₁, β₂, hv, h1⟩ => ⟨i, j, β₁, β₂, hv, Or.inl h1⟩
             | .inr ⟨i, j, β₁, β₂, hv, h2⟩ => ⟨i, j, β₁, β₂, hv, Or.inr h2⟩,
         fun | ⟨i, j, β₁, β₂, hv, .inl h1⟩ => Or.inl ⟨i, j, β₁, β₂, hv, h1⟩
             | ⟨i, j, β₁, β₂, hv, .inr h2⟩ => Or.inr ⟨i, j, β₁, β₂, hv, h2⟩⟩

/-- Property 5 of Lemma `lem:reduction` (`vimeta.tex:774-776`): `φ_{adj}` characterizes adjacency
between the original graph vertices represented by `W_i` and `W_{i'}`. -/
theorem models_phiAdj_iff {n m k : ℕ} (hn : n ≤ 2 ^ (k ^ 2)) (hk : 1 ≤ k)
    {edges : Fin m → Fin n × Fin n} (hno : NoSepDegOne (k := k) edges)
    {ℓ : ℕ → Option (RedVert n m k)} {𝒞 : ℕ → Option (Set (RedVert n m k))}
    {t₁ t₂ base : ℕ} {v₁ v₂ : RedVert n m k}
    (ht₁ : t₁ < base) (ht₂ : t₂ < base) (hl₁ : ℓ t₁ = some v₁) (hl₂ : ℓ t₂ = some v₂) :
    Models ⟨redGraph edges, ℓ, 𝒞⟩ (phiAdj (.const t₁) (.const t₂) base) ↔
      ∃ (i i' : Fin n) (β₁ β₂ : Fin k), v₁ = .wVert i β₁ ∧ v₂ = .wVert i' β₂ ∧
        ∃ j : Fin m, (edges j = (i, i') ∨ edges j = (i', i)) := by
  set T0 : Triplet (RedVert n m k) := ⟨redGraph edges, ℓ, 𝒞⟩
  simp only [phiAdj, models_and, models_existsV, models_or, models_neg, substV_and, substV_adj,
    substV_or, substV_neg, substV_existsV, show base + 1 ≠
      base by omega, show base + 2 ≠ base by omega, show base + 2 ≠
        base + 1 by omega, substV_phiY1 base base (base +
          30) _ (by omega), substV_phiY2 base base (base +
            40) _ (by omega), substV_phiY1 base base (base +
              50) _ (by omega), substV_phiY2 base base (base +
                60) _ (by omega), substV_phiWY base base _ _ (base +
                  70) (by omega), substV_phiWY base base _ _ (base +
                    200) (by omega), substV_phiS base base (base +
                      330) _ (by omega), substV_phiY1 (base + 1) (base + 1) (base +
                        30) _ (by omega), substV_phiY2 (base + 1) (base + 1) (base +
                          40) _ (by omega), substV_phiY1 (base + 1) (base + 1) (base +
                            50) _ (by omega), substV_phiY2 (base + 1) (base + 1) (base +
                              60) _ (by omega), substV_phiWY (base + 1) (base + 1) _ _ (base +
                                70) (by omega), substV_phiWY (base + 1) (base + 1) _ _ (base +
                                  200) (by omega), substV_phiS (base + 1) (base + 1) (base +
                                    330) _ (by omega), substV_phiS (base + 2) (base + 2) (base +
                                      330) _ (by omega), show (AtomTerm.var (base + 1) =
                                        .var base) ↔ False by simp [AtomTerm.var.injEq],
                                          show (AtomTerm.var (base + 2) = .var base) ↔
                                            False by simp [AtomTerm.var.injEq],
                                              show (AtomTerm.var (base + 2) = .var (base + 1)) ↔
                                                False by simp [AtomTerm.var.injEq],
                                                  show (AtomTerm.const t₁ = .var base) ↔
                                                    False by simp, show (AtomTerm.const t₂ =
                                                      .var base) ↔ False by simp,
                                                        show (AtomTerm.const base =
                                                          .var (base + 1)) ↔
                                                            False by simp, show (AtomTerm.const t₁ =
                                                              .var (base + 1)) ↔ False by simp,
                                                                  show (AtomTerm.const t₂ =
                                                                    .var (base + 1)) ↔
                                                                      False by simp,
      show (AtomTerm.const base = .var (base + 2)) ↔ False by simp,
      show (AtomTerm.const (base + 1) = .var (base + 2)) ↔ False by simp, ite_true, ite_false]
  rw [models_phiW_iff hk hno (show t₁ < base +
    10 by omega) hl₁, models_phiW_iff hk hno (show t₂ < base + 20 by omega) hl₂]
  constructor
  · rintro ⟨⟨i, β₁, rfl⟩, ⟨i', β₂, rfl⟩, u₃, u₄, hY, hWY1, hWY2, u₅, hnotS, hadj35, hadj45⟩
    let T2 := (T0.updateLabel base u₃).updateLabel (base + 1) u₄
    have hlb : T2.label base = some u₃ := by
      simp [T2]
    have hlb1 : T2.label (base + 1) = some u₄ := by simp [T2]
    have hlt1 : T2.label t₁ = some (.wVert i β₁) := by
      simp [T2, T0, Function.update_of_ne (by omega : t₁ ≠
        base + 1), Function.update_of_ne (by omega : t₁ ≠ base), hl₁]
    have hlt2 : T2.label t₂ = some (.wVert i' β₂) := by
      simp [T2, T0, Function.update_of_ne (by omega : t₂ ≠
        base + 1), Function.update_of_ne (by omega : t₂ ≠ base), hl₂]
    simp only [T2, T0, updateLabel_eq_mk] at hlb hlb1 hlt1 hlt2 hWY1 hWY2 hY hnotS
    rw [models_phiWY_iff hn hk hno (by omega) (by omega) hlt1 hlb] at hWY1
    rw [models_phiWY_iff hn hk hno (by omega) (by omega) hlt2 hlb1] at hWY2
    rw [models_phiY1_iff hk hno (by omega) hlb, models_phiY2_iff hk hno (by omega) hlb1,
      models_phiY1_iff hk hno (by omega) hlb1, models_phiY2_iff hk hno (by omega) hlb] at hY
    let T3 := T2.updateLabel (base + 2) u₅
    have hl5 : T3.label (base + 2) = some u₅ := by simp [T3]
    have hlb' : T3.label base = some u₃ := by simp [T3, T2]
    have hlb1' : T3.label (base + 1) = some u₄ := by simp [T3, T2]
    simp only [T3, T2, T0, updateLabel_eq_mk] at hl5 hlb' hlb1' hnotS
    rw [models_phiS_iff hk hno (show base + 2 < base + 330 by omega) hl5] at hnotS
    unfold Models at hadj35 hadj45
    obtain ⟨_, _, h3a, h5a, hadj35'⟩ := hadj35
    obtain ⟨_, _, h4a, h5b, hadj45'⟩ := hadj45
    simp only [T0, updateLabel_eq_mk] at h3a h5a h4a h5b
    rw [hlb'] at h3a; rw [hl5] at h5a; rw [hlb1'] at h4a; rw [hl5] at h5b
    obtain ⟨rfl⟩ := Option.some.inj h3a; obtain ⟨rfl⟩ := Option.some.inj h5a
    obtain ⟨rfl⟩ := Option.some.inj h4a; obtain ⟨rfl⟩ := Option.some.inj h5b
    have h_same_j : ∀ {j₁ j₂ : Fin m} {γ₁ γ₂ : Fin k}, (redGraph edges).Adj (.y1Vert j₁ γ₁) u₅ →
        (redGraph edges).Adj (.y2Vert j₂ γ₂) u₅ → j₁ = j₂ := by
      intro j₁ j₂ γ₁ γ₂ h1 h2
      rw [redGraph_adj_iff] at h1 h2
      have h1' : u₅ = .yApex j₁ ∨ (∃ β, u₅ = .y1Vert j₁ β) ∨ (∃ β r, u₅ = .y1Leaf j₁ β r) := by
        cases u₅ with
        | sep _ => exact (hnotS ⟨_, rfl⟩).elim
        | y1Vert _ _ =>
          rcases h1.2 with h | h
          · exact Or.inr (Or.inl ⟨_, by rw [(redAdjDir_y1Vert_y1Vert _ _ _ _ _).mp h |>.1]⟩)
          · exact Or.inr (Or.inl ⟨_, by rw [(redAdjDir_y1Vert_y1Vert _ _ _ _ _).mp h |>.1]⟩)
        | y1Leaf _ _ _ =>
          rcases h1.2 with h | h
          · exact Or.inr (Or.inr ⟨_, _, by rw [(redAdjDir_y1Vert_y1Leaf _ _ _ _ _ _).mp h |>.1]⟩)
          · exact (redAdjDir_y1Leaf _ _ _ _ _ |>.mp h).elim
        | yApex _ =>
          rcases h1.2 with h | h
          · exact Or.inl (by rw [(redAdjDir_y1Vert_yApex _ _ _ _).mp h])
          · exact (redAdjDir_yApex_y1Vert _ _ _ _ |>.mp h).elim
        | _ => rcases h1.2 with h | h <;> simp at h
      have h2' : u₅ = .yApex j₂ ∨ (∃ β, u₅ = .y2Vert j₂ β) ∨ (∃ β r, u₅ = .y2Leaf j₂ β r) := by
        cases u₅ with
        | sep _ => exact (hnotS ⟨_, rfl⟩).elim
        | y2Vert _ _ =>
          rcases h2.2 with h | h
          · exact Or.inr (Or.inl ⟨_, by rw [(redAdjDir_y2Vert_y2Vert _ _ _ _ _).mp h |>.1]⟩)
          · exact Or.inr (Or.inl ⟨_, by rw [(redAdjDir_y2Vert_y2Vert _ _ _ _ _).mp h |>.1]⟩)
        | y2Leaf _ _ _ =>
          rcases h2.2 with h | h
          · exact Or.inr (Or.inr ⟨_, _, by rw [(redAdjDir_y2Vert_y2Leaf _ _ _ _ _ _).mp h |>.1]⟩)
          · exact (redAdjDir_y2Leaf _ _ _ _ _ |>.mp h).elim
        | yApex _ =>
          rcases h2.2 with h | h
          · exact Or.inl (by rw [(redAdjDir_y2Vert_yApex _ _ _ _).mp h])
          · exact (redAdjDir_yApex_y2Vert _ _ _ _ |>.mp h).elim
        | _ => rcases h2.2 with h | h <;> simp at h
      rcases h1' with rfl | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;>
        rcases h2' with h | ⟨_, h⟩ | ⟨_, _, h⟩ <;>
        first | exact RedVert.yApex.inj h | cases h
    rcases hY with ⟨⟨j₁, γ₁, rfl⟩, ⟨j₂, γ₂, rfl⟩⟩ | ⟨⟨j₂, γ₂, rfl⟩, ⟨j₁, γ₁, rfl⟩⟩
    · obtain ⟨i1, j1, _, _, hi1, h1⟩ := hWY1; obtain ⟨i2, j2, _, _, hi2, h2⟩ := hWY2
      obtain ⟨rfl, _⟩ := RedVert.wVert.inj hi1; obtain ⟨rfl, _⟩ := RedVert.wVert.inj hi2
      simp only [reduceCtorEq, false_and, or_false, false_or] at h1 h2
      obtain ⟨rfl, _⟩ := RedVert.y1Vert.inj h1.1; obtain ⟨rfl, _⟩ := RedVert.y2Vert.inj h2.1
      have hj : j₁ = j₂ := h_same_j hadj35' hadj45'; subst hj
      exact ⟨i, i', β₁, β₂, rfl, rfl, j₁, Or.inl (Prod.ext h1.2 h2.2)⟩
    · obtain ⟨i1, j1, _, _, hi1, h1⟩ := hWY1; obtain ⟨i2, j2, _, _, hi2, h2⟩ := hWY2
      obtain ⟨rfl, _⟩ := RedVert.wVert.inj hi1; obtain ⟨rfl, _⟩ := RedVert.wVert.inj hi2
      simp only [reduceCtorEq, false_and, or_false, false_or] at h1 h2
      obtain ⟨rfl, _⟩ := RedVert.y2Vert.inj h1.1; obtain ⟨rfl, _⟩ := RedVert.y1Vert.inj h2.1
      have hj : j₁ = j₂ := (h_same_j hadj45' hadj35').symm; subst hj
      exact ⟨i, i', β₁, β₂, rfl, rfl, j₁, Or.inr (Prod.ext h2.2 h1.2)⟩
  · rintro ⟨i, i', β₁, β₂, rfl, rfl, j, hedge⟩
    refine ⟨⟨i, β₁, rfl⟩, ⟨i', β₂, rfl⟩, ?_⟩
    let β0 : Fin k := ⟨0, by omega⟩
    rcases hedge with hedge | hedge
    · let T2 := (T0.updateLabel base (.y1Vert j β0)).updateLabel (base + 1) (.y2Vert j β0)
      have hlb : T2.label base = some (.y1Vert j β0) := by
        simp [T2]
      have hlb1 : T2.label (base + 1) = some (.y2Vert j β0) := by simp [T2]
      have hlt1 : T2.label t₁ = some (.wVert i β₁) := by
        simp [T2, T0, Function.update_of_ne (by omega : t₁ ≠
          base + 1), Function.update_of_ne (by omega : t₁ ≠ base), hl₁]
      have hlt2 : T2.label t₂ = some (.wVert i' β₂) := by
        simp [T2, T0, Function.update_of_ne (by omega : t₂ ≠
          base + 1), Function.update_of_ne (by omega : t₂ ≠ base), hl₂]
      simp only [T2, T0, updateLabel_eq_mk] at hlb hlb1 hlt1 hlt2
      refine ⟨.y1Vert j β0, .y2Vert j β0, ?_, ?_, ?_, .yApex j, ?_, ?_, ?_⟩
      · left; simp only [updateLabel_eq_mk]
        rw [models_phiY1_iff hk hno (by omega) hlb, models_phiY2_iff hk hno (by omega) hlb1]
        exact ⟨⟨j, β0, rfl⟩, ⟨j, β0, rfl⟩⟩
      · simp only [updateLabel_eq_mk]
        rw [models_phiWY_iff hn hk hno (by omega) (by omega) hlt1 hlb]
        exact ⟨i, j, β₁, β0, rfl, Or.inl ⟨rfl, by rw [hedge]⟩⟩
      · simp only [updateLabel_eq_mk]
        rw [models_phiWY_iff hn hk hno (by omega) (by omega) hlt2 hlb1]
        exact ⟨i', j, β₂, β0, rfl, Or.inr ⟨rfl, by rw [hedge]⟩⟩
      · let T3 := T2.updateLabel (base + 2) (.yApex j)
        have hl5 : T3.label (base + 2) = some (.yApex j) := by simp [T3]
        simp only [T3, T2, T0, updateLabel_eq_mk] at hl5 ⊢
        rw [models_phiS_iff hk hno (show base + 2 < base + 330 by omega) hl5]
        rintro ⟨_, h⟩; simp at h
      · unfold Models; simp only [T0, updateLabel_eq_mk]
        refine ⟨.y1Vert j β0, .yApex j, by simp, by simp, ?_⟩
        rw [redGraph_adj_iff]
        exact ⟨by simp, Or.inl rfl⟩
      · unfold Models; simp only [T0, updateLabel_eq_mk]
        refine ⟨.y2Vert j β0, .yApex j, by simp, by simp, ?_⟩
        rw [redGraph_adj_iff]
        exact ⟨by simp, Or.inl rfl⟩
    · let T2 := (T0.updateLabel base (.y2Vert j β0)).updateLabel (base + 1) (.y1Vert j β0)
      have hlb : T2.label base = some (.y2Vert j β0) := by
        simp [T2]
      have hlb1 : T2.label (base + 1) = some (.y1Vert j β0) := by simp [T2]
      have hlt1 : T2.label t₁ = some (.wVert i β₁) := by
        simp [T2, T0, Function.update_of_ne (by omega : t₁ ≠
          base + 1), Function.update_of_ne (by omega : t₁ ≠ base), hl₁]
      have hlt2 : T2.label t₂ = some (.wVert i' β₂) := by
        simp [T2, T0, Function.update_of_ne (by omega : t₂ ≠
          base + 1), Function.update_of_ne (by omega : t₂ ≠ base), hl₂]
      simp only [T2, T0, updateLabel_eq_mk] at hlb hlb1 hlt1 hlt2
      refine ⟨.y2Vert j β0, .y1Vert j β0, ?_, ?_, ?_, .yApex j, ?_, ?_, ?_⟩
      · right; simp only [updateLabel_eq_mk]
        rw [models_phiY1_iff hk hno (by omega) hlb1, models_phiY2_iff hk hno (by omega) hlb]
        exact ⟨⟨j, β0, rfl⟩, ⟨j, β0, rfl⟩⟩
      · simp only [updateLabel_eq_mk]
        rw [models_phiWY_iff hn hk hno (by omega) (by omega) hlt1 hlb]
        exact ⟨i, j, β₁, β0, rfl, Or.inr ⟨rfl, by rw [hedge]⟩⟩
      · simp only [updateLabel_eq_mk]
        rw [models_phiWY_iff hn hk hno (by omega) (by omega) hlt2 hlb1]
        exact ⟨i', j, β₂, β0, rfl, Or.inl ⟨rfl, by rw [hedge]⟩⟩
      · let T3 := T2.updateLabel (base + 2) (.yApex j)
        have hl5 : T3.label (base + 2) = some (.yApex j) := by simp [T3]
        simp only [T3, T2, T0, updateLabel_eq_mk] at hl5 ⊢
        rw [models_phiS_iff hk hno (show base + 2 < base + 330 by omega) hl5]
        rintro ⟨_, h⟩; simp at h
      · unfold Models; simp only [T0, updateLabel_eq_mk]
        refine ⟨.y2Vert j β0, .yApex j, by simp, by simp, ?_⟩
        rw [redGraph_adj_iff]
        exact ⟨by simp, Or.inl rfl⟩
      · unfold Models; simp only [T0, updateLabel_eq_mk]
        refine ⟨.y1Vert j β0, .yApex j, by simp, by simp, ?_⟩
        rw [redGraph_adj_iff]
        exact ⟨by simp, Or.inl rfl⟩

theorem substV_phiAdj (i k : ℕ) (v₁ v₂ : AtomTerm) (base : ℕ) (hi : i < base) :
    (phiAdj v₁ v₂ base).substV i k =
      phiAdj (if v₁ = .var i then .const k else v₁)
        (if v₂ = .var i then .const k else v₂) base := by
  have h0 : base ≠ i := by omega
  have h1 : base + 1 ≠ i := by omega
  have h2 : base + 2 ≠ i := by omega
  have hv0 : (AtomTerm.var base = .var i) ↔ False := by simp [AtomTerm.var.injEq]; omega
  have hv1 : (AtomTerm.var (base + 1) = .var i) ↔ False := by simp [AtomTerm.var.injEq]; omega
  have hv2 : (AtomTerm.var (base + 2) = .var i) ↔ False := by simp [AtomTerm.var.injEq]; omega
  simp [phiAdj, substV_and, h0, h1, h2, hv0, hv1, hv2, substV_phiW i k (base +
    10) v₁ (by omega), substV_phiW i k (base + 20) v₂ (by omega), substV_phiY1 i k (base +
      30) (.var base) (by omega), substV_phiY2 i k (base + 40) (.var (base +
        1)) (by omega), substV_phiY1 i k (base + 50) (.var (base +
          1)) (by omega), substV_phiY2 i k (base +
            60) (.var base) (by omega), substV_phiWY i k v₁ (.var base) (base +
              70) (by omega), substV_phiWY i k v₂ (.var (base + 1)) (base +
                200) (by omega), substV_phiS i k (base + 330) (.var (base + 2)) (by omega)]

end Papers.arxiv_2109_10333
