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

public import Papers.arxiv_2109_10333.ReductionFormulas

/-!
# Section 4 Formulas (`φ_C(q)`, `φ_{Col}`) and Base-Independence Congruence

This module defines the Section 4 formulas `phiClique` (`φ_C(q)`, `vimeta.tex:865-869`) and
`phiThreeCol` (`φ_{Col}`, `vimeta.tex:918-921`), together with their concrete `PrenexMSO`
encodings `phiCliquePrenex` and `phiThreeColPrenex`, quantifier counts, and exact semantic
equivalences on arbitrary nonempty graphs.

## Main definitions

* `phiClique`, `phiThreeCol`: FO/MSO formulas for `q`-Clique and 3-Coloring on `H(G)`.
* `phiWTemplate`, `phiAdjTemplate`, `phiCliquePrenex`, `phiThreeColPrenex`: concrete `PrenexMSO`
  encodings with `O(q)` FO quantifiers and `O(1)` MSO quantifiers respectively.

## Main results

* `phiCliquePrenex_isFO_and_foCount`: `(phiCliquePrenex q).isFO = true` with `O(q)` quantifiers.
* `models_phiThreeColPrenex_iff`: exact semantic equivalence of `phiThreeColPrenex` on nonempty
  graphs.
* `models_phiCliquePrenex_of_two_le`: exact semantic equivalence of `phiCliquePrenex q` for
  `2 ≤ q` on nonempty graphs.
-/

public section

namespace Papers.arxiv_2109_10333

open MSOFormula Triplet

/-! ### FO Sentence `φ_C` for `q`-Clique (`vimeta.tex:865-869`) and Fixed MSO Sentence `φ_{Col}` -/

/-- FO sentence `φ_C(q)` (`vimeta.tex:865-869`): asserts the existence of `q` pairwise distinct
vertices `x_0, …, x_{q-1}` in `W` such that every distinct pair among them satisfies `φ_{adj}`. -/
@[expose] def phiClique (q : ℕ) : MSOFormula :=
  let body :=
    and
      (conjList ((List.range q).map fun i => phiW (.var i) (q + 10 + 10 * i)))
      (and
        (conjList ((List.range q).flatMap fun i =>
          ((List.range q).filter fun j => i < j).map fun j => ne (.var i) (.var j)))
        (forallV q
          (forallV (q + 1)
            (or
              (conjList ((List.range q).map fun i => ne (.var q) (.var i)))
              (or
                (conjList ((List.range q).map fun i => ne (.var (q + 1)) (.var i)))
                (or
                  (eq (.var q) (.var (q + 1)))
                  (phiAdj (.var q) (.var (q + 1)) (11 * q + 20))))))))
  (List.range q).foldr (fun i acc => existsV i acc) body

/-- Fixed MSO sentence `φ_{Col}` (`vimeta.tex:918-921`): asserts the existence of 3 color sets
`X_0, X_1, X_2` covering `V(H)` such that no `φ_{adj}`-adjacent pair shares a color. -/
@[expose] def phiThreeCol : MSOFormula :=
  existsS 0
    (existsS 1
      (existsS 2
        (forallV 0
          (forallV 1
            (and
              (or (mem (.var 0) (.var 0))
                (or (mem (.var 0) (.var 1)) (mem (.var 0) (.var 2))))
              (imp (phiAdj (.var 0) (.var 1) 10)
                (and (imp (mem (.var 0) (.var 0)) (neg (mem (.var 1) (.var 0))))
                  (and (imp (mem (.var 0) (.var 1)) (neg (mem (.var 1) (.var 1))))
                    (imp (mem (.var 0) (.var 2)) (neg (mem (.var 1) (.var 2))))))))))))

/-! ### First-Orderness and Substitution Helpers for `phiW`, `phiAdj`, and `conjList` -/

theorem isFO_phiAtLeastLeaves (c : ℕ) (v : AtomTerm) (b : ℕ) :
    (phiAtLeastLeaves c v b).IsFO := by
  have hfold : ∀ (l : List ℕ) (a : MSOFormula), a.IsFO →
      (l.foldr (fun r acc => existsV (b + r) acc) a).IsFO := by
    intro l a ha; induction l with | nil => exact ha | cons _ _ ih => exact ih
  have hconj : ∀ (l : List MSOFormula), (∀ φ ∈ l, φ.IsFO) → (conjList l).IsFO := by
    intro l hl; induction l with
    | nil => trivial
    | cons a as ih =>
      cases as with
      | nil => exact hl a (by simp)
      | cons b bs => exact ⟨hl a (by simp), ih (fun φ hφ => hl φ (by simp [hφ]))⟩
  refine hfold _ _ ⟨hconj _ (by simp [IsFO]), hconj _ (fun _ h => ?_), ?_⟩
  · simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range] at h
    rcases h with ⟨_, _, _, _, rfl⟩
    trivial
  · exact ⟨trivial, hconj _ (by simp [IsFO])⟩

theorem isFO_phiW (v : AtomTerm) (b : ℕ) : (phiW v b).IsFO :=
  ⟨isFO_phiAtLeastLeaves 1 v b, isFO_phiAtLeastLeaves 2 v (b + 2)⟩

theorem isFO_phiAdj (v₁ v₂ : AtomTerm) (b : ℕ) : (phiAdj v₁ v₂ b).IsFO := by
  have hS : ∀ v b, (phiS v b).IsFO := fun v b =>
    ⟨isFO_phiAtLeastLeaves 1 v b, ⟨trivial, trivial, trivial⟩⟩
  have hY1 : ∀ v b, (phiY1 v b).IsFO := fun v b =>
    ⟨isFO_phiAtLeastLeaves 2 v b, isFO_phiAtLeastLeaves 3 v (b + 3)⟩
  have hY2 : ∀ v b, (phiY2 v b).IsFO := fun v b =>
    ⟨isFO_phiAtLeastLeaves 3 v b, isFO_phiAtLeastLeaves 4 v (b + 4)⟩
  have hWY : ∀ v₁ v₂ b, (phiWY v₁ v₂ b).IsFO := by
    intro v₁ v₂ b
    have hA : ∀ u b, (phiWYAlpha u v₁ v₂ b).IsFO := fun u b =>
      ⟨isFO_phiW _ _, ⟨by cases u with | false => exact hY1 _ _ | true => exact hY2 _ _,
        ⟨isFO_phiW _ _, ⟨⟨trivial, trivial⟩,
          ⟨by cases u with | false => exact hY1 _ _ | true => exact hY2 _ _,
            ⟨⟨trivial, trivial⟩,
              ⟨hS _ _, ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩
    exact ⟨hA false b, hA true (b + 60)⟩
  exact ⟨isFO_phiW _ _, ⟨isFO_phiW _ _, ⟨⟨⟨hY1 _ _, hY2 _ _⟩, ⟨hY1 _ _, hY2 _ _⟩⟩,
    ⟨hWY _ _ _, ⟨hWY _ _ _, ⟨hS _ _, ⟨trivial, trivial⟩⟩⟩⟩⟩⟩⟩

theorem substS_of_isFO {φ : MSOFormula} (h : φ.IsFO) (i k : ℕ) : φ.substS i k = φ := by
  induction φ with
  | mem y Y => cases Y with | var j => exact h.elim | const c => simp
  | eq _ _ | adj _ _ => rfl
  | or a b iha ihb => simp only [substS_or,     iha h.1, ihb h.2]
  | neg a ih => simp only [substS_neg,     ih h]
  | existsV j a ih => simp only [    substS_existsV, ih h]
  | existsS _ _ _ => exact h.elim

theorem substV_conjList (i k : ℕ) (l : List MSOFormula) :
    (conjList l).substV i k = conjList (l.map (MSOFormula.substV i k)) := by
  induction l with
  | nil => simp [conjList, top]
  | cons a as ih =>
    cases as with
    | nil => simp [conjList]
    | cons b bs => simp only [List.map_cons, conjList, substV_and] at ih ⊢; rw [ih]

theorem models_conjList {V : Type*} (T : Triplet V) (l : List MSOFormula) :
    Models T (conjList l) ↔ ∀ φ ∈ l, Models T φ := by
  induction l with
  | nil => simp [conjList, models_top]
  | cons a as ih =>
    cases as with
    | nil => simp [conjList]
    | cons b bs => simp [conjList, models_and, ih]

/-- Repeated vertex-variable substitution for variables `0, 1, …, q - 1`. -/
@[expose] def substVRange (q : ℕ) (φ : MSOFormula) : MSOFormula :=
  match q with
  | 0 => φ
  | q + 1 => (substVRange q φ).substV q q

/-- Repeated label update for constants `0, 1, …, q - 1`. -/
@[expose] def updateLabelRange {V : Type*} (T : Triplet V) : ∀ (q : ℕ), (Fin q → V) → Triplet V
  | 0, _ => T
  | q + 1, f => (updateLabelRange T q (fun i => f i.castSucc)).updateLabel q (f (Fin.last q))

theorem phiClique_eq (q : ℕ) :
    phiClique q =
      (List.range q).foldr (fun i acc => existsV i acc)
        (and (conjList ((List.range q).map fun i => phiW (.var i) (q + 10 + 10 * i)))
          (and (conjList ((List.range q).flatMap fun i =>
              ((List.range q).filter fun j => i < j).map fun j => ne (.var i) (.var j)))
            (forallV q (forallV (q + 1)
              (or (conjList ((List.range q).map fun i => ne (.var q) (.var i)))
                (or (conjList ((List.range q).map fun i => ne (.var (q + 1)) (.var i)))
                  (or (eq (.var q) (.var (q + 1)))
                    (phiAdj (.var q) (.var (q + 1)) (11 * q + 20))))))))) := rfl

theorem phiThreeCol_eq :
    phiThreeCol =
      existsS 0 (existsS 1 (existsS 2 (forallV 0 (forallV 1
        (and (or (mem (.var 0) (.var 0)) (or (mem (.var 0) (.var 1)) (mem (.var 0) (.var 2))))
          (imp (phiAdj (.var 0) (.var 1) 10)
            (and (imp (mem (.var 0) (.var 0)) (neg (mem (.var 1) (.var 0))))
              (and (imp (mem (.var 0) (.var 1)) (neg (mem (.var 1) (.var 1))))
                (imp (mem (.var 0) (.var 2)) (neg (mem (.var 1) (.var 2)))))))))))) := rfl

@[simp] theorem substVRange_zero (φ : MSOFormula) : substVRange 0 φ = φ := rfl
@[simp] theorem substVRange_succ (q : ℕ) (φ : MSOFormula) :
    substVRange (q + 1) φ = (substVRange q φ).substV q q := rfl
@[simp] theorem updateLabelRange_zero {V : Type*} (T : Triplet V) (f : Fin 0 → V) :
    updateLabelRange T 0 f = T := rfl
@[simp] theorem updateLabelRange_succ {V : Type*} (T : Triplet V) (q : ℕ) (f : Fin (q + 1) → V) :
    updateLabelRange T (q + 1) f =
      (updateLabelRange T q (fun i => f i.castSucc)).updateLabel q (f (Fin.last q)) := rfl

theorem updateLabelRange_label {V : Type*} (T : Triplet V) (q : ℕ) (f : Fin q → V) (r : ℕ) :
    (updateLabelRange T q f).label r =
      if hr : r < q then some (f ⟨r, hr⟩) else T.label r := by
  induction q with
  | zero => simp [updateLabelRange]
  | succ q ih =>
    simp only [updateLabelRange, Triplet.updateLabel_label]
    by_cases hrq : r = q
    · subst hrq; simp [Fin.last]
    · simp only [Function.update_of_ne hrq, ih]
      by_cases hlt : r < q
      · simp [hlt, show r < q + 1 by omega, Fin.castSucc]
      · simp [hlt, show ¬ r < q + 1 by omega]

theorem updateLabelRange_graph {V : Type*} (T : Triplet V) (q : ℕ) (f : Fin q → V) :
    (updateLabelRange T q f).graph = T.graph := by
  induction q with
  | zero => rfl
  | succ q ih => simp [updateLabelRange, ih]

theorem substVRange_phiW (q i b : ℕ) (hi : i < q) (hb : q ≤ b) :
    substVRange q (phiW (.var i) b) = phiW (.const i) b := by
  induction q with
  | zero => omega
  | succ q ih =>
    by_cases hiq : i = q
    · subst hiq
      have hnot : ∀ m ≤ i, substVRange m (phiW (.var i) b) = phiW (.var i) b := by
        intro m hm; induction m with
        | zero => rfl
        | succ m ihm =>
          simp only [substVRange, ihm (by omega), substV_phiW m m b (.var i) (by omega),
            show (AtomTerm.var i = .var m) ↔ False by simp [AtomTerm.var.injEq]; omega, ite_false]
      simp [substVRange, hnot i le_rfl, substV_phiW i i b (.var i) (by omega)]
    · simp only [substVRange, ih (by omega) (by omega), substV_phiW q q b (.const i) (by omega),
        show (AtomTerm.const i = .var q) ↔ False by simp, ite_false]

theorem substVRange_phiAdj (q a b base : ℕ) (ha : q ≤ a) (hb : q ≤ b) (hbase : q ≤ base) :
    substVRange q (phiAdj (.var a) (.var b) base) = phiAdj (.var a) (.var b) base := by
  induction q with
  | zero => rfl
  | succ q ih =>
    simp only [substVRange, ih (by omega) (by omega) (by omega),
      substV_phiAdj q q (.var a) (.var b) base (by omega),
      show (AtomTerm.var a = .var q) ↔ False by simp [AtomTerm.var.injEq]; omega,
      show (AtomTerm.var b = .var q) ↔ False by simp [AtomTerm.var.injEq]; omega, ite_false]

theorem models_foldr_existsV_range {V : Type*} (q : ℕ) (body : MSOFormula) (T : Triplet V) :
    Models T ((List.range q).foldr (fun i acc => existsV i acc) body) ↔
      ∃ f : Fin q → V, Models (updateLabelRange T q f) (substVRange q body) := by
  induction q generalizing body with
  | zero =>
    simp only [List.range_zero, List.foldr_nil, updateLabelRange, substVRange]
    exact ⟨fun h => ⟨Fin.elim0, h⟩, fun ⟨_, h⟩ => h⟩
  | succ q ih =>
    rw [List.range_succ, List.foldr_append, List.foldr_cons, List.foldr_nil, ih]
    constructor
    · rintro ⟨f, hf⟩
      have hcomm : ∀ (m : ℕ) (ψ : MSOFormula), m ≤ q →
          substVRange m (existsV q ψ) = existsV q (substVRange m ψ) := by
        intro m ψ hm; induction m with
        | zero => rfl
        | succ m ihm =>
          simp only [substVRange, ihm (by omega),             substV_existsV,             show q ≠
            m by omega, ite_false]
      rw [hcomm q body le_rfl, models_existsV] at hf
      obtain ⟨v, hv⟩ := hf
      refine ⟨Fin.snoc f v, ?_⟩
      have heq : updateLabelRange T (q + 1) (Fin.snoc f v) =
          (updateLabelRange T q f).updateLabel q v := by
        simp only [updateLabelRange, Fin.snoc_last, Fin.snoc_castSucc]
      rwa [heq]
    · rintro ⟨f, hf⟩
      refine ⟨fun i => f i.castSucc, ?_⟩
      have hcomm : ∀ (m : ℕ) (ψ : MSOFormula), m ≤ q →
          substVRange m (existsV q ψ) = existsV q (substVRange m ψ) := by
        intro m ψ hm; induction m with
        | zero => rfl
        | succ m ihm =>
          simp only [substVRange, ihm (by omega),             substV_existsV,             show q ≠
            m by omega, ite_false]
      rw [hcomm q body le_rfl, models_existsV]
      exact ⟨f (Fin.last q), hf⟩

/-! ### Concrete Prenex Encodings `phiThreeColPrenex` and `phiCliquePrenex` -/

theorem models_phiW_congr {V : Type*} {T₁ T₂ : Triplet V} {t₁ b₁ t₂ b₂ : ℕ} {v : V}
    (hG : T₁.graph = T₂.graph) (ht₁ : t₁ < b₁) (ht₂ : t₂ < b₂)
    (hl₁ : T₁.label t₁ = some v) (hl₂ : T₂.label t₂ = some v) :
    Models T₁ (phiW (.const t₁) b₁) ↔ Models T₂ (phiW (.const t₂) b₂) := by
  simp only [phiW_eq, models_and, models_neg, models_phiAtLeastLeaves_iff ht₁ hl₁,
    models_phiAtLeastLeaves_iff ht₂ hl₂,
    models_phiAtLeastLeaves_iff (show t₁ < b₁ + 2 by omega) hl₁,
    models_phiAtLeastLeaves_iff (show t₂ < b₂ + 2 by omega) hl₂, hG]

/-- Helper: `phiAdj (.const t₁) (.const t₂) b` depends only on `T.graph`, `T.label t₁`, and
`T.label t₂` whenever `t₁, t₂ < b`. -/
theorem models_phiAdj_congr {V : Type*} {T₁ T₂ : Triplet V} {t₁ t₂ b₁ s₁ s₂ b₂ : ℕ}
    {v₁ v₂ : V} (hG : T₁.graph = T₂.graph)
    (ht₁ : t₁ < b₁) (ht₂ : t₂ < b₁) (hs₁ : s₁ < b₂) (hs₂ : s₂ < b₂)
    (hl₁ : T₁.label t₁ = some v₁) (hl₂ : T₁.label t₂ = some v₂)
    (hm₁ : T₂.label s₁ = some v₁) (hm₂ : T₂.label s₂ = some v₂) :
    Models T₁ (phiAdj (.const t₁) (.const t₂) b₁) ↔
      Models T₂ (phiAdj (.const s₁) (.const s₂) b₂) := by
  have hDeg : ∀ {T T' : Triplet V} {a c a' c' : ℕ} {w : V},
      T.graph = T'.graph → a < c → a' < c' → T.label a = some w → T'.label a' = some w →
      (Models T (phiHasDegOne (.const a) c) ↔ Models T' (phiHasDegOne (.const a') c')) := by
    intro T T' a c a' c' w hG' ha ha' hla hla'
    simp only [models_phiHasDegOne_iff ha hla, models_phiHasDegOne_iff ha' hla', hG']
  have hS : ∀ {T T' : Triplet V} {a c a' c' : ℕ} {w : V},
      T.graph = T'.graph → a < c → a' < c' → T.label a = some w → T'.label a' = some w →
      (Models T (phiS (.const a) c) ↔ Models T' (phiS (.const a') c')) := by
    intro T T' a c a' c' w hG' ha ha' hla hla'
    simp only [phiS_eq, models_and, models_neg, models_phiAtLeastLeaves_iff ha hla,
      models_phiAtLeastLeaves_iff ha' hla', hDeg hG' (show a < c + 2 by omega)
        (show a' < c' + 2 by omega) hla hla', hG']
  have hY1 : ∀ {T T' : Triplet V} {a c a' c' : ℕ} {w : V},
      T.graph = T'.graph → a < c → a' < c' → T.label a = some w → T'.label a' = some w →
      (Models T (phiY1 (.const a) c) ↔ Models T' (phiY1 (.const a') c')) := by
    intro T T' a c a' c' w hG' ha ha' hla hla'
    simp only [phiY1_eq, models_and, models_neg, models_phiAtLeastLeaves_iff ha hla,
      models_phiAtLeastLeaves_iff ha' hla',
      models_phiAtLeastLeaves_iff (show a < c + 3 by omega) hla,
      models_phiAtLeastLeaves_iff (show a' < c' + 3 by omega) hla', hG']
  have hY2 : ∀ {T T' : Triplet V} {a c a' c' : ℕ} {w : V},
      T.graph = T'.graph → a < c → a' < c' → T.label a = some w → T'.label a' = some w →
      (Models T (phiY2 (.const a) c) ↔ Models T' (phiY2 (.const a') c')) := by
    intro T T' a c a' c' w hG' ha ha' hla hla'
    simp only [phiY2_eq, models_and, models_neg, models_phiAtLeastLeaves_iff ha hla,
      models_phiAtLeastLeaves_iff ha' hla',
      models_phiAtLeastLeaves_iff (show a < c + 4 by omega) hla,
      models_phiAtLeastLeaves_iff (show a' < c' + 4 by omega) hla', hG']
  have hWYAlpha : ∀ (u : Bool) {T T' : Triplet V} {a₁ a₂ c a₁' a₂' c' : ℕ} {w₁ w₂ : V},
      T.graph = T'.graph → a₁ < c → a₂ < c → a₁' < c' → a₂' < c' →
      T.label a₁ = some w₁ → T.label a₂ = some w₂ →
      T'.label a₁' = some w₁ → T'.label a₂' = some w₂ →
      (Models T (phiWYAlpha u (.const a₁) (.const a₂) c) ↔
        Models T' (phiWYAlpha u (.const a₁') (.const a₂') c')) := by
    intro u T T' a₁ a₂ c a₁' a₂' c' w₁ w₂ hG' ha₁ ha₂ ha₁' ha₂' hl1 hl2 hl1' hl2'
    simp only [phiWYAlpha_eq, models_and, models_forallV, models_or, models_neg, models_existsV,
      models_imp, models_iff, substV_and, substV_forallV, substV_imp, substV_iff,
      substV_eq, substV_adj, substV_or, substV_neg, substV_existsV,       show c + 1 ≠
        c by omega, show c + 2 ≠ c by omega, show c + 2 ≠ c + 1 by omega,
      show c' + 1 ≠ c' by omega, show c' + 2 ≠ c' by omega, show c' + 2 ≠ c' + 1 by omega,
      substV_phiW c c (c + 30) _ (by omega), substV_phiW c' c' (c' + 30) _ (by omega),
      substV_phiS (c + 2) (c + 2) (c + 50) _ (by omega),
      substV_phiS (c' + 2) (c' + 2) (c' + 50) _ (by omega),
      substV_phiS c c (c + 50) _ (by omega), substV_phiS c' c' (c' + 50) _ (by omega),
      substV_phiS (c + 1) (c + 1) (c + 50) _ (by omega),
      substV_phiS (c' + 1) (c' + 1) (c' + 50) _ (by omega),
      show (AtomTerm.const a₁ = .var c) ↔ False by simp,
      show (AtomTerm.const a₂ = .var c) ↔ False by simp,
      show (AtomTerm.const c = .var (c + 1)) ↔ False by simp,
      show (AtomTerm.const a₂ = .var (c + 1)) ↔ False by simp,
      show (AtomTerm.var (c + 1) = .var c) ↔ False by simp [AtomTerm.var.injEq],
      show (AtomTerm.var (c + 2) = .var c) ↔ False by simp [AtomTerm.var.injEq],
      show (AtomTerm.var (c + 2) = .var (c + 1)) ↔ False by simp [AtomTerm.var.injEq],
      show (AtomTerm.const c = .var (c + 2)) ↔ False by simp,
      show (AtomTerm.const (c + 1) = .var (c + 2)) ↔ False by simp,
      show (AtomTerm.const a₁' = .var c') ↔ False by simp,
      show (AtomTerm.const a₂' = .var c') ↔ False by simp,
      show (AtomTerm.const c' = .var (c' + 1)) ↔ False by simp,
      show (AtomTerm.const a₂' = .var (c' + 1)) ↔ False by simp,
      show (AtomTerm.var (c' + 1) = .var c') ↔ False by simp [AtomTerm.var.injEq],
      show (AtomTerm.var (c' + 2) = .var c') ↔ False by simp [AtomTerm.var.injEq],
      show (AtomTerm.var (c' + 2) = .var (c' + 1)) ↔ False by simp [AtomTerm.var.injEq],
      show (AtomTerm.const c' = .var (c' + 2)) ↔ False by simp,
      show (AtomTerm.const (c' + 1) = .var (c' + 2)) ↔ False by simp,
      ite_true, ite_false]
    have hW0 := models_phiW_congr hG' (show a₁ < c + 10 by omega)
      (show a₁' < c' + 10 by omega) hl1 hl1'
    have hY0 : Models T ((if u then phiY2 else phiY1) (.const a₂) (c + 20)) ↔
        Models T' ((if u then phiY2 else phiY1) (.const a₂') (c' + 20)) := by
      cases u
      · exact hY1 hG' (by omega) (by omega) hl2 hl2'
      · exact hY2 hG' (by omega) (by omega) hl2 hl2'
    refine and_congr hW0 (and_congr hY0 (forall_congr' fun u₃ => ?_))
    have hW1 : Models (T.updateLabel c u₃) (phiW (.const c) (c + 30)) ↔
        Models (T'.updateLabel c' u₃) (phiW (.const c') (c' + 30)) :=
      models_phiW_congr (v := u₃) hG' (by omega) (by omega) (by simp)
        (by simp)
    have hEq1 : Models (T.updateLabel c u₃) (eq (.const c) (.const a₁)) ↔
        Models (T'.updateLabel c' u₃) (eq (.const c') (.const a₁')) := by
      simp [Models, Function.update_of_ne (by omega : a₁ ≠ c),
        Function.update_of_ne (by omega : a₁' ≠ c'), hl1, hl1']
    have hAdj1 : Models (T.updateLabel c u₃) (adj (.const c) (.const a₁)) ↔
        Models (T'.updateLabel c' u₃) (adj (.const c') (.const a₁')) := by
      simp [Models, Function.update_of_ne (by omega : a₁ ≠ c),
        Function.update_of_ne (by omega : a₁' ≠ c'), hl1, hl1', hG']
    refine or_congr (not_congr hW1) (or_congr (and_congr (not_congr hAdj1) (not_congr hEq1))
      (exists_congr fun u₄ => ?_))
    have hY1' : Models ((T.updateLabel c u₃).updateLabel (c + 1) u₄)
          (((if u then phiY2 else phiY1) (.const (c + 1)) (c + 40))) ↔
        Models ((T'.updateLabel c' u₃).updateLabel (c' + 1) u₄)
          (((if u then phiY2 else phiY1) (.const (c' + 1)) (c' + 40))) := by
      cases u
      · exact hY1 (w := u₄) hG' (by omega) (by omega) (by simp)
          (by simp)
      · exact hY2 (w := u₄) hG' (by omega) (by omega) (by simp)
          (by simp)
    have hY_subst : ∀ (b_ : ℕ) (u_ : Bool),
        (((if u_ then phiY2 else phiY1) (.var (b_ + 1)) (b_ + 40)).substV b_ b_).substV
          (b_ + 1) (b_ + 1) = (if u_ then phiY2 else phiY1) (.const (b_ + 1)) (b_ + 40) := by
      intro b_ u_; cases u_ <;>
        simp [substV_phiY1, substV_phiY2, show b_ < b_ + 40 by omega,
          show b_ + 1 < b_ + 40 by omega,
          show (AtomTerm.var (b_ + 1) = .var b_) ↔ False by simp [AtomTerm.var.injEq]]
    rw [hY_subst c u, hY_subst c' u]
    have hEq2 : Models ((T.updateLabel c u₃).updateLabel (c + 1) u₄)
          (eq (.const (c + 1)) (.const a₂)) ↔
        Models ((T'.updateLabel c' u₃).updateLabel (c' + 1) u₄)
          (eq (.const (c' + 1)) (.const a₂')) := by
      simp [Models, Function.update_of_ne (by omega : a₂ ≠ c + 1),
        Function.update_of_ne (by omega : a₂ ≠ c), Function.update_of_ne (by omega : a₂' ≠ c' + 1),
        Function.update_of_ne (by omega : a₂' ≠ c'), hl2, hl2']
    have hAdj2 : Models ((T.updateLabel c u₃).updateLabel (c + 1) u₄)
          (adj (.const (c + 1)) (.const a₂)) ↔
        Models ((T'.updateLabel c' u₃).updateLabel (c' + 1) u₄)
          (adj (.const (c' + 1)) (.const a₂')) := by
      simp [Models, Function.update_of_ne (by omega : a₂ ≠ c + 1),
        Function.update_of_ne (by omega : a₂ ≠ c), Function.update_of_ne (by omega : a₂' ≠ c' + 1),
        Function.update_of_ne (by omega : a₂' ≠ c'), hl2, hl2', hG']
    refine and_congr hY1' (and_congr (or_congr hAdj2 hEq2) (forall_congr' fun u₅ => ?_))
    have hS1 : Models (((T.updateLabel c u₃).updateLabel (c + 1) u₄).updateLabel (c + 2) u₅)
          (phiS (.const (c + 2)) (c + 50)) ↔
        Models (((T'.updateLabel c' u₃).updateLabel (c' + 1) u₄).updateLabel (c' + 2) u₅)
          (phiS (.const (c' + 2)) (c' + 50)) :=
      hS (w := u₅) hG' (by omega) (by omega) (by simp)
        (by simp)
    have hAdj3 : Models (((T.updateLabel c u₃).updateLabel (c + 1) u₄).updateLabel (c + 2) u₅)
          (adj (.const (c + 2)) (.const c)) ↔
        Models (((T'.updateLabel c' u₃).updateLabel (c' + 1) u₄).updateLabel (c' + 2) u₅)
          (adj (.const (c' + 2)) (.const c')) := by
      simp [Models, hG']
    have hAdj4 : Models (((T.updateLabel c u₃).updateLabel (c + 1) u₄).updateLabel (c + 2) u₅)
          (adj (.const (c + 2)) (.const (c + 1))) ↔
        Models (((T'.updateLabel c' u₃).updateLabel (c' + 1) u₄).updateLabel (c' + 2) u₅)
          (adj (.const (c' + 2)) (.const (c' + 1))) := by
      simp [Models, hG']
    exact imp_congr hS1 (iff_congr hAdj3 hAdj4)
  have hWY : ∀ {T T' : Triplet V} {a₁ a₂ c a₁' a₂' c' : ℕ} {w₁ w₂ : V},
      T.graph = T'.graph → a₁ < c → a₂ < c → a₁' < c' → a₂' < c' →
      T.label a₁ = some w₁ → T.label a₂ = some w₂ →
      T'.label a₁' = some w₁ → T'.label a₂' = some w₂ →
      (Models T (phiWY (.const a₁) (.const a₂) c) ↔
        Models T' (phiWY (.const a₁') (.const a₂') c')) := by
    intro T T' a₁ a₂ c a₁' a₂' c' w₁ w₂ hG' ha₁ ha₂ ha₁' ha₂' hl1 hl2 hl1' hl2'
    simp only [phiWY_eq, models_or]
    exact or_congr (hWYAlpha false hG' ha₁ ha₂ ha₁' ha₂' hl1 hl2 hl1' hl2')
      (hWYAlpha true hG' (by omega) (by omega) (by omega) (by omega) hl1 hl2 hl1' hl2')
  simp only [phiAdj_eq, models_and, models_existsV, models_or, models_neg, substV_and,
    substV_adj, substV_or, substV_neg, substV_existsV,     show b₁ + 1 ≠ b₁ by omega, show b₁ + 2 ≠
      b₁ by omega, show b₁ + 2 ≠ b₁ + 1 by omega,
    show b₂ + 1 ≠ b₂ by omega, show b₂ + 2 ≠ b₂ by omega, show b₂ + 2 ≠ b₂ + 1 by omega,
    substV_phiY1 b₁ b₁ (b₁ + 30) _ (by omega), substV_phiY2 b₁ b₁ (b₁ + 40) _ (by omega),
    substV_phiY1 b₁ b₁ (b₁ + 50) _ (by omega), substV_phiY2 b₁ b₁ (b₁ + 60) _ (by omega),
    substV_phiWY b₁ b₁ _ _ (b₁ + 70) (by omega), substV_phiWY b₁ b₁ _ _ (b₁ + 200) (by omega),
    substV_phiS b₁ b₁ (b₁ + 330) _ (by omega),
    substV_phiY1 (b₁ + 1) (b₁ + 1) (b₁ + 30) _ (by omega),
    substV_phiY2 (b₁ + 1) (b₁ + 1) (b₁ + 40) _ (by omega),
    substV_phiY1 (b₁ + 1) (b₁ + 1) (b₁ + 50) _ (by omega),
    substV_phiY2 (b₁ + 1) (b₁ + 1) (b₁ + 60) _ (by omega),
    substV_phiWY (b₁ + 1) (b₁ + 1) _ _ (b₁ + 70) (by omega),
    substV_phiWY (b₁ + 1) (b₁ + 1) _ _ (b₁ + 200) (by omega),
    substV_phiS (b₁ + 1) (b₁ + 1) (b₁ + 330) _ (by omega),
    substV_phiS (b₁ + 2) (b₁ + 2) (b₁ + 330) _ (by omega),
    substV_phiY1 b₂ b₂ (b₂ + 30) _ (by omega), substV_phiY2 b₂ b₂ (b₂ + 40) _ (by omega),
    substV_phiY1 b₂ b₂ (b₂ + 50) _ (by omega), substV_phiY2 b₂ b₂ (b₂ + 60) _ (by omega),
    substV_phiWY b₂ b₂ _ _ (b₂ + 70) (by omega), substV_phiWY b₂ b₂ _ _ (b₂ + 200) (by omega),
    substV_phiS b₂ b₂ (b₂ + 330) _ (by omega),
    substV_phiY1 (b₂ + 1) (b₂ + 1) (b₂ + 30) _ (by omega),
    substV_phiY2 (b₂ + 1) (b₂ + 1) (b₂ + 40) _ (by omega),
    substV_phiY1 (b₂ + 1) (b₂ + 1) (b₂ + 50) _ (by omega),
    substV_phiY2 (b₂ + 1) (b₂ + 1) (b₂ + 60) _ (by omega),
    substV_phiWY (b₂ + 1) (b₂ + 1) _ _ (b₂ + 70) (by omega),
    substV_phiWY (b₂ + 1) (b₂ + 1) _ _ (b₂ + 200) (by omega),
    substV_phiS (b₂ + 1) (b₂ + 1) (b₂ + 330) _ (by omega),
    substV_phiS (b₂ + 2) (b₂ + 2) (b₂ + 330) _ (by omega),
    show (AtomTerm.var (b₁ + 1) = .var b₁) ↔ False by simp [AtomTerm.var.injEq],
    show (AtomTerm.var (b₁ + 2) = .var b₁) ↔ False by simp [AtomTerm.var.injEq],
    show (AtomTerm.var (b₁ + 2) = .var (b₁ + 1)) ↔ False by simp [AtomTerm.var.injEq],
    show (AtomTerm.const t₁ = .var b₁) ↔ False by simp,
    show (AtomTerm.const t₂ = .var b₁) ↔ False by simp,
    show (AtomTerm.const b₁ = .var (b₁ + 1)) ↔ False by simp,
    show (AtomTerm.const t₁ = .var (b₁ + 1)) ↔ False by simp,
    show (AtomTerm.const t₂ = .var (b₁ + 1)) ↔ False by simp,
    show (AtomTerm.const b₁ = .var (b₁ + 2)) ↔ False by simp,
    show (AtomTerm.const (b₁ + 1) = .var (b₁ + 2)) ↔ False by simp,
    show (AtomTerm.var (b₂ + 1) = .var b₂) ↔ False by simp [AtomTerm.var.injEq],
    show (AtomTerm.var (b₂ + 2) = .var b₂) ↔ False by simp [AtomTerm.var.injEq],
    show (AtomTerm.var (b₂ + 2) = .var (b₂ + 1)) ↔ False by simp [AtomTerm.var.injEq],
    show (AtomTerm.const s₁ = .var b₂) ↔ False by simp,
    show (AtomTerm.const s₂ = .var b₂) ↔ False by simp,
    show (AtomTerm.const b₂ = .var (b₂ + 1)) ↔ False by simp,
    show (AtomTerm.const s₁ = .var (b₂ + 1)) ↔ False by simp,
    show (AtomTerm.const s₂ = .var (b₂ + 1)) ↔ False by simp,
    show (AtomTerm.const b₂ = .var (b₂ + 2)) ↔ False by simp,
    show (AtomTerm.const (b₂ + 1) = .var (b₂ + 2)) ↔ False by simp,
    ite_true, ite_false]
  refine and_congr (models_phiW_congr hG (by omega) (by omega) hl₁ hm₁)
    (and_congr (models_phiW_congr hG (by omega) (by omega) hl₂ hm₂)
      (exists_congr fun u₃ => exists_congr fun u₄ => ?_))
  have h1 : Models ((T₁.updateLabel b₁ u₃).updateLabel (b₁ + 1) u₄)
        (phiY1 (.const b₁) (b₁ + 30)) ↔
      Models ((T₂.updateLabel b₂ u₃).updateLabel (b₂ + 1) u₄)
        (phiY1 (.const b₂) (b₂ + 30)) :=
    hY1 (w := u₃) hG (by omega) (by omega) (by simp)
      (by simp)
  have h2 : Models ((T₁.updateLabel b₁ u₃).updateLabel (b₁ + 1) u₄)
        (phiY2 (.const (b₁ + 1)) (b₁ + 40)) ↔
      Models ((T₂.updateLabel b₂ u₃).updateLabel (b₂ + 1) u₄)
        (phiY2 (.const (b₂ + 1)) (b₂ + 40)) :=
    hY2 (w := u₄) hG (by omega) (by omega) (by simp)
      (by simp)
  have h3 : Models ((T₁.updateLabel b₁ u₃).updateLabel (b₁ + 1) u₄)
        (phiY1 (.const (b₁ + 1)) (b₁ + 50)) ↔
      Models ((T₂.updateLabel b₂ u₃).updateLabel (b₂ + 1) u₄)
        (phiY1 (.const (b₂ + 1)) (b₂ + 50)) :=
    hY1 (w := u₄) hG (by omega) (by omega) (by simp)
      (by simp)
  have h4 : Models ((T₁.updateLabel b₁ u₃).updateLabel (b₁ + 1) u₄)
        (phiY2 (.const b₁) (b₁ + 60)) ↔
      Models ((T₂.updateLabel b₂ u₃).updateLabel (b₂ + 1) u₄)
        (phiY2 (.const b₂) (b₂ + 60)) :=
    hY2 (w := u₃) hG (by omega) (by omega) (by simp)
      (by simp)
  have h5 : Models ((T₁.updateLabel b₁ u₃).updateLabel (b₁ + 1) u₄)
        (phiWY (.const t₁) (.const b₁) (b₁ + 70)) ↔
      Models ((T₂.updateLabel b₂ u₃).updateLabel (b₂ + 1) u₄)
        (phiWY (.const s₁) (.const b₂) (b₂ + 70)) :=
    hWY (w₁ := v₁) (w₂ := u₃) hG (by omega) (by omega) (by omega) (by omega)
      (by simp [ Function.update_of_ne (by omega : t₁ ≠ b₁ + 1),
        Function.update_of_ne (by omega : t₁ ≠ b₁), hl₁])
      (by simp)
      (by simp [ Function.update_of_ne (by omega : s₁ ≠ b₂ + 1),
        Function.update_of_ne (by omega : s₁ ≠ b₂), hm₁])
      (by simp)
  have h6 : Models ((T₁.updateLabel b₁ u₃).updateLabel (b₁ + 1) u₄)
        (phiWY (.const t₂) (.const (b₁ + 1)) (b₁ + 200)) ↔
      Models ((T₂.updateLabel b₂ u₃).updateLabel (b₂ + 1) u₄)
        (phiWY (.const s₂) (.const (b₂ + 1)) (b₂ + 200)) :=
    hWY (w₁ := v₂) (w₂ := u₄) hG (by omega) (by omega) (by omega) (by omega)
      (by simp [ Function.update_of_ne (by omega : t₂ ≠ b₁ + 1),
        Function.update_of_ne (by omega : t₂ ≠ b₁), hl₂])
      (by simp)
      (by simp [ Function.update_of_ne (by omega : s₂ ≠ b₂ + 1),
        Function.update_of_ne (by omega : s₂ ≠ b₂), hm₂])
      (by simp)
  refine and_congr (or_congr (and_congr h1 h2) (and_congr h3 h4))
    (and_congr h5 (and_congr h6 (exists_congr fun u₅ => ?_)))
  have hS0 : Models (((T₁.updateLabel b₁ u₃).updateLabel (b₁ + 1) u₄).updateLabel (b₁ + 2) u₅)
        (phiS (.const (b₁ + 2)) (b₁ + 330)) ↔
      Models (((T₂.updateLabel b₂ u₃).updateLabel (b₂ + 1) u₄).updateLabel (b₂ + 2) u₅)
        (phiS (.const (b₂ + 2)) (b₂ + 330)) :=
    hS (w := u₅) hG (by omega) (by omega) (by simp)
      (by simp)
  have hA1 : Models (((T₁.updateLabel b₁ u₃).updateLabel (b₁ + 1) u₄).updateLabel (b₁ + 2) u₅)
        (adj (.const b₁) (.const (b₁ + 2))) ↔
      Models (((T₂.updateLabel b₂ u₃).updateLabel (b₂ + 1) u₄).updateLabel (b₂ + 2) u₅)
        (adj (.const b₂) (.const (b₂ + 2))) := by
    simp [Models, hG]
  have hA2 : Models (((T₁.updateLabel b₁ u₃).updateLabel (b₁ + 1) u₄).updateLabel (b₁ + 2) u₅)
        (adj (.const (b₁ + 1)) (.const (b₁ + 2))) ↔
      Models (((T₂.updateLabel b₂ u₃).updateLabel (b₂ + 1) u₄).updateLabel (b₂ + 2) u₅)
        (adj (.const (b₂ + 1)) (.const (b₂ + 2))) := by
    simp [Models, hG]
  exact and_congr (not_congr hS0) (and_congr hA1 hA2)

end Papers.arxiv_2109_10333
