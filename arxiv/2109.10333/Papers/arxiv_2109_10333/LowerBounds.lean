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

public import Papers.arxiv_2109_10333.LowerBoundsTime
public import Papers.arxiv_2109_10333.CliqueLowerBound
public import Papers.arxiv_2109_10333.AlgorithmTime
import CslibFrontier.Computability.Complexity.FineGrained.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith

/-!
# Section 4 Fine-Grained Lower Bounds (`thm:hard1` and Theorem 4) and Non-Vacuity Witnesses

This module formalizes the two headline fine-grained lower bounds of Section 4 of Lampis and
Mitsou, *Fine-grained Meta-Theorems for Vertex Integrity* (`arXiv:2109.10333`, LMCS 2024,
`vimeta.tex:845-954`):

## Main results

* `models_phiThreeCol_iff`: `ModelsGraph (redGraph edges) phiThreeCol` iff the original graph is
  3-colorable (for `n ≤ 2^(k^2)`, `k ≥ 1`, `NoSepDegOne edges`).
* `models_phiClique_iff`: `ModelsGraph (redGraph edges) (phiClique q)` iff the original graph has
  a `q`-clique (for loopless `edges`, `n ≤ 2^(k^2)`, `k ≥ 1`, `NoSepDegOne edges`).
* `redGraphOfGraph_models_phiThreeCol_iff`, `cliqueToFOMC_mem_iff`: exact correctness of the
  polynomial-time reductions.
* `thm_hard1_transfer_clique`, `thm_hard1`: **Theorem `thm:hard1`**:
  any `2^{o(k^2 q)} L^{O(1)}` algorithm for FO model checking on graphs of vertex integrity `k`
  yields an `n^{o(q)}` algorithm for `Clique`, contradicting `ETH`.
* `thm_hard2_transfer_threeColoring`, `thm_hard2`: **Theorem 4**: there exists a fixed MSO
  sentence `φ_{Col}` such that any `2^{2^{o(k^2)}} L^{O(1)}` algorithm for MSO model checking of
  `φ_{Col}` yields a `2^{o(|V|+|E|)}` algorithm for `ThreeColoring`, contradicting `ETH`.
* `witness_phiThreeCol_triangle`, `witness_phiClique_triangle`: public unconditional
  non-degenerate joint-hypothesis witnesses.
-/

public section

namespace Papers.arxiv_2109_10333

open Cslib.Complexity Turing.MultiTapeTM
open PaperLib.SimpleGraph Triplet MSOFormula PrenexMSO

/-! ### Private Substitution Helpers for `models_phiClique_iff` -/

private theorem updateLabelRange_label_of_lt {V : Type*} (T : Triplet V) (q : ℕ) (f : Fin q → V)
    (r : ℕ) (hr : r < q) : (updateLabelRange T q f).label r = some (f ⟨r, hr⟩) := by
  simp [updateLabelRange_label, hr]

private theorem substVRange_ne_aux (d : ℕ) (u₁ u₂ : AtomTerm) :
    substVRange d (ne u₁ u₂) =
      ne (match u₁ with | .var j => if j < d then .const j else .var j | x => x)
         (match u₂ with | .var j => if j < d then .const j else .var j | x => x) := by
  induction d with
  | zero => cases u₁ <;> cases u₂ <;> rfl
  | succ d ih =>
    rw [substVRange_succ, ih]
    cases u₁ <;> cases u₂ <;> simp only [MSOFormula.ne_eq, substV_neg, substV_eq]
    · split_ifs <;> simp_all <;> omega
    · split_ifs <;> simp_all <;> omega
    · split_ifs <;> simp_all <;> omega
    · simp

private theorem substV_forallV_ne {i j k : ℕ} (h : k ≠ i) (φ : MSOFormula) :
    (forallV k φ).substV i j = forallV k (φ.substV i j) := by
  simp [h]

private theorem substVRange_ne_pair (q a b : ℕ) (ha : a < q) (hb : b < q) :
    substVRange q (ne (.var a) (.var b)) = ne (.const a) (.const b) := by
  simpa [ha, hb] using substVRange_ne_aux q (.var a) (.var b)

private theorem substVRange_ne_var_const (q c a : ℕ) (hc : q ≤ c) (ha : a < q) :
    substVRange q (ne (.var c) (.var a)) = ne (.var c) (.const a) := by
  simpa [ha, show ¬ c < q by omega] using substVRange_ne_aux q (.var c) (.var a)

/-! ### Exact Semantics of `phiThreeCol` and `phiClique` on `H(G)` -/

/-- Exact semantics of `phiThreeCol` on `H(G)` (`vimeta.tex:923-954`):
whenever `n ≤ 2^(k^2)`, `k ≥ 1`, and `NoSepDegOne edges`, `H(G) ⊨ φ_{Col}` iff the original
graph `(Fin n, edges)` is 3-colorable. -/
theorem models_phiThreeCol_iff {n m k : ℕ} (hn : n ≤ 2 ^ (k ^ 2)) (hk : 1 ≤ k)
    (edges : Fin m → Fin n × Fin n) (hsep : NoSepDegOne (k := k) edges) :
    ModelsGraph (redGraph (k := k) edges) phiThreeCol ↔
      ∃ c : Fin n → Fin 3, ∀ j : Fin m, c (edges j).1 ≠ c (edges j).2 := by
  classical
  have hS_adj : ∀ i j, (phiAdj (.var 0) (.var 1) 10).substS i j = phiAdj (.var 0) (.var 1) 10 :=
    fun i j => substS_of_isFO (isFO_phiAdj _ _ _) i j
  simp only [ModelsGraph, phiThreeCol_eq, models_existsS, substS_forallV, substS_and, substS_imp,
    substS_mem, substS_or, substS_neg, substS_existsS,
      hS_adj,
    show (1 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide,
    ite_false, models_forallV, substV_forallV_ne (by decide : (1 : ℕ) ≠ 0), substV_and, substV_imp,
    models_and, models_or, models_imp, models_neg, substV_mem, substV_or,
      substV_neg,     substV_phiAdj 0 0 _ _ 10 (by omega), substV_phiAdj 1 1 _ _ 10 (by omega),
    show (AtomTerm.var 1 = .var 0) ↔ False by simp [AtomTerm.var.injEq],
    show (AtomTerm.var 2 = .var 0) ↔ False by simp [AtomTerm.var.injEq],
    show (AtomTerm.var 2 = .var 1) ↔ False by simp [AtomTerm.var.injEq],
    show (AtomTerm.const 0 = .var 1) ↔ False by simp,
    show (AtomTerm.const 0 = .var 2) ↔ False by simp,
    show (AtomTerm.const 1 = .var 2) ↔ False by simp,
    ite_true]
  constructor
  · rintro ⟨S₀, S₁, S₂, h⟩
    let β0 : Fin k := ⟨0, hk⟩
    let c : Fin n → Fin 3 := fun i =>
      if .wVert i β0 ∈ S₀ then 0 else if .wVert i β0 ∈ S₁ then 1 else 2
    refine ⟨c, fun j => ?_⟩
    have hpair := h (.wVert (edges j).1 β0) (.wVert (edges j).2 β0)
    have hcov1 : .wVert (edges j).1 β0 ∈ S₀ ∨ .wVert (edges j).1 β0 ∈ S₁ ∨
        .wVert (edges j).1 β0 ∈ S₂ := by
      have h1 := hpair.1
      simp only [Models, Triplet.updateLabel_label,
        Triplet.updateLabel_color, Triplet.updateColor_label,
        Triplet.updateColor_color, Function.update_self,
        Function.update_of_ne (by decide : (0 : ℕ) ≠ 1),
        Function.update_of_ne (by decide : (0 : ℕ) ≠ 2),
        Function.update_of_ne (by decide : (1 : ℕ) ≠ 2), Option.some.injEq] at h1
      rcases h1 with ⟨_, _, rfl, rfl, hm⟩ | ⟨_, _, rfl, rfl, hm⟩ | ⟨_, _, rfl, rfl, hm⟩ <;> tauto
    have hcov2 : .wVert (edges j).2 β0 ∈ S₀ ∨ .wVert (edges j).2 β0 ∈ S₁ ∨
        .wVert (edges j).2 β0 ∈ S₂ := by
      have h2 := (h (.wVert (edges j).2 β0) (.wVert (edges j).1 β0)).1
      simp only [Models, Triplet.updateLabel_label,
        Triplet.updateLabel_color, Triplet.updateColor_label,
        Triplet.updateColor_color, Function.update_self,
        Function.update_of_ne (by decide : (0 : ℕ) ≠ 1),
        Function.update_of_ne (by decide : (0 : ℕ) ≠ 2),
        Function.update_of_ne (by decide : (1 : ℕ) ≠ 2), Option.some.injEq] at h2
      rcases h2 with ⟨_, _, rfl, rfl, hm⟩ | ⟨_, _, rfl, rfl, hm⟩ | ⟨_, _, rfl, rfl, hm⟩ <;> tauto
    have hadj : Models ((((((Triplet.ofGraph (redGraph edges)).updateColor 0 S₀).updateColor
        1 S₁).updateColor 2 S₂).updateLabel 0 (.wVert (edges j).1 β0)).updateLabel 1
        (.wVert (edges j).2 β0)) (phiAdj (.const 0) (.const 1) 10) := by
      change Models ⟨redGraph edges, _, _⟩ _
      rw [models_phiAdj_iff hn hk hsep (by omega) (by omega)
        (show _ = some (.wVert (edges j).1 β0) by simp)
        (show _ = some (.wVert (edges j).2 β0) by simp)]
      exact ⟨(edges j).1, (edges j).2, β0, β0, rfl, rfl, j, Or.inl rfl⟩
    have hprop := hpair.2 hadj
    simp only [Models, Triplet.updateLabel_label,
      Triplet.updateLabel_color, Triplet.updateColor_label,
      Triplet.updateColor_color, Function.update_self,
      Function.update_of_ne (by decide : (0 : ℕ) ≠ 1),
      Function.update_of_ne (by decide : (0 : ℕ) ≠ 2),
      Function.update_of_ne (by decide : (1 : ℕ) ≠ 2), Option.some.injEq] at hprop
    have hne0 : .wVert (edges j).1 β0 ∈ S₀ → .wVert (edges j).2 β0 ∉ S₀ :=
      fun h1 h2 => hprop.1 ⟨_, _, rfl, rfl, h1⟩ ⟨_, _, rfl, rfl, h2⟩
    have hne1 : .wVert (edges j).1 β0 ∈ S₁ → .wVert (edges j).2 β0 ∉ S₁ :=
      fun h1 h2 => hprop.2.1 ⟨_, _, rfl, rfl, h1⟩ ⟨_, _, rfl, rfl, h2⟩
    have hne2 : .wVert (edges j).1 β0 ∈ S₂ → .wVert (edges j).2 β0 ∉ S₂ :=
      fun h1 h2 => hprop.2.2 ⟨_, _, rfl, rfl, h1⟩ ⟨_, _, rfl, rfl, h2⟩
    dsimp [c]; split_ifs <;> simp_all
  · rintro ⟨c, hc⟩
    let S₀ : Set (RedVert n m k) := {u | match u with | .wVert i _ => c i = 0 | _ => True}
    let S₁ : Set (RedVert n m k) := {u | match u with | .wVert i _ => c i = 1 | _ => False}
    let S₂ : Set (RedVert n m k) := {u | match u with | .wVert i _ => c i = 2 | _ => False}
    refine ⟨S₀, S₁, S₂, fun u v => ⟨?_, fun hadj => ?_⟩⟩
    · simp only [Models, Triplet.updateLabel_label,
      Triplet.updateLabel_color, Triplet.updateColor_label,
      Triplet.updateColor_color, Function.update_self,
      Function.update_of_ne (by decide : (0 : ℕ) ≠ 1),
      Function.update_of_ne (by decide : (0 : ℕ) ≠ 2),
      Function.update_of_ne (by decide : (1 : ℕ) ≠ 2), Option.some.injEq]
      cases u with
      | wVert i β =>
        match hci : c i with
        | 0 => left; exact ⟨_, _, rfl, rfl, by simp [S₀, hci]⟩
        | 1 => right; left; exact ⟨_, _, rfl, rfl, by simp [S₁, hci]⟩
        | 2 => right; right; exact ⟨_, _, rfl, rfl, by simp [S₂, hci]⟩
      | _ => left; exact ⟨_, _, rfl, rfl, by simp [S₀]⟩
    · change Models ⟨redGraph edges, _, _⟩ _ at hadj
      rw [models_phiAdj_iff hn hk hsep (by omega) (by omega)
        (show _ = some u by simp)
        (show _ = some v by simp)] at hadj
      obtain ⟨i, i', β₁, β₂, rfl, rfl, j, hedge⟩ := hadj
      have hne_c : c i ≠ c i' := by
        rcases hedge with h | h
        · have := hc j; rw [h] at this; exact this
        · have := hc j; rw [h] at this; exact this.symm
      simp only [Models, Triplet.updateLabel_label,
        Triplet.updateLabel_color, Triplet.updateColor_label,
        Triplet.updateColor_color, Function.update_self,
        Function.update_of_ne (by decide : (0 : ℕ) ≠ 1),
        Function.update_of_ne (by decide : (0 : ℕ) ≠ 2),
        Function.update_of_ne (by decide : (1 : ℕ) ≠ 2), Option.some.injEq]
      refine ⟨?_, ?_, ?_⟩ <;>
        (rintro ⟨_, _, rfl, rfl, h1⟩ ⟨_, _, rfl, rfl, h2⟩;
         simp [S₀, S₁, S₂] at h1 h2; exact hne_c (h1.trans h2.symm))

/-- Exact semantics of `phiClique` on `H(G)` (`vimeta.tex:872-902`):
whenever `n ≤ 2^(k^2)`, `k ≥ 1`, `NoSepDegOne edges`, and `edges` has no self-loops,
`H(G) ⊨ φ_C(q)` iff there exists an injective `f : Fin q → Fin n` whose image is a pairwise
adjacent clique in `edges`. -/
theorem models_phiClique_iff {n m k q : ℕ} (hn : n ≤ 2 ^ (k ^ 2)) (hk : 1 ≤ k)
    (edges : Fin m → Fin n × Fin n) (hsep : NoSepDegOne (k := k) edges)
    (hloop : ∀ j : Fin m, (edges j).1 ≠ (edges j).2) :
    ModelsGraph (redGraph (k := k) edges) (phiClique q) ↔
      ∃ f : Fin q → Fin n, Function.Injective f ∧
        ∀ a b : Fin q, a ≠ b →
          ∃ j : Fin m,
            ((edges j).1 = f a ∧ (edges j).2 = f b) ∨
            ((edges j).1 = f b ∧ (edges j).2 = f a) := by
  have hsr_and : ∀ (c : ℕ) (a b : MSOFormula),
      substVRange c (MSOFormula.and a b) =
        MSOFormula.and (substVRange c a) (substVRange c b) := by
    intro c a b; induction c with | zero => rfl | succ c ih =>
      rw [substVRange_succ, ih]; simp [and_eq]
  have hsr_or : ∀ (c : ℕ) (a b : MSOFormula),
      substVRange c (or a b) = or (substVRange c a) (substVRange c b) := by
    intro c a b; induction c with | zero => rfl | succ c ih =>
      rw [substVRange_succ, ih]; simp
  have hsr_conj : ∀ (c : ℕ) (l : List MSOFormula),
      substVRange c (conjList l) = conjList (l.map (substVRange c)) := by
    intro c l; induction c with
    | zero =>
      rw [substVRange_zero,
        List.map_congr_left (g := id) fun x _ => substVRange_zero x, List.map_id]
    | succ c ih =>
      rw [substVRange_succ, ih, substV_conjList, List.map_map]
      exact congrArg conjList (List.map_congr_left fun x _ => (substVRange_succ c x).symm)
  have hsr_fa : ∀ (c r : ℕ) (a : MSOFormula), c ≤ r →
      substVRange c (forallV r a) = forallV r (substVRange c a) := by
    intro c r a hcr; induction c with
    | zero => rfl
    | succ c ih =>
      rw [substVRange_succ, ih (by omega)]
      simp [forallV_eq, show r ≠ c by omega]
  have hsr_eq : ∀ (c : ℕ), c ≤ q →
      substVRange c (eq (.var q) (.var (q + 1))) = eq (.var q) (.var (q + 1)) := by
    intro c hc; induction c with
    | zero => rfl
    | succ c ih =>
      simp only [substVRange_succ, ih (by omega), substV_eq,
                show (AtomTerm.var q = .var c) ↔ False by simp [AtomTerm.var.injEq]; omega,
        show (AtomTerm.var (q + 1) = .var c) ↔ False by simp [AtomTerm.var.injEq]; omega, ite_false]
  rw [ModelsGraph, phiClique_eq, models_foldr_existsV_range]
  constructor
  · rintro ⟨f, hf⟩
    rw [hsr_and, hsr_and, hsr_conj, hsr_conj, hsr_fa q q _ le_rfl,
      hsr_fa q (q + 1) _ (by omega), hsr_or, hsr_or, hsr_or, hsr_conj, hsr_conj,
      hsr_eq q le_rfl, substVRange_phiAdj q q (q + 1) (11 * q + 20) le_rfl (by omega) (by omega)]
      at hf
    simp only [models_and, models_conjList, List.mem_map, List.mem_range, List.mem_flatMap,
      List.mem_filter, models_forallV, substV_forallV_ne (by omega : q + 1 ≠ q)] at hf
    obtain ⟨hW, hne, hall⟩ := hf
    have hW_ex : ∀ a : Fin q, ∃ (i : Fin n) (β : Fin k), f a = .wVert i β := by
      intro a
      have ha := hW (phiW (.const a.1) (q + 10 + 10 * a.1))
        ⟨phiW (.var a.1) (q + 10 + 10 * a.1), ⟨a.1, a.2, rfl⟩,
          substVRange_phiW q a.1 _ a.2 (by omega)⟩
      have hlab := updateLabelRange_label_of_lt (Triplet.ofGraph (redGraph edges)) q f a.1 a.2
      have hgr := updateLabelRange_graph (Triplet.ofGraph (redGraph edges)) q f
      cases hT : updateLabelRange (Triplet.ofGraph (redGraph edges)) q f with
      | mk gr ℓ 𝒞 =>
        rw [hT] at ha hlab hgr
        dsimp at hgr; subst hgr
        exact (models_phiW_iff hk hsep (by omega) hlab).mp ha
    choose g β hg using hW_ex
    have hadj_g : ∀ a b : Fin q, a ≠ b →
        ∃ j : Fin m, ((edges j).1 = g a ∧ (edges j).2 = g b) ∨
          ((edges j).1 = g b ∧ (edges j).2 = g a) := by
      intro a b hab
      have hfab_ne : f a ≠ f b := by
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with hlt | hgt
        · have h1 := hne (ne (.const a.1) (.const b.1))
            ⟨ne (.var a.1) (.var b.1), ⟨a.1, a.2, b.1, ⟨b.2, decide_eq_true hlt⟩, rfl⟩,
              substVRange_ne_pair q a.1 b.1 a.2 b.2⟩
          simp only [MSOFormula.ne_eq, models_neg, Models,
            updateLabelRange_label_of_lt _ q f a.1 a.2,
            updateLabelRange_label_of_lt _ q f b.1 b.2, Option.some.injEq] at h1
          exact fun h => h1 ⟨f a, f b, rfl, rfl, h⟩
        · have h1 := hne (ne (.const b.1) (.const a.1))
            ⟨ne (.var b.1) (.var a.1), ⟨b.1, b.2, a.1, ⟨a.2, decide_eq_true hgt⟩, rfl⟩,
              substVRange_ne_pair q b.1 a.1 b.2 a.2⟩
          simp only [MSOFormula.ne_eq, models_neg, Models,
            updateLabelRange_label_of_lt _ q f b.1 b.2,
            updateLabelRange_label_of_lt _ q f a.1 a.2, Option.some.injEq] at h1
          exact fun h => h1 ⟨f b, f a, rfl, rfl, h.symm⟩
      have hpair := hall (f a) (f b)
      simp only [substV_conjList, List.map_map, Function.comp_def, substV_eq,
        substV_or, substV_phiAdj q q _ _ (11 * q + 20) (by omega),
        substV_phiAdj (q + 1) (q + 1) _ _ (11 * q + 20) (by omega),
        show (AtomTerm.var (q + 1) = .var q) ↔ False by simp [AtomTerm.var.injEq],
        show (AtomTerm.const q = .var (q + 1)) ↔ False by simp,
        ite_true, ite_false, models_or] at hpair
      let T := ((updateLabelRange (Triplet.ofGraph (redGraph edges)) q f).updateLabel
          q (f a)).updateLabel (q + 1) (f b)
      have hnot1 : ¬ ∀ ψ ∈ (List.range q).map (fun x =>
          ((substVRange q (ne (.var q) (.var x))).substV q q).substV (q + 1) (q + 1)),
          Models T ψ := by
        intro h1
        have ha1 := h1 (ne (.const q) (.const a.1)) (List.mem_map.mpr ⟨a.1, List.mem_range.mpr a.2,
          by
            rw [substVRange_ne_var_const q q a.1 le_rfl a.2]
            simp [MSOFormula.ne_eq,
              show (AtomTerm.const a.1 = .var q) ↔ False by simp,
              show (AtomTerm.const q = .var (q + 1)) ↔ False by simp,
              show (AtomTerm.const a.1 = .var (q + 1)) ↔ False by simp]⟩)
        simp only [T, MSOFormula.ne_eq, models_neg, Models, Triplet.updateLabel_label,
          Function.update_self, Function.update_of_ne (by omega : a.1 ≠ q + 1),
          Function.update_of_ne (by omega : a.1 ≠ q),
          Function.update_of_ne (by omega : q ≠ q + 1),
          updateLabelRange_label_of_lt _ q f a.1 a.2, Option.some.injEq] at ha1
        exact ha1 ⟨f a, f a, rfl, rfl, rfl⟩
      have hnot2 : ¬ ∀ ψ ∈ (List.range q).map (fun x =>
          ((substVRange q (ne (.var (q + 1)) (.var x))).substV q q).substV (q + 1) (q + 1)),
          Models T ψ := by
        intro h2
        have hb1 := h2 (ne (.const (q + 1)) (.const b.1))
          (List.mem_map.mpr ⟨b.1, List.mem_range.mpr b.2, by
            rw [substVRange_ne_var_const q (q + 1) b.1 (by omega) b.2]
            simp [MSOFormula.ne_eq,
              show (AtomTerm.var (q + 1) = .var q) ↔ False by simp [AtomTerm.var.injEq],
              show (AtomTerm.const b.1 = .var q) ↔ False by simp,
              show (AtomTerm.const b.1 = .var (q + 1)) ↔ False by simp]⟩)
        simp only [T, MSOFormula.ne_eq, models_neg, Models, Triplet.updateLabel_label,
          Function.update_self, Function.update_of_ne (by omega : b.1 ≠ q + 1),
          Function.update_of_ne (by omega : b.1 ≠ q),
          updateLabelRange_label_of_lt _ q f b.1 b.2, Option.some.injEq] at hb1
        exact hb1 ⟨f b, f b, rfl, rfl, rfl⟩
      have hnot3 : ¬ Models T (eq (.const q) (.const (q + 1))) := by
        simp only [T, Models, Triplet.updateLabel_label,
          Function.update_self,
          Function.update_of_ne (by omega : q ≠ q + 1), Option.some.injEq]
        rintro ⟨_, _, rfl, rfl, heq⟩; exact hfab_ne heq
      have hadj_ab : Models T (phiAdj (.const q) (.const (q + 1)) (11 * q + 20)) := by
        rcases hpair with h1 | h2 | h3 | h4
        · exact (hnot1 ((models_conjList _ _).mp h1)).elim
        · exact (hnot2 ((models_conjList _ _).mp h2)).elim
        · exact (hnot3 h3).elim
        · exact h4
      have hgr := updateLabelRange_graph (Triplet.ofGraph (redGraph edges)) q f
      cases hT : T with
      | mk gr ℓ 𝒞 =>
        have hgr' : gr = redGraph edges := by
          have : T.graph = redGraph edges := by simp [T, hgr]
          rwa [hT] at this
        have hlq : ℓ q = some (f a) := by
          have : T.label q = some (f a) := by simp [T]
          rwa [hT] at this
        have hlq1 : ℓ (q + 1) = some (f b) := by
          have : T.label (q + 1) = some (f b) := by simp [T]
          rwa [hT] at this
        rw [hT] at hadj_ab; subst hgr'
        rw [models_phiAdj_iff hn hk hsep (by omega) (by omega) hlq hlq1] at hadj_ab
        obtain ⟨i, i', β₁, β₂, hfa, hfb, j, hedge⟩ := hadj_ab
        rw [hg a] at hfa; rw [hg b] at hfb
        obtain ⟨rfl, _⟩ := RedVert.wVert.inj hfa
        obtain ⟨rfl, _⟩ := RedVert.wVert.inj hfb
        rcases hedge with h | h
        · exact ⟨j, Or.inl ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩⟩
        · exact ⟨j, Or.inr ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩⟩
    refine ⟨g, fun a b hab => ?_, hadj_g⟩
    by_contra hne_ab
    obtain ⟨j, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := hadj_g a b hne_ab
    · exact hloop j (h1.trans (hab.trans h2.symm))
    · exact hloop j (h1.trans (hab.symm.trans h2.symm))
  · rintro ⟨g, hginj, hclq⟩
    let β0 : Fin k := ⟨0, hk⟩
    let f : Fin q → RedVert n m k := fun a => .wVert (g a) β0
    refine ⟨f, ?_⟩
    rw [hsr_and, hsr_and, hsr_conj, hsr_conj, hsr_fa q q _ le_rfl,
      hsr_fa q (q + 1) _ (by omega), hsr_or, hsr_or, hsr_or, hsr_conj, hsr_conj,
      hsr_eq q le_rfl, substVRange_phiAdj q q (q + 1) (11 * q + 20) le_rfl (by omega) (by omega)]
    simp only [models_and, models_conjList, List.mem_map, List.mem_range, List.mem_flatMap,
      List.mem_filter, models_forallV, substV_forallV_ne (by omega : q + 1 ≠ q)]
    refine ⟨?_, ?_, fun u v => ?_⟩
    · rintro _ ⟨_, ⟨i, hi, rfl⟩, rfl⟩
      rw [substVRange_phiW q i _ hi (by omega)]
      have hlab := updateLabelRange_label_of_lt (Triplet.ofGraph (redGraph edges)) q f i hi
      have hgr := updateLabelRange_graph (Triplet.ofGraph (redGraph edges)) q f
      cases hT : updateLabelRange (Triplet.ofGraph (redGraph edges)) q f with
      | mk gr ℓ 𝒞 =>
        rw [hT] at hlab hgr; dsimp at hgr; subst hgr
        exact (models_phiW_iff hk hsep (by omega) hlab).mpr ⟨g ⟨i, hi⟩, β0, rfl⟩
    · rintro _ ⟨_, ⟨i, hi, j, ⟨hj, hij⟩, rfl⟩, rfl⟩
      rw [substVRange_ne_pair q i j hi hj]
      simp only [MSOFormula.ne_eq, models_neg, Models, updateLabelRange_label_of_lt _ q f i hi,
        updateLabelRange_label_of_lt _ q f j hj, Option.some.injEq]
      rintro ⟨_, _, rfl, rfl, heq⟩
      rw [decide_eq_true_eq] at hij
      have := hginj (RedVert.wVert.inj heq).1
      have := congrArg Fin.val this; dsimp at this; omega
    · simp only [substV_eq, substV_or,       models_or]
      by_cases hu : ∃ a : Fin q, u = f a
      · by_cases hv : ∃ b : Fin q, v = f b
        · obtain ⟨a, rfl⟩ := hu
          obtain ⟨b, rfl⟩ := hv
          by_cases hab : a = b
          · subst hab; right; right; left
            simp [Models]
          · right; right; right
            rw [substV_phiAdj q q _ _ (11 * q + 20) (by omega),
              substV_phiAdj (q + 1) (q + 1) _ _ (11 * q + 20) (by omega)]
            simp only [show (AtomTerm.var (q + 1) = .var q) ↔ False by simp [AtomTerm.var.injEq],
              show (AtomTerm.const q = .var (q + 1)) ↔ False by simp, ite_true, ite_false]
            have hgr := updateLabelRange_graph (Triplet.ofGraph (redGraph edges)) q f
            cases hT : ((updateLabelRange (Triplet.ofGraph (redGraph edges)) q f).updateLabel
                q (f a)).updateLabel (q + 1) (f b) with
            | mk gr ℓ 𝒞 =>
              have hgr' : gr = redGraph edges := by
                have : (((updateLabelRange (Triplet.ofGraph (redGraph edges)) q f).updateLabel
                    q (f a)).updateLabel (q + 1) (f b)).graph = redGraph edges := by
                  simp [hgr]
                rwa [hT] at this
              have hlq : ℓ q = some (f a) := by
                have : (((updateLabelRange (Triplet.ofGraph (redGraph edges)) q f).updateLabel
                    q (f a)).updateLabel (q + 1) (f b)).label q = some (f a) := by
                  simp
                rwa [hT] at this
              have hlq1 : ℓ (q + 1) = some (f b) := by
                have : (((updateLabelRange (Triplet.ofGraph (redGraph edges)) q f).updateLabel
                    q (f a)).updateLabel (q + 1) (f b)).label (q + 1) = some (f b) := by
                  simp
                rwa [hT] at this
              subst hgr'
              rw [models_phiAdj_iff hn hk hsep (by omega) (by omega) hlq hlq1]
              obtain ⟨j, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := hclq a b hab
              · exact ⟨g a, g b, β0, β0, rfl, rfl, j, Or.inl (Prod.ext h1 h2)⟩
              · exact ⟨g a, g b, β0, β0, rfl, rfl, j, Or.inr (Prod.ext h1 h2)⟩
        · right; left
          simp only [substV_conjList, List.map_map, Function.comp_def, models_conjList,
            List.mem_map, List.mem_range]
          rintro _ ⟨i, hi, rfl⟩
          rw [substVRange_ne_var_const q (q + 1) i (by omega) hi]
          simp only [MSOFormula.ne_eq, substV_neg, substV_eq,
            show (AtomTerm.var (q + 1) = .var q) ↔ False by simp [AtomTerm.var.injEq],
            show (AtomTerm.const i = .var q) ↔ False by simp,
            show (AtomTerm.const i = .var (q + 1)) ↔ False by simp,
            ite_true, ite_false,
            models_neg, Models, Triplet.updateLabel_label, Function.update_self,
            Function.update_of_ne (by omega : i ≠ q + 1),
            Function.update_of_ne (by omega : i ≠ q),
            updateLabelRange_label_of_lt _ q f i hi, Option.some.injEq]
          rintro ⟨_, _, rfl, rfl, heq⟩; exact hv ⟨⟨i, hi⟩, heq⟩
      · left
        simp only [substV_conjList, List.map_map, Function.comp_def, models_conjList,
          List.mem_map, List.mem_range]
        rintro _ ⟨i, hi, rfl⟩
        rw [substVRange_ne_var_const q q i le_rfl hi]
        simp only [MSOFormula.ne_eq, substV_neg, substV_eq,
          show (AtomTerm.const i = .var q) ↔ False by simp,
          show (AtomTerm.const q = .var (q + 1)) ↔ False by simp,
          show (AtomTerm.const i = .var (q + 1)) ↔ False by simp, ite_true, ite_false,
          models_neg, Models, Triplet.updateLabel_label, Function.update_self,
          Function.update_of_ne (by omega : i ≠ q + 1),
          Function.update_of_ne (by omega : i ≠ q),
          Function.update_of_ne (by omega : q ≠ q + 1),
          updateLabelRange_label_of_lt _ q f i hi, Option.some.injEq]
        rintro ⟨_, _, rfl, rfl, heq⟩; exact hu ⟨⟨i, hi⟩, heq⟩

/-! ### Correctness of Reductions and `Real.logb`-Free Parameter Bounds -/

/-- Helper: `paddedEdgesOfGraph G` has no self-loops and encodes adjacency on `G.distinctVertices`
precisely. -/
private theorem paddedEdgesOfGraph_spec (G : Graph) :
    (∀ j : Fin (graphEdgePairs G).length,
      (paddedEdgesOfGraph G j).1 ≠ (paddedEdgesOfGraph G j).2) ∧
    (∀ (a b : Fin G.distinctVertices.length),
      G.toSimpleGraph.Adj G.distinctVertices[a.1] G.distinctVertices[b.1] ↔
        ∃ j : Fin (graphEdgePairs G).length,
          ((paddedEdgesOfGraph G j).1.1 = a.1 ∧ (paddedEdgesOfGraph G j).2.1 = b.1) ∨
          ((paddedEdgesOfGraph G j).1.1 = b.1 ∧ (paddedEdgesOfGraph G j).2.1 = a.1)) := by
  refine ⟨fun j heq => ?_, paddedEdgesOfGraph_iff G⟩
  have hlt := (paddedEdgesOfGraph_lt G j).2.2
  have hval := congrArg Fin.val heq
  omega

/-- Exact correctness of `redGraphOfGraph` for `ThreeColoring`. -/
theorem redGraphOfGraph_models_phiThreeCol_iff (G : Graph) :
    ModelsGraph (redGraphOfGraph G).1.induced phiThreeColPrenex.toMSO ↔ G ∈ ThreeColoring := by
  set n := padPowTwo G.distinctVertices.length
  set k := redParam n
  have : Nonempty {v // v ∈ (redGraphOfGraph G).1.vertices} :=
    ⟨redGraphOfGraphIso G
      (.sep ⟨0, by have := one_le_redParam (padPowTwo G.distinctVertices.length); omega⟩)⟩
  have hsep : NoSepDegOne (k := k) (paddedEdgesOfGraph G) :=
    noSepDegOne_of_pow_two (padPowTwoExp_ge_two _) (one_le_redParam n) (paddedEdgesOfGraph G)
  let eT : Triplet.Iso (Triplet.ofGraph (redGraph (k := k) (paddedEdgesOfGraph G)))
      (Triplet.ofGraph (redGraphOfGraph G).1.induced) :=
    ⟨redGraphOfGraphIso G, fun _ => rfl, fun _ => rfl⟩
  rw [models_phiThreeColPrenex_iff, ModelsGraph,
    (iso_models_iff eT phiThreeCol).symm,
    show Models (Triplet.ofGraph (redGraph (k := k) (paddedEdgesOfGraph G))) phiThreeCol =
      ModelsGraph (redGraph (k := k) (paddedEdgesOfGraph G)) phiThreeCol from rfl,
    models_phiThreeCol_iff (le_two_pow_redParam_sq n) (one_le_redParam n)
      (paddedEdgesOfGraph G) hsep,
    ThreeColoring, mem_KColoring_iff]
  have hspec := (paddedEdgesOfGraph_spec G).2
  have hspec_lt : ∀ j : Fin (graphEdgePairs G).length,
      (paddedEdgesOfGraph G j).1.1 < G.distinctVertices.length ∧
      (paddedEdgesOfGraph G j).2.1 < G.distinctVertices.length :=
    fun j => ⟨(paddedEdgesOfGraph_lt G j).1, (paddedEdgesOfGraph_lt G j).2.1⟩
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨fun v => if h : v ∈ G.distinctVertices then
        (c ⟨G.distinctVertices.idxOf v,
          (List.idxOf_lt_length_iff.mpr h).trans_le (le_padPowTwo _)⟩).1
      else 0, fun v hv => ?_, fun u hu v hv huv => ?_⟩
    · have hdv := G.mem_distinctVertices.mpr hv
      simp only [hdv, dite_true]; exact (c _).2
    · have hdu := G.mem_distinctVertices.mpr hu
      have hdv := G.mem_distinctVertices.mpr hv
      simp only [hdu, hdv, dite_true]
      let au : Fin G.distinctVertices.length :=
        ⟨G.distinctVertices.idxOf u, List.idxOf_lt_length_iff.mpr hdu⟩
      let av : Fin G.distinctVertices.length :=
        ⟨G.distinctVertices.idxOf v, List.idxOf_lt_length_iff.mpr hdv⟩
      have hu_eq : G.distinctVertices[au.1] = u := List.getElem_idxOf au.2
      have hv_eq : G.distinctVertices[av.1] = v := List.getElem_idxOf av.2
      rw [← hu_eq, ← hv_eq] at huv
      obtain ⟨j, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := (hspec au av).mp huv
      · intro heq
        have hcj := hc j
        apply hcj
        exact Fin.ext (by
          have ha : (paddedEdgesOfGraph G j).1 = ⟨au.1, au.2.trans_le (le_padPowTwo _)⟩ :=
            Fin.ext h1
          have hb : (paddedEdgesOfGraph G j).2 = ⟨av.1, av.2.trans_le (le_padPowTwo _)⟩ :=
            Fin.ext h2
          rw [ha, hb]; exact heq)
      · intro heq
        have hcj := hc j
        apply hcj
        exact Fin.ext (by
          have ha : (paddedEdgesOfGraph G j).1 = ⟨av.1, av.2.trans_le (le_padPowTwo _)⟩ :=
            Fin.ext h1
          have hb : (paddedEdgesOfGraph G j).2 = ⟨au.1, au.2.trans_le (le_padPowTwo _)⟩ :=
            Fin.ext h2
          rw [ha, hb]; exact heq.symm)
  · rintro ⟨c, hc, hadj⟩
    refine ⟨fun i => if h : i.1 < G.distinctVertices.length then
        ⟨c G.distinctVertices[i.1], hc _ (G.mem_distinctVertices.mp (List.getElem_mem h))⟩
      else 0, fun j => ?_⟩
    have h1 := hspec_lt j
    simp only [h1.1, h1.2, dite_true]
    let a : Fin G.distinctVertices.length := ⟨(paddedEdgesOfGraph G j).1.1, h1.1⟩
    let b : Fin G.distinctVertices.length := ⟨(paddedEdgesOfGraph G j).2.1, h1.2⟩
    have hab : G.toSimpleGraph.Adj G.distinctVertices[a.1] G.distinctVertices[b.1] :=
      (hspec a b).mpr ⟨j, Or.inl ⟨rfl, rfl⟩⟩
    intro heq
    exact hadj _ (G.mem_distinctVertices.mp (List.getElem_mem h1.1))
      _ (G.mem_distinctVertices.mp (List.getElem_mem h1.2)) hab (congrArg Fin.val heq)

/-- Exact correctness of `cliqueToFOMC`: `cliqueToFOMC x ∈ FOModelChecking ↔ x ∈ Clique`. -/
theorem cliqueToFOMC_mem_iff (x : CliqueInstance) :
    cliqueToFOMC x ∈ FOModelChecking ↔ x ∈ Clique := by
  simp only [cliqueToFOMC_eq]
  by_cases hm0 : x.m = 0
  · simp only [hm0, beq_self_eq_true, ite_true, trivialYesFOMC_mem, true_iff, mem_Clique_iff]
    exact ⟨∅, by simp, by simp [SimpleGraph.isNClique_iff]⟩
  · simp only [beq_iff_eq, hm0, ite_false]
    by_cases hm1 : x.m = 1
    · simp only [hm1, ite_true]
      by_cases hemp : x.graph.vertices.isEmpty = true
      · simp only [hemp, ite_true, trivialNoFOMC_not_mem, false_iff, mem_Clique_iff]
        rintro ⟨S, hS, hcard⟩
        obtain ⟨v, hv⟩ := Finset.card_pos.mp (by rw [hcard.2, hm1]; norm_num)
        have := hS v hv
        rw [List.isEmpty_iff] at hemp; simp [hemp] at this
      · have hempF : x.graph.vertices.isEmpty = false := Bool.eq_false_iff.mpr hemp
        simp only [hempF, Bool.false_eq_true, ite_false, trivialYesFOMC_mem, true_iff,
          mem_Clique_iff]
        have hne : x.graph.vertices ≠ [] := fun h => hemp (by simp [h])
        obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil x.graph.vertices hne
        exact ⟨{v}, by simpa using hv, by simp [SimpleGraph.isNClique_iff, hm1]⟩
    · simp only [hm1, ite_false]
      by_cases hlt : x.graph.distinctVertices.length < x.m
      · simp only [hlt, ite_true, trivialNoFOMC_not_mem, false_iff, mem_Clique_iff]
        rintro ⟨S, hS, hcard⟩
        have hsub : S ⊆ x.graph.distinctVertices.toFinset := fun v hv =>
          List.mem_toFinset.mpr (x.graph.mem_distinctVertices.mpr (hS v hv))
        have hle := (Finset.card_le_card hsub).trans (List.toFinset_card_le _)
        have hsc := hcard.2
        omega
      · simp only [hlt, ite_false]
        have hm2 : 2 ≤ x.m := by omega
        have hmin : min x.m x.graph.distinctVertices.length = x.m := Nat.min_eq_left (by omega)
        rw [hmin]
        set n := padPowTwo x.graph.distinctVertices.length
        set k := redParam n
        have : Nonempty {v // v ∈ (redGraphOfGraph x.graph).1.vertices} :=
          ⟨redGraphOfGraphIso x.graph
            (.sep ⟨0, by
              have := one_le_redParam (padPowTwo x.graph.distinctVertices.length); omega⟩)⟩
        have hsep : NoSepDegOne (k := k) (paddedEdgesOfGraph x.graph) :=
          noSepDegOne_of_pow_two (padPowTwoExp_ge_two _) (one_le_redParam n) _
        have hspec := paddedEdgesOfGraph_spec x.graph
        have hfo : (phiCliquePrenex x.m).isFO = true := (phiCliquePrenex_isFO_and_foCount x.m).1
        let eT : Triplet.Iso (Triplet.ofGraph (redGraph (k := k) (paddedEdgesOfGraph x.graph)))
            (Triplet.ofGraph (redGraphOfGraph x.graph).1.induced) :=
          ⟨redGraphOfGraphIso x.graph, fun _ => rfl, fun _ => rfl⟩
        simp only [mem_foModelChecking_iff, hfo, true_and]
        rw [models_phiCliquePrenex_of_two_le _ hm2, ModelsGraph,
          (iso_models_iff eT (phiClique x.m)).symm,
          show Models (Triplet.ofGraph (redGraph (k := k) (paddedEdgesOfGraph x.graph)))
            (phiClique x.m) =
            ModelsGraph (redGraph (k := k) (paddedEdgesOfGraph x.graph)) (phiClique x.m) from rfl,
          models_phiClique_iff (le_two_pow_redParam_sq n) (one_le_redParam n) _ hsep hspec.1,
          mem_Clique_iff]
        constructor
        · rintro ⟨f, hfinj, hadj⟩
          -- All `f a` must lie in `< x.graph.distinctVertices.length` because `m ≥ 2` and every
          -- edge endpoint is `< |distinctVertices|`!
          have hf_lt : ∀ a : Fin x.m, (f a).1 < x.graph.distinctVertices.length := by
            intro a
            let b : Fin x.m := if a.1 = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
            have hab : a ≠ b := by
              intro h; have hval : a.1 = b.1 := congrArg Fin.val h
              dsimp [b] at hval; split_ifs at hval with ha0
              · simp [ha0] at hval
              · exact ha0 hval
            obtain ⟨j, ⟨h1, _⟩ | ⟨_, h2⟩⟩ := hadj a b hab
            · rw [← h1]; exact (paddedEdgesOfGraph_lt x.graph j).1
            · rw [← h2]; exact (paddedEdgesOfGraph_lt x.graph j).2.1
          let g : Fin x.m → ℕ := fun a => x.graph.distinctVertices[(f a).1]'(hf_lt a)
          have hginj : Function.Injective g := fun a b h =>
            hfinj (Fin.ext ((x.graph.nodup_distinctVertices.getElem_inj_iff).mp h))
          refine ⟨Finset.univ.image g, fun v hv => ?_, ?_, ?_⟩
          · obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hv
            exact x.graph.mem_distinctVertices.mp (List.getElem_mem _)
          · intro u hu v hv huv
            obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hu
            obtain ⟨b, -, rfl⟩ := Finset.mem_image.mp hv
            have hab : a ≠ b := fun h => huv (by rw [h])
            refine (hspec.2 ⟨(f a).1, hf_lt a⟩ ⟨(f b).1, hf_lt b⟩).mpr ?_
            obtain ⟨j, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := hadj a b hab
            · exact ⟨j, Or.inl ⟨congrArg Fin.val h1, congrArg Fin.val h2⟩⟩
            · exact ⟨j, Or.inr ⟨congrArg Fin.val h1, congrArg Fin.val h2⟩⟩
          · rw [Finset.card_image_of_injective _ hginj, Finset.card_fin]
        · rintro ⟨S, hS, hclq, hcard⟩
          let e := Fintype.equivFinOfCardEq (show Fintype.card S = x.m by simpa using hcard)
          let f : Fin x.m → Fin n := fun a =>
            ⟨x.graph.distinctVertices.idxOf (e.symm a).1,
              (List.idxOf_lt_length_iff.mpr (x.graph.mem_distinctVertices.mpr
                (hS _ (e.symm a).2))).trans_le (le_padPowTwo _)⟩
          refine ⟨f, fun a b hab => ?_, fun a b hab => ?_⟩
          · have h1 := congrArg Fin.val hab; dsimp [f] at h1
            have ha := x.graph.mem_distinctVertices.mpr (hS _ (e.symm a).2)
            have hb := x.graph.mem_distinctVertices.mpr (hS _ (e.symm b).2)
            have heq : (e.symm a).1 = (e.symm b).1 := by
              rw [← List.getElem_idxOf (List.idxOf_lt_length_iff.mpr ha),
                  ← List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hb)]
              congr 1
            exact e.symm.injective (Subtype.ext heq)
          · have hne : (e.symm a).1 ≠ (e.symm b).1 :=
              fun h => hab (e.symm.injective (Subtype.ext h))
            have hadjS := hclq (e.symm a).2 (e.symm b).2 hne
            have ha := x.graph.mem_distinctVertices.mpr (hS _ (e.symm a).2)
            have hb := x.graph.mem_distinctVertices.mpr (hS _ (e.symm b).2)
            let ia : Fin x.graph.distinctVertices.length :=
              ⟨x.graph.distinctVertices.idxOf (e.symm a).1, List.idxOf_lt_length_iff.mpr ha⟩
            let ib : Fin x.graph.distinctVertices.length :=
              ⟨x.graph.distinctVertices.idxOf (e.symm b).1, List.idxOf_lt_length_iff.mpr hb⟩
            rw [← List.getElem_idxOf ia.2, ← List.getElem_idxOf ib.2] at hadjS
            obtain ⟨j, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := (hspec.2 ia ib).mp hadjS
            · exact ⟨j, Or.inl ⟨Fin.ext h1, Fin.ext h2⟩⟩
            · exact ⟨j, Or.inr ⟨Fin.ext h1, Fin.ext h2⟩⟩

/-- Pure-arithmetic helper for `two_rpow_sepBudget_sq_le` (isolated from `redGraphOfGraph` to avoid
kernel `whnf` blowup inside `nlinarith`). -/
private theorem two_rpow_sepBudget_sq_le_aux {N s k r : ℕ} (hsep : s ≤ 9 * k + 5)
    (hkm1 : (k - 1) ^ 2 ≤ r) (h2 : 2 ^ r < 2 * max 4 N) {ε : ℝ} (hε : 0 < ε) :
    (2 : ℝ) ^ (ε * (s : ℝ) ^ 2) ≤ (2 : ℝ) ^ (ε * 392) * (8 * ((N : ℝ) + 2)) ^ (ε * 162) := by
  have h2_km1 : (2 ^ ((k - 1) ^ 2) : ℕ) ≤ 8 * (N + 2) := by
    have h1 : 2 ^ ((k - 1) ^ 2) ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) hkm1
    omega
  have hsq_le : (s : ℝ) ^ 2 ≤ 162 * (((k - 1) ^ 2 : ℕ) : ℝ) + 392 := by
    have h1 : s ≤ 9 * (k - 1) + 14 := by omega
    have h2' : s ^ 2 ≤ 162 * (k - 1) ^ 2 + 392 := by
      have hsq : s ^ 2 ≤ (9 * (k - 1) + 14) ^ 2 := Nat.pow_le_pow_left h1 2
      have hsq2 : (9 * (k - 1) + 14) ^ 2 ≤ 162 * (k - 1) ^ 2 + 392 := by
        have hnn : (0 : ℤ) ≤ (9 * ((k - 1 : ℕ) : ℤ) - 14) ^ 2 := sq_nonneg _
        have hz : ((9 * (k - 1) + 14 : ℕ) : ℤ) ^ 2 ≤ 162 * ((k - 1 : ℕ) : ℤ) ^ 2 + 392 := by
          push_cast; linarith
        exact_mod_cast hz
      exact hsq.trans hsq2
    exact_mod_cast h2'
  calc (2 : ℝ) ^ (ε * (s : ℝ) ^ 2)
      ≤ (2 : ℝ) ^ (ε * (162 * (((k - 1) ^ 2 : ℕ) : ℝ) + 392)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)
    _ = (2 : ℝ) ^ (ε * 392) * (2 : ℝ) ^ ((((k - 1) ^ 2 : ℕ) : ℝ) * (ε * 162)) := by
        rw [← Real.rpow_add (by norm_num)]; congr 1; ring
    _ = (2 : ℝ) ^ (ε * 392) * ((2 : ℝ) ^ (((k - 1) ^ 2 : ℕ) : ℝ)) ^ (ε * 162) := by
        conv_lhs => rhs; rw [Real.rpow_mul (by norm_num)]
    _ ≤ (2 : ℝ) ^ (ε * 392) * (8 * ((N : ℝ) + 2)) ^ (ε * 162) := by
        have h2r : (2 : ℝ) ^ (((k - 1) ^ 2 : ℕ) : ℝ) ≤ 8 * ((N : ℝ) + 2) := by
          rw [Real.rpow_natCast]; exact_mod_cast h2_km1
        gcongr

private theorem ceilSqrt_sub_one_sq_lt {m : ℕ} (hgt : 1 < ceilSqrt m) :
    (ceilSqrt m - 1) ^ 2 < m := by
  simp only [ceilSqrt_eq] at hgt ⊢
  split_ifs at hgt ⊢ with hsq
  · have hpos : 0 < Nat.sqrt m := by omega
    have h1 : Nat.sqrt m - 1 < Nat.sqrt m := by omega
    have h2 : (Nat.sqrt m - 1) ^ 2 < Nat.sqrt m * Nat.sqrt m := by
      rw [sq]; exact Nat.mul_lt_mul_of_lt_of_lt h1 h1
    omega
  · have : Nat.sqrt m + 1 - 1 = Nat.sqrt m := by omega
    rw [this]
    rcases eq_or_lt_of_le (Nat.sqrt_le m) with heq | hlt'
    · exact (hsq heq).elim
    · simpa [sq] using hlt'

/-- `Real.logb`-free parameter bound for the reduction graph `H(G)`:
for every graph `G` and `ε > 0`,
`2 ^ (ε * (sepBudget H.1 H.2)^2) ≤ 2 ^ (ε * 392) * (8 * (|V| + 2)) ^ (ε * 162)`. -/
private theorem two_rpow_sepBudget_sq_le (G : Graph) {ε : ℝ} (hε : 0 < ε) :
    (2 : ℝ) ^ (ε * ((sepBudget (redGraphOfGraph G).1 (redGraphOfGraph G).2 : ℕ) : ℝ) ^ 2) ≤
      (2 : ℝ) ^ (ε * 392) * (8 * ((G.vertices.length : ℝ) + 2)) ^ (ε * 162) := by
  have hkm1_sq :
      (redParam (padPowTwo G.distinctVertices.length) - 1) ^ 2 ≤
        padPowTwoExp G.distinctVertices.length := by
    by_cases hk2 : redParam (padPowTwo G.distinctVertices.length) ≤ 1
    · have : redParam (padPowTwo G.distinctVertices.length) - 1 = 0 := by omega
      simp [this]
    · have hcs : redParam (padPowTwo G.distinctVertices.length) =
          ceilSqrt (Nat.clog 2 (padPowTwo G.distinctVertices.length)) := by
        have hkdef : redParam (padPowTwo G.distinctVertices.length) =
            max 1 (ceilSqrt (Nat.clog 2 (padPowTwo G.distinctVertices.length))) := rfl
        omega
      have hlt : (redParam (padPowTwo G.distinctVertices.length) - 1) ^ 2 <
          Nat.clog 2 (padPowTwo G.distinctVertices.length) := by
        rw [hcs]; exact ceilSqrt_sub_one_sq_lt (by omega)
      have hclog : Nat.clog 2 (padPowTwo G.distinctVertices.length) =
          padPowTwoExp G.distinctVertices.length := by
        simp only [padPowTwo_eq]; exact Nat.clog_pow _ _ (by norm_num)
      omega
  have h2lt : 2 ^ padPowTwoExp G.distinctVertices.length < 2 * max 4 G.vertices.length := by
    calc 2 ^ padPowTwoExp G.distinctVertices.length = padPowTwo G.distinctVertices.length := rfl
      _ < 2 * max 4 G.distinctVertices.length := padPowTwo_lt _
      _ ≤ 2 * max 4 G.vertices.length := by
        have : G.distinctVertices.length ≤ G.vertices.length := by
          calc G.distinctVertices.length
              = G.distinctVertices.toFinset.card :=
                (List.toFinset_card_of_nodup G.nodup_distinctVertices).symm
            _ ≤ G.vertices.toFinset.card := Finset.card_le_card fun v hv =>
                List.mem_toFinset.mpr (G.mem_distinctVertices.mp (List.mem_toFinset.mp hv))
            _ ≤ G.vertices.length := List.toFinset_card_le _
        omega
  exact two_rpow_sepBudget_sq_le_aux (redGraphOfGraph_sepBudget_le G) hkm1_sq h2lt hε

/-! ### Headline Fine-Grained Lower Bounds (`thm:hard1` and Theorem 4) -/

/-- **Theorem `thm:hard1` (Unconditional transfer to `Clique`)**:
if FO model checking on `(G, S, φ)` with `k = sepBudget G S` and `q = φ.foCount` is decidable in
time `2^{o(k^2 q)} · L^{O(1)}` (for every `ε > 0`, some `e` achieves
`DecidableInTimeO FOModelChecking encModelCheckInstance (fun x => 2^(ε * k^2 * q) * (L + 1)^e)`),
then `Clique` is decidable in time `f(q) · (N + 2)^{o(q)} · L^{O(1)}`. -/
theorem thm_hard1_transfer_clique
    (hFO : ∀ ε : ℝ, 0 < ε → ∃ e : ℕ,
      DecidableInTimeO FOModelChecking encModelCheckInstance
        fun x => (2 : ℝ) ^ (ε * ((sepBudget x.graph x.sep) ^ 2 : ℝ) * (x.formula.foCount : ℝ)) *
          (((encModelCheckInstance x).length : ℝ) + 1) ^ e) :
    ∀ ε : ℝ, 0 < ε → ∃ (f : ℕ → ℕ) (e : ℕ),
      DecidableInTimeO Clique encCliqueInstance
        fun x => (f x.m : ℝ) * ((x.graph.vertices.length : ℝ) + 2) ^ (ε * (x.m : ℝ)) *
          (((encCliqueInstance x).length : ℝ) + 1) ^ e := by
  intro δ hδ
  let Cq : ℕ := phiWTemplate.quantifiers.length + phiAdjTemplate.quantifiers.length + 3
  have hCq_pos : 1 ≤ Cq := by omega
  let ε' : ℝ := δ / (162 * (Cq : ℝ))
  have hε' : 0 < ε' := by positivity
  obtain ⟨e, hDec⟩ := hFO ε' hε'
  obtain ⟨g, t, kC, hg, hgFO, ht⟩ := hDec.exists_computableInO
  obtain ⟨dR, wR, hR_deg⟩ := computableInPolyTime_cliqueToFOMC.exists_degree
  obtain ⟨cR, hR_len⟩ := hR_deg.2
  have hcomp := hg.comp hR_deg.inO
  have hcorr : ∀ x : CliqueInstance, x ∈ Clique ↔ g (cliqueToFOMC x) = true :=
    fun x => (cliqueToFOMC_mem_iff x).symm.trans (hgFO _)
  -- Define `f : ℕ → ℕ` absorbing all `q`-dependent constants!
  let f : ℕ → ℕ := fun q =>
    ⌈(kC : ℝ) * (2 : ℝ) ^ (ε' * 392 * (Cq : ℝ) * (q : ℝ)) *
      (8 : ℝ) ^ (ε' * 162 * (Cq : ℝ) * (q : ℝ)) *
      (2 : ℝ) ^ (ε' * (200 : ℝ) * (2 : ℝ)) * ((cR : ℝ) + 1) ^ e + (kC : ℝ) + 4⌉₊
  refine ⟨f, wR * e + dR + 2, DecidableInTimeO.of_computableInO hcomp hcorr
    (T := fun x => (f x.m : ℝ) * ((x.graph.vertices.length : ℝ) + 2) ^ (δ * (x.m : ℝ)) *
      (((encCliqueInstance x).length : ℝ) + 1) ^ (wR * e + dR + 2))
    (fun x => ?_) |>.mono 1 (fun x => by simp)
    (fun x => by positivity)⟩
  set L := (encCliqueInstance x).length
  set N := x.graph.vertices.length
  have hL_out : (((encModelCheckInstance (cliqueToFOMC x)).length : ℝ) + 1) ^ e ≤
      ((cR : ℝ) + 1) ^ e * ((L : ℝ) + 1) ^ (wR * e) := by
    have h1 : (encModelCheckInstance (cliqueToFOMC x)).length ≤ cR * (L + 1) ^ wR := hR_len x
    have h2 : ((encModelCheckInstance (cliqueToFOMC x)).length : ℝ) + 1 ≤
        ((cR : ℝ) + 1) * ((L : ℝ) + 1) ^ wR := by
      have h1r : ((encModelCheckInstance (cliqueToFOMC x)).length : ℝ) ≤
          (cR : ℝ) * ((L : ℝ) + 1) ^ wR := by exact_mod_cast h1
      have hge1 : (1 : ℝ) ≤ ((L : ℝ) + 1) ^ wR :=
        one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) L])
      linarith
    calc (((encModelCheckInstance (cliqueToFOMC x)).length : ℝ) + 1) ^ e
        ≤ (((cR : ℝ) + 1) * ((L : ℝ) + 1) ^ wR) ^ e := by gcongr
      _ = ((cR : ℝ) + 1) ^ e * ((L : ℝ) + 1) ^ (wR * e) := by rw [mul_pow, ← pow_mul]
  have hR_t : ((L : ℝ) + 1) ^ dR ≤
      1 * (((N : ℝ) + 2) ^ (δ * (x.m : ℝ)) * ((L : ℝ) + 1) ^ (wR * e + dR + 2)) := by
    have h1 : (1 : ℝ) ≤ ((N : ℝ) + 2) ^ (δ * (x.m : ℝ)) :=
      Real.one_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) N]) (by positivity)
    have h2 : ((L : ℝ) + 1) ^ dR ≤ ((L : ℝ) + 1) ^ (wR * e + dR + 2) :=
      pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) L]) (by omega)
    rw [one_mul]
    exact (one_mul _).symm.trans_le (mul_le_mul h1 h2 (by positivity) (by positivity))
  have htriv : ∀ (y : ModelCheckInstance),
      sepBudget y.graph y.sep ≤ 1 → y.formula.foCount ≤ 1 →
      (2 : ℝ) ^ (ε' * ((sepBudget y.graph y.sep) ^ 2 : ℝ) * (y.formula.foCount : ℝ)) ≤
        (2 : ℝ) ^ (ε' * 392 * (Cq : ℝ) * (x.m : ℝ)) *
          (8 : ℝ) ^ (ε' * 162 * (Cq : ℝ) * (x.m : ℝ)) *
          (2 : ℝ) ^ (ε' * 200 * 2) * ((N : ℝ) + 2) ^ (δ * (x.m : ℝ)) := by
    intro y hs hq
    have h0 : (2 : ℝ) ^ (ε' * ((sepBudget y.graph y.sep) ^ 2 : ℝ) * (y.formula.foCount : ℝ)) ≤
        (2 : ℝ) ^ (ε' * 200 * 2) := by
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      have hprod : sepBudget y.graph y.sep ^ 2 * y.formula.foCount ≤ 1 := by
        have hsq : sepBudget y.graph y.sep ^ 2 ≤ 1 := by
          have := Nat.pow_le_pow_left hs 2; simpa using this
        exact (Nat.mul_le_mul hsq hq).trans (by norm_num)
      have hpr : ((sepBudget y.graph y.sep : ℕ) : ℝ) ^ 2 * (y.formula.foCount : ℝ) ≤ 1 := by
        exact_mod_cast hprod
      nlinarith
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (ε' * 392 * (Cq : ℝ) * (x.m : ℝ)) :=
      Real.one_le_rpow (by norm_num) (by positivity)
    have h2 : (1 : ℝ) ≤ (8 : ℝ) ^ (ε' * 162 * (Cq : ℝ) * (x.m : ℝ)) :=
      Real.one_le_rpow (by norm_num) (by positivity)
    have h4 : (1 : ℝ) ≤ ((N : ℝ) + 2) ^ (δ * (x.m : ℝ)) :=
      Real.one_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) N]) (by positivity)
    have hprod1 : (1 : ℝ) ≤ (2 : ℝ) ^ (ε' * 392 * (Cq : ℝ) * (x.m : ℝ)) *
        (8 : ℝ) ^ (ε' * 162 * (Cq : ℝ) * (x.m : ℝ)) :=
      one_le_mul_of_one_le_of_one_le h1 h2
    calc (2 : ℝ) ^ (ε' * ((sepBudget y.graph y.sep) ^ 2 : ℝ) * (y.formula.foCount : ℝ))
        ≤ (2 : ℝ) ^ (ε' * 200 * 2) := h0
      _ = 1 * (2 : ℝ) ^ (ε' * 200 * 2) * 1 := by ring
      _ ≤ ((2 : ℝ) ^ (ε' * 392 * (Cq : ℝ) * (x.m : ℝ)) *
            (8 : ℝ) ^ (ε' * 162 * (Cq : ℝ) * (x.m : ℝ))) *
            (2 : ℝ) ^ (ε' * 200 * 2) * ((N : ℝ) + 2) ^ (δ * (x.m : ℝ)) := by
          gcongr
  have hexp : (2 : ℝ) ^ (ε' * ((sepBudget (cliqueToFOMC x).graph (cliqueToFOMC x).sep) ^ 2 : ℝ) *
        ((cliqueToFOMC x).formula.foCount : ℝ)) ≤
      (2 : ℝ) ^ (ε' * 392 * (Cq : ℝ) * (x.m : ℝ)) *
        (8 : ℝ) ^ (ε' * 162 * (Cq : ℝ) * (x.m : ℝ)) *
        (2 : ℝ) ^ (ε' * 200 * 2) * ((N : ℝ) + 2) ^ (δ * (x.m : ℝ)) := by
    simp only [cliqueToFOMC_eq]
    split_ifs
    · exact htriv trivialYesFOMC (by decide) (by decide)
    · exact htriv trivialNoFOMC (by decide) (by decide)
    · exact htriv trivialYesFOMC (by decide) (by decide)
    · exact htriv trivialNoFOMC (by decide) (by decide)
    · -- Main case: `2 ≤ x.m ≤ |distinctVertices|`!
      rename_i hm0 hm1 hlt
      simp only [beq_iff_eq] at hm0 hm1
      have hm2 : 2 ≤ x.m := by omega
      have hmin : min x.m x.graph.distinctVertices.length = x.m := Nat.min_eq_left (by omega)
      rw [hmin]
      dsimp only
      have hfo_le : ((phiCliquePrenex x.m).foCount : ℝ) ≤ (Cq : ℝ) * (x.m : ℝ) := by
        have h1 := (phiCliquePrenex_isFO_and_foCount x.m).2
        have h2 : (phiCliquePrenex x.m).foCount ≤ Cq * x.m := by
          rw [h1]; dsimp [Cq]; nlinarith
        exact_mod_cast h2
      have hbase := two_rpow_sepBudget_sq_le x.graph hε'
      have hpow_q :
          (2 : ℝ) ^ (ε' *
            ((sepBudget (redGraphOfGraph x.graph).1 (redGraphOfGraph x.graph).2) ^ 2 : ℝ) *
            ((phiCliquePrenex x.m).foCount : ℝ)) ≤
          ((2 : ℝ) ^ (ε' * 392) * (8 * ((N : ℝ) + 2)) ^ (ε' * 162)) ^ ((Cq : ℝ) * (x.m : ℝ)) := by
        calc _ ≤ (2 : ℝ) ^ ((ε' * ((sepBudget (redGraphOfGraph x.graph).1
                (redGraphOfGraph x.graph).2 : ℕ) : ℝ) ^ 2) * ((Cq : ℝ) * (x.m : ℝ))) := by
              refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
              exact mul_le_mul_of_nonneg_left hfo_le (by positivity)
          _ = ((2 : ℝ) ^ (ε' * ((sepBudget (redGraphOfGraph x.graph).1
                (redGraphOfGraph x.graph).2 : ℕ) : ℝ) ^ 2)) ^ ((Cq : ℝ) * (x.m : ℝ)) := by
              rw [Real.rpow_mul (by norm_num)]
          _ ≤ _ := Real.rpow_le_rpow (by positivity) hbase (by positivity)
      have hsplit : ((2 : ℝ) ^ (ε' * 392) * (8 * ((N : ℝ) + 2)) ^ (ε' * 162)) ^
            ((Cq : ℝ) * (x.m : ℝ)) =
          (2 : ℝ) ^ (ε' * 392 * (Cq : ℝ) * (x.m : ℝ)) *
            (8 : ℝ) ^ (ε' * 162 * (Cq : ℝ) * (x.m : ℝ)) *
            ((N : ℝ) + 2) ^ (δ * (x.m : ℝ)) := by
        rw [Real.mul_rpow (by positivity) (by positivity),
          Real.mul_rpow (by norm_num) (by positivity),
          Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num),
          ← Real.rpow_mul (by positivity)]
        have hcoeff : ε' * 162 * ((Cq : ℝ) * (x.m : ℝ)) = δ * (x.m : ℝ) := by
          dsimp [ε']; field_simp
        conv_lhs => rhs; rhs; rw [hcoeff]
        ring_nf
      have h3 : (1 : ℝ) ≤ (2 : ℝ) ^ (ε' * 200 * 2) := Real.one_le_rpow (by norm_num) (by positivity)
      rw [hsplit] at hpow_q
      calc _ ≤ (2 : ℝ) ^ (ε' * 392 * (Cq : ℝ) * (x.m : ℝ)) *
              (8 : ℝ) ^ (ε' * 162 * (Cq : ℝ) * (x.m : ℝ)) *
              ((N : ℝ) + 2) ^ (δ * (x.m : ℝ)) * 1 := by rw [mul_one]; exact hpow_q
        _ ≤ (2 : ℝ) ^ (ε' * 392 * (Cq : ℝ) * (x.m : ℝ)) *
              (8 : ℝ) ^ (ε' * 162 * (Cq : ℝ) * (x.m : ℝ)) *
              ((N : ℝ) + 2) ^ (δ * (x.m : ℝ)) * (2 : ℝ) ^ (ε' * 200 * 2) := by gcongr
        _ = _ := by ring
  -- Finish by combining `hR_t`, `ht (cliqueToFOMC x)`, `hexp`, `hL_out`, and `f x.m`!
  have hdec := ht (cliqueToFOMC x)
  have hf_ge := Nat.le_ceil ((kC : ℝ) * (2 : ℝ) ^ (ε' * 392 * (Cq : ℝ) * (x.m : ℝ)) *
    (8 : ℝ) ^ (ε' * 162 * (Cq : ℝ) * (x.m : ℝ)) *
    (2 : ℝ) ^ (ε' * (200 : ℝ) * (2 : ℝ)) * ((cR : ℝ) + 1) ^ e + (kC : ℝ) + 4)
  have henv_pos : (0 : ℝ) ≤
      ((N : ℝ) + 2) ^ (δ * (x.m : ℝ)) * ((L : ℝ) + 1) ^ (wR * e + dR + 2) := by
    positivity
  have hdec_le : (t (cliqueToFOMC x) : ℝ) ≤
      ((kC : ℝ) * (2 : ℝ) ^ (ε' * 392 * (Cq : ℝ) * (x.m : ℝ)) *
        (8 : ℝ) ^ (ε' * 162 * (Cq : ℝ) * (x.m : ℝ)) *
        (2 : ℝ) ^ (ε' * 200 * 2) * ((cR : ℝ) + 1) ^ e + (kC : ℝ)) *
        (((N : ℝ) + 2) ^ (δ * (x.m : ℝ)) * ((L : ℝ) + 1) ^ (wR * e + dR + 2)) := by
    have hLe : ((L : ℝ) + 1) ^ (wR * e) ≤ ((L : ℝ) + 1) ^ (wR * e + dR + 2) :=
      pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) L]) (by omega)
    have h1env : (1 : ℝ) ≤ ((N : ℝ) + 2) ^ (δ * (x.m : ℝ)) * ((L : ℝ) + 1) ^ (wR * e + dR + 2) :=
      one_le_mul_of_one_le_of_one_le
        (Real.one_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) N]) (by positivity))
        (one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) L]))
    have hprod : (2 : ℝ) ^ (ε' * ((sepBudget (cliqueToFOMC x).graph (cliqueToFOMC x).sep) ^ 2 : ℝ) *
          ((cliqueToFOMC x).formula.foCount : ℝ)) *
          (((encModelCheckInstance (cliqueToFOMC x)).length : ℝ) + 1) ^ e ≤
        ((2 : ℝ) ^ (ε' * 392 * (Cq : ℝ) * (x.m : ℝ)) *
          (8 : ℝ) ^ (ε' * 162 * (Cq : ℝ) * (x.m : ℝ)) *
          (2 : ℝ) ^ (ε' * 200 * 2) * ((cR : ℝ) + 1) ^ e) *
          (((N : ℝ) + 2) ^ (δ * (x.m : ℝ)) * ((L : ℝ) + 1) ^ (wR * e + dR + 2)) := by
      calc _ ≤ ((2 : ℝ) ^ (ε' * 392 * (Cq : ℝ) * (x.m : ℝ)) *
              (8 : ℝ) ^ (ε' * 162 * (Cq : ℝ) * (x.m : ℝ)) *
              (2 : ℝ) ^ (ε' * 200 * 2) * ((N : ℝ) + 2) ^ (δ * (x.m : ℝ))) *
            (((cR : ℝ) + 1) ^ e * ((L : ℝ) + 1) ^ (wR * e + dR + 2)) := by
              have := hL_out.trans (mul_le_mul_of_nonneg_left hLe (by positivity))
              gcongr
        _ = _ := by ring
    nlinarith [hdec, hprod, h1env]
  have hf_ge' : (kC : ℝ) * (2 : ℝ) ^ (ε' * 392 * (Cq : ℝ) * (x.m : ℝ)) *
      (8 : ℝ) ^ (ε' * 162 * (Cq : ℝ) * (x.m : ℝ)) *
      (2 : ℝ) ^ (ε' * (200 : ℝ) * (2 : ℝ)) * ((cR : ℝ) + 1) ^ e + (kC : ℝ) + 4 ≤ (f x.m : ℝ) :=
    hf_ge
  push_cast
  rw [mul_assoc]
  nlinarith [hR_t, hdec_le, hf_ge', henv_pos]

/-- **Theorem `thm:hard1` (`vimeta.tex:847-850`)**:
Under `ETH`, there is no `2^{o(k^2 q)} · L^{O(1)}` algorithm for FO model checking parameterized by
vertex integrity `k` and quantifier count `q`. -/
theorem thm_hard1 (hETH : ETH) :
    ¬ ∀ ε : ℝ, 0 < ε → ∃ e : ℕ,
      DecidableInTimeO FOModelChecking encModelCheckInstance
        fun x => (2 : ℝ) ^ (ε * ((sepBudget x.graph x.sep) ^ 2 : ℝ) * (x.formula.foCount : ℝ)) *
          (((encModelCheckInstance x).length : ℝ) + 1) ^ e :=
  fun h => ETH.not_decidableInTimeO_Clique_noq hETH (thm_hard1_transfer_clique h)

/-- **Theorem 4 (Unconditional transfer to `ThreeColoring`)**:
there exists a fixed prenex MSO sentence `φ` (`phiThreeColPrenex`) such that any
`2^{2^{o(k^2)}} · L^{O(1)}` algorithm deciding whether `G ⊨ φ` for graphs of vertex integrity
budget `k = sepBudget G S` yields a `2^{o(|V|+|E|)}` algorithm for `ThreeColoring`. -/
theorem thm_hard2_transfer_threeColoring :
    ∃ φ : PrenexMSO,
      (∀ ε : ℝ, 0 < ε → ∃ e : ℕ,
        DecidableInTimeO {p : Graph × List ℕ | ModelsGraph p.1.induced φ.toMSO}
          (encPair encGraph (encList encNat))
          fun p => (2 : ℝ) ^ ((2 : ℝ) ^ (ε * ((sepBudget p.1 p.2) ^ 2 : ℝ))) *
            (((encPair encGraph (encList encNat) p).length : ℝ) + 1) ^ e) →
      DecidableInSubexpTime ThreeColoring encGraph
        fun G => G.vertices.length + G.edges.length := by
  refine ⟨phiThreeColPrenex, fun hMSO δ hδ => ?_⟩
  -- Instantiate `hMSO` at the fixed constant `ε := 1 / 324` (so `ε * 162 = 1 / 2`)!
  obtain ⟨e, hDec⟩ := hMSO (1 / 324) (by norm_num)
  obtain ⟨g, t, kC, hg, hgMSO, ht⟩ := hDec.exists_computableInO
  obtain ⟨dR, wR, hR_deg⟩ := computableInPolyTime_redGraphOfGraph.exists_degree
  obtain ⟨cR, hR_len⟩ := hR_deg.2
  have hcomp := hg.comp hR_deg.inO
  have hcorr : ∀ G : Graph, G ∈ ThreeColoring ↔ g (redGraphOfGraph G) = true :=
    fun G => (redGraphOfGraph_models_phiThreeCol_iff G).symm.trans (hgMSO _)
  let K : ℕ := ⌈(kC : ℝ) * (2 : ℝ) ^ (2 * δ + 64 / δ) * ((cR : ℝ) + 1) ^ e + (kC : ℝ) + 4⌉₊
  refine ⟨wR * e + dR + 2, DecidableInTimeO.of_computableInO hcomp hcorr
    (T := fun G => (K : ℝ) * ((2 : ℝ) ^ (δ * ((G.vertices.length + G.edges.length : ℕ) : ℝ)) *
      (((encGraph G).length : ℝ) + 1) ^ (wR * e + dR + 2)))
    (fun G => ?_) |>.mono K (fun G => le_add_of_le_of_nonneg le_rfl (by positivity))
    (fun G => by positivity)⟩
  set L := (encGraph G).length
  set N := G.vertices.length
  set n := G.vertices.length + G.edges.length
  have hL_out : (((encPair encGraph (encList encNat) (redGraphOfGraph G)).length : ℝ) + 1) ^ e ≤
      ((cR : ℝ) + 1) ^ e * ((L : ℝ) + 1) ^ (wR * e) := by
    have h1 : (encPair encGraph (encList encNat) (redGraphOfGraph G)).length ≤
        cR * (L + 1) ^ wR := hR_len G
    have h2 : ((encPair encGraph (encList encNat) (redGraphOfGraph G)).length : ℝ) + 1 ≤
        ((cR : ℝ) + 1) * ((L : ℝ) + 1) ^ wR := by
      have h1r : ((encPair encGraph (encList encNat) (redGraphOfGraph G)).length : ℝ) ≤
          (cR : ℝ) * ((L : ℝ) + 1) ^ wR := by exact_mod_cast h1
      have hge1 : (1 : ℝ) ≤ ((L : ℝ) + 1) ^ wR :=
        one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) L])
      linarith
    calc _ ≤ (((cR : ℝ) + 1) * ((L : ℝ) + 1) ^ wR) ^ e := by gcongr
      _ = ((cR : ℝ) + 1) ^ e * ((L : ℝ) + 1) ^ (wR * e) := by rw [mul_pow, ← pow_mul]
  -- Bound `2 ^ (1/324 * k_H^2) ≤ 16 * sqrt(N + 2) ≤ δ * n + (2 * δ + 64 / δ)`!
  have hinner : (2 : ℝ) ^ ((1 / 324 : ℝ) *
      ((sepBudget (redGraphOfGraph G).1 (redGraphOfGraph G).2 : ℕ) : ℝ) ^ 2) ≤
      δ * (n : ℝ) + (2 * δ + 64 / δ) := by
    have h1 := two_rpow_sepBudget_sq_le G (ε := 1 / 324) (by norm_num)
    have h2 : (2 : ℝ) ^ ((1 / 324 : ℝ) * 392) ≤ 4 := by
      calc (2 : ℝ) ^ ((1 / 324 : ℝ) * 392) ≤ (2 : ℝ) ^ (2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 4 := by norm_num
    have h3 : (8 * ((N : ℝ) + 2)) ^ ((1 / 324 : ℝ) * 162) ≤ 4 * Real.sqrt ((N : ℝ) + 2) := by
      rw [show (1 / 324 : ℝ) * 162 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow,
        Real.sqrt_mul (by norm_num)]
      have hsqrt8 : Real.sqrt 8 ≤ 4 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]
        exact Real.sqrt_le_sqrt (by norm_num)
      nlinarith [Real.sqrt_nonneg ((N : ℝ) + 2)]
    have h4 : (2 : ℝ) ^ ((1 / 324 : ℝ) *
        ((sepBudget (redGraphOfGraph G).1 (redGraphOfGraph G).2 : ℕ) : ℝ) ^ 2) ≤
        16 * Real.sqrt ((N : ℝ) + 2) := by
      calc _ ≤ (2 : ℝ) ^ ((1 / 324 : ℝ) * 392) * (8 * ((N : ℝ) + 2)) ^ ((1 / 324 : ℝ) * 162) := h1
        _ ≤ 4 * (4 * Real.sqrt ((N : ℝ) + 2)) := by gcongr
        _ = 16 * Real.sqrt ((N : ℝ) + 2) := by ring
    have hAMGM : 16 * Real.sqrt ((N : ℝ) + 2) ≤ δ * ((N : ℝ) + 2) + 64 / δ := by
      have hsq := sq_nonneg (Real.sqrt δ * Real.sqrt ((N : ℝ) + 2) - 8 / Real.sqrt δ)
      have hN2 : 0 ≤ (N : ℝ) + 2 := by positivity
      have hsd : Real.sqrt δ ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hδ)
      have h1' : (Real.sqrt δ * Real.sqrt ((N : ℝ) + 2)) ^ 2 = δ * ((N : ℝ) + 2) := by
        rw [mul_pow, Real.sq_sqrt hδ.le, Real.sq_sqrt hN2]
      have h2' : (8 / Real.sqrt δ) ^ 2 = 64 / δ := by
        rw [div_pow, Real.sq_sqrt hδ.le]; norm_num
      have h3' : 2 * (Real.sqrt δ * Real.sqrt ((N : ℝ) + 2)) * (8 / Real.sqrt δ) =
          16 * Real.sqrt ((N : ℝ) + 2) := by
        field_simp; ring
      nlinarith
    have hNn : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.le_add_right _ _
    nlinarith
  have hexp : (2 : ℝ) ^ ((2 : ℝ) ^ ((1 / 324 : ℝ) *
      ((sepBudget (redGraphOfGraph G).1 (redGraphOfGraph G).2 : ℕ) : ℝ) ^ 2)) ≤
      (2 : ℝ) ^ (2 * δ + 64 / δ) * (2 : ℝ) ^ (δ * (n : ℝ)) := by
    calc _ ≤ (2 : ℝ) ^ (δ * (n : ℝ) + (2 * δ + 64 / δ)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hinner
      _ = (2 : ℝ) ^ (2 * δ + 64 / δ) * (2 : ℝ) ^ (δ * (n : ℝ)) := by
          rw [← Real.rpow_add (by norm_num)]; congr 1; ring
  have hR_t : ((L : ℝ) + 1) ^ dR ≤
      1 * ((2 : ℝ) ^ (δ * (n : ℝ)) * ((L : ℝ) + 1) ^ (wR * e + dR + 2)) := by
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (δ * (n : ℝ)) := Real.one_le_rpow (by norm_num) (by positivity)
    have h2 : ((L : ℝ) + 1) ^ dR ≤ ((L : ℝ) + 1) ^ (wR * e + dR + 2) :=
      pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) L]) (by omega)
    rw [one_mul]
    exact (one_mul _).symm.trans_le (mul_le_mul h1 h2 (by positivity) (by positivity))
  have hdec_le : (t (redGraphOfGraph G) : ℝ) ≤
      ((kC : ℝ) * (2 : ℝ) ^ (2 * δ + 64 / δ) * ((cR : ℝ) + 1) ^ e + (kC : ℝ)) *
        ((2 : ℝ) ^ (δ * (n : ℝ)) * ((L : ℝ) + 1) ^ (wR * e + dR + 2)) := by
    have hdec := ht (redGraphOfGraph G)
    have hLe : ((L : ℝ) + 1) ^ (wR * e) ≤ ((L : ℝ) + 1) ^ (wR * e + dR + 2) :=
      pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) L]) (by omega)
    have h1env : (1 : ℝ) ≤ (2 : ℝ) ^ (δ * (n : ℝ)) * ((L : ℝ) + 1) ^ (wR * e + dR + 2) :=
      one_le_mul_of_one_le_of_one_le (Real.one_le_rpow (by norm_num) (by positivity))
        (one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) L]))
    have hprod : (2 : ℝ) ^ ((2 : ℝ) ^ ((1 / 324 : ℝ) *
          ((sepBudget (redGraphOfGraph G).1 (redGraphOfGraph G).2 : ℕ) : ℝ) ^ 2)) *
          (((encPair encGraph (encList encNat) (redGraphOfGraph G)).length : ℝ) + 1) ^ e ≤
        ((2 : ℝ) ^ (2 * δ + 64 / δ) * ((cR : ℝ) + 1) ^ e) *
          ((2 : ℝ) ^ (δ * (n : ℝ)) * ((L : ℝ) + 1) ^ (wR * e + dR + 2)) := by
      calc _ ≤ ((2 : ℝ) ^ (2 * δ + 64 / δ) * (2 : ℝ) ^ (δ * (n : ℝ))) *
            (((cR : ℝ) + 1) ^ e * ((L : ℝ) + 1) ^ (wR * e + dR + 2)) := by
              have := hL_out.trans (mul_le_mul_of_nonneg_left hLe (by positivity))
              gcongr
        _ = _ := by ring
    nlinarith [hdec, hprod, h1env]
  have hK := Nat.le_ceil
    ((kC : ℝ) * (2 : ℝ) ^ (2 * δ + 64 / δ) * ((cR : ℝ) + 1) ^ e + (kC : ℝ) + 4)
  have hK' : (kC : ℝ) * (2 : ℝ) ^ (2 * δ + 64 / δ) * ((cR : ℝ) + 1) ^ e + (kC : ℝ) + 4 ≤
      (K : ℝ) := hK
  have hpos_env : (0 : ℝ) ≤ (2 : ℝ) ^ (δ * (n : ℝ)) * ((L : ℝ) + 1) ^ (wR * e + dR + 2) := by
    positivity
  push_cast
  nlinarith [hR_t, hdec_le, hK', hpos_env]

/-- **Theorem 4 (`vimeta.tex:904-907`)**:
There exists a fixed prenex MSO sentence `φ` such that, under `ETH`, deciding whether `G ⊨ φ`
cannot be solved in time `2^{2^{o(k^2)}} · L^{O(1)}` on graphs of vertex integrity `k`. -/
theorem thm_hard2 (hETH : ETH) :
    ∃ φ : PrenexMSO,
      ¬ ∀ ε : ℝ, 0 < ε → ∃ e : ℕ,
        DecidableInTimeO {p : Graph × List ℕ | ModelsGraph p.1.induced φ.toMSO}
          (encPair encGraph (encList encNat))
          fun p => (2 : ℝ) ^ ((2 : ℝ) ^ (ε * ((sepBudget p.1 p.2) ^ 2 : ℝ))) *
            (((encPair encGraph (encList encNat) p).length : ℝ) + 1) ^ e := by
  obtain ⟨φ, htr⟩ := thm_hard2_transfer_threeColoring
  exact ⟨φ, fun h => hETH.not_decidableInSubexpTime_ThreeColoring (htr h)⟩

/-! ### Unconditional Non-Degenerate Joint-Hypothesis Witnesses -/

/-- Non-vacuity witness for `models_phiThreeCol_iff`: on the triangle `K_3` padded to `n = 4`
vertices (`2^2`), `k = redParam 4 = 2`, `NoSepDegOne` holds and `H(K_3) ⊨ φ_{Col}` (3-colorable). -/
theorem witness_phiThreeCol_triangle :
    let edges : Fin 3 → Fin 4 × Fin 4 := ![((0 : Fin 4), (1 : Fin 4)), (1, 2), (2, 0)]
    NoSepDegOne (k := redParam 4) edges ∧
    ModelsGraph (redGraph (k := redParam 4) edges) phiThreeCol := by
  intro edges
  have hsep : NoSepDegOne (k := redParam 4) edges :=
    noSepDegOne_of_pow_two (r := 2) (by omega) (one_le_redParam 4) edges
  refine ⟨hsep,
    (models_phiThreeCol_iff (le_two_pow_redParam_sq 4) (one_le_redParam 4) edges hsep).mpr ?_⟩
  refine ⟨![0, 1, 2, 0], ?_⟩
  intro j; fin_cases j <;> decide

/-- Non-vacuity witness for `models_phiClique_iff`: on the triangle `K_3` padded to `n = 4`,
`H(K_3) ⊨ φ_C(3)` (has a 3-clique) and `¬ (H(K_3) ⊨ φ_C(4))` (no 4-clique). -/
theorem witness_phiClique_triangle :
    let edges : Fin 3 → Fin 4 × Fin 4 := ![((0 : Fin 4), (1 : Fin 4)), (1, 2), (2, 0)]
    ModelsGraph (redGraph (k := redParam 4) edges) (phiClique 3) ∧
    ¬ ModelsGraph (redGraph (k := redParam 4) edges) (phiClique 4) := by
  intro edges
  have hsep : NoSepDegOne (k := redParam 4) edges :=
    noSepDegOne_of_pow_two (r := 2) (by omega) (one_le_redParam 4) edges
  have hloop : ∀ j : Fin 3, (edges j).1 ≠ (edges j).2 := by
    intro j; fin_cases j <;> decide
  rw [models_phiClique_iff (le_two_pow_redParam_sq 4) (one_le_redParam 4) edges hsep hloop,
      models_phiClique_iff (le_two_pow_redParam_sq 4) (one_le_redParam 4) edges hsep hloop]
  constructor
  · refine ⟨![0, 1, 2], by decide, fun a b hab => ?_⟩
    fin_cases a <;> fin_cases b
    · exact absurd rfl hab
    · exact ⟨0, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨2, Or.inr ⟨rfl, rfl⟩⟩
    · exact ⟨0, Or.inr ⟨rfl, rfl⟩⟩
    · exact absurd rfl hab
    · exact ⟨1, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨2, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨1, Or.inr ⟨rfl, rfl⟩⟩
    · exact absurd rfl hab
  · rintro ⟨f, hfinj, hadj⟩
    have hsurj : Function.Surjective f := (Fintype.bijective_iff_injective_and_card f).mpr
      ⟨hfinj, by simp⟩ |>.2
    obtain ⟨a, ha⟩ := hsurj 3
    obtain ⟨b, hb⟩ := hsurj 0
    have hab : a ≠ b := fun h => by rw [h, hb] at ha; exact absurd ha (by decide)
    obtain ⟨j, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := hadj a b hab <;>
      (fin_cases j <;> simp [edges] at h1 h2 <;> omega)

end Papers.arxiv_2109_10333
