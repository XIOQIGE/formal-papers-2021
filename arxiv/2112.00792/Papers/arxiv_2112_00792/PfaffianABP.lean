module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Andrews, Michael A. Forbes, "Ideals,
   Determinants, and Straightening: Proving and Using Lower Bounds for Polynomial Ideals",
   arXiv:2112.00792, https://arxiv.org/abs/2112.00792, DOI:
   https://doi.org/10.1145/3519935.3520025. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2112_00792.LayeredABP
public import Papers.arxiv_2112_00792.PfaffianSimpleClows

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Division-Free Layered ABP for the Pfaffian (Mahajan–Subramanya–Vinay 2004)

Constructs the explicit layered algebraic branching program (`pfaffianLayeredABP`)
with at most `2 * t ^ 3 + 2` vertices computing `pfaffian t (genericSkewMatrix K (2 * t))`
over every commutative ring `K` (`pfaffian_layeredABP`, MSV04 Theorem 12).
-/

public section

namespace Papers.arxiv_2112_00792

open Matrix MvPolynomial

section LayeredABPConstruction

/-- Convert a list of `(head, vertex)` states into a list of clows by grouping consecutive states
with the same head `h`. -/
def statesToClows {t : ℕ} : List (Fin t × Fin (2 * t)) → List (List (Fin (2 * t)))
  | [] => []
  | [(_, u)] => [[u]]
  | (h₁, u₁) :: (h₂, u₂) :: rest =>
    match statesToClows ((h₂, u₂) :: rest) with
    | [] => [[u₁]]
    | c :: cs => if h₁ = h₂ then (u₁ :: c) :: cs else [u₁] :: c :: cs

/-- Convert a list of clows into its list of `(head, vertex)` states. -/
def clowsToStates {t : ℕ} (ht : 0 < t) (C : List (List (Fin (2 * t)))) :
    List (Fin t × Fin (2 * t)) :=
  (C.map fun c => c.map fun v => (clowHead ht c, v)).flatten

theorem clowsToStates_length {t : ℕ} (ht : 0 < t) (C : List (List (Fin (2 * t)))) :
    (clowsToStates ht C).length = (C.map List.length).sum := by
  induction C with
  | nil => simp [clowsToStates]
  | cons c cs ih =>
    simp only [clowsToStates, List.map_cons, List.flatten_cons, List.length_append,
      List.length_map, List.sum_cons]
    exact congrArg (c.length + ·) ih

/-- Product of MSV ABP edge weights along a state list (from first state, closing last clow). -/
def stateListWeight {R : Type*} [CommRing R] {t : ℕ}
    (A : Matrix (Fin (2 * t)) (Fin (2 * t)) R) : List (Fin t × Fin (2 * t)) → R
  | [] => 1
  | [(h, u)] => -msvEdge A u (evenVert h)
  | (h, u) :: (h', u') :: rest =>
    (if h' = h ∧ h < blockOf u' then msvEdge A u u'
     else if h < h' ∧ u' = evenVert h' then -msvEdge A u (evenVert h)
     else 0) * stateListWeight A ((h', u') :: rest)

theorem stateListWeight_clowsToStates {R : Type*} [CommRing R] {t : ℕ} (ht : 0 < t)
    (A : Matrix (Fin (2 * t)) (Fin (2 * t)) R) (C : List (List (Fin (2 * t))))
    (hvalid : ∀ c ∈ C, match c with
      | [] => False
      | v₀ :: ws => v₀.1 % 2 = 0 ∧ ∀ v ∈ ws, blockOf v₀ < blockOf v)
    (hinc : (C.map (clowHead ht)).Pairwise (· < ·)) :
    stateListWeight A (clowsToStates ht C) = clowSeqWeight A C := by
  have hsingle : ∀ (h : Fin t) (u : Fin (2 * t)) (ws : List (Fin (2 * t)))
      (rest : List (Fin t × Fin (2 * t))),
      (∀ v ∈ ws, h < blockOf v) →
      (match rest with
       | [] => True
       | (h', u') :: _ => h < h' ∧ u' = evenVert h') →
      stateListWeight A ((h, u) :: (ws.map (fun v => (h, v)) ++ rest)) =
        (-walkProd A u ws (evenVert h)) * stateListWeight A rest := by
    intro h u ws rest hws hrest
    induction ws generalizing u with
    | nil =>
      cases rest with
      | nil => simp [stateListWeight, walkProd_nil]
      | cons p rest' =>
        rcases p with ⟨h', u'⟩
        rcases hrest with ⟨hh', hu'⟩
        have hne : h' ≠ h := ne_of_gt hh'
        simp only [List.map_nil, List.nil_append, stateListWeight, walkProd_nil,
          hne, false_and, ↓reduceIte, hh', hu', and_self]
    | cons v ws' ih =>
      have hv : h < blockOf v := hws v (List.mem_cons_self ..)
      have hws' : ∀ w ∈ ws', h < blockOf w := fun w hw => hws w (List.mem_cons_of_mem _ hw)
      simp only [List.map_cons, List.cons_append, stateListWeight, true_and, hv, ↓reduceIte,
        walkProd_cons]
      rw [ih v hws']
      ring
  induction C with
  | nil => simp [clowsToStates, stateListWeight, clowSeqWeight_def]
  | cons c cs ih =>
    have hc := hvalid c (List.mem_cons_self ..)
    cases c with
    | nil => exact False.elim hc
    | cons v₀ ws =>
      rcases hc with ⟨hv₀_ev, hws⟩
      have hcs_valid : ∀ c' ∈ cs, match c' with
          | [] => False
          | w₀ :: ws' => w₀.1 % 2 = 0 ∧ ∀ v ∈ ws', blockOf w₀ < blockOf v :=
        fun c' hc' => hvalid c' (List.mem_cons_of_mem _ hc')
      have hcs_inc : (cs.map (clowHead ht)).Pairwise (· < ·) :=
        (List.pairwise_cons.1 hinc).2
      have hrest : match clowsToStates ht cs with
          | [] => True
          | (h', u') :: _ => blockOf v₀ < h' ∧ u' = evenVert h' := by
        cases cs with
        | nil => trivial
        | cons c' cs' =>
          have hc' := hcs_valid c' (List.mem_cons_self ..)
          cases c' with
          | nil => exact False.elim hc'
          | cons w₀ ws' =>
            rcases hc' with ⟨hw₀_ev, _⟩
            have hlt : blockOf v₀ < blockOf w₀ :=
              (List.pairwise_cons.1 hinc).1 (blockOf w₀) (by simp [clowHead_cons])
            simp only [clowsToStates, List.map_cons, List.flatten_cons, List.cons_append,
              clowHead_cons]
            exact ⟨hlt, (evenVert_blockOf_of_even hw₀_ev).symm⟩
      have hconv : clowsToStates ht ((v₀ :: ws) :: cs) =
          (blockOf v₀, v₀) :: (ws.map (fun v => (blockOf v₀, v)) ++ clowsToStates ht cs) := by
        simp [clowsToStates, clowHead_cons]
      rw [hconv, hsingle (blockOf v₀) v₀ ws (clowsToStates ht cs) hws hrest,
        evenVert_blockOf_of_even hv₀_ev, ih hcs_valid hcs_inc]
      simp [clowSeqWeight_def, clowWeight_cons]

theorem statesToClows_clowsToStates {t : ℕ} (ht : 0 < t) (C : List (List (Fin (2 * t))))
    (hvalid : ∀ c ∈ C, match c with
      | [] => False
      | v₀ :: ws => v₀.1 % 2 = 0 ∧ ∀ v ∈ ws, blockOf v₀ < blockOf v)
    (hinc : (C.map (clowHead ht)).Pairwise (· < ·)) :
    statesToClows (clowsToStates ht C) = C := by
  have hsingle : ∀ (h : Fin t) (u : Fin (2 * t)) (ws : List (Fin (2 * t)))
      (rest : List (Fin t × Fin (2 * t))) (cs : List (List (Fin (2 * t)))),
      statesToClows rest = cs →
      (match rest with
       | [] => cs = []
       | (h', _) :: _ => h ≠ h' ∧ cs ≠ []) →
      statesToClows ((h, u) :: (ws.map (fun v => (h, v)) ++ rest)) = (u :: ws) :: cs := by
    intro h u ws rest cs hcs hrest
    induction ws generalizing u with
    | nil =>
      cases rest with
      | nil => subst hrest; simp [statesToClows]
      | cons p rest' =>
        rcases p with ⟨h', u'⟩
        rcases hrest with ⟨hne, hcs_ne⟩
        simp only [List.map_nil, List.nil_append, statesToClows]
        rw [hcs]
        cases cs with
        | nil => exact absurd rfl hcs_ne
        | cons c' cs' => simp [hne]
    | cons v ws' ih =>
      simp only [List.map_cons, List.cons_append, statesToClows]
      rw [ih v]
      simp
  induction C with
  | nil => simp [clowsToStates, statesToClows]
  | cons c cs ih =>
    have hc := hvalid c (List.mem_cons_self ..)
    cases c with
    | nil => exact False.elim hc
    | cons v₀ ws =>
      have hcs_valid : ∀ c' ∈ cs, match c' with
          | [] => False
          | w₀ :: ws' => w₀.1 % 2 = 0 ∧ ∀ v ∈ ws', blockOf w₀ < blockOf v :=
        fun c' hc' => hvalid c' (List.mem_cons_of_mem _ hc')
      have hcs_inc : (cs.map (clowHead ht)).Pairwise (· < ·) :=
        (List.pairwise_cons.1 hinc).2
      have hrest : match clowsToStates ht cs with
          | [] => cs = []
          | (h', _) :: _ => blockOf v₀ ≠ h' ∧ cs ≠ [] := by
        cases cs with
        | nil => rfl
        | cons c' cs' =>
          have hc' := hcs_valid c' (List.mem_cons_self ..)
          cases c' with
          | nil => exact False.elim hc'
          | cons w₀ ws' =>
            have hlt : blockOf v₀ < blockOf w₀ :=
              (List.pairwise_cons.1 hinc).1 (blockOf w₀) (by simp [clowHead_cons])
            simp only [clowsToStates, List.map_cons, List.flatten_cons, List.cons_append,
              clowHead_cons]
            exact ⟨ne_of_lt hlt, List.cons_ne_nil _ _⟩
      have hconv : clowsToStates ht ((v₀ :: ws) :: cs) =
          (blockOf v₀, v₀) :: (ws.map (fun v => (blockOf v₀, v)) ++ clowsToStates ht cs) := by
        simp [clowsToStates, clowHead_cons]
      rw [hconv]
      exact hsingle (blockOf v₀) v₀ ws (clowsToStates ht cs) cs (ih hcs_valid hcs_inc) hrest

theorem statesToClows_valid_and_inv {t : ℕ} (ht : 0 < t) (S : List (Fin t × Fin (2 * t)))
    (hS_ne : S ≠ [])
    (hfirst : match S with | [] => True | (h, u) :: _ => u = evenVert h)
    (hstep : ∀ i (hi : i + 1 < S.length),
      let (h, _) := S[i]'(by omega)
      let (h', u') := S[i + 1]'hi
      (h' = h ∧ h < blockOf u') ∨ (h < h' ∧ u' = evenVert h')) :
    let C := statesToClows S
    (∀ c ∈ C, match c with
      | [] => False
      | v₀ :: ws => v₀.1 % 2 = 0 ∧ ∀ v ∈ ws, blockOf v₀ < blockOf v) ∧
    (C.map (clowHead ht)).Pairwise (· < ·) ∧
    clowsToStates ht C = S := by
  match S with
  | [] => exact absurd rfl hS_ne
  | [(h, u)] =>
    have hu : u = evenVert h := hfirst
    rw [hu]
    refine ⟨?_, ?_, ?_⟩
    · intro c hc
      simp only [statesToClows, List.mem_singleton] at hc
      subst hc
      exact ⟨evenVert_mod h, fun _ hv => by simp at hv⟩
    · simp [statesToClows]
    · simp [statesToClows, clowsToStates, clowHead_cons, blockOf_evenVert]
  | (h₁, u₁) :: (h₂, u₂) :: rest =>
    have hu₁ : u₁ = evenVert h₁ := hfirst
    have h01 := hstep 0 (by simp)
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at h01
    have htail_step : ∀ i (hi : i + 1 < ((h₂, u₂) :: rest).length),
        let (h, _) := ((h₂, u₂) :: rest)[i]'(by omega)
        let (h', u') := ((h₂, u₂) :: rest)[i + 1]'hi
        (h' = h ∧ h < blockOf u') ∨ (h < h' ∧ u' = evenVert h') :=
      fun i hi => hstep (i + 1) (by simp at hi ⊢; omega)
    rcases h01 with ⟨hh21, hlt_u₂⟩ | ⟨hlt_h, hu₂⟩
    · subst hh21
      have hstep_rep : ∀ i (hi : i + 1 < ((h₂, evenVert h₂) :: rest).length),
          let (h, _) := ((h₂, evenVert h₂) :: rest)[i]'(by omega)
          let (h', u') := ((h₂, evenVert h₂) :: rest)[i + 1]'hi
          (h' = h ∧ h < blockOf u') ∨ (h < h' ∧ u' = evenVert h') := by
        intro i hi
        cases i with
        | zero => simpa using htail_step 0 (by simpa using hi)
        | succ i' =>
          have h := htail_step (i' + 1) (by simpa using hi)
          simp only [List.getElem_cons_succ] at h ⊢
          exact h
      have ih := statesToClows_valid_and_inv ht ((h₂, evenVert h₂) :: rest)
        (List.cons_ne_nil _ _) rfl hstep_rep
      have hrel : ∀ (a b : Fin (2 * t)),
          ∃ ws cs, statesToClows ((h₂, a) :: rest) = (a :: ws) :: cs ∧
                   statesToClows ((h₂, b) :: rest) = (b :: ws) :: cs := by
        intro a b
        cases rest with
        | nil => exact ⟨[], [], rfl, rfl⟩
        | cons p rest' =>
          rcases p with ⟨h₃, u₃⟩
          cases hst : statesToClows ((h₃, u₃) :: rest') with
          | nil => exact ⟨[], [], by simp [statesToClows, hst], by simp [statesToClows, hst]⟩
          | cons c cs =>
            by_cases h23 : h₂ = h₃
            · exact ⟨c, cs, by simp [statesToClows, hst, h23], by simp [statesToClows, hst, h23]⟩
            · exact ⟨[], c :: cs, by simp [statesToClows, hst, h23],
                by simp [statesToClows, hst, h23]⟩
      rcases hrel u₂ (evenVert h₂) with ⟨ws, cs, hst_u₂, hst_ev⟩
      have hst_full : statesToClows ((h₂, u₁) :: (h₂, u₂) :: rest) = (u₁ :: u₂ :: ws) :: cs := by
        simp [statesToClows, hst_u₂]
      rw [hst_ev] at ih
      rcases ih with ⟨ih_val, ih_inc, ih_inv⟩
      have hws_lt : ∀ v ∈ ws, h₂ < blockOf v := by
        have h0 := ih_val (evenVert h₂ :: ws) (List.mem_cons_self ..)
        simpa [blockOf_evenVert] using h0.2
      rw [hst_full]
      refine ⟨?_, ?_, ?_⟩
      · intro c hc
        rcases List.mem_cons.1 hc with rfl | hcs
        · refine ⟨hu₁ ▸ evenVert_mod h₂, fun v hv => ?_⟩
          rw [hu₁, blockOf_evenVert]
          rcases List.mem_cons.1 hv with rfl | hvw
          · exact hlt_u₂
          · exact hws_lt v hvw
        · exact ih_val c (List.mem_cons_of_mem _ hcs)
      · have heq_hd : clowHead ht (u₁ :: u₂ :: ws) = clowHead ht (evenVert h₂ :: ws) := by
          simp [clowHead_cons, hu₁]
        simpa [heq_hd] using ih_inc
      · simp only [clowsToStates, List.map_cons, List.flatten_cons] at ih_inv ⊢
        have hhd_eq : clowHead ht (u₁ :: u₂ :: ws) = h₂ := by
          simp [clowHead_cons, hu₁, blockOf_evenVert]
        have hhd_ev : clowHead ht (evenVert h₂ :: ws) = h₂ := by
          simp [clowHead_cons, blockOf_evenVert]
        rw [hhd_ev] at ih_inv
        rw [hhd_eq]
        simp only [List.cons_append] at ih_inv ⊢
        exact congrArg ((h₂, u₁) :: ·) (congrArg ((h₂, u₂) :: ·) (List.cons.inj ih_inv).2)
    · have ih := statesToClows_valid_and_inv ht ((h₂, u₂) :: rest)
        (List.cons_ne_nil _ _) hu₂ htail_step
      rcases ih with ⟨ih_val, ih_inc, ih_inv⟩
      have hne : h₁ ≠ h₂ := ne_of_lt hlt_h
      have hst_ne : statesToClows ((h₂, u₂) :: rest) ≠ [] := by
        intro h0; rw [h0] at ih_inv; simp [clowsToStates] at ih_inv
      cases hst : statesToClows ((h₂, u₂) :: rest) with
      | nil => exact absurd hst hst_ne
      | cons c cs =>
        rw [hst] at ih_val ih_inc ih_inv
        have hst_full : statesToClows ((h₁, u₁) :: (h₂, u₂) :: rest) = [u₁] :: c :: cs := by
          simp [statesToClows, hst, hne]
        rw [hst_full]
        have hc_hd : clowHead ht c = h₂ := by
          cases c with
          | nil => exact False.elim (ih_val [] (List.mem_cons_self ..))
          | cons w₀ ws' =>
            simp only [clowsToStates, List.map_cons, List.flatten_cons, List.cons_append] at ih_inv
            exact congrArg Prod.fst (List.cons.inj ih_inv).1
        refine ⟨?_, ?_, ?_⟩
        · intro c' hc'
          rcases List.mem_cons.1 hc' with rfl | hrest'
          · exact ⟨hu₁ ▸ evenVert_mod h₁, fun _ hv => by simp at hv⟩
          · exact ih_val c' hrest'
        · rw [List.map_cons, List.pairwise_cons]
          refine ⟨fun h' hh' => ?_, ih_inc⟩
          simp only [clowHead_cons, hu₁, blockOf_evenVert]
          rw [List.map_cons] at hh'
          rcases List.mem_cons.1 hh' with rfl | htail'
          · exact hc_hd.symm ▸ hlt_h
          · exact lt_trans (hc_hd.symm ▸ hlt_h) ((List.pairwise_cons.1 ih_inc).1 h' htail')
        · simp only [clowsToStates, List.map_cons, List.flatten_cons, List.map_nil,
            List.cons_append, List.nil_append, clowHead_cons, hu₁, blockOf_evenVert]
          exact congrArg ((h₁, evenVert h₁) :: ·) ih_inv

/-- Vertex encoding for the MSV04 Pfaffian layered ABP (`1 ≤ t`, `2 * t^3 + 2` vertices). -/
@[expose] def pfaffVert {t : ℕ} (ℓ h : Fin t) (u : Fin (2 * t)) : Fin (2 * t ^ 3 + 2) :=
  ⟨1 + ℓ.1 * (2 * t ^ 2) + h.1 * (2 * t) + u.1, by
    have h1 : ℓ.1 + 1 ≤ t := ℓ.2
    have h2 : h.1 + 1 ≤ t := h.2
    have h3 : u.1 < 2 * t := u.2
    nlinarith⟩

/-- Decoding a middle vertex `i : Fin (2 * t ^ 3 + 2)` (`1 ≤ i.1 ≤ 2 * t ^ 3`) into `(ℓ, h, u)`. -/
def decodePfaffVert {t : ℕ} (ht : 0 < t) (i : Fin (2 * t ^ 3 + 2)) :
    Option (Fin t × Fin t × Fin (2 * t)) :=
  if h1 : 1 ≤ i.1 ∧ i.1 ≤ 2 * t ^ 3 then
    let idx := i.1 - 1
    let ℓ := idx / (2 * t ^ 2)
    let rem := idx % (2 * t ^ 2)
    let h := rem / (2 * t)
    let u := rem % (2 * t)
    have hℓ : ℓ < t := by
      have hpos : 0 < 2 * t ^ 2 := by positivity
      exact Nat.div_lt_of_lt_mul (by
        have : 2 * t ^ 2 * t = 2 * t ^ 3 := by ring
        omega)
    have hh : h < t := by
      have hpos : 0 < 2 * t := by omega
      have hrem : rem < 2 * t ^ 2 := Nat.mod_lt _ (by positivity)
      exact Nat.div_lt_of_lt_mul (by
        have : 2 * t * t = 2 * t ^ 2 := by ring
        omega)
    have hu : u < 2 * t := Nat.mod_lt _ (by omega)
    some (⟨ℓ, hℓ⟩, ⟨h, hh⟩, ⟨u, hu⟩)
  else none

theorem decodePfaffVert_pfaffVert {t : ℕ} (ht : 0 < t) (ℓ h : Fin t) (u : Fin (2 * t)) :
    decodePfaffVert ht (pfaffVert ℓ h u) = some (ℓ, h, u) := by
  have h1 : 1 ≤ (pfaffVert ℓ h u).1 ∧ (pfaffVert ℓ h u).1 ≤ 2 * t ^ 3 := by
    refine ⟨by simp only [pfaffVert]; omega, ?_⟩
    simp only [pfaffVert]
    have hℓ : ℓ.1 + 1 ≤ t := ℓ.2
    have hh : h.1 + 1 ≤ t := h.2
    have hu : u.1 + 1 ≤ 2 * t := u.2
    nlinarith
  unfold decodePfaffVert
  rw [dite_eq_left_of_eq_true (eq_true h1)]
  have hidx : (pfaffVert ℓ h u).1 - 1 = ℓ.1 * (2 * t ^ 2) + (h.1 * (2 * t) + u.1) := by
    simp only [pfaffVert]; omega
  have hrem_lt : h.1 * (2 * t) + u.1 < 2 * t ^ 2 := by
    have hh : h.1 + 1 ≤ t := h.2
    have hu : u.1 < 2 * t := u.2
    nlinarith
  have hdiv1 : (ℓ.1 * (2 * t ^ 2) + (h.1 * (2 * t) + u.1)) / (2 * t ^ 2) = ℓ.1 := by
    rw [mul_comm ℓ.1, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hrem_lt, add_zero]
  have hmod1 : (ℓ.1 * (2 * t ^ 2) + (h.1 * (2 * t) + u.1)) % (2 * t ^ 2) = h.1 * (2 * t) + u.1 := by
    rw [mul_comm ℓ.1, Nat.mul_add_mod, Nat.mod_eq_of_lt hrem_lt]
  have hdiv2 : (h.1 * (2 * t) + u.1) / (2 * t) = h.1 := by
    rw [mul_comm h.1, Nat.mul_add_div (by omega), Nat.div_eq_of_lt u.2, add_zero]
  have hmod2 : (h.1 * (2 * t) + u.1) % (2 * t) = u.1 := by
    rw [mul_comm h.1, Nat.mul_add_mod, Nat.mod_eq_of_lt u.2]
  simp only [hidx, hdiv1, hmod1, hdiv2, hmod2]

theorem pfaffVert_of_decode {t : ℕ} (ht : 0 < t) {i : Fin (2 * t ^ 3 + 2)}
    {ℓ h : Fin t} {u : Fin (2 * t)} (hd : decodePfaffVert ht i = some (ℓ, h, u)) :
    i = pfaffVert ℓ h u := by
  unfold decodePfaffVert at hd
  by_cases h1 : 1 ≤ i.1 ∧ i.1 ≤ 2 * t ^ 3
  · rw [dite_eq_left_of_eq_true (eq_true h1)] at hd
    simp only [Option.some.injEq, Prod.mk.injEq] at hd
    rcases hd with ⟨rfl, rfl, rfl⟩
    ext
    simp only [pfaffVert]
    have hrem : (i.1 - 1) % (2 * t ^ 2) =
        ((i.1 - 1) % (2 * t ^ 2) / (2 * t)) * (2 * t) + (i.1 - 1) % (2 * t ^ 2) % (2 * t) := by
      have := Nat.div_add_mod ((i.1 - 1) % (2 * t ^ 2)) (2 * t)
      linarith
    have hfull : i.1 - 1 = ((i.1 - 1) / (2 * t ^ 2)) * (2 * t ^ 2) + (i.1 - 1) % (2 * t ^ 2) := by
      have := Nat.div_add_mod (i.1 - 1) (2 * t ^ 2)
      linarith
    omega
  · rw [dite_eq_right_of_eq_false (eq_false h1)] at hd
    simp at hd

/-- Total degree of every entry of `genericSkewMatrix K m` is at most `1`. -/
theorem totalDegree_genericSkewMatrix_le_one {K : Type*} [CommRing K] {m : ℕ} (a b : Fin m) :
    (genericSkewMatrix K m a b).totalDegree ≤ 1 := by
  have hX : ∀ p : StrictUpper m,
      (MvPolynomial.X p : MvPolynomial (StrictUpper m) K).totalDegree ≤ 1 :=
    fun p => by
      rw [MvPolynomial.X]
      exact (MvPolynomial.totalDegree_monomial_le _ 1).trans (by simp)
  simp only [genericSkewMatrix_def, Matrix.of_apply]
  split_ifs
  · exact hX _
  · rw [MvPolynomial.totalDegree_neg]; exact hX _
  · simp

/-- Total degree of `msvEdge (genericSkewMatrix K (2 * t)) u v` is at most `1`. -/
theorem totalDegree_msvEdge_genericSkew_le_one {K : Type*} [CommRing K] {t : ℕ}
    (u v : Fin (2 * t)) :
    (msvEdge (genericSkewMatrix K (2 * t)) u v).totalDegree ≤ 1 := by
  simp only [msvEdge_def]
  have hcast : ((psign u : ℤ) : MvPolynomial (StrictUpper (2 * t)) K) =
      MvPolynomial.C ((psign u : ℤ) : K) := by
    simp
  rw [hcast]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  simp only [MvPolynomial.totalDegree_C, zero_add]
  exact totalDegree_genericSkewMatrix_le_one _ _

/-- The explicit MSV04 layered ABP of size `2 * t ^ 3 + 2` (for `1 ≤ t`) computing
`pfaffian t (genericSkewMatrix K (2 * t))` over EVERY commutative ring `K`. -/
noncomputable def pfaffianLayeredABP (K : Type*) [CommRing K] (t : ℕ) (ht : 0 < t) :
    LayeredABP K (StrictUpper (2 * t)) (2 * t ^ 3 + 2) :=
  let A := genericSkewMatrix K (2 * t)
  { hm := by omega
    adj := Matrix.of fun i j =>
      if i.1 = 0 then
        match decodePfaffVert ht j with
        | some (ℓ', h', u') => if ℓ'.1 = 0 ∧ u' = evenVert h' then 1 else 0
        | none => 0
      else if j.1 = 2 * t ^ 3 + 1 then
        match decodePfaffVert ht i with
        | some (ℓ, h, u) => if ℓ.1 = t - 1 then -msvEdge A u (evenVert h) else 0
        | none => 0
      else
        match decodePfaffVert ht i, decodePfaffVert ht j with
        | some (ℓ, h, u), some (ℓ', h', u') =>
          if ℓ'.1 = ℓ.1 + 1 then
            if h' = h ∧ h < blockOf u' then msvEdge A u u'
            else if h < h' ∧ u' = evenVert h' then -msvEdge A u (evenVert h)
            else 0
          else 0
        | _, _ => 0
    adj_deg := fun i j => by
      simp only [Matrix.of_apply]
      split_ifs with h1 h2
      · cases decodePfaffVert ht j with
        | none => simp
        | some p => rcases p with ⟨ℓ', h', u'⟩; dsimp only; split_ifs <;> simp
      · cases decodePfaffVert ht i with
        | none => simp
        | some p =>
          rcases p with ⟨ℓ, h, u⟩; dsimp only
          split_ifs
          · rw [MvPolynomial.totalDegree_neg]; exact totalDegree_msvEdge_genericSkew_le_one _ _
          · simp
      · cases decodePfaffVert ht i with
        | none => simp
        | some p =>
          cases decodePfaffVert ht j with
          | none => simp
          | some q =>
            rcases p with ⟨ℓ, h, u⟩; rcases q with ⟨ℓ', h', u'⟩; dsimp only
            split_ifs
            · exact totalDegree_msvEdge_genericSkew_le_one _ _
            · rw [MvPolynomial.totalDegree_neg]; exact totalDegree_msvEdge_genericSkew_le_one _ _
            · simp
            · simp
    strictUpper := fun i j hji => by
      simp only [Matrix.of_apply]
      have hle : j.1 ≤ i.1 := hji
      split_ifs with h1 h2
      · cases hd : decodePfaffVert ht j with
        | none => rfl
        | some p =>
          rcases p with ⟨ℓ', h', u'⟩
          have hj := pfaffVert_of_decode ht hd
          have : 1 ≤ j.1 := by rw [hj]; simp only [pfaffVert]; omega
          omega
      · have hi : i.1 = 2 * t ^ 3 + 1 := by have := i.2; omega
        have hnot : ¬(1 ≤ i.1 ∧ i.1 ≤ 2 * t ^ 3) := by omega
        simp [decodePfaffVert, hnot]
      · cases hdi : decodePfaffVert ht i with
        | none => rfl
        | some p =>
          cases hdj : decodePfaffVert ht j with
          | none => rfl
          | some q =>
            rcases p with ⟨ℓ, h, u⟩; rcases q with ⟨ℓ', h', u'⟩; dsimp only
            by_cases hℓ : ℓ'.1 = ℓ.1 + 1
            · exfalso
              have hi := pfaffVert_of_decode ht hdi
              have hj := pfaffVert_of_decode ht hdj
              have hlt : i.1 < j.1 := by
                rw [hi, hj]; simp only [pfaffVert, hℓ]
                have hh : h.1 + 1 ≤ t := h.2
                have hu : u.1 < 2 * t := u.2
                nlinarith
              omega
            · simp [hℓ]
    layer := fun i =>
      if i.1 = 0 then 0
      else if i.1 = 2 * t ^ 3 + 1 then t + 1
      else
        match decodePfaffVert ht i with
        | some (ℓ, _, _) => ℓ.1 + 1
        | none => 0
    layer_source := by simp
    layer_edge := fun i j hij => by
      simp only [Matrix.of_apply] at hij
      split_ifs at hij with h1 h2
      · cases hdj : decodePfaffVert ht j with
        | none => simp [hdj] at hij
        | some p =>
          rcases p with ⟨ℓ', h', u'⟩
          simp only [hdj] at hij
          split_ifs at hij with hℓ
          · have hj := pfaffVert_of_decode ht hdj
            have hj1 : j.1 ≠ 0 := by rw [hj]; simp [pfaffVert]
            have hj2 : j.1 ≠ 2 * t ^ 3 + 1 := by
              rw [hj]; simp only [pfaffVert]
              have : ℓ'.1 + 1 ≤ t := ℓ'.2; have : h'.1 + 1 ≤ t := h'.2; have : u'.1 < 2 * t := u'.2
              nlinarith
            simp [h1, hj1, hj2, hℓ.1]
          · exact absurd rfl hij
      · cases hdi : decodePfaffVert ht i with
        | none => simp [hdi] at hij
        | some p =>
          rcases p with ⟨ℓ, h, u⟩
          simp only [hdi] at hij
          split_ifs at hij with hℓ
          · have hi := pfaffVert_of_decode ht hdi
            have hi1 : i.1 ≠ 0 := by rw [hi]; simp [pfaffVert]
            have hi2 : i.1 ≠ 2 * t ^ 3 + 1 := by
              rw [hi]; simp only [pfaffVert]
              have : ℓ.1 + 1 ≤ t := ℓ.2; have : h.1 + 1 ≤ t := h.2; have : u.1 < 2 * t := u.2
              nlinarith
            simp [hi1, hi2, h2, hℓ]; omega
          · exact absurd rfl hij
      · cases hdi : decodePfaffVert ht i with
        | none => simp [hdi] at hij
        | some p =>
          cases hdj : decodePfaffVert ht j with
          | none => simp [hdi, hdj] at hij
          | some q =>
            rcases p with ⟨ℓ, h, u⟩; rcases q with ⟨ℓ', h', u'⟩
            simp only [hdi, hdj] at hij
            by_cases hℓ : ℓ'.1 = ℓ.1 + 1
            · have hi := pfaffVert_of_decode ht hdi
              have hj := pfaffVert_of_decode ht hdj
              have hi1 : i.1 ≠ 0 := by rw [hi]; simp [pfaffVert]
              have hi2 : i.1 ≠ 2 * t ^ 3 + 1 := by
                rw [hi]; simp only [pfaffVert]
                have : ℓ.1 + 1 ≤ t := ℓ.2; have : h.1 + 1 ≤ t := h.2; have : u.1 < 2 * t := u.2
                nlinarith
              have hj1 : j.1 ≠ 0 := by rw [hj]; simp [pfaffVert]
              have hj2 : j.1 ≠ 2 * t ^ 3 + 1 := by
                rw [hj]; simp only [pfaffVert]
                have : ℓ'.1 + 1 ≤ t := ℓ'.2; have : h'.1 + 1 ≤ t := h'.2; have : u'.1 < 2 * t :=
                  u'.2
                nlinarith
              simp [hi1, hi2, hj1, hj2, hℓ]
            · simp [hℓ] at hij }

private def msvStepW {R : Type*} [CommRing R] {t : ℕ}
    (A : Matrix (Fin (2 * t)) (Fin (2 * t)) R) :
    (Fin t × Fin (2 * t)) → (Fin t × Fin (2 * t)) → R := fun ⟨h, u⟩ ⟨h', u'⟩ =>
  if h' = h ∧ h < blockOf u' then msvEdge A u u'
  else if h < h' ∧ u' = evenVert h' then -msvEdge A u (evenVert h)
  else 0

private def msvPrefW {R : Type*} [CommRing R] {t : ℕ}
    (A : Matrix (Fin (2 * t)) (Fin (2 * t)) R) :
    ∀ ℓ : ℕ, (Fin (ℓ + 1) → Fin t × Fin (2 * t)) → R
  | 0, p => if (p 0).2 = evenVert (p 0).1 then 1 else 0
  | ℓ + 1, p =>
    msvPrefW A ℓ (fun i => p i.castSucc) *
      msvStepW A (p (Fin.last ℓ).castSucc) (p (Fin.last (ℓ + 1)))

/-- Exact evaluation of `pfaffianLayeredABP`: computes `pfaffian t (genericSkewMatrix K (2 * t))`
over EVERY commutative ring `K`! -/
theorem pfaffianLayeredABP_eval {K : Type*} [CommRing K] {t : ℕ} (ht : 0 < t) :
    (pfaffianLayeredABP K t ht).eval = pfaffian t (genericSkewMatrix K (2 * t)) := by
  classical
  have : NeZero t := ⟨Nat.ne_of_gt ht⟩
  let A := genericSkewMatrix K (2 * t)
  let P := pfaffianLayeredABP K t ht
  let stepW := msvStepW A
  let prefW := msvPrefW A
  -- Prove by induction on `ℓ < t` that `P.val (pfaffVert ⟨ℓ, hℓ⟩ h u)` equals the sum of `prefW ℓ
  -- p` over all `p : Fin (ℓ + 1) → Fin t × Fin (2 * t)` with `p (Fin.last ℓ) = (h, u)`.
  have hlayer : ∀ (ℓ : ℕ) (hℓ : ℓ < t) (h : Fin t) (u : Fin (2 * t)),
      P.val (pfaffVert ⟨ℓ, hℓ⟩ h u) =
        ∑ p ∈ Finset.univ.filter (fun p : Fin (ℓ + 1) → Fin t × Fin (2 * t) =>
            p (Fin.last ℓ) = (h, u)),
          prefW ℓ p := by
    intro ℓ
    induction ℓ with
    | zero =>
      intro hℓ h u
      rw [LayeredABP.val_eq]
      have hne0 : (pfaffVert ⟨0, hℓ⟩ h u).1 ≠ 0 := by simp [pfaffVert]
      simp only [hne0, ↓reduceIte, zero_add]
      rw [Finset.sum_eq_single (⟨0, P.hm⟩ : Fin (2 * t ^ 3 + 2))]
      · have hval0 : P.val ⟨0, P.hm⟩ = 1 := by rw [LayeredABP.val_eq]; simp
        have hlt0 : (0 : ℕ) < (pfaffVert ⟨0, hℓ⟩ h u).1 := by simp [pfaffVert]
        simp only [hlt0, ↓reduceIte, hval0, one_mul]
        have hadj : P.adj ⟨0, P.hm⟩ (pfaffVert ⟨0, hℓ⟩ h u) =
            if u = evenVert h then 1 else 0 := by
          simp [P, pfaffianLayeredABP, decodePfaffVert_pfaffVert]
        rw [hadj]
        have hsing : (Finset.univ.filter (fun p : Fin 1 → Fin t × Fin (2 * t) =>
            p (Fin.last 0) = (h, u))) = {fun _ => (h, u)} := by
          ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · intro hp; funext x; rw [Fin.eq_zero x]; exact hp
          · intro hp; subst hp; rfl
        rw [hsing, Finset.sum_singleton]
        rfl
      · intro j _ hj
        split_ifs with hlt
        · have hj0 : j.1 ≠ 0 := fun h0 => hj (Fin.ext h0)
          have hne_sink : (pfaffVert ⟨0, hℓ⟩ h u).1 ≠ 2 * t ^ 3 + 1 := by
            simp only [pfaffVert]; have : h.1 + 1 ≤ t := h.2; have : u.1 < 2 * t := u.2; nlinarith
          have hadj0 : P.adj j (pfaffVert ⟨0, hℓ⟩ h u) = 0 := by
            simp only [P, pfaffianLayeredABP, Matrix.of_apply, hj0, ↓reduceIte, hne_sink,
              decodePfaffVert_pfaffVert]
            cases decodePfaffVert ht j with
            | none => rfl
            | some q => rcases q with ⟨ℓ', h', u'⟩; simp
          rw [hadj0, mul_zero]
        · rfl
      · intro hc; exact absurd (Finset.mem_univ _) hc
    | succ ℓ ih =>
      intro hℓ h u
      rw [LayeredABP.val_eq]
      have hne0 : (pfaffVert ⟨ℓ + 1, hℓ⟩ h u).1 ≠ 0 := by simp [pfaffVert]
      simp only [hne0, ↓reduceIte, zero_add]
      have hne_sink : (pfaffVert ⟨ℓ + 1, hℓ⟩ h u).1 ≠ 2 * t ^ 3 + 1 := by
        simp only [pfaffVert]
        have : ℓ + 1 + 1 ≤ t := hℓ; have : h.1 + 1 ≤ t := h.2; have : u.1 < 2 * t := u.2
        nlinarith
      -- Only predecessors at layer `ℓ` (`pfaffVert ⟨ℓ, _⟩ h₀ u₀`) have nonzero edges to `(ℓ+1, h,
      -- u)`!
      let Sℓ : Finset (Fin (2 * t ^ 3 + 2)) :=
        Finset.univ.image fun q : Fin t × Fin (2 * t) => pfaffVert ⟨ℓ, by omega⟩ q.1 q.2
      have hsum_prev : ∑ j : Fin (2 * t ^ 3 + 2),
            (if j.1 < (pfaffVert ⟨ℓ + 1, hℓ⟩ h u).1 then
              P.val j * P.adj j (pfaffVert ⟨ℓ + 1, hℓ⟩ h u) else 0) =
          ∑ q : Fin t × Fin (2 * t),
            P.val (pfaffVert ⟨ℓ, by omega⟩ q.1 q.2) * stepW q (h, u) := by
        have hsub : ∑ j : Fin (2 * t ^ 3 + 2),
              (if j.1 < (pfaffVert ⟨ℓ + 1, hℓ⟩ h u).1 then
                P.val j * P.adj j (pfaffVert ⟨ℓ + 1, hℓ⟩ h u) else 0) =
            ∑ j ∈ Sℓ,
              (if j.1 < (pfaffVert ⟨ℓ + 1, hℓ⟩ h u).1 then
                P.val j * P.adj j (pfaffVert ⟨ℓ + 1, hℓ⟩ h u) else 0) := by
          symm
          refine Finset.sum_subset (Finset.subset_univ Sℓ) fun j _ hj => ?_
          split_ifs with hlt
          · have hadj0 : P.adj j (pfaffVert ⟨ℓ + 1, hℓ⟩ h u) = 0 := by
              by_cases hj0 : j.1 = 0
              · simp only [P, pfaffianLayeredABP, Matrix.of_apply, hj0, ↓reduceIte,
                  decodePfaffVert_pfaffVert]
                simp
              · simp only [P, pfaffianLayeredABP, Matrix.of_apply, hj0, ↓reduceIte, hne_sink,
                  decodePfaffVert_pfaffVert]
                cases hdj : decodePfaffVert ht j with
                | none => rfl
                | some q =>
                  rcases q with ⟨ℓ', h', u'⟩
                  by_cases hℓ' : ℓ'.1 + 1 = ℓ + 1
                  · exfalso
                    have hℓeq : ℓ' = ⟨ℓ, by omega⟩ := Fin.ext (show ℓ'.1 = ℓ by omega)
                    have hj_eq : j = pfaffVert ⟨ℓ, by omega⟩ h' u' := by
                      rw [← hℓeq]; exact pfaffVert_of_decode ht hdj
                    exact hj (Finset.mem_image.2 ⟨(h', u'), Finset.mem_univ _, hj_eq.symm⟩)
                  · have hne : ℓ ≠ ℓ'.1 := by omega
                    simp [hne]
            rw [hadj0, mul_zero]
          · rfl
        rw [hsub, Finset.sum_image]
        · refine Finset.sum_congr rfl fun q _ => ?_
          have hlt : (pfaffVert ⟨ℓ, by omega⟩ q.1 q.2).1 < (pfaffVert ⟨ℓ + 1, hℓ⟩ h u).1 := by
            simp only [pfaffVert]
            have : q.1.1 + 1 ≤ t := q.1.2
            have : q.2.1 < 2 * t := q.2.2
            nlinarith
          have hj0 : (pfaffVert ⟨ℓ, by omega⟩ q.1 q.2).1 ≠ 0 := by simp [pfaffVert]
          have hadj : P.adj (pfaffVert ⟨ℓ, by omega⟩ q.1 q.2) (pfaffVert ⟨ℓ + 1, hℓ⟩ h u) =
              stepW q (h, u) := by
            simp only [P, pfaffianLayeredABP, Matrix.of_apply, hj0, hne_sink, ↓reduceIte,
              decodePfaffVert_pfaffVert, stepW, msvStepW]
            rfl
          simp only [hlt, ↓reduceIte, hadj]
        · intro q₁ _ q₂ _ hEq
          have hd := congrArg (decodePfaffVert ht) hEq
          simp only [decodePfaffVert_pfaffVert, Option.some.injEq, Prod.mk.injEq] at hd
          exact Prod.ext hd.2.1 hd.2.2
      rw [hsum_prev]
      simp_rw [ih (by omega), Finset.sum_mul]
      trans ∑ x ∈ Finset.univ.sigma (fun q : Fin t × Fin (2 * t) =>
          Finset.univ.filter fun i : Fin (ℓ + 1) → Fin t × Fin (2 * t) => i (Fin.last ℓ) = q),
          prefW ℓ x.2 * stepW x.1 (h, u)
      · symm; rw [Finset.sum_sigma]
      let snocP (p₀ : Fin (ℓ + 1) → Fin t × Fin (2 * t)) : Fin (ℓ + 2) → Fin t × Fin (2 * t) :=
        Fin.snoc (α := fun _ => Fin t × Fin (2 * t)) p₀ (h, u)
      refine Finset.sum_nbij'
        (fun x : Σ _ : Fin t × Fin (2 * t), Fin (ℓ + 1) → Fin t × Fin (2 * t) => snocP x.2)
        (fun p : Fin (ℓ + 2) → Fin t × Fin (2 * t) =>
          ⟨p (Fin.last ℓ).castSucc, fun i => p i.castSucc⟩)
        ?_ ?_ ?_ ?_ ?_
      · intro x hx
        simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hx ⊢
        simp [snocP]
      · intro p hp
        simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hp ⊢
      · intro x hx
        simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hx
        rcases x with ⟨q, p₀⟩
        have hq : snocP p₀ (Fin.last ℓ).castSucc = q := by
          simpa [snocP] using hx
        have hp₀ : (fun i : Fin (ℓ + 1) => snocP p₀ i.castSucc) = p₀ := by
          funext i; simp [snocP]
        exact Sigma.ext hq (by rw [hp₀])
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        funext i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simp [snocP, hp]
        · simp [snocP]
      · intro x hx
        simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hx
        dsimp only [prefW, msvPrefW]
        have hcast : (fun i : Fin (ℓ + 1) => snocP x.2 i.castSucc) = x.2 := by
          funext i; simp [snocP]
        rw [hcast]
        simp [snocP, hx]
        rfl
  -- Helper: relate `prefW ℓ p * (-msvEdge ...)` to `stateListWeight A (List.ofFn p)`!
  let listPref : List (Fin t × Fin (2 * t)) → MvPolynomial (StrictUpper (2 * t)) K :=
    fun L => List.recOn L 1 fun a rest ih =>
      match rest with
      | [] => 1
      | b :: _ => stepW a b * ih
  have hlistPref_nil : listPref [] = 1 := rfl
  have hlistPref_sing : ∀ a, listPref [a] = 1 := fun _ => rfl
  have hlistPref_cons2 : ∀ a b rest, listPref (a :: b :: rest) = stepW a b * listPref (b :: rest) :=
    fun _ _ _ => rfl
  have hlistPref_append : ∀ (L : List (Fin t × Fin (2 * t))) (a b : Fin t × Fin (2 * t)),
      listPref (L ++ [a, b]) = listPref (L ++ [a]) * stepW a b := by
    intro L a b
    induction L with
    | nil => simp [hlistPref_cons2, hlistPref_sing]
    | cons x xs ih =>
      cases xs with
      | nil => simp [hlistPref_cons2, hlistPref_sing]
      | cons y ys =>
        simp only [List.cons_append] at ih ⊢
        rw [hlistPref_cons2, hlistPref_cons2, ih, mul_assoc]
  have hsw_eq_pref : ∀ (L : List (Fin t × Fin (2 * t))) (a : Fin t × Fin (2 * t)),
      stateListWeight A (L ++ [a]) = listPref (L ++ [a]) * (-msvEdge A a.2 (evenVert a.1)) := by
    intro L a
    induction L with
    | nil => simp [stateListWeight, hlistPref_sing]
    | cons x xs ih =>
      cases xs with
      | nil =>
        simp only [List.cons_append, List.nil_append, stateListWeight, hlistPref_cons2,
          hlistPref_sing, mul_one, stepW, msvStepW]
      | cons y ys =>
        simp only [List.cons_append] at ih ⊢
        rw [stateListWeight, ih, hlistPref_cons2, mul_assoc]
        rfl
  have hprefW_eq : ∀ (ℓ : ℕ) (p : Fin (ℓ + 1) → Fin t × Fin (2 * t)),
      prefW ℓ p = (if (p 0).2 = evenVert (p 0).1 then 1 else 0) * listPref (List.ofFn p) := by
    intro ℓ
    induction ℓ with
    | zero =>
      intro p
      simp [prefW, msvPrefW, List.ofFn_succ, hlistPref_sing]
    | succ ℓ ih =>
      intro p
      change prefW ℓ (fun i => p i.castSucc) *
          stepW (p (Fin.last ℓ).castSucc) (p (Fin.last (ℓ + 1))) = _
      rw [ih (fun i => p i.castSucc)]
      have hof : List.ofFn p = List.ofFn (fun i : Fin (ℓ + 1) => p i.castSucc) ++
          [p (Fin.last (ℓ + 1))] := by
        rw [List.ofFn_succ', List.concat_eq_append]
      have hof_prev : List.ofFn (fun i : Fin (ℓ + 1) => p i.castSucc) =
          List.ofFn (fun i : Fin ℓ => p i.castSucc.castSucc) ++ [p (Fin.last ℓ).castSucc] := by
        rw [List.ofFn_succ', List.concat_eq_append]
      rw [hof, hof_prev, List.append_assoc, List.singleton_append, hlistPref_append, ← hof_prev]
      simp only [Fin.castSucc_zero, mul_assoc]
      rfl
  have hprefW_close : ∀ (ℓ : ℕ) (p : Fin (ℓ + 1) → Fin t × Fin (2 * t)),
      prefW ℓ p * (-msvEdge A (p (Fin.last ℓ)).2 (evenVert (p (Fin.last ℓ)).1)) =
        (if (p 0).2 = evenVert (p 0).1 then 1 else 0) * stateListWeight A (List.ofFn p) := by
    intro ℓ p
    rw [hprefW_eq ℓ p, mul_assoc]
    congr 1
    have hof : List.ofFn p = List.ofFn (fun i : Fin ℓ => p i.castSucc) ++ [p (Fin.last ℓ)] := by
      rw [List.ofFn_succ', List.concat_eq_append]
    rw [hof, hsw_eq_pref]
  -- Evaluate the sink vertex `P.eval = P.val ⟨2 * t ^ 3 + 1, _⟩`!
  have heval_sum : P.eval =
      ∑ p : Fin t → Fin t × Fin (2 * t),
        (if (p 0).2 = evenVert (p 0).1 then 1 else 0) * stateListWeight A (List.ofFn p) := by
    change P.val ⟨2 * t ^ 3 + 1, by omega⟩ = _
    rw [LayeredABP.val_eq]
    have hne0 : (2 * t ^ 3 + 1 : ℕ) ≠ 0 := by omega
    simp only [hne0, ↓reduceIte, zero_add]
    let St : Finset (Fin (2 * t ^ 3 + 2)) :=
      Finset.univ.image fun q : Fin t × Fin (2 * t) => pfaffVert ⟨t - 1, by omega⟩ q.1 q.2
    have hsub : ∑ j : Fin (2 * t ^ 3 + 2),
          (if j.1 < 2 * t ^ 3 + 1 then P.val j * P.adj j ⟨2 * t ^ 3 + 1, by omega⟩ else 0) =
        ∑ j ∈ St,
          (if j.1 < 2 * t ^ 3 + 1 then P.val j * P.adj j ⟨2 * t ^ 3 + 1, by omega⟩ else 0) := by
      symm
      refine Finset.sum_subset (Finset.subset_univ St) fun j _ hj => ?_
      split_ifs with hlt
      · have hadj0 : P.adj j ⟨2 * t ^ 3 + 1, by omega⟩ = 0 := by
          by_cases hj0 : j.1 = 0
          · simp [P, pfaffianLayeredABP, hj0, decodePfaffVert]
          · simp only [P, pfaffianLayeredABP, Matrix.of_apply, hj0, ↓reduceIte]
            cases hdj : decodePfaffVert ht j with
            | none => rfl
            | some q =>
              rcases q with ⟨ℓ', h', u'⟩
              by_cases hlast : ℓ'.1 + 1 = t
              · exfalso
                have hℓeq : ℓ' = ⟨t - 1, by omega⟩ := Fin.ext (show ℓ'.1 = t - 1 by omega)
                have hj_eq : j = pfaffVert ⟨t - 1, by omega⟩ h' u' := by
                  rw [← hℓeq]; exact pfaffVert_of_decode ht hdj
                exact hj (Finset.mem_image.2 ⟨(h', u'), Finset.mem_univ _, hj_eq.symm⟩)
              · have hne : ℓ'.1 ≠ t - 1 := by omega
                simp [hne]
        rw [hadj0, mul_zero]
      · rfl
    rw [hsub, Finset.sum_image]
    · have hterm : ∀ q : Fin t × Fin (2 * t),
          (if (pfaffVert ⟨t - 1, by omega⟩ q.1 q.2).1 < 2 * t ^ 3 + 1 then
            P.val (pfaffVert ⟨t - 1, by omega⟩ q.1 q.2) *
              P.adj (pfaffVert ⟨t - 1, by omega⟩ q.1 q.2) ⟨2 * t ^ 3 + 1, by omega⟩
           else 0) =
          P.val (pfaffVert ⟨t - 1, by omega⟩ q.1 q.2) * (-msvEdge A q.2 (evenVert q.1)) := by
        intro q
        have hlt : (pfaffVert ⟨t - 1, by omega⟩ q.1 q.2).1 < 2 * t ^ 3 + 1 := by
          simp only [pfaffVert]
          have : q.1.1 + 1 ≤ t := q.1.2
          have : q.2.1 < 2 * t := q.2.2
          have : t - 1 + 1 = t := by omega
          nlinarith
        have hj0 : (pfaffVert ⟨t - 1, by omega⟩ q.1 q.2).1 ≠ 0 := by simp [pfaffVert]
        have hadj : P.adj (pfaffVert ⟨t - 1, by omega⟩ q.1 q.2) ⟨2 * t ^ 3 + 1, by omega⟩ =
            -msvEdge A q.2 (evenVert q.1) := by
          simp only [P, pfaffianLayeredABP, Matrix.of_apply, hj0, ↓reduceIte,
            decodePfaffVert_pfaffVert]
          rfl
        simp only [hlt, ↓reduceIte, hadj]
      simp_rw [hterm, hlayer (t - 1) (by omega), Finset.sum_mul]
      trans ∑ x ∈ Finset.univ.sigma (fun q : Fin t × Fin (2 * t) =>
          Finset.univ.filter fun i : Fin (t - 1 + 1) → Fin t × Fin (2 * t) =>
            i (Fin.last (t - 1)) = q),
          prefW (t - 1) x.2 * (-msvEdge A x.1.2 (evenVert x.1.1))
      · symm; rw [Finset.sum_sigma]
      have ht1 : t - 1 + 1 = t := by omega
      refine Finset.sum_nbij'
        (fun x : Σ _ : Fin t × Fin (2 * t), Fin (t - 1 + 1) → Fin t × Fin (2 * t) =>
          fun i : Fin t => x.2 (finCongr ht1.symm i))
        (fun p : Fin t → Fin t × Fin (2 * t) =>
          ⟨p ⟨t - 1, by omega⟩, fun i => p (finCongr ht1 i)⟩)
        ?_ ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro p _
        simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and]
        congr 1
      · intro x hx
        simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hx
        rcases x with ⟨q, p₀⟩
        have hq : p₀ (finCongr ht1.symm ⟨t - 1, by omega⟩) = q := by
          convert hx using 2
          exact Fin.ext rfl
        have hp₀ : (fun i : Fin (t - 1 + 1) => p₀ (finCongr ht1.symm (finCongr ht1 i))) = p₀ := by
          funext i; simp
        exact Sigma.ext hq (by rw [hp₀])
      · intro p _
        funext i; simp
      · intro x hx
        simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hx
        rcases x with ⟨q, p₀⟩
        rw [← hx, hprefW_close (t - 1) p₀]
        have h0 : (p₀ 0) = p₀ (finCongr ht1.symm (0 : Fin t)) := by congr 1
        have hof : List.ofFn p₀ = List.ofFn (fun i : Fin t => p₀ (finCongr ht1.symm i)) := by
          apply List.ext_getElem (by simp [ht1])
          intro i hi₁ hi₂
          simp only [List.getElem_ofFn]
          congr 1
        rw [h0, hof]
    · intro q₁ _ q₂ _ hEq
      have hd := congrArg (decodePfaffVert ht) hEq
      simp only [decodePfaffVert_pfaffVert, Option.some.injEq, Prod.mk.injEq] at hd
      exact Prod.ext hd.2.1 hd.2.2
  -- Filter `Fin t → Fin t × Fin (2 * t)` to valid paths (those matching a valid clow sequence)!
  let GoodPath : (Fin t → Fin t × Fin (2 * t)) → Prop := fun p =>
    (p 0).2 = evenVert (p 0).1 ∧
    (∀ i (hi : i + 1 < t),
      let (h, _) := p ⟨i, by omega⟩
      let (h', u') := p ⟨i + 1, hi⟩
      (h' = h ∧ h < blockOf u') ∨ (h < h' ∧ u' = evenVert h'))
  have hnot_good : ∀ p : Fin t → Fin t × Fin (2 * t), ¬GoodPath p →
      (if (p 0).2 = evenVert (p 0).1 then 1 else 0) * stateListWeight A (List.ofFn p) = 0 := by
    intro p hng
    by_cases h0 : (p 0).2 = evenVert (p 0).1
    · simp only [h0, ↓reduceIte, one_mul]
      have hbad : ∃ i, ∃ hi : i + 1 < t,
          ¬(((p ⟨i + 1, hi⟩).1 = (p ⟨i, by omega⟩).1 ∧
              (p ⟨i, by omega⟩).1 < blockOf (p ⟨i + 1, hi⟩).2) ∨
            ((p ⟨i, by omega⟩).1 < (p ⟨i + 1, hi⟩).1 ∧
              (p ⟨i + 1, hi⟩).2 = evenVert (p ⟨i + 1, hi⟩).1)) := by
        by_contra hall
        push Not at hall
        exact hng ⟨h0, hall⟩
      rcases hbad with ⟨i, hi, hstep0⟩
      -- Show `stateListWeight A L = 0` whenever some adjacent pair has `stepW = 0`!
      have hzero_sw : ∀ (L : List (Fin t × Fin (2 * t))) (k : ℕ) (hk : k + 1 < L.length),
          stepW (L[k]'(by omega)) (L[k + 1]'hk) = 0 → stateListWeight A L = 0 := by
        intro L
        induction L with
        | nil => intro k hk; simp at hk
        | cons x xs ih =>
          cases xs with
          | nil => intro k hk; simp at hk
          | cons y ys =>
            intro k hk hz
            cases k with
            | zero =>
              simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hz
              rw [stateListWeight]
              change stepW x y * stateListWeight A (y :: ys) = 0
              rw [hz, zero_mul]
            | succ k' =>
              rw [stateListWeight, ih k' (by simpa using hk) (by simpa using hz), mul_zero]
      apply hzero_sw (List.ofFn p) i (by simp [hi])
      simp only [List.getElem_ofFn, stepW, msvStepW]
      rcases not_or.1 hstep0 with ⟨h1, h2⟩
      simp only [h1, h2, ↓reduceIte]
    · simp [h0]
  let ValidP : Finset (Fin t → Fin t × Fin (2 * t)) :=
    Finset.univ.filter fun p => GoodPath p ∧ ∀ c ∈ statesToClows (List.ofFn p), NoMateStep c
  have hgood_clow : ∀ p, GoodPath p →
      (∀ c ∈ statesToClows (List.ofFn p), match c with
        | [] => False
        | v₀ :: ws => v₀.1 % 2 = 0 ∧ ∀ v ∈ ws, blockOf v₀ < blockOf v) ∧
      ((statesToClows (List.ofFn p)).map (clowHead ht)).Pairwise (· < ·) ∧
      clowsToStates ht (statesToClows (List.ofFn p)) = List.ofFn p := by
    intro p hp
    have hne : List.ofFn p ≠ [] := by
      intro h0; have := congrArg List.length h0; simp at this; omega
    have hstep : ∀ i (hi : i + 1 < (List.ofFn p).length),
        let (h, _) := (List.ofFn p)[i]'(by omega)
        let (h', u') := (List.ofFn p)[i + 1]'hi
        (h' = h ∧ h < blockOf u') ∨ (h < h' ∧ u' = evenVert h') := by
      intro i hi
      simp only [List.length_ofFn] at hi
      simp only [List.getElem_ofFn]
      exact hp.2 i hi
    refine statesToClows_valid_and_inv ht (List.ofFn p) hne ?_ hstep
    generalize hof : List.ofFn p = L at hne ⊢
    cases L with
    | nil => exact absurd rfl hne
    | cons a rest =>
      rcases a with ⟨h₀, u₀⟩
      dsimp only
      have ha : (h₀, u₀) = p 0 := by
        have := congrArg (fun M => M[0]?) hof
        simp only [List.getElem?_ofFn, ht, ↓reduceDIte, List.getElem?_cons_zero,
          Option.some.injEq] at this
        exact this.symm
      rw [Prod.ext_iff] at ha
      dsimp only at ha
      rw [ha.1, ha.2]
      exact hp.1
  have hsum_valid : P.eval = ∑ p ∈ ValidP, clowSeqWeight A (statesToClows (List.ofFn p)) := by
    rw [heval_sum]
    have hsub : ∑ p : Fin t → Fin t × Fin (2 * t),
          (if (p 0).2 = evenVert (p 0).1 then 1 else 0) * stateListWeight A (List.ofFn p) =
        ∑ p ∈ ValidP,
          (if (p 0).2 = evenVert (p 0).1 then 1 else 0) * stateListWeight A (List.ofFn p) := by
      symm
      refine Finset.sum_subset (Finset.subset_univ ValidP) fun p _ hp => ?_
      simp only [ValidP, Finset.mem_filter, Finset.mem_univ, true_and, not_and] at hp
      by_cases hg : GoodPath p
      · have hnot_nm := hp hg
        push Not at hnot_nm
        rcases hnot_nm with ⟨c, hc, hcnm⟩
        have hgc := hgood_clow p hg
        simp only [hg.1, ↓reduceIte, one_mul]
        rw [← hgc.2.2, stateListWeight_clowsToStates ht A _ hgc.1 hgc.2.1]
        simp only [clowSeqWeight_def]
        apply List.prod_eq_zero
        refine List.mem_map.2 ⟨c, hc, ?_⟩
        cases c with
        | nil => exact False.elim (hgc.1 [] hc)
        | cons v₀ ws =>
          have hA := genericSkewMatrix_isAlternating K (2 * t)
          exact clowWeight_eq_zero_of_not_noMateStep hA v₀ ws hcnm
      · exact hnot_good p hg
    rw [hsub]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hg := (Finset.mem_filter.1 hp).2.1
    have hgc := hgood_clow p hg
    simp only [hg.1, ↓reduceIte, one_mul]
    conv_lhs => rw [← hgc.2.2, stateListWeight_clowsToStates ht A _ hgc.1 hgc.2.1]
  -- Biject `ValidP` with `S := ValidP.image (fun p => statesToClows (List.ofFn p))`,
  -- which is the exact Finset of ALL valid clow sequences of length `t`!
  let S : Finset (List (List (Fin (2 * t)))) :=
    ValidP.image fun p => statesToClows (List.ofFn p)
  have hS_valid : ∀ C, C ∈ S ↔ IsValidClowSeq ht C := by
    intro C
    constructor
    · intro hC
      rcases Finset.mem_image.1 hC with ⟨p, hp, rfl⟩
      rcases (Finset.mem_filter.1 hp).2 with ⟨hg, hnm⟩
      have hgc := hgood_clow p hg
      refine ⟨?_, ?_, hgc.2.1⟩
      · have hlen := clowsToStates_length ht (statesToClows (List.ofFn p))
        rw [hgc.2.2, List.length_ofFn] at hlen; exact hlen.symm
      · intro c hc
        have hc1 := hgc.1 c hc
        cases c with
        | nil => exact False.elim hc1
        | cons v₀ ws => exact ⟨hc1.1, hc1.2, hnm (v₀ :: ws) hc⟩
    · intro hval
      let L := clowsToStates ht C
      have hL_len : L.length = t := by rw [clowsToStates_length, hval.1]
      let p : Fin t → Fin t × Fin (2 * t) := fun i => L[i.1]'(by omega)
      have hof : List.ofFn p = L := by
        apply List.ext_getElem (by simp [hL_len])
        intro i hi₁ hi₂; simp [p]
      have hvalid' : ∀ c ∈ C, match c with
          | [] => False
          | v₀ :: ws => v₀.1 % 2 = 0 ∧ ∀ v ∈ ws, blockOf v₀ < blockOf v := by
        intro c hc
        have := hval.2.1 c hc
        cases c with
        | nil => exact this
        | cons v₀ ws => exact ⟨this.1, this.2.1⟩
      have hstc : statesToClows (List.ofFn p) = C := by
        rw [hof]; exact statesToClows_clowsToStates ht C hvalid' hval.2.2
      -- Verify `GoodPath p`:
      have hgood : GoodPath p := by
        have hC_ne : C ≠ [] := by
          intro h0; subst h0; have hlen := hval.1; simp at hlen; omega
        obtain ⟨c₀, cs, hCeq⟩ := List.exists_cons_of_ne_nil hC_ne
        have hc₀ := hvalid' c₀ (by rw [hCeq]; simp)
        obtain ⟨v₀, ws, rfl⟩ : ∃ v₀ ws, c₀ = v₀ :: ws := by
          cases c₀ with | nil => exact False.elim hc₀ | cons a b => exact ⟨a, b, rfl⟩
        constructor
        · have hp0 : p 0 = (blockOf v₀, v₀) := by
            simp [p, L, hCeq, clowsToStates, clowHead_cons]
          rw [hp0]; exact (evenVert_blockOf_of_even hc₀.1).symm
        · -- Every adjacent pair in `clowsToStates ht C` is a valid MSV transition!
          have hstep_all : ∀ (D : List (List (Fin (2 * t)))),
              (∀ c ∈ D, match c with
                | [] => False
                | w₀ :: ws' => w₀.1 % 2 = 0 ∧ ∀ v ∈ ws', blockOf w₀ < blockOf v) →
              (D.map (clowHead ht)).Pairwise (· < ·) →
              ∀ i (hi : i + 1 < (clowsToStates ht D).length),
                let (h, _) := (clowsToStates ht D)[i]'(by omega)
                let (h', u') := (clowsToStates ht D)[i + 1]'hi
                (h' = h ∧ h < blockOf u') ∨ (h < h' ∧ u' = evenVert h') := by
            intro D
            induction D with
            | nil => intro _ _ i hi; simp [clowsToStates] at hi
            | cons c ds ih =>
              intro hvd hpw i hi
              have hc := hvd c (List.mem_cons_self ..)
              cases c with
              | nil => exact False.elim hc
              | cons w₀ ws' =>
                have hds_v : ∀ d ∈ ds, match d with
                    | [] => False
                    | a :: as => a.1 % 2 = 0 ∧ ∀ v ∈ as, blockOf a < blockOf v :=
                  fun d hd => hvd d (List.mem_cons_of_mem _ hd)
                have hds_pw : (ds.map (clowHead ht)).Pairwise (· < ·) :=
                  (List.pairwise_cons.1 hpw).2
                let seg := (w₀ :: ws').map fun v => (blockOf w₀, v)
                have hseg_fst : ∀ k (hk : k < seg.length), (seg[k]'hk).1 = blockOf w₀ :=
                  fun k hk => by simp only [seg, List.getElem_map]
                have hconv : clowsToStates ht ((w₀ :: ws') :: ds) = seg ++ clowsToStates ht ds := by
                  simp [clowsToStates, clowHead_cons, seg]
                simp only [hconv] at hi ⊢
                by_cases h1 : i + 1 < seg.length
                · have h0 : i < seg.length := by omega
                  rw [List.getElem_append_left h0, List.getElem_append_left h1]
                  left
                  refine ⟨by rw [hseg_fst i h0, hseg_fst (i + 1) h1], ?_⟩
                  rw [hseg_fst i h0]
                  have hmem : (w₀ :: ws')[i + 1]'(by simpa [seg] using h1) ∈ ws' := by
                    simp only [List.getElem_cons_succ]; exact List.getElem_mem _
                  simpa [seg] using hc.2 _ hmem
                · by_cases h2 : i < seg.length
                  · have hi_eq : i + 1 = seg.length := by omega
                    rw [List.getElem_append_left h2, List.getElem_append_right (by omega)]
                    right
                    cases ds with
                    | nil =>
                      simp [clowsToStates] at hi; omega
                    | cons d₀ ds' =>
                      have hd₀ := hds_v d₀ (List.mem_cons_self ..)
                      cases d₀ with
                      | nil => exact False.elim hd₀
                      | cons u₀ us' =>
                        have hlt : blockOf w₀ < blockOf u₀ :=
                          (List.pairwise_cons.1 hpw).1 (blockOf u₀) (by simp [clowHead_cons])
                        have hsub0 : i + 1 - seg.length = 0 := by omega
                        have hnext : (clowsToStates ht ((u₀ :: us') :: ds'))[i + 1 - seg.length]'(by
                            simp only [List.length_append] at hi; omega) = (blockOf u₀, u₀) := by
                          simp only [hsub0, clowsToStates, List.map_cons, List.flatten_cons,
                            clowHead_cons, List.cons_append, List.getElem_cons_zero]
                        rw [hseg_fst i h2, hnext]
                        exact ⟨hlt, (evenVert_blockOf_of_even hd₀.1).symm⟩
                  · have hge1 : seg.length ≤ i := by omega
                    have hge2 : seg.length ≤ i + 1 := by omega
                    rw [List.getElem_append_right hge1, List.getElem_append_right hge2]
                    have hstep := ih hds_v hds_pw (i - seg.length) (by simp at hi; omega)
                    have heq : i + 1 - seg.length = i - seg.length + 1 := by omega
                    simpa [heq] using hstep
          intro i hi
          exact hstep_all C hvalid' hval.2.2 i (by rw [hL_len]; exact hi)
      refine Finset.mem_image.2 ⟨p, Finset.mem_filter.2 ⟨Finset.mem_univ _, hgood, ?_⟩, hstc⟩
      rw [hstc]; intro c hc
      have := hval.2.1 c hc
      cases c with | nil => exact False.elim this | cons _ _ => exact this.2.2
  rw [hsum_valid]
  have hsum_S : ∑ p ∈ ValidP, clowSeqWeight A (statesToClows (List.ofFn p)) =
      ∑ C ∈ S, clowSeqWeight A C := by
    rw [Finset.sum_image]
    intro p₁ hp₁ p₂ hp₂ hEq
    dsimp only at hEq
    have hg₁ := hgood_clow p₁ (Finset.mem_filter.1 hp₁).2.1
    have hg₂ := hgood_clow p₂ (Finset.mem_filter.1 hp₂).2.1
    have hof_eq : List.ofFn p₁ = List.ofFn p₂ := by
      rw [← hg₁.2.2, ← hg₂.2.2, hEq]
    exact List.ofFn_injective hof_eq
  rw [hsum_S]
  rw [← Finset.sum_filter_add_sum_filter_not S IsSimpleClowSeq]
  have hns_zero : ∑ C ∈ S.filter (fun C => ¬IsSimpleClowSeq C), clowSeqWeight A C = 0 := by
    set T := S.filter fun C => ¬IsSimpleClowSeq C
    have hTf : T.filter (fun C => ¬IsSimpleClowSeq C) = T := by
      ext C; simp [T]
    rw [← hTf]
    refine sum_nonSimple_clowSeqWeight_eq_zero ht (genericSkewMatrix_isAlternating K (2 * t)) T
      (fun C hC => (hS_valid C).1 (Finset.mem_filter.1 hC).1) (fun C hC C' hstep => ?_)
    have hC' := (msvStep_spec ht ((hS_valid C).1 (Finset.mem_filter.1 hC).1)
      (Finset.mem_filter.1 hC).2).2 C' hstep
    exact Finset.mem_filter.2 ⟨(hS_valid C').2 hC'.1, hC'.2.1⟩
  have hs_pfaff : ∑ C ∈ S.filter IsSimpleClowSeq, clowSeqWeight A C = pfaffian t A :=
    sum_simple_clowSeqWeight_eq_pfaffian ht (genericSkewMatrix_isAlternating K (2 * t)) S hS_valid
  rw [hs_pfaff, hns_zero, add_zero]

/-- **Mahajan–Subramanya–Vinay (2004, Theorem 12) / Polynomial-Size Layered ABP for the Pfaffian**:
over EVERY commutative ring `K` (including characteristic `2`) and every `t : ℕ`, the `2t × 2t`
generic Pfaffian `pfaffian t (genericSkewMatrix K (2 * t))` is computed by a layered algebraic
branching program (`LayeredABP`) with at most `2 * t ^ 3 + 2` vertices! -/
theorem pfaffian_layeredABP (K : Type*) [CommRing K] (t : ℕ) :
    ∃ (m : ℕ) (P : LayeredABP K (StrictUpper (2 * t)) m),
      m ≤ 2 * t ^ 3 + 2 ∧ P.eval = pfaffian t (genericSkewMatrix K (2 * t)) := by
  by_cases ht : t = 0
  · subst ht
    refine ⟨1, ⟨by omega, 0, fun _ _ => by simp, fun _ _ => by simp,
      fun _ => 0, rfl, fun _ _ h => absurd rfl h⟩, by omega, ?_⟩
    change LayeredABP.val _ ⟨0, by omega⟩ = pfaffian 0 _
    rw [LayeredABP.val_eq]
    simp [pfaffian_zero_size]
  · have hpos : 0 < t := Nat.pos_of_ne_zero ht
    exact ⟨2 * t ^ 3 + 2, pfaffianLayeredABP K t hpos, le_rfl, pfaffianLayeredABP_eval hpos⟩

end LayeredABPConstruction

end Papers.arxiv_2112_00792
