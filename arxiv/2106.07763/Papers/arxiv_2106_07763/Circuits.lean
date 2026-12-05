module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guillaume Boisseau, Paweł Sobociński,
   "String Diagrammatic Electrical Circuit Theory", arXiv:2106.07763,
   https://arxiv.org/abs/2106.07763, DOI: https://doi.org/10.4204/EPTCS.372.13. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.NNReal.Basic
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.FieldTheory.RatFunc.Basic
public import Papers.arxiv_2106_07763.GraphicalAlgebra

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Electrical Circuits (`ECirc`, `EECirc`) and Compositional Semantics

This module formalizes the syntax and compositional semantics of electrical circuits from
Sections 2.1, 3, and 4 of Guillaume Boisseau and Paweł Sobociński,
*String Diagrammatic Electrical Circuit Theory* (`arXiv:2106.07763`, `main.tex:270-681`):

- The coloured prop `EECirc` over wire sorts `{elec, info}` (`\bluebullet`, `\bullet`) with
  syntactic fragment predicates (`IsBasicCircuit`, `IsTextbookCircuit`, `IsSourceFree`,
  `IsResistorOnly`, `IsResistorSource`).
- Compositional strict monoidal translation `EECirc.toGAA` (`\mathcal{I}`) into
  `GAA (RatFunc ℝ)` and affine-relation semantics `EECirc.eval` (`main.tex:290-360`,
  `main.tex:580-681`), using oriented Kirchhoff current conservation `i₁ = i₂ + i₃` at junctions
  and cojunctions.
- Explicit relational characterizations of every generator, generalized impedance box, parallel
  composition, cup, cap, and bending combinator.
-/

namespace Papers.arxiv_2106_07763

public section

universe u

section WireTypes

/-- Wire sorts in the coloured prop `EECirc`: electrical wires (`\bluebullet`) and information
wires (`\bullet`) (`main.tex:580`). -/
inductive WireType : Type
  | elec : WireType
  | info : WireType
  deriving DecidableEq

/-- Number of `GAA` wires representing a single wire sort (`\mathcal{I}(\bluebullet) = 2`,
`\mathcal{I}(\bullet) = 1`; `main.tex:592-593`). -/
@[simp]
abbrev wireArity : WireType → ℕ
  | .elec => 2
  | .info => 1

/-- Action of `\mathcal{I}` on objects of `EECirc` (`List WireType → ℕ`). -/
@[simp]
abbrev semObj : List WireType → ℕ
  | [] => 0
  | w :: ws => wireArity w + semObj ws

theorem semObj_nil : semObj [] = 0 := rfl

theorem semObj_cons (w : WireType) (ws : List WireType) :
    semObj (w :: ws) = wireArity w + semObj ws := rfl

@[simp]
theorem semObj_append (u v : List WireType) : semObj (u ++ v) = semObj u + semObj v := by
  induction u with
  | nil => simp
  | cons w ws ih => simp [ih, Nat.add_assoc]

@[simp]
theorem semObj_replicate_info (n : ℕ) : semObj (List.replicate n .info) = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ]
    change 1 + semObj (List.replicate n .info) = n + 1
    omega

@[simp]
theorem semObj_replicate_elec (n : ℕ) : semObj (List.replicate n .elec) = 2 * n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ]
    change 2 + semObj (List.replicate n .elec) = 2 * (n + 1)
    omega

end WireTypes

section ImpedanceGAA

variable {k : Type u} [Field k]

/-- Translation of a generalized impedance box parameterized by `c : GAA k (m + 1) (n + 1)`
into `GAA k (m + 2) (n + 2)` (`main.tex:372`, `main.tex:595-598`).
On wires `(a, φ₁, i₁) ↦ (b, φ₂, i₂)`, this enforces `i₂ = i₁` and `((a, i₁), (b, φ₂ - φ₁)) ∈ c`. -/
def genImpedanceGAA {m n : ℕ} (c : GAA k (m + 1) (n + 1)) : GAA k (m + 2) (n + 2) :=
  -- Step 1: `(a, φ₁, i₁) ↦ (a, φ₁, i₁, i₂)` via `id (m + 1) ⊕ bcomult`
  let s1 : GAA k (m + 2) (m + 3) :=
    GAA.castHom (by omega) (by omega) (.tensor (.id (m + 1)) .bcomult)
  -- Step 2: `(a, φ₁, i₁, i₂) ↦ (a, i₁, φ₁, i₂)` via `id m ⊕ swap 1 1 ⊕ id 1`
  let s2 : GAA k (m + 3) (m + 3) :=
    GAA.castHom (by omega) (by omega) (.tensor (.tensor (.id m) (.swap 1 1)) (.id 1))
  -- Step 3: `(a, i₁, φ₁, i₂) ↦ (b, Δφ, φ₁, i₂)` via `c ⊕ id 2`
  let s3 : GAA k (m + 3) (n + 3) :=
    GAA.castHom (by omega) (by omega) (.tensor c (.id 2))
  -- Step 4: `(b, Δφ, φ₁, i₂) ↦ (b, Δφ + φ₁, i₂)` via `id n ⊕ wmult ⊕ id 1`
  let s4 : GAA k (n + 3) (n + 2) :=
    GAA.castHom (by omega) (by omega) (.tensor (.tensor (.id n) .wmult) (.id 1))
  .comp s1 (.comp s2 (.comp s3 s4))

omit [Field k] in
theorem isLinear_genImpedanceGAA {m n : ℕ} {c : GAA k (m + 1) (n + 1)} (hc : c.IsLinear) :
    (genImpedanceGAA c).IsLinear := by
  unfold genImpedanceGAA
  exact .comp (GAA.isLinear_castHom _ _ (.tensor (.id _) .bcomult)) <|
    .comp (GAA.isLinear_castHom _ _ (.tensor (.tensor (.id _) (.swap 1 1)) (.id 1))) <|
    .comp (GAA.isLinear_castHom _ _ (.tensor hc (.id 2))) <|
    GAA.isLinear_castHom _ _ (.tensor (.tensor (.id _) .wmult) (.id 1))

/-- Exact relational semantics of `genImpedanceGAA c`:
`((a, φ₁, i₁), (b, φ₂, i₂)) ∈ (genImpedanceGAA c).eval` iff `i₁ = i₂` and
`((a, i₁), (b, φ₂ - φ₁)) ∈ c.eval`. -/
theorem mem_eval_genImpedanceGAA {m n : ℕ} (c : GAA k (m + 1) (n + 1))
    {u : Fin (m + 2) → k} {v : Fin (n + 2) → k} :
    (u, v) ∈ (genImpedanceGAA c).eval ↔
      u (Fin.natAdd m 1) = v (Fin.natAdd n 1) ∧
      (vecAppend (vecLeft (n := 2) u) (vec1 (u (Fin.natAdd m 1))),
        vecAppend (vecLeft (n := 2) v) (vec1 (v (Fin.natAdd n 0) - u (Fin.natAdd m 0)))) ∈
          c.eval := by
  unfold genImpedanceGAA
  simp only [mem_eval_comp, mem_eval_castHom, mem_eval_tensor, mem_eval_id, mem_eval_bcomult,
    mem_eval_swap, mem_eval_wmult]
  constructor
  · rintro ⟨w₁, ⟨h1L, h1R0, h1R1⟩, w₂, ⟨⟨h2L, h2Sa, h2Sb⟩, h2R⟩,
      w₃, ⟨h3L, h3R⟩, ⟨h4L, h4M⟩, h4R⟩
    have hw₁_a : ∀ i : Fin m, w₁ ⟨i.1, by omega⟩ = u ⟨i.1, by omega⟩ := fun i ↦ by
      have hi := congrFun h1L ⟨i.1, by omega⟩
      dsimp only [vecLeft_apply, vecCast_apply] at hi
      exact (vec_congr w₁ (by simp)).trans (hi.symm.trans (vec_congr u (by simp)))
    have hw₁_phi : w₁ ⟨m, by omega⟩ = u (Fin.natAdd m 0) := by
      have hm := congrFun h1L ⟨m, by omega⟩
      dsimp only [vecLeft_apply, vecCast_apply] at hm
      exact (vec_congr w₁ (by simp)).trans (hm.symm.trans (vec_congr u (by simp)))
    have hw₁_i0 : w₁ ⟨m + 1, by omega⟩ = u (Fin.natAdd m 1) := by
      dsimp only [vecRight_apply, vecCast_apply] at h1R0
      exact (vec_congr w₁ (by simp)).trans (h1R0.trans (vec_congr u (by simp)))
    have hw₁_i1 : w₁ ⟨m + 2, by omega⟩ = u (Fin.natAdd m 1) := by
      dsimp only [vecRight_apply, vecCast_apply] at h1R1
      exact (vec_congr w₁ (by simp)).trans (h1R1.trans (vec_congr u (by simp)))
    have hw₂_a : ∀ i : Fin m, w₂ ⟨i.1, by omega⟩ = u ⟨i.1, by omega⟩ := fun i ↦ by
      have hi := congrFun h2L i
      dsimp only [vecLeft_apply, vecCast_apply] at hi
      exact (vec_congr w₂ (by simp)).trans
        (hi.symm.trans ((vec_congr w₁ (by simp)).trans (hw₁_a i)))
    have hw₂_i : w₂ ⟨m, by omega⟩ = u (Fin.natAdd m 1) := by
      have hm := congrFun h2Sb 0
      dsimp only [vecLeft_apply, vecRight_apply, vecCast_apply] at hm
      exact (vec_congr w₂ (by simp)).trans (hm.symm.trans ((vec_congr w₁ (by simp)).trans hw₁_i0))
    have hw₂_phi : w₂ ⟨m + 1, by omega⟩ = u (Fin.natAdd m 0) := by
      have hm := congrFun h2Sa 0
      dsimp only [vecLeft_apply, vecRight_apply, vecCast_apply] at hm
      exact (vec_congr w₂ (by simp)).trans (hm.symm.trans ((vec_congr w₁ (by simp)).trans hw₁_phi))
    have hw₂_i2 : w₂ ⟨m + 2, by omega⟩ = u (Fin.natAdd m 1) := by
      have hm := congrFun h2R 0
      dsimp only [vecRight_apply, vecCast_apply] at hm
      exact (vec_congr w₂ (by simp)).trans (hm.symm.trans ((vec_congr w₁ (by simp)).trans hw₁_i1))
    have hw₃_phi : w₃ ⟨n + 1, by omega⟩ = u (Fin.natAdd m 0) := by
      have hm := congrFun h3R 0
      dsimp only [vecRight_apply, vecCast_apply] at hm
      exact (vec_congr w₃ (by simp)).trans (hm.symm.trans ((vec_congr w₂ (by simp)).trans hw₂_phi))
    have hw₃_i2 : w₃ ⟨n + 2, by omega⟩ = u (Fin.natAdd m 1) := by
      have hm := congrFun h3R 1
      dsimp only [vecRight_apply, vecCast_apply] at hm
      exact (vec_congr w₃ (by simp)).trans (hm.symm.trans ((vec_congr w₂ (by simp)).trans hw₂_i2))
    have hi_eq : u (Fin.natAdd m 1) = v (Fin.natAdd n 1) := by
      have hm := congrFun h4R 0
      dsimp only [vecRight_apply, vecCast_apply] at hm
      exact hw₃_i2.symm.trans ((vec_congr w₃ (by simp)).trans (hm.trans (vec_congr v (by simp))))
    have hdphi : w₃ ⟨n, by omega⟩ = v (Fin.natAdd n 0) - u (Fin.natAdd m 0) := by
      dsimp only [vecLeft_apply, vecRight_apply, vecCast_apply] at h4M
      have hw3_0 : w₃ (Fin.cast (by omega : n + 2 + 1 = n + 3)
          (Fin.castAdd 1 (Fin.natAdd n (0 : Fin 2)))) = w₃ ⟨n, by omega⟩ :=
        vec_congr w₃ (by simp)
      have hw3_1 : w₃ (Fin.cast (by omega : n + 2 + 1 = n + 3)
          (Fin.castAdd 1 (Fin.natAdd n (1 : Fin 2)))) = w₃ ⟨n + 1, by omega⟩ :=
        vec_congr w₃ (by simp)
      have hv0 : v (Fin.natAdd n 0) = w₃ ⟨n, by omega⟩ + w₃ ⟨n + 1, by omega⟩ := by
        calc v (Fin.natAdd n 0)
            = v (Fin.cast (by omega : n + 1 + 1 = n + 2)
                (Fin.castAdd 1 (Fin.natAdd n (0 : Fin 1)))) := vec_congr v (by simp)
          _ = w₃ (Fin.cast (by omega : n + 2 + 1 = n + 3)
                (Fin.castAdd 1 (Fin.natAdd n (0 : Fin 2)))) +
              w₃ (Fin.cast (by omega : n + 2 + 1 = n + 3)
                (Fin.castAdd 1 (Fin.natAdd n (1 : Fin 2)))) := h4M
          _ = w₃ ⟨n, by omega⟩ + w₃ ⟨n + 1, by omega⟩ := by rw [hw3_0, hw3_1]
      rw [hv0, hw₃_phi]
      ring
    refine ⟨hi_eq, ?_⟩
    have hL_eq : vecLeft (n := 2) (vecCast (by omega : m + 3 = m + 1 + 2) w₂) =
        vecAppend (vecLeft (n := 2) u) (vec1 (u (Fin.natAdd m 1))) := by
      ext i
      by_cases hi : i.1 < m
      · rw [vecAppend_apply_lt _ _ _ hi]
        dsimp only [vecLeft_apply, vecCast_apply]
        exact (vec_congr w₂ (by simp)).trans ((hw₂_a ⟨i.1, hi⟩).trans (vec_congr u (by simp)))
      · have hmi : i.1 = m := by omega
        rw [vecAppend_apply_ge _ _ _ (by omega)]
        dsimp only [vecLeft_apply, vecCast_apply, vec1_apply]
        exact (vec_congr w₂ (by simp [hmi])).trans hw₂_i
    have hR_eq : vecLeft (n := 2) (vecCast (by omega : n + 3 = n + 1 + 2) w₃) =
        vecAppend (vecLeft (n := 2) v) (vec1 (v (Fin.natAdd n 0) - u (Fin.natAdd m 0))) := by
      ext j
      by_cases hj : j.1 < n
      · rw [vecAppend_apply_lt _ _ _ hj]
        have hj4 := congrFun h4L ⟨j.1, hj⟩
        dsimp only [vecLeft_apply, vecCast_apply] at hj4 ⊢
        exact (vec_congr w₃ (by simp)).trans (hj4.trans (vec_congr v (by simp)))
      · have hnj : j.1 = n := by omega
        rw [vecAppend_apply_ge _ _ _ (by omega)]
        dsimp only [vecLeft_apply, vecCast_apply, vec1_apply]
        exact (vec_congr w₃ (by simp [hnj])).trans hdphi
    rw [← hL_eq, ← hR_eq]
    exact h3L
  · rintro ⟨hi_eq, hc⟩
    let w₁ : Fin (m + 3) → k :=
      vecAppend (vecLeft (n := 2) u)
        (fun j : Fin 3 ↦ if j.1 = 0 then u (Fin.natAdd m 0) else u (Fin.natAdd m 1))
    let w₂ : Fin (m + 3) → k :=
      vecAppend (vecLeft (n := 2) u)
        (fun j : Fin 3 ↦ if j.1 = 1 then u (Fin.natAdd m 0) else u (Fin.natAdd m 1))
    let w₃ : Fin (n + 3) → k :=
      vecAppend (vecLeft (n := 2) v)
        (fun j : Fin 3 ↦
          if j.1 = 0 then v (Fin.natAdd n 0) - u (Fin.natAdd m 0)
          else if j.1 = 1 then u (Fin.natAdd m 0)
          else u (Fin.natAdd m 1))
    refine ⟨w₁, ⟨?_, ?_, ?_⟩, w₂, ⟨⟨?_, ?_, ?_⟩, ?_⟩, w₃, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
    · ext i
      dsimp only [w₁, vecLeft_apply, vecCast_apply]
      by_cases hi : i.1 < m
      · rw [vecAppend_apply_lt _ _ _ (by simp [hi])]
        exact vec_congr u (by simp)
      · have hmi : i.1 = m := by omega
        rw [vecAppend_apply_ge _ _ _ (by simp [hmi])]
        have h0 : (Fin.cast (by omega : m + 1 + 2 = m + 3) (Fin.castAdd 2 i)).1 - m = 0 := by
          simp [hmi]
        simp only [h0, ↓reduceIte]
        exact vec_congr u (by simp [hmi])
    · dsimp only [w₁, vecRight_apply, vecCast_apply]
      rw [vecAppend_apply_ge _ _ _ (by simp)]
      have hne : (Fin.cast (by omega : m + 1 + 2 = m + 3)
          (Fin.natAdd (m + 1) (0 : Fin 2))).1 - m ≠ 0 := by simp
      simp only [hne, ↓reduceIte]
      exact vec_congr u (by simp)
    · dsimp only [w₁, vecRight_apply, vecCast_apply]
      rw [vecAppend_apply_ge _ _ _ (by simp; omega)]
      have hne : (Fin.cast (by omega : m + 1 + 2 = m + 3)
          (Fin.natAdd (m + 1) (1 : Fin 2))).1 - m ≠ 0 := by
        simp; omega
      simp only [hne, ↓reduceIte]
      exact vec_congr u (by simp)
    · ext i
      dsimp only [w₁, w₂, vecLeft_apply, vecCast_apply]
      rw [vecAppend_apply_lt _ _ _ (by simp), vecAppend_apply_lt _ _ _ (by simp)]
    · ext i; fin_cases i
      dsimp only [w₁, w₂, vecLeft_apply, vecRight_apply, vecCast_apply]
      rw [vecAppend_apply_ge _ _ _ (by simp), vecAppend_apply_ge _ _ _ (by simp)]
      simp
    · ext i; fin_cases i
      dsimp only [w₁, w₂, vecLeft_apply, vecRight_apply, vecCast_apply]
      rw [vecAppend_apply_ge _ _ _ (by simp), vecAppend_apply_ge _ _ _ (by simp)]
      simp
    · ext i; fin_cases i
      dsimp only [w₁, w₂, vecRight_apply, vecCast_apply]
      rw [vecAppend_apply_ge _ _ _ (by simp), vecAppend_apply_ge _ _ _ (by simp)]
      simp
    · have hL_eq : vecLeft (n := 2) (vecCast (by omega : m + 3 = m + 1 + 2) w₂) =
          vecAppend (vecLeft (n := 2) u) (vec1 (u (Fin.natAdd m 1))) := by
        ext i
        dsimp only [w₂, vecLeft_apply, vecCast_apply]
        by_cases hi : i.1 < m
        · rw [vecAppend_apply_lt _ _ _ (by simp [hi]), vecAppend_apply_lt _ _ _ hi]
          rfl
        · have hmi : i.1 = m := by omega
          rw [vecAppend_apply_ge _ _ _ (by simp [hmi]), vecAppend_apply_ge _ _ _ (by omega)]
          simp [hmi]
      have hR_eq : vecLeft (n := 2) (vecCast (by omega : n + 3 = n + 1 + 2) w₃) =
          vecAppend (vecLeft (n := 2) v) (vec1 (v (Fin.natAdd n 0) - u (Fin.natAdd m 0))) := by
        ext j
        dsimp only [w₃, vecLeft_apply, vecCast_apply]
        by_cases hj : j.1 < n
        · rw [vecAppend_apply_lt _ _ _ (by simp [hj]), vecAppend_apply_lt _ _ _ hj]
          rfl
        · have hnj : j.1 = n := by omega
          rw [vecAppend_apply_ge _ _ _ (by simp [hnj]), vecAppend_apply_ge _ _ _ (by omega)]
          simp [hnj]
      rw [hL_eq, hR_eq]
      exact hc
    · ext i; fin_cases i
      · dsimp only [w₂, w₃, vecRight_apply, vecCast_apply]
        rw [vecAppend_apply_ge _ _ _ (by simp), vecAppend_apply_ge _ _ _ (by simp)]
        simp
      · dsimp only [w₂, w₃, vecRight_apply, vecCast_apply]
        rw [vecAppend_apply_ge _ _ _ (by simp; omega), vecAppend_apply_ge _ _ _ (by simp; omega)]
        have hm2 : m + 1 + 1 - m = 2 := by omega
        have hn2 : n + 1 + 1 - n = 2 := by omega
        simp [hm2, hn2]
    · ext j
      dsimp only [w₃, vecLeft_apply, vecCast_apply]
      rw [vecAppend_apply_lt _ _ _ (by simp)]
      exact vec_congr v (by simp)
    · dsimp only [w₃, vecLeft_apply, vecRight_apply, vecCast_apply]
      rw [vecAppend_apply_ge _ _ _ (by simp), vecAppend_apply_ge _ _ _ (by simp)]
      have h0 : (Fin.cast (by omega : n + 2 + 1 = n + 3)
          (Fin.castAdd 1 (Fin.natAdd n (0 : Fin 2)))).1 - n = 0 := by simp
      have h1 : (Fin.cast (by omega : n + 2 + 1 = n + 3)
          (Fin.castAdd 1 (Fin.natAdd n (1 : Fin 2)))).1 - n = 1 := by simp
      simp only [h0, h1, ↓reduceIte, one_ne_zero]
      have hv0 : v (Fin.cast (by omega : n + 1 + 1 = n + 2)
          (Fin.castAdd 1 (Fin.natAdd n (0 : Fin 1)))) = v (Fin.natAdd n 0) :=
        vec_congr v (by simp)
      rw [hv0]
      ring
    · ext i; fin_cases i
      dsimp only [w₃, vecRight_apply, vecCast_apply]
      rw [vecAppend_apply_ge _ _ _ (by simp)]
      have h2 : (Fin.cast (by omega : n + 2 + 1 = n + 3)
          (Fin.natAdd (n + 2) (0 : Fin 1))).1 - n = 2 := by simp
      change (if (Fin.cast (by omega : n + 2 + 1 = n + 3)
            (Fin.natAdd (n + 2) (0 : Fin 1))).1 - n = 0 then _
          else if (Fin.cast (by omega : n + 2 + 1 = n + 3)
            (Fin.natAdd (n + 2) (0 : Fin 1))).1 - n = 1 then _
          else u (Fin.natAdd m 1)) = _
      rw [h2]
      simp only [OfNat.ofNat_ne_zero, ↓reduceIte, Nat.reduceEqDiff, hi_eq]
      exact vec_congr v (by simp)

/-- Specialization of `mem_eval_genImpedanceGAA` to 1-port impedance boxes (`m = n = 0`). -/
theorem mem_eval_impedanceGAA (c : GAA k 1 1) {u v : Fin 2 → k} :
    (u, v) ∈ (genImpedanceGAA (m := 0) (n := 0) c).eval ↔
      u 1 = v 1 ∧ (vec1 (u 1), vec1 (v 0 - u 0)) ∈ c.eval := by
  rw [mem_eval_genImpedanceGAA]
  have hL : vecAppend (vecLeft (m := 0) (n := 2) u)
      (vec1 (u (Fin.natAdd 0 (1 : Fin 2)))) = vec1 (u 1) := by
    ext i; fin_cases i
    rw [vecAppend_apply_ge _ _ _ (by omega)]
    exact vec_congr u (by simp)
  have hR : vecAppend (vecLeft (m := 0) (n := 2) v)
      (vec1 (v (Fin.natAdd 0 (0 : Fin 2)) - u (Fin.natAdd 0 (0 : Fin 2)))) =
      vec1 (v 0 - u 0) := by
    ext i; fin_cases i
    rw [vecAppend_apply_ge _ _ _ (by omega)]
    change v (Fin.natAdd 0 (0 : Fin 2)) - u (Fin.natAdd 0 (0 : Fin 2)) = v 0 - u 0
    have hv0 : v (Fin.natAdd 0 (0 : Fin 2)) = v 0 := vec_congr v (by simp)
    have hu0 : u (Fin.natAdd 0 (0 : Fin 2)) = u 0 := vec_congr u (by simp)
    rw [hv0, hu0]
  rw [hL, hR]
  have hu1 : u (Fin.natAdd 0 (1 : Fin 2)) = u 1 := vec_congr u (by simp)
  have hv1 : v (Fin.natAdd 0 (1 : Fin 2)) = v 1 := vec_congr v (by simp)
  rw [hu1, hv1]

end ImpedanceGAA

section CircuitSyntax

/-- The coloured prop `EECirc` of extended electrical circuits (`main.tex:275-282`,
`main.tex:580-589`). Objects are words over `{WireType.elec, WireType.info}`. -/
inductive EECirc : List WireType → List WireType → Type
  | id (u : List WireType) : EECirc u u
  | comp {u v w : List WireType} : EECirc u v → EECirc v w → EECirc u w
  | tensor {u₁ v₁ u₂ v₂ : List WireType} :
      EECirc u₁ v₁ → EECirc u₂ v₂ → EECirc (u₁ ++ u₂) (v₁ ++ v₂)
  | swap (u v : List WireType) : EECirc (u ++ v) (v ++ u)
  | ofGAA {m n : ℕ} (d : GAA (RatFunc ℝ) m n) :
      EECirc (List.replicate m .info) (List.replicate n .info)
  | resistor (R : NNReal) : EECirc [.elec] [.elec]
  | vsource (V : ℝ) : EECirc [.elec] [.elec]
  | csource (I : ℝ) : EECirc [.elec] [.elec]
  | inductor (L : NNReal) : EECirc [.elec] [.elec]
  | capacitor (C : NNReal) : EECirc [.elec] [.elec]
  | junction : EECirc [.elec] [.elec, .elec]
  | cojunction : EECirc [.elec, .elec] [.elec]
  | circcounit : EECirc [.elec] []
  | circunit : EECirc [] [.elec]
  | voltmeter : EECirc [.elec] [.info, .elec]
  | ampmeter : EECirc [.elec] [.info, .elec]
  | cvsource : EECirc [.info, .elec] [.elec]
  | ccsource : EECirc [.info, .elec] [.elec]
  | genImpedance {m n : ℕ} (c : GAA (RatFunc ℝ) (m + 1) (n + 1)) :
      EECirc (List.replicate m .info ++ [.elec]) (List.replicate n .info ++ [.elec])

/-- Cast the source/target wire lists of an `EECirc` along equalities. -/
def EECirc.castHom {u₁ v₁ u₂ v₂ : List WireType} (hu : u₁ = u₂) (hv : v₁ = v₂)
    (C : EECirc u₁ v₁) : EECirc u₂ v₂ :=
  hu ▸ hv ▸ C

/-- Fragment of basic electrical circuits `ECirc` (`main.tex:276-278`). -/
inductive EECirc.IsBasicCircuit : {u v : List WireType} → EECirc u v → Prop
  | id (u : List WireType) : (∀ w ∈ u, w = .elec) → IsBasicCircuit (.id u)
  | comp {u v w} {C₁ : EECirc u v} {C₂ : EECirc v w} :
      IsBasicCircuit C₁ → IsBasicCircuit C₂ → IsBasicCircuit (.comp C₁ C₂)
  | tensor {u₁ v₁ u₂ v₂} {C₁ : EECirc u₁ v₁} {C₂ : EECirc u₂ v₂} :
      IsBasicCircuit C₁ → IsBasicCircuit C₂ → IsBasicCircuit (.tensor C₁ C₂)
  | swap (u v : List WireType) :
      (∀ w ∈ u, w = .elec) → (∀ w ∈ v, w = .elec) → IsBasicCircuit (.swap u v)
  | resistor (R : NNReal) : IsBasicCircuit (.resistor R)
  | vsource (V : ℝ) : IsBasicCircuit (.vsource V)
  | csource (I : ℝ) : IsBasicCircuit (.csource I)
  | inductor (L : NNReal) : IsBasicCircuit (.inductor L)
  | capacitor (C : NNReal) : IsBasicCircuit (.capacitor C)
  | junction : IsBasicCircuit .junction
  | cojunction : IsBasicCircuit .cojunction
  | circcounit : IsBasicCircuit .circcounit
  | circunit : IsBasicCircuit .circunit

/-- Fragment built using ONLY basic circuit elements (`eq:circpropsig`), meters, and controlled
sources — no raw `GAA` generators and no impedance boxes (`thm:expressivity`, `main.tex:966`). -/
inductive EECirc.IsTextbookCircuit : {u v : List WireType} → EECirc u v → Prop
  | id (u : List WireType) : IsTextbookCircuit (.id u)
  | comp {u v w} {C₁ : EECirc u v} {C₂ : EECirc v w} :
      IsTextbookCircuit C₁ → IsTextbookCircuit C₂ → IsTextbookCircuit (.comp C₁ C₂)
  | tensor {u₁ v₁ u₂ v₂} {C₁ : EECirc u₁ v₁} {C₂ : EECirc u₂ v₂} :
      IsTextbookCircuit C₁ → IsTextbookCircuit C₂ → IsTextbookCircuit (.tensor C₁ C₂)
  | swap (u v : List WireType) : IsTextbookCircuit (.swap u v)
  | resistor (R : NNReal) : IsTextbookCircuit (.resistor R)
  | vsource (V : ℝ) : IsTextbookCircuit (.vsource V)
  | csource (I : ℝ) : IsTextbookCircuit (.csource I)
  | inductor (L : NNReal) : IsTextbookCircuit (.inductor L)
  | capacitor (C : NNReal) : IsTextbookCircuit (.capacitor C)
  | junction : IsTextbookCircuit .junction
  | cojunction : IsTextbookCircuit .cojunction
  | circcounit : IsTextbookCircuit .circcounit
  | circunit : IsTextbookCircuit .circunit
  | voltmeter : IsTextbookCircuit .voltmeter
  | ampmeter : IsTextbookCircuit .ampmeter
  | cvsource : IsTextbookCircuit .cvsource
  | ccsource : IsTextbookCircuit .ccsource

theorem EECirc.isTextbookCircuit_castHom {u₁ v₁ u₂ v₂ : List WireType}
    (hu : u₁ = u₂) (hv : v₁ = v₂) {C : EECirc u₁ v₁} (hC : C.IsTextbookCircuit) :
    (C.castHom hu hv).IsTextbookCircuit := by
  subst hu; subst hv; exact hC

/-- Fragment of circuits containing NO independent sources (every `GAA` sub-diagram is linear;
`thm:superposition`, `main.tex:806`). -/
inductive EECirc.IsSourceFree : {u v : List WireType} → EECirc u v → Prop
  | id (u : List WireType) : IsSourceFree (.id u)
  | comp {u v w} {C₁ : EECirc u v} {C₂ : EECirc v w} :
      IsSourceFree C₁ → IsSourceFree C₂ → IsSourceFree (.comp C₁ C₂)
  | tensor {u₁ v₁ u₂ v₂} {C₁ : EECirc u₁ v₁} {C₂ : EECirc u₂ v₂} :
      IsSourceFree C₁ → IsSourceFree C₂ → IsSourceFree (.tensor C₁ C₂)
  | swap (u v : List WireType) : IsSourceFree (.swap u v)
  | ofGAA {m n : ℕ} {d : GAA (RatFunc ℝ) m n} : d.IsLinear → IsSourceFree (.ofGAA d)
  | resistor (R : NNReal) : IsSourceFree (.resistor R)
  | inductor (L : NNReal) : IsSourceFree (.inductor L)
  | capacitor (C : NNReal) : IsSourceFree (.capacitor C)
  | junction : IsSourceFree .junction
  | cojunction : IsSourceFree .cojunction
  | circcounit : IsSourceFree .circcounit
  | circunit : IsSourceFree .circunit
  | voltmeter : IsSourceFree .voltmeter
  | ampmeter : IsSourceFree .ampmeter
  | cvsource : IsSourceFree .cvsource
  | ccsource : IsSourceFree .ccsource
  | genImpedance {m n : ℕ} {c : GAA (RatFunc ℝ) (m + 1) (n + 1)} :
      c.IsLinear → IsSourceFree (.genImpedance c)

/-- Fragment of circuits made ONLY of resistors and electrical wiring (`thm:passive-thevenin`,
`main.tex:1228`). -/
inductive EECirc.IsResistorOnly : {u v : List WireType} → EECirc u v → Prop
  | id (u : List WireType) : (∀ w ∈ u, w = .elec) → IsResistorOnly (.id u)
  | comp {u v w} {C₁ : EECirc u v} {C₂ : EECirc v w} :
      IsResistorOnly C₁ → IsResistorOnly C₂ → IsResistorOnly (.comp C₁ C₂)
  | tensor {u₁ v₁ u₂ v₂} {C₁ : EECirc u₁ v₁} {C₂ : EECirc u₂ v₂} :
      IsResistorOnly C₁ → IsResistorOnly C₂ → IsResistorOnly (.tensor C₁ C₂)
  | swap (u v : List WireType) :
      (∀ w ∈ u, w = .elec) → (∀ w ∈ v, w = .elec) → IsResistorOnly (.swap u v)
  | resistor (R : NNReal) : IsResistorOnly (.resistor R)
  | junction : IsResistorOnly .junction
  | cojunction : IsResistorOnly .cojunction
  | circcounit : IsResistorOnly .circcounit
  | circunit : IsResistorOnly .circunit

/-- Fragment of circuits made ONLY of resistors, independent sources, and electrical wiring
(`thm:theveninFull`, `main.tex:1010`). -/
inductive EECirc.IsResistorSource : {u v : List WireType} → EECirc u v → Prop
  | id (u : List WireType) : (∀ w ∈ u, w = .elec) → IsResistorSource (.id u)
  | comp {u v w} {C₁ : EECirc u v} {C₂ : EECirc v w} :
      IsResistorSource C₁ → IsResistorSource C₂ → IsResistorSource (.comp C₁ C₂)
  | tensor {u₁ v₁ u₂ v₂} {C₁ : EECirc u₁ v₁} {C₂ : EECirc u₂ v₂} :
      IsResistorSource C₁ → IsResistorSource C₂ → IsResistorSource (.tensor C₁ C₂)
  | swap (u v : List WireType) :
      (∀ w ∈ u, w = .elec) → (∀ w ∈ v, w = .elec) → IsResistorSource (.swap u v)
  | resistor (R : NNReal) : IsResistorSource (.resistor R)
  | vsource (V : ℝ) : IsResistorSource (.vsource V)
  | csource (I : ℝ) : IsResistorSource (.csource I)
  | junction : IsResistorSource .junction
  | cojunction : IsResistorSource .cojunction
  | circcounit : IsResistorSource .circcounit
  | circunit : IsResistorSource .circunit

/-- Plain electrical wire (`main.tex:111`). -/
def EECirc.wire : EECirc [.elec] [.elec] := .id [.elec]

/-- Open circuit (`circcounit ; circunit`; `main.tex:112`, `main.tex:1232`). -/
def EECirc.openCircuit : EECirc [.elec] [.elec] := .comp .circcounit .circunit

/-- Standard 1-port impedance box (`m = n = 0`; `main.tex:369-373`). -/
def EECirc.impedanceBox (c : GAA (RatFunc ℝ) 1 1) : EECirc [.elec] [.elec] :=
  .genImpedance (m := 0) (n := 0) c

/-- Electrical cup `0 → 2` (`circunit ; junction`; `main.tex:391`). -/
def EECirc.cup : EECirc [] [.elec, .elec] := .comp .circunit .junction

/-- Electrical cap `2 → 0` (`cojunction ; circcounit`; `main.tex:393`). -/
def EECirc.cap : EECirc [.elec, .elec] [] := .comp .cojunction .circcounit

/-- Reverse (S-bend) a 1-port circuit using `cup` and `cap` (`main.tex:408`, `main.tex:433`). -/
def EECirc.bend (C : EECirc [.elec] [.elec]) : EECirc [.elec] [.elec] :=
  .comp (.tensor .wire .cup)
    (.comp (.tensor .wire (.tensor C .wire)) (.tensor .cap .wire))

/-- Parallel composition `junction ; (C₁ ⊕ C₂) ; cojunction` of two 1-port circuits
(`main.tex:403`). -/
def EECirc.par (C₁ C₂ : EECirc [.elec] [.elec]) : EECirc [.elec] [.elec] :=
  .comp .junction (.comp (.tensor C₁ C₂) .cojunction)

/-- Close a 1-port circuit in a loop with a plain wire (`cup ; (wire ⊕ C) ; cap`). -/
def EECirc.loop (C : EECirc [.elec] [.elec]) : EECirc [] [] :=
  .comp .cup (.comp (.tensor .wire C) .cap)

/-- Close a 1-port circuit with dead-end unit and counit (`circunit ; C ; circcounit`;
`main.tex:413`). -/
def EECirc.closed (C : EECirc [.elec] [.elec]) : EECirc [] [] :=
  .comp .circunit (.comp C .circcounit)

/-- Compositional strict monoidal functor `\mathcal{I} : EECirc → GAA (RatFunc ℝ)`
(`main.tex:290-360`, `main.tex:590-681`). -/
noncomputable def EECirc.toGAA :
    {u v : List WireType} → EECirc u v → GAA (RatFunc ℝ) (semObj u) (semObj v)
  | _, _, .id u => .id (semObj u)
  | _, _, .comp C₁ C₂ => .comp C₁.toGAA C₂.toGAA
  | _, _, .tensor (u₁ := u₁) (v₁ := v₁) (u₂ := u₂) (v₂ := v₂) C₁ C₂ =>
    GAA.castHom (semObj_append u₁ u₂).symm (semObj_append v₁ v₂).symm (.tensor C₁.toGAA C₂.toGAA)
  | _, _, .swap u v =>
    GAA.castHom (semObj_append u v).symm (semObj_append v u).symm (.swap (semObj u) (semObj v))
  | _, _, .ofGAA (m := m) (n := n) d =>
    GAA.castHom (semObj_replicate_info m).symm (semObj_replicate_info n).symm d
  | _, _, .resistor R => genImpedanceGAA (m := 0) (n := 0) (.scalar (RatFunc.C (R : ℝ)))
  | _, _, .vsource V =>
    genImpedanceGAA (m := 0) (n := 0) (.comp .bcounit (.const (RatFunc.C V)))
  | _, _, .csource I =>
    genImpedanceGAA (m := 0) (n := 0) (.comp (GAA.shift1 (-RatFunc.C I)) (.comp .wcounit .bunit))
  | _, _, .inductor L =>
    genImpedanceGAA (m := 0) (n := 0) (.scalar (RatFunc.C (L : ℝ) * RatFunc.X))
  | _, _, .capacitor C =>
    genImpedanceGAA (m := 0) (n := 0) (.coscalar (RatFunc.C (C : ℝ) * RatFunc.X))
  | _, _, .junction =>
    .comp (GAA.castHom (rfl : 1 + 1 = semObj [.elec]) (rfl : 2 + 2 = 2 + 2)
        (.tensor .bcomult .wcomult))
      (GAA.castHom (rfl : 1 + (1 + 1) + 1 = 2 + 2)
        (rfl : 1 + (1 + 1) + 1 = semObj [.elec, .elec])
        (.tensor (.tensor (.id 1) (.swap 1 1)) (.id 1)))
  | _, _, .cojunction =>
    .comp (GAA.castHom (rfl : 1 + (1 + 1) + 1 = semObj [.elec, .elec])
        (rfl : 1 + (1 + 1) + 1 = 2 + 2)
        (.tensor (.tensor (.id 1) (.swap 1 1)) (.id 1)))
      (GAA.castHom (rfl : 2 + 2 = 2 + 2) (rfl : 1 + 1 = semObj [.elec])
        (.tensor .bmult .wmult))
  | _, _, .circcounit =>
    GAA.castHom (rfl : 1 + 1 = semObj [.elec]) (rfl : 0 + 0 = semObj [])
      (.tensor .bcounit .wcounit)
  | _, _, .circunit =>
    GAA.castHom (rfl : 0 + 0 = semObj []) (rfl : 1 + 1 = semObj [.elec])
      (.tensor .bunit .wunit)
  | _, _, .voltmeter =>
    GAA.castHom rfl (rfl : 3 = semObj [.info, .elec])
      (genImpedanceGAA (m := 0) (n := 1) (.comp .wcounit (.comp .bunit .bcomult)))
  | _, _, .ampmeter =>
    GAA.castHom rfl (rfl : 3 = semObj [.info, .elec])
      (genImpedanceGAA (m := 0) (n := 1) (GAA.castHom (by omega) rfl (.tensor (.id 1) .wunit)))
  | _, _, .cvsource =>
    GAA.castHom (rfl : 3 = semObj [.info, .elec]) rfl
      (genImpedanceGAA (m := 1) (n := 0) (GAA.castHom rfl (by omega) (.tensor (.id 1) .bcounit)))
  | _, _, .ccsource =>
    GAA.castHom (rfl : 3 = semObj [.info, .elec]) rfl
      (genImpedanceGAA (m := 1) (n := 0) (.comp (.comp .bmult .bcounit) .bunit))
  | _, _, .genImpedance (m := m) (n := n) c =>
    GAA.castHom (by simp) (by simp) (genImpedanceGAA c)

/-- Affine-relation semantics `[\mathcal{I}(C)]_{\mathbb{R}(x)}` of an `EECirc` diagram. -/
noncomputable def EECirc.eval {u v : List WireType} (C : EECirc u v) :
    AffRel (RatFunc ℝ) (semObj u) (semObj v) :=
  C.toGAA.eval

theorem EECirc.eval_eq_toGAA_eval {u v : List WireType} (C : EECirc u v) :
    C.eval = C.toGAA.eval := by rfl

/-- Semantic equivalence `C₁ ≃ᴵ C₂` of circuits (`main.tex:288`). -/
abbrev SemEq {u v : List WireType} (C₁ C₂ : EECirc u v) : Prop :=
  C₁.eval = C₂.eval

/-- Semantic inclusion `C₁ ≤ᴵ C₂` of circuits (`main.tex:288`). -/
abbrev SemLe {u v : List WireType} (C₁ C₂ : EECirc u v) : Prop :=
  C₁.eval ≤ C₂.eval

theorem semEq_refl {u v : List WireType} (C : EECirc u v) : SemEq C C := by
  rfl

theorem semEq_symm {u v : List WireType} {C₁ C₂ : EECirc u v} (h : SemEq C₁ C₂) :
    SemEq C₂ C₁ := h.symm

theorem semEq_trans {u v : List WireType} {C₁ C₂ C₃ : EECirc u v}
    (h₁ : SemEq C₁ C₂) (h₂ : SemEq C₂ C₃) : SemEq C₁ C₃ := h₁.trans h₂

theorem semEq_comp_congr {u v w : List WireType} {C₁ C₁' : EECirc u v} {C₂ C₂' : EECirc v w}
    (h₁ : SemEq C₁ C₁') (h₂ : SemEq C₂ C₂') : SemEq (.comp C₁ C₂) (.comp C₁' C₂') := by
  ext ⟨x, z⟩
  dsimp only [EECirc.eval, EECirc.toGAA]
  simp only [mem_eval_comp]
  exact exists_congr fun y ↦ by
    change ((x, y) ∈ C₁.eval ∧ (y, z) ∈ C₂.eval) ↔ ((x, y) ∈ C₁'.eval ∧ (y, z) ∈ C₂'.eval)
    rw [h₁, h₂]

theorem semEq_tensor_congr {u₁ v₁ u₂ v₂ : List WireType}
    {C₁ C₁' : EECirc u₁ v₁} {C₂ C₂' : EECirc u₂ v₂}
    (h₁ : SemEq C₁ C₁') (h₂ : SemEq C₂ C₂') : SemEq (.tensor C₁ C₂) (.tensor C₁' C₂') := by
  ext ⟨x, y⟩
  dsimp only [EECirc.eval, EECirc.toGAA]
  simp only [mem_eval_castHom, mem_eval_tensor]
  change ((vecLeft _, vecLeft _) ∈ C₁.eval ∧ (vecRight _, vecRight _) ∈ C₂.eval) ↔
    ((vecLeft _, vecLeft _) ∈ C₁'.eval ∧ (vecRight _, vecRight _) ∈ C₂'.eval)
  rw [h₁, h₂]

theorem semEq_par_congr {C₁ C₁' C₂ C₂' : EECirc [.elec] [.elec]}
    (h₁ : SemEq C₁ C₁') (h₂ : SemEq C₂ C₂') : SemEq (.par C₁ C₂) (.par C₁' C₂') :=
  semEq_comp_congr (semEq_refl _)
    (semEq_comp_congr (semEq_tensor_congr h₁ h₂) (semEq_refl _))

theorem EECirc.isLinear_toGAA_of_isSourceFree {u v : List WireType} {C : EECirc u v}
    (h : C.IsSourceFree) : C.toGAA.IsLinear := by
  induction h with
  | id u => exact .id _
  | comp _ _ ih₁ ih₂ => exact .comp ih₁ ih₂
  | tensor _ _ ih₁ ih₂ => exact GAA.isLinear_castHom _ _ (.tensor ih₁ ih₂)
  | swap u v => exact GAA.isLinear_castHom _ _ (.swap _ _)
  | ofGAA hd => exact GAA.isLinear_castHom _ _ hd
  | resistor R => exact isLinear_genImpedanceGAA (.scalar _)
  | inductor L => exact isLinear_genImpedanceGAA (.scalar _)
  | capacitor C => exact isLinear_genImpedanceGAA (.coscalar _)
  | junction =>
    exact .comp (GAA.isLinear_castHom _ _ (.tensor .bcomult .wcomult))
      (GAA.isLinear_castHom _ _ (.tensor (.tensor (.id 1) (.swap 1 1)) (.id 1)))
  | cojunction =>
    exact .comp (GAA.isLinear_castHom _ _ (.tensor (.tensor (.id 1) (.swap 1 1)) (.id 1)))
      (GAA.isLinear_castHom _ _ (.tensor .bmult .wmult))
  | circcounit => exact GAA.isLinear_castHom _ _ (.tensor .bcounit .wcounit)
  | circunit => exact GAA.isLinear_castHom _ _ (.tensor .bunit .wunit)
  | voltmeter =>
    exact GAA.isLinear_castHom _ _
      (isLinear_genImpedanceGAA (.comp .wcounit (.comp .bunit .bcomult)))
  | ampmeter =>
    exact GAA.isLinear_castHom _ _
      (isLinear_genImpedanceGAA (GAA.isLinear_castHom _ _ (.tensor (.id 1) .wunit)))
  | cvsource =>
    exact GAA.isLinear_castHom _ _
      (isLinear_genImpedanceGAA (GAA.isLinear_castHom _ _ (.tensor (.id 1) .bcounit)))
  | ccsource =>
    exact GAA.isLinear_castHom _ _
      (isLinear_genImpedanceGAA (.comp (.comp .bmult .bcounit) .bunit))
  | genImpedance hc =>
    exact GAA.isLinear_castHom _ _ (isLinear_genImpedanceGAA hc)

theorem EECirc.exists_linRel_of_isSourceFree {u v : List WireType} {C : EECirc u v}
    (h : C.IsSourceFree) : ∃ L : LinRel (RatFunc ℝ) (semObj u) (semObj v), C.eval = L.toAffRel :=
  GAA.exists_linRel_of_isLinear (EECirc.isLinear_toGAA_of_isSourceFree h)

end CircuitSyntax

section GeneratorSemantics

theorem EECirc.eval_id (u : List WireType) :
    (EECirc.id u).eval = AffRel.id (semObj u) := by
  ext ⟨x, y⟩
  dsimp only [EECirc.eval, EECirc.toGAA]
  exact mem_eval_id.trans AffRel.mem_id_iff.symm

theorem EECirc.eval_comp {u v w : List WireType} (C₁ : EECirc u v) (C₂ : EECirc v w) :
    (EECirc.comp C₁ C₂).eval = AffRel.comp C₁.eval C₂.eval := by
  ext ⟨x, y⟩
  dsimp only [EECirc.eval, EECirc.toGAA]
  exact mem_eval_comp.trans AffRel.mem_comp_iff.symm

theorem mem_eval_circ_id {u : List WireType} {x y : Fin (semObj u) → RatFunc ℝ} :
    (x, y) ∈ (EECirc.id u).eval ↔ x = y := by
  dsimp only [EECirc.eval, EECirc.toGAA]
  exact mem_eval_id

theorem mem_eval_circ_comp {u v w : List WireType} {C₁ : EECirc u v} {C₂ : EECirc v w}
    {x : Fin (semObj u) → RatFunc ℝ} {z : Fin (semObj w) → RatFunc ℝ} :
    (x, z) ∈ (EECirc.comp C₁ C₂).eval ↔ ∃ y, (x, y) ∈ C₁.eval ∧ (y, z) ∈ C₂.eval := by
  dsimp only [EECirc.eval, EECirc.toGAA]
  exact mem_eval_comp

theorem mem_eval_circ_tensor {u₁ v₁ u₂ v₂ : List WireType}
    {C₁ : EECirc u₁ v₁} {C₂ : EECirc u₂ v₂}
    {x : Fin (semObj (u₁ ++ u₂)) → RatFunc ℝ} {y : Fin (semObj (v₁ ++ v₂)) → RatFunc ℝ} :
    (x, y) ∈ (EECirc.tensor C₁ C₂).eval ↔
      (vecLeft (vecCast (semObj_append u₁ u₂) x), vecLeft (vecCast (semObj_append v₁ v₂) y)) ∈
          C₁.eval ∧
      (vecRight (vecCast (semObj_append u₁ u₂) x), vecRight (vecCast (semObj_append v₁ v₂) y)) ∈
          C₂.eval := by
  dsimp only [EECirc.eval, EECirc.toGAA]
  rw [mem_eval_castHom, mem_eval_tensor]

theorem mem_eval_circ_swap {u v : List WireType}
    {x : Fin (semObj (u ++ v)) → RatFunc ℝ} {y : Fin (semObj (v ++ u)) → RatFunc ℝ} :
    (x, y) ∈ (EECirc.swap u v).eval ↔
      vecLeft (vecCast (semObj_append u v) x) = vecRight (vecCast (semObj_append v u) y) ∧
      vecRight (vecCast (semObj_append u v) x) = vecLeft (vecCast (semObj_append v u) y) := by
  dsimp only [EECirc.eval, EECirc.toGAA]
  rw [mem_eval_castHom, mem_eval_swap]

theorem mem_eval_circ_castHom {u₁ v₁ u₂ v₂ : List WireType} (hu : u₁ = u₂) (hv : v₁ = v₂)
    (C : EECirc u₁ v₁) {x : Fin (semObj u₂) → RatFunc ℝ} {y : Fin (semObj v₂) → RatFunc ℝ} :
    (x, y) ∈ (C.castHom hu hv).eval ↔
      (vecCast (congrArg semObj hu.symm) x, vecCast (congrArg semObj hv.symm) y) ∈ C.eval := by
  subst hu; subst hv; rfl

theorem mem_eval_ofGAA {m n : ℕ} (d : GAA (RatFunc ℝ) m n)
    {x : Fin (semObj (List.replicate m .info)) → RatFunc ℝ}
    {y : Fin (semObj (List.replicate n .info)) → RatFunc ℝ} :
    (x, y) ∈ (EECirc.ofGAA d).eval ↔
      (vecCast (semObj_replicate_info m) x, vecCast (semObj_replicate_info n) y) ∈ d.eval := by
  dsimp only [EECirc.eval, EECirc.toGAA]
  rw [mem_eval_castHom]

/-- Semantics of a resistor (`main.tex:304-308`): `i₁ = i₂` and `φ₂ - φ₁ = R · i₁`. -/
theorem mem_eval_resistor (R : NNReal) {u v : Fin 2 → RatFunc ℝ} :
    (u, v) ∈ (EECirc.resistor R).eval ↔ u 1 = v 1 ∧ v 0 - u 0 = RatFunc.C (R : ℝ) * u 1 := by
  dsimp only [EECirc.eval, EECirc.toGAA]
  rw [mem_eval_impedanceGAA, mem_eval_scalar]
  rfl

/-- Semantics of an independent voltage source (`main.tex:310-313`):
`i₁ = i₂` and `φ₂ - φ₁ = V`. -/
theorem mem_eval_vsource (V : ℝ) {u v : Fin 2 → RatFunc ℝ} :
    (u, v) ∈ (EECirc.vsource V).eval ↔ u 1 = v 1 ∧ v 0 - u 0 = RatFunc.C V := by
  dsimp only [EECirc.eval, EECirc.toGAA]
  rw [mem_eval_impedanceGAA, mem_eval_comp]
  constructor
  · rintro ⟨hi, w, _, hw⟩
    rw [mem_eval_const] at hw
    exact ⟨hi, hw⟩
  · rintro ⟨hi, hv⟩
    exact ⟨hi, Fin.elim0, mem_eval_bcounit.mpr trivial, mem_eval_const.mpr hv⟩

/-- Semantics of an independent current source (`main.tex:315-318`): `i₁ = i₂` and `i₁ = I`. -/
theorem mem_eval_csource (I : ℝ) {u v : Fin 2 → RatFunc ℝ} :
    (u, v) ∈ (EECirc.csource I).eval ↔ u 1 = v 1 ∧ u 1 = RatFunc.C I := by
  dsimp only [EECirc.eval, EECirc.toGAA]
  rw [mem_eval_impedanceGAA, mem_eval_comp]
  constructor
  · rintro ⟨hi, w, hw1, hw2⟩
    rw [GAA.mem_eval_shift1] at hw1
    rw [mem_eval_comp] at hw2
    rcases hw2 with ⟨z, hz1, _⟩
    rw [mem_eval_wcounit] at hz1
    have h0 : u 1 + -RatFunc.C I = 0 := by simpa [hz1] using hw1.symm
    exact ⟨hi, by linear_combination h0⟩
  · rintro ⟨hi, hI⟩
    refine ⟨hi, vec1 0, ?_, ?_⟩
    · rw [GAA.mem_eval_shift1]; simp [hI]
    · rw [mem_eval_comp]
      exact ⟨Fin.elim0, mem_eval_wcounit.mpr rfl, mem_eval_bunit.mpr trivial⟩

/-- Semantics of an inductor (`main.tex:322-325`): `i₁ = i₂` and `φ₂ - φ₁ = L · x · i₁`. -/
theorem mem_eval_inductor (L : NNReal) {u v : Fin 2 → RatFunc ℝ} :
    (u, v) ∈ (EECirc.inductor L).eval ↔
      u 1 = v 1 ∧ v 0 - u 0 = RatFunc.C (L : ℝ) * RatFunc.X * u 1 := by
  dsimp only [EECirc.eval, EECirc.toGAA]
  rw [mem_eval_impedanceGAA, mem_eval_scalar]
  rfl

/-- Semantics of a capacitor (`main.tex:327-330`): `i₁ = i₂` and `i₁ = C · x · (φ₂ - φ₁)`. -/
theorem mem_eval_capacitor (C : NNReal) {u v : Fin 2 → RatFunc ℝ} :
    (u, v) ∈ (EECirc.capacitor C).eval ↔
      u 1 = v 1 ∧ u 1 = RatFunc.C (C : ℝ) * RatFunc.X * (v 0 - u 0) := by
  dsimp only [EECirc.eval, EECirc.toGAA]
  rw [mem_eval_impedanceGAA, mem_eval_coscalar]
  rfl

/-- Semantics of a junction (`main.tex:333-337`, oriented KCL `i₁ = i₂ + i₃`):
`φ₂ = φ₁`, `φ₃ = φ₁`, and `i₁ = i₂ + i₃`. -/
theorem mem_eval_junction {u : Fin 2 → RatFunc ℝ} {v : Fin 4 → RatFunc ℝ} :
    (u, v) ∈ EECirc.junction.eval ↔ v 0 = u 0 ∧ v 2 = u 0 ∧ u 1 = v 1 + v 3 := by
  dsimp only [EECirc.eval, EECirc.toGAA]
  simp only [mem_eval_comp, mem_eval_tensor, mem_eval_bcomult, mem_eval_wcomult,
    mem_eval_castHom, mem_eval_id, mem_eval_swap]
  constructor
  · rintro ⟨w, ⟨⟨hw0, hw1⟩, hwi⟩, ⟨hL, hSa, hSb⟩, hR⟩
    have h0 : w 0 = v 0 := congrFun hL 0
    have h1 : w 1 = v 2 := congrFun hSa 0
    have h2 : w 2 = v 1 := congrFun hSb 0
    have h3 : w 3 = v 3 := congrFun hR 0
    have hw0' : w 0 = u 0 := hw0
    have hw1' : w 1 = u 0 := hw1
    have hwi' : u 1 = w 2 + w 3 := hwi
    exact ⟨h0.symm.trans hw0', h1.symm.trans hw1', by rw [hwi', h2, h3]⟩
  · rintro ⟨h0, h2, hi⟩
    let w : Fin 4 → RatFunc ℝ := ![u 0, u 0, v 1, v 3]
    refine ⟨w, ⟨⟨rfl, rfl⟩, hi⟩, ⟨?_, ?_, ?_⟩, ?_⟩
    · ext i; fin_cases i; exact h0.symm
    · ext i; fin_cases i; exact h2.symm
    · ext i; fin_cases i; rfl
    · ext i; fin_cases i; rfl

/-- Semantics of a cojunction (`main.tex:339-343`, oriented KCL `i₂ + i₃ = i₁`):
`φ₂ = φ₁`, `φ₃ = φ₁`, and `v 1 = u 1 + u 3`. -/
theorem mem_eval_cojunction {u : Fin 4 → RatFunc ℝ} {v : Fin 2 → RatFunc ℝ} :
    (u, v) ∈ EECirc.cojunction.eval ↔ u 0 = v 0 ∧ u 2 = v 0 ∧ v 1 = u 1 + u 3 := by
  dsimp only [EECirc.eval, EECirc.toGAA]
  simp only [mem_eval_comp, mem_eval_castHom, mem_eval_tensor, mem_eval_id, mem_eval_swap,
    mem_eval_bmult, mem_eval_wmult]
  constructor
  · rintro ⟨w, ⟨⟨hL, hSa, hSb⟩, hR⟩, ⟨hw0, hw1⟩, hwi⟩
    have h0 : u 0 = w 0 := congrFun hL 0
    have h1 : u 1 = w 2 := congrFun hSa 0
    have h2 : u 2 = w 1 := congrFun hSb 0
    have h3 : u 3 = w 3 := congrFun hR 0
    have hw0' : w 0 = v 0 := hw0
    have hw1' : w 1 = v 0 := hw1
    have hwi' : v 1 = w 2 + w 3 := hwi
    exact ⟨h0.trans hw0', h2.trans hw1', by rw [hwi', ← h1, ← h3]⟩
  · rintro ⟨h0, h2, hi⟩
    let w : Fin 4 → RatFunc ℝ := ![v 0, v 0, u 1, u 3]
    refine ⟨w, ⟨⟨?_, ?_, ?_⟩, ?_⟩, ⟨rfl, rfl⟩, hi⟩
    · ext i; fin_cases i; exact h0
    · ext i; fin_cases i; rfl
    · ext i; fin_cases i; exact h2
    · ext i; fin_cases i; rfl

/-- Semantics of `circcounit` (`main.tex:346-350`): `i = 0`. -/
theorem mem_eval_circcounit {u : Fin 2 → RatFunc ℝ} {v : Fin 0 → RatFunc ℝ} :
    (u, v) ∈ EECirc.circcounit.eval ↔ u 1 = 0 := by
  dsimp only [EECirc.eval, EECirc.toGAA]
  rw [mem_eval_castHom, mem_eval_tensor (m₁ := 1) (m₂ := 1) (n₁ := 0) (n₂ := 0)]
  simp [vecRight_apply]

/-- Semantics of `circunit` (`main.tex:352-356`): `i = 0`. -/
theorem mem_eval_circunit {u : Fin 0 → RatFunc ℝ} {v : Fin 2 → RatFunc ℝ} :
    (u, v) ∈ EECirc.circunit.eval ↔ v 1 = 0 := by
  dsimp only [EECirc.eval, EECirc.toGAA]
  rw [mem_eval_castHom, mem_eval_tensor (m₁ := 0) (m₂ := 0) (n₁ := 1) (n₂ := 1)]
  simp [vecRight_apply]

/-- Semantics of a plain wire: `φ₁ = φ₂` and `i₁ = i₂`. -/
theorem mem_eval_wire {u v : Fin 2 → RatFunc ℝ} :
    (u, v) ∈ EECirc.wire.eval ↔ u 0 = v 0 ∧ u 1 = v 1 := by
  dsimp only [EECirc.wire, EECirc.eval, EECirc.toGAA]
  rw [mem_eval_id]
  exact ⟨fun h ↦ ⟨congrFun h 0, congrFun h 1⟩, fun ⟨h0, h1⟩ ↦ by ext i; fin_cases i <;> assumption⟩

/-- Semantics of an open circuit: `i₁ = 0` and `i₂ = 0`. -/
theorem mem_eval_openCircuit {u v : Fin 2 → RatFunc ℝ} :
    (u, v) ∈ EECirc.openCircuit.eval ↔ u 1 = 0 ∧ v 1 = 0 := by
  dsimp only [EECirc.openCircuit, EECirc.eval, EECirc.toGAA]
  rw [mem_eval_comp]
  constructor
  · rintro ⟨w, h1, h2⟩
    exact ⟨mem_eval_circcounit.mp h1, mem_eval_circunit.mp h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨Fin.elim0, mem_eval_circcounit.mpr h1, mem_eval_circunit.mpr h2⟩

/-- Semantics of `cup` (`main.tex:391`): `φ₁ = φ₂` and `i₁ + i₂ = 0`. -/
theorem mem_eval_cup {u : Fin 0 → RatFunc ℝ} {v : Fin 4 → RatFunc ℝ} :
    (u, v) ∈ EECirc.cup.eval ↔ v 0 = v 2 ∧ v 1 + v 3 = 0 := by
  dsimp only [EECirc.cup, EECirc.eval, EECirc.toGAA]
  rw [mem_eval_comp]
  constructor
  · rintro ⟨w, h1, h2⟩
    have h1' := mem_eval_circunit.mp h1
    have h2' := mem_eval_junction.mp h2
    exact ⟨h2'.1.trans h2'.2.1.symm, h2'.2.2.symm.trans h1'⟩
  · rintro ⟨hphi, hi⟩
    exact ⟨vec2 (v 0) 0, mem_eval_circunit.mpr rfl,
      mem_eval_junction.mpr ⟨rfl, hphi.symm, hi.symm⟩⟩

/-- Semantics of `cap` (`main.tex:393`): `φ₁ = φ₂` and `i₁ + i₂ = 0`. -/
theorem mem_eval_cap {u : Fin 4 → RatFunc ℝ} {v : Fin 0 → RatFunc ℝ} :
    (u, v) ∈ EECirc.cap.eval ↔ u 0 = u 2 ∧ u 1 + u 3 = 0 := by
  dsimp only [EECirc.cap, EECirc.eval, EECirc.toGAA]
  rw [mem_eval_comp]
  constructor
  · rintro ⟨w, h1, h2⟩
    have h1' := mem_eval_cojunction.mp h1
    have h2' := mem_eval_circcounit.mp h2
    exact ⟨h1'.1.trans h1'.2.1.symm, h1'.2.2.symm.trans h2'⟩
  · rintro ⟨hphi, hi⟩
    exact ⟨vec2 (u 0) 0, mem_eval_cojunction.mpr ⟨rfl, hphi.symm, hi.symm⟩,
      mem_eval_circcounit.mpr rfl⟩

/-- Semantics of a voltmeter (`main.tex:632`): `i₁ = 0`, `i₂ = 0`, and `v_out = φ₂ - φ₁`. -/
theorem mem_eval_voltmeter {u : Fin 2 → RatFunc ℝ} {v : Fin 3 → RatFunc ℝ} :
    (u, v) ∈ EECirc.voltmeter.eval ↔ u 1 = 0 ∧ v 2 = 0 ∧ v 0 = v 1 - u 0 := by
  dsimp only [EECirc.eval, EECirc.toGAA]
  rw [mem_eval_castHom, mem_eval_genImpedanceGAA]
  simp only [mem_eval_comp]
  constructor
  · rintro ⟨hi, w, h0, z, _, hbc⟩
    rw [mem_eval_wcounit] at h0
    rw [mem_eval_bcomult] at hbc
    have hu1 : u 1 = 0 := by
      rw [vecAppend_apply_ge _ _ _ (by omega)] at h0
      exact h0
    have hv2 : v 2 = 0 := hi.symm.trans hu1
    have hdiff : v 0 = v 1 - u 0 := by
      rcases hbc with ⟨hz0, hz1⟩
      rw [vecAppend_apply_lt _ _ _ (by decide)] at hz0
      rw [vecAppend_apply_ge _ _ _ (by decide)] at hz1
      exact hz0.trans hz1.symm
    exact ⟨hu1, hv2, hdiff⟩
  · rintro ⟨hu1, hv2, hdiff⟩
    refine ⟨hu1.trans hv2.symm, Fin.elim0, ?_, vec1 (v 0), mem_eval_bunit.mpr trivial, ?_⟩
    · rw [mem_eval_wcounit, vecAppend_apply_ge _ _ _ (by omega)]
      exact hu1
    · rw [mem_eval_bcomult, vecAppend_apply_lt _ _ _ (by decide),
        vecAppend_apply_ge _ _ _ (by decide)]
      exact ⟨rfl, hdiff.symm⟩

/-- Semantics of an ammeter (`main.tex:634`): `i₂ = i₁`, `a_out = i₁`, and `φ₂ = φ₁`. -/
theorem mem_eval_ampmeter {u : Fin 2 → RatFunc ℝ} {v : Fin 3 → RatFunc ℝ} :
    (u, v) ∈ EECirc.ampmeter.eval ↔ u 1 = v 2 ∧ v 0 = u 1 ∧ v 1 = u 0 := by
  dsimp only [EECirc.eval, EECirc.toGAA]
  rw [mem_eval_castHom, mem_eval_genImpedanceGAA, mem_eval_castHom]
  rw [mem_eval_tensor (m₁ := 1) (m₂ := 0) (n₁ := 1) (n₂ := 1)]
  simp only [mem_eval_id, mem_eval_wunit]
  constructor
  · rintro ⟨hi, hL, hR⟩
    have h0 : u 1 = v 0 := by
      have h := congrFun hL 0
      dsimp only [vecLeft_apply, vecCast_apply] at h
      rw [vecAppend_apply_ge _ _ _ (by omega), vecAppend_apply_lt _ _ _ (by decide)] at h
      exact h
    have h1 : v 1 - u 0 = 0 := by
      dsimp only [vecRight_apply, vecCast_apply] at hR
      rw [vecAppend_apply_ge _ _ _ (by decide)] at hR
      exact hR
    exact ⟨hi, h0.symm, sub_eq_zero.mp h1⟩
  · rintro ⟨hi, h0, h1⟩
    refine ⟨hi, ?_, ?_⟩
    · ext i; fin_cases i
      dsimp only [vecLeft_apply, vecCast_apply]
      rw [vecAppend_apply_ge _ _ _ (by omega), vecAppend_apply_lt _ _ _ (by decide)]
      exact h0.symm
    · dsimp only [vecRight_apply, vecCast_apply]
      rw [vecAppend_apply_ge _ _ _ (by decide)]
      exact sub_eq_zero.mpr h1

/-- Semantics of a controlled voltage source (`main.tex:665`):
`i₁ = i₂` and `φ₂ - φ₁ = v_in`. -/
theorem mem_eval_cvsource {u : Fin 3 → RatFunc ℝ} {v : Fin 2 → RatFunc ℝ} :
    (u, v) ∈ EECirc.cvsource.eval ↔ u 2 = v 1 ∧ v 0 - u 1 = u 0 := by
  dsimp only [EECirc.eval, EECirc.toGAA]
  rw [mem_eval_castHom, mem_eval_genImpedanceGAA, mem_eval_castHom]
  rw [mem_eval_tensor (m₁ := 1) (m₂ := 1) (n₁ := 1) (n₂ := 0)]
  simp only [mem_eval_id, mem_eval_bcounit, and_true]
  constructor
  · rintro ⟨hi, hL⟩
    have h0 : u 0 = v 0 - u 1 := by
      have h := congrFun hL 0
      dsimp only [vecLeft_apply, vecCast_apply] at h
      rw [vecAppend_apply_lt _ _ _ (by decide), vecAppend_apply_ge _ _ _ (by omega)] at h
      exact h
    exact ⟨hi, h0.symm⟩
  · rintro ⟨hi, h0⟩
    refine ⟨hi, ?_⟩
    ext i; fin_cases i
    dsimp only [vecLeft_apply, vecCast_apply]
    rw [vecAppend_apply_lt _ _ _ (by decide), vecAppend_apply_ge _ _ _ (by omega)]
    exact h0.symm

/-- Semantics of a controlled current source (`main.tex:666`):
`i₁ = i₂` and `i₁ = a_in`. -/
theorem mem_eval_ccsource {u : Fin 3 → RatFunc ℝ} {v : Fin 2 → RatFunc ℝ} :
    (u, v) ∈ EECirc.ccsource.eval ↔ u 2 = v 1 ∧ u 2 = u 0 := by
  dsimp only [EECirc.eval, EECirc.toGAA]
  rw [mem_eval_castHom, mem_eval_genImpedanceGAA]
  simp only [mem_eval_comp]
  constructor
  · rintro ⟨hi, w, ⟨z, hbm, _⟩, _⟩
    rw [mem_eval_bmult] at hbm
    rcases hbm with ⟨hz0, hz1⟩
    rw [vecAppend_apply_lt _ _ _ (by decide)] at hz0
    rw [vecAppend_apply_ge _ _ _ (by decide)] at hz1
    exact ⟨hi, hz1.trans hz0.symm⟩
  · rintro ⟨hi, ha⟩
    refine ⟨hi, Fin.elim0, ⟨vec1 (u 0), ?_, mem_eval_bcounit.mpr trivial⟩,
      mem_eval_bunit.mpr trivial⟩
    rw [mem_eval_bmult, vecAppend_apply_lt _ _ _ (by decide), vecAppend_apply_ge _ _ _ (by decide)]
    exact ⟨rfl, ha⟩

/-- Semantics of a 1-port impedance box (`main.tex:372`):
`i₁ = i₂` and `(i₁, φ₂ - φ₁) ∈ c.eval`. -/
theorem mem_eval_impedanceBox (c : GAA (RatFunc ℝ) 1 1) {u v : Fin 2 → RatFunc ℝ} :
    (u, v) ∈ (EECirc.impedanceBox c).eval ↔
      u 1 = v 1 ∧ (vec1 (u 1), vec1 (v 0 - u 0)) ∈ c.eval := by
  dsimp only [EECirc.impedanceBox, EECirc.eval, EECirc.toGAA]
  rw [mem_eval_castHom, mem_eval_impedanceGAA]
  rfl

/-- Semantics of a generalized impedance box (`main.tex:595-598`). -/
theorem mem_eval_genImpedance {m n : ℕ} (c : GAA (RatFunc ℝ) (m + 1) (n + 1))
    {u : Fin (semObj (List.replicate m .info ++ [.elec])) → RatFunc ℝ}
    {v : Fin (semObj (List.replicate n .info ++ [.elec])) → RatFunc ℝ} :
    (u, v) ∈ (EECirc.genImpedance c).eval ↔
      let u' : Fin (m + 2) → RatFunc ℝ := vecCast (by simp) u
      let v' : Fin (n + 2) → RatFunc ℝ := vecCast (by simp) v
      u' (Fin.natAdd m 1) = v' (Fin.natAdd n 1) ∧
      (vecAppend (vecLeft (n := 2) u') (vec1 (u' (Fin.natAdd m 1))),
        vecAppend (vecLeft (n := 2) v') (vec1 (v' (Fin.natAdd n 0) - u' (Fin.natAdd m 0)))) ∈
          c.eval := by
  dsimp only [EECirc.eval, EECirc.toGAA]
  rw [mem_eval_castHom, mem_eval_genImpedanceGAA]

/-- Semantics of parallel composition of two 1-port circuits. -/
theorem mem_eval_par (C₁ C₂ : EECirc [.elec] [.elec]) {u v : Fin 2 → RatFunc ℝ} :
    (u, v) ∈ (EECirc.par C₁ C₂).eval ↔
      ∃ i₁ i₂ j₁ j₂ : RatFunc ℝ,
        u 1 = i₁ + i₂ ∧ v 1 = j₁ + j₂ ∧
        (vec2 (u 0) i₁, vec2 (v 0) j₁) ∈ C₁.eval ∧
        (vec2 (u 0) i₂, vec2 (v 0) j₂) ∈ C₂.eval := by
  dsimp only [EECirc.par]
  simp only [EECirc.eval_comp, AffRel.mem_comp_iff]
  constructor
  · rintro ⟨w₁, hw₁, w₂, hw₂, hw₃⟩
    let w₁' : Fin 4 → RatFunc ℝ := w₁
    let w₂' : Fin 4 → RatFunc ℝ := w₂
    have hw₁' := (mem_eval_junction (u := u) (v := w₁')).mp hw₁
    have ⟨hC₁, hC₂⟩ := mem_eval_circ_tensor.mp hw₂
    have hw₃' := (mem_eval_cojunction (u := w₂') (v := v)).mp hw₃
    refine ⟨w₁' 1, w₁' 3, w₂' 1, w₂' 3, hw₁'.2.2, hw₃'.2.2, ?_, ?_⟩
    · convert hC₁ using 2
      · ext i; fin_cases i
        · exact hw₁'.1.symm
        · rfl
      · ext i; fin_cases i
        · exact hw₃'.1.symm
        · rfl
    · convert hC₂ using 2
      · ext i; fin_cases i
        · exact hw₁'.2.1.symm
        · rfl
      · ext i; fin_cases i
        · exact hw₃'.2.1.symm
        · rfl
  · rintro ⟨i₁, i₂, j₁, j₂, hu, hv, hC₁, hC₂⟩
    let w₁ : Fin 4 → RatFunc ℝ := ![u 0, i₁, u 0, i₂]
    let w₂ : Fin 4 → RatFunc ℝ := ![v 0, j₁, v 0, j₂]
    refine ⟨w₁, mem_eval_junction.mpr ⟨rfl, rfl, hu⟩, w₂, ?_,
      mem_eval_cojunction.mpr ⟨rfl, rfl, hv⟩⟩
    exact mem_eval_circ_tensor.mpr
      ⟨by convert hC₁ using 2 <;> (ext i; fin_cases i <;> rfl),
        by convert hC₂ using 2 <;> (ext i; fin_cases i <;> rfl)⟩

/-- Semantics of bending (reversing) a 1-port circuit via `cup` and `cap`. -/
theorem mem_eval_bend (C : EECirc [.elec] [.elec]) {u v : Fin 2 → RatFunc ℝ} :
    (u, v) ∈ (EECirc.bend C).eval ↔
      (vec2 (v 0) (-v 1), vec2 (u 0) (-u 1)) ∈ C.eval := by
  dsimp only [EECirc.bend]
  simp only [EECirc.eval_comp, AffRel.mem_comp_iff]
  constructor
  · rintro ⟨w₁, hw₁, w₂, hw₂, hw₃⟩
    let w₁' : Fin 6 → RatFunc ℝ := w₁
    let w₂' : Fin 6 → RatFunc ℝ := w₂
    have ⟨h1L, h1R⟩ := mem_eval_circ_tensor.mp hw₁
    have ⟨h2L, h2R⟩ := mem_eval_circ_tensor.mp hw₂
    have ⟨h3L, h3R⟩ := mem_eval_circ_tensor.mp hw₃
    have h1L' := mem_eval_wire.mp h1L
    have h2L' := mem_eval_wire.mp h2L
    have h3R' := mem_eval_wire.mp h3R
    have h1R' := mem_eval_cup.mp h1R
    have h3L' := mem_eval_cap.mp h3L
    have ⟨hC, h2RR⟩ := mem_eval_circ_tensor.mp h2R
    have h2RR' := mem_eval_wire.mp h2RR
    have hu0 : w₂' 0 = u 0 := h2L'.1.symm.trans h1L'.1.symm
    have hu1 : w₂' 1 = u 1 := h2L'.2.symm.trans h1L'.2.symm
    have hv0 : w₁' 4 = v 0 := h2RR'.1.trans h3R'.1
    have hv1 : w₁' 5 = v 1 := h2RR'.2.trans h3R'.2
    have hphi_in : w₁' 2 = v 0 := h1R'.1.trans hv0
    have hi_in : w₁' 3 = -v 1 := by
      have h : w₁' 3 + w₁' 5 = 0 := h1R'.2
      rw [hv1] at h; linear_combination h
    have hphi_out : w₂' 2 = u 0 := h3L'.1.symm.trans hu0
    have hi_out : w₂' 3 = -u 1 := by
      have h : w₂' 1 + w₂' 3 = 0 := h3L'.2
      rw [hu1] at h; linear_combination h
    convert hC using 2
    · ext i; fin_cases i
      · exact hphi_in.symm
      · exact hi_in.symm
    · ext i; fin_cases i
      · exact hphi_out.symm
      · exact hi_out.symm
  · intro hC
    let w₁ : Fin 6 → RatFunc ℝ := ![u 0, u 1, v 0, -v 1, v 0, v 1]
    let w₂ : Fin 6 → RatFunc ℝ := ![u 0, u 1, u 0, -u 1, v 0, v 1]
    refine ⟨w₁, ?_, w₂, ?_, ?_⟩
    · exact mem_eval_circ_tensor.mpr
        ⟨mem_eval_wire.mpr ⟨rfl, rfl⟩,
          mem_eval_cup.mpr ⟨rfl, by change -v 1 + v 1 = 0; ring⟩⟩
    · refine mem_eval_circ_tensor.mpr ⟨mem_eval_wire.mpr ⟨rfl, rfl⟩,
        mem_eval_circ_tensor.mpr ⟨?_, mem_eval_wire.mpr ⟨rfl, rfl⟩⟩⟩
      convert hC using 2 <;> (ext i; fin_cases i <;> rfl)
    · exact mem_eval_circ_tensor.mpr
        ⟨mem_eval_cap.mpr ⟨rfl, by change u 1 + -u 1 = 0; ring⟩,
          mem_eval_wire.mpr ⟨rfl, rfl⟩⟩

/-- Semantics of closing a 1-port circuit with dead-end `circunit` and `circcounit`. -/
theorem mem_eval_closed (C : EECirc [.elec] [.elec]) {u v : Fin 0 → RatFunc ℝ} :
    (u, v) ∈ (EECirc.closed C).eval ↔
      ∃ φ₁ φ₂ : RatFunc ℝ, (vec2 φ₁ 0, vec2 φ₂ 0) ∈ C.eval := by
  dsimp only [EECirc.closed]
  simp only [EECirc.eval_comp, AffRel.mem_comp_iff]
  constructor
  · rintro ⟨w₁, h1, w₂, h2, h3⟩
    have hw1 : w₁ 1 = 0 := mem_eval_circunit.mp h1
    have hw2 : w₂ 1 = 0 := mem_eval_circcounit.mp h3
    refine ⟨w₁ 0, w₂ 0, ?_⟩
    convert h2 using 2 <;> (ext i; fin_cases i <;> simp [hw1, hw2])
  · rintro ⟨φ₁, φ₂, hC⟩
    exact ⟨vec2 φ₁ 0, mem_eval_circunit.mpr rfl, vec2 φ₂ 0, hC, mem_eval_circcounit.mpr rfl⟩

/-- Semantics of closing a 1-port circuit in a feedback loop (`cup ; (wire ⊕ C) ; cap`). -/
theorem mem_eval_loop (C : EECirc [.elec] [.elec]) {u v : Fin 0 → RatFunc ℝ} :
    (u, v) ∈ (EECirc.loop C).eval ↔
      ∃ φ i : RatFunc ℝ, (vec2 φ i, vec2 φ i) ∈ C.eval := by
  dsimp only [EECirc.loop]
  simp only [EECirc.eval_comp, AffRel.mem_comp_iff]
  constructor
  · rintro ⟨w₁, h1, w₂, h2, h3⟩
    let w₁' : Fin 4 → RatFunc ℝ := w₁
    let w₂' : Fin 4 → RatFunc ℝ := w₂
    have h1' := (mem_eval_cup (u := u) (v := w₁')).mp h1
    have ⟨hW, hC⟩ := mem_eval_circ_tensor.mp h2
    have hW' := mem_eval_wire.mp hW
    have h3' := (mem_eval_cap (u := w₂') (v := v)).mp h3
    have hphi : w₂' 2 = w₁' 2 := by
      have ha : w₁' 0 = w₁' 2 := h1'.1
      have hb : w₁' 0 = w₂' 0 := hW'.1
      have hc : w₂' 0 = w₂' 2 := h3'.1
      exact hc.symm.trans (hb.symm.trans ha)
    have hi : w₂' 3 = w₁' 3 := by
      have ha : w₁' 1 + w₁' 3 = 0 := h1'.2
      have hb : w₁' 1 = w₂' 1 := hW'.2
      have hc : w₂' 1 + w₂' 3 = 0 := h3'.2
      linear_combination hc - ha + hb
    refine ⟨w₁' 2, w₁' 3, ?_⟩
    convert hC using 2
    · ext i; fin_cases i <;> rfl
    · ext i; fin_cases i
      · exact hphi.symm
      · exact hi.symm
  · rintro ⟨φ, i, hC⟩
    let w : Fin 4 → RatFunc ℝ := ![φ, -i, φ, i]
    refine ⟨w, (mem_eval_cup (u := u) (v := w)).mpr ⟨rfl, by simp [w]⟩, w, ?_,
      (mem_eval_cap (u := w) (v := v)).mpr ⟨rfl, by simp [w]⟩⟩
    refine mem_eval_circ_tensor.mpr ⟨mem_eval_wire.mpr ⟨rfl, rfl⟩, ?_⟩
    convert hC using 2 <;> (ext j; fin_cases j <;> rfl)

end GeneratorSemantics

end

end Papers.arxiv_2106_07763
