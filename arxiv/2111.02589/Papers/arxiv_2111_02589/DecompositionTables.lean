module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luogen Xu, Joseph T. Lee, J. K. Freericks,
   "Decomposition of high-rank factorized unitary coupled-cluster operators using ancilla and
   multi-qubit controlled low-rank counterparts", arXiv:2111.02589,
   https://arxiv.org/abs/2111.02589, DOI: https://doi.org/10.1103/PhysRevA.105.012406. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_02589.Decomposition

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# High-Rank UCC Decomposition Tables, Necessity Counterexamples, and Five-Electron Analysis

This module specializes the master `(p, q)`-split decomposition theorem of `Decomposition.lean`
to all five tables of Section III.A–B (`main.tex:381-620`) of `arXiv:2111.02589`, formalizes
both necessity counterexamples of Section III.A (`main.tex:474-531`), and proves the formal
5-electron counterexample and repair recorded in `README.md` (`## Formalization Notes`):

* Tables `\ref{quaddecomp}` (2+2 quadruple + Eqs. `\ref{eq:init}`–`\ref{eq:final}`),
  `\ref{tripledecomp}` (2+1 triple), `\ref{quintdecomp}` (2+3 quintuple), `\ref{24sextdecomp}`
  (2+4 sextuple), and `\ref{33sextdecomp}` (3+3 sextuple).
* Necessity of ancillas (`main.tex:476-493`): naive sequential doubles `ab → wx` followed by
  `cd → yz` fails on `|abcd⟩` (`naive_two_doubles_ne_quadruple`).
* Necessity of controls (`main.tex:495-531`, Tables `\ref{tab:nocontrol}`,
  `\ref{tab:nocontroldecomp}`): omitting the `w, y` controls on Step 3 fails on `|acxz⟩`
  (`uncontrolled_ancilla_ne_quadruple`).
* Formalization note counterexample (`main.tex:384-390, 531`): on the 5-electron state
  `|a w x y z⟩` (particle number `> 4`), `decomposedUccOp` disagrees with `uccFactor` for every
  `θ` with `sin θ ≠ 0` (`quadruple_decomposition_ne_on_five_electron_state`), whereas
  `repairedDecomposedUccOp` (adding 0-controls on `a, b, c, d`) agrees on all ancilla-zero states.

## Main definitions

* `Papers.arxiv_2111_02589.naiveTwoDoublesOp`: the naive 2-double attempt (`main.tex:476`).
* `Papers.arxiv_2111_02589.uncontrolledAncillaOp`: the uncontrolled 2-ancilla scheme
  (Table `\ref{tab:nocontrol}`, `main.tex:496-509`).

## Main results

* `Papers.arxiv_2111_02589.quadruple_decomposition_eq`,
  `Papers.arxiv_2111_02589.quadruple_superposition_eq`,
  `Papers.arxiv_2111_02589.triple_decomposition_eq`,
  `Papers.arxiv_2111_02589.quintuple_decomposition_eq`,
  `Papers.arxiv_2111_02589.sextuple_24_decomposition_eq`,
  `Papers.arxiv_2111_02589.sextuple_33_decomposition_eq`.
* `Papers.arxiv_2111_02589.naive_two_doubles_ne_quadruple`,
  `Papers.arxiv_2111_02589.uncontrolled_ancilla_ne_quadruple`.
* `Papers.arxiv_2111_02589.quadruple_decomposition_ne_on_five_electron_state`,
  `Papers.arxiv_2111_02589.five_electron_counterexample_witness`.
-/

public section

namespace Papers.arxiv_2111_02589

open Matrix Finset Complex Cslib.Quantum

/-! ### Exact 1-to-1 specializations for all 5 tables of Section III.A & III.B -/

/-- **Quadruple (`2 + 2`) UCC decomposition (Table `\ref{quaddecomp}`, Eqs. `\ref{eq:init}`–
`\ref{eq:final}`, `main.tex:381-471`)**:
4 standard doubles at angle `π/2` and 1 doubly-controlled double `C_{wy}(η₁ η₂ → xz)` at angle `θ`
reproduce `exp (θ (A_{abcd}^{wxyz} - h.c.))` exactly on every valid ancilla-zero state (including
the entire 4-electron Fock sector). -/
theorem quadruple_decomposition_eq {N : ℕ} {a b c d w x y z η₁ η₂ : Fin N}
    (hnd : ([a, b, c, d, w, y, x, z, η₁, η₂] : List (Fin N)).Nodup) (θ : ℝ)
    (st : Fin N → Bool) (hη₁ : st η₁ = false) (hη₂ : st η₂ = false)
    (hvalid : (st w = true ∧ st x = true ∧ st y = true ∧ st z = true) →
      (st a = false ∧ st b = false ∧ st c = false ∧ st d = false)) :
    decomposedUccOp [a, b] [c, d] [w] [y] x z η₁ η₂ θ *ᵥ (ket st).ofLp =
      uccFactor θ [w, x, y, z] [a, b, c, d] *ᵥ (ket st).ofLp := by
  refine decomposedUccOp_mulVec_ket_eq (occ1 := [a, b]) (occ2 := [c, d]) (ctrl1 := [w])
    (ctrl2 := [y]) (xOrb := x) (zOrb := z) (η₁ := η₁) (η₂ := η₂)
    hnd (by simp) (by simp) ⟨2, by norm_num⟩ θ st hη₁ hη₂ ?_
  intro hO i hi
  have h1 := hvalid ⟨hO w (by simp), hO x (by simp), hO y (by simp), hO z (by simp)⟩
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with (rfl | rfl) | (rfl | rfl)
  · exact h1.1
  · exact h1.2.1
  · exact h1.2.2.1
  · exact h1.2.2.2

/-- **Triple (`2 + 1`) UCC decomposition (Table `\ref{tripledecomp}`, `main.tex:535-557`)**:
2 standard doubles, 2 singles (all at angle `π/2`), and 1 singly-controlled double
`C_w(η₁ η₂ → xy)` at angle `θ` reproduce `exp (θ (A_{abc}^{wxy} - h.c.))`. -/
theorem triple_decomposition_eq {N : ℕ} {a b c w x y η₁ η₂ : Fin N}
    (hnd : ([a, b, c, w, x, y, η₁, η₂] : List (Fin N)).Nodup) (θ : ℝ)
    (st : Fin N → Bool) (hη₁ : st η₁ = false) (hη₂ : st η₂ = false)
    (hvalid : (st w = true ∧ st x = true ∧ st y = true) →
      (st a = false ∧ st b = false ∧ st c = false)) :
    decomposedUccOp [a, b] [c] [w] [] x y η₁ η₂ θ *ᵥ (ket st).ofLp =
      uccFactor θ [w, x, y] [a, b, c] *ᵥ (ket st).ofLp := by
  refine decomposedUccOp_mulVec_ket_eq (occ1 := [a, b]) (occ2 := [c]) (ctrl1 := [w])
    (ctrl2 := []) (xOrb := x) (zOrb := y) (η₁ := η₁) (η₂ := η₂)
    hnd (by simp) (by simp) ⟨1, by norm_num⟩ θ st hη₁ hη₂ ?_
  intro hO i hi
  have h1 := hvalid ⟨hO w (by simp), hO x (by simp), hO y (by simp)⟩
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with (rfl | rfl) | rfl
  · exact h1.1
  · exact h1.2.1
  · exact h1.2.2

/-- **Quintuple (`2 + 3`) UCC decomposition (Table `\ref{quintdecomp}`, `main.tex:563-580`)**:
2 doubles, 2 triples (at angle `π/2`), and 1 triply-controlled double `C_{vxy}(η₁ η₂ → wz)` at
angle `θ` reproduce `exp (θ (A_{abcde}^{vwxyz} - h.c.))`. -/
theorem quintuple_decomposition_eq {N : ℕ} {a b c d e v w x y z η₁ η₂ : Fin N}
    (hnd : ([a, b, c, d, e, v, x, y, w, z, η₁, η₂] : List (Fin N)).Nodup) (θ : ℝ)
    (st : Fin N → Bool) (hη₁ : st η₁ = false) (hη₂ : st η₂ = false)
    (hvalid : (st v = true ∧ st w = true ∧ st x = true ∧ st y = true ∧ st z = true) →
      (st a = false ∧ st b = false ∧ st c = false ∧ st d = false ∧ st e = false)) :
    decomposedUccOp [a, b] [c, d, e] [v] [x, y] w z η₁ η₂ θ *ᵥ (ket st).ofLp =
      uccFactor θ [v, w, x, y, z] [a, b, c, d, e] *ᵥ (ket st).ofLp := by
  refine decomposedUccOp_mulVec_ket_eq (occ1 := [a, b]) (occ2 := [c, d, e]) (ctrl1 := [v])
    (ctrl2 := [x, y]) (xOrb := w) (zOrb := z) (η₁ := η₁) (η₂ := η₂)
    hnd (by simp) (by simp) ⟨3, by norm_num⟩ θ st hη₁ hη₂ ?_
  intro hO i hi
  have h1 := hvalid ⟨hO v (by simp), hO w (by simp), hO x (by simp), hO y (by simp),
    hO z (by simp)⟩
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with (rfl | rfl) | (rfl | rfl | rfl)
  · exact h1.1
  · exact h1.2.1
  · exact h1.2.2.1
  · exact h1.2.2.2.1
  · exact h1.2.2.2.2

/-- **2-4 Sextuple UCC decomposition (Table `\ref{24sextdecomp}`, `main.tex:583-600`)**:
2 doubles, 2 quadruples (at angle `π/2`), and 1 quadruply-controlled double `C_{uwxy}(η₁ η₂ → vz)`
at angle `θ` reproduce `exp (θ (A_{abcdef}^{uvwxyz} - h.c.))`. -/
theorem sextuple_24_decomposition_eq {N : ℕ} {a b c d e f u v w x y z η₁ η₂ : Fin N}
    (hnd : ([a, b, c, d, e, f, u, w, x, y, v, z, η₁, η₂] : List (Fin N)).Nodup) (θ : ℝ)
    (st : Fin N → Bool) (hη₁ : st η₁ = false) (hη₂ : st η₂ = false)
    (hvalid : (st u = true ∧ st v = true ∧ st w = true ∧ st x = true ∧ st y = true ∧ st z = true) →
      (st a = false ∧ st b = false ∧ st c = false ∧ st d = false ∧ st e = false ∧ st f = false)) :
    decomposedUccOp [a, b] [c, d, e, f] [u] [w, x, y] v z η₁ η₂ θ *ᵥ (ket st).ofLp =
      uccFactor θ [u, v, w, x, y, z] [a, b, c, d, e, f] *ᵥ (ket st).ofLp := by
  refine decomposedUccOp_mulVec_ket_eq (occ1 := [a, b]) (occ2 := [c, d, e, f]) (ctrl1 := [u])
    (ctrl2 := [w, x, y]) (xOrb := v) (zOrb := z) (η₁ := η₁) (η₂ := η₂)
    hnd (by simp) (by simp) ⟨4, by norm_num⟩ θ st hη₁ hη₂ ?_
  intro hO i hi
  have h1 := hvalid ⟨hO u (by simp), hO v (by simp), hO w (by simp), hO x (by simp),
    hO y (by simp), hO z (by simp)⟩
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with (rfl | rfl) | (rfl | rfl | rfl | rfl)
  · exact h1.1
  · exact h1.2.1
  · exact h1.2.2.1
  · exact h1.2.2.2.1
  · exact h1.2.2.2.2.1
  · exact h1.2.2.2.2.2

/-- **3-3 Sextuple UCC decomposition (Table `\ref{33sextdecomp}`, `main.tex:602-619`)**:
4 triples (at angle `π/2`) and 1 quadruply-controlled double `C_{uvxy}(η₁ η₂ → wz)` at angle `θ`
reproduce `exp (θ (A_{abcdef}^{uvwxyz} - h.c.))`. -/
theorem sextuple_33_decomposition_eq {N : ℕ} {a b c d e f u v w x y z η₁ η₂ : Fin N}
    (hnd : ([a, b, c, d, e, f, u, v, x, y, w, z, η₁, η₂] : List (Fin N)).Nodup) (θ : ℝ)
    (st : Fin N → Bool) (hη₁ : st η₁ = false) (hη₂ : st η₂ = false)
    (hvalid : (st u = true ∧ st v = true ∧ st w = true ∧ st x = true ∧ st y = true ∧ st z = true) →
      (st a = false ∧ st b = false ∧ st c = false ∧ st d = false ∧ st e = false ∧ st f = false)) :
    decomposedUccOp [a, b, c] [d, e, f] [u, v] [x, y] w z η₁ η₂ θ *ᵥ (ket st).ofLp =
      uccFactor θ [u, v, w, x, y, z] [a, b, c, d, e, f] *ᵥ (ket st).ofLp := by
  refine decomposedUccOp_mulVec_ket_eq (occ1 := [a, b, c]) (occ2 := [d, e, f]) (ctrl1 := [u, v])
    (ctrl2 := [x, y]) (xOrb := w) (zOrb := z) (η₁ := η₁) (η₂ := η₂)
    hnd (by simp) (by simp) ⟨3, by norm_num⟩ θ st hη₁ hη₂ ?_
  intro hO i hi
  have h1 := hvalid ⟨hO u (by simp), hO v (by simp), hO w (by simp), hO x (by simp),
    hO y (by simp), hO z (by simp)⟩
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with (rfl | rfl | rfl) | (rfl | rfl | rfl)
  · exact h1.1
  · exact h1.2.1
  · exact h1.2.2.1
  · exact h1.2.2.2.1
  · exact h1.2.2.2.2.1
  · exact h1.2.2.2.2.2

/-- **Eqs. (`\ref{eq:init}`)–(`\ref{eq:final}`) Quadruple Superposition (`main.tex:386-449`)**:
On any 4-term superposition `ξ₁ |abcd⟩ + ξ₂ |ab φ₁ φ₂⟩ + ξ₃ |cd φ₃ φ₄⟩ + ξ₄ |wxyz⟩` (where each
computational basis state has at most 4 electrons and empty ancillas), the 5-step quadruple
decomposition reproduces Eq. (`\ref{eq:quad}`) identically. -/
theorem quadruple_superposition_eq {N : ℕ} {a b c d w x y z η₁ η₂ : Fin N}
    (hnd : ([a, b, c, d, w, y, x, z, η₁, η₂] : List (Fin N)).Nodup) (θ : ℝ)
    (ξ₁ ξ₂ ξ₃ ξ₄ : ℂ) (st₁ st₂ st₃ st₄ : Fin N → Bool)
    (hη : st₁ η₁ = false ∧ st₁ η₂ = false ∧ st₂ η₁ = false ∧ st₂ η₂ = false ∧
      st₃ η₁ = false ∧ st₃ η₂ = false ∧ st₄ η₁ = false ∧ st₄ η₂ = false)
    (hc : (Finset.univ.filter fun m : Fin N ↦ st₁ m = true).card ≤ 4 ∧
      (Finset.univ.filter fun m : Fin N ↦ st₂ m = true).card ≤ 4 ∧
      (Finset.univ.filter fun m : Fin N ↦ st₃ m = true).card ≤ 4 ∧
      (Finset.univ.filter fun m : Fin N ↦ st₄ m = true).card ≤ 4) :
    let ψ := ξ₁ • (ket st₁).ofLp + ξ₂ • (ket st₂).ofLp +
      ξ₃ • (ket st₃).ofLp + ξ₄ • (ket st₄).ofLp
    decomposedUccOp [a, b] [c, d] [w] [y] x z η₁ η₂ θ *ᵥ ψ =
      uccFactor θ [w, x, y, z] [a, b, c, d] *ᵥ ψ := by
  intro ψ
  dsimp only [ψ]
  simp only [Matrix.mulVec_add, Matrix.mulVec_smul]
  rw [decomposedUccOp_eq_on_particleSector (occ1 := [a, b]) (occ2 := [c, d]) (ctrl1 := [w])
      (ctrl2 := [y]) hnd rfl rfl θ st₁ hη.1 hη.2.1 hc.1,
    decomposedUccOp_eq_on_particleSector (occ1 := [a, b]) (occ2 := [c, d]) (ctrl1 := [w])
      (ctrl2 := [y]) hnd rfl rfl θ st₂ hη.2.2.1 hη.2.2.2.1 hc.2.1,
    decomposedUccOp_eq_on_particleSector (occ1 := [a, b]) (occ2 := [c, d]) (ctrl1 := [w])
      (ctrl2 := [y]) hnd rfl rfl θ st₃ hη.2.2.2.2.1 hη.2.2.2.2.2.1 hc.2.2.1,
    decomposedUccOp_eq_on_particleSector (occ1 := [a, b]) (occ2 := [c, d]) (ctrl1 := [w])
      (ctrl2 := [y]) hnd rfl rfl θ st₄ hη.2.2.2.2.2.2.1 hη.2.2.2.2.2.2.2 hc.2.2.2]
  rfl

/-! ### Nonzero amplitude lemma for `uccExcitation` -/

/-- When `occs` are all occupied and `virts` are all empty, `uccExcitation virts occs *ᵥ |x⟩` is a
**nonzero** scalar multiple of `|flipBits virts occs x⟩`. -/
theorem uccExcitation_mulVec_ket_exists_ne_zero {N : ℕ} {virts occs : List (Fin N)}
    (hv : virts.Nodup) (ho : occs.Nodup) (hdisj : List.Disjoint virts occs)
    (x : Fin N → Bool) (hoccs : ∀ i ∈ occs, x i = true) (hvirts : ∀ a ∈ virts, x a = false) :
    ∃ c : ℂ, c ≠ 0 ∧ uccExcitation virts occs *ᵥ (ket x).ofLp =
      c • (ket (flipBits virts occs x)).ofLp := by
  obtain ⟨c, hc⟩ := uccExcitation_mulVec_ket_exists_smul virts occs x
  refine ⟨c, ?_, hc⟩
  intro hc0
  rw [hc0, zero_smul] at hc
  have h1 : (uccExcitation virts occs)ᴴ *ᵥ (uccExcitation virts occs *ᵥ (ket x).ofLp) = 0 := by
    rw [hc, Matrix.mulVec_zero]
  rw [Matrix.mulVec_mulVec, uccExcitation_conjTranspose_mul hv ho hdisj,
    ← Matrix.mulVec_mulVec, occProj_mulVec_ket, ite_eq_left_of_eq_true _ _ (eq_true hoccs),
    emptyProj_mulVec_ket, ite_eq_left_of_eq_true _ _ (eq_true hvirts)] at h1
  have h2 := congrFun h1 x
  simp [ket_apply] at h2

/-! ### Section III.A necessity counterexamples (`main.tex:474-531`) -/

private lemma disjoint_pair_of_ne {α : Type*} {a b c d : α}
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    List.Disjoint [a, b] [c, d] := by
  intro m h1 h2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h1 h2
  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> simp_all

private lemma disjoint_quad_of_ne {α : Type*} {a b c d w x y z : α}
    (h1 : List.Disjoint [a, b] [w, x]) (h2 : List.Disjoint [a, b] [y, z])
    (h3 : List.Disjoint [c, d] [w, x]) (h4 : List.Disjoint [c, d] [y, z]) :
    List.Disjoint [a, b, c, d] [w, x, y, z] :=
  List.disjoint_append_left.mpr
    ⟨List.disjoint_append_right.mpr ⟨h1, h2⟩, List.disjoint_append_right.mpr ⟨h3, h4⟩⟩

/-- The naive 2-double attempt (`main.tex:476-493`): `ab → wx` followed by `cd → yz`. -/
noncomputable def naiveTwoDoublesOp {N : ℕ} (a b c d w x y z : Fin N) (θ : ℝ) :
    Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
  uccFactor θ [y, z] [c, d] * uccFactor θ [w, x] [a, b]

/-- **Failure of the naive 2-double attempt (`main.tex:476-493`)**:
For any distinct orbitals `a, b, c, d, w, x, y, z` and any angle `θ` with `sin θ ≠ 0` and
`cos θ ≠ 0`, `naiveTwoDoublesOp` produces a nonzero spurious amplitude on `|wxcd⟩` when applied to
`|abcd⟩`, and hence disagrees with `uccFactor θ [w, x, y, z] [a, b, c, d]`. -/
theorem naive_two_doubles_ne_quadruple {N : ℕ} {a b c d w x y z : Fin N}
    (hnd : ([a, b, c, d, w, x, y, z] : List (Fin N)).Nodup) (θ : ℝ)
    (hsin : Real.sin θ ≠ 0) (hcos : Real.cos θ ≠ 0)
    (st : Fin N → Bool)
    (hocc : st a = true ∧ st b = true ∧ st c = true ∧ st d = true)
    (hvac : st w = false ∧ st x = false ∧ st y = false ∧ st z = false) :
    naiveTwoDoublesOp a b c d w x y z θ *ᵥ (ket st).ofLp ≠
      uccFactor θ [w, x, y, z] [a, b, c, d] *ᵥ (ket st).ofLp := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  obtain ⟨⟨hab, hac, had, haw, hax, hay, haz⟩, ⟨hbc, hbd, hbw, hbx, hby, hbz⟩,
    ⟨hcd, hcw, hcx, hcy, hcz⟩, ⟨hdw, hdx, hdy, hdz⟩, ⟨hwx, hwy, hwz⟩, ⟨hxy, hxz⟩, hyz, _⟩ := hnd
  have hnd_ab : ([a, b] : List (Fin N)).Nodup := by simp [hab]
  have hnd_cd : ([c, d] : List (Fin N)).Nodup := by simp [hcd]
  have hnd_wx : ([w, x] : List (Fin N)).Nodup := by simp [hwx]
  have hnd_yz : ([y, z] : List (Fin N)).Nodup := by simp [hyz]
  have hnd_abcd : ([a, b, c, d] : List (Fin N)).Nodup := by simp [hab, hac, had, hbc, hbd, hcd]
  have hnd_wxyz : ([w, x, y, z] : List (Fin N)).Nodup := by simp [hwx, hwy, hwz, hxy, hxz, hyz]
  have hd_wx_ab : List.Disjoint [w, x] [a, b] :=
    (disjoint_pair_of_ne haw hax hbw hbx).symm
  have hd_yz_cd : List.Disjoint [y, z] [c, d] :=
    (disjoint_pair_of_ne hcy hcz hdy hdz).symm
  have hd_wxyz_abcd : List.Disjoint [w, x, y, z] [a, b, c, d] :=
    (disjoint_quad_of_ne hd_wx_ab.symm (disjoint_pair_of_ne hay haz hby hbz)
      (disjoint_pair_of_ne hcw hcx hdw hdx) hd_yz_cd.symm).symm
  -- Compute LHS: Step 1 excites `|st⟩`, Step 2 excites both `|st⟩` and `|st_wxcd⟩`.
  let st1 := flipBits [w, x] [a, b] st
  obtain ⟨c1, hc1_ne, hc1⟩ := uccExcitation_mulVec_ket_exists_ne_zero hnd_wx hnd_ab hd_wx_ab st
    (by intro m hm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl <;> [exact hocc.1; exact hocc.2.1])
    (by intro m hm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl <;> [exact hvac.1; exact hvac.2.1])
  obtain ⟨c2, hc2⟩ := uccExcitation_mulVec_ket_exists_smul [y, z] [c, d] st
  obtain ⟨c3, hc3⟩ := uccExcitation_mulVec_ket_exists_smul [y, z] [c, d] st1
  obtain ⟨c4, hc4⟩ := uccExcitation_mulVec_ket_exists_smul [w, x, y, z] [a, b, c, d] st
  have hstep1 : uccFactor θ [w, x] [a, b] *ᵥ (ket st).ofLp =
      (Real.cos θ : ℂ) • (ket st).ofLp + (Real.sin θ : ℂ) • (c1 • (ket st1).ofLp) := by
    rw [uccFactor_mulVec_ket_excite hnd_wx hnd_ab hd_wx_ab (Or.inl (by simp)) θ st
      (by intro m hm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with rfl | rfl <;> [exact hocc.1; exact hocc.2.1])
      (by intro m hm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with rfl | rfl <;> [exact hvac.1; exact hvac.2.1]), hc1]
  have hst1_cd : ∀ i ∈ ([c, d] : List (Fin N)), st1 i = true := by
    intro m hm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    dsimp only [st1]
    rcases hm with rfl | rfl
    · rw [flipBits_of_not_mem (by simp [hcw, hcx]) (by simp [Ne.symm hac, Ne.symm hbc])]
      exact hocc.2.2.1
    · rw [flipBits_of_not_mem (by simp [hdw, hdx]) (by simp [Ne.symm had, Ne.symm hbd])]
      exact hocc.2.2.2
  have hst1_yz : ∀ m ∈ ([y, z] : List (Fin N)), st1 m = false := by
    intro m hm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    dsimp only [st1]
    rcases hm with rfl | rfl
    · rw [flipBits_of_not_mem (by simp [Ne.symm hwy, Ne.symm hxy])
        (by simp [Ne.symm hay, Ne.symm hby])]
      exact hvac.2.2.1
    · rw [flipBits_of_not_mem (by simp [Ne.symm hwz, Ne.symm hxz])
        (by simp [Ne.symm haz, Ne.symm hbz])]
      exact hvac.2.2.2
  have hLHS : naiveTwoDoublesOp a b c d w x y z θ *ᵥ (ket st).ofLp =
      (Real.cos θ : ℂ) • ((Real.cos θ : ℂ) • (ket st).ofLp +
        (Real.sin θ : ℂ) • (c2 • (ket (flipBits [y, z] [c, d] st)).ofLp)) +
      (Real.sin θ : ℂ) • (c1 • ((Real.cos θ : ℂ) • (ket st1).ofLp +
        (Real.sin θ : ℂ) • (c3 • (ket (flipBits [y, z] [c, d] st1)).ofLp))) := by
    rw [naiveTwoDoublesOp, ← Matrix.mulVec_mulVec, hstep1, Matrix.mulVec_add, Matrix.mulVec_smul,
      Matrix.mulVec_smul, Matrix.mulVec_smul,
      uccFactor_mulVec_ket_excite hnd_yz hnd_cd hd_yz_cd (Or.inl (by simp)) θ st
        (by intro m hm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
            rcases hm with rfl | rfl <;> [exact hocc.2.2.1; exact hocc.2.2.2])
        (by intro m hm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
            rcases hm with rfl | rfl <;> [exact hvac.2.2.1; exact hvac.2.2.2]),
      uccFactor_mulVec_ket_excite hnd_yz hnd_cd hd_yz_cd (Or.inl (by simp)) θ st1 hst1_cd hst1_yz,
      hc2, hc3]
  have hRHS : uccFactor θ [w, x, y, z] [a, b, c, d] *ᵥ (ket st).ofLp =
      (Real.cos θ : ℂ) • (ket st).ofLp +
        (Real.sin θ : ℂ) • (c4 • (ket (flipBits [w, x, y, z] [a, b, c, d] st)).ofLp) := by
    rw [uccFactor_mulVec_ket_excite hnd_wxyz hnd_abcd hd_wxyz_abcd (Or.inl (by simp)) θ st
      (by intro m hm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with rfl | rfl | rfl | rfl <;> [exact hocc.1; exact hocc.2.1;
            exact hocc.2.2.1; exact hocc.2.2.2])
      (by intro m hm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with rfl | rfl | rfl | rfl <;> [exact hvac.1; exact hvac.2.1;
            exact hvac.2.2.1; exact hvac.2.2.2]), hc4]
  -- Evaluate both sides at `st1 = |wxcd⟩` (`st1 w = true, st1 y = false`)!
  intro heq
  have hval := congrFun heq st1
  rw [hLHS, hRHS] at hval
  have hne1 : st1 ≠ st := fun h ↦ by
    have := congrFun h w
    dsimp only [st1] at this
    rw [flipBits_of_mem_left (by simp), hvac.1] at this
    simp at this
  have hst1_y : st1 y = false := hst1_yz y (by simp)
  have hne2 : st1 ≠ flipBits [y, z] [c, d] st := fun h ↦ by
    have := congrFun h y
    rw [hst1_y, flipBits_of_mem_left (by simp)] at this
    simp at this
  have hne3 : st1 ≠ flipBits [y, z] [c, d] st1 := fun h ↦ by
    have := congrFun h y
    rw [hst1_y, flipBits_of_mem_left (by simp)] at this
    simp at this
  have hne4 : st1 ≠ flipBits [w, x, y, z] [a, b, c, d] st := fun h ↦ by
    have := congrFun h y
    rw [hst1_y, flipBits_of_mem_left (by simp)] at this
    simp at this
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ket_apply, hne1, hne2, hne3, hne4,
    ↓reduceIte, mul_zero, add_zero, zero_add, mul_one] at hval
  have hprod : (Real.sin θ : ℂ) * (c1 * (Real.cos θ : ℂ)) ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr hsin)
      (mul_ne_zero hc1_ne (Complex.ofReal_ne_zero.mpr hcos))
  exact hprod hval

/-- The uncontrolled 2-ancilla scheme of Table `\ref{tab:nocontrol}` (`main.tex:496-509`): same
5 operations as `decomposedUccOp` for quadruples except Step 3 (`η₁ η₂ → xz`) has no controls. -/
noncomputable def uncontrolledAncillaOp {N : ℕ} (a b c d w x y z η₁ η₂ : Fin N) (θ : ℝ) :
    Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
  uccFactor (Real.pi / 2) [a, b] [w, η₁] *
  uccFactor (Real.pi / 2) [c, d] [y, η₂] *
  uccFactor θ [x, z] [η₁, η₂] *
  uccFactor (Real.pi / 2) [y, η₂] [c, d] *
  uccFactor (Real.pi / 2) [w, η₁] [a, b]

/-- **Failure of the uncontrolled 2-ancilla scheme (Table `\ref{tab:nocontroldecomp}`,
`main.tex:511-531`)**:
On `|acxz⟩` (occupied on `a, c, x, z`, empty on `b, d, w, y, η₁, η₂`), the uncontrolled scheme
populates the ancilla state `|ac η₁ η₂⟩` with amplitude `± sin θ ≠ 0`, whereas the true UCC
quadruple leaves `|acxz⟩` invariant. -/
theorem uncontrolled_ancilla_ne_quadruple {N : ℕ} {a b c d w x y z η₁ η₂ : Fin N}
    (hnd : ([a, b, c, d, w, y, x, z, η₁, η₂] : List (Fin N)).Nodup) (θ : ℝ)
    (hsin : Real.sin θ ≠ 0) (st : Fin N → Bool)
    (hocc : st a = true ∧ st c = true ∧ st x = true ∧ st z = true)
    (hvac : st b = false ∧ st d = false ∧ st w = false ∧ st y = false ∧
      st η₁ = false ∧ st η₂ = false) :
    uncontrolledAncillaOp a b c d w x y z η₁ η₂ θ *ᵥ (ket st).ofLp ≠
      uccFactor θ [w, x, y, z] [a, b, c, d] *ᵥ (ket st).ofLp := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  obtain ⟨⟨hab, hac, had, haw, hay, hax, haz, ha1, ha2⟩,
    ⟨hbc, hbd, hbw, hby, hbx, hbz, hb1, hb2⟩,
    ⟨hcd, hcw, hcy, hcx, hcz, hc1, hc2⟩,
    ⟨hdw, hdy, hdx, hdz, hd1, hd2⟩,
    ⟨hwy, hwx, hwz, hw1, hw2⟩,
    ⟨hyx, hyz, hy1, hy2⟩,
    ⟨hxz, hx1, hx2⟩, ⟨hz1, hz2⟩, h12, _⟩ := hnd
  have hnd_ab : ([a, b] : List (Fin N)).Nodup := by simp [hab]
  have hnd_cd : ([c, d] : List (Fin N)).Nodup := by simp [hcd]
  have hnd_w1 : ([w, η₁] : List (Fin N)).Nodup := by simp [hw1]
  have hnd_y2 : ([y, η₂] : List (Fin N)).Nodup := by simp [hy2]
  have hnd_xz : ([x, z] : List (Fin N)).Nodup := by simp [hxz]
  have hnd_12 : ([η₁, η₂] : List (Fin N)).Nodup := by simp [h12]
  have hnd_abcd : ([a, b, c, d] : List (Fin N)).Nodup := by simp [hab, hac, had, hbc, hbd, hcd]
  have hnd_wxyz : ([w, x, y, z] : List (Fin N)).Nodup := by
    simp [hwx, hwy, hwz, Ne.symm hyx, hxz, hyz]
  have hd_w1_ab : List.Disjoint [w, η₁] [a, b] :=
    (disjoint_pair_of_ne haw ha1 hbw hb1).symm
  have hd_y2_cd : List.Disjoint [y, η₂] [c, d] :=
    (disjoint_pair_of_ne hcy hc2 hdy hd2).symm
  have hd_xz_12 : List.Disjoint [x, z] [η₁, η₂] :=
    disjoint_pair_of_ne hx1 hx2 hz1 hz2
  have hd_wxyz_abcd : List.Disjoint [w, x, y, z] [a, b, c, d] :=
    (disjoint_quad_of_ne (disjoint_pair_of_ne haw hax hbw hbx)
      (disjoint_pair_of_ne hay haz hby hbz)
      (disjoint_pair_of_ne hcw hcx hdw hdx)
      (disjoint_pair_of_ne hcy hcz hdy hdz)).symm
  -- True quadruple fixes `|acxz⟩`.
  have hRHS : uccFactor θ [w, x, y, z] [a, b, c, d] *ᵥ (ket st).ofLp = (ket st).ofLp := by
    refine uccFactor_mulVec_ket_fix hnd_wxyz hnd_abcd hd_wxyz_abcd (Or.inl (by simp)) θ st ?_ ?_
    · intro h; have := h.1 b (by simp); simp [hvac.1] at this
    · intro h; have := h.1 w (by simp); simp [hvac.2.2.1] at this
  -- Steps 1 & 2 fix `|acxz⟩`.
  have hU1 : uccFactor (Real.pi / 2) [w, η₁] [a, b] *ᵥ (ket st).ofLp = (ket st).ofLp := by
    refine uccFactor_mulVec_ket_fix hnd_w1 hnd_ab hd_w1_ab (Or.inl (by simp)) (Real.pi / 2) st ?_ ?_
    · intro h; have := h.1 b (by simp); simp [hvac.1] at this
    · intro h; have := h.1 η₁ (by simp); simp [hvac.2.2.2.2.1] at this
  have hU2 : uccFactor (Real.pi / 2) [y, η₂] [c, d] *ᵥ (ket st).ofLp = (ket st).ofLp := by
    refine uccFactor_mulVec_ket_fix hnd_y2 hnd_cd hd_y2_cd (Or.inl (by simp)) (Real.pi / 2) st ?_ ?_
    · intro h; have := h.1 d (by simp); simp [hvac.2.1] at this
    · intro h; have := h.1 η₂ (by simp); simp [hvac.2.2.2.2.2] at this
  -- Step 3 de-excites `|acxz⟩` to `cos θ |acxz⟩ - sin θ c_bad |ac η₁ η₂⟩`.
  let stBad := flipBits [η₁, η₂] [x, z] st
  obtain ⟨cb, hcb_ne, hcb⟩ := uccExcitation_mulVec_ket_exists_ne_zero hnd_12 hnd_xz hd_xz_12.symm st
    (by intro m hm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl <;> [exact hocc.2.2.1; exact hocc.2.2.2])
    (by intro m hm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl <;> [exact hvac.2.2.2.2.1; exact hvac.2.2.2.2.2])
  have hU3 : uccFactor θ [x, z] [η₁, η₂] *ᵥ (ket st).ofLp =
      (Real.cos θ : ℂ) • (ket st).ofLp - (Real.sin θ : ℂ) • (cb • (ket stBad).ofLp) := by
    rw [uccFactor_mulVec_ket_deexcite hnd_xz hnd_12 hd_xz_12 (Or.inl (by simp)) θ st
      (by intro m hm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with rfl | rfl <;> [exact hocc.2.2.1; exact hocc.2.2.2])
      (by intro m hm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with rfl | rfl <;> [exact hvac.2.2.2.2.1; exact hvac.2.2.2.2.2]),
      uccExcitation_conjTranspose, hcb]
  -- Steps 4 & 5 fix both `|st⟩` and `|stBad⟩`!
  have hU4_st : uccFactor (Real.pi / 2) [c, d] [y, η₂] *ᵥ (ket st).ofLp = (ket st).ofLp := by
    refine uccFactor_mulVec_ket_fix hnd_cd hnd_y2 hd_y2_cd.symm (Or.inl (by simp))
      (Real.pi / 2) st ?_ ?_
    · intro h; have := h.1 η₂ (by simp); simp [hvac.2.2.2.2.2] at this
    · intro h; have := h.1 d (by simp); simp [hvac.2.1] at this
  have hU5_st : uccFactor (Real.pi / 2) [a, b] [w, η₁] *ᵥ (ket st).ofLp = (ket st).ofLp := by
    refine uccFactor_mulVec_ket_fix hnd_ab hnd_w1 hd_w1_ab.symm (Or.inl (by simp))
      (Real.pi / 2) st ?_ ?_
    · intro h; have := h.1 η₁ (by simp); simp [hvac.2.2.2.2.1] at this
    · intro h; have := h.1 b (by simp); simp [hvac.1] at this
  have hstBad_y : stBad y = false := by
    dsimp only [stBad]; rw [flipBits_of_not_mem (by simp [hy1, hy2]) (by simp [hyx, hyz])]
    exact hvac.2.2.2.1
  have hstBad_w : stBad w = false := by
    dsimp only [stBad]; rw [flipBits_of_not_mem (by simp [hw1, hw2]) (by simp [hwx, hwz])]
    exact hvac.2.2.1
  have hstBad_d : stBad d = false := by
    dsimp only [stBad]; rw [flipBits_of_not_mem (by simp [hd1, hd2]) (by simp [hdx, hdz])]
    exact hvac.2.1
  have hstBad_b : stBad b = false := by
    dsimp only [stBad]; rw [flipBits_of_not_mem (by simp [hb1, hb2]) (by simp [hbx, hbz])]
    exact hvac.1
  have hU4_bad : uccFactor (Real.pi / 2) [c, d] [y, η₂] *ᵥ (ket stBad).ofLp = (ket stBad).ofLp := by
    refine uccFactor_mulVec_ket_fix hnd_cd hnd_y2 hd_y2_cd.symm (Or.inl (by simp))
      (Real.pi / 2) stBad ?_ ?_
    · intro h; have := h.1 y (by simp); simp [hstBad_y] at this
    · intro h; have := h.1 d (by simp); simp [hstBad_d] at this
  have hU5_bad : uccFactor (Real.pi / 2) [a, b] [w, η₁] *ᵥ (ket stBad).ofLp = (ket stBad).ofLp := by
    refine uccFactor_mulVec_ket_fix hnd_ab hnd_w1 hd_w1_ab.symm (Or.inl (by simp))
      (Real.pi / 2) stBad ?_ ?_
    · intro h; have := h.1 w (by simp); simp [hstBad_w] at this
    · intro h; have := h.1 b (by simp); simp [hstBad_b] at this
  have hLHS : uncontrolledAncillaOp a b c d w x y z η₁ η₂ θ *ᵥ (ket st).ofLp =
      (Real.cos θ : ℂ) • (ket st).ofLp - (Real.sin θ : ℂ) • (cb • (ket stBad).ofLp) := by
    rw [uncontrolledAncillaOp]
    simp only [← Matrix.mulVec_mulVec]
    rw [hU1, hU2, hU3, Matrix.mulVec_sub, Matrix.mulVec_sub, Matrix.mulVec_smul,
      Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_smul,
      Matrix.mulVec_smul, hU4_st, hU4_bad, hU5_st, hU5_bad]
  intro heq
  have hval := congrFun heq stBad
  rw [hLHS, hRHS] at hval
  have hne : stBad ≠ st := fun h ↦ by
    have := congrFun h η₁
    dsimp only [stBad] at this
    rw [flipBits_of_mem_left (by simp), hvac.2.2.2.2.1] at this
    simp at this
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ket_apply, hne, ↓reduceIte, mul_zero,
    zero_sub, mul_one, neg_eq_zero] at hval
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hsin) hcb_ne hval

/-! ### Formalization Note: Five-Electron Discrepancy Counterexample (`main.tex:384-390, 531`) -/

/-- **Five-Electron Counterexample (`## Formalization Notes`, `main.tex:384-390, 531`)**:
For any distinct orbitals `a, b, c, d, w, x, y, z, η₁, η₂` and any angle `θ` with `sin θ ≠ 0`,
on the 5-electron ancilla-zero state `|a w x y z⟩` (occupied on `a, w, x, y, z`, empty on
`b, c, d, η₁, η₂`), the paper's 5-step quadruple operator `decomposedUccOp` leaves ancilla `η₁`
occupied with amplitude `± sin θ ≠ 0`, whereas the true quadruple `uccFactor` fixes `|a w x y z⟩`.
(By contrast, `repairedDecomposedUccOp` in `Decomposition.lean` fixes `|a w x y z⟩` identically.) -/
theorem quadruple_decomposition_ne_on_five_electron_state {N : ℕ}
    {a b c d w x y z η₁ η₂ : Fin N}
    (hnd : ([a, b, c, d, w, y, x, z, η₁, η₂] : List (Fin N)).Nodup) (θ : ℝ)
    (hsin : Real.sin θ ≠ 0) (st : Fin N → Bool)
    (hocc : st a = true ∧ st w = true ∧ st x = true ∧ st y = true ∧ st z = true)
    (hvac : st b = false ∧ st c = false ∧ st d = false ∧ st η₁ = false ∧ st η₂ = false) :
    decomposedUccOp [a, b] [c, d] [w] [y] x z η₁ η₂ θ *ᵥ (ket st).ofLp ≠
      uccFactor θ [w, x, y, z] [a, b, c, d] *ᵥ (ket st).ofLp := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  obtain ⟨⟨hab, hac, had, haw, hay, hax, haz, ha1, ha2⟩,
    ⟨hbc, hbd, hbw, hby, hbx, hbz, hb1, hb2⟩,
    ⟨hcd, hcw, hcy, hcx, hcz, hc1, hc2⟩,
    ⟨hdw, hdy, hdx, hdz, hd1, hd2⟩,
    ⟨hwy, hwx, hwz, hw1, hw2⟩,
    ⟨hyx, hyz, hy1, hy2⟩,
    ⟨hxz, hx1, hx2⟩, ⟨hz1, hz2⟩, h12, _⟩ := hnd
  have hnd_ab : ([a, b] : List (Fin N)).Nodup := by simp [hab]
  have hnd_cd : ([c, d] : List (Fin N)).Nodup := by simp [hcd]
  have hnd_w1 : ([w, η₁] : List (Fin N)).Nodup := by simp [hw1]
  have hnd_y2 : ([y, η₂] : List (Fin N)).Nodup := by simp [hy2]
  have hnd_xz : ([x, z] : List (Fin N)).Nodup := by simp [hxz]
  have hnd_12 : ([η₁, η₂] : List (Fin N)).Nodup := by simp [h12]
  have hnd_abcd : ([a, b, c, d] : List (Fin N)).Nodup := by simp [hab, hac, had, hbc, hbd, hcd]
  have hnd_wxyz : ([w, x, y, z] : List (Fin N)).Nodup := by
    simp [hwx, hwy, hwz, Ne.symm hyx, hxz, hyz]
  have hd_w1_ab : List.Disjoint [w, η₁] [a, b] :=
    (disjoint_pair_of_ne haw ha1 hbw hb1).symm
  have hd_y2_cd : List.Disjoint [y, η₂] [c, d] :=
    (disjoint_pair_of_ne hcy hc2 hdy hd2).symm
  have hd_xz_12 : List.Disjoint [x, z] [η₁, η₂] :=
    disjoint_pair_of_ne hx1 hx2 hz1 hz2
  have hd_wxyz_abcd : List.Disjoint [w, x, y, z] [a, b, c, d] :=
    (disjoint_quad_of_ne (disjoint_pair_of_ne haw hax hbw hbx)
      (disjoint_pair_of_ne hay haz hby hbz)
      (disjoint_pair_of_ne hcw hcx hdw hdx)
      (disjoint_pair_of_ne hcy hcz hdy hdz)).symm
  have hd_wy_xz : List.Disjoint [w, y] [x, z] :=
    disjoint_pair_of_ne hwx hwz hyx hyz
  have hd_wy_12 : List.Disjoint [w, y] [η₁, η₂] :=
    disjoint_pair_of_ne hw1 hw2 hy1 hy2
  -- True quadruple fixes `|a w x y z⟩` (since `b = false` prevents excitation and `a = true`
  -- prevents de-excitation).
  have hRHS : uccFactor θ [w, x, y, z] [a, b, c, d] *ᵥ (ket st).ofLp = (ket st).ofLp := by
    refine uccFactor_mulVec_ket_fix hnd_wxyz hnd_abcd hd_wxyz_abcd (Or.inl (by simp)) θ st ?_ ?_
    · intro h; have := h.1 b (by simp); simp [hvac.1] at this
    · intro h; have := h.2 a (by simp); simp [hocc.1] at this
  -- Steps 1 & 2 fix `|a w x y z⟩`.
  have hU1 : uccFactor (Real.pi / 2) [w, η₁] [a, b] *ᵥ (ket st).ofLp = (ket st).ofLp := by
    refine uccFactor_mulVec_ket_fix hnd_w1 hnd_ab hd_w1_ab (Or.inl (by simp)) (Real.pi / 2) st ?_ ?_
    · intro h; have := h.1 b (by simp); simp [hvac.1] at this
    · intro h; have := h.1 η₁ (by simp); simp [hvac.2.2.2.1] at this
  have hU2 : uccFactor (Real.pi / 2) [y, η₂] [c, d] *ᵥ (ket st).ofLp = (ket st).ofLp := by
    refine uccFactor_mulVec_ket_fix hnd_y2 hnd_cd hd_y2_cd (Or.inl (by simp)) (Real.pi / 2) st ?_ ?_
    · intro h; have := h.1 c (by simp); simp [hvac.2.1] at this
    · intro h; have := h.1 η₂ (by simp); simp [hvac.2.2.2.2] at this
  -- Step 3 (`C_{wy}(η₁ η₂ → xz)`) TRIGGERS because `w = true` and `y = true`!
  let st3 := flipBits [η₁, η₂] [x, z] st
  obtain ⟨c3, hc3_ne, hc3⟩ := uccExcitation_mulVec_ket_exists_ne_zero hnd_12 hnd_xz hd_xz_12.symm st
    (by intro m hm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl <;> [exact hocc.2.2.1; exact hocc.2.2.2.2])
    (by intro m hm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl <;> [exact hvac.2.2.2.1; exact hvac.2.2.2.2])
  have hU3 : controlledMatrix [w, y] (uccFactor θ [x, z] [η₁, η₂]) *ᵥ (ket st).ofLp =
      (Real.cos θ : ℂ) • (ket st).ofLp - (Real.sin θ : ℂ) • (c3 • (ket st3).ofLp) := by
    rw [controlledMatrix_mulVec_ket (occProj_commute_uccFactor_of_disjoint hd_wy_xz hd_wy_12 θ) st,
      ite_eq_left_of_eq_true _ _ (eq_true (by
        intro m hm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl <;> [exact hocc.2.1; exact hocc.2.2.2.1])),
      uccFactor_mulVec_ket_deexcite hnd_xz hnd_12 hd_xz_12 (Or.inl (by simp)) θ st
        (by intro m hm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
            rcases hm with rfl | rfl <;> [exact hocc.2.2.1; exact hocc.2.2.2.2])
        (by intro m hm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
            rcases hm with rfl | rfl <;> [exact hvac.2.2.2.1; exact hvac.2.2.2.2]),
      uccExcitation_conjTranspose, hc3]
  -- Step 4 (`y η₂ → cd`) fixes `|st⟩`, and maps `|st3⟩` to `c4 • |st4⟩` (`|a c d w η₁⟩`)!
  let st4 := flipBits [c, d] [y, η₂] st3
  have hst3_y2 : ∀ m ∈ ([y, η₂] : List (Fin N)), st3 m = true := by
    intro m hm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    dsimp only [st3]
    rcases hm with rfl | rfl
    · rw [flipBits_of_not_mem (by simp [hy1, hy2]) (by simp [hyx, hyz])]; exact hocc.2.2.2.1
    · exact flipBits_of_mem_left (by simp)
  have hst3_cd : ∀ m ∈ ([c, d] : List (Fin N)), st3 m = false := by
    intro m hm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    dsimp only [st3]
    rcases hm with rfl | rfl
    · rw [flipBits_of_not_mem (by simp [hc1, hc2]) (by simp [hcx, hcz])]; exact hvac.2.1
    · rw [flipBits_of_not_mem (by simp [hd1, hd2]) (by simp [hdx, hdz])]; exact hvac.2.2.1
  obtain ⟨c4, hc4_ne, hc4⟩ := uccExcitation_mulVec_ket_exists_ne_zero hnd_cd hnd_y2 hd_y2_cd.symm
    st3 hst3_y2 hst3_cd
  have hU4_st : uccFactor (Real.pi / 2) [c, d] [y, η₂] *ᵥ (ket st).ofLp = (ket st).ofLp := by
    refine uccFactor_mulVec_ket_fix hnd_cd hnd_y2 hd_y2_cd.symm (Or.inl (by simp))
      (Real.pi / 2) st ?_ ?_
    · intro h; have := h.1 η₂ (by simp); simp [hvac.2.2.2.2] at this
    · intro h; have := h.1 c (by simp); simp [hvac.2.1] at this
  have hU4_st3 : uccFactor (Real.pi / 2) [c, d] [y, η₂] *ᵥ (ket st3).ofLp =
      c4 • (ket st4).ofLp := by
    rw [uccFactor_mulVec_ket_excite hnd_cd hnd_y2 hd_y2_cd.symm (Or.inl (by simp))
      (Real.pi / 2) st3 hst3_y2 hst3_cd, Real.cos_pi_div_two, Real.sin_pi_div_two, hc4]
    simp [st4]
  -- Step 5 (`w η₁ → ab`) fixes BOTH `|st⟩` AND `|st4⟩` (because `st4 a = true` blocks excitation
  -- and `st4 b = false` blocks de-excitation)!
  have hU5_st : uccFactor (Real.pi / 2) [a, b] [w, η₁] *ᵥ (ket st).ofLp = (ket st).ofLp := by
    refine uccFactor_mulVec_ket_fix hnd_ab hnd_w1 hd_w1_ab.symm (Or.inl (by simp))
      (Real.pi / 2) st ?_ ?_
    · intro h; have := h.1 η₁ (by simp); simp [hvac.2.2.2.1] at this
    · intro h; have := h.1 b (by simp); simp [hvac.1] at this
  have hst4_a : st4 a = true := by
    dsimp only [st4, st3]
    rw [flipBits_of_not_mem (by simp [hac, had]) (by simp [hay, ha2]),
      flipBits_of_not_mem (by simp [ha1, ha2]) (by simp [hax, haz])]
    exact hocc.1
  have hst4_b : st4 b = false := by
    dsimp only [st4, st3]
    rw [flipBits_of_not_mem (by simp [hbc, hbd]) (by simp [hby, hb2]),
      flipBits_of_not_mem (by simp [hb1, hb2]) (by simp [hbx, hbz])]
    exact hvac.1
  have hst4_η₁ : st4 η₁ = true := by
    dsimp only [st4, st3]
    rw [flipBits_of_not_mem (by simp [Ne.symm hc1, Ne.symm hd1]) (by simp [Ne.symm hy1, h12]),
      flipBits_of_mem_left (by simp)]
  have hU5_st4 : uccFactor (Real.pi / 2) [a, b] [w, η₁] *ᵥ (ket st4).ofLp = (ket st4).ofLp := by
    refine uccFactor_mulVec_ket_fix hnd_ab hnd_w1 hd_w1_ab.symm (Or.inl (by simp))
      (Real.pi / 2) st4 ?_ ?_
    · intro h; have := h.2 a (by simp); simp [hst4_a] at this
    · intro h; have := h.1 b (by simp); simp [hst4_b] at this
  have hLHS : decomposedUccOp [a, b] [c, d] [w] [y] x z η₁ η₂ θ *ᵥ (ket st).ofLp =
      (Real.cos θ : ℂ) • (ket st).ofLp - (Real.sin θ : ℂ) • (c3 • (c4 • (ket st4).ofLp)) := by
    rw [decomposedUccOp_mulVec]
    simp only [List.cons_append, List.nil_append]
    rw [hU1, hU2, hU3, Matrix.mulVec_sub, Matrix.mulVec_sub, Matrix.mulVec_smul,
      Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_smul,
      Matrix.mulVec_smul, hU4_st, hU4_st3, Matrix.mulVec_smul, hU5_st, hU5_st4]
  intro heq
  have hval := congrFun heq st4
  rw [hLHS, hRHS] at hval
  have hne : st4 ≠ st := fun h ↦ by
    have := congrFun h η₁; simp [hst4_η₁, hvac.2.2.2.1] at this
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ket_apply, hne, ↓reduceIte, mul_zero,
    zero_sub, mul_one, neg_eq_zero] at hval
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hsin) (mul_ne_zero hc3_ne hc4_ne) hval

/-- Concrete 10-qubit (`Fin 10`) non-vacuity witness showing the 5-electron discrepancy at
`θ = π / 2` AND verifying that `repairedDecomposedUccOp` agrees with `uccFactor` on the exact
same 5-electron state. -/
theorem five_electron_counterexample_witness :
    let st : Fin 10 → Bool := fun i ↦ i == 0 || i == 4 || i == 5 || i == 6 || i == 7
    decomposedUccOp [0, 1] [2, 3] [4] [6] 5 7 8 9 (Real.pi / 2) *ᵥ (ket st).ofLp ≠
      uccFactor (Real.pi / 2) [4, 5, 6, 7] [0, 1, 2, 3] *ᵥ (ket st).ofLp ∧
    repairedDecomposedUccOp [0, 1] [2, 3] [4] [6] 5 7 8 9 (Real.pi / 2) *ᵥ (ket st).ofLp =
      uccFactor (Real.pi / 2) [4, 5, 6, 7] [0, 1, 2, 3] *ᵥ (ket st).ofLp := by
  intro st
  have hnd : ([0, 1, 2, 3, 4, 6, 5, 7, 8, 9] : List (Fin 10)).Nodup := by decide
  refine ⟨?_, ?_⟩
  · refine quadruple_decomposition_ne_on_five_electron_state hnd (Real.pi / 2)
      (by rw [Real.sin_pi_div_two]; norm_num) st ?_ ?_
    · exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · exact repairedDecomposedUccOp_mulVec_ket_eq (occ1 := [0, 1]) (occ2 := [2, 3])
      (ctrl1 := [4]) (ctrl2 := [6]) (xOrb := 5) (zOrb := 7) (η₁ := 8) (η₂ := 9)
      hnd (by simp) (by simp) ⟨2, by norm_num⟩ (Real.pi / 2) st rfl rfl

end Papers.arxiv_2111_02589
