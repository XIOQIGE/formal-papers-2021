module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph O'Rourke, "Every Tetrahedron has a
   3-vertex Quasigeodesic", arXiv:2109.07444, https://arxiv.org/abs/2109.07444. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_07444.Angles

/-!
# Case Analysis and Existence of a 3-Vertex Quasigeodesic on Every Tetrahedron

This module formalizes the linear-inequality case analysis on the 12 face angles of a tetrahedron
and proves the main theorem: every Euclidean tetrahedron has at least one face whose boundary is a
simple, closed 3-vertex quasigeodesic.

## Main declarations

- `Papers.arxiv_2109_07444.AngleConfig`: linear system of 12 positive face angles satisfying the
  four face angle-sum equalities `= π` and the weak vertex triangle inequalities `≤` (covering both
  nondegenerate and flat tetrahedra).
- `Papers.arxiv_2109_07444.AngleConfig.case1_four_vertices`: contradiction when all four faces
  fail on four distinct vertices (via discrete Gauss–Bonnet).
- `Papers.arxiv_2109_07444.AngleConfig.case2_two_vertices`: contradiction when all four faces
  fail on two distinct vertices (covering both `3 + 1` and `2 + 2` failure patterns).
- `Papers.arxiv_2109_07444.AngleConfig.case3a_three_vertices_double_outside`: contradiction when
  all four faces fail on three vertices and the omitted face does not fail at the doubled vertex.
- `Papers.arxiv_2109_07444.AngleConfig.case3b_three_vertices_double_inside`: contradiction when
  all four faces fail on three vertices and the omitted face fails at the doubled vertex.
- `Papers.arxiv_2109_07444.not_forall_exists_faceFailsAt`: not all four faces of a tetrahedron
  can fail at vertices.
- `Papers.arxiv_2109_07444.exists_faceBoundaryQuasigeodesic`: every tetrahedron has at least one
  face whose boundary is a simple, closed 3-vertex quasigeodesic.

## Source correspondence

- Compiled source `Q3.tex` (`arXiv:2109.07444v2`), Sections 4–5:
  Case 1 (`4 vertices`), Case 2a (`2 vertices, 3+1`), Case 2b (`2 vertices, 2+2`),
  Case 3a (`3 vertices, double outside`), Case 3b (`3 vertices, double inside`), the flat-case
  remark, and Theorem 1.

## Formalization notes

- In Section 4 (`Case 3b`), the source assumes without loss of generality that `bA ≤ cA ≤ dA`
  while fixing `B, C, D` to fail at `d, b, c` respectively. Because cyclic permutations of
  `(b, c, d)` preserve the directed 3-cycle `(B → d, C → b, D → c)` as a cyclic group of order 3
  rather than `S₃`, one can place the maximum angle at `dA` (`bA ≤ dA` and `cA ≤ dA`) but cannot
  in general sort all three angles simultaneously. The proof below handles all cyclic orderings
  directly via the face angle sums of `D`, `B`, and `C`.
-/

public section

namespace Papers.arxiv_2109_07444

/-- Abstract 12-angle linear configuration of a tetrahedron: positive face angles `angle v f`
(`v ≠ f`) whose three angles in each face `f` sum to `π` and whose three angles incident to each
vertex `v` satisfy the weak triangle inequality `≤` (which holds strictly for nondegenerate
tetrahedra and with equality in the flat limit). -/
structure AngleConfig where
  /-- Interior angle at vertex `v` in face `f` (`v ≠ f`). -/
  angle : Fin 4 → Fin 4 → ℝ
  /-- Each of the 12 face angles is strictly positive. -/
  pos : ∀ {v f : Fin 4}, v ≠ f → 0 < angle v f
  /-- The three interior angles of each face `f` sum to `π`. -/
  face_sum : ∀ f : Fin 4, ∑ v ∈ Finset.univ.erase f, angle v f = Real.pi
  /-- Weak triangle inequality among the three face angles incident to each vertex `v`. -/
  tri_ineq : ∀ {v f₁ f₂ f₃ : Fin 4},
    v ≠ f₁ → v ≠ f₂ → v ≠ f₃ → f₁ ≠ f₂ → f₁ ≠ f₃ → f₂ ≠ f₃ →
    angle v f₁ ≤ angle v f₂ + angle v f₃

namespace AngleConfig

/-- Vertex curvature `ω(v) = 2π - ∑_{f ≠ v} angle v f` of an `AngleConfig`. -/
noncomputable def vertexCurvature (c : AngleConfig) (v : Fin 4) : ℝ :=
  2 * Real.pi - ∑ f ∈ Finset.univ.erase v, c.angle v f

/-- Exterior angle `∑_{g ≠ v, f} angle v g` of face `f` at vertex `v` (`v ≠ f`). -/
noncomputable def exteriorAngle (c : AngleConfig) (f v : Fin 4) : ℝ :=
  ∑ g ∈ (Finset.univ.erase v).erase f, c.angle v g

/-- Face `f` fails at vertex `v` in `c` if `v ≠ f` and `exteriorAngle c f v > π`. -/
def FailsAt (c : AngleConfig) (f v : Fin 4) : Prop :=
  v ≠ f ∧ Real.pi < c.exteriorAngle f v

/-- Explicit 3-term expansion of `c.face_sum f` when `{f, v₁, v₂, v₃} = Fin 4`. -/
theorem angle_add_angle_add_angle_eq_pi (c : AngleConfig) {f v₁ v₂ v₃ : Fin 4}
    (h1f : v₁ ≠ f) (h2f : v₂ ≠ f) (h3f : v₃ ≠ f)
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h23 : v₂ ≠ v₃) :
    c.angle v₁ f + c.angle v₂ f + c.angle v₃ f = Real.pi := by
  have hset : Finset.univ.erase f = {v₁, v₂, v₃} := by
    ext x
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_insert,
      Finset.mem_singleton]
    fin_cases f <;> fin_cases v₁ <;> fin_cases v₂ <;> fin_cases v₃ <;> fin_cases x <;>
      simp_all
  have hnotmem : v₁ ∉ ({v₂, v₃} : Finset (Fin 4)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨h12, h13⟩
  have h := c.face_sum f
  rw [hset, Finset.sum_insert hnotmem, Finset.sum_insert (Finset.notMem_singleton.mpr h23),
    Finset.sum_singleton, ← add_assoc] at h
  exact h

/-- Explicit 2-term expansion of `c.exteriorAngle f v` when `{f, v, g₁, g₂} = Fin 4`. -/
theorem exteriorAngle_eq (c : AngleConfig) {f v g₁ g₂ : Fin 4}
    (hvf : v ≠ f) (hvg₁ : v ≠ g₁) (hvg₂ : v ≠ g₂)
    (hfg₁ : f ≠ g₁) (hfg₂ : f ≠ g₂) (hg₁₂ : g₁ ≠ g₂) :
    c.exteriorAngle f v = c.angle v g₁ + c.angle v g₂ := by
  have hset : (Finset.univ.erase v).erase f = {g₁, g₂} := by
    ext x
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_insert,
      Finset.mem_singleton]
    fin_cases v <;> fin_cases f <;> fin_cases g₁ <;> fin_cases g₂ <;> fin_cases x <;>
      simp_all
  rw [exteriorAngle, hset, Finset.sum_insert (Finset.notMem_singleton.mpr hg₁₂),
    Finset.sum_singleton]

/-- Discrete Gauss–Bonnet identity `∑_v ω(v) = 4π` for any `AngleConfig`. -/
theorem sum_vertexCurvature_eq_four_pi (c : AngleConfig) :
    ∑ v : Fin 4, c.vertexCurvature v = 4 * Real.pi := by
  simp only [vertexCurvature, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  have hswap :
      ∑ v : Fin 4, ∑ f ∈ Finset.univ.erase v, c.angle v f =
      ∑ f : Fin 4, ∑ v ∈ Finset.univ.erase f, c.angle v f := by
    have h1 : ∀ v : Fin 4, ∑ f ∈ Finset.univ.erase v, c.angle v f =
        (∑ f : Fin 4, c.angle v f) - c.angle v v := fun v ↦
      Finset.sum_erase_eq_sub (Finset.mem_univ v)
    have h2 : ∀ f : Fin 4, ∑ v ∈ Finset.univ.erase f, c.angle v f =
        (∑ v : Fin 4, c.angle v f) - c.angle f f := fun f ↦
      Finset.sum_erase_eq_sub (Finset.mem_univ f)
    simp_rw [h1, h2, Finset.sum_sub_distrib]
    rw [Finset.sum_comm]
  rw [hswap]
  simp only [c.face_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_ofNat]
  ring

/-- Curvature bound `c.vertexCurvature v < π` when face `f` fails at `v`. -/
theorem vertexCurvature_lt_pi_of_failsAt (c : AngleConfig) {f v : Fin 4}
    (hfail : c.FailsAt f v) :
    c.vertexCurvature v < Real.pi := by
  obtain ⟨hvf, hext⟩ := hfail
  have hmem : f ∈ Finset.univ.erase v := Finset.mem_erase.mpr ⟨hvf.symm, Finset.mem_univ f⟩
  have hsplit : ∑ g ∈ Finset.univ.erase v, c.angle v g =
      c.angle v f + c.exteriorAngle f v := by
    rw [exteriorAngle, ← Finset.add_sum_erase _ _ hmem]
  have hpos : 0 < c.angle v f := c.pos hvf
  rw [vertexCurvature, hsplit]
  linarith

/-- **Case 1 (`4 vertices`)**: if all four faces fail at four distinct vertices
(`Function.Bijective φ`), then `ω(v) < π` at every vertex `v`, contradicting discrete
Gauss–Bonnet `∑_v ω(v) = 4π`. -/
theorem case1_four_vertices (c : AngleConfig) {φ : Fin 4 → Fin 4}
    (hfail : ∀ f : Fin 4, c.FailsAt f (φ f)) (hbij : Function.Bijective φ) : False := by
  have hlt : ∀ v : Fin 4, c.vertexCurvature v < Real.pi := by
    intro v
    obtain ⟨f, rfl⟩ := hbij.surjective v
    exact c.vertexCurvature_lt_pi_of_failsAt (hfail f)
  have hsum_lt : ∑ v : Fin 4, c.vertexCurvature v < ∑ _v : Fin 4, Real.pi :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun v _ ↦ hlt v)
  rw [c.sum_vertexCurvature_eq_four_pi, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_ofNat] at hsum_lt
  linarith [Real.pi_pos]

private lemma distinct_four_of_ne {a b : Fin 4} (hab : a ≠ b) :
    ∃ c' d' : Fin 4, a ≠ c' ∧ a ≠ d' ∧ b ≠ c' ∧ b ≠ d' ∧ c' ≠ d' := by
  fin_cases a <;> fin_cases b
  all_goals first
    | exact absurd rfl hab
    | exact ⟨2, 3, by decide, by decide, by decide, by decide, by decide⟩
    | exact ⟨1, 3, by decide, by decide, by decide, by decide, by decide⟩
    | exact ⟨1, 2, by decide, by decide, by decide, by decide, by decide⟩
    | exact ⟨0, 3, by decide, by decide, by decide, by decide, by decide⟩
    | exact ⟨0, 2, by decide, by decide, by decide, by decide, by decide⟩
    | exact ⟨0, 1, by decide, by decide, by decide, by decide, by decide⟩

/-- **Case 2 (`2 vertices`)**: if all four faces fail at vertices belonging to a 2-element set
`{a, b}` (`a ≠ b`), then `A` fails at `b` and `B` fails at `a`, yielding
`(aC + bC) + (aD + bD) > 2π` and contradicting `aC + bC + dC = π`, `aD + bD + cD = π`, and
`dC, cD > 0`. -/
theorem case2_two_vertices (c : AngleConfig) {φ : Fin 4 → Fin 4}
    (hfail : ∀ f : Fin 4, c.FailsAt f (φ f)) {a b : Fin 4} (hab : a ≠ b)
    (himg : ∀ f : Fin 4, φ f = a ∨ φ f = b) : False := by
  have hφa : φ a = b := (himg a).resolve_left (hfail a).1
  have hφb : φ b = a := (himg b).resolve_right (hfail b).1
  obtain ⟨c', d', hac, had, hbc, hbd, hcd⟩ := distinct_four_of_ne hab
  have hfa : Real.pi < c.exteriorAngle a b := by
    have h := (hfail a).2
    rwa [hφa] at h
  have hfb : Real.pi < c.exteriorAngle b a := by
    have h := (hfail b).2
    rwa [hφb] at h
  rw [c.exteriorAngle_eq hab.symm hbc hbd hac had hcd] at hfa
  rw [c.exteriorAngle_eq hab hac had hbc hbd hcd] at hfb
  have hsum_c : c.angle a c' + c.angle b c' + c.angle d' c' = Real.pi :=
    c.angle_add_angle_add_angle_eq_pi hac hbc hcd.symm hab had hbd
  have hsum_d : c.angle a d' + c.angle b d' + c.angle c' d' = Real.pi :=
    c.angle_add_angle_add_angle_eq_pi had hbd hcd hab hac hbc
  have hpos1 : 0 < c.angle d' c' := c.pos hcd.symm
  have hpos2 : 0 < c.angle c' d' := c.pos hcd
  linarith

/-- **Case 2a (`2 vertices, 3+1`)**: three faces fail at `b` and one face fails at `a`. -/
theorem case2a_three_plus_one (c : AngleConfig) {φ : Fin 4 → Fin 4}
    (hfail : ∀ f : Fin 4, c.FailsAt f (φ f)) {a b : Fin 4} (hab : a ≠ b)
    (_h3 : (Finset.univ.filter (fun f ↦ φ f = b)).card = 3)
    (_h1 : (Finset.univ.filter (fun f ↦ φ f = a)).card = 1)
    (himg : ∀ f : Fin 4, φ f = a ∨ φ f = b) : False :=
  c.case2_two_vertices hfail hab himg

/-- **Case 2b (`2 vertices, 2+2`)**: two faces fail at `a` and two faces fail at `b`. -/
theorem case2b_two_plus_two (c : AngleConfig) {φ : Fin 4 → Fin 4}
    (hfail : ∀ f : Fin 4, c.FailsAt f (φ f)) {a b : Fin 4} (hab : a ≠ b)
    (_h2a : (Finset.univ.filter (fun f ↦ φ f = a)).card = 2)
    (_h2b : (Finset.univ.filter (fun f ↦ φ f = b)).card = 2)
    (himg : ∀ f : Fin 4, φ f = a ∨ φ f = b) : False :=
  c.case2_two_vertices hfail hab himg

/-- **Case 3a (`3 vertices, double outside`)**: faces `B` and `D` fail at `d` and `b`
respectively (`{a, b, c', d'} = Fin 4`), giving `(bA + dA) + (bC + dC) > 2π` and contradicting
`bA + cA + dA = π`, `aC + bC + dC = π`, and `aC, cA > 0`. -/
theorem case3a_three_vertices_double_outside (c : AngleConfig) {a b c' d' : Fin 4}
    (hab : a ≠ b) (hac : a ≠ c') (had : a ≠ d')
    (hbc : b ≠ c') (hbd : b ≠ d') (hcd : c' ≠ d')
    (hBd : c.FailsAt b d') (hDb : c.FailsAt d' b) : False := by
  have h1 := hBd.2
  have h2 := hDb.2
  rw [c.exteriorAngle_eq hbd.symm had.symm hcd.symm hab.symm hbc hac] at h1
  rw [c.exteriorAngle_eq hbd hab.symm hbc had.symm hcd.symm hac] at h2
  have hsum_a : c.angle b a + c.angle c' a + c.angle d' a = Real.pi :=
    c.angle_add_angle_add_angle_eq_pi hab.symm hac.symm had.symm hbc hbd hcd
  have hsum_c : c.angle a c' + c.angle b c' + c.angle d' c' = Real.pi :=
    c.angle_add_angle_add_angle_eq_pi hac hbc hcd.symm hab had hbd
  have hpos1 : 0 < c.angle c' a := c.pos hac.symm
  have hpos2 : 0 < c.angle a c' := c.pos hac
  linarith

/-- Concrete numerical walkthrough of Case 3b with `(bA, cA, dA) = (0.1π, 0.3π, 0.6π)`. -/
theorem case3b_three_vertices_double_inside_example (c : AngleConfig) {a b c' d' : Fin 4}
    (hab : a ≠ b) (hac : a ≠ c') (had : a ≠ d')
    (hbc : b ≠ c') (hbd : b ≠ d') (hcd : c' ≠ d')
    (hbA : c.angle b a = (1 / 10 : ℝ) * Real.pi)
    (hcA : c.angle c' a = (3 / 10 : ℝ) * Real.pi)
    (hdA : c.angle d' a = (6 / 10 : ℝ) * Real.pi)
    (hBd : c.FailsAt b d') (hCb : c.FailsAt c' b) (hDc : c.FailsAt d' c') : False := by
  have h1 := hBd.2
  have h2 := hCb.2
  have h3 := hDc.2
  rw [c.exteriorAngle_eq hbd.symm had.symm hcd.symm hab.symm hbc hac] at h1
  rw [c.exteriorAngle_eq hbc hab.symm hbd hac.symm hcd had] at h2
  rw [c.exteriorAngle_eq hcd hac.symm hbc.symm had.symm hbd.symm hab] at h3
  have htri_c : c.angle c' b ≤ c.angle c' a + c.angle c' d' :=
    c.tri_ineq hbc.symm hac.symm hcd hab.symm hbd had
  have hsum_d : c.angle a d' + c.angle b d' + c.angle c' d' = Real.pi :=
    c.angle_add_angle_add_angle_eq_pi had hbd hcd hab hac hbc
  have hdC : (4 / 10 : ℝ) * Real.pi < c.angle d' c' := by linarith
  have hpos_aD : 0 < c.angle a d' := c.pos had
  linarith [Real.pi_pos, hdC]

/-- **Case 3b (`3 vertices, double inside`)**: when `B, C, D` fail at `d, b, c` respectively
(`{a, b, c', d'} = Fin 4`), the failure inequalities combined with the vertex triangle
inequalities and the triangle angle sums of `A, B, C, D` yield a contradiction for every
ordering of `(bA, cA, dA)`. -/
theorem case3b_three_vertices_double_inside (c : AngleConfig) {a b c' d' : Fin 4}
    (hab : a ≠ b) (hac : a ≠ c') (had : a ≠ d')
    (hbc : b ≠ c') (hbd : b ≠ d') (hcd : c' ≠ d')
    (hBd : c.FailsAt b d') (hCb : c.FailsAt c' b) (hDc : c.FailsAt d' c') : False := by
  have h1 := hBd.2
  have h2 := hCb.2
  have h3 := hDc.2
  rw [c.exteriorAngle_eq hbd.symm had.symm hcd.symm hab.symm hbc hac] at h1
  rw [c.exteriorAngle_eq hbc hab.symm hbd hac.symm hcd had] at h2
  rw [c.exteriorAngle_eq hcd hac.symm hbc.symm had.symm hbd.symm hab] at h3
  have htri_b : c.angle b d' ≤ c.angle b a + c.angle b c' :=
    c.tri_ineq hbd hab.symm hbc had.symm hcd.symm hac
  have htri_c : c.angle c' b ≤ c.angle c' a + c.angle c' d' :=
    c.tri_ineq hbc.symm hac.symm hcd hab.symm hbd had
  have htri_d : c.angle d' c' ≤ c.angle d' a + c.angle d' b :=
    c.tri_ineq hcd.symm had.symm hbd.symm hac.symm hbc.symm hab
  have hsum_a : c.angle b a + c.angle c' a + c.angle d' a = Real.pi :=
    c.angle_add_angle_add_angle_eq_pi hab.symm hac.symm had.symm hbc hbd hcd
  have hsum_b : c.angle a b + c.angle c' b + c.angle d' b = Real.pi :=
    c.angle_add_angle_add_angle_eq_pi hab hbc.symm hbd.symm hac had hcd
  have hsum_c : c.angle a c' + c.angle b c' + c.angle d' c' = Real.pi :=
    c.angle_add_angle_add_angle_eq_pi hac hbc hcd.symm hab had hbd
  have hsum_d : c.angle a d' + c.angle b d' + c.angle c' d' = Real.pi :=
    c.angle_add_angle_add_angle_eq_pi had hbd hcd hab hac hbc
  have hpos_aB : 0 < c.angle a b := c.pos hab
  have hpos_aC : 0 < c.angle a c' := c.pos hac
  have hpos_aD : 0 < c.angle a d' := c.pos had
  rcases le_total (c.angle c' a) (c.angle d' a) with hcdA | hdcA
  · linarith
  · rcases le_total (c.angle d' a) (c.angle b a) with hdbA | hbdA
    · linarith
    · linarith

private lemma fin4_tuple_case3 (y0 y1 y2 y3 : Fin 4)
    (h0 : y0 ≠ 0) (h1 : y1 ≠ 1) (h2 : y2 ≠ 2) (h3 : y3 ≠ 3)
    (himg3 : ({y0, y1, y2, y3} : Finset (Fin 4)).card = 3) :
    ∃ a b c' d' : Fin 4,
      a ≠ b ∧ a ≠ c' ∧ a ≠ d' ∧ b ≠ c' ∧ b ≠ d' ∧ c' ≠ d' ∧
      ((![y0, y1, y2, y3] b = d' ∧ ![y0, y1, y2, y3] d' = b) ∨
        (![y0, y1, y2, y3] b = d' ∧ ![y0, y1, y2, y3] c' = b ∧ ![y0, y1, y2, y3] d' = c')) := by
  fin_cases y0 <;> fin_cases y1 <;> fin_cases y2 <;> fin_cases y3
  all_goals
    try exact absurd rfl h0
    try exact absurd rfl h1
    try exact absurd rfl h2
    try exact absurd rfl h3
    try exact absurd himg3 (by decide)
  all_goals decide

private lemma fin4_derangement_image_case3 {φ : Fin 4 → Fin 4} (hder : ∀ f : Fin 4, φ f ≠ f)
    (hcard : (Finset.univ.image φ).card = 3) :
    ∃ a b c' d' : Fin 4,
      a ≠ b ∧ a ≠ c' ∧ a ≠ d' ∧ b ≠ c' ∧ b ≠ d' ∧ c' ≠ d' ∧
      ((φ b = d' ∧ φ d' = b) ∨ (φ b = d' ∧ φ c' = b ∧ φ d' = c')) := by
  have himg3 : ({φ 0, φ 1, φ 2, φ 3} : Finset (Fin 4)).card = 3 := by
    have huniv : (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} := by decide
    simpa [huniv, Finset.image_insert] using hcard
  have hvec : ∀ i : Fin 4, ![φ 0, φ 1, φ 2, φ 3] i = φ i := fun i ↦ by
    fin_cases i <;> rfl
  simpa only [hvec] using
    fin4_tuple_case3 (φ 0) (φ 1) (φ 2) (φ 3) (hder 0) (hder 1) (hder 2) (hder 3) himg3

/-- **Complete infeasibility theorem for `AngleConfig`**: there is no choice of vertex `φ f` at
which every face `f : Fin 4` fails. -/
theorem not_forall_exists_failsAt (c : AngleConfig) :
    ¬ ∀ f : Fin 4, ∃ v : Fin 4, c.FailsAt f v := by
  intro hall
  choose φ hfail using hall
  have hder : ∀ f : Fin 4, φ f ≠ f := fun f ↦ (hfail f).1
  have hle4 : (Finset.univ.image φ).card ≤ 4 := by
    simpa using Finset.card_image_le (s := (Finset.univ : Finset (Fin 4))) (f := φ)
  have hge2 : 2 ≤ (Finset.univ.image φ).card := by
    have h0mem : φ 0 ∈ Finset.univ.image φ := Finset.mem_image_of_mem φ (Finset.mem_univ 0)
    have h1mem : φ (φ 0) ∈ Finset.univ.image φ :=
      Finset.mem_image_of_mem φ (Finset.mem_univ (φ 0))
    have hne : φ 0 ≠ φ (φ 0) := (hder (φ 0)).symm
    have hsub : ({φ 0, φ (φ 0)} : Finset (Fin 4)) ⊆ Finset.univ.image φ := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hpair : ({φ 0, φ (φ 0)} : Finset (Fin 4)).card = 2 := Finset.card_pair hne
    linarith [Finset.card_le_card hsub]
  interval_cases hcard : (Finset.univ.image φ).card
  · rw [Finset.card_eq_two] at hcard
    rcases hcard with ⟨a, b, hab, himg_eq⟩
    refine c.case2_two_vertices hfail hab fun f ↦ ?_
    have hf : φ f ∈ ({a, b} : Finset (Fin 4)) := by
      rw [← himg_eq]
      exact Finset.mem_image_of_mem φ (Finset.mem_univ f)
    simpa using hf
  · obtain ⟨a, b, c', d', hab, hac, had, hbc, hbd, hcd, hcases⟩ :=
      fin4_derangement_image_case3 hder hcard
    rcases hcases with ⟨hBd, hDb⟩ | ⟨hBd, hCb, hDc⟩
    · refine c.case3a_three_vertices_double_outside hab hac had hbc hbd hcd ?_ ?_
      · simpa [hBd] using hfail b
      · simpa [hDb] using hfail d'
    · refine c.case3b_three_vertices_double_inside hab hac had hbc hbd hcd ?_ ?_ ?_
      · simpa [hBd] using hfail b
      · simpa [hCb] using hfail c'
      · simpa [hDc] using hfail d'
  · have hinj : Set.InjOn φ (Finset.univ : Finset (Fin 4)) :=
      Finset.card_image_iff.mp (by simpa using hcard)
    have hbij : Function.Bijective φ :=
      (Fintype.bijective_iff_injective_and_card φ).mpr
        ⟨fun x y hxy ↦ hinj (Finset.mem_univ x) (Finset.mem_univ y) hxy, rfl⟩
    exact c.case1_four_vertices hfail hbij

end AngleConfig

section

variable {V : Type*} {P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MetricSpace P] [NormedAddTorsor V P]

/-- The `AngleConfig` induced by a nondegenerate Euclidean tetrahedron
`T : Affine.Simplex ℝ P 3`. -/
noncomputable def AngleConfig.ofTetrahedron (T : Affine.Simplex ℝ P 3) : AngleConfig where
  angle := faceAngle T
  pos hvf := faceAngle_pos T hvf
  face_sum f := sum_faceAngle_face T f
  tri_ineq hvf₁ hvf₂ hvf₃ h12 h13 h23 :=
    le_of_lt (faceAngle_lt_faceAngle_add_faceAngle T hvf₁ hvf₂ hvf₃ h12 h13 h23)

@[simp]
theorem AngleConfig.ofTetrahedron_angle (T : Affine.Simplex ℝ P 3) :
    (AngleConfig.ofTetrahedron T).angle = faceAngle T := by
  rw [AngleConfig.ofTetrahedron]

@[simp]
theorem AngleConfig.ofTetrahedron_vertexCurvature (T : Affine.Simplex ℝ P 3) :
    (AngleConfig.ofTetrahedron T).vertexCurvature =
      Papers.arxiv_2109_07444.vertexCurvature T := by
  ext v
  rw [AngleConfig.vertexCurvature, vertexCurvature_def, AngleConfig.ofTetrahedron_angle]

@[simp]
theorem AngleConfig.ofTetrahedron_exteriorAngle (T : Affine.Simplex ℝ P 3) :
    (AngleConfig.ofTetrahedron T).exteriorAngle =
      Papers.arxiv_2109_07444.exteriorAngle T := by
  ext f v
  rw [AngleConfig.exteriorAngle, exteriorAngle_def, AngleConfig.ofTetrahedron_angle]

@[simp]
theorem AngleConfig.ofTetrahedron_failsAt_iff (T : Affine.Simplex ℝ P 3) (f v : Fin 4) :
    (AngleConfig.ofTetrahedron T).FailsAt f v ↔ FaceFailsAt T f v := by
  rw [AngleConfig.FailsAt, faceFailsAt_iff, AngleConfig.ofTetrahedron_exteriorAngle]

/-- It is impossible for all four faces of a Euclidean tetrahedron `T` to fail at vertices. -/
theorem not_forall_exists_faceFailsAt (T : Affine.Simplex ℝ P 3) :
    ¬ ∀ f : Fin 4, ∃ v : Fin 4, FaceFailsAt T f v := by
  simpa using (AngleConfig.ofTetrahedron T).not_forall_exists_failsAt

/-- **Main Theorem (Theorem 1)**: every Euclidean tetrahedron `T` has at least one face `f`
whose boundary `∂F` is a simple, closed 3-vertex quasigeodesic (passing through the three
vertices of `f`). -/
theorem exists_faceBoundaryQuasigeodesic (T : Affine.Simplex ℝ P 3) :
    ∃ f : Fin 4, IsFaceBoundaryQuasigeodesic T f := by
  have h := not_forall_exists_faceFailsAt T
  push Not at h
  obtain ⟨f, hf⟩ := h
  exact ⟨f, (isFaceBoundaryQuasigeodesic_iff_not_exists_faceFailsAt T f).mpr (by simpa using hf)⟩

/-- **Equivalent angle formulation of Theorem 1**: every Euclidean tetrahedron `T` has at least
one face `f` such that at each vertex `v ≠ f` of `f`, the exterior angle (sum of the two
incident face angles outside `f`) is at most `π`. -/
theorem exists_face_forall_exteriorAngle_le_pi (T : Affine.Simplex ℝ P 3) :
    ∃ f : Fin 4, ∀ v : Fin 4, v ≠ f → exteriorAngle T f v ≤ Real.pi := by
  obtain ⟨f, hf⟩ := exists_faceBoundaryQuasigeodesic T
  exact ⟨f, (isFaceBoundaryQuasigeodesic_iff_forall_exteriorAngle_le_pi T f).mp hf⟩

end

end Papers.arxiv_2109_07444

end
