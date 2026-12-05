module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Salkinder, "$n \times n \times n$
   Rubik's Cubes and God's Number", arXiv:2112.08602, https://arxiv.org/abs/2112.08602. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_08602.GroupOrder
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Physically Distinct Configurations and God's Number

This module formalizes Section 4 (`main.tex:1026-1075`) of Daniel
Salkinder, *"$n \times n \times n$ Rubik's Cubes and God's Number"* (`arXiv:2112.08602`):

- Transitive left action of `CubeGroup n` on `PhysConfig n` (`|\mathcal{S}_{\mathrm{phys}}
  \backslash \mathbf{G}| = 1`, `main.tex:1029-1042`).
- **Theorem 19** (`card_stabilizer_physConfig_odd`, `card_stabilizer_physConfig_even`): exact
  stabilizer cardinalities $|\mathbf{G}_s|$ for every reachable physical state $s \in
  \mathcal{S}_{\mathrm{phys}}$ (`main.tex:1044-1050`).
- **Corollary 5** (`card_physConfig_odd`) and **Corollary 6** (`card_physConfig_even`): exact
  counts $|\mathcal{S}_{\mathrm{phys}}|$ of physically distinct valid configurations with exact
  $(24^6)^m$ divisibility (`main.tex:1052-1058`).
- Symmetric quarter-turn basic move set `quarterTurnSymSet n` of size $\le 6n$, minimum solve
  length `solveDist n`, God's Number `godsNumber n`, explicit logarithmic lower bounds
  (`main.tex:1065-1071`), and **Theorem 20** (`godsNumber_asymptotic_lower_bound`,
  $\Omega(n^2 / \log n)$ as $n \to \infty$, `main.tex:1060-1062`).
-/

public section

namespace Papers.arxiv_2112_08602

namespace RubiksCube

open scoped Asymptotics

/-! ### Section 4: Transitive Action on `PhysConfig n` and Stabilizers $\mathbf{G}_s$ -/

/-- Left action of `CubeGroup n` on `PhysConfig n` (`main.tex:1029-1034`). -/
noncomputable scoped instance instMulActionCubeGroupPhysConfig (n : ℕ) :
    MulAction (CubeGroup n) (PhysConfig n) :=
  inferInstanceAs (MulAction (CubeGroup n) (MulAction.orbit (CubeGroup n) (solvedColoring n)))

/-- Transitivity of the `CubeGroup n` action on `PhysConfig n` (`main.tex:1042`). -/
noncomputable scoped instance instIsPretransitiveCubeGroupPhysConfig (n : ℕ) :
    MulAction.IsPretransitive (CubeGroup n) (PhysConfig n) :=
  inferInstanceAs
    (MulAction.IsPretransitive (CubeGroup n) (MulAction.orbit (CubeGroup n) (solvedColoring n)))

/-- Explicit transitivity witness: for any two valid physical configurations $s_1, s_2 \in
\mathcal{S}_{\mathrm{phys}}(n)$, there exists $g \in \mathbf{G}_n$ with $g \cdot s_1 = s_2$
(`main.tex:1042`). -/
theorem exists_cubeGroup_smul_physConfig (n : ℕ) (s₁ s₂ : PhysConfig n) :
    ∃ g : CubeGroup n, g • s₁ = s₂ :=
  MulAction.exists_smul_eq (CubeGroup n) s₁ s₂

/-- Orbit quotient $\mathcal{S}_{\mathrm{phys}}(n) \backslash \mathbf{G}_n$ of `PhysConfig n`
under the left action of `CubeGroup n`. -/
abbrev PhysOrbitQuotient (n : ℕ) : Type :=
  Quotient (MulAction.orbitRel (CubeGroup n) (PhysConfig n))

/-- Scoped typeclass instance `instFintypePhysOrbitQuotient`. -/
noncomputable scoped instance instFintypePhysOrbitQuotient (n : ℕ) :
    Fintype (PhysOrbitQuotient n) :=
  Fintype.ofFinite (Quotient (MulAction.orbitRel (CubeGroup n) (PhysConfig n)))

/-- Because `CubeGroup n` acts transitively on the nonempty space `PhysConfig n`, the orbit space
$\mathcal{S}_{\mathrm{phys}} \backslash \mathbf{G}$ has exact cardinality $1$ (`main.tex:1042`). -/
theorem card_orbits_physConfig_eq_one (n : ℕ) :
    Fintype.card (PhysOrbitQuotient n) = 1 := by
  let s₀ : PhysConfig n := ⟨solvedColoring n, ⟨1, one_smul _ _⟩⟩
  have huniq : Unique (PhysOrbitQuotient n) :=
    { default := Quotient.mk'' s₀
      uniq := fun q ↦ by
        induction q using Quotient.inductionOn' with
        | h s =>
          exact Quotient.sound' (s₁ := MulAction.orbitRel (CubeGroup n) (PhysConfig n))
            (MulAction.exists_smul_eq (CubeGroup n) s₀ s) }
  exact Fintype.card_unique

/-- For any $s \in \mathcal{S}_{\mathrm{phys}}(n)$, the stabilizer of $s$ in `CubeGroup n` has the
same cardinality as the stabilizer of `solvedColoring n`. -/
theorem card_stabilizer_physConfig_eq_solved (n : ℕ) (s : PhysConfig n) :
    Fintype.card (MulAction.stabilizer (CubeGroup n) s) =
      Fintype.card (MulAction.stabilizer (CubeGroup n) (solvedColoring n)) := by
  obtain ⟨g₀, hg₀⟩ := s.2
  let e : MulAction.stabilizer (CubeGroup n) s ≃
      MulAction.stabilizer (CubeGroup n) (solvedColoring n) :=
    { toFun := fun ⟨g, hg⟩ ↦ ⟨g₀⁻¹ * g * g₀, by
        rw [MulAction.mem_stabilizer_iff] at hg ⊢
        have hg' : g • s.1 = s.1 := congrArg Subtype.val hg
        rw [← hg₀] at hg'
        rw [mul_smul, mul_smul, hg', inv_smul_smul]⟩
      invFun := fun ⟨h, hh⟩ ↦ ⟨g₀ * h * g₀⁻¹, by
        rw [MulAction.mem_stabilizer_iff] at hh ⊢
        apply Subtype.ext
        change (g₀ * h * g₀⁻¹) • s.1 = s.1
        rw [← hg₀, mul_smul, mul_smul, inv_smul_smul, hh]⟩
      left_inv := fun ⟨g, _⟩ ↦ Subtype.ext (by group)
      right_inv := fun ⟨h, _⟩ ↦ Subtype.ext (by group) }
  exact Fintype.card_congr e

private lemma cornerStickerFace_stabilizer_rigidity :
    ∀ (c₁ c₂ : CornerPos) (d : ZMod 3),
      (∀ o : ZMod 3, cornerStickerFace (c₂, o + d) = cornerStickerFace (c₁, o)) →
      c₂ = c₁ ∧ d = 0 := by
  decide

private lemma singleEdgeStickerFace_stabilizer_rigidity :
    ∀ (e₁ e₂ : SingleEdgePos) (d : ZMod 2),
      (∀ o : ZMod 2, singleEdgeStickerFace (e₂, o + d) = singleEdgeStickerFace (e₁, o)) →
      e₂ = e₁ ∧ d = 0 := by
  decide

private lemma coupledEdgeStickerFace_stabilizer_rigidity :
    ∀ e₁ e₂ : CoupledEdgePos,
      (∀ o : ZMod 2, coupledEdgeStickerFace (e₂, o) = coupledEdgeStickerFace (e₁, o)) →
      e₂ = e₁ := by
  decide

/-- Monoid embedding of face-preserving center permutations `(Face → Perm (Fin 4))` into
`Perm (Face × Fin 4)`. -/
def facePreservingCenterPerm : (Face → Equiv.Perm (Fin 4)) →* Equiv.Perm (Face × Fin 4) where
  toFun φ :=
    { toFun := fun p ↦ (p.1, φ p.1 p.2)
      invFun := fun p ↦ (p.1, (φ p.1)⁻¹ p.2)
      left_inv := fun p ↦ by simp
      right_inv := fun p ↦ by simp }
  map_one' := by
    apply Equiv.Perm.ext
    intro p
    rfl
  map_mul' _ _ := by
    apply Equiv.Perm.ext
    intro p
    rfl

theorem facePreservingCenterPerm_injective : Function.Injective facePreservingCenterPerm := by
  intro φ₁ φ₂ h
  funext f
  apply Equiv.Perm.ext
  intro q
  exact congrArg Prod.snd (Equiv.Perm.congr_fun h (f, q))

/-- Extracts the per-face `Perm (Fin 4)` family from a face-preserving `Perm (Face × Fin 4)`. -/
def extractFacePreserving (ρ : Equiv.Perm (Face × Fin 4))
    (h : ∀ p : Face × Fin 4, (ρ p).1 = p.1) : Face → Equiv.Perm (Fin 4) := fun f ↦
  have hinv : ∀ p : Face × Fin 4, (ρ⁻¹ p).1 = p.1 := fun p ↦ by
    have hp := h (ρ⁻¹ p)
    simp at hp
    exact hp.symm
  { toFun := fun q ↦ (ρ (f, q)).2
    invFun := fun q ↦ (ρ⁻¹ (f, q)).2
    left_inv := fun q ↦ by
      have heq : (f, (ρ (f, q)).2) = ρ (f, q) := Prod.ext (h (f, q)).symm rfl
      dsimp only
      rw [heq]
      simp
    right_inv := fun q ↦ by
      have heq : (f, (ρ⁻¹ (f, q)).2) = ρ⁻¹ (f, q) := Prod.ext (hinv (f, q)).symm rfl
      dsimp only
      rw [heq]
      simp }

theorem facePreservingCenterPerm_extract (ρ : Equiv.Perm (Face × Fin 4))
    (h : ∀ p : Face × Fin 4, (ρ p).1 = p.1) :
    facePreservingCenterPerm (extractFacePreserving ρ h) = ρ := by
  apply Equiv.Perm.ext
  intro ⟨f, q⟩
  exact Prod.ext (h (f, q)).symm rfl

theorem mem_range_facePreservingCenterPerm_iff (ρ : Equiv.Perm (Face × Fin 4)) :
    ρ ∈ facePreservingCenterPerm.range ↔ ∀ p : Face × Fin 4, (ρ p).1 = p.1 :=
  ⟨by rintro ⟨φ, rfl⟩ _; rfl,
    fun h ↦ ⟨extractFacePreserving ρ h, facePreservingCenterPerm_extract ρ h⟩⟩

/-- Exact Lagrange divisibility $24^6 \mid 24!$ induced by `facePreservingCenterPerm`. -/
theorem pow_six_24_dvd_factorial_24 : 24 ^ 6 ∣ Nat.factorial 24 := by
  have hsub := Subgroup.card_subgroup_dvd_card facePreservingCenterPerm.range
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hsub
  have hdom : Fintype.card facePreservingCenterPerm.range = 24 ^ 6 := by
    let e := mulEquivRangeOfInjective facePreservingCenterPerm facePreservingCenterPerm_injective
    rw [Fintype.card_congr e.symm.toEquiv, Fintype.card_fun, Face.card_face, Fintype.card_perm,
      Fintype.card_fin]
    decide
  have hcod : Fintype.card (Equiv.Perm (Face × Fin 4)) = Nat.factorial 24 := by
    rw [Fintype.card_perm, Fintype.card_prod, Face.card_face, Fintype.card_fin]
  rwa [hdom, hcod] at hsub

/-- Type of even face-preserving permutations on a 24-sticker center orbit (`4!^6 / 2`). -/
@[expose] def EvenFacePreservingCenter : Type :=
  { φ : Face → Equiv.Perm (Fin 4) // Equiv.Perm.sign (facePreservingCenterPerm φ) = 1 }

/-- Scoped typeclass instance `instFintypeEvenFacePreservingCenter`. -/
scoped instance instFintypeEvenFacePreservingCenter : Fintype EvenFacePreservingCenter :=
  Subtype.fintype _

theorem card_evenFacePreservingCenter :
    Fintype.card EvenFacePreservingCenter = 24 ^ 6 / 2 := by
  let φ₀ : Face → Equiv.Perm (Fin 4) := Pi.mulSingle .F (Equiv.swap 0 1)
  have hφ₀_eq : facePreservingCenterPerm φ₀ = Equiv.swap (.F, 0) (.F, 1) := by
    apply Equiv.Perm.ext
    intro ⟨f, q⟩
    cases f
    all_goals fin_cases q
    all_goals decide
  have hφ₀_sign : Equiv.Perm.sign (facePreservingCenterPerm φ₀) = -1 := by
    rw [hφ₀_eq]
    exact Equiv.Perm.sign_swap (by decide)
  let e : Bool × EvenFacePreservingCenter ≃ (Face → Equiv.Perm (Fin 4)) :=
    { toFun := fun ⟨b, φ⟩ ↦ if b then φ.1 else φ.1 * φ₀
      invFun := fun ψ ↦
        if h : Equiv.Perm.sign (facePreservingCenterPerm ψ) = 1 then
          (true, ⟨ψ, h⟩)
        else
          (false, ⟨ψ * φ₀⁻¹, by
            have h' : Equiv.Perm.sign (facePreservingCenterPerm ψ) = -1 :=
              (Int.units_eq_one_or _).resolve_left h
            rw [map_mul, map_inv, map_mul, map_inv, h', hφ₀_sign]
            decide⟩)
      left_inv := fun ⟨b, φ⟩ ↦ by
        cases b
        · have hneg : ¬ Equiv.Perm.sign (facePreservingCenterPerm (φ.1 * φ₀)) = 1 := by
            rw [map_mul, map_mul, φ.2, hφ₀_sign]
            decide
          simp only [Bool.false_eq_true, ↓reduceIte]
          simp only [hneg, ↓reduceDIte]
          exact Prod.ext rfl (Subtype.ext (mul_inv_cancel_right φ.1 φ₀))
        · simp only [↓reduceIte, φ.2, ↓reduceDIte]
          rfl
      right_inv := fun ψ ↦ by
        by_cases h : Equiv.Perm.sign (facePreservingCenterPerm ψ) = 1
        · simp [h]
        · simp [h] }
  have h2 : 2 * Fintype.card EvenFacePreservingCenter = 24 ^ 6 := by
    calc 2 * Fintype.card EvenFacePreservingCenter
        = Fintype.card (Bool × EvenFacePreservingCenter) := by
          rw [Fintype.card_prod, Fintype.card_bool]
      _ = Fintype.card (Face → Equiv.Perm (Fin 4)) := Fintype.card_congr e
      _ = 24 ^ 6 := by
          rw [Fintype.card_fun, Face.card_face, Fintype.card_perm, Fintype.card_fin]
          decide
  rw [← h2, Nat.mul_div_cancel_left _ (by decide)]

private lemma mem_stabilizer_solvedColoring_iff {n : ℕ} (g : CubeGroup n) :
    g ∈ MulAction.stabilizer (CubeGroup n) (solvedColoring n) ↔
      ∀ st : Sticker n, (g.1 st).norm = st.norm := by
  rw [MulAction.mem_stabilizer_iff]
  refine ⟨fun h st ↦ ?_, fun h ↦ ?_⟩
  · have hst := congrFun h (g.1 st)
    simp only [cubeGroup_smul_coloring, solvedColoring_apply] at hst
    have hinv : g.1⁻¹ (g.1 st) = st := by simp
    rw [hinv] at hst
    exact hst.symm
  · funext st
    simp only [cubeGroup_smul_coloring, solvedColoring_apply]
    have hst := h (g.1⁻¹ st)
    have hinv : g.1 (g.1⁻¹ st) = st := by simp
    rw [hinv] at hst
    exact hst.symm

/-- Exact bijection identifying the stabilizer of `solvedColoring n` in `CubeGroup n` (`2 ≤ n`)
with even face-preserving permutations across all center-corner and center-edge orbits
(`main.tex:1048-1050`). -/
noncomputable def stabilizerSolvedEquiv {n : ℕ} (hn : 2 ≤ n) :
    MulAction.stabilizer (CubeGroup n) (solvedColoring n) ≃
      (CoupledSliceIdx n → EvenFacePreservingCenter) ×
        (CenterEdgeOrbitIdx n → EvenFacePreservingCenter) := by
  let forward (g : MulAction.stabilizer (CubeGroup n) (solvedColoring n)) :
      (CoupledSliceIdx n → EvenFacePreservingCenter) ×
        (CenterEdgeOrbitIdx n → EvenFacePreservingCenter) := by
    let gc : ConfigGroup n := ⟨g.1.1, cubeGroup_le_configGroup n g.1.2⟩
    let t := configTupleOf hn gc
    have hnorm := (mem_stabilizer_solvedColoring_iff g.1).mp g.2
    have hgt : g.1.1 = orbitTupleToStickerPerm hn t :=
      (orbitTupleToStickerPerm_configTupleOf hn gc).symm
    have horb : ∀ x : OrbitSticker n,
        (orbitToSticker hn (orbitTupleToOrbitPerm n t x)).norm = (orbitToSticker hn x).norm := by
      intro x
      have hx := hnorm (orbitToSticker hn x)
      rw [hgt, orbitTupleToStickerPerm_apply, orbitPermEquiv_apply,
        stickerToOrbit_orbitToSticker] at hx
      exact hx
    have ht1_right : t.1.right = 1 := by
      apply Equiv.Perm.ext
      intro c
      refine (cornerStickerFace_stabilizer_rigidity c (t.1.right c)
        (Multiplicative.toAdd (t.1.left (t.1.right c))) fun o ↦ ?_).1
      have ho := horb (.corner (c, o))
      simp only [orbitTupleToOrbitPerm_corner, wreathToStickerPerm_apply,
        orbitToSticker_corner_norm] at ho
      exact ho
    have ht3_right : ∀ i : CoupledSliceIdx n, (t.2.2.1 i).right = 1 := fun i ↦ by
      have hyi : (t.2.2.1 i).left = 1 :=
        (coupledEdgeOrient_eq_zero_iff hn i gc).mp ((cubeGroup_invariants hn g.1.2).2.2.2 i)
      apply Equiv.Perm.ext
      intro e
      refine coupledEdgeStickerFace_stabilizer_rigidity e ((t.2.2.1 i).right e) fun o ↦ ?_
      have ho := horb (.coupledEdge i (e, o))
      simp only [orbitTupleToOrbitPerm_coupledEdge, wreathToStickerPerm_apply,
        orbitToSticker_coupledEdge_norm, hyi, Pi.one_apply, toAdd_one, add_zero] at ho
      exact ho
    have hinv := cubeGroup_invariants hn g.1.2
    have hcc_fp : ∀ (i : CoupledSliceIdx n) (p : Face × Fin 4),
        (t.2.2.2.1 i p).1 = p.1 := fun i p ↦ by
      have ho := horb (.centerCorner i p)
      simp only [orbitTupleToOrbitPerm_centerCorner, orbitToSticker_centerCorner_norm] at ho
      exact ho
    have hce_fp : ∀ (p : CenterEdgeOrbitIdx n) (q : Face × Fin 4),
        (t.2.2.2.2 p q).1 = q.1 := fun p q ↦ by
      have ho := horb (.centerEdge p q)
      simp only [orbitTupleToOrbitPerm_centerEdge, orbitToSticker_centerEdge_norm] at ho
      exact ho
    refine (fun i ↦ ⟨extractFacePreserving (t.2.2.2.1 i) (hcc_fp i), ?_⟩,
      fun p ↦ ⟨extractFacePreserving (t.2.2.2.2 p) (hce_fp p), ?_⟩)
    · rw [facePreservingCenterPerm_extract]
      have h1 := (hinv.1 i).symm
      rw [cornerPermHom_apply, centerCornerPermHom_apply] at h1
      change Equiv.Perm.sign (t.2.2.2.1 i) = 1
      rw [h1, ht1_right, map_one]
    · rw [facePreservingCenterPerm_extract]
      have h2 := hinv.2.1 p
      have hsj : coupledSliceSignHom hn p.1.2 gc = 1 := by
        by_cases hj : p.1.2.1.1 < n / 2
        · let ic : CoupledSliceIdx n := ⟨⟨p.1.2.1.1, hj⟩, p.1.2.2⟩
          rw [coupledSliceSignHom_apply_lt hn p.1.2 hj gc, coupledEdgePermHom_apply hn ic gc]
          change Equiv.Perm.sign ((t.2.2.1 ic).right) = 1
          rw [ht3_right ic, map_one]
        · exact coupledSliceSignHom_apply_not_lt hn p.1.2 hj gc
      rw [centerEdgePermHom_apply, cornerPermHom_apply, coupledEdgePermHom_apply, hsj] at h2
      change Equiv.Perm.sign (t.2.2.2.2 p) = 1
      rw [h2, ht1_right, ht3_right p.1.1]
      simp
  let backward (pair : (CoupledSliceIdx n → EvenFacePreservingCenter) ×
        (CenterEdgeOrbitIdx n → EvenFacePreservingCenter)) :
      MulAction.stabilizer (CubeGroup n) (solvedColoring n) := by
    let t : OrbitConfigTuple n :=
      (1, 1, 1, fun i ↦ facePreservingCenterPerm (pair.1 i).1,
        fun p ↦ facePreservingCenterPerm (pair.2 p).1)
    let gc : ConfigGroup n := orbitConfigTupleMulEquiv hn t
    have hcfg : configTupleOf hn gc = t := configTupleOf_orbitConfigTuple hn t
    have hmem : gc.1 ∈ CubeGroup n := by
      rcases Nat.even_or_odd n with heven | hodd
      · refine firstLaw_sufficient_even hn heven gc ⟨fun i ↦ ?_, fun p ↦ ?_, ?_, fun i ↦ ?_⟩
        · rw [cornerPermHom_apply, centerCornerPermHom_apply, hcfg]
          exact ((pair.1 i).2.trans (by simp [t])).symm
        · have hce_all : ∀ ic : CoupledSliceIdx n,
              Equiv.Perm.sign (coupledEdgePermHom hn ic gc) = 1 := fun ic ↦ by
            rw [coupledEdgePermHom_apply hn ic gc, hcfg]
            rfl
          have hced : Equiv.Perm.sign (centerEdgePermHom hn p gc) = 1 := by
            rw [centerEdgePermHom_apply hn p gc, hcfg]
            exact (pair.2 p).2
          have hcrn : Equiv.Perm.sign (cornerPermHom hn gc) = 1 := by
            rw [cornerPermHom_apply hn gc, hcfg]
            rfl
          exact hced.trans
            (congrArg₂ (· * ·) (congrArg₂ (· * ·) hcrn (hce_all _)) (hce_all _)).symm
        · rw [cornerOrient_def, hcfg]
          simp [t]
        · rw [coupledEdgeOrient_eq_zero_iff, hcfg]
          rfl
      · have h3n : 3 ≤ n := by obtain ⟨m, rfl⟩ := hodd; omega
        refine firstLaw_sufficient_odd h3n hodd gc ⟨?_, fun i ↦ ?_, fun p ↦ ?_, ?_, ?_, fun i ↦ ?_⟩
        · rw [cornerPermHom_apply, singleEdgePermHom_apply, hcfg]
          simp [t]
        · rw [cornerPermHom_apply, centerCornerPermHom_apply, hcfg]
          exact ((pair.1 i).2.trans (by simp [t])).symm
        · have hsj : coupledSliceSignHom hn p.1.2 gc = 1 := by
            rw [coupledSliceSignHom_orbitTuple hn t p.1.2]
            split_ifs
            all_goals rfl
          rw [hsj, centerEdgePermHom_apply, cornerPermHom_apply, coupledEdgePermHom_apply, hcfg]
          simpa [t] using (pair.2 p).2
        · rw [cornerOrient_def, hcfg]
          simp [t]
        · rw [singleEdgeOrient_def, hcfg]
          simp [t]
        · rw [coupledEdgeOrient_eq_zero_iff, hcfg]
          rfl
    refine ⟨⟨gc.1, hmem⟩, (mem_stabilizer_solvedColoring_iff _).mpr fun st ↦ ?_⟩
    rw [← orbitToSticker_stickerToOrbit hn st]
    change (orbitTupleToStickerPerm hn t (orbitToSticker hn (stickerToOrbit hn st))).norm = _
    rw [orbitTupleToStickerPerm_apply, orbitPermEquiv_apply, stickerToOrbit_orbitToSticker]
    cases stickerToOrbit hn st with
    | corner s => simp [t]
    | singleEdge hodd s => simp [t]
    | coupledEdge i s => simp [t]
    | centerCorner i p =>
      simp only [t, orbitTupleToOrbitPerm_centerCorner, orbitToSticker_centerCorner_norm]
      rfl
    | centerEdge p q =>
      simp only [t, orbitTupleToOrbitPerm_centerEdge, orbitToSticker_centerEdge_norm]
      rfl
    | fixedCenter hodd f => simp [t]
  exact
    { toFun := forward
      invFun := backward
      left_inv := fun g ↦ by
        apply Subtype.ext
        apply Subtype.ext
        let gc : ConfigGroup n := ⟨g.1.1, cubeGroup_le_configGroup n g.1.2⟩
        let t := configTupleOf hn gc
        have hnorm := (mem_stabilizer_solvedColoring_iff g.1).mp g.2
        have hgt : g.1.1 = orbitTupleToStickerPerm hn t :=
          (orbitTupleToStickerPerm_configTupleOf hn gc).symm
        have horb : ∀ x : OrbitSticker n,
            (orbitToSticker hn (orbitTupleToOrbitPerm n t x)).norm =
              (orbitToSticker hn x).norm := by
          intro x
          have hx := hnorm (orbitToSticker hn x)
          rw [hgt, orbitTupleToStickerPerm_apply, orbitPermEquiv_apply,
            stickerToOrbit_orbitToSticker] at hx
          exact hx
        have ht1 : t.1 = 1 := by
          have hr : ∀ c : CornerPos,
              t.1.right c = c ∧ Multiplicative.toAdd (t.1.left (t.1.right c)) = 0 := fun c ↦
            cornerStickerFace_stabilizer_rigidity c (t.1.right c)
              (Multiplicative.toAdd (t.1.left (t.1.right c))) fun o ↦ by
                have ho := horb (.corner (c, o))
                simp only [orbitTupleToOrbitPerm_corner, wreathToStickerPerm_apply,
                  orbitToSticker_corner_norm] at ho
                exact ho
          have hright : t.1.right = 1 := Equiv.Perm.ext fun c ↦ (hr c).1
          refine SemidirectProduct.ext (funext fun c ↦ ?_) hright
          have hl := (hr c).2
          rw [hright] at hl
          exact Multiplicative.toAdd.injective hl
        have ht2 : t.2.1 = 1 := by
          funext ⟨u, hodd⟩
          fin_cases u
          let w := t.2.1 ⟨0, hodd⟩
          have hr : ∀ e : SingleEdgePos,
              w.right e = e ∧ Multiplicative.toAdd (w.left (w.right e)) = 0 := fun e ↦
            singleEdgeStickerFace_stabilizer_rigidity e (w.right e)
              (Multiplicative.toAdd (w.left (w.right e))) fun o ↦ by
                have ho := horb (.singleEdge hodd (e, o))
                simp only [orbitTupleToOrbitPerm_singleEdge, wreathToStickerPerm_apply,
                  orbitToSticker_singleEdge_norm] at ho
                exact ho
          have hright : w.right = 1 := Equiv.Perm.ext fun e ↦ (hr e).1
          refine SemidirectProduct.ext (funext fun e ↦ ?_) hright
          have hl := (hr e).2
          rw [hright] at hl
          exact Multiplicative.toAdd.injective hl
        have ht3 : t.2.2.1 = 1 := by
          funext i
          have hyi : (t.2.2.1 i).left = 1 :=
            (coupledEdgeOrient_eq_zero_iff hn i gc).mp ((cubeGroup_invariants hn g.1.2).2.2.2 i)
          refine SemidirectProduct.ext hyi (Equiv.Perm.ext fun e ↦ ?_)
          refine coupledEdgeStickerFace_stabilizer_rigidity e ((t.2.2.1 i).right e) fun o ↦ ?_
          have ho := horb (.coupledEdge i (e, o))
          simp only [orbitTupleToOrbitPerm_coupledEdge, wreathToStickerPerm_apply,
            orbitToSticker_coupledEdge_norm, hyi, Pi.one_apply, toAdd_one, add_zero] at ho
          exact ho
        change orbitTupleToStickerPerm hn _ = g.1.1
        rw [hgt]
        apply congrArg (orbitTupleToStickerPerm hn)
        refine Prod.ext ht1.symm (Prod.ext ht2.symm (Prod.ext ht3.symm (Prod.ext ?_ ?_)))
        · funext i
          dsimp only [forward, backward]
          rw [facePreservingCenterPerm_extract]
        · funext p
          dsimp only [forward, backward]
          rw [facePreservingCenterPerm_extract]
      right_inv := fun pair ↦ by
        let t : OrbitConfigTuple n :=
          (1, 1, 1, fun i ↦ facePreservingCenterPerm (pair.1 i).1,
            fun p ↦ facePreservingCenterPerm (pair.2 p).1)
        have hcfg : configTupleOf hn (orbitConfigTupleMulEquiv hn t) = t :=
          configTupleOf_orbitConfigTuple hn t
        refine Prod.ext (funext fun i ↦ Subtype.ext ?_) (funext fun p ↦ Subtype.ext ?_)
        · apply facePreservingCenterPerm_injective
          dsimp only [forward, backward]
          rw [facePreservingCenterPerm_extract, hcfg]
        · apply facePreservingCenterPerm_injective
          dsimp only [forward, backward]
          rw [facePreservingCenterPerm_extract, hcfg] }

/-- **Theorem 19 (odd case)** (`main.tex:1044-1046`): for odd $n \ge 3$ and every physical state
$s \in \mathcal{S}_{\mathrm{phys}}(n)$,
$|\mathbf{G}_s|_{\mathrm{odd}} = (24^6 / 2)^{(n-3)(n-1)/4}$. -/
theorem card_stabilizer_physConfig_odd {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) (s : PhysConfig n) :
    Fintype.card (MulAction.stabilizer (CubeGroup n) s) =
      (24 ^ 6 / 2) ^ ((n - 3) * (n - 1) / 4) := by
  have h2n : 2 ≤ n := by omega
  rw [card_stabilizer_physConfig_eq_solved, Fintype.card_congr (stabilizerSolvedEquiv h2n)]
  simp only [Fintype.card_prod, Fintype.card_fun, card_evenFacePreservingCenter,
    card_coupledSliceIdx_odd hodd hn, card_centerEdgeOrbitIdx_odd hodd hn, ← pow_add]
  congr 1
  obtain ⟨m, rfl⟩ := hodd
  have hm_ge : 1 ≤ m := by omega
  rcases Nat.exists_eq_add_of_le hm_ge with ⟨k, rfl⟩
  have h1 : (2 * (1 + k) + 1 - 3) / 2 = k := by omega
  have h2 : (2 * (1 + k) + 1 - 3) ^ 2 / 4 = k ^ 2 := by
    have hs : 2 * (1 + k) + 1 - 3 = 2 * k := by omega
    rw [hs, show (2 * k) ^ 2 = 4 * k ^ 2 by ring, Nat.mul_div_cancel_left _ (by decide)]
  have h3 : (2 * (1 + k) + 1 - 3) * (2 * (1 + k) + 1 - 1) / 4 = k + k ^ 2 := by
    have hs1 : 2 * (1 + k) + 1 - 3 = 2 * k := by omega
    have hs2 : 2 * (1 + k) + 1 - 1 = 2 * (k + 1) := by omega
    rw [hs1, hs2, show 2 * k * (2 * (k + 1)) = 4 * (k + k ^ 2) by ring,
      Nat.mul_div_cancel_left _ (by decide)]
  rw [h1, h2, h3]

/-- **Theorem 19 (even case)** (`main.tex:1044-1046`): for even $n \ge 2$ and every physical state
$s \in \mathcal{S}_{\mathrm{phys}}(n)$,
$|\mathbf{G}_s|_{\mathrm{even}} = (24^6 / 2)^{(n-2)^2/4}$. -/
theorem card_stabilizer_physConfig_even {n : ℕ} (hn : 2 ≤ n) (heven : Even n) (s : PhysConfig n) :
    Fintype.card (MulAction.stabilizer (CubeGroup n) s) =
      (24 ^ 6 / 2) ^ ((n - 2) ^ 2 / 4) := by
  rw [card_stabilizer_physConfig_eq_solved, Fintype.card_congr (stabilizerSolvedEquiv hn)]
  simp only [Fintype.card_prod, Fintype.card_fun, card_evenFacePreservingCenter,
    card_coupledSliceIdx_even heven hn, card_centerEdgeOrbitIdx_even heven hn, ← pow_add]
  congr 1
  rw [even_center_orbit_sum hn heven]
  obtain ⟨m, rfl⟩ := heven
  have hs : m + m - 2 = 2 * (m - 1) := by omega
  rw [hs, show 2 * (m - 1) / 2 = m - 1 by omega,
    show (2 * (m - 1)) ^ 2 = 4 * (m - 1) ^ 2 by ring,
    Nat.mul_div_cancel_left _ (by decide)]

/-! ### Section 4: Number of Physically Distinct Configurations (Corollaries 5 and 6) -/

private lemma card_physConfig_mul_stabilizer (n : ℕ) :
    Fintype.card (PhysConfig n) *
      Fintype.card (MulAction.stabilizer (CubeGroup n) (solvedColoring n)) =
      Fintype.card (CubeGroup n) := by
  classical
  have h := MulAction.card_orbit_mul_card_stabilizer_eq_card_group (CubeGroup n) (solvedColoring n)
  let e : MulAction.orbit (CubeGroup n) (solvedColoring n) ≃ PhysConfig n :=
    { toFun := fun x ↦ ⟨x.1, (physConfig_def n).symm ▸ x.2⟩
      invFun := fun x ↦ ⟨x.1, (physConfig_def n) ▸ x.2⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ Subtype.ext rfl }
  rwa [Fintype.card_congr e] at h

/-- Exact multiplicative form of **Corollary 5** (`main.tex:1052-1054`) certifying exact
$(24^6)^{(n-3)(n-1)/4}$ divisibility for odd $n \ge 3$. -/
theorem card_physConfig_odd_mul_pow {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) :
    Fintype.card (PhysConfig n) * (24 ^ 6) ^ ((n - 3) * (n - 1) / 4) =
      Nat.factorial 8 * 3 ^ 7 * Nat.factorial 12 * 2 ^ 10 *
        (Nat.factorial 24) ^ ((n - 3) * (n + 1) / 4) := by
  let s₀ : PhysConfig n := ⟨solvedColoring n, ⟨1, one_smul _ _⟩⟩
  have horb := card_physConfig_mul_stabilizer n
  have hstab := card_stabilizer_physConfig_odd hn hodd s₀
  rw [card_stabilizer_physConfig_eq_solved] at hstab
  rw [hstab] at horb
  have hcg := card_cubeGroup_odd_mul_pow hn hodd
  have hexp : ((n - 3) / 2) ^ 2 + (n - 3) / 2 = (n - 3) * (n - 1) / 4 := by
    obtain ⟨m, rfl⟩ := hodd
    have hm_ge : 1 ≤ m := by omega
    rcases Nat.exists_eq_add_of_le hm_ge with ⟨k, rfl⟩
    have h1 : (2 * (1 + k) + 1 - 3) / 2 = k := by omega
    have h2 : (2 * (1 + k) + 1 - 3) * (2 * (1 + k) + 1 - 1) / 4 = k ^ 2 + k := by
      have hs1 : 2 * (1 + k) + 1 - 3 = 2 * k := by omega
      have hs2 : 2 * (1 + k) + 1 - 1 = 2 * (k + 1) := by omega
      rw [hs1, hs2, show 2 * k * (2 * (k + 1)) = 4 * (k ^ 2 + k) by ring,
        Nat.mul_div_cancel_left _ (by decide)]
    rw [h1, h2]
  rw [hexp] at hcg
  rw [← horb] at hcg
  have h24 : (24 ^ 6 / 2) * 2 = 24 ^ 6 := by decide
  have hlhs : Fintype.card (PhysConfig n) * (24 ^ 6 / 2) ^ ((n - 3) * (n - 1) / 4) *
      2 ^ ((n - 3) * (n - 1) / 4 + 1) =
      Fintype.card (PhysConfig n) * (24 ^ 6) ^ ((n - 3) * (n - 1) / 4) * 2 := by
    rw [pow_add, pow_one, ← mul_assoc, mul_assoc (Fintype.card (PhysConfig n)), ← mul_pow, h24]
  have hrhs : Nat.factorial 8 * 3 ^ 7 * Nat.factorial 12 * 2 ^ 11 *
      (Nat.factorial 24) ^ ((n - 3) * (n + 1) / 4) =
      (Nat.factorial 8 * 3 ^ 7 * Nat.factorial 12 * 2 ^ 10 *
        (Nat.factorial 24) ^ ((n - 3) * (n + 1) / 4)) * 2 := by
    ring
  rw [hlhs, hrhs] at hcg
  exact Nat.eq_of_mul_eq_mul_right (by decide : 0 < 2) hcg

/-- **Corollary 5** (`main.tex:1052-1054`): exact number of physically distinct valid
configurations for odd $n \ge 3$:
$|\mathcal{S}_{\mathrm{phys}}|_{\mathrm{odd}} = 8! \cdot 3^7 \cdot 12! \cdot 2^{10} \cdot
(24!)^{(n-3)(n+1)/4} / (24^6)^{(n-3)(n-1)/4}$. -/
theorem card_physConfig_odd {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) :
    Fintype.card (PhysConfig n) =
      Nat.factorial 8 * 3 ^ 7 * Nat.factorial 12 * 2 ^ 10 *
        (Nat.factorial 24) ^ ((n - 3) * (n + 1) / 4) /
        (24 ^ 6) ^ ((n - 3) * (n - 1) / 4) := by
  rw [← card_physConfig_odd_mul_pow hn hodd, Nat.mul_div_cancel _ (by positivity)]

/-- Exact multiplicative form of **Corollary 6** (`main.tex:1056-1058`) certifying exact
$(24^6)^{(n-2)^2/4}$ divisibility for even $n \ge 2$. -/
theorem card_physConfig_even_mul_pow {n : ℕ} (hn : 2 ≤ n) (heven : Even n) :
    Fintype.card (PhysConfig n) * (24 ^ 6) ^ ((n - 2) ^ 2 / 4) =
      Nat.factorial 8 * 3 ^ 7 * (Nat.factorial 24) ^ (n * (n - 2) / 4) := by
  let s₀ : PhysConfig n := ⟨solvedColoring n, ⟨1, one_smul _ _⟩⟩
  have horb := card_physConfig_mul_stabilizer n
  have hstab := card_stabilizer_physConfig_even hn heven s₀
  rw [card_stabilizer_physConfig_eq_solved] at hstab
  rw [hstab] at horb
  have hcg := card_cubeGroup_even_mul_pow hn heven
  have hexp : ((n - 2) / 2) ^ 2 = (n - 2) ^ 2 / 4 := by
    obtain ⟨m, rfl⟩ := heven
    have hs : m + m - 2 = 2 * (m - 1) := by omega
    rw [hs, show 2 * (m - 1) / 2 = m - 1 by omega,
      show (2 * (m - 1)) ^ 2 = 4 * (m - 1) ^ 2 by ring,
      Nat.mul_div_cancel_left _ (by decide)]
  rw [hexp, ← horb] at hcg
  have h24 : (24 ^ 6 / 2) * 2 = 24 ^ 6 := by decide
  rw [mul_assoc, ← mul_pow, h24] at hcg
  exact hcg

/-- **Corollary 6** (`main.tex:1056-1058`): exact number of physically distinct valid
configurations for even $n \ge 2$:
$|\mathcal{S}_{\mathrm{phys}}|_{\mathrm{even}} = 8! \cdot 3^7 \cdot
(24!)^{n(n-2)/4} / (24^6)^{(n-2)^2/4}$. -/
theorem card_physConfig_even {n : ℕ} (hn : 2 ≤ n) (heven : Even n) :
    Fintype.card (PhysConfig n) =
      Nat.factorial 8 * 3 ^ 7 * (Nat.factorial 24) ^ (n * (n - 2) / 4) /
        (24 ^ 6) ^ ((n - 2) ^ 2 / 4) := by
  rw [← card_physConfig_even_mul_pow hn heven, Nat.mul_div_cancel _ (by positivity)]

/-! ### Section 4: Quarter-Turn Move Metric, God's Number, and Theorem 20 -/

/-- Symmetric set of basic slice quarter-turns ($\pm 90^\circ$) in `CubeGroup n`
(`main.tex:1027, 1065`). -/
noncomputable def quarterTurnSymSet (n : ℕ) : Finset (CubeGroup n) := by
  classical
  exact quarterTurnGenSet n ∪ (quarterTurnGenSet n).image (·⁻¹)

theorem inv_mem_quarterTurnSymSet {n : ℕ} {m : CubeGroup n}
    (hm : m ∈ quarterTurnSymSet n) : m⁻¹ ∈ quarterTurnSymSet n := by
  classical
  simp only [quarterTurnSymSet, Finset.mem_union, Finset.mem_image] at hm ⊢
  rcases hm with hm | ⟨x, hx, rfl⟩
  · exact Or.inr ⟨m, hm, rfl⟩
  · rw [inv_inv]
    exact Or.inl hx

/-- There are at most $6n$ basic quarter-turn moves on an $n \times n \times n$ cube
(`main.tex:1065`). -/
theorem card_quarterTurnSymSet_le (n : ℕ) : (quarterTurnSymSet n).card ≤ 6 * n := by
  classical
  calc (quarterTurnSymSet n).card
      ≤ (quarterTurnGenSet n).card + ((quarterTurnGenSet n).image (·⁻¹)).card :=
        Finset.card_union_le _ _
    _ ≤ (quarterTurnGenSet n).card + (quarterTurnGenSet n).card :=
        Nat.add_le_add_left Finset.card_image_le _
    _ ≤ 3 * n + 3 * n :=
        Nat.add_le_add (card_quarterTurnGenSet_le n) (card_quarterTurnGenSet_le n)
    _ = 6 * n := by omega

theorem closure_quarterTurnSymSet (n : ℕ) :
    Subgroup.closure (quarterTurnSymSet n : Set (CubeGroup n)) = ⊤ := by
  classical
  rw [eq_top_iff, ← closure_quarterTurnGenSet n]
  apply Subgroup.closure_mono
  intro x hx
  exact Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_coe.mp hx))

/-- A valid physical configuration `s : PhysConfig n` is solved in `k` basic quarter-turn moves if
some word of length `k` over `quarterTurnSymSet n` sends `s` to `solvedColoring n`
(`main.tex:1027`). -/
def IsSolvedInMoves (n : ℕ) (s : PhysConfig n) (k : ℕ) : Prop :=
  ∃ w : List (CubeGroup n),
    w.length = k ∧ (∀ m ∈ w, m ∈ quarterTurnSymSet n) ∧ w.prod • s.1 = solvedColoring n

private lemma list_prod_reverse_map_inv {G : Type*} [Group G] :
    ∀ w : List G, ((w.map (·⁻¹)).reverse).prod = w.prod⁻¹
  | [] => by simp
  | x :: xs => by
    rw [List.map_cons, List.reverse_cons, List.prod_append, List.prod_singleton,
      list_prod_reverse_map_inv xs, List.prod_cons, mul_inv_rev]

/-- By symmetry of `quarterTurnSymSet n`, solving `s` in `k` basic moves is equivalent to reaching
`s` from `solvedColoring n` in `k` basic moves (`main.tex:1065`). -/
theorem isSolvedInMoves_iff_reachable (n : ℕ) (s : PhysConfig n) (k : ℕ) :
    IsSolvedInMoves n s k ↔
      ∃ w : List (CubeGroup n),
        w.length = k ∧ (∀ m ∈ w, m ∈ quarterTurnSymSet n) ∧ w.prod • solvedColoring n = s.1 := by
  refine ⟨?_, ?_⟩
  · rintro ⟨w, hlen, hw, hprod⟩
    refine ⟨(w.map (·⁻¹)).reverse, by simp [hlen], fun m hm ↦ ?_, ?_⟩
    · rw [List.mem_reverse, List.mem_map] at hm
      obtain ⟨x, hx, rfl⟩ := hm
      exact inv_mem_quarterTurnSymSet (hw x hx)
    · rw [list_prod_reverse_map_inv, ← hprod, inv_smul_smul]
  · rintro ⟨w, hlen, hw, hprod⟩
    refine ⟨(w.map (·⁻¹)).reverse, by simp [hlen], fun m hm ↦ ?_, ?_⟩
    · rw [List.mem_reverse, List.mem_map] at hm
      obtain ⟨x, hx, rfl⟩ := hm
      exact inv_mem_quarterTurnSymSet (hw x hx)
    · rw [list_prod_reverse_map_inv, ← hprod, inv_smul_smul]

/-- Every valid physical state `s : PhysConfig n` can be solved in finitely many basic moves. -/
theorem exists_isSolvedInMoves (n : ℕ) (s : PhysConfig n) :
    ∃ k : ℕ, IsSolvedInMoves n s k := by
  have hword_all : ∀ g : CubeGroup n,
      ∃ w : List (CubeGroup n), (∀ m ∈ w, m ∈ quarterTurnSymSet n) ∧ w.prod = g := fun g ↦ by
    have hmem : g ∈ Subgroup.closure (quarterTurnSymSet n : Set (CubeGroup n)) := by
      rw [closure_quarterTurnSymSet]
      trivial
    induction hmem using Subgroup.closure_induction with
    | mem x hx => exact ⟨[x], fun m hm ↦ (List.mem_singleton.mp hm) ▸ hx, List.prod_singleton⟩
    | one => exact ⟨[], by simp, rfl⟩
    | mul x y _ _ ihx ihy =>
      obtain ⟨wx, hwx, rfl⟩ := ihx
      obtain ⟨wy, hwy, rfl⟩ := ihy
      exact ⟨wx ++ wy, fun m hm ↦ (List.mem_append.mp hm).elim (hwx m) (hwy m), List.prod_append⟩
    | inv x _ ihx =>
      obtain ⟨wx, hwx, rfl⟩ := ihx
      refine ⟨(wx.map (·⁻¹)).reverse, fun m hm ↦ ?_, list_prod_reverse_map_inv wx⟩
      rw [List.mem_reverse, List.mem_map] at hm
      obtain ⟨u, hu, rfl⟩ := hm
      exact inv_mem_quarterTurnSymSet (hwx u hu)
  obtain ⟨g, hg⟩ := s.2
  obtain ⟨w, hw, rfl⟩ := hword_all g
  exact ⟨w.length, (isSolvedInMoves_iff_reachable n s w.length).mpr ⟨w, rfl, hw, hg⟩⟩

/-- Optimal quarter-turn solve length for a valid physical configuration `s : PhysConfig n`. -/
noncomputable def solveDist (n : ℕ) (s : PhysConfig n) : ℕ := by
  classical
  exact Nat.find (exists_isSolvedInMoves n s)

theorem solveDist_spec (n : ℕ) (s : PhysConfig n) :
    IsSolvedInMoves n s (solveDist n s) := by
  classical
  exact Nat.find_spec (exists_isSolvedInMoves n s)

theorem solveDist_min {n k : ℕ} {s : PhysConfig n} (h : IsSolvedInMoves n s k) :
    solveDist n s ≤ k := by
  classical
  exact Nat.find_min' (exists_isSolvedInMoves n s) h

/-- **God's Number** (`main.tex:1027`): the worst-case minimum number of basic quarter-turn moves
needed to solve the $n \times n \times n$ Rubik's Cube from any valid physical position. -/
noncomputable def godsNumber (n : ℕ) : ℕ :=
  Finset.univ.sup (solveDist n)

theorem solveDist_le_godsNumber (n : ℕ) (s : PhysConfig n) :
    solveDist n s ≤ godsNumber n :=
  Finset.le_sup (Finset.mem_univ s)

/-- Worst-case attainment: some reachable physical configuration requires `godsNumber n` basic
quarter-turn moves to solve. -/
theorem exists_solveDist_eq_godsNumber (n : ℕ) :
    ∃ s : PhysConfig n, solveDist n s = godsNumber n := by
  have hne : (Finset.univ : Finset (PhysConfig n)).Nonempty :=
    ⟨⟨solvedColoring n, ⟨1, one_smul _ _⟩⟩, Finset.mem_univ _⟩
  obtain ⟨s, _, hs⟩ := Finset.exists_mem_eq_sup Finset.univ hne (solveDist n)
  exact ⟨s, hs.symm⟩

/-- On every $n \times n \times n$ cube with $n \ge 2$, an outer face quarter-turn alters the
solved state, so `1 ≤ godsNumber n`. -/
theorem one_le_godsNumber {n : ℕ} (hn : 2 ≤ n) : 1 ≤ godsNumber n := by
  let gF : CubeGroup n := ⟨faceTurn n (by omega) .F, faceTurn_mem_cubeGroup hn .F⟩
  let sF : PhysConfig n := ⟨gF • solvedColoring n, ⟨gF, rfl⟩⟩
  have hne0 : solveDist n sF ≠ 0 := by
    intro h0
    have hsol : IsSolvedInMoves n sF 0 := h0 ▸ solveDist_spec n sF
    obtain ⟨w, hwlen, _, hwprod⟩ := hsol
    have hw_nil : w = [] := List.eq_nil_of_length_eq_zero hwlen
    rw [hw_nil, List.prod_nil, one_smul] at hwprod
    have hstab : gF ∈ MulAction.stabilizer (CubeGroup n) (solvedColoring n) := hwprod
    have hnorm := (mem_stabilizer_solvedColoring_iff gF).mp hstab
    let gcF : ConfigGroup n := ⟨gF.1, cubeGroup_le_configGroup n gF.2⟩
    have hcfg : configTupleOf hn gcF = sliceConfigTuple n .F ⟨0, Nat.div_pos hn two_pos⟩ :=
      configTupleOf_sliceTurn hn .F ⟨0, Nat.div_pos hn two_pos⟩
    have hsign_neg : Equiv.Perm.sign (cornerPermHom hn gcF) = -1 := by
      rw [cornerPermHom_apply, hcfg]
      simp [sliceConfigTuple_def, cornerPosTurn_sign]
    let t := configTupleOf hn gcF
    have hgt : gF.1 = orbitTupleToStickerPerm hn t :=
      (orbitTupleToStickerPerm_configTupleOf hn gcF).symm
    have hcrn1 : t.1.right = 1 := by
      apply Equiv.Perm.ext
      intro c
      refine (cornerStickerFace_stabilizer_rigidity c (t.1.right c)
        (Multiplicative.toAdd (t.1.left (t.1.right c))) fun o ↦ ?_).1
      have hx := hnorm (orbitToSticker hn (.corner (c, o)))
      rw [hgt, orbitTupleToStickerPerm_apply, orbitPermEquiv_apply,
        stickerToOrbit_orbitToSticker] at hx
      simp only [orbitTupleToOrbitPerm_corner, wreathToStickerPerm_apply,
        orbitToSticker_corner_norm] at hx
      exact hx
    rw [cornerPermHom_apply] at hsign_neg
    change Equiv.Perm.sign t.1.right = -1 at hsign_neg
    rw [hcrn1, map_one] at hsign_neg
    revert hsign_neg
    decide
  have hpos : 1 ≤ solveDist n sF := Nat.one_le_iff_ne_zero.mpr hne0
  exact le_trans hpos (solveDist_le_godsNumber n sF)

private lemma list_ofFn_get_subtype {α : Type*} {p : α → Prop} (w : List α)
    (hw : ∀ x ∈ w, p x) :
    (List.ofFn fun i : Fin w.length ↦
      (⟨w[i], hw _ (List.getElem_mem _)⟩ : { x // p x }).1) = w := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp

/-- Pigeonhole counting bound (`main.tex:1065-1068`): the number of physically distinct valid
configurations is bounded by $\sum_{k=0}^{d(n)} (6n)^k$. -/
theorem card_physConfig_le_sum_pow (n : ℕ) :
    Fintype.card (PhysConfig n) ≤ ∑ k ∈ Finset.range (godsNumber n + 1), (6 * n) ^ k := by
  classical
  let Word := Σ k : Fin (godsNumber n + 1), (Fin k.1 → quarterTurnSymSet n)
  let evalWord : Word → PhysConfig n := fun ⟨k, f⟩ ↦
    let g : CubeGroup n := (List.ofFn fun i : Fin k.1 ↦ (f i).1).prod
    ⟨g • solvedColoring n, ⟨g, rfl⟩⟩
  have hsurj : Function.Surjective evalWord := by
    intro s
    obtain ⟨w, hlen, hw, hprod⟩ :=
      (isSolvedInMoves_iff_reachable n s (solveDist n s)).mp (solveDist_spec n s)
    have hk : w.length < godsNumber n + 1 :=
      Nat.lt_succ_of_le (hlen ▸ solveDist_le_godsNumber n s)
    refine ⟨⟨⟨w.length, hk⟩, fun i ↦ ⟨w[i], hw _ (List.getElem_mem _)⟩⟩, Subtype.ext ?_⟩
    dsimp only [evalWord]
    rw [list_ofFn_get_subtype w hw, hprod]
  calc Fintype.card (PhysConfig n)
      ≤ Fintype.card Word := Fintype.card_le_of_surjective evalWord hsurj
    _ = ∑ k : Fin (godsNumber n + 1), (quarterTurnSymSet n).card ^ k.1 := by
        simp [Word]
    _ = ∑ k ∈ Finset.range (godsNumber n + 1), (quarterTurnSymSet n).card ^ k :=
        Fin.sum_univ_eq_sum_range (fun k ↦ (quarterTurnSymSet n).card ^ k) (godsNumber n + 1)
    _ ≤ ∑ k ∈ Finset.range (godsNumber n + 1), (6 * n) ^ k :=
        Finset.sum_le_sum fun k _ ↦ Nat.pow_le_pow_left (card_quarterTurnSymSet_le n) k

private lemma sum_pow_le_succ_pow {M : ℕ} (hM : 2 ≤ M) :
    ∀ k : ℕ, ∑ j ∈ Finset.range (k + 1), M ^ j ≤ M ^ (k + 1)
  | 0 => by
    simp
    omega
  | k + 1 => by
    rw [Finset.sum_range_succ]
    calc (∑ j ∈ Finset.range (k + 1), M ^ j) + M ^ (k + 1)
        ≤ M ^ (k + 1) + M ^ (k + 1) := Nat.add_le_add_right (sum_pow_le_succ_pow hM k) _
      _ = 2 * M ^ (k + 1) := by ring
      _ ≤ M * M ^ (k + 1) := Nat.mul_le_mul_right _ hM
      _ = M ^ (k + 2) := by ring

private lemma sum_pow_le_two_mul_pow {M : ℕ} (hM : 2 ≤ M) :
    ∀ k : ℕ, ∑ j ∈ Finset.range (k + 1), M ^ j ≤ 2 * M ^ k
  | 0 => by simp
  | k + 1 => by
    rw [Finset.sum_range_succ]
    calc (∑ j ∈ Finset.range (k + 1), M ^ j) + M ^ (k + 1)
        ≤ 2 * M ^ k + M ^ (k + 1) := Nat.add_le_add_right (sum_pow_le_two_mul_pow hM k) _
      _ ≤ M * M ^ k + M ^ (k + 1) := Nat.add_le_add_right (Nat.mul_le_mul_right _ hM) _
      _ = 2 * M ^ (k + 1) := by ring

/-- Explicit geometric-series inequality $|\mathcal{S}_{\mathrm{phys}}(n)| \le \sum_{k=0}^{d(n)}
(6n)^k \le (6n)^{d(n)+1}$ (`main.tex:1068`). -/
theorem card_physConfig_le_pow_succ {n : ℕ} (hn : 1 ≤ n) :
    Fintype.card (PhysConfig n) ≤ (6 * n) ^ (godsNumber n + 1) :=
  (card_physConfig_le_sum_pow n).trans (sum_pow_le_succ_pow (by omega) (godsNumber n))

private lemma two_le_eight_fact_mul_three_pow_seven : 2 ≤ Nat.factorial 8 * 3 ^ 7 := by
  have h8 : 1 ≤ Nat.factorial 8 := Nat.factorial_pos 8
  calc 2 ≤ 1 * 3 ^ 7 := by decide
    _ ≤ Nat.factorial 8 * 3 ^ 7 := Nat.mul_le_mul_right _ h8

private lemma two_le_odd_prefactor :
    2 ≤ Nat.factorial 8 * 3 ^ 7 * Nat.factorial 12 * 2 ^ 10 := by
  have h8 : 1 ≤ Nat.factorial 8 := Nat.factorial_pos 8
  have h12 : 1 ≤ Nat.factorial 12 := Nat.factorial_pos 12
  calc 2 ≤ 1 * 3 ^ 7 * 1 * 2 ^ 10 := by decide
    _ ≤ Nat.factorial 8 * 3 ^ 7 * Nat.factorial 12 * 2 ^ 10 := by
      gcongr

private lemma even_pow_factorial_24_le_godsNumber {n : ℕ} (hn : 2 ≤ n) (heven : Even n) :
    (Nat.factorial 24) ^ (n * (n - 2) / 4) ≤
      (6 * n) ^ godsNumber n * (24 ^ 6) ^ ((n - 2) ^ 2 / 4) := by
  have h2 : 2 * (Nat.factorial 24) ^ (n * (n - 2) / 4) ≤
      2 * ((6 * n) ^ godsNumber n * (24 ^ 6) ^ ((n - 2) ^ 2 / 4)) := by
    calc 2 * (Nat.factorial 24) ^ (n * (n - 2) / 4)
        ≤ (Nat.factorial 8 * 3 ^ 7) * (Nat.factorial 24) ^ (n * (n - 2) / 4) :=
          Nat.mul_le_mul_right _ two_le_eight_fact_mul_three_pow_seven
      _ = Fintype.card (PhysConfig n) * (24 ^ 6) ^ ((n - 2) ^ 2 / 4) :=
          (card_physConfig_even_mul_pow hn heven).symm
      _ ≤ (2 * (6 * n) ^ godsNumber n) * (24 ^ 6) ^ ((n - 2) ^ 2 / 4) :=
          Nat.mul_le_mul_right _
            ((card_physConfig_le_sum_pow n).trans (sum_pow_le_two_mul_pow (by omega) _))
      _ = 2 * ((6 * n) ^ godsNumber n * (24 ^ 6) ^ ((n - 2) ^ 2 / 4)) := by ring
  exact Nat.le_of_mul_le_mul_left h2 (by decide)

private lemma odd_pow_factorial_24_le_godsNumber {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) :
    (Nat.factorial 24) ^ ((n - 3) * (n + 1) / 4) ≤
      (6 * n) ^ godsNumber n * (24 ^ 6) ^ ((n - 3) * (n - 1) / 4) := by
  have h2 : 2 * (Nat.factorial 24) ^ ((n - 3) * (n + 1) / 4) ≤
      2 * ((6 * n) ^ godsNumber n * (24 ^ 6) ^ ((n - 3) * (n - 1) / 4)) := by
    calc 2 * (Nat.factorial 24) ^ ((n - 3) * (n + 1) / 4)
        ≤ (Nat.factorial 8 * 3 ^ 7 * Nat.factorial 12 * 2 ^ 10) *
            (Nat.factorial 24) ^ ((n - 3) * (n + 1) / 4) :=
          Nat.mul_le_mul_right _ two_le_odd_prefactor
      _ = Fintype.card (PhysConfig n) * (24 ^ 6) ^ ((n - 3) * (n - 1) / 4) :=
          (card_physConfig_odd_mul_pow hn hodd).symm
      _ ≤ (2 * (6 * n) ^ godsNumber n) * (24 ^ 6) ^ ((n - 3) * (n - 1) / 4) :=
          Nat.mul_le_mul_right _
            ((card_physConfig_le_sum_pow n).trans (sum_pow_le_two_mul_pow (by omega) _))
      _ = 2 * ((6 * n) ^ godsNumber n * (24 ^ 6) ^ ((n - 3) * (n - 1) / 4)) := by ring
  exact Nat.le_of_mul_le_mul_left h2 (by decide)

/-- Explicit logarithmic lower bound on God's Number for even $n \ge 2$ (`main.tex:1070`):
$d(n) \ge \frac{\frac{n(n-2)}{4} \log(24!) - \frac{(n-2)^2}{4} \log(24^6)}{\log(6n)}$. -/
theorem godsNumber_even_log_lower_bound {n : ℕ} (hn : 2 ≤ n) (heven : Even n) :
    (((n * (n - 2) / 4 : ℕ) : ℝ) * Real.log (Nat.factorial 24) -
        (((n - 2) ^ 2 / 4 : ℕ) : ℝ) * Real.log ((24 : ℝ) ^ 6)) /
      Real.log (6 * (n : ℝ)) ≤ (godsNumber n : ℝ) := by
  have hnat := even_pow_factorial_24_le_godsNumber hn heven
  have hreal : ((Nat.factorial 24 : ℝ) ^ (n * (n - 2) / 4)) ≤
      ((6 * (n : ℝ)) ^ godsNumber n) * (((24 : ℝ) ^ 6) ^ ((n - 2) ^ 2 / 4)) := by
    exact_mod_cast hnat
  have hpos_lhs : (0 : ℝ) < (Nat.factorial 24 : ℝ) ^ (n * (n - 2) / 4) :=
    pow_pos (Nat.cast_pos.mpr (Nat.factorial_pos 24)) _
  have h6n_gt1 : (1 : ℝ) < 6 * (n : ℝ) := by
    have : (2 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    linarith
  have hlog_pos : 0 < Real.log (6 * (n : ℝ)) := Real.log_pos h6n_gt1
  have hlog := Real.log_le_log hpos_lhs hreal
  rw [Real.log_pow, Real.log_mul (by positivity) (by positivity), Real.log_pow,
    Real.log_pow] at hlog
  rw [div_le_iff₀ hlog_pos]
  linarith

/-- Explicit logarithmic lower bound on God's Number for odd $n \ge 3$ (odd counterpart to
`main.tex:1070`):
$d(n) \ge \frac{\frac{(n-3)(n+1)}{4} \log(24!) - \frac{(n-3)(n-1)}{4} \log(24^6)}{\log(6n)}$. -/
theorem godsNumber_odd_log_lower_bound {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) :
    ((((n - 3) * (n + 1) / 4 : ℕ) : ℝ) * Real.log (Nat.factorial 24) -
        (((n - 3) * (n - 1) / 4 : ℕ) : ℝ) * Real.log ((24 : ℝ) ^ 6)) /
      Real.log (6 * (n : ℝ)) ≤ (godsNumber n : ℝ) := by
  have hnat := odd_pow_factorial_24_le_godsNumber hn hodd
  have hreal : ((Nat.factorial 24 : ℝ) ^ ((n - 3) * (n + 1) / 4)) ≤
      ((6 * (n : ℝ)) ^ godsNumber n) * (((24 : ℝ) ^ 6) ^ ((n - 3) * (n - 1) / 4)) := by
    exact_mod_cast hnat
  have hpos_lhs : (0 : ℝ) < (Nat.factorial 24 : ℝ) ^ ((n - 3) * (n + 1) / 4) :=
    pow_pos (Nat.cast_pos.mpr (Nat.factorial_pos 24)) _
  have h6n_gt1 : (1 : ℝ) < 6 * (n : ℝ) := by
    have : (3 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    linarith
  have hlog_pos : 0 < Real.log (6 * (n : ℝ)) := Real.log_pos h6n_gt1
  have hlog := Real.log_le_log hpos_lhs hreal
  rw [Real.log_pow, Real.log_mul (by positivity) (by positivity), Real.log_pow,
    Real.log_pow] at hlog
  rw [div_le_iff₀ hlog_pos]
  linarith

private lemma two_mul_24_pow_6_le_factorial_24 : 2 * 24 ^ 6 ≤ Nat.factorial 24 := by
  have hsplit : Nat.factorial 24 =
      24 * (23 * (22 * (21 * (20 * (19 * (18 * (17 * Nat.factorial 16))))))) := by
    iterate 8 rw [Nat.factorial_succ]
  have h16 : 1 ≤ Nat.factorial 16 := Nat.factorial_pos 16
  have htail : 2 * 24 ^ 6 ≤ 24 * (23 * (22 * (21 * (20 * (19 * (18 * (17 * 1))))))) := by
    decide
  rw [hsplit]
  refine le_trans htail ?_
  gcongr

private lemma two_pow_le_six_mul_pow_godsNumber {n : ℕ} (hn : 6 ≤ n) :
    ∃ e : ℕ, n ^ 2 ≤ 16 * e ∧ 2 ^ e ≤ (6 * n) ^ godsNumber n := by
  rcases Nat.even_or_odd n with heven | hodd
  · refine ⟨(n - 2) ^ 2 / 4, ?_, ?_⟩
    · obtain ⟨m, rfl⟩ := heven
      have hm_ge3 : 3 ≤ m := by omega
      rcases Nat.exists_eq_add_of_le hm_ge3 with ⟨k, rfl⟩
      have hdiv : (3 + k + (3 + k) - 2) ^ 2 / 4 = (k + 2) ^ 2 := by
        have hs : 3 + k + (3 + k) - 2 = 2 * (k + 2) := by omega
        rw [hs, show (2 * (k + 2)) ^ 2 = 4 * (k + 2) ^ 2 by ring,
          Nat.mul_div_cancel_left _ (by decide)]
      rw [hdiv]
      nlinarith
    · have hle_exp : (n - 2) ^ 2 / 4 ≤ n * (n - 2) / 4 :=
        Nat.div_le_div_right (by
          rw [sq]
          exact Nat.mul_le_mul_right _ (by omega))
      have hpow : 2 ^ ((n - 2) ^ 2 / 4) * (24 ^ 6) ^ ((n - 2) ^ 2 / 4) ≤
          (6 * n) ^ godsNumber n * (24 ^ 6) ^ ((n - 2) ^ 2 / 4) := by
        calc 2 ^ ((n - 2) ^ 2 / 4) * (24 ^ 6) ^ ((n - 2) ^ 2 / 4)
            = (2 * 24 ^ 6) ^ ((n - 2) ^ 2 / 4) := (mul_pow _ _ _).symm
          _ ≤ (Nat.factorial 24) ^ ((n - 2) ^ 2 / 4) :=
              Nat.pow_le_pow_left two_mul_24_pow_6_le_factorial_24 _
          _ ≤ (Nat.factorial 24) ^ (n * (n - 2) / 4) :=
              Nat.pow_le_pow_right (Nat.factorial_pos 24) hle_exp
          _ ≤ (6 * n) ^ godsNumber n * (24 ^ 6) ^ ((n - 2) ^ 2 / 4) :=
              even_pow_factorial_24_le_godsNumber (by omega) heven
      exact Nat.le_of_mul_le_mul_right hpow (by positivity)
  · refine ⟨(n - 3) * (n - 1) / 4, ?_, ?_⟩
    · obtain ⟨m, rfl⟩ := hodd
      have hm_ge3 : 3 ≤ m := by omega
      rcases Nat.exists_eq_add_of_le hm_ge3 with ⟨k, rfl⟩
      have hdiv : (2 * (3 + k) + 1 - 3) * (2 * (3 + k) + 1 - 1) / 4 = (k + 2) * (k + 3) := by
        have hs1 : 2 * (3 + k) + 1 - 3 = 2 * (k + 2) := by omega
        have hs2 : 2 * (3 + k) + 1 - 1 = 2 * (k + 3) := by omega
        rw [hs1, hs2, show 2 * (k + 2) * (2 * (k + 3)) = 4 * ((k + 2) * (k + 3)) by ring,
          Nat.mul_div_cancel_left _ (by decide)]
      rw [hdiv]
      nlinarith
    · have hle_exp : (n - 3) * (n - 1) / 4 ≤ (n - 3) * (n + 1) / 4 :=
        Nat.div_le_div_right (Nat.mul_le_mul_left _ (by omega))
      have hpow : 2 ^ ((n - 3) * (n - 1) / 4) * (24 ^ 6) ^ ((n - 3) * (n - 1) / 4) ≤
          (6 * n) ^ godsNumber n * (24 ^ 6) ^ ((n - 3) * (n - 1) / 4) := by
        calc 2 ^ ((n - 3) * (n - 1) / 4) * (24 ^ 6) ^ ((n - 3) * (n - 1) / 4)
            = (2 * 24 ^ 6) ^ ((n - 3) * (n - 1) / 4) := (mul_pow _ _ _).symm
          _ ≤ (Nat.factorial 24) ^ ((n - 3) * (n - 1) / 4) :=
              Nat.pow_le_pow_left two_mul_24_pow_6_le_factorial_24 _
          _ ≤ (Nat.factorial 24) ^ ((n - 3) * (n + 1) / 4) :=
              Nat.pow_le_pow_right (Nat.factorial_pos 24) hle_exp
          _ ≤ (6 * n) ^ godsNumber n * (24 ^ 6) ^ ((n - 3) * (n - 1) / 4) :=
              odd_pow_factorial_24_le_godsNumber (by omega) hodd
      exact Nat.le_of_mul_le_mul_right hpow (by positivity)

/-- Uniform explicit $n^2 / \log n$ lower bound valid for every cube size $n \ge 2$ (both odd and
even): $(\frac{\log 2}{32}) \frac{n^2}{\log n} \le d(n)$. -/
theorem godsNumber_explicit_lower_bound {n : ℕ} (hn : 2 ≤ n) :
    (Real.log 2 / 32) * ((n : ℝ) ^ 2 / Real.log (n : ℝ)) ≤ (godsNumber n : ℝ) := by
  have hn_gt1 : (1 : ℝ) < (n : ℝ) := by
    have : (2 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    linarith
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos hn_gt1
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  by_cases h6 : 6 ≤ n
  · obtain ⟨e, he_sq, he_pow⟩ := two_pow_le_six_mul_pow_godsNumber h6
    have he_sq_r : (n : ℝ) ^ 2 ≤ 16 * (e : ℝ) := by exact_mod_cast he_sq
    have he_pow_r : (2 : ℝ) ^ e ≤ (6 * (n : ℝ)) ^ godsNumber n := by exact_mod_cast he_pow
    have hlog_pow := Real.log_le_log (by positivity) he_pow_r
    rw [Real.log_pow, Real.log_pow] at hlog_pow
    have h6n_le_sq : 6 * (n : ℝ) ≤ (n : ℝ) ^ 2 := by
      have : (6 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr h6
      nlinarith
    have hlog_6n : Real.log (6 * (n : ℝ)) ≤ 2 * Real.log (n : ℝ) := by
      have h1 := Real.log_le_log (by positivity) h6n_le_sq
      rwa [Real.log_pow, Nat.cast_ofNat] at h1
    have hmul : (Real.log 2 / 32) * (n : ℝ) ^ 2 ≤ (godsNumber n : ℝ) * Real.log (n : ℝ) := by
      have hg_nonneg : (0 : ℝ) ≤ (godsNumber n : ℝ) := Nat.cast_nonneg _
      have hstep : (godsNumber n : ℝ) * Real.log (6 * (n : ℝ)) ≤
          (godsNumber n : ℝ) * (2 * Real.log (n : ℝ)) :=
        mul_le_mul_of_nonneg_left hlog_6n hg_nonneg
      nlinarith
    calc (Real.log 2 / 32) * ((n : ℝ) ^ 2 / Real.log (n : ℝ))
        = ((Real.log 2 / 32) * (n : ℝ) ^ 2) / Real.log (n : ℝ) := by ring
      _ ≤ ((godsNumber n : ℝ) * Real.log (n : ℝ)) / Real.log (n : ℝ) :=
          div_le_div_of_nonneg_right hmul hlogn_pos.le
      _ = (godsNumber n : ℝ) := mul_div_cancel_right₀ _ hlogn_pos.ne'
  · have hn_le5 : (n : ℝ) ≤ 5 := by
      have : n ≤ 5 := by omega
      exact_mod_cast this
    have hsq_le : (n : ℝ) ^ 2 ≤ 25 := by nlinarith
    have hlog2_le : Real.log 2 ≤ Real.log (n : ℝ) :=
      Real.log_le_log zero_lt_two (Nat.cast_le.mpr hn)
    have h1_le : (1 : ℝ) ≤ (godsNumber n : ℝ) := by
      exact_mod_cast one_le_godsNumber hn
    have hdiv_le : (n : ℝ) ^ 2 / Real.log (n : ℝ) ≤ 25 / Real.log 2 := by
      rw [div_le_div_iff₀ hlogn_pos hlog2_pos]
      nlinarith
    calc (Real.log 2 / 32) * ((n : ℝ) ^ 2 / Real.log (n : ℝ))
        ≤ (Real.log 2 / 32) * (25 / Real.log 2) :=
          mul_le_mul_of_nonneg_left hdiv_le (by positivity)
      _ = 25 / 32 := by field_simp
      _ ≤ 1 := by norm_num
      _ ≤ (godsNumber n : ℝ) := h1_le

/-- **Theorem 20** (`main.tex:1060-1062`): God's Number $d(n)$ grows at least as fast as
$\Omega(n^2 / \log n)$ as $n \to \infty$ (expressed in Mathlib's `Asymptotics.IsBigO` convention
`(fun n ↦ n^2 / log n) =O[atTop] (fun n ↦ (godsNumber n : ℝ))`, together with a uniform positive
lower-bound constant valid for all $n \ge 2$). -/
theorem godsNumber_asymptotic_lower_bound :
    (fun n : ℕ ↦ (n : ℝ) ^ 2 / Real.log (n : ℝ)) =O[Filter.atTop]
      (fun n : ℕ ↦ (godsNumber n : ℝ)) ∧
      ∃ c : ℝ, 0 < c ∧
        ∀ n : ℕ, 2 ≤ n → c * ((n : ℝ) ^ 2 / Real.log (n : ℝ)) ≤ (godsNumber n : ℝ) := by
  have hc_pos : 0 < Real.log 2 / 32 := by
    have := Real.log_pos one_lt_two
    positivity
  refine ⟨?_, ⟨Real.log 2 / 32, hc_pos, fun n hn ↦ godsNumber_explicit_lower_bound hn⟩⟩
  rw [Asymptotics.isBigO_iff'']
  refine ⟨Real.log 2 / 32, hc_pos, Filter.eventually_atTop.mpr ⟨2, fun n hn ↦ ?_⟩⟩
  have hlog_pos : 0 < Real.log (n : ℝ) := by
    refine Real.log_pos ?_
    have : (2 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    linarith
  have hlhs_nonneg : 0 ≤ (n : ℝ) ^ 2 / Real.log (n : ℝ) := by positivity
  have hrhs_nonneg : 0 ≤ (godsNumber n : ℝ) := Nat.cast_nonneg _
  rw [Real.norm_of_nonneg hlhs_nonneg, Real.norm_of_nonneg hrhs_nonneg]
  exact godsNumber_explicit_lower_bound hn

end RubiksCube

end Papers.arxiv_2112_08602
