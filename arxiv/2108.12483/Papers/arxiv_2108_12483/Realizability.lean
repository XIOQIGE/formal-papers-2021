module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johnna Farnham, Thomas C. Hull, Aubrey
   Rumbolt, "Rigid folding equations of degree-6 origami vertices", arXiv:2108.12483v2,
   https://arxiv.org/abs/2108.12483, DOI: https://doi.org/10.1098/rspa.2022.0051. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_12483.Basic

import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Topology.Sequences
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rigid Folding Motions, Boundary Exclusion, and Local Configuration-Space Realizability

Establishes the topological and geometric bridge between algebraic Belcastro--Hull closure
`belcastroHullProduct P ρ = 1` and genuine non-self-intersecting piecewise-isometric rigid folded
states `IsRigidFoldedState P ρ f` (`arXiv:2108.12483v2`, Section 2, under standard Lean axioms):

1. **Parameterized rigid foldings**: `IsRigidFolding P a b γ` formalizing continuous folding paths
   `γ : [a, b] → C(G)` backed by families of rigid folded states `f t`.
2. **Flat-fold self-intersection exclusion**: `IsRigidFoldedState.mem_Ioo_pi` proves that on any
   single-vertex crease pattern with `2 ≤ n`, non-self-intersection of adjacent sector interiors
   excludes `ρ i = ±π`, forcing `-π < ρ i < π`, `cos(ρ i / 2) > 0`, and `cos(ρ i / 4) > 0`.
3. **Canonical folded map & local realizability**: `foldedFrames`, `foldedMap`,
   `inConfigSpace_zero`, `exists_pos_inConfigSpace_of_sectorAngle_lt_pi`, and
   `exists_isRigidFolding_of_continuous_closure` construct continuous piecewise-isometric folded
   maps and prove non-self-intersection in an explicit open neighborhood of the unfolded state.
4. **Canonical `G₆₀` vertex**: `g60Pattern : CreasePattern 6` with all six sector angles `π / 3`.

## Main declarations

- `Papers.arxiv_2108_12483.IsRigidFolding`, `isRigidFolding_iff_forall_inConfigSpace`.
- `Papers.arxiv_2108_12483.IsRigidFoldedState.mem_Ioo_pi`, `InConfigSpace.mem_Ioo_pi`,
  `InConfigSpace.cos_half_pos`, `InConfigSpace.cos_half_ne_zero`,
  `InConfigSpace.cos_quarter_pos`, `InConfigSpace.cos_quarter_ne_zero`,
  `InConfigSpace.belcastroHullProduct_eq_one`.
- `Papers.arxiv_2108_12483.foldedFrames`, `foldedMap`, `foldedMap_apply_of_mem_planarSector`,
  `continuous_foldedMap`, `inConfigSpace_zero`,
  `exists_pos_inConfigSpace_of_sectorAngle_lt_pi`,
  `exists_isRigidFolding_of_continuous_closure`.
- `Papers.arxiv_2108_12483.g60Pattern`, `g60Pattern_sectorAngle`, `creaseAngle_g60Pattern`.

## Source correspondence

Section 2 of `FHR-degree-6-origami-2.tex` (``):
- Rigid folding path `\gamma : [a, b] \to \mathcal{C}(G)` and unfolded state `\rho = 0`:
  `IsRigidFolding`, `inConfigSpace_zero`, `exists_isRigidFolding_of_continuous_closure`.
- All-`60°` degree-6 crease pattern `(G_{60}, P_{60})` (``): `g60Pattern`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2108_12483

open Matrix

/-! ### 1. Parameterized rigid foldings and non-flat-fold angle bounds -/

/-- A parameterized rigid folding of `P : CreasePattern n` on `[a, b]` (`a < b`) is a continuous
path `γ : Set.Icc a b → Fin n → ℝ` accompanied by a family `f t` of rigid folded states realizing
folding angles `γ t` at each parameter `t`. -/
def IsRigidFolding {n : ℕ} [NeZero n] (P : CreasePattern n) (a b : ℝ)
    (γ : Set.Icc a b → Fin n → ℝ) : Prop :=
  a < b ∧ Continuous γ ∧
    ∃ f : Set.Icc a b → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3),
      ∀ t : Set.Icc a b, IsRigidFoldedState P (γ t) (f t)

/-- Definitional unfolding of `IsRigidFolding`. -/
theorem isRigidFolding_def {n : ℕ} [NeZero n] (P : CreasePattern n) (a b : ℝ)
    (γ : Set.Icc a b → Fin n → ℝ) :
    IsRigidFolding P a b γ ↔ a < b ∧ Continuous γ ∧
      ∃ f : Set.Icc a b → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3),
        ∀ t : Set.Icc a b, IsRigidFoldedState P (γ t) (f t) := Iff.rfl

/-- Characterization of `IsRigidFolding` in terms of `InConfigSpace` along `[a, b]`. -/
@[simp]
theorem isRigidFolding_iff_forall_inConfigSpace {n : ℕ} [NeZero n] (P : CreasePattern n)
    (a b : ℝ) (γ : Set.Icc a b → Fin n → ℝ) :
    IsRigidFolding P a b γ ↔
      a < b ∧ Continuous γ ∧ ∀ t : Set.Icc a b, InConfigSpace P (γ t) := by
  rw [isRigidFolding_def]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨f, hf⟩ t
    exact (inConfigSpace_iff P (γ t)).mpr ⟨f t, hf t⟩
  · intro h
    have hex : ∀ t : Set.Icc a b,
        ∃ f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3),
          IsRigidFoldedState P (γ t) f :=
      fun t ↦ (inConfigSpace_iff P (γ t)).mp (h t)
    choose f hf using hex
    exact ⟨f, hf⟩

/-- On a crease pattern with at least two sectors, every sector angle is strictly below `2π`. -/
theorem CreasePattern.sectorAngle_lt_two_pi {n : ℕ} (P : CreasePattern n) (hn : 2 ≤ n)
    (i : Fin n) : P.sectorAngle i < 2 * Real.pi := by
  let j : Fin n := if i.1 = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
  have hij : i ≠ j := by
    intro h
    have hv := congrArg Fin.val h
    by_cases hi : i.1 = 0 <;> simp [j, hi] at hv
  have hle : P.sectorAngle i + P.sectorAngle j ≤ ∑ k : Fin n, P.sectorAngle k := by
    have hsub : ({i, j} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
    have hsum := Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ ↦ (P.sectorAngle_pos k).le
    simpa [Finset.sum_pair hij] using hsum
  linarith [P.sectorAngle_pos j, P.sum_sectorAngle]

private lemma fin_zero_sub_one_eq_last {n : ℕ} [NeZero n] :
    (0 : Fin n) - 1 = ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩ := by
  rcases Nat.exists_eq_succ_of_ne_zero (NeZero.ne n) with ⟨m, rfl⟩
  ext; simp

private lemma embedXY_planarDir (φ : ℝ) :
    embedXY (planarDir φ) = WithLp.toLp 2 (xyVec φ) := by
  ext k; fin_cases k <;> simp [embedXY_def, planarDir_def]

private lemma creaseRot_pi_or_neg_pi_xyVec {θ ρ δ : ℝ} (hρ : ρ = Real.pi ∨ ρ = -Real.pi) :
    applySO3 (creaseRot θ ρ) (WithLp.toLp 2 (xyVec (θ + δ))) =
      WithLp.toLp 2 (xyVec (θ - δ)) := by
  have hcos : Real.cos ρ = -1 := by rcases hρ with rfl | rfl <;> simp
  have hsin : Real.sin ρ = 0 := by rcases hρ with rfl | rfl <;> simp
  rw [creaseRot_def, applySO3_mul, applySO3_mul]
  have h1 : applySO3 (rotZ (-θ)) (WithLp.toLp 2 (xyVec (θ + δ))) = WithLp.toLp 2 (xyVec δ) := by
    ext k
    have hv := congrFun (rotZ_mulVec_xyVec (-θ) (θ + δ)) k
    simpa [applySO3_def, show θ + δ + -θ = δ by ring] using hv
  have h2 : applySO3 (rotX ρ) (WithLp.toLp 2 (xyVec δ)) = WithLp.toLp 2 (xyVec (-δ)) := by
    ext k; fin_cases k <;> simp [applySO3_def, xyVec_def, hcos, hsin]
  have h3 : applySO3 (rotZ θ) (WithLp.toLp 2 (xyVec (-δ))) = WithLp.toLp 2 (xyVec (θ - δ)) := by
    ext k
    have hv := congrFun (rotZ_mulVec_xyVec θ (-δ)) k
    simpa [applySO3_def, show -δ + θ = θ - δ by ring] using hv
  rw [h1, h2, h3]

/-- Non-self-intersection of adjacent sector interiors excludes flat-folded angles `±π`:
every rigid folded state of a single-vertex crease pattern with `2 ≤ n` satisfies
`-π < ρ i < π`. -/
theorem IsRigidFoldedState.mem_Ioo_pi {n : ℕ} [NeZero n] {P : CreasePattern n} (hn : 2 ≤ n)
    {ρ : Fin n → ℝ} {f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    (hf : IsRigidFoldedState P ρ f) (i : Fin n) :
    ρ i ∈ Set.Ioo (-Real.pi) Real.pi := by
  rw [isRigidFoldedState_iff] at hf
  obtain ⟨_, hIcc, ⟨frames, hstep, hsec⟩, hdisj⟩ := hf
  have hnot : ¬(ρ i = Real.pi ∨ ρ i = -Real.pi) := by
    intro hρ
    let j : Fin n := i - 1
    have hij : i ≠ j := by
      intro h
      have h1 : (1 : Fin n) = 0 := by
        have := congrArg (fun x ↦ i - x) h
        simpa [j] using this
      have hv : (1 : Fin n).1 = (0 : Fin n).1 := congrArg Fin.val h1
      simp [Nat.mod_eq_of_lt (by omega : 1 < n)] at hv
    let δ : ℝ := min (P.sectorAngle i) (P.sectorAngle j) / 2
    have hδ_def : δ = min (P.sectorAngle i) (P.sectorAngle j) / 2 := rfl
    have hδpos : 0 < δ := half_pos (lt_min (P.sectorAngle_pos i) (P.sectorAngle_pos j))
    have hδ_lt_i : δ < P.sectorAngle i := by
      linarith [hδ_def, min_le_left (P.sectorAngle i) (P.sectorAngle j), hδpos]
    have hδ_lt_j : δ < P.sectorAngle j := by
      linarith [hδ_def, min_le_right (P.sectorAngle i) (P.sectorAngle j), hδpos]
    let p₁ : EuclideanSpace ℝ (Fin 2) := planarDir (creaseAngle P i + δ)
    have hp₁_int : p₁ ∈ planarSectorInterior P i :=
      (mem_planarSectorInterior_iff P i p₁).mpr
        ⟨1, one_pos, creaseAngle P i + δ, ⟨by linarith, by linarith⟩, (one_smul _ _).symm⟩
    have hp₁_sec : p₁ ∈ planarSector P i :=
      (mem_planarSector_iff P i p₁).mpr
        ⟨1, zero_le_one, creaseAngle P i + δ, ⟨by linarith, by linarith⟩, (one_smul _ _).symm⟩
    by_cases hi0 : i.1 = 0
    · have hi_eq : i = 0 := Fin.ext hi0
      have hj_eq : j = ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩ := by
        change i - 1 = _; rw [hi_eq]; exact fin_zero_sub_one_eq_last
      let p₂ : EuclideanSpace ℝ (Fin 2) := planarDir (2 * Real.pi - δ)
      have hlast := creaseAngle_last_add P
      have hp₂_int : p₂ ∈ planarSectorInterior P j := by
        rw [mem_planarSectorInterior_iff]
        refine ⟨1, one_pos, 2 * Real.pi - δ, ?_, (one_smul _ _).symm⟩
        rw [hj_eq] at hδ_lt_j ⊢
        exact ⟨by linarith, by linarith⟩
      have hp₂_sec : p₂ ∈ planarSector P j := by
        rw [mem_planarSector_iff]
        refine ⟨1, zero_le_one, 2 * Real.pi - δ, ?_, (one_smul _ _).symm⟩
        rw [hj_eq] at hδ_lt_j ⊢
        exact ⟨by linarith, by linarith⟩
      have hp₂_dir : embedXY p₂ = WithLp.toLp 2 (xyVec (creaseAngle P i - δ)) := by
        rw [embedXY_planarDir, hi_eq, creaseAngle_zero, zero_sub]
        ext k; fin_cases k <;> simp [Real.cos_two_pi_sub, Real.sin_two_pi_sub]
      have hfp : f p₁ = f p₂ := by
        rw [hsec i p₁ hp₁_sec, hsec j p₂ hp₂_sec, hstep i, applySO3_mul,
          embedXY_planarDir, creaseRot_pi_or_neg_pi_xyVec hρ, hp₂_dir]
      exact Set.disjoint_left.mp (hdisj i j hij) ⟨p₁, hp₁_int, rfl⟩ ⟨p₂, hp₂_int, hfp.symm⟩
    · obtain ⟨k, hk⟩ : ∃ k : ℕ, i.1 = k + 1 := Nat.exists_eq_succ_of_ne_zero hi0
      have hklt : k + 1 < n := by omega
      have hi_eq : i = ⟨k + 1, hklt⟩ := Fin.ext hk
      have hj_eq : j = ⟨k, Nat.lt_of_succ_lt hklt⟩ := by
        change i - 1 = _
        have hadd : (⟨k, Nat.lt_of_succ_lt hklt⟩ : Fin n) + 1 = ⟨k + 1, hklt⟩ := by
          ext; simp [Fin.add_def, Nat.mod_eq_of_lt hklt]
        rw [hi_eq, ← hadd, add_sub_cancel_right]
      have hsucc : creaseAngle P i = creaseAngle P j + P.sectorAngle j := by
        rw [hi_eq, hj_eq]; exact creaseAngle_succ P hklt
      let p₂ : EuclideanSpace ℝ (Fin 2) := planarDir (creaseAngle P i - δ)
      have hp₂_int : p₂ ∈ planarSectorInterior P j :=
        (mem_planarSectorInterior_iff P j p₂).mpr
          ⟨1, one_pos, creaseAngle P i - δ, ⟨by linarith, by linarith⟩, (one_smul _ _).symm⟩
      have hp₂_sec : p₂ ∈ planarSector P j :=
        (mem_planarSector_iff P j p₂).mpr
          ⟨1, zero_le_one, creaseAngle P i - δ, ⟨by linarith, by linarith⟩, (one_smul _ _).symm⟩
      have hfp : f p₁ = f p₂ := by
        rw [hsec i p₁ hp₁_sec, hsec j p₂ hp₂_sec, hstep i, applySO3_mul,
          embedXY_planarDir, embedXY_planarDir, creaseRot_pi_or_neg_pi_xyVec hρ]
      exact Set.disjoint_left.mp (hdisj i j hij) ⟨p₁, hp₁_int, rfl⟩ ⟨p₂, hp₂_int, hfp.symm⟩
  have hb := hIcc i
  exact ⟨lt_of_le_of_ne hb.1 fun h ↦ hnot (Or.inr h.symm),
    lt_of_le_of_ne hb.2 fun h ↦ hnot (Or.inl h)⟩

/-- Every configuration-space point `ρ ∈ C(P)` (`2 ≤ n`) lies strictly inside `(-π, π)^n`. -/
theorem InConfigSpace.mem_Ioo_pi {n : ℕ} [NeZero n] {P : CreasePattern n} (hn : 2 ≤ n)
    {ρ : Fin n → ℝ} (hρ : InConfigSpace P ρ) (i : Fin n) :
    ρ i ∈ Set.Ioo (-Real.pi) Real.pi := by
  obtain ⟨f, hf⟩ := (inConfigSpace_iff P ρ).mp hρ
  exact hf.mem_Ioo_pi hn i

/-- Every configuration-space point satisfies Belcastro--Hull closure `F(ρ) = I₃`. -/
theorem InConfigSpace.belcastroHullProduct_eq_one {n : ℕ} [NeZero n] {P : CreasePattern n}
    {ρ : Fin n → ℝ} (hρ : InConfigSpace P ρ) :
    belcastroHullProduct P ρ = 1 := by
  obtain ⟨f, hf⟩ := (inConfigSpace_iff P ρ).mp hρ
  exact belcastroHullProduct_eq_one_of_isRigidFoldedState hf

/-- Positivity of `cos (ρ i / 2)` on `InConfigSpace P` (`2 ≤ n`). -/
theorem InConfigSpace.cos_half_pos {n : ℕ} [NeZero n] {P : CreasePattern n} (hn : 2 ≤ n)
    {ρ : Fin n → ℝ} (hρ : InConfigSpace P ρ) (i : Fin n) :
    0 < Real.cos (ρ i / 2) := by
  have hb := hρ.mem_Ioo_pi hn i
  exact Real.cos_pos_of_mem_Ioo ⟨by linarith [hb.1], by linarith [hb.2]⟩

/-- Non-vanishing of `cos (ρ i / 2)` on `InConfigSpace P` (`2 ≤ n`). -/
theorem InConfigSpace.cos_half_ne_zero {n : ℕ} [NeZero n] {P : CreasePattern n} (hn : 2 ≤ n)
    {ρ : Fin n → ℝ} (hρ : InConfigSpace P ρ) (i : Fin n) :
    Real.cos (ρ i / 2) ≠ 0 :=
  (hρ.cos_half_pos hn i).ne'

/-- Positivity of `cos (ρ i / 4)` on `InConfigSpace P` (`2 ≤ n`). -/
theorem InConfigSpace.cos_quarter_pos {n : ℕ} [NeZero n] {P : CreasePattern n} (hn : 2 ≤ n)
    {ρ : Fin n → ℝ} (hρ : InConfigSpace P ρ) (i : Fin n) :
    0 < Real.cos (ρ i / 4) := by
  have hb := hρ.mem_Ioo_pi hn i
  exact Real.cos_pos_of_mem_Ioo ⟨by linarith [hb.1, Real.pi_pos], by linarith [hb.2, Real.pi_pos]⟩

/-- Non-vanishing of `cos (ρ i / 4)` on `InConfigSpace P` (`2 ≤ n`). -/
theorem InConfigSpace.cos_quarter_ne_zero {n : ℕ} [NeZero n] {P : CreasePattern n} (hn : 2 ≤ n)
    {ρ : Fin n → ℝ} (hρ : InConfigSpace P ρ) (i : Fin n) :
    Real.cos (ρ i / 4) ≠ 0 :=
  (hρ.cos_quarter_pos hn i).ne'

/-! ### 2. Canonical folded map, continuity, and local non-self-intersection -/

/-- Canonical cumulative sector frame `∏_{k ≤ i} creaseRot θ_k ρ_k` in `SO(3)`. -/
noncomputable def foldedFrames {n : ℕ} (P : CreasePattern n) (ρ : Fin n → ℝ) (i : Fin n) :
    Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  (List.ofFn fun k : Fin (i.1 + 1) ↦
    creaseRot (creaseAngle P ⟨k.1, by omega⟩) (ρ ⟨k.1, by omega⟩)).prod

/-- Definitional unfolding of `foldedFrames`. -/
theorem foldedFrames_def {n : ℕ} (P : CreasePattern n) (ρ : Fin n → ℝ) (i : Fin n) :
    foldedFrames P ρ i =
      (List.ofFn fun k : Fin (i.1 + 1) ↦
        creaseRot (creaseAngle P ⟨k.1, by omega⟩) (ρ ⟨k.1, by omega⟩)).prod := (rfl)

@[simp]
private lemma foldedFrames_zero_angle {n : ℕ} (P : CreasePattern n) (i : Fin n) :
    foldedFrames P 0 i = 1 := by
  simp only [foldedFrames_def, Pi.zero_apply, creaseRot_zero_angle, List.ofFn_const,
    List.prod_replicate, one_pow]

private lemma list_prod_ofFn_snoc' {G : Type*} [Monoid G] (m : ℕ) (f : Fin (m + 1) → G) :
    (List.ofFn f).prod = (List.ofFn fun i : Fin m ↦ f i.castSucc).prod * f (Fin.last m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.ofFn_succ, List.prod_cons, ih (fun i ↦ f i.succ),
      List.ofFn_succ (f := fun i : Fin (m + 1) ↦ f i.castSucc), List.prod_cons, mul_assoc]
    rfl

private lemma foldedFrames_step {n : ℕ} [NeZero n] (P : CreasePattern n) (ρ : Fin n → ℝ)
    (hB : belcastroHullProduct P ρ = 1) (i : Fin n) :
    foldedFrames P ρ i = foldedFrames P ρ (i - 1) * creaseRot (creaseAngle P i) (ρ i) := by
  have hC : creaseRotProduct P ρ = 1 := by rw [creaseRotProduct_eq_belcastroHullProduct, hB]
  by_cases hi0 : i.1 = 0
  · have hi_eq : i = 0 := Fin.ext hi0
    have hj_eq : i - 1 = ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩ := by
      rw [hi_eq]; exact fin_zero_sub_one_eq_last
    have hlast : foldedFrames P ρ ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩ = 1 := by
      rw [foldedFrames_def, ← hC, creaseRotProduct_def]
      have hn1 : n - 1 + 1 = n := Nat.sub_add_cancel (NeZero.pos n)
      refine congrArg List.prod ?_
      refine List.ext_getElem (by simp [hn1]) fun k hk1 hk2 ↦ ?_
      simp only [List.getElem_ofFn]
    rw [hj_eq, hlast, one_mul, hi_eq, foldedFrames_def]
    simp
  · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hi0
    have hklt : k + 1 < n := by omega
    have hi_eq : i = ⟨k + 1, hklt⟩ := Fin.ext hk
    have hj_eq : i - 1 = ⟨k, Nat.lt_of_succ_lt hklt⟩ := by
      have hadd : (⟨k, Nat.lt_of_succ_lt hklt⟩ : Fin n) + 1 = ⟨k + 1, hklt⟩ := by
        ext; simp [Fin.add_def, Nat.mod_eq_of_lt hklt]
      rw [hi_eq, ← hadd, add_sub_cancel_right]
    rw [hj_eq]
    rw [hi_eq, foldedFrames_def, foldedFrames_def]
    simpa [Fin.val_castSucc, Fin.val_last] using
      list_prod_ofFn_snoc' (k + 1) fun m : Fin (k + 2) ↦
        creaseRot (creaseAngle P ⟨m.1, by omega⟩) (ρ ⟨m.1, by omega⟩)

private lemma creaseAngle_nonneg {n : ℕ} (P : CreasePattern n) (i : Fin n) :
    0 ≤ creaseAngle P i := by
  rw [creaseAngle_def]
  exact Finset.sum_nonneg fun j _ ↦ by split_ifs <;> linarith [P.sectorAngle_pos j]

private lemma creaseAngle_add_le_two_pi {n : ℕ} (P : CreasePattern n) (i : Fin n) :
    creaseAngle P i + P.sectorAngle i ≤ 2 * Real.pi := by
  rw [creaseAngle_def, ← P.sum_sectorAngle]
  calc (∑ j : Fin n, if j.1 < i.1 then P.sectorAngle j else 0) + P.sectorAngle i
      = ∑ j : Fin n, ((if j.1 < i.1 then P.sectorAngle j else 0) +
          if j = i then P.sectorAngle j else 0) := by
        rw [Finset.sum_add_distrib]; simp
    _ ≤ ∑ j : Fin n, P.sectorAngle j := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        by_cases hlt : j.1 < i.1
        · have hne : j ≠ i := fun h ↦ by subst h; omega
          simp [hlt, hne]
        · by_cases heq : j = i
          · subst heq; simp
          · simp [hlt, heq, (P.sectorAngle_pos j).le]

private lemma creaseAngle_add_sectorAngle_le_of_lt {n : ℕ} (P : CreasePattern n)
    {i j : Fin n} (hlt : i < j) :
    creaseAngle P i + P.sectorAngle i ≤ creaseAngle P j := by
  rw [creaseAngle_def, creaseAngle_def]
  calc (∑ k : Fin n, if k.1 < i.1 then P.sectorAngle k else 0) + P.sectorAngle i
      = ∑ k : Fin n, ((if k.1 < i.1 then P.sectorAngle k else 0) +
          if k = i then P.sectorAngle k else 0) := by
        rw [Finset.sum_add_distrib]; simp
    _ ≤ ∑ k : Fin n, if k.1 < j.1 then P.sectorAngle k else 0 := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        by_cases hk : k.1 < i.1
        · have hkj : k.1 < j.1 := Nat.lt_trans hk hlt
          have hne : k ≠ i := fun h ↦ by subst h; omega
          simp [hk, hkj, hne]
        · by_cases heq : k = i
          · subst heq; simp [show k.1 < j.1 from hlt]
          · simp only [hk, ↓reduceIte, heq, add_zero]
            split_ifs <;> linarith [P.sectorAngle_pos k]

private lemma exists_sector_of_mem_Icc_two_pi {n : ℕ} [NeZero n] (P : CreasePattern n)
    {φ : ℝ} (hφ : φ ∈ Set.Icc 0 (2 * Real.pi)) :
    ∃ i : Fin n, φ ∈ Set.Icc (creaseAngle P i) (creaseAngle P i + P.sectorAngle i) := by
  have hcov : ∀ (k : ℕ) (hk : k < n),
      φ ≤ creaseAngle P ⟨k, hk⟩ + P.sectorAngle ⟨k, hk⟩ →
      ∃ i : Fin n, φ ∈ Set.Icc (creaseAngle P i) (creaseAngle P i + P.sectorAngle i) := by
    intro k
    induction k with
    | zero =>
      intro hk hle
      exact ⟨⟨0, hk⟩, by simpa [creaseAngle_zero] using hφ.1, hle⟩
    | succ k ih =>
      intro hk hle
      by_cases hge : creaseAngle P ⟨k + 1, hk⟩ ≤ φ
      · exact ⟨⟨k + 1, hk⟩, hge, hle⟩
      · push Not at hge
        have hsucc := creaseAngle_succ P hk
        exact ih (Nat.lt_of_succ_lt hk) (by linarith)
  refine hcov (n - 1) (Nat.sub_lt (NeZero.pos n) zero_lt_one) ?_
  rw [creaseAngle_last_add P]
  exact hφ.2

private lemma exists_mem_planarSector {n : ℕ} [NeZero n] (P : CreasePattern n)
    (p : EuclideanSpace ℝ (Fin 2)) :
    ∃ i : Fin n, p ∈ planarSector P i := by
  by_cases hp : p = 0
  · refine ⟨0, (mem_planarSector_iff P 0 p).mpr ⟨0, le_refl 0, creaseAngle P 0,
      ⟨le_refl _, by linarith [P.sectorAngle_pos 0]⟩, ?_⟩⟩
    simp [hp]
  · have hnorm : 0 < ‖p‖ := norm_pos_iff.mpr hp
    let z : ℂ := ⟨p 0 / ‖p‖, p 1 / ‖p‖⟩
    have hz_re : z.re = p 0 / ‖p‖ := rfl
    have hz_im : z.im = p 1 / ‖p‖ := rfl
    have hz_norm : ‖z‖ = 1 := by
      have hsq : (p 0 / ‖p‖) ^ 2 + (p 1 / ‖p‖) ^ 2 = 1 := by
        have hp2 : p 0 ^ 2 + p 1 ^ 2 = ‖p‖ ^ 2 := by
          have h := EuclideanSpace.norm_sq_eq p
          simpa [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs] using h.symm
        field_simp [hnorm.ne']
        linarith
      rw [Complex.norm_def, Complex.normSq_mk]
      simpa [sq] using congrArg Real.sqrt hsq
    have hz_ne : z ≠ 0 := by intro h0; simp [h0] at hz_norm
    have hcos : Real.cos z.arg = p 0 / ‖p‖ := by
      have h := Complex.cos_arg hz_ne
      rwa [hz_norm, div_one, hz_re] at h
    have hsin : Real.sin z.arg = p 1 / ‖p‖ := by
      have h := Complex.sin_arg z
      rwa [hz_norm, div_one, hz_im] at h
    let φ : ℝ := if 0 ≤ z.arg then z.arg else z.arg + 2 * Real.pi
    have harg_gt : -Real.pi < z.arg := Complex.neg_pi_lt_arg z
    have harg_le : z.arg ≤ Real.pi := Complex.arg_le_pi z
    have hφIcc : φ ∈ Set.Icc 0 (2 * Real.pi) := by
      by_cases h0 : 0 ≤ z.arg <;> simp only [φ, h0, ↓reduceIte]
      · exact ⟨h0, by linarith [Real.pi_pos]⟩
      · exact ⟨by linarith, by linarith⟩
    have hcosφ : Real.cos φ = p 0 / ‖p‖ := by
      by_cases h0 : 0 ≤ z.arg <;> simp [φ, h0, hcos, Real.cos_add_two_pi]
    have hsinφ : Real.sin φ = p 1 / ‖p‖ := by
      by_cases h0 : 0 ≤ z.arg <;> simp [φ, h0, hsin, Real.sin_add_two_pi]
    obtain ⟨i, hi⟩ := exists_sector_of_mem_Icc_two_pi P hφIcc
    refine ⟨i, (mem_planarSector_iff P i p).mpr ⟨‖p‖, hnorm.le, φ, hi, ?_⟩⟩
    ext k; fin_cases k
    · simp [planarDir_apply_zero, hcosφ, mul_div_cancel₀ _ hnorm.ne']
    · simp [planarDir_apply_one, hsinφ, mul_div_cancel₀ _ hnorm.ne']

private lemma planarDir_eq_iff_on_two_pi {φ₁ φ₂ : ℝ}
    (h1 : φ₁ ∈ Set.Icc 0 (2 * Real.pi)) (h2 : φ₂ ∈ Set.Icc 0 (2 * Real.pi))
    (heq : planarDir φ₁ = planarDir φ₂) :
    φ₁ = φ₂ ∨ (φ₁ = 0 ∧ φ₂ = 2 * Real.pi) ∨ (φ₁ = 2 * Real.pi ∧ φ₂ = 0) := by
  have hc : Real.cos φ₁ = Real.cos φ₂ := by
    simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq
  have hs : Real.sin φ₁ = Real.sin φ₂ := by
    simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) heq
  have hcos_sub : Real.cos (φ₁ - φ₂) = 1 := by
    rw [Real.cos_sub, hc, hs]; simpa [sq] using Real.cos_sq_add_sin_sq φ₂
  have hsin_half : Real.sin ((φ₁ - φ₂) / 2) = 0 := by
    have h2m : Real.cos (φ₁ - φ₂) = 1 - 2 * Real.sin ((φ₁ - φ₂) / 2) ^ 2 := by
      have h := Real.cos_two_mul ((φ₁ - φ₂) / 2)
      rw [show 2 * ((φ₁ - φ₂) / 2) = φ₁ - φ₂ by ring] at h
      linarith [Real.sin_sq_add_cos_sq ((φ₁ - φ₂) / 2)]
    nlinarith
  by_cases hlt : |(φ₁ - φ₂) / 2| < Real.pi
  · rw [abs_lt] at hlt
    have hz := Real.sin_eq_zero_iff_of_lt_of_lt hlt.1 hlt.2 |>.mp hsin_half
    exact Or.inl (by linarith)
  · have habs : |(φ₁ - φ₂) / 2| ≤ Real.pi := by
      rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    have heq_pi : |(φ₁ - φ₂) / 2| = Real.pi := le_antisymm habs (not_lt.mp hlt)
    rcases abs_cases ((φ₁ - φ₂) / 2) with ⟨hval, _⟩ | ⟨hval, _⟩
    · right; right; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    · right; left; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

private lemma foldedFrames_agree_on_overlap {n : ℕ} [NeZero n] (P : CreasePattern n)
    (ρ : Fin n → ℝ) (hB : belcastroHullProduct P ρ = 1) {i j : Fin n}
    {p : EuclideanSpace ℝ (Fin 2)} (hi : p ∈ planarSector P i) (hj : p ∈ planarSector P j) :
    applySO3 (foldedFrames P ρ i) (embedXY p) = applySO3 (foldedFrames P ρ j) (embedXY p) := by
  by_cases hp0 : p = 0
  · subst hp0; simp
  obtain ⟨r₁, hr₁, φ₁, hφ₁, hp₁⟩ := (mem_planarSector_iff P i p).mp hi
  obtain ⟨r₂, hr₂, φ₂, hφ₂, hp₂⟩ := (mem_planarSector_iff P j p).mp hj
  have hr₁_eq : r₁ = ‖p‖ := by
    rw [hp₁, norm_smul, Real.norm_of_nonneg hr₁, norm_planarDir, mul_one]
  have hr₂_eq : r₂ = ‖p‖ := by
    rw [hp₂, norm_smul, Real.norm_of_nonneg hr₂, norm_planarDir, mul_one]
  have hrpos : 0 < ‖p‖ := norm_pos_iff.mpr hp0
  have hdir : planarDir φ₁ = planarDir φ₂ := by
    have hsm : ‖p‖ • planarDir φ₁ = ‖p‖ • planarDir φ₂ := by
      calc ‖p‖ • planarDir φ₁ = r₁ • planarDir φ₁ := by rw [hr₁_eq]
        _ = p := hp₁.symm
        _ = r₂ • planarDir φ₂ := hp₂
        _ = ‖p‖ • planarDir φ₂ := by rw [hr₂_eq]
    exact smul_right_injective _ hrpos.ne' hsm
  have hI1 : φ₁ ∈ Set.Icc 0 (2 * Real.pi) :=
    ⟨le_trans (creaseAngle_nonneg P i) hφ₁.1, le_trans hφ₁.2 (creaseAngle_add_le_two_pi P i)⟩
  have hI2 : φ₂ ∈ Set.Icc 0 (2 * Real.pi) :=
    ⟨le_trans (creaseAngle_nonneg P j) hφ₂.1, le_trans hφ₂.2 (creaseAngle_add_le_two_pi P j)⟩
  have hfix : ∀ k : Fin n,
      applySO3 (foldedFrames P ρ k) (embedXY (planarDir (creaseAngle P k))) =
        applySO3 (foldedFrames P ρ (k - 1)) (embedXY (planarDir (creaseAngle P k))) := by
    intro k
    rw [foldedFrames_step P ρ hB k, applySO3_mul, embedXY_planarDir]
    congr 1
    ext m
    simp [applySO3_def]
  rcases planarDir_eq_iff_on_two_pi hI1 hI2 hdir with hsame | ⟨h0, h2pi⟩ | ⟨h2pi, h0⟩
  · subst hsame
    rcases lt_trichotomy i j with hij | rfl | hji
    · have hle := creaseAngle_add_sectorAngle_le_of_lt P hij
      have heq_ang : φ₁ = creaseAngle P j := le_antisymm (le_trans hφ₁.2 hle) hφ₂.1
      have hij1 : j - 1 = i := by
        by_cases hstep1 : i.1 + 1 = j.1
        · have hadd : i + 1 = j := by ext; simp [Fin.add_def, hstep1, Nat.mod_eq_of_lt j.2]
          rw [← hadd, add_sub_cancel_right]
        · exfalso
          have h1 := creaseAngle_succ P (show i.1 + 1 < n by omega)
          have h2 := creaseAngle_add_sectorAngle_le_of_lt P
            (show (⟨i.1 + 1, by omega⟩ : Fin n) < j by change i.1 + 1 < j.1; omega)
          linarith [P.sectorAngle_pos ⟨i.1 + 1, by omega⟩, hφ₁.2, hφ₂.1]
      rw [hp₁, embedXY_smul, applySO3_smul, applySO3_smul, heq_ang, hfix j, hij1]
    · rfl
    · have hle := creaseAngle_add_sectorAngle_le_of_lt P hji
      have heq_ang : φ₁ = creaseAngle P i := le_antisymm (le_trans hφ₂.2 hle) hφ₁.1
      have hji1 : i - 1 = j := by
        by_cases hstep1 : j.1 + 1 = i.1
        · have hadd : j + 1 = i := by ext; simp [Fin.add_def, hstep1, Nat.mod_eq_of_lt i.2]
          rw [← hadd, add_sub_cancel_right]
        · exfalso
          have h1 := creaseAngle_succ P (show j.1 + 1 < n by omega)
          have h2 := creaseAngle_add_sectorAngle_le_of_lt P
            (show (⟨j.1 + 1, by omega⟩ : Fin n) < i by change j.1 + 1 < i.1; omega)
          linarith [P.sectorAngle_pos ⟨j.1 + 1, by omega⟩, hφ₁.1, hφ₂.2]
      rw [hp₁, embedXY_smul, applySO3_smul, applySO3_smul, heq_ang, hfix i, hji1]
  · have hi0 : i = 0 := by
      by_contra hne
      have hpos : 0 < i := Fin.pos_iff_ne_zero.mpr hne
      have hle := creaseAngle_add_sectorAngle_le_of_lt P hpos
      rw [creaseAngle_zero, zero_add] at hle
      linarith [P.sectorAngle_pos 0, hφ₁.1]
    have hj_last : j = ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩ := by
      by_contra hne
      have hlt : j < ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩ :=
        lt_of_le_of_ne (Nat.le_sub_one_of_lt j.2) hne
      have hle := creaseAngle_add_sectorAngle_le_of_lt P hlt
      linarith [creaseAngle_last_add P,
        P.sectorAngle_pos ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩, hφ₂.2]
    have hsub : (0 : Fin n) - 1 = j := by rw [hj_last]; exact fin_zero_sub_one_eq_last
    rw [hp₁, h0, hi0, ← creaseAngle_zero P, embedXY_smul, applySO3_smul, applySO3_smul,
      hfix 0, hsub]
  · have hj0 : j = 0 := by
      by_contra hne
      have hpos : 0 < j := Fin.pos_iff_ne_zero.mpr hne
      have hle := creaseAngle_add_sectorAngle_le_of_lt P hpos
      rw [creaseAngle_zero, zero_add] at hle
      linarith [P.sectorAngle_pos 0, hφ₂.1]
    have hi_last : i = ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩ := by
      by_contra hne
      have hlt : i < ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩ :=
        lt_of_le_of_ne (Nat.le_sub_one_of_lt i.2) hne
      have hle := creaseAngle_add_sectorAngle_le_of_lt P hlt
      linarith [creaseAngle_last_add P,
        P.sectorAngle_pos ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩, hφ₁.2]
    have hsub : (0 : Fin n) - 1 = i := by rw [hi_last]; exact fin_zero_sub_one_eq_last
    rw [hp₂, h0, hj0, ← creaseAngle_zero P, embedXY_smul, applySO3_smul, applySO3_smul,
      hfix 0, hsub]

/-- Canonical piecewise-isometric folded map associated with `P : CreasePattern n` and `ρ`. -/
noncomputable def foldedMap {n : ℕ} [NeZero n] (P : CreasePattern n) (ρ : Fin n → ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 3) :=
  applySO3 (foldedFrames P ρ (Classical.choose (exists_mem_planarSector P p))) (embedXY p)

/-- On every closed sector `planarSector P i`, `foldedMap P ρ` agrees with
`applySO3 (foldedFrames P ρ i) ∘ embedXY` whenever `belcastroHullProduct P ρ = 1`. -/
theorem foldedMap_apply_of_mem_planarSector {n : ℕ} [NeZero n] (P : CreasePattern n)
    (ρ : Fin n → ℝ) (hB : belcastroHullProduct P ρ = 1) (i : Fin n)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ planarSector P i) :
    foldedMap P ρ p = applySO3 (foldedFrames P ρ i) (embedXY p) :=
  foldedFrames_agree_on_overlap P ρ hB (Classical.choose_spec (exists_mem_planarSector P p)) hp

private lemma continuous_planarDir : Continuous planarDir := by
  have hfn : planarDir = (WithLp.equiv 2 (Fin 2 → ℝ)).symm ∘
      fun φ : ℝ ↦ (![Real.cos φ, Real.sin φ] : Fin 2 → ℝ) := by
    funext φ; rw [planarDir_def]; rfl
  rw [hfn]
  refine (PiLp.continuous_toLp 2 fun _ : Fin 2 ↦ ℝ).comp (continuous_pi fun k ↦ ?_)
  fin_cases k
  · simpa using Real.continuous_cos
  · simpa using Real.continuous_sin

private lemma isClosed_planarSector {n : ℕ} (P : CreasePattern n) (i : Fin n) :
    IsClosed (planarSector P i) := by
  rw [← isSeqClosed_iff_isClosed]
  intro u p hu hp
  have hu' : ∀ m : ℕ, ∃ r : ℝ, 0 ≤ r ∧
      ∃ φ ∈ Set.Icc (creaseAngle P i) (creaseAngle P i + P.sectorAngle i),
        u m = r • planarDir φ := fun m ↦ (mem_planarSector_iff P i (u m)).mp (hu m)
  choose r hr φ hφ hu_eq using hu'
  have hr_eq : r = fun m ↦ ‖u m‖ := by
    funext m; rw [hu_eq m, norm_smul, Real.norm_of_nonneg (hr m), norm_planarDir, mul_one]
  have hr_tendsto : Filter.Tendsto r Filter.atTop (nhds ‖p‖) := by
    rw [hr_eq]; exact hp.norm
  obtain ⟨φ₀, hφ₀_mem, sub, hsub_mono, hφ_sub⟩ :=
    isCompact_Icc.tendsto_subseq hφ
  have hlim_sub : Filter.Tendsto (u ∘ sub) Filter.atTop (nhds (‖p‖ • planarDir φ₀)) := by
    have heq : u ∘ sub = fun m ↦ r (sub m) • planarDir (φ (sub m)) := by
      funext m; exact hu_eq (sub m)
    rw [heq]
    exact (hr_tendsto.comp hsub_mono.tendsto_atTop).smul
      (continuous_planarDir.continuousAt.tendsto.comp hφ_sub)
  have hp_eq : p = ‖p‖ • planarDir φ₀ :=
    tendsto_nhds_unique (hp.comp hsub_mono.tendsto_atTop) hlim_sub
  exact (mem_planarSector_iff P i p).mpr ⟨‖p‖, norm_nonneg p, φ₀, hφ₀_mem, hp_eq⟩

/-- Continuity of `foldedMap P ρ` when `belcastroHullProduct P ρ = 1`. -/
theorem continuous_foldedMap {n : ℕ} [NeZero n] (P : CreasePattern n) (ρ : Fin n → ℝ)
    (hB : belcastroHullProduct P ρ = 1) :
    Continuous (foldedMap P ρ) := by
  rw [continuous_iff_isClosed]
  intro C hC
  have hpre : foldedMap P ρ ⁻¹' C =
      ⋃ i : Fin n, planarSector P i ∩
        (fun p ↦ applySO3 (foldedFrames P ρ i) (embedXY p)) ⁻¹' C := by
    ext p
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff]
    constructor
    · intro hm
      obtain ⟨i, hi⟩ := exists_mem_planarSector P p
      refine ⟨i, hi, ?_⟩
      rwa [← foldedMap_apply_of_mem_planarSector P ρ hB i hi]
    · rintro ⟨i, hi, hm⟩
      rwa [foldedMap_apply_of_mem_planarSector P ρ hB i hi]
  rw [hpre]
  refine isClosed_iUnion_of_finite fun i ↦ (isClosed_planarSector P i).inter ?_
  have hcont : Continuous (fun p ↦ applySO3 (foldedFrames P ρ i) (embedXY p)) :=
    ((isometry_applySO3 (foldedFrames P ρ i)).comp isometry_embedXY).continuous
  exact hC.preimage hcont

/-- The unfolded state `ρ = 0` is realized as a genuine rigid folded state by `embedXY`. -/
theorem isRigidFoldedState_zero {n : ℕ} [NeZero n] (P : CreasePattern n) :
    IsRigidFoldedState P 0 embedXY := by
  rw [isRigidFoldedState_iff]
  refine ⟨isometry_embedXY.continuous,
    fun _ ↦ ⟨by simp [Real.pi_pos.le], by simp [Real.pi_pos.le]⟩,
    ⟨fun _ ↦ 1, fun _ ↦ by simp, fun _ _ _ ↦ by simp⟩, ?_⟩
  intro i j hij
  rw [Set.disjoint_left]
  rintro _ ⟨p₁, hp₁, rfl⟩ ⟨p₂, hp₂, heq⟩
  obtain ⟨r₁, hr₁, φ₁, hφ₁, rfl⟩ := (mem_planarSectorInterior_iff P i p₁).mp hp₁
  obtain ⟨r₂, hr₂, φ₂, hφ₂, rfl⟩ := (mem_planarSectorInterior_iff P j p₂).mp hp₂
  have hp_eq : r₁ • planarDir φ₁ = r₂ • planarDir φ₂ := isometry_embedXY.injective heq.symm
  have hr_eq : r₁ = r₂ := by
    have h := congrArg norm hp_eq
    simpa [norm_smul, Real.norm_of_nonneg hr₁.le, Real.norm_of_nonneg hr₂.le] using h
  subst hr_eq
  have hdir : planarDir φ₁ = planarDir φ₂ := smul_right_injective _ hr₁.ne' hp_eq
  have hI1 : φ₁ ∈ Set.Icc 0 (2 * Real.pi) :=
    ⟨(creaseAngle_nonneg P i).trans hφ₁.1.le, hφ₁.2.le.trans (creaseAngle_add_le_two_pi P i)⟩
  have hI2 : φ₂ ∈ Set.Icc 0 (2 * Real.pi) :=
    ⟨(creaseAngle_nonneg P j).trans hφ₂.1.le, hφ₂.2.le.trans (creaseAngle_add_le_two_pi P j)⟩
  have h1gt : 0 < φ₁ := lt_of_le_of_lt (creaseAngle_nonneg P i) hφ₁.1
  have h1lt : φ₁ < 2 * Real.pi := lt_of_lt_of_le hφ₁.2 (creaseAngle_add_le_two_pi P i)
  have h2gt : 0 < φ₂ := lt_of_le_of_lt (creaseAngle_nonneg P j) hφ₂.1
  have h2lt : φ₂ < 2 * Real.pi := lt_of_lt_of_le hφ₂.2 (creaseAngle_add_le_two_pi P j)
  have hsame : φ₁ = φ₂ := by
    rcases planarDir_eq_iff_on_two_pi hI1 hI2 hdir with h | ⟨h, _⟩ | ⟨h, _⟩
    · exact h
    · linarith
    · linarith
  subst hsame
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · linarith [creaseAngle_add_sectorAngle_le_of_lt P hlt, hφ₁.2, hφ₂.1]
  · exact hij rfl
  · linarith [creaseAngle_add_sectorAngle_le_of_lt P hgt, hφ₂.2, hφ₁.1]

/-- The unfolded state `0` belongs to `InConfigSpace P` for every single-vertex crease pattern. -/
theorem inConfigSpace_zero {n : ℕ} [NeZero n] (P : CreasePattern n) :
    InConfigSpace P 0 :=
  (inConfigSpace_iff P 0).mpr ⟨embedXY, isRigidFoldedState_zero P⟩

private lemma adjacent_sectors_disjoint {n : ℕ} [NeZero n] (P : CreasePattern n)
    (hsec_lt : ∀ k : Fin n, P.sectorAngle k < Real.pi) (ρ : Fin n → ℝ)
    (hB : belcastroHullProduct P ρ = 1) (hρ : ∀ k : Fin n, |ρ k| < Real.pi)
    {i j : Fin n} (hadj : j - 1 = i) :
    Disjoint (foldedMap P ρ '' planarSectorInterior P i)
      (foldedMap P ρ '' planarSectorInterior P j) := by
  rw [Set.disjoint_left]
  rintro _ ⟨p₁, hp₁, rfl⟩ ⟨p₂, hp₂, heq⟩
  obtain ⟨r₁, hr₁, φ₁, ⟨hφ₁_gt, hφ₁_lt⟩, rfl⟩ := (mem_planarSectorInterior_iff P i p₁).mp hp₁
  obtain ⟨r₂, hr₂, φ₂, ⟨hφ₂_gt, hφ₂_lt⟩, rfl⟩ := (mem_planarSectorInterior_iff P j p₂).mp hp₂
  have hp₁_sec : r₁ • planarDir φ₁ ∈ planarSector P i :=
    (mem_planarSector_iff P i _).mpr ⟨r₁, hr₁.le, φ₁, ⟨hφ₁_gt.le, hφ₁_lt.le⟩, rfl⟩
  have hp₂_sec : r₂ • planarDir φ₂ ∈ planarSector P j :=
    (mem_planarSector_iff P j _).mpr ⟨r₂, hr₂.le, φ₂, ⟨hφ₂_gt.le, hφ₂_lt.le⟩, rfl⟩
  rw [foldedMap_apply_of_mem_planarSector P ρ hB i hp₁_sec,
    foldedMap_apply_of_mem_planarSector P ρ hB j hp₂_sec,
    foldedFrames_step P ρ hB j, hadj, applySO3_mul] at heq
  have heq' : embedXY (r₁ • planarDir φ₁) =
      applySO3 (creaseRot (creaseAngle P j) (ρ j)) (embedXY (r₂ • planarDir φ₂)) := by
    have := congrArg (applySO3 (foldedFrames P ρ i)⁻¹) heq.symm
    simpa [← applySO3_mul] using this
  let w₁ : EuclideanSpace ℝ (Fin 3) :=
    applySO3 (rotZ (-creaseAngle P j)) (embedXY (r₁ • planarDir φ₁))
  let w₂ : EuclideanSpace ℝ (Fin 3) :=
    applySO3 (rotZ (-creaseAngle P j)) (embedXY (r₂ • planarDir φ₂))
  have heq'' : w₁ = applySO3 (rotX (ρ j)) w₂ := by
    have := congrArg (applySO3 (rotZ (-creaseAngle P j))) heq'
    simpa only [w₁, w₂, creaseRot_def, ← applySO3_mul, ← mul_assoc,
      rotZ_neg, inv_mul_cancel, one_mul] using this
  have hw₁ : w₁ 1 < 0 ∧ w₁ 2 = 0 := by
    change (applySO3 (rotZ (-creaseAngle P j)) (embedXY (r₁ • planarDir φ₁))) 1 < 0 ∧
      (applySO3 (rotZ (-creaseAngle P j)) (embedXY (r₁ • planarDir φ₁))) 2 = 0
    rw [embedXY_smul, applySO3_smul, embedXY_planarDir]
    have hv := rotZ_mulVec_xyVec (-creaseAngle P j) φ₁
    have hcoord : applySO3 (rotZ (-creaseAngle P j)) (WithLp.toLp 2 (xyVec φ₁)) =
        WithLp.toLp 2 (xyVec (φ₁ - creaseAngle P j)) := by
      ext m; simpa [applySO3_def, sub_eq_add_neg] using congrFun hv m
    rw [hcoord]
    refine ⟨?_, by simp [xyVec_def]⟩
    simp only [PiLp.smul_apply, smul_eq_mul, xyVec_one]
    by_cases hj0 : j.1 = 0
    · have hj_eq : j = 0 := Fin.ext hj0
      have hi_eq : i = ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩ := by
        rw [← hadj, hj_eq]; exact fin_zero_sub_one_eq_last
      have hlast := creaseAngle_last_add P
      rw [hj_eq, creaseAngle_zero, sub_zero]
      have hlt_i := hsec_lt i
      rw [hi_eq] at hφ₁_gt hφ₁_lt hlt_i
      have hsub_pos : 0 < 2 * Real.pi - φ₁ := by linarith
      have hsub_lt : 2 * Real.pi - φ₁ < Real.pi := by linarith
      have hsin_neg : Real.sin φ₁ < 0 := by
        have hs : Real.sin φ₁ = -Real.sin (2 * Real.pi - φ₁) := by
          have := Real.sin_two_pi_sub φ₁; linarith
        rw [hs]
        linarith [Real.sin_pos_of_pos_of_lt_pi hsub_pos hsub_lt]
      exact mul_neg_of_pos_of_neg hr₁ hsin_neg
    · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hj0
      have hklt : k + 1 < n := by omega
      have hj_eq : j = ⟨k + 1, hklt⟩ := Fin.ext hk
      have hi_eq : i = ⟨k, Nat.lt_of_succ_lt hklt⟩ := by
        rw [← hadj, hj_eq]
        have hadd : (⟨k, Nat.lt_of_succ_lt hklt⟩ : Fin n) + 1 = ⟨k + 1, hklt⟩ := by
          ext; simp [Fin.add_def, Nat.mod_eq_of_lt hklt]
        rw [← hadd, add_sub_cancel_right]
      have hsucc := creaseAngle_succ P hklt
      have hlt_i := hsec_lt i
      have hsub_pos : 0 < creaseAngle P j - φ₁ := by
        rw [hj_eq]; rw [hi_eq] at hφ₁_lt; linarith
      have hsub_lt : creaseAngle P j - φ₁ < Real.pi := by
        rw [hj_eq]; rw [hi_eq] at hφ₁_gt hlt_i; linarith
      have hsin_neg : Real.sin (φ₁ - creaseAngle P j) < 0 := by
        rw [show φ₁ - creaseAngle P j = -(creaseAngle P j - φ₁) by ring, Real.sin_neg]
        linarith [Real.sin_pos_of_pos_of_lt_pi hsub_pos hsub_lt]
      exact mul_neg_of_pos_of_neg hr₁ hsin_neg
  have hw₂ : 0 < w₂ 1 ∧ w₂ 2 = 0 := by
    change 0 < (applySO3 (rotZ (-creaseAngle P j)) (embedXY (r₂ • planarDir φ₂))) 1 ∧
      (applySO3 (rotZ (-creaseAngle P j)) (embedXY (r₂ • planarDir φ₂))) 2 = 0
    rw [embedXY_smul, applySO3_smul, embedXY_planarDir]
    have hv := rotZ_mulVec_xyVec (-creaseAngle P j) φ₂
    have hcoord : applySO3 (rotZ (-creaseAngle P j)) (WithLp.toLp 2 (xyVec φ₂)) =
        WithLp.toLp 2 (xyVec (φ₂ - creaseAngle P j)) := by
      ext m; simpa [applySO3_def, sub_eq_add_neg] using congrFun hv m
    rw [hcoord]
    refine ⟨?_, by simp [xyVec_def]⟩
    simp only [PiLp.smul_apply, smul_eq_mul, xyVec_one]
    have hpos_d : 0 < φ₂ - creaseAngle P j := by linarith
    have hlt_d : φ₂ - creaseAngle P j < Real.pi := by linarith [hsec_lt j]
    exact mul_pos hr₂ (Real.sin_pos_of_pos_of_lt_pi hpos_d hlt_d)
  have hz_eq : 0 = Real.sin (ρ j) * w₂ 1 := by
    have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v.ofLp 2) heq''
    rw [show w₁.ofLp 2 = 0 from hw₁.2, applySO3_def] at h2
    simpa [rotX_mulVec, show w₂.ofLp 2 = 0 from hw₂.2] using h2
  have hsin0 : Real.sin (ρ j) = 0 := by
    rcases mul_eq_zero.mp hz_eq.symm with hs | hw
    · exact hs
    · exfalso; linarith [hw₂.1]
  have hlt_pi := abs_lt.mp (hρ j)
  have hρ0 : ρ j = 0 := Real.sin_eq_zero_iff_of_lt_of_lt hlt_pi.1 hlt_pi.2 |>.mp hsin0
  have hy_eq : w₁ 1 = w₂ 1 := by
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) heq''
    simpa [hρ0] using h1
  linarith [hw₁.1, hw₂.1]

private lemma nonadjacent_planarDir_ne {n : ℕ} [NeZero n] (P : CreasePattern n)
    {i j : Fin n} (hne : i ≠ j) (hn1 : j - 1 ≠ i) (hn2 : i - 1 ≠ j)
    {φ₁ φ₂ : ℝ} (hφ₁ : φ₁ ∈ Set.Icc (creaseAngle P i) (creaseAngle P i + P.sectorAngle i))
    (hφ₂ : φ₂ ∈ Set.Icc (creaseAngle P j) (creaseAngle P j + P.sectorAngle j)) :
    planarDir φ₁ ≠ planarDir φ₂ := by
  intro heq
  have hI1 : φ₁ ∈ Set.Icc 0 (2 * Real.pi) :=
    ⟨le_trans (creaseAngle_nonneg P i) hφ₁.1, le_trans hφ₁.2 (creaseAngle_add_le_two_pi P i)⟩
  have hI2 : φ₂ ∈ Set.Icc 0 (2 * Real.pi) :=
    ⟨le_trans (creaseAngle_nonneg P j) hφ₂.1, le_trans hφ₂.2 (creaseAngle_add_le_two_pi P j)⟩
  rcases planarDir_eq_iff_on_two_pi hI1 hI2 heq with hsame | ⟨h0, h2pi⟩ | ⟨h2pi, h0⟩
  · subst hsame
    rcases lt_trichotomy i j with hij | rfl | hji
    · by_cases hstep : i.1 + 1 = j.1
      · apply hn1
        have hadd : i + 1 = j := by ext; simp [Fin.add_def, hstep, Nat.mod_eq_of_lt j.2]
        rw [← hadd, add_sub_cancel_right]
      · have h1 := creaseAngle_succ P (show i.1 + 1 < n by omega)
        have h2 := creaseAngle_add_sectorAngle_le_of_lt P
          (show (⟨i.1 + 1, by omega⟩ : Fin n) < j by change i.1 + 1 < j.1; omega)
        linarith [P.sectorAngle_pos ⟨i.1 + 1, by omega⟩, hφ₁.2, hφ₂.1]
    · exact hne rfl
    · by_cases hstep : j.1 + 1 = i.1
      · apply hn2
        have hadd : j + 1 = i := by ext; simp [Fin.add_def, hstep, Nat.mod_eq_of_lt i.2]
        rw [← hadd, add_sub_cancel_right]
      · have h1 := creaseAngle_succ P (show j.1 + 1 < n by omega)
        have h2 := creaseAngle_add_sectorAngle_le_of_lt P
          (show (⟨j.1 + 1, by omega⟩ : Fin n) < i by change j.1 + 1 < i.1; omega)
        linarith [P.sectorAngle_pos ⟨j.1 + 1, by omega⟩, hφ₂.2, hφ₁.1]
  · have hi0 : i = 0 := by
      by_contra hne0
      have hpos : 0 < i := Fin.pos_iff_ne_zero.mpr hne0
      have hle := creaseAngle_add_sectorAngle_le_of_lt P hpos
      rw [creaseAngle_zero, zero_add] at hle
      linarith [P.sectorAngle_pos 0, hφ₁.1]
    have hj_last : j = ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩ := by
      by_contra hnel
      have hlt : j < ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩ :=
        lt_of_le_of_ne (Nat.le_sub_one_of_lt j.2) hnel
      have hle := creaseAngle_add_sectorAngle_le_of_lt P hlt
      linarith [creaseAngle_last_add P,
        P.sectorAngle_pos ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩, hφ₂.2]
    exact hn2 (by rw [hi0, hj_last]; exact fin_zero_sub_one_eq_last)
  · have hj0 : j = 0 := by
      by_contra hne0
      have hpos : 0 < j := Fin.pos_iff_ne_zero.mpr hne0
      have hle := creaseAngle_add_sectorAngle_le_of_lt P hpos
      rw [creaseAngle_zero, zero_add] at hle
      linarith [P.sectorAngle_pos 0, hφ₂.1]
    have hi_last : i = ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩ := by
      by_contra hnel
      have hlt : i < ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩ :=
        lt_of_le_of_ne (Nat.le_sub_one_of_lt i.2) hnel
      have hle := creaseAngle_add_sectorAngle_le_of_lt P hlt
      linarith [creaseAngle_last_add P,
        P.sectorAngle_pos ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩, hφ₁.2]
    exact hn1 (by rw [hj0, hi_last]; exact fin_zero_sub_one_eq_last)

private lemma continuous_foldedFrames_entry {n : ℕ} (P : CreasePattern n) (i : Fin n)
    (a b : Fin 3) :
    Continuous fun ρ : Fin n → ℝ ↦
      ((foldedFrames P ρ i : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
        Matrix (Fin 3) (Fin 3) ℝ) a b := by
  have hcont_mul : ∀ (f g : (Fin n → ℝ) → Matrix (Fin 3) (Fin 3) ℝ),
      (∀ r s, Continuous fun ρ ↦ f ρ r s) → (∀ r s, Continuous fun ρ ↦ g ρ r s) →
      ∀ r s, Continuous fun ρ ↦ (f ρ * g ρ) r s := by
    intro f g hf hg r s
    have hfn : (fun ρ ↦ (f ρ * g ρ) r s) =
        fun ρ ↦ f ρ r 0 * g ρ 0 s + f ρ r 1 * g ρ 1 s + f ρ r 2 * g ρ 2 s := by
      funext ρ; simp [Matrix.mul_apply, Fin.sum_univ_three, add_assoc]
    rw [hfn]
    exact (((hf r 0).mul (hg 0 s)).add ((hf r 1).mul (hg 1 s))).add ((hf r 2).mul (hg 2 s))
  have hcont_rotX : ∀ (k : Fin n) (r s : Fin 3), Continuous fun ρ : Fin n → ℝ ↦
      ((rotX (ρ k) : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
        Matrix (Fin 3) (Fin 3) ℝ) r s := by
    intro k r s
    fin_cases r <;> fin_cases s <;> simp only [coe_rotX_apply]
    · exact continuous_const
    · exact continuous_const
    · exact continuous_const
    · exact continuous_const
    · exact Real.continuous_cos.comp (continuous_apply k)
    · exact (Real.continuous_sin.comp (continuous_apply k)).neg
    · exact continuous_const
    · exact Real.continuous_sin.comp (continuous_apply k)
    · exact Real.continuous_cos.comp (continuous_apply k)
  have hcont_crease : ∀ (k : Fin n) (r s : Fin 3), Continuous fun ρ : Fin n → ℝ ↦
      ((creaseRot (creaseAngle P k) (ρ k) : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
        Matrix (Fin 3) (Fin 3) ℝ) r s := by
    intro k r s
    let Zpos : Matrix (Fin 3) (Fin 3) ℝ :=
      (rotZ (creaseAngle P k) : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    let Zneg : Matrix (Fin 3) (Fin 3) ℝ :=
      (rotZ (-creaseAngle P k) : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    have hfn : (fun ρ : Fin n → ℝ ↦
        ((creaseRot (creaseAngle P k) (ρ k) : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
          Matrix (Fin 3) (Fin 3) ℝ) r s) =
        fun ρ ↦ (Zpos *
          ((rotX (ρ k) : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
            Matrix (Fin 3) (Fin 3) ℝ) * Zneg) r s := by
      funext ρ; simp [Zpos, Zneg, creaseRot_def, Submonoid.coe_mul]
    rw [hfn]
    exact hcont_mul _ (fun _ ↦ Zneg)
      (hcont_mul (fun _ ↦ Zpos) _ (fun _ _ ↦ continuous_const) (hcont_rotX k))
      (fun _ _ ↦ continuous_const) r s
  have hprod : ∀ m : ℕ, (hm : m ≤ n) → ∀ r s : Fin 3, Continuous fun ρ : Fin n → ℝ ↦
      (((List.ofFn fun k : Fin m ↦
        creaseRot (creaseAngle P ⟨k.1, by omega⟩) (ρ ⟨k.1, by omega⟩)).prod :
          Matrix.specialOrthogonalGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) r s := by
    intro m
    induction m with
    | zero => intro _ _ _; simpa using continuous_const
    | succ m ih =>
      intro hm r s
      have hfn_snoc : (fun ρ : Fin n → ℝ ↦
          (((List.ofFn fun k : Fin (m + 1) ↦
            creaseRot (creaseAngle P ⟨k.1, by omega⟩) (ρ ⟨k.1, by omega⟩)).prod :
              Matrix.specialOrthogonalGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) r s) =
          fun ρ ↦
            ((((List.ofFn fun k : Fin m ↦
              creaseRot (creaseAngle P ⟨k.1, by omega⟩) (ρ ⟨k.1, by omega⟩)).prod :
                Matrix.specialOrthogonalGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) *
            ((creaseRot (creaseAngle P ⟨m, by omega⟩) (ρ ⟨m, by omega⟩) :
              Matrix.specialOrthogonalGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ)) r s := by
        funext ρ
        rw [list_prod_ofFn_snoc', Submonoid.coe_mul]
        rfl
      rw [hfn_snoc]
      exact hcont_mul _ _ (ih (by omega)) (hcont_crease ⟨m, by omega⟩) r s
  exact hprod (i.1 + 1) (by omega) a b

private lemma norm_applySO3_sub_self_le (Q : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) (hv : ‖v‖ = 1) {ε : ℝ} (hε : 0 ≤ ε)
    (hQ : ∀ a b : Fin 3,
      |((Q : Matrix (Fin 3) (Fin 3) ℝ) - 1) a b| ≤ ε) :
    ‖applySO3 Q v - v‖ ≤ 9 * ε := by
  have hv_coord : ∀ b : Fin 3, |v.ofLp b| ≤ 1 := fun b ↦ by
    have hsq : v.ofLp b ^ 2 ≤ 1 := by
      have hsum : ∑ k : Fin 3, v.ofLp k ^ 2 = 1 := by
        have hn := EuclideanSpace.norm_sq_eq v
        rw [hv, one_pow] at hn
        simpa [Real.norm_eq_abs, sq_abs] using hn.symm
      have hsub : v.ofLp b ^ 2 ≤ ∑ k : Fin 3, v.ofLp k ^ 2 :=
        Finset.single_le_sum (fun k _ ↦ sq_nonneg (v.ofLp k)) (Finset.mem_univ b)
      linarith
    exact abs_le_one_iff_mul_self_le_one.mpr (by simpa [sq] using hsq)
  have hcoord : ∀ a : Fin 3, |(applySO3 Q v - v).ofLp a| ≤ 3 * ε := fun a ↦ by
    have hexp : (applySO3 Q v - v).ofLp a =
        ∑ b : Fin 3, ((Q : Matrix (Fin 3) (Fin 3) ℝ) - 1) a b * v.ofLp b := by
      have hid : ((1 : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ v.ofLp) a = v.ofLp a := by
        rw [Matrix.one_mulVec]
      calc (applySO3 Q v - v).ofLp a
          = (applySO3 Q v).ofLp a - v.ofLp a := rfl
        _ = ((Q : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ v.ofLp) a -
              ((1 : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ v.ofLp) a := by
            rw [hid, applySO3_def]
        _ = ∑ b : Fin 3, ((Q : Matrix (Fin 3) (Fin 3) ℝ) - 1) a b * v.ofLp b := by
            simp [Matrix.mulVec, dotProduct, Finset.sum_sub_distrib, sub_mul]
    rw [hexp]
    calc |∑ b : Fin 3, ((Q : Matrix (Fin 3) (Fin 3) ℝ) - 1) a b * v.ofLp b|
        ≤ ∑ b : Fin 3, |((Q : Matrix (Fin 3) (Fin 3) ℝ) - 1) a b * v.ofLp b| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _b : Fin 3, ε * 1 := by
          refine Finset.sum_le_sum fun b _ ↦ ?_
          rw [abs_mul]
          exact mul_le_mul (hQ a b) (hv_coord b) (abs_nonneg _) hε
      _ = 3 * ε := by simp
  rw [EuclideanSpace.norm_eq]
  have h3ε : |3 * ε| = 3 * ε := abs_of_nonneg (by linarith)
  have hsum_sq : ∑ a : Fin 3, ‖(applySO3 Q v - v).ofLp a‖ ^ 2 ≤ (9 * ε) ^ 2 := by
    calc ∑ a : Fin 3, ‖(applySO3 Q v - v).ofLp a‖ ^ 2
        ≤ ∑ _a : Fin 3, (3 * ε) ^ 2 := by
          refine Finset.sum_le_sum fun a _ ↦ ?_
          rw [Real.norm_eq_abs, sq_abs]
          exact sq_le_sq.mpr (by rw [h3ε]; exact hcoord a)
      _ ≤ (9 * ε) ^ 2 := by simp; nlinarith [sq_nonneg ε]
  exact Real.sqrt_le_iff.mpr ⟨by linarith, hsum_sq⟩

private lemma norm_planarDir_sub_sq (φ₁ φ₂ : ℝ) :
    ‖planarDir φ₁ - planarDir φ₂‖ ^ 2 =
      (Real.cos φ₁ - Real.cos φ₂) ^ 2 + (Real.sin φ₁ - Real.sin φ₂) ^ 2 := by
  have h := EuclideanSpace.norm_sq_eq (planarDir φ₁ - planarDir φ₂)
  simpa [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs] using h

/-- **Local configuration-space realizability**: on any single-vertex crease pattern with all
sector angles strictly less than `π` (and `[NeZero n]`), there exists `δ > 0` such that every
small folding-angle tuple `ρ` (`∀ i, |ρ i| < δ`) satisfying `belcastroHullProduct P ρ = 1`
belongs to `InConfigSpace P` (realized without self-intersections by `foldedMap P ρ`). -/
theorem exists_pos_inConfigSpace_of_sectorAngle_lt_pi {n : ℕ} [NeZero n] (P : CreasePattern n)
    (hsec_lt : ∀ i : Fin n, P.sectorAngle i < Real.pi) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ Real.pi ∧
      ∀ ρ : Fin n → ℝ, (∀ i : Fin n, |ρ i| < δ) →
        belcastroHullProduct P ρ = 1 → InConfigSpace P ρ := by
  let I : Fin n → Set ℝ := fun i ↦ Set.Icc (creaseAngle P i) (creaseAngle P i + P.sectorAngle i)
  let dSq : ℝ × ℝ → ℝ :=
    fun q ↦ (Real.cos q.1 - Real.cos q.2) ^ 2 + (Real.sin q.1 - Real.sin q.2) ^ 2
  have hcont_dSq : Continuous dSq :=
    (((Real.continuous_cos.comp continuous_fst).sub
        (Real.continuous_cos.comp continuous_snd)).pow 2).add
      (((Real.continuous_sin.comp continuous_fst).sub
        (Real.continuous_sin.comp continuous_snd)).pow 2)
  have hsep : ∀ p : Fin n × Fin n,
      ∃ m : ℝ, 0 < m ∧ (p.1 ≠ p.2 → p.2 - 1 ≠ p.1 → p.1 - 1 ≠ p.2 →
        ∀ φ₁ ∈ I p.1, ∀ φ₂ ∈ I p.2, m ≤ ‖planarDir φ₁ - planarDir φ₂‖) := by
    rintro ⟨i, j⟩
    by_cases hna : i ≠ j ∧ j - 1 ≠ i ∧ i - 1 ≠ j
    · obtain ⟨hne, hn1, hn2⟩ := hna
      have hcomp_prod : IsCompact (I i ×ˢ I j) := isCompact_Icc.prod isCompact_Icc
      have hne_prod : (I i ×ˢ I j).Nonempty :=
        ⟨(creaseAngle P i, creaseAngle P j),
          ⟨le_refl _, by linarith [P.sectorAngle_pos i]⟩,
          ⟨le_refl _, by linarith [P.sectorAngle_pos j]⟩⟩
      obtain ⟨⟨φ₁₀, φ₂₀⟩, hmem₀, hmin₀⟩ :=
        hcomp_prod.exists_isMinOn hne_prod hcont_dSq.continuousOn
      have hnorm_pos₀ : 0 < ‖planarDir φ₁₀ - planarDir φ₂₀‖ :=
        norm_pos_iff.mpr (sub_ne_zero.mpr
          (nonadjacent_planarDir_ne P hne hn1 hn2 hmem₀.1 hmem₀.2))
      refine ⟨‖planarDir φ₁₀ - planarDir φ₂₀‖, hnorm_pos₀, fun _ _ _ φ₁ h1 φ₂ h2 ↦ ?_⟩
      have hle_dSq : dSq (φ₁₀, φ₂₀) ≤ dSq (φ₁, φ₂) := isMinOn_iff.mp hmin₀ (φ₁, φ₂) ⟨h1, h2⟩
      have hsq_le : ‖planarDir φ₁₀ - planarDir φ₂₀‖ ^ 2 ≤
          ‖planarDir φ₁ - planarDir φ₂‖ ^ 2 := by
        rw [norm_planarDir_sub_sq, norm_planarDir_sub_sq]
        exact hle_dSq
      nlinarith [norm_nonneg (planarDir φ₁ - planarDir φ₂)]
    · refine ⟨1, one_pos, fun h1 h2 h3 ↦ absurd ⟨h1, h2, h3⟩ hna⟩
  choose m hm_pos hm_sep using hsep
  let mMin : ℝ := Finset.univ.inf' Finset.univ_nonempty m
  have hmMin_pos : 0 < mMin := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun p _ ↦ hm_pos p
  let ε : ℝ := mMin / 20
  have hε_pos : 0 < ε := by positivity
  have hnhds : ∀ (i : Fin n) (a b : Fin 3),
      ∃ δ > 0, ∀ ρ : Fin n → ℝ, (∀ k : Fin n, |ρ k| < δ) →
        |((foldedFrames P ρ i : Matrix (Fin 3) (Fin 3) ℝ) - 1) a b| ≤ ε := by
    intro i a b
    have hc := (continuous_foldedFrames_entry P i a b).continuousAt (x := (0 : Fin n → ℝ))
    rw [Metric.continuousAt_iff] at hc
    obtain ⟨δ, hδ, hball⟩ := hc ε hε_pos
    refine ⟨δ, hδ, fun ρ hρ ↦ ?_⟩
    have hdist : dist ρ 0 < δ := (dist_pi_lt_iff hδ).mpr fun k ↦ by simpa using hρ k
    have hlt := hball hdist
    simp only [foldedFrames_zero_angle, Submonoid.coe_one, Real.dist_eq] at hlt
    exact le_of_lt (by simpa [Matrix.sub_apply] using hlt)
  choose δ_fn hδ_pos hδ_bound using fun q : Fin n × Fin 3 × Fin 3 ↦ hnhds q.1 q.2.1 q.2.2
  let δ₀ : ℝ := Finset.univ.inf' Finset.univ_nonempty δ_fn
  have hδ₀_pos : 0 < δ₀ := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun q _ ↦ hδ_pos q
  let δ : ℝ := min δ₀ (Real.pi / 2)
  have hδ_gt : 0 < δ := lt_min hδ₀_pos (by positivity)
  refine ⟨δ, hδ_gt, le_trans (min_le_right _ _) (by linarith [Real.pi_pos]), ?_⟩
  intro ρ hρ hB
  have hρ_pi : ∀ k : Fin n, |ρ k| < Real.pi := fun k ↦
    lt_of_lt_of_le (hρ k) (le_trans (min_le_right _ _) (by linarith [Real.pi_pos]))
  have hρ_Icc : ∀ k : Fin n, ρ k ∈ Set.Icc (-Real.pi) Real.pi := fun k ↦ by
    have := abs_lt.mp (hρ_pi k); exact ⟨this.1.le, this.2.le⟩
  rw [inConfigSpace_iff]
  refine ⟨foldedMap P ρ, (isRigidFoldedState_iff P ρ (foldedMap P ρ)).mpr
    ⟨continuous_foldedMap P ρ hB, hρ_Icc,
      ⟨foldedFrames P ρ, foldedFrames_step P ρ hB,
        fun i p hp ↦ foldedMap_apply_of_mem_planarSector P ρ hB i hp⟩, ?_⟩⟩
  intro i j hij
  by_cases hadj1 : j - 1 = i
  · exact adjacent_sectors_disjoint P hsec_lt ρ hB hρ_pi hadj1
  · by_cases hadj2 : i - 1 = j
    · exact (adjacent_sectors_disjoint P hsec_lt ρ hB hρ_pi hadj2).symm
    · rw [Set.disjoint_left]
      rintro _ ⟨p₁, hp₁, rfl⟩ ⟨p₂, hp₂, heq⟩
      obtain ⟨r₁, hr₁, φ₁, hφ₁, rfl⟩ := (mem_planarSectorInterior_iff P i p₁).mp hp₁
      obtain ⟨r₂, hr₂, φ₂, hφ₂, rfl⟩ := (mem_planarSectorInterior_iff P j p₂).mp hp₂
      have hp₁_sec : r₁ • planarDir φ₁ ∈ planarSector P i :=
        (mem_planarSector_iff P i _).mpr ⟨r₁, hr₁.le, φ₁, ⟨hφ₁.1.le, hφ₁.2.le⟩, rfl⟩
      have hp₂_sec : r₂ • planarDir φ₂ ∈ planarSector P j :=
        (mem_planarSector_iff P j _).mpr ⟨r₂, hr₂.le, φ₂, ⟨hφ₂.1.le, hφ₂.2.le⟩, rfl⟩
      rw [foldedMap_apply_of_mem_planarSector P ρ hB i hp₁_sec,
        foldedMap_apply_of_mem_planarSector P ρ hB j hp₂_sec] at heq
      have hr_eq : r₁ = r₂ := by
        have hn := congrArg norm heq.symm
        simpa [norm_applySO3, norm_embedXY, norm_smul,
          Real.norm_of_nonneg hr₁.le, Real.norm_of_nonneg hr₂.le] using hn
      subst hr_eq
      have hunit : applySO3 (foldedFrames P ρ i) (embedXY (planarDir φ₁)) =
          applySO3 (foldedFrames P ρ j) (embedXY (planarDir φ₂)) := by
        rw [embedXY_smul, embedXY_smul, applySO3_smul, applySO3_smul] at heq
        exact smul_right_injective _ hr₁.ne' heq.symm
      have hsep_ij : mMin ≤ ‖planarDir φ₁ - planarDir φ₂‖ :=
        le_trans (Finset.inf'_le m (Finset.mem_univ (i, j)))
          (hm_sep (i, j) hij hadj1 hadj2 φ₁ ⟨hφ₁.1.le, hφ₁.2.le⟩ φ₂ ⟨hφ₂.1.le, hφ₂.2.le⟩)
      have hentry : ∀ (s : Fin n) (a b : Fin 3),
          |((foldedFrames P ρ s : Matrix (Fin 3) (Fin 3) ℝ) - 1) a b| ≤ ε := by
        intro s a b
        refine hδ_bound (s, a, b) ρ fun k ↦ lt_of_lt_of_le (hρ k) ?_
        exact le_trans (min_le_left _ _) (Finset.inf'_le δ_fn (Finset.mem_univ (s, a, b)))
      have hb_i := norm_applySO3_sub_self_le (foldedFrames P ρ i) (embedXY (planarDir φ₁))
        (by simp) hε_pos.le (hentry i)
      have hb_j := norm_applySO3_sub_self_le (foldedFrames P ρ j) (embedXY (planarDir φ₂))
        (by simp) hε_pos.le (hentry j)
      have hdiff_norm : ‖embedXY (planarDir φ₁) - embedXY (planarDir φ₂)‖ =
          ‖planarDir φ₁ - planarDir φ₂‖ := isometry_embedXY.dist_eq _ _
      have htri : ‖embedXY (planarDir φ₁) - embedXY (planarDir φ₂)‖ ≤
          ‖applySO3 (foldedFrames P ρ i) (embedXY (planarDir φ₁)) -
            embedXY (planarDir φ₁)‖ +
          ‖applySO3 (foldedFrames P ρ j) (embedXY (planarDir φ₂)) -
            embedXY (planarDir φ₂)‖ := by
        have heq_sub : embedXY (planarDir φ₁) - embedXY (planarDir φ₂) =
            (embedXY (planarDir φ₁) -
              applySO3 (foldedFrames P ρ i) (embedXY (planarDir φ₁))) +
            (applySO3 (foldedFrames P ρ j) (embedXY (planarDir φ₂)) -
              embedXY (planarDir φ₂)) := by
          rw [hunit]; abel
        calc ‖embedXY (planarDir φ₁) - embedXY (planarDir φ₂)‖
            ≤ ‖embedXY (planarDir φ₁) -
                applySO3 (foldedFrames P ρ i) (embedXY (planarDir φ₁))‖ +
              ‖applySO3 (foldedFrames P ρ j) (embedXY (planarDir φ₂)) -
                embedXY (planarDir φ₂)‖ := by
              rw [heq_sub]; exact norm_add_le _ _
          _ = _ := by rw [norm_sub_rev]
      rw [hdiff_norm] at htri
      linarith [show ε = mMin / 20 from rfl, hmMin_pos]

/-- Any continuous path `γ : ℝ → Fin n → ℝ` through `γ 0 = 0` satisfying
`belcastroHullProduct P (γ t) = 1` on `[-r, r]` (`r > 0`) restricts on `[-ε, ε]` for some
`0 < ε ≤ r` to a genuine non-self-intersecting `IsRigidFolding`. -/
theorem exists_isRigidFolding_of_continuous_closure {n : ℕ} [NeZero n] (P : CreasePattern n)
    (hsec_lt : ∀ i : Fin n, P.sectorAngle i < Real.pi)
    {γ : ℝ → Fin n → ℝ} (hcont : Continuous γ) (h0 : γ 0 = 0)
    {r : ℝ} (hr : 0 < r)
    (hclosure : ∀ t : ℝ, |t| ≤ r → belcastroHullProduct P (γ t) = 1) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ r ∧ IsRigidFolding P (-ε) ε (fun t ↦ γ t.1) := by
  obtain ⟨δ, hδ_pos, _, hreal⟩ := exists_pos_inConfigSpace_of_sectorAngle_lt_pi P hsec_lt
  have hc0 := hcont.continuousAt (x := (0 : ℝ))
  rw [Metric.continuousAt_iff] at hc0
  obtain ⟨η, hη_pos, hball⟩ := hc0 δ hδ_pos
  let ε : ℝ := min r (η / 2)
  have hε_pos : 0 < ε := lt_min hr (half_pos hη_pos)
  refine ⟨ε, hε_pos, min_le_left _ _, ?_⟩
  rw [isRigidFolding_iff_forall_inConfigSpace]
  refine ⟨by linarith, hcont.comp continuous_subtype_val, fun t ↦ ?_⟩
  have ht_abs : |t.1| ≤ ε := abs_le.mpr ⟨t.2.1, t.2.2⟩
  have ht_lt_η : dist t.1 0 < η := by
    rw [Real.dist_eq, sub_zero]
    exact lt_of_le_of_lt ht_abs (lt_of_le_of_lt (min_le_right _ _) (by linarith))
  have hγ_dist : dist (γ t.1) 0 < δ := by simpa [h0] using hball ht_lt_η
  refine hreal (γ t.1) (fun i ↦ ?_) (hclosure t.1 (le_trans ht_abs (min_le_left _ _)))
  simpa using (dist_pi_lt_iff hδ_pos).mp hγ_dist i

/-! ### 3. The all-`60°` degree-6 crease pattern `(G₆₀, P₆₀)` -/

/-- The symmetric degree-6 crease pattern `G₆₀` whose six sector angles all equal `π / 3`. -/
noncomputable def g60Pattern : CreasePattern 6 where
  sectorAngle := fun _ ↦ Real.pi / 3
  sectorAngle_pos := fun _ ↦ by positivity
  sum_sectorAngle := by simp [Finset.sum_const]; ring

/-- Every sector angle of `g60Pattern` equals `π / 3`. -/
@[simp]
theorem g60Pattern_sectorAngle (i : Fin 6) : g60Pattern.sectorAngle i = Real.pi / 3 := (rfl)

/-- Cumulative crease angles of `g60Pattern` are `i * (π / 3)`. -/
@[simp]
theorem creaseAngle_g60Pattern (i : Fin 6) :
    creaseAngle g60Pattern i = (i.1 : ℝ) * (Real.pi / 3) := by
  fin_cases i <;>
    simp [creaseAngle_def, Fin.sum_univ_six] <;> ring

/-- Every sector angle of `g60Pattern` is strictly less than `π`. -/
theorem g60Pattern_sectorAngle_lt_pi (i : Fin 6) : g60Pattern.sectorAngle i < Real.pi := by
  simp; linarith [Real.pi_pos]

end Papers.arxiv_2108_12483
