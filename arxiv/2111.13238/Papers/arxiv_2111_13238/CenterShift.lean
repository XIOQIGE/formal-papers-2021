module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Khí-Uí Soo, Bakhadyr Khoussainov, Simone
   Linz, "Quasi-Isometric Graph Simplifications", arXiv:2111.13238,
   https://arxiv.org/abs/2111.13238. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.RootedTree
public import PaperLib.Combinatorics.VertexSpan.BridgeMetric
public import Papers.arxiv_2111_13238.Defs
public import Papers.arxiv_2111_13238.IndepSet

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Center-Shift, the Uniform Eccentricity Property, and Trees

This module formalizes Section 5 of Khí-Uí Soo, Bakhadyr Khoussainov, and Simone Linz,
*Quasi-Isometric Graph Simplifications* (`arXiv:2111.13238`), together with the rooted-tree LCA
and Jordan tree-center infrastructure used here and in Section 6.

## Main definitions

- `centerShift`: `d_G(C_G, φ⁻¹(C_H))` (Definition 5.1).
- `IsUniEcc`: the uniform eccentricity property `d_G(C_G, v) = ecc(v) - rad(G)` for all `v ∈ G`
  (Definition 5.3).
- `treeLCA`: lowest common ancestor of two vertices in a rooted tree.

## Main results

- `eccent_bounds_of_isGraphQuasiIsometry` and
  `eccent_bounds_of_isGraphQuasiIsometry_surjective`: eccentricity distortion under
  `(A, B, C)`- and surjective `(A, B, 0)`-quasi-isometries (sharpened Lemma 5.2), paired with
  `counterexample_lma_q_iso_ecc`.
- `centerShift_le_of_isGraphQuasiIsometry_surjective` and
  `centerShift_le_of_isGraphQuasiIsometry`: center-shift upper bound on uni-ecc graphs
  (Theorem 5.4), paired with
  `counterexample_thm_center_shift_non_surjective`.
- `centerShift_le_of_oneSided`: one-sided quasi-isometry center-shift bound (Corollary 5.5).
- `not_isUniEcc_witness`: concrete non-uni-ecc connected graph witness (Section 5.1).
- `tree_center_eq_singleton_or_pair_adj` and `tree_mem_center_iff_two_mul_eccent_le`:
  Jordan's tree-center characterization (Note 2.3) and midpoint-eccentricity criterion.
- `tree_exists_eccWit_mem_uniquePath`: Lemma 5.6.
- `tree_isUniEcc`: every finite tree satisfies the uni-ecc property (Theorem 5.7).
-/

public section

namespace Papers.arxiv_2111_13238

/-! ### Section 5.0: Center-Shift, Eccentricity Distortion, and Uni-Ecc Graphs -/

section CenterShiftAndUniEcc

variable {V W : Type*}

/-- **Definition 5.1**: the center-shift of a mapping `φ : V → W`
from `G` to `H`, defined as `d_G(C_G, φ⁻¹(C_H))`. -/
noncomputable def centerShift (G : SimpleGraph V) (H : SimpleGraph W) (φ : V → W) : ℕ :=
  setDist G G.center (φ ⁻¹' H.center)

/-- Unfolding equation for `centerShift`. -/
theorem centerShift_eq (G : SimpleGraph V) (H : SimpleGraph W) (φ : V → W) :
    centerShift G H φ = setDist G G.center (φ ⁻¹' H.center) := by
  rfl

/-- **Lemma 5.2** (`\label{lma:q-iso-ecc}`, general `(A, B, C)` form): for any
`(A, B, C)`-quasi-isometry `φ : G → H` between finite connected graphs and every `v ∈ V`,
`(1 / A) * ecc_G(v) - B ≤ ecc_H(φ v) ≤ A * ecc_G(v) + B + C`. -/
theorem eccent_bounds_of_isGraphQuasiIsometry [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} (hG : G.Connected) (hH : H.Connected)
    {A B C : ℕ} {φ : V → W} (hφ : IsGraphQuasiIsometry G H A B C φ) (v : V) :
    (1 / (A : ℝ)) * ((G.eccent v).toNat : ℝ) - (B : ℝ) ≤ ((H.eccent (φ v)).toNat : ℝ) ∧
    ((H.eccent (φ v)).toNat : ℝ) ≤ (A : ℝ) * ((G.eccent v).toNat : ℝ) + (B : ℝ) + (C : ℝ) := by
  rw [isGraphQuasiIsometry_iff] at hφ
  obtain ⟨⟨hA, hq1⟩, hq2⟩ := hφ
  constructor
  · obtain ⟨v', hv'⟩ := exists_isEccWit G v
    have hdv' : G.dist v v' = (G.eccent v).toNat :=
      (isEccWit_iff_dist_eq_toNat_eccent hG).mp hv'
    have hlo := (hq1 v v').1
    have hle : (H.dist (φ v) (φ v') : ℝ) ≤ ((H.eccent (φ v)).toNat : ℝ) := by
      exact_mod_cast dist_le_toNat_eccent_of_connected hH (φ v) (φ v')
    rw [hdv'] at hlo
    linarith
  · obtain ⟨y, hy⟩ := exists_isEccWit H (φ v)
    have hdy : H.dist (φ v) y = (H.eccent (φ v)).toNat :=
      (isEccWit_iff_dist_eq_toNat_eccent hH).mp hy
    obtain ⟨u, hu⟩ := hq2 y
    have hhi := (hq1 v u).2
    have htri : (H.dist (φ v) y : ℝ) ≤ (H.dist (φ v) (φ u) : ℝ) + (H.dist (φ u) y : ℝ) := by
      exact_mod_cast hH.dist_triangle (u := φ v) (v := φ u) (w := y)
    have hcomm : H.dist (φ u) y = H.dist y (φ u) := SimpleGraph.dist_comm
    have hleG : (G.dist v u : ℝ) ≤ ((G.eccent v).toNat : ℝ) := by
      exact_mod_cast dist_le_toNat_eccent_of_connected hG v u
    have hA_nn : (0 : ℝ) ≤ (A : ℝ) := Nat.cast_nonneg A
    have hmul : (A : ℝ) * (G.dist v u : ℝ) ≤ (A : ℝ) * ((G.eccent v).toNat : ℝ) :=
      mul_le_mul_of_nonneg_left hleG hA_nn
    rw [hdy] at htri
    rw [hcomm] at htri
    linarith

/-- **Lemma 5.2** (`\label{lma:q-iso-ecc}`, surjective / `C = 0` form): for any surjective
`(A, B, C)`-quasi-isometry `φ : G → H` (in particular any `(A, B, 0)`-quasi-isometry),
`(1 / A) * ecc_G(v) - B ≤ ecc_H(φ v) ≤ A * ecc_G(v) + B`. -/
theorem eccent_bounds_of_isGraphQuasiIsometry_surjective [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} (hG : G.Connected) (hH : H.Connected)
    {A B C : ℕ} {φ : V → W} (hφ : IsGraphQuasiIsometry G H A B C φ)
    (hsurj : Function.Surjective φ) (v : V) :
    (1 / (A : ℝ)) * ((G.eccent v).toNat : ℝ) - (B : ℝ) ≤ ((H.eccent (φ v)).toNat : ℝ) ∧
    ((H.eccent (φ v)).toNat : ℝ) ≤ (A : ℝ) * ((G.eccent v).toNat : ℝ) + (B : ℝ) := by
  have hφ0 : IsGraphQuasiIsometry G H A B 0 φ := by
    rw [isGraphQuasiIsometry_iff] at hφ ⊢
    refine ⟨hφ.1, fun y ↦ ?_⟩
    obtain ⟨x, rfl⟩ := hsurj y
    exact ⟨x, by simp⟩
  simpa using eccent_bounds_of_isGraphQuasiIsometry hG hH hφ0 v

/-- Counterexample showing that Lemma 5.2 requires `C = 0` (surjectivity)
for its literal upper bound `ecc_H(φ v) ≤ A * ecc_G(v) + B`: the map `0 ↦ 0` from `pathGraph 1` to
`pathGraph 3` is a `(1, 0, 2)`-quasi-isometry with `ecc_H(φ 0) = 2 > 1 * ecc_G(0) + 0 = 0`. -/
theorem counterexample_lma_q_iso_ecc :
    let G := SimpleGraph.pathGraph 1
    let H := SimpleGraph.pathGraph 3
    let φ : Fin 1 → Fin 3 := fun _ ↦ 0
    G.Connected ∧ H.Connected ∧ IsGraphQuasiIsometry G H 1 0 2 φ ∧
      ¬ (((H.eccent (φ 0)).toNat : ℝ) ≤ (1 : ℝ) * ((G.eccent 0).toNat : ℝ) + (0 : ℝ)) := by
  intro G H φ
  have hG : G.Connected := SimpleGraph.connected_pathGraph.mpr (by omega)
  have hH : H.Connected := SimpleGraph.connected_pathGraph.mpr (by omega)
  refine ⟨hG, hH, ?_, ?_⟩
  · rw [isGraphQuasiIsometry_iff]
    refine ⟨⟨le_rfl, fun x y ↦ ?_⟩, fun y ↦ ⟨0, ?_⟩⟩
    · have hxy : x = y := Subsingleton.elim x y
      subst hxy
      simp
    · rw [dist_pathGraph_eq]
      have hy : y.val < 3 := y.isLt
      have hle : Int.natAbs ((y.val : ℤ) - ((0 : Fin 3).val : ℤ)) ≤ 2 := by
        simp only [Fin.val_zero]
        omega
      exact_mod_cast hle
  · have heccG : (G.eccent 0).toNat = 0 := by
      have : G.eccent 0 = 0 := G.eccent_eq_zero_of_subsingleton 0
      simp [this]
    have hd02 : H.dist 0 2 = 2 := by
      rw [dist_pathGraph_eq]
      decide
    have heccH_ge : 2 ≤ (H.eccent (φ 0)).toNat := by
      have hle := dist_le_toNat_eccent_of_connected hH 0 2
      simpa [φ, hd02] using hle
    have hreal : (2 : ℝ) ≤ ((H.eccent (φ 0)).toNat : ℝ) := by exact_mod_cast heccH_ge
    rw [heccG]
    push_cast
    linarith

/-- **Definition 5.3**: a graph `G` has the uniform eccentricity
(*uni-ecc*) property if `d_G(v, C_G) + rad(G) = ecc(v)` (equivalently
`d_G(v, C_G) = ecc(v) - rad(G)`) for every vertex `v ∈ V`. -/
def IsUniEcc (G : SimpleGraph V) : Prop :=
  ∀ v : V, vertSetDist G v G.center + G.radius.toNat = (G.eccent v).toNat

/-- Characterization of `IsUniEcc` in integer subtraction form matching
`d_G(C_G, v) = ecc(v) - rad(G)`. -/
theorem isUniEcc_iff_int [Finite V] {G : SimpleGraph V} (hG : G.Connected) :
    IsUniEcc G ↔
      ∀ v : V, (vertSetDist G v G.center : ℤ) =
        ((G.eccent v).toNat : ℤ) - (G.radius.toNat : ℤ) := by
  unfold IsUniEcc
  constructor
  · intro h v
    have hv := h v
    omega
  · intro h v
    have hv := h v
    have hrad := toNat_radius_le_toNat_eccent_of_connected hG v
    omega

/-- In any finite connected graph `G`, Proposition 2.2 yields `ecc(v) - rad(G) ≤ d_G(v, C_G)`
(Section 5.1, line 605). -/
theorem eccent_sub_radius_le_vertSetDist [Finite V] {G : SimpleGraph V} (hG : G.Connected)
    (v : V) :
    (G.eccent v).toNat - G.radius.toNat ≤ vertSetDist G v G.center := by
  have : Nonempty V := hG.nonempty
  obtain ⟨c, hc, hdist⟩ := exists_dist_eq_vertSetDist_of_connected hG G.center_nonempty v
  have hcecc : (G.eccent c).toNat = G.radius.toNat :=
    (mem_center_iff_toNat_eccent_eq hG c).mp hc
  have hdiff := abs_eccent_sub_eccent_le_dist hG v c
  rw [abs_le] at hdiff
  rw [hcecc, hdist] at hdiff
  omega

/-- **Theorem 5.4** (`\label{thm:center-shift-2side}`, general `(A, B, C)` form): for a finite
connected uni-ecc graph `G`, a finite connected graph `H`, and an `(A, B, C)`-quasi-isometry
`φ : G → H` whose center preimage `φ⁻¹(C_H)` is nonempty,
`centerShift G H φ ≤ (A - 1 / A) * rad(H) + A * B + (B + C) / A`. -/
theorem centerShift_le_of_isGraphQuasiIsometry [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} (hG : G.Connected) (hH : H.Connected)
    (huni : IsUniEcc G) {A B C : ℕ} {φ : V → W}
    (hφ : IsGraphQuasiIsometry G H A B C φ) (hne : (φ ⁻¹' H.center).Nonempty) :
    (centerShift G H φ : ℝ) ≤
      ((A : ℝ) - 1 / (A : ℝ)) * (H.radius.toNat : ℝ) +
        (A : ℝ) * (B : ℝ) + ((B : ℝ) + (C : ℝ)) / (A : ℝ) := by
  have hA1 : 1 ≤ A := (isGraphQuasiIsometry_iff G H A B C φ).mp hφ |>.1.1
  have hA_pos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hA1
  have : Nonempty V := hG.nonempty
  obtain ⟨g, hg⟩ := G.center_nonempty
  obtain ⟨v, hv⟩ := hne
  have hcs_le : (centerShift G H φ : ℝ) ≤ (vertSetDist G v G.center : ℝ) := by
    exact_mod_cast setDist_le_vertSetDist_of_connected hG G.center_nonempty hv
  have huni_v : (vertSetDist G v G.center : ℝ) =
      ((G.eccent v).toNat : ℝ) - ((G.eccent g).toNat : ℝ) := by
    have hv_eq := huni v
    have hg_eq : (G.eccent g).toNat = G.radius.toNat :=
      (mem_center_iff_toNat_eccent_eq hG g).mp hg
    have hnat : vertSetDist G v G.center + (G.eccent g).toNat = (G.eccent v).toNat := by
      rw [hg_eq]
      exact hv_eq
    have hreal : (vertSetDist G v G.center : ℝ) + ((G.eccent g).toNat : ℝ) =
        ((G.eccent v).toNat : ℝ) := by
      exact_mod_cast hnat
    linarith
  have hv_bound := (eccent_bounds_of_isGraphQuasiIsometry hG hH hφ v).1
  have hg_bound := (eccent_bounds_of_isGraphQuasiIsometry hG hH hφ g).2
  have hv_eccG :
      ((G.eccent v).toNat : ℝ) ≤ (A : ℝ) * (((H.eccent (φ v)).toNat : ℝ) + (B : ℝ)) := by
    have h1 : (1 / (A : ℝ)) * ((G.eccent v).toNat : ℝ) ≤
        ((H.eccent (φ v)).toNat : ℝ) + (B : ℝ) := by
      linarith
    have hm := mul_le_mul_of_nonneg_left h1 (le_of_lt hA_pos)
    have hsimp : (A : ℝ) * ((1 / (A : ℝ)) * ((G.eccent v).toNat : ℝ)) =
        ((G.eccent v).toNat : ℝ) := by
      field_simp
    linarith
  have hg_eccG : -((G.eccent g).toNat : ℝ) ≤
      -(1 / (A : ℝ)) * (((H.eccent (φ g)).toNat : ℝ) - (B : ℝ) - (C : ℝ)) := by
    have h1 : ((H.eccent (φ g)).toNat : ℝ) - (B : ℝ) - (C : ℝ) ≤
        (A : ℝ) * ((G.eccent g).toNat : ℝ) := by
      linarith
    have hm := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 1 / (A : ℝ))
    have hsimp : (1 / (A : ℝ)) * ((A : ℝ) * ((G.eccent g).toNat : ℝ)) =
        ((G.eccent g).toNat : ℝ) := by
      field_simp
    linarith
  have hv_rad : ((H.eccent (φ v)).toNat : ℝ) = (H.radius.toNat : ℝ) := by
    exact_mod_cast (mem_center_iff_toNat_eccent_eq hH (φ v)).mp hv
  have hg_rad : (H.radius.toNat : ℝ) ≤ ((H.eccent (φ g)).toNat : ℝ) := by
    exact_mod_cast toNat_radius_le_toNat_eccent_of_connected hH (φ g)
  have hmul_rad : (1 / (A : ℝ)) * (H.radius.toNat : ℝ) ≤
      (1 / (A : ℝ)) * ((H.eccent (φ g)).toNat : ℝ) :=
    mul_le_mul_of_nonneg_left hg_rad (by positivity)
  have hring :
      (A : ℝ) * ((H.radius.toNat : ℝ) + (B : ℝ)) -
        (1 / (A : ℝ)) * ((H.radius.toNat : ℝ) - (B : ℝ) - (C : ℝ)) =
      ((A : ℝ) - 1 / (A : ℝ)) * (H.radius.toNat : ℝ) +
        (A : ℝ) * (B : ℝ) + ((B : ℝ) + (C : ℝ)) / (A : ℝ) := by
    ring
  rw [hv_rad] at hv_eccG
  have hstep : -(1 / (A : ℝ)) * (((H.eccent (φ g)).toNat : ℝ) - (B : ℝ) - (C : ℝ)) ≤
      -(1 / (A : ℝ)) * ((H.radius.toNat : ℝ) - (B : ℝ) - (C : ℝ)) := by
    linarith
  linarith

/-- **Theorem 5.4**: for a finite connected uni-ecc graph `G`,
a finite connected graph `H`, and a surjective `(A, B, C)`-quasi-isometry `φ : G → H` (per
Definition 5.1, equivalently an `(A, B, 0)`-quasi-isometry),
`centerShift G H φ ≤ (A - 1 / A) * rad(H) + A * B + B / A`. -/
theorem centerShift_le_of_isGraphQuasiIsometry_surjective [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} (hG : G.Connected) (hH : H.Connected)
    (huni : IsUniEcc G) {A B C : ℕ} {φ : V → W}
    (hφ : IsGraphQuasiIsometry G H A B C φ) (hsurj : Function.Surjective φ) :
    (centerShift G H φ : ℝ) ≤
      ((A : ℝ) - 1 / (A : ℝ)) * (H.radius.toNat : ℝ) +
        (A : ℝ) * (B : ℝ) + (B : ℝ) / (A : ℝ) := by
  have : Nonempty W := hH.nonempty
  obtain ⟨w, hw⟩ := H.center_nonempty
  obtain ⟨v, rfl⟩ := hsurj w
  have hφ0 : IsGraphQuasiIsometry G H A B 0 φ := by
    rw [isGraphQuasiIsometry_iff] at hφ ⊢
    refine ⟨hφ.1, fun y ↦ ?_⟩
    obtain ⟨x, rfl⟩ := hsurj y
    exact ⟨x, by simp⟩
  simpa using centerShift_le_of_isGraphQuasiIsometry hG hH huni hφ0 ⟨v, hw⟩

/-- **Corollary 5.5**: for a finite connected uni-ecc graph `G`,
a finite connected graph `H`, and a surjective mapping `φ : V → W` satisfying
`(1 / A) * d_G(x, y) - B ≤ d_H(φ x, φ y) ≤ d_G(x, y)` (with `1 ≤ A`),
`centerShift G H φ ≤ (A - 1) * rad(H) + A * B`. -/
theorem centerShift_le_of_oneSided [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} (hG : G.Connected) (hH : H.Connected)
    (huni : IsUniEcc G) {A B : ℕ} (hA : 1 ≤ A) {φ : V → W}
    (hsurj : Function.Surjective φ)
    (hineq : ∀ x y : V,
      (1 / (A : ℝ)) * (G.dist x y : ℝ) - (B : ℝ) ≤ (H.dist (φ x) (φ y) : ℝ) ∧
      (H.dist (φ x) (φ y) : ℝ) ≤ (G.dist x y : ℝ)) :
    (centerShift G H φ : ℝ) ≤
      ((A : ℝ) - 1) * (H.radius.toNat : ℝ) + (A : ℝ) * (B : ℝ) := by
  have hA_pos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hA
  have : Nonempty V := hG.nonempty
  have : Nonempty W := hH.nonempty
  obtain ⟨g, hg⟩ := G.center_nonempty
  obtain ⟨w, hw⟩ := H.center_nonempty
  obtain ⟨v, hφv⟩ := hsurj w
  have hv_mem : v ∈ φ ⁻¹' H.center := by
    rw [Set.mem_preimage, hφv]
    exact hw
  have hcs_le : (centerShift G H φ : ℝ) ≤ (vertSetDist G v G.center : ℝ) := by
    exact_mod_cast setDist_le_vertSetDist_of_connected hG G.center_nonempty hv_mem
  have huni_v : (vertSetDist G v G.center : ℝ) =
      ((G.eccent v).toNat : ℝ) - ((G.eccent g).toNat : ℝ) := by
    have hv_eq := huni v
    have hg_eq : (G.eccent g).toNat = G.radius.toNat :=
      (mem_center_iff_toNat_eccent_eq hG g).mp hg
    have hnat : vertSetDist G v G.center + (G.eccent g).toNat = (G.eccent v).toNat := by
      rw [hg_eq]
      exact hv_eq
    have hreal : (vertSetDist G v G.center : ℝ) + ((G.eccent g).toNat : ℝ) =
        ((G.eccent v).toNat : ℝ) := by
      exact_mod_cast hnat
    linarith
  have hv_eccG : ((G.eccent v).toNat : ℝ) ≤ (A : ℝ) * ((H.radius.toNat : ℝ) + (B : ℝ)) := by
    obtain ⟨v', hv'⟩ := exists_isEccWit G v
    have hdv' : G.dist v v' = (G.eccent v).toNat :=
      (isEccWit_iff_dist_eq_toNat_eccent hG).mp hv'
    have hlo := (hineq v v').1
    have hleH : (H.dist (φ v) (φ v') : ℝ) ≤ ((H.eccent (φ v)).toNat : ℝ) := by
      exact_mod_cast dist_le_toNat_eccent_of_connected hH (φ v) (φ v')
    have hradH : ((H.eccent (φ v)).toNat : ℝ) = (H.radius.toNat : ℝ) := by
      exact_mod_cast (mem_center_iff_toNat_eccent_eq hH (φ v)).mp hv_mem
    rw [hdv'] at hlo
    have h1 : (1 / (A : ℝ)) * ((G.eccent v).toNat : ℝ) ≤ (H.radius.toNat : ℝ) + (B : ℝ) := by
      linarith
    have hm := mul_le_mul_of_nonneg_left h1 (le_of_lt hA_pos)
    have hsimp : (A : ℝ) * ((1 / (A : ℝ)) * ((G.eccent v).toNat : ℝ)) =
        ((G.eccent v).toNat : ℝ) := by
      field_simp
    linarith
  have hg_eccG : (H.radius.toNat : ℝ) ≤ ((G.eccent g).toNat : ℝ) := by
    obtain ⟨y, hy⟩ := exists_isEccWit H (φ g)
    obtain ⟨u, rfl⟩ := hsurj y
    have hdy : H.dist (φ g) (φ u) = (H.eccent (φ g)).toNat :=
      (isEccWit_iff_dist_eq_toNat_eccent hH).mp hy
    have hhi := (hineq g u).2
    have hleG : (G.dist g u : ℝ) ≤ ((G.eccent g).toNat : ℝ) := by
      exact_mod_cast dist_le_toNat_eccent_of_connected hG g u
    have hrad : (H.radius.toNat : ℝ) ≤ ((H.eccent (φ g)).toNat : ℝ) := by
      exact_mod_cast toNat_radius_le_toNat_eccent_of_connected hH (φ g)
    rw [hdy] at hhi
    linarith
  linarith

end CenterShiftAndUniEcc

/-! ### Section 5.1: Rooted-Tree LCA, Jordan's Tree Center Theorem, and Uni-Ecc for Trees -/

section TreeLCAAndCenter

variable {V : Type*} {T : SimpleGraph V}

/-- Lowest common ancestor `treeLCA hT r x y` of `x` and `y` in the tree `T` rooted at `r`:
the common ancestor of `x` and `y` at maximum distance from `r`. -/
noncomputable def treeLCA (hT : T.IsTree) (r x y : V) : V := by
  classical
  let S : Finset V :=
    ((hT.uniquePath r x).support.filter (fun z ↦ z ∈ (hT.uniquePath r y).support)).toFinset
  have hS : S.Nonempty := ⟨r, by simp [S, SimpleGraph.Walk.start_mem_support]⟩
  exact (Finset.exists_max_image S (fun z ↦ T.dist r z) hS).choose

/-- `treeLCA hT r x y` is a common ancestor of `x` and `y` maximizing distance from `r`. -/
theorem treeLCA_spec (hT : T.IsTree) (r x y : V) :
    hT.IsAncestor r (treeLCA hT r x y) x ∧
    hT.IsAncestor r (treeLCA hT r x y) y ∧
    ∀ z : V, hT.IsAncestor r z x → hT.IsAncestor r z y →
      T.dist r z ≤ T.dist r (treeLCA hT r x y) := by
  classical
  let S : Finset V :=
    ((hT.uniquePath r x).support.filter (fun z ↦ z ∈ (hT.uniquePath r y).support)).toFinset
  have hS : S.Nonempty := ⟨r, by simp [S, SimpleGraph.Walk.start_mem_support]⟩
  have hspec := (Finset.exists_max_image S (fun z ↦ T.dist r z) hS).choose_spec
  change treeLCA hT r x y ∈ S ∧ ∀ z ∈ S, T.dist r z ≤ T.dist r (treeLCA hT r x y) at hspec
  have hmem : treeLCA hT r x y ∈ (hT.uniquePath r x).support ∧
      treeLCA hT r x y ∈ (hT.uniquePath r y).support := by
    simpa [S] using hspec.1
  refine ⟨hmem.1, hmem.2, fun z hzx hzy ↦ ?_⟩
  have hzS : z ∈ S := by
    simp only [S, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    exact ⟨hzx, hzy⟩
  exact hspec.2 z hzS

/-- `treeLCA hT r x y` is symmetric in `x` and `y`. -/
theorem treeLCA_comm (hT : T.IsTree) (r x y : V) :
    treeLCA hT r x y = treeLCA hT r y x := by
  obtain ⟨h1x, h1y, h1max⟩ := treeLCA_spec hT r x y
  obtain ⟨h2y, h2x, h2max⟩ := treeLCA_spec hT r y x
  have hle1 : T.dist r (treeLCA hT r x y) ≤ T.dist r (treeLCA hT r y x) := h2max _ h1y h1x
  have hle2 : T.dist r (treeLCA hT r y x) ≤ T.dist r (treeLCA hT r x y) := h1max _ h2x h2y
  have heq_dist : T.dist r (treeLCA hT r x y) = T.dist r (treeLCA hT r y x) :=
    le_antisymm hle1 hle2
  have ha1 : T.dist r (treeLCA hT r x y) + T.dist (treeLCA hT r x y) x = T.dist r x :=
    hT.isAncestor_iff_dist_add_dist_eq.mp h1x
  have ha2 : T.dist r (treeLCA hT r y x) + T.dist (treeLCA hT r y x) x = T.dist r x :=
    hT.isAncestor_iff_dist_add_dist_eq.mp h2x
  have hsplit := hT.uniquePath_append_of_mem_support h1x
  have hu2 : treeLCA hT r y x ∈
      ((hT.uniquePath r (treeLCA hT r x y)).append
        (hT.uniquePath (treeLCA hT r x y) x)).support := by
    rw [hsplit]
    exact h2x
  rw [SimpleGraph.Walk.mem_support_append_iff] at hu2
  rcases hu2 with hleft | hright
  · have hd := hT.dist_add_dist_eq_of_mem_uniquePath_support hleft
    have h0 : T.dist (treeLCA hT r y x) (treeLCA hT r x y) = 0 := by omega
    exact (hT.connected.dist_eq_zero_iff.mp h0).symm
  · have hd := hT.dist_add_dist_eq_of_mem_uniquePath_support hright
    have h0 : T.dist (treeLCA hT r x y) (treeLCA hT r y x) = 0 := by omega
    exact hT.connected.dist_eq_zero_iff.mp h0

/-- On a single root-to-vertex path `r ↝ v`, an ancestor `a` with `d(r, a) ≤ d(r, b)` is an
ancestor of `b`. -/
theorem isAncestor_of_isAncestor_of_dist_le (hT : T.IsTree) {r a b v : V}
    (ha : hT.IsAncestor r a v) (hb : hT.IsAncestor r b v)
    (hle : T.dist r a ≤ T.dist r b) :
    hT.IsAncestor r a b := by
  have hsplit := hT.uniquePath_append_of_mem_support hb
  have ha' : a ∈ ((hT.uniquePath r b).append (hT.uniquePath b v)).support := by
    rw [hsplit]
    exact ha
  rw [SimpleGraph.Walk.mem_support_append_iff] at ha'
  rcases ha' with hleft | hright
  · exact hleft
  · have h1 := hT.isAncestor_iff_dist_add_dist_eq.mp ha
    have h2 := hT.isAncestor_iff_dist_add_dist_eq.mp hb
    have h3 := hT.dist_add_dist_eq_of_mem_uniquePath_support hright
    have h0 : T.dist b a = 0 := by omega
    have heq : b = a := hT.connected.dist_eq_zero_iff.mp h0
    subst heq
    exact hT.isAncestor_refl r b

/-- Every common ancestor of `x` and `y` in `(T, r)` is an ancestor of `treeLCA hT r x y`. -/
theorem isAncestor_treeLCA_of_isAncestor (hT : T.IsTree) {r x y z : V}
    (hzx : hT.IsAncestor r z x) (hzy : hT.IsAncestor r z y) :
    hT.IsAncestor r z (treeLCA hT r x y) := by
  obtain ⟨hux, -, hmax⟩ := treeLCA_spec hT r x y
  exact isAncestor_of_isAncestor_of_dist_le hT hzx hux (hmax z hzx hzy)

private theorem start_notMem_tail_support {G : SimpleGraph V} {u v : V}
    {p : G.Walk u v} (hp : p.IsPath) :
    u ∉ p.support.tail := by
  cases p with
  | nil => simp
  | cons _ r =>
    have hnd := hp.support_nodup
    rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
    simpa [SimpleGraph.Walk.support_cons] using hnd.1

/-- The unique path `x ↝ y` in a tree splits at `u = treeLCA hT r x y` into
`(x ↝ u).append (u ↝ y)`. -/
theorem uniquePath_eq_append_treeLCA (hT : T.IsTree) (r x y : V) :
    hT.uniquePath x y =
      (hT.uniquePath x (treeLCA hT r x y)).append (hT.uniquePath (treeLCA hT r x y) y) := by
  obtain ⟨hux, huy, hmax⟩ := treeLCA_spec hT r x y
  set u := treeLCA hT r x y
  let p₁ := hT.uniquePath x u
  let p₂ := hT.uniquePath u y
  have hp_path : (p₁.append p₂).IsPath := by
    rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_append, List.nodup_append]
    refine ⟨(hT.uniquePath_isPath x u).support_nodup,
      (hT.uniquePath_isPath u y).support_nodup.tail, fun a ha b hb hab ↦ ?_⟩
    subst hab
    have ha_ne : a ≠ u := by
      intro heq
      have hb' : a ∈ (hT.uniquePath u y).support.tail := hb
      rw [heq] at hb'
      exact start_notMem_tail_support (hT.uniquePath_isPath u y) hb'
    have ha_ux : a ∈ (hT.uniquePath u x).support := by
      have hrev := hT.uniquePath_reverse x u
      rw [← hrev, SimpleGraph.Walk.support_reverse, List.mem_reverse]
      exact ha
    have ha_uy : a ∈ (hT.uniquePath u y).support := List.mem_of_mem_tail hb
    have hax : hT.IsAncestor r a x := by
      have hsplit := hT.uniquePath_append_of_mem_support hux
      rw [SimpleGraph.IsTree.isAncestor_def, ← hsplit, SimpleGraph.Walk.mem_support_append_iff]
      exact Or.inr ha_ux
    have hay : hT.IsAncestor r a y := by
      have hsplit := hT.uniquePath_append_of_mem_support huy
      rw [SimpleGraph.IsTree.isAncestor_def, ← hsplit, SimpleGraph.Walk.mem_support_append_iff]
      exact Or.inr ha_uy
    have hle : T.dist r a ≤ T.dist r u := hmax a hax hay
    have hua : T.dist r u + T.dist u a = T.dist r a := by
      have h1 := hT.isAncestor_iff_dist_add_dist_eq.mp hux
      have h2 := hT.dist_add_dist_eq_of_mem_uniquePath_support ha_ux
      have h3 := hT.isAncestor_iff_dist_add_dist_eq.mp hax
      omega
    have hpos : 0 < T.dist u a := hT.connected.pos_dist_of_ne ha_ne.symm
    omega
  exact (hT.uniquePath_eq_of_isPath hp_path).symm

/-- `treeLCA hT r x y` lies on `hT.uniquePath x y`. -/
theorem treeLCA_mem_uniquePath_support (hT : T.IsTree) (r x y : V) :
    treeLCA hT r x y ∈ (hT.uniquePath x y).support := by
  rw [uniquePath_eq_append_treeLCA hT r x y, SimpleGraph.Walk.mem_support_append_iff]
  exact Or.inl (hT.uniquePath x (treeLCA hT r x y)).end_mem_support

/-- Exact LCA distance identity in a rooted tree:
`T.dist x y + 2 * T.dist r (treeLCA hT r x y) = T.dist r x + T.dist r y`. -/
theorem dist_add_two_mul_dist_treeLCA (hT : T.IsTree) (r x y : V) :
    T.dist x y + 2 * T.dist r (treeLCA hT r x y) = T.dist r x + T.dist r y := by
  obtain ⟨hux, huy, -⟩ := treeLCA_spec hT r x y
  have h1 := hT.isAncestor_iff_dist_add_dist_eq.mp hux
  have h2 := hT.isAncestor_iff_dist_add_dist_eq.mp huy
  have h3 := hT.dist_add_dist_eq_of_mem_uniquePath_support (treeLCA_mem_uniquePath_support hT r x y)
  have hcomm : T.dist x (treeLCA hT r x y) = T.dist (treeLCA hT r x y) x := SimpleGraph.dist_comm
  omega

/-- Every vertex on `hT.uniquePath x y` has `treeLCA hT r x y` as an ancestor in `(T, r)`. -/
theorem isAncestor_treeLCA_of_mem_uniquePath (hT : T.IsTree) (r x y : V) {w : V}
    (hw : w ∈ (hT.uniquePath x y).support) :
    hT.IsAncestor r (treeLCA hT r x y) w := by
  obtain ⟨hux, huy, -⟩ := treeLCA_spec hT r x y
  rw [uniquePath_eq_append_treeLCA hT r x y, SimpleGraph.Walk.mem_support_append_iff] at hw
  rcases hw with hleft | hright
  · have hleft' : w ∈ (hT.uniquePath (treeLCA hT r x y) x).support := by
      rw [← hT.uniquePath_reverse x (treeLCA hT r x y), SimpleGraph.Walk.support_reverse,
        List.mem_reverse]
      exact hleft
    have hwx : hT.IsAncestor r w x := by
      rw [SimpleGraph.IsTree.isAncestor_def, ← hT.uniquePath_append_of_mem_support hux,
        SimpleGraph.Walk.mem_support_append_iff]
      exact Or.inr hleft'
    have h1 := hT.isAncestor_iff_dist_add_dist_eq.mp hux
    have h2 := hT.dist_add_dist_eq_of_mem_uniquePath_support hleft'
    have h3 := hT.isAncestor_iff_dist_add_dist_eq.mp hwx
    exact hT.isAncestor_iff_dist_add_dist_eq.mpr (by omega)
  · have hwy : hT.IsAncestor r w y := by
      rw [SimpleGraph.IsTree.isAncestor_def, ← hT.uniquePath_append_of_mem_support huy,
        SimpleGraph.Walk.mem_support_append_iff]
      exact Or.inr hright
    have h1 := hT.isAncestor_iff_dist_add_dist_eq.mp huy
    have h2 := hT.dist_add_dist_eq_of_mem_uniquePath_support hright
    have h3 := hT.isAncestor_iff_dist_add_dist_eq.mp hwy
    exact hT.isAncestor_iff_dist_add_dist_eq.mpr (by omega)

/-- For any vertices `a, b, v` in a tree `T`, the projection `u = treeLCA hT a b v` lies on
`hT.uniquePath v z` for every vertex `z` on `hT.uniquePath a b`. -/
theorem treeLCA_mem_uniquePath_of_mem_support (hT : T.IsTree) (a b v : V) {z : V}
    (hz : z ∈ (hT.uniquePath a b).support) :
    treeLCA hT a b v ∈ (hT.uniquePath v z).support := by
  obtain ⟨hub, huv, hmax⟩ := treeLCA_spec hT a b v
  rcases le_total (T.dist a z) (T.dist a (treeLCA hT a b v)) with hle | hle
  · have hzu : hT.IsAncestor a z (treeLCA hT a b v) :=
      isAncestor_of_isAncestor_of_dist_le hT hz hub hle
    have hzv : hT.IsAncestor a z v := hT.isAncestor_trans hzu huv
    have h1 := hT.isAncestor_iff_dist_add_dist_eq.mp hzu
    have h2 := hT.isAncestor_iff_dist_add_dist_eq.mp huv
    have h3 := hT.isAncestor_iff_dist_add_dist_eq.mp hzv
    have hdist_zv : T.dist z (treeLCA hT a b v) + T.dist (treeLCA hT a b v) v = T.dist z v := by
      omega
    have hu_zv : treeLCA hT a b v ∈ (hT.uniquePath z v).support :=
      hT.isAncestor_iff_dist_add_dist_eq.mpr hdist_zv
    rw [← hT.uniquePath_reverse z v, SimpleGraph.Walk.support_reverse, List.mem_reverse]
    exact hu_zv
  · have huz : hT.IsAncestor a (treeLCA hT a b v) z :=
      isAncestor_of_isAncestor_of_dist_le hT hub hz hle
    have h_lca : treeLCA hT a z v = treeLCA hT a b v := by
      obtain ⟨hwz, hwv, hwmax⟩ := treeLCA_spec hT a z v
      have hwb : hT.IsAncestor a (treeLCA hT a z v) b := hT.isAncestor_trans hwz hz
      have hle1 : T.dist a (treeLCA hT a z v) ≤ T.dist a (treeLCA hT a b v) := hmax _ hwb hwv
      have hle2 : T.dist a (treeLCA hT a b v) ≤ T.dist a (treeLCA hT a z v) := hwmax _ huz huv
      have h_anc := isAncestor_of_isAncestor_of_dist_le hT huv hwv hle2
      have hd := hT.isAncestor_iff_dist_add_dist_eq.mp h_anc
      have h0 : T.dist (treeLCA hT a b v) (treeLCA hT a z v) = 0 := by omega
      exact (hT.connected.dist_eq_zero_iff.mp h0).symm
    have hmem := treeLCA_mem_uniquePath_support hT a v z
    rw [treeLCA_comm hT a v z, h_lca] at hmem
    exact hmem

/-- Helper: distance from `v` to `b` decomposes through `treeLCA hT a b v`. -/
private lemma dist_eq_dist_treeLCA_add (hT : T.IsTree) (a b v : V) :
    T.dist v b = T.dist v (treeLCA hT a b v) + T.dist (treeLCA hT a b v) b := by
  have h1 := hT.dist_add_dist_eq_of_mem_uniquePath_support
    (treeLCA_mem_uniquePath_support hT a b v)
  have hc1 : T.dist v b = T.dist b v := SimpleGraph.dist_comm
  have hc2 : T.dist v (treeLCA hT a b v) = T.dist (treeLCA hT a b v) v := SimpleGraph.dist_comm
  have hc3 : T.dist b (treeLCA hT a b v) = T.dist (treeLCA hT a b v) b := SimpleGraph.dist_comm
  omega

/-- Distance along a diametral path in a finite tree: if `T.dist a b = T.diam`, then for every
vertex `v ∈ V`, `(T.eccent v).toNat = max (T.dist v a) (T.dist v b)`. -/
theorem tree_toNat_eccent_eq_max_dist_diam [Finite V] (hT : T.IsTree) {a b : V}
    (hab : T.dist a b = T.diam) (v : V) :
    (T.eccent v).toNat = max (T.dist v a) (T.dist v b) := by
  have : Nonempty V := hT.connected.nonempty
  have hdiam_ne : T.ediam ≠ ⊤ := T.connected_iff_ediam_ne_top.mp hT.connected
  apply le_antisymm
  · obtain ⟨x, hx⟩ := exists_isEccWit T v
    rw [← (isEccWit_iff_dist_eq_toNat_eccent hT.connected).mp hx]
    obtain ⟨hub, huv, -⟩ := treeLCA_spec hT a b v
    obtain ⟨hwb, hwx, -⟩ := treeLCA_spec hT a b x
    set u := treeLCA hT a b v
    set w := treeLCA hT a b x with hw_def
    have hda_ub : T.dist a u + T.dist u b = T.diam := by
      rw [← hab]
      exact hT.isAncestor_iff_dist_add_dist_eq.mp hub
    have hda_wb : T.dist a w + T.dist w b = T.diam := by
      rw [← hab]
      exact hT.isAncestor_iff_dist_add_dist_eq.mp hwb
    have hwx_le_wb : T.dist w x ≤ T.dist w b := by
      have h1 := hT.isAncestor_iff_dist_add_dist_eq.mp hwx
      have h2 : T.dist a x ≤ T.diam := SimpleGraph.dist_le_diam hdiam_ne
      omega
    have hwx_le_aw : T.dist w x ≤ T.dist a w := by
      have h1 := hT.dist_add_dist_eq_of_mem_uniquePath_support
        (treeLCA_mem_uniquePath_support hT a b x)
      rw [← hw_def] at h1
      have h2 : T.dist b x ≤ T.diam := SimpleGraph.dist_le_diam hdiam_ne
      have hcomm : T.dist b w = T.dist w b := SimpleGraph.dist_comm
      omega
    have hdv_a : T.dist v a = T.dist v u + T.dist a u := by
      have h1 := hT.isAncestor_iff_dist_add_dist_eq.mp huv
      have hc1 : T.dist v a = T.dist a v := SimpleGraph.dist_comm
      have hc2 : T.dist v u = T.dist u v := SimpleGraph.dist_comm
      omega
    have hdv_b : T.dist v b = T.dist v u + T.dist u b :=
      dist_eq_dist_treeLCA_add hT a b v
    have htri : T.dist v x ≤ T.dist v u + T.dist u w + T.dist w x := by
      have t1 : T.dist v x ≤ T.dist v u + T.dist u x := hT.connected.dist_triangle
      have t2 : T.dist u x ≤ T.dist u w + T.dist w x := hT.connected.dist_triangle
      omega
    rcases le_total (T.dist a u) (T.dist a w) with hle | hle
    · have huw : hT.IsAncestor a u w := isAncestor_of_isAncestor_of_dist_le hT hub hwb hle
      have h_auw : T.dist a u + T.dist u w = T.dist a w :=
        hT.isAncestor_iff_dist_add_dist_eq.mp huw
      have hle_b : T.dist v x ≤ T.dist v b := by omega
      exact le_trans hle_b (le_max_right _ _)
    · have hwu : hT.IsAncestor a w u := isAncestor_of_isAncestor_of_dist_le hT hwb hub hle
      have h_awu : T.dist a w + T.dist w u = T.dist a u :=
        hT.isAncestor_iff_dist_add_dist_eq.mp hwu
      have hc : T.dist u w = T.dist w u := SimpleGraph.dist_comm
      have hle_a : T.dist v x ≤ T.dist v a := by omega
      exact le_trans hle_a (le_max_left _ _)
  · exact max_le
      (dist_le_toNat_eccent_of_connected hT.connected v a)
      (dist_le_toNat_eccent_of_connected hT.connected v b)

/-- Helper: distance from `a` to the `i`-th vertex of `hT.uniquePath a b` is `i` for
`i ≤ T.dist a b`. -/
private theorem dist_getVert_uniquePath (hT : T.IsTree) (a b : V) {i : ℕ}
    (hi : i ≤ T.dist a b) :
    T.dist a ((hT.uniquePath a b).getVert i) = i ∧
    T.dist ((hT.uniquePath a b).getVert i) b = T.dist a b - i := by
  let p := hT.uniquePath a b
  have hlen : p.length = T.dist a b := hT.uniquePath_length_eq_dist a b
  have hi' : i ≤ p.length := hlen.symm ▸ hi
  have h1 : T.dist a (p.getVert i) ≤ i := by
    induction i with
    | zero => simp [p]
    | succ k ih =>
      have hk : k ≤ p.length := by omega
      have hprev := ih (by omega) hk
      have hadj : T.Adj (p.getVert k) (p.getVert (k + 1)) := p.adj_getVert_succ (by omega)
      have hstep : T.dist (p.getVert k) (p.getVert (k + 1)) = 1 :=
        SimpleGraph.dist_eq_one_iff_adj.mpr hadj
      have htri : T.dist a (p.getVert (k + 1)) ≤
          T.dist a (p.getVert k) + T.dist (p.getVert k) (p.getVert (k + 1)) :=
        hT.connected.dist_triangle
      omega
  have h2_aux : ∀ d ≤ p.length, T.dist (p.getVert (p.length - d)) b ≤ d := by
    intro d hd
    induction d with
    | zero =>
      simp
    | succ k ih =>
      have hprev := ih (by omega)
      have hidx : p.length - (k + 1) + 1 = p.length - k := by omega
      have hadj : T.Adj (p.getVert (p.length - (k + 1))) (p.getVert (p.length - k)) := by
        rw [← hidx]
        exact p.adj_getVert_succ (by omega)
      have hstep : T.dist (p.getVert (p.length - (k + 1))) (p.getVert (p.length - k)) = 1 :=
        SimpleGraph.dist_eq_one_iff_adj.mpr hadj
      have htri : T.dist (p.getVert (p.length - (k + 1))) b ≤
          T.dist (p.getVert (p.length - (k + 1))) (p.getVert (p.length - k)) +
            T.dist (p.getVert (p.length - k)) b :=
        hT.connected.dist_triangle
      omega
  have h2 : T.dist (p.getVert i) b ≤ p.length - i := by
    have := h2_aux (p.length - i) (Nat.sub_le _ _)
    rwa [Nat.sub_sub_self hi'] at this
  have hsum : T.dist a (p.getVert i) + T.dist (p.getVert i) b = T.dist a b :=
    hT.dist_add_dist_eq_of_mem_uniquePath_support (p.getVert_mem_support i)
  dsimp only [p] at hlen h1 h2 hsum ⊢
  omega

/-- Complete even-diameter center, radius, and eccentricity structure of a finite tree `T`. -/
theorem tree_even_diam_center_spec [Finite V] (hT : T.IsTree) {k : ℕ}
    (hdiam : T.diam = 2 * k) :
    ∃ a b c : V,
      T.dist a b = T.diam ∧
      T.dist a c = k ∧ T.dist c b = k ∧
      c ∈ (hT.uniquePath a b).support ∧
      T.radius.toNat = k ∧
      T.center = {c} ∧
      ∀ v : V, (T.eccent v).toNat = k + T.dist v c := by
  have : Nonempty V := hT.connected.nonempty
  have hdiam_ne : T.ediam ≠ ⊤ := T.connected_iff_ediam_ne_top.mp hT.connected
  obtain ⟨a, b, hab_e⟩ := T.exists_edist_eq_ediam_of_ne_top hdiam_ne
  have hab : T.dist a b = T.diam := by
    rw [SimpleGraph.dist, SimpleGraph.diam, hab_e]
  let p := hT.uniquePath a b
  let c := p.getVert k
  have hc_mem : c ∈ p.support := p.getVert_mem_support k
  have hdist_c := dist_getVert_uniquePath hT a b (i := k) (by omega)
  have hac : T.dist a c = k := hdist_c.1
  have hcb' : T.dist c b = k := by
    have h := hdist_c.2
    change T.dist c b = T.dist a b - k at h
    omega
  have hecc : ∀ v : V, (T.eccent v).toNat = k + T.dist v c := by
    intro v
    rw [tree_toNat_eccent_eq_max_dist_diam hT hab v]
    obtain ⟨hub, huv, -⟩ := treeLCA_spec hT a b v
    set u := treeLCA hT a b v with hu_def
    have hda_ub : T.dist a u + T.dist u b = 2 * k := by
      have := hT.isAncestor_iff_dist_add_dist_eq.mp hub
      omega
    have hdv_a : T.dist v a = T.dist v u + T.dist a u := by
      have := hT.isAncestor_iff_dist_add_dist_eq.mp huv
      have hc1 : T.dist v a = T.dist a v := SimpleGraph.dist_comm
      have hc2 : T.dist v u = T.dist u v := SimpleGraph.dist_comm
      omega
    have hdv_b : T.dist v b = T.dist v u + T.dist u b :=
      dist_eq_dist_treeLCA_add hT a b v
    have hdv_c : T.dist v c = T.dist v u + T.dist u c := by
      have h1 := hT.dist_add_dist_eq_of_mem_uniquePath_support
        (treeLCA_mem_uniquePath_of_mem_support hT a b v hc_mem)
      rw [← hu_def] at h1
      exact h1.symm
    have hdu_c : T.dist u c = Int.natAbs ((T.dist a u : ℤ) - (k : ℤ)) := by
      rcases le_total (T.dist a u) k with hle | hle
      · have huc : hT.IsAncestor a u c :=
          isAncestor_of_isAncestor_of_dist_le hT hub hc_mem (by omega)
        have h1 := hT.isAncestor_iff_dist_add_dist_eq.mp huc
        omega
      · have hcu : hT.IsAncestor a c u :=
          isAncestor_of_isAncestor_of_dist_le hT hc_mem hub (by omega)
        have h1 := hT.isAncestor_iff_dist_add_dist_eq.mp hcu
        have hc : T.dist u c = T.dist c u := SimpleGraph.dist_comm
        omega
    omega
  have hrad : T.radius.toNat = k := by
    apply le_antisymm
    · have hle := toNat_radius_le_toNat_eccent_of_connected hT.connected c
      rw [hecc c, SimpleGraph.dist_self, add_zero] at hle
      exact hle
    · obtain ⟨w, hw⟩ := T.center_nonempty
      have hwe : (T.eccent w).toNat = T.radius.toNat :=
        (mem_center_iff_toNat_eccent_eq hT.connected w).mp hw
      rw [hecc w] at hwe
      omega
  have hcenter : T.center = {c} := by
    ext v
    rw [mem_center_iff_toNat_eccent_eq hT.connected v, hecc v, hrad, Set.mem_singleton_iff]
    constructor
    · intro h
      have h0 : T.dist v c = 0 := by omega
      exact hT.connected.dist_eq_zero_iff.mp h0
    · rintro rfl
      simp
  exact ⟨a, b, c, hab, hac, hcb', hc_mem, hrad, hcenter, hecc⟩

/-- Complete odd-diameter center, radius, and eccentricity structure of a finite tree `T`. -/
theorem tree_odd_diam_center_spec [Finite V] (hT : T.IsTree) {k : ℕ}
    (hdiam : T.diam = 2 * k + 1) :
    ∃ a b c₁ c₂ : V,
      T.dist a b = T.diam ∧
      T.Adj c₁ c₂ ∧
      T.dist a c₁ = k ∧ T.dist c₂ b = k ∧
      c₁ ∈ (hT.uniquePath a b).support ∧ c₂ ∈ (hT.uniquePath a b).support ∧
      T.radius.toNat = k + 1 ∧
      T.center = {c₁, c₂} ∧
      (∀ v : V, (T.eccent v).toNat = k + 1 + min (T.dist v c₁) (T.dist v c₂)) ∧
      (∀ v : V, v ∈ T.bridgeReachSet c₁ c₂ → T.dist v c₁ ≤ k) ∧
      (∀ v : V, v ∈ T.bridgeReachSet c₂ c₁ → T.dist v c₂ ≤ k) ∧
      a ∈ T.bridgeReachSet c₁ c₂ ∧ b ∈ T.bridgeReachSet c₂ c₁ := by
  have : Nonempty V := hT.connected.nonempty
  have hdiam_ne : T.ediam ≠ ⊤ := T.connected_iff_ediam_ne_top.mp hT.connected
  obtain ⟨a, b, hab_e⟩ := T.exists_edist_eq_ediam_of_ne_top hdiam_ne
  have hab : T.dist a b = T.diam := by
    rw [SimpleGraph.dist, SimpleGraph.diam, hab_e]
  let p := hT.uniquePath a b
  have hp_len : p.length = 2 * k + 1 := by
    rw [hT.uniquePath_length_eq_dist, hab, hdiam]
  let c₁ := p.getVert k
  let c₂ := p.getVert (k + 1)
  have hc₁_mem : c₁ ∈ p.support := p.getVert_mem_support k
  have hc₂_mem : c₂ ∈ p.support := p.getVert_mem_support (k + 1)
  have hadj : T.Adj c₁ c₂ := p.adj_getVert_succ (by omega)
  have hdist_c₁ := dist_getVert_uniquePath hT a b (i := k) (by omega)
  have hdist_c₂ := dist_getVert_uniquePath hT a b (i := k + 1) (by omega)
  have hac₁ : T.dist a c₁ = k := hdist_c₁.1
  have hc₁b : T.dist c₁ b = k + 1 := by
    have h := hdist_c₁.2
    change T.dist c₁ b = T.dist a b - k at h
    omega
  have hac₂ : T.dist a c₂ = k + 1 := hdist_c₂.1
  have hc₂b' : T.dist c₂ b = k := by
    have h := hdist_c₂.2
    change T.dist c₂ b = T.dist a b - (k + 1) at h
    omega
  have hbridge : T.IsBridge s(c₁, c₂) :=
    SimpleGraph.isAcyclic_iff_forall_isBridge.mp hT.isAcyclic hadj
  have hbr_dist₁ : ∀ v ∈ T.bridgeReachSet c₁ c₂, T.dist v c₂ = T.dist v c₁ + 1 := by
    intro v hv
    have := hbridge.dist_eq_add_one_add_of_adj hadj hv (T.self_mem_bridgeReachSet c₂ c₁)
    simpa using this
  have hbr_dist₂ : ∀ v ∈ T.bridgeReachSet c₂ c₁, T.dist v c₁ = T.dist v c₂ + 1 := by
    intro v hv
    have hbr' : T.IsBridge s(c₂, c₁) :=
      SimpleGraph.isAcyclic_iff_forall_isBridge.mp hT.isAcyclic hadj.symm
    have := hbr'.dist_eq_add_one_add_of_adj hadj.symm hv (T.self_mem_bridgeReachSet c₁ c₂)
    simpa using this
  have hecc : ∀ v : V, (T.eccent v).toNat = k + 1 + min (T.dist v c₁) (T.dist v c₂) := by
    intro v
    rw [tree_toNat_eccent_eq_max_dist_diam hT hab v]
    obtain ⟨hub, huv, -⟩ := treeLCA_spec hT a b v
    set u := treeLCA hT a b v with hu_def
    have hda_ub : T.dist a u + T.dist u b = 2 * k + 1 := by
      have := hT.isAncestor_iff_dist_add_dist_eq.mp hub
      omega
    have hdv_a : T.dist v a = T.dist v u + T.dist a u := by
      have := hT.isAncestor_iff_dist_add_dist_eq.mp huv
      have hc1 : T.dist v a = T.dist a v := SimpleGraph.dist_comm
      have hc2 : T.dist v u = T.dist u v := SimpleGraph.dist_comm
      omega
    have hdv_b : T.dist v b = T.dist v u + T.dist u b :=
      dist_eq_dist_treeLCA_add hT a b v
    have hdv_c₁ : T.dist v c₁ = T.dist v u + T.dist u c₁ := by
      have h1 := hT.dist_add_dist_eq_of_mem_uniquePath_support
        (treeLCA_mem_uniquePath_of_mem_support hT a b v hc₁_mem)
      rw [← hu_def] at h1
      exact h1.symm
    have hdv_c₂ : T.dist v c₂ = T.dist v u + T.dist u c₂ := by
      have h1 := hT.dist_add_dist_eq_of_mem_uniquePath_support
        (treeLCA_mem_uniquePath_of_mem_support hT a b v hc₂_mem)
      rw [← hu_def] at h1
      exact h1.symm
    rcases le_or_gt (T.dist a u) k with hle | hgt
    · have hu_c₁ : hT.IsAncestor a u c₁ :=
        isAncestor_of_isAncestor_of_dist_le hT hub hc₁_mem (by omega)
      have hu_c₂ : hT.IsAncestor a u c₂ :=
        isAncestor_of_isAncestor_of_dist_le hT hub hc₂_mem (by omega)
      have h1 := hT.isAncestor_iff_dist_add_dist_eq.mp hu_c₁
      have h2 := hT.isAncestor_iff_dist_add_dist_eq.mp hu_c₂
      omega
    · have hc₁_u : hT.IsAncestor a c₁ u :=
        isAncestor_of_isAncestor_of_dist_le hT hc₁_mem hub (by omega)
      have hc₂_u : hT.IsAncestor a c₂ u :=
        isAncestor_of_isAncestor_of_dist_le hT hc₂_mem hub (by omega)
      have h1 := hT.isAncestor_iff_dist_add_dist_eq.mp hc₁_u
      have h2 := hT.isAncestor_iff_dist_add_dist_eq.mp hc₂_u
      have hcc1 : T.dist u c₁ = T.dist c₁ u := SimpleGraph.dist_comm
      have hcc2 : T.dist u c₂ = T.dist c₂ u := SimpleGraph.dist_comm
      omega
  have hrad : T.radius.toNat = k + 1 := by
    apply le_antisymm
    · have hle := toNat_radius_le_toNat_eccent_of_connected hT.connected c₁
      rw [hecc c₁, SimpleGraph.dist_self, Nat.zero_min, add_zero] at hle
      exact hle
    · obtain ⟨w, hw⟩ := T.center_nonempty
      have hwe : (T.eccent w).toNat = T.radius.toNat :=
        (mem_center_iff_toNat_eccent_eq hT.connected w).mp hw
      rw [hecc w] at hwe
      omega
  have hcenter : T.center = {c₁, c₂} := by
    ext v
    rw [mem_center_iff_toNat_eccent_eq hT.connected v, hecc v, hrad, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    constructor
    · intro h
      have hmin : min (T.dist v c₁) (T.dist v c₂) = 0 := by omega
      rcases min_eq_iff.mp hmin with ⟨h1, -⟩ | ⟨h2, -⟩
      · exact Or.inl (hT.connected.dist_eq_zero_iff.mp h1)
      · exact Or.inr (hT.connected.dist_eq_zero_iff.mp h2)
    · rintro (rfl | rfl) <;> simp
  have ha_br : a ∈ T.bridgeReachSet c₁ c₂ := by
    rcases hT.connected.preconnected.mem_bridgeReachSet_or_swap c₁ c₂ a with h | h
    · exact h
    · have h2 := hbr_dist₂ a h
      have hca1 : T.dist a c₁ = T.dist c₁ a := SimpleGraph.dist_comm
      have hca2 : T.dist a c₂ = T.dist c₂ a := SimpleGraph.dist_comm
      omega
  have hb_br : b ∈ T.bridgeReachSet c₂ c₁ := by
    rcases hT.connected.preconnected.mem_bridgeReachSet_or_swap c₁ c₂ b with h | h
    · have h1 := hbr_dist₁ b h
      have hcb1 : T.dist b c₁ = T.dist c₁ b := SimpleGraph.dist_comm
      have hcb2 : T.dist b c₂ = T.dist c₂ b := SimpleGraph.dist_comm
      omega
    · exact h
  have hbr1_le : ∀ v ∈ T.bridgeReachSet c₁ c₂, T.dist v c₁ ≤ k := by
    intro v hv
    have hdist_vb : T.dist v b = T.dist v c₁ + 1 + T.dist c₂ b :=
      hbridge.dist_eq_add_one_add_of_adj hadj hv hb_br
    have hle : T.dist v b ≤ T.diam := SimpleGraph.dist_le_diam hdiam_ne
    omega
  have hbr2_le : ∀ v ∈ T.bridgeReachSet c₂ c₁, T.dist v c₂ ≤ k := by
    intro v hv
    have hbr' : T.IsBridge s(c₂, c₁) :=
      SimpleGraph.isAcyclic_iff_forall_isBridge.mp hT.isAcyclic hadj.symm
    have hdist_va : T.dist v a = T.dist v c₂ + 1 + T.dist c₁ a :=
      hbr'.dist_eq_add_one_add_of_adj hadj.symm hv ha_br
    have hle : T.dist v a ≤ T.diam := SimpleGraph.dist_le_diam hdiam_ne
    have hca : T.dist c₁ a = T.dist a c₁ := SimpleGraph.dist_comm
    omega
  exact ⟨a, b, c₁, c₂, hab, hadj, hac₁, hc₂b', hc₁_mem, hc₂_mem, hrad, hcenter, hecc,
    hbr1_le, hbr2_le, ha_br, hb_br⟩

/-- **Jordan's Tree Center Theorem** (Note 2.3): the center of any
finite tree consists of either a single vertex or two adjacent vertices. -/
theorem tree_center_eq_singleton_or_pair_adj [Finite V] (hT : T.IsTree) :
    (∃ c : V, T.center = {c}) ∨ (∃ c₁ c₂ : V, T.Adj c₁ c₂ ∧ T.center = {c₁, c₂}) := by
  rcases Nat.even_or_odd T.diam with ⟨k, hk⟩ | ⟨k, hk⟩
  · obtain ⟨-, -, c, -, -, -, -, -, hcenter, -⟩ :=
      tree_even_diam_center_spec hT (by omega : T.diam = 2 * k)
    exact Or.inl ⟨c, hcenter⟩
  · obtain ⟨-, -, c₁, c₂, -, hadj, -, -, -, -, -, hcenter, -⟩ :=
      tree_odd_diam_center_spec hT hk
    exact Or.inr ⟨c₁, c₂, hadj, hcenter⟩

/-- Exact midpoint criterion for membership in the center of a finite tree:
`v ∈ T.center ↔ 2 * (T.eccent v).toNat ≤ T.diam + 1`. -/
theorem tree_mem_center_iff_two_mul_eccent_le [Finite V] (hT : T.IsTree) (v : V) :
    v ∈ T.center ↔ 2 * (T.eccent v).toNat ≤ T.diam + 1 := by
  rw [mem_center_iff_toNat_eccent_eq hT.connected v]
  have hrad_le := toNat_radius_le_toNat_eccent_of_connected hT.connected v
  rcases Nat.even_or_odd T.diam with ⟨k, hk⟩ | ⟨k, hk⟩
  · obtain ⟨-, -, -, -, -, -, -, hrad, -, -⟩ :=
      tree_even_diam_center_spec hT (by omega : T.diam = 2 * k)
    omega
  · obtain ⟨-, -, -, -, -, -, -, -, -, -, hrad, -⟩ := tree_odd_diam_center_spec hT hk
    omega

/-- **Lemma 5.6**: for any vertex `v` in a finite tree `T` and any
center vertex `c ∈ T.center` closest to `v` (`T.dist v c = vertSetDist T v T.center`), `c` has an
eccentricity-witness `w` such that the unique path `v ↝ w` passes through `c`. -/
theorem tree_exists_eccWit_mem_uniquePath [Finite V] (hT : T.IsTree)
    (v c : V) (hc : c ∈ T.center) (hdist : T.dist v c = vertSetDist T v T.center) :
    ∃ w : V, IsEccWit T c w ∧ c ∈ (hT.uniquePath v w).support := by
  rcases Nat.even_or_odd T.diam with ⟨k, hk⟩ | ⟨k, hk⟩
  · obtain ⟨a, b, c₀, hab, hac, hcb, hc₀_mem, hrad, hcenter, hecc⟩ :=
      tree_even_diam_center_spec hT (by omega : T.diam = 2 * k)
    have hceq : c = c₀ := by
      rw [hcenter, Set.mem_singleton_iff] at hc
      exact hc
    subst hceq
    have ha_wit : IsEccWit T c a := by
      rw [isEccWit_iff_dist_eq_toNat_eccent hT.connected, hecc c, SimpleGraph.dist_self, add_zero,
        SimpleGraph.dist_comm]
      exact hac
    have hb_wit : IsEccWit T c b := by
      rw [isEccWit_iff_dist_eq_toNat_eccent hT.connected, hecc c, SimpleGraph.dist_self, add_zero]
      exact hcb
    obtain ⟨hub, huv, -⟩ := treeLCA_spec hT a b v
    set u := treeLCA hT a b v
    have hu_mem : u ∈ (hT.uniquePath v c).support :=
      treeLCA_mem_uniquePath_of_mem_support hT a b v hc₀_mem
    rcases le_total (T.dist a u) k with hle | hle
    · refine ⟨b, hb_wit, ?_⟩
      have hu_c : hT.IsAncestor a u c :=
        isAncestor_of_isAncestor_of_dist_le hT hub hc₀_mem (by omega)
      have hdu_c : T.dist a u + T.dist u c = k := by
        have := hT.isAncestor_iff_dist_add_dist_eq.mp hu_c
        omega
      have hda_ub : T.dist a u + T.dist u b = 2 * k := by
        have := hT.isAncestor_iff_dist_add_dist_eq.mp hub
        omega
      have hdv_c : T.dist v c = T.dist v u + T.dist u c :=
        (hT.dist_add_dist_eq_of_mem_uniquePath_support hu_mem).symm
      have hdv_b : T.dist v b = T.dist v u + T.dist u b :=
        dist_eq_dist_treeLCA_add hT a b v
      exact hT.isAncestor_iff_dist_add_dist_eq.mpr (by omega)
    · refine ⟨a, ha_wit, ?_⟩
      have hc_u : hT.IsAncestor a c u :=
        isAncestor_of_isAncestor_of_dist_le hT hc₀_mem hub (by omega)
      have hdc_u : k + T.dist c u = T.dist a u := by
        have := hT.isAncestor_iff_dist_add_dist_eq.mp hc_u
        omega
      have hdv_c : T.dist v c = T.dist v u + T.dist u c :=
        (hT.dist_add_dist_eq_of_mem_uniquePath_support hu_mem).symm
      have hdv_a : T.dist v a = T.dist v u + T.dist a u := by
        have := hT.isAncestor_iff_dist_add_dist_eq.mp huv
        have hc1 : T.dist v a = T.dist a v := SimpleGraph.dist_comm
        have hc2 : T.dist v u = T.dist u v := SimpleGraph.dist_comm
        omega
      have hcc : T.dist u c = T.dist c u := SimpleGraph.dist_comm
      have hca : T.dist c a = T.dist a c := SimpleGraph.dist_comm
      exact hT.isAncestor_iff_dist_add_dist_eq.mpr (by omega)
  · obtain ⟨a, b, c₁, c₂, hab, hadj, hac₁, hc₂b, -, -, hrad, hcenter, hecc, -, -, ha_br, hb_br⟩ :=
      tree_odd_diam_center_spec hT hk
    have hbridge : T.IsBridge s(c₁, c₂) :=
      SimpleGraph.isAcyclic_iff_forall_isBridge.mp hT.isAcyclic hadj
    have hbr' : T.IsBridge s(c₂, c₁) :=
      SimpleGraph.isAcyclic_iff_forall_isBridge.mp hT.isAcyclic hadj.symm
    have hcenter_mem := hc
    rw [hcenter, Set.mem_insert_iff, Set.mem_singleton_iff] at hcenter_mem
    rcases hcenter_mem with hceq | hceq
    · rw [hceq] at hdist ⊢
      have hc₁_le : T.dist v c₁ ≤ T.dist v c₂ := by
        rw [hdist]
        exact vertSetDist_le_dist_of_connected hT.connected (by rw [hcenter]; simp)
      have hv_br : v ∈ T.bridgeReachSet c₁ c₂ := by
        rcases hT.connected.preconnected.mem_bridgeReachSet_or_swap c₁ c₂ v with h | h
        · exact h
        · have h2 := hbr'.dist_eq_add_one_add_of_adj hadj.symm h (T.self_mem_bridgeReachSet c₁ c₂)
          simp only [SimpleGraph.dist_self, add_zero] at h2
          omega
      have hb_wit : IsEccWit T c₁ b := by
        rw [isEccWit_iff_dist_eq_toNat_eccent hT.connected, hecc c₁, SimpleGraph.dist_self,
          Nat.zero_min, add_zero]
        have := hbridge.dist_eq_add_one_add_of_adj hadj (T.self_mem_bridgeReachSet c₁ c₂) hb_br
        simp only [SimpleGraph.dist_self, zero_add] at this
        omega
      refine ⟨b, hb_wit, ?_⟩
      have hvb := hbridge.dist_eq_add_one_add_of_adj hadj hv_br hb_br
      have hc₁b := hbridge.dist_eq_add_one_add_of_adj hadj (T.self_mem_bridgeReachSet c₁ c₂) hb_br
      simp only [SimpleGraph.dist_self, zero_add] at hc₁b
      exact hT.isAncestor_iff_dist_add_dist_eq.mpr (by omega)
    · rw [hceq] at hdist ⊢
      have hc₂_le : T.dist v c₂ ≤ T.dist v c₁ := by
        rw [hdist]
        exact vertSetDist_le_dist_of_connected hT.connected (by rw [hcenter]; simp)
      have hv_br : v ∈ T.bridgeReachSet c₂ c₁ := by
        rcases hT.connected.preconnected.mem_bridgeReachSet_or_swap c₁ c₂ v with h | h
        · have h1 := hbridge.dist_eq_add_one_add_of_adj hadj h (T.self_mem_bridgeReachSet c₂ c₁)
          simp only [SimpleGraph.dist_self, add_zero] at h1
          omega
        · exact h
      have ha_wit : IsEccWit T c₂ a := by
        rw [isEccWit_iff_dist_eq_toNat_eccent hT.connected, hecc c₂, SimpleGraph.dist_self,
          Nat.min_zero, add_zero]
        have := hbr'.dist_eq_add_one_add_of_adj hadj.symm (T.self_mem_bridgeReachSet c₂ c₁) ha_br
        simp only [SimpleGraph.dist_self, zero_add] at this
        have hca : T.dist c₁ a = T.dist a c₁ := SimpleGraph.dist_comm
        omega
      refine ⟨a, ha_wit, ?_⟩
      have hva := hbr'.dist_eq_add_one_add_of_adj hadj.symm hv_br ha_br
      have hc₂a := hbr'.dist_eq_add_one_add_of_adj hadj.symm (T.self_mem_bridgeReachSet c₂ c₁) ha_br
      simp only [SimpleGraph.dist_self, zero_add] at hc₂a
      exact hT.isAncestor_iff_dist_add_dist_eq.mpr (by omega)

/-- **Theorem 5.7**: every finite tree satisfies the uniform
eccentricity (uni-ecc) property `d(v, C_T) + rad(T) = ecc(v)` (equivalently
`d(C_T, v) = ecc(v) - rad(T)`). -/
theorem tree_isUniEcc [Finite V] (hT : T.IsTree) : IsUniEcc T := by
  intro v
  have : Nonempty V := hT.connected.nonempty
  obtain ⟨c, hc, hdist⟩ := exists_dist_eq_vertSetDist_of_connected hT.connected T.center_nonempty v
  obtain ⟨w, hw_wit, hc_on⟩ :=
    tree_exists_eccWit_mem_uniquePath hT v c hc hdist
  have hcw : T.dist c w = (T.eccent c).toNat :=
    (isEccWit_iff_dist_eq_toNat_eccent hT.connected).mp hw_wit
  have hcecc : (T.eccent c).toNat = T.radius.toNat :=
    (mem_center_iff_toNat_eccent_eq hT.connected c).mp hc
  have hvw : T.dist v w = T.dist v c + T.dist c w :=
    (hT.dist_add_dist_eq_of_mem_uniquePath_support hc_on).symm
  have hw_ecc_v : (T.eccent v).toNat = T.dist v w := by
    apply le_antisymm
    · obtain ⟨x, hx⟩ := exists_isEccWit T v
      rw [← (isEccWit_iff_dist_eq_toNat_eccent hT.connected).mp hx]
      have htri : T.dist v x ≤ T.dist v c + T.dist c x := hT.connected.dist_triangle
      have hcx : T.dist c x ≤ T.dist c w := by
        rw [hcw]
        exact dist_le_toNat_eccent_of_connected hT.connected c x
      omega
    · exact dist_le_toNat_eccent_of_connected hT.connected v w
  omega

end TreeLCAAndCenter

/-! ### Section 5.2: Counterexamples and Non-Uni-Ecc Witness -/

section Section5Witnesses

/-- Counterexample showing that Theorem 5.4 requires
surjectivity (`C = 0`, from Definition 5.1) even when `φ⁻¹(C_H)` is nonempty: the isometric
embedding `i ↦ i + 5` from `pathGraph 5` into `pathGraph 11` is a `(1, 0, 5)`-quasi-isometry with
nonempty center preimage `{0}`, yet its center-shift is
`2 > (1 - 1 / 1) * rad(H) + 1 * 0 + 0 / 1 = 0`. -/
theorem counterexample_thm_center_shift_non_surjective :
    let G := SimpleGraph.pathGraph 5
    let H := SimpleGraph.pathGraph 11
    let φ : Fin 5 → Fin 11 := fun i ↦ ⟨i.val + 5, by omega⟩
    G.Connected ∧ H.Connected ∧ IsUniEcc G ∧
      IsGraphQuasiIsometry G H 1 0 5 φ ∧
      (φ ⁻¹' H.center).Nonempty ∧
      ¬ ((centerShift G H φ : ℝ) ≤
        ((1 : ℝ) - 1 / (1 : ℝ)) * (H.radius.toNat : ℝ) +
          (1 : ℝ) * (0 : ℝ) + (0 : ℝ) / (1 : ℝ)) := by
  intro G H φ
  have hG : G.Connected := SimpleGraph.connected_pathGraph.mpr (by omega)
  have hH : H.Connected := SimpleGraph.connected_pathGraph.mpr (by omega)
  have htreeG : G.IsTree := SimpleGraph.isTree_pathGraph.mpr (by omega)
  have huniG : IsUniEcc G := tree_isUniEcc htreeG
  have hqi : IsGraphQuasiIsometry G H 1 0 5 φ := by
    rw [isGraphQuasiIsometry_iff]
    refine ⟨⟨le_rfl, fun x y ↦ ?_⟩, fun y ↦ ⟨0, ?_⟩⟩
    · have hdist : H.dist (φ x) (φ y) = G.dist x y := by
        rw [dist_pathGraph_eq, dist_pathGraph_eq]
        dsimp only [φ]
        omega
      rw [hdist]
      simp
    · rw [dist_pathGraph_eq]
      have hy : y.val < 11 := y.isLt
      have hle : Int.natAbs ((y.val : ℤ) - ((φ 0).val : ℤ)) ≤ 5 := by
        dsimp only [φ]
        omega
      exact_mod_cast hle
  have heccG : ∀ x : Fin 5, (G.eccent x).toNat = max x.val (4 - x.val) := by
    intro x
    have hdiam : G.diam = 4 := by
      have hle : G.diam ≤ 4 := by
        have hne : G.ediam ≠ ⊤ := G.connected_iff_ediam_ne_top.mp hG
        rw [← Nat.cast_le (α := ℕ∞), SimpleGraph.diam, ENat.natCast_toNat hne,
          SimpleGraph.ediam_le_iff]
        intro u v
        rw [← (hG u v).coe_dist_eq_edist, Nat.cast_le, dist_pathGraph_eq]
        omega
      have hge : 4 ≤ G.diam := by
        have hne : G.ediam ≠ ⊤ := G.connected_iff_ediam_ne_top.mp hG
        have hd : G.dist 0 4 = 4 := by rw [dist_pathGraph_eq]; decide
        rw [← hd]
        exact SimpleGraph.dist_le_diam hne
      omega
    have h04 : G.dist 0 4 = G.diam := by rw [hdiam, dist_pathGraph_eq]; decide
    rw [tree_toNat_eccent_eq_max_dist_diam htreeG h04 x, dist_pathGraph_eq, dist_pathGraph_eq]
    omega
  have hcenterG : G.center = {2} := by
    have hrad : G.radius.toNat = 2 := by
      apply le_antisymm
      · have hle := toNat_radius_le_toNat_eccent_of_connected hG 2
        rw [heccG 2] at hle
        simpa using hle
      · obtain ⟨w, hw⟩ := G.center_nonempty
        have hwe := (mem_center_iff_toNat_eccent_eq hG w).mp hw
        rw [heccG w] at hwe
        omega
    ext x
    rw [mem_center_iff_toNat_eccent_eq hG x, heccG x, hrad, Set.mem_singleton_iff]
    fin_cases x <;> decide
  have htreeH : H.IsTree := SimpleGraph.isTree_pathGraph.mpr (by omega)
  have heccH : ∀ y : Fin 11, (H.eccent y).toNat = max y.val (10 - y.val) := by
    intro y
    have hdiam : H.diam = 10 := by
      have hle : H.diam ≤ 10 := by
        have hne : H.ediam ≠ ⊤ := H.connected_iff_ediam_ne_top.mp hH
        rw [← Nat.cast_le (α := ℕ∞), SimpleGraph.diam, ENat.natCast_toNat hne,
          SimpleGraph.ediam_le_iff]
        intro u v
        rw [← (hH u v).coe_dist_eq_edist, Nat.cast_le, dist_pathGraph_eq]
        omega
      have hge : 10 ≤ H.diam := by
        have hne : H.ediam ≠ ⊤ := H.connected_iff_ediam_ne_top.mp hH
        have hd : H.dist 0 10 = 10 := by rw [dist_pathGraph_eq]; decide
        rw [← hd]
        exact SimpleGraph.dist_le_diam hne
      omega
    have h010 : H.dist 0 10 = H.diam := by rw [hdiam, dist_pathGraph_eq]; decide
    rw [tree_toNat_eccent_eq_max_dist_diam htreeH h010 y, dist_pathGraph_eq, dist_pathGraph_eq]
    omega
  have hcenterH : H.center = {5} := by
    have hrad : H.radius.toNat = 5 := by
      apply le_antisymm
      · have hle := toNat_radius_le_toNat_eccent_of_connected hH 5
        rw [heccH 5] at hle
        simpa using hle
      · obtain ⟨w, hw⟩ := H.center_nonempty
        have hwe := (mem_center_iff_toNat_eccent_eq hH w).mp hw
        rw [heccH w] at hwe
        omega
    ext y
    rw [mem_center_iff_toNat_eccent_eq hH y, heccH y, hrad, Set.mem_singleton_iff]
    fin_cases y <;> decide
  have hpre : φ ⁻¹' H.center = {0} := by
    ext x
    simp only [Set.mem_preimage, hcenterH, Set.mem_singleton_iff]
    constructor
    · intro hx
      have hv : x.val + 5 = 5 := congrArg Fin.val hx
      exact Fin.ext (by omega)
    · rintro rfl
      rfl
  refine ⟨hG, hH, huniG, hqi, ⟨0, by rw [hpre]; rfl⟩, ?_⟩
  have hcs : centerShift G H φ = 2 := by
    unfold centerShift
    rw [hcenterG, hpre]
    obtain ⟨v₁, hv₁, v₂, hv₂, hdist⟩ :=
      exists_dist_eq_setDist_of_connected hG (Set.singleton_nonempty 2) (Set.singleton_nonempty 0)
    rw [Set.mem_singleton_iff] at hv₁ hv₂
    subst hv₁ hv₂
    rw [← hdist, dist_pathGraph_eq]
    decide
  rw [hcs]
  norm_num

/-- Computable adjacency relation for the 7-vertex non-uni-ecc graph witness
(edges `0-1, 0-2, 1-3, 2-3, 1-4, 2-5, 0-6`). -/
private def nonUniEccAdj (a b : Fin 7) : Bool :=
  (a == 0 && b == 1) || (a == 1 && b == 0) ||
  (a == 0 && b == 2) || (a == 2 && b == 0) ||
  (a == 1 && b == 3) || (a == 3 && b == 1) ||
  (a == 2 && b == 3) || (a == 3 && b == 2) ||
  (a == 1 && b == 4) || (a == 4 && b == 1) ||
  (a == 2 && b == 5) || (a == 5 && b == 2) ||
  (a == 0 && b == 6) || (a == 6 && b == 0)

/-- Concrete connected graph on `Fin 7` that does not satisfy `IsUniEcc` (Section 5.1):
edges `0-1, 0-2, 1-3, 2-3, 1-4, 2-5, 0-6` give center `{0}`, radius `2`, `d(0, 3) = 2`, and
`ecc(3) = 3`, so `d(3, C_G) + rad(G) = 4 ≠ 3 = ecc(3)`. -/
theorem not_isUniEcc_witness :
    ∃ G : SimpleGraph (Fin 7), G.Connected ∧ ¬ IsUniEcc G := by
  let G : SimpleGraph (Fin 7) :=
    { Adj := fun a b ↦ nonUniEccAdj a b = true
      symm := ⟨by decide⟩
      loopless := ⟨by decide⟩ }
  have h01 : G.Adj 0 1 := by decide
  have h02 : G.Adj 0 2 := by decide
  have h13 : G.Adj 1 3 := by decide
  have h23 : G.Adj 2 3 := by decide
  have h14 : G.Adj 1 4 := by decide
  have h25 : G.Adj 2 5 := by decide
  have h06 : G.Adj 0 6 := by decide
  have hG : G.Connected := by
    refine SimpleGraph.Connected.mk fun x y ↦ ?_
    have h0 : ∀ z : Fin 7, G.Reachable 0 z := fun z ↦ by
      fin_cases z
      · exact SimpleGraph.Reachable.refl 0
      · exact h01.reachable
      · exact h02.reachable
      · exact h01.reachable.trans h13.reachable
      · exact h01.reachable.trans h14.reachable
      · exact h02.reachable.trans h25.reachable
      · exact h06.reachable
    exact (h0 x).symm.trans (h0 y)
  have hdist_le_two : ∀ a b c : Fin 7, G.Adj a b → G.Adj b c → G.dist a c ≤ 2 :=
    fun a b c hab hbc ↦
      SimpleGraph.dist_le (SimpleGraph.Walk.cons hab (SimpleGraph.Walk.cons hbc .nil))
  have hdist_le_three : ∀ a b c d : Fin 7,
      G.Adj a b → G.Adj b c → G.Adj c d → G.dist a d ≤ 3 :=
    fun a b c d hab hbc hcd ↦ SimpleGraph.dist_le
      (SimpleGraph.Walk.cons hab (SimpleGraph.Walk.cons hbc (SimpleGraph.Walk.cons hcd .nil)))
  have hdist_ge_two : ∀ a b : Fin 7, a ≠ b → nonUniEccAdj a b = false → 2 ≤ G.dist a b := by
    intro a b hne hna
    have hpos : 0 < G.dist a b := hG.pos_dist_of_ne hne
    have hne1 : G.dist a b ≠ 1 := fun h1 ↦ by
      have hadj : nonUniEccAdj a b = true := SimpleGraph.dist_eq_one_iff_adj.mp h1
      rw [hna] at hadj
      exact Bool.false_ne_true hadj
    omega
  have hdist_ge_three : ∀ a b : Fin 7, a ≠ b → nonUniEccAdj a b = false →
      (∀ m : Fin 7, ¬ (nonUniEccAdj a m = true ∧ nonUniEccAdj m b = true)) → 3 ≤ G.dist a b := by
    intro a b hne hna hno2
    have hge2 := hdist_ge_two a b hne hna
    have hne2 : G.dist a b ≠ 2 := by
      intro h2
      obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist a b
      rw [h2] at hp
      cases p with
      | nil => simp at hp
      | cons h1 q =>
        cases q with
        | nil => simp at hp
        | cons h2' r =>
          cases r with
          | nil => exact hno2 _ ⟨h1, h2'⟩
          | cons _ _ => simp at hp
    omega
  have hecc0_le : (G.eccent 0).toNat ≤ 2 := by
    obtain ⟨w, hw⟩ := exists_isEccWit G 0
    rw [← (isEccWit_iff_dist_eq_toNat_eccent hG).mp hw]
    fin_cases w
    · simp
    · exact (SimpleGraph.dist_eq_one_iff_adj.mpr h01).le.trans (by omega)
    · exact (SimpleGraph.dist_eq_one_iff_adj.mpr h02).le.trans (by omega)
    · exact hdist_le_two 0 1 3 h01 h13
    · exact hdist_le_two 0 1 4 h01 h14
    · exact hdist_le_two 0 2 5 h02 h25
    · exact (SimpleGraph.dist_eq_one_iff_adj.mpr h06).le.trans (by omega)
  have hd03 : 2 ≤ G.dist 0 3 := hdist_ge_two 0 3 (by decide) (by decide)
  have hecc0 : (G.eccent 0).toNat = 2 := by
    have hge := dist_le_toNat_eccent_of_connected hG 0 3
    omega
  have hecc_ge3 : ∀ v : Fin 7, v ≠ 0 → 3 ≤ (G.eccent v).toNat := by
    intro v hv
    fin_cases v
    · exact absurd rfl hv
    · exact (hdist_ge_three 1 5 (by decide) (by decide) (by decide)).trans
        (dist_le_toNat_eccent_of_connected hG 1 5)
    · exact (hdist_ge_three 2 4 (by decide) (by decide) (by decide)).trans
        (dist_le_toNat_eccent_of_connected hG 2 4)
    · exact (hdist_ge_three 3 6 (by decide) (by decide) (by decide)).trans
        (dist_le_toNat_eccent_of_connected hG 3 6)
    · exact (hdist_ge_three 4 2 (by decide) (by decide) (by decide)).trans
        (dist_le_toNat_eccent_of_connected hG 4 2)
    · exact (hdist_ge_three 5 1 (by decide) (by decide) (by decide)).trans
        (dist_le_toNat_eccent_of_connected hG 5 1)
    · exact (hdist_ge_three 6 3 (by decide) (by decide) (by decide)).trans
        (dist_le_toNat_eccent_of_connected hG 6 3)
  have hrad : G.radius.toNat = 2 := by
    apply le_antisymm
    · rw [← hecc0]
      exact toNat_radius_le_toNat_eccent_of_connected hG 0
    · obtain ⟨w, hw⟩ := G.center_nonempty
      have hwe := (mem_center_iff_toNat_eccent_eq hG w).mp hw
      by_cases hw0 : w = 0
      · subst hw0; omega
      · have := hecc_ge3 w hw0; omega
  have hcenter : G.center = {0} := by
    ext v
    rw [mem_center_iff_toNat_eccent_eq hG v, hrad, Set.mem_singleton_iff]
    constructor
    · intro hv
      by_contra hne
      have := hecc_ge3 v hne
      omega
    · rintro rfl
      exact hecc0
  have hecc3_le : (G.eccent 3).toNat ≤ 3 := by
    obtain ⟨w, hw⟩ := exists_isEccWit G 3
    rw [← (isEccWit_iff_dist_eq_toNat_eccent hG).mp hw]
    fin_cases w
    · exact (hdist_le_two 3 1 0 h13.symm h01.symm).trans (by omega)
    · exact (SimpleGraph.dist_eq_one_iff_adj.mpr h13.symm).le.trans (by omega)
    · exact (SimpleGraph.dist_eq_one_iff_adj.mpr h23.symm).le.trans (by omega)
    · simp
    · exact (hdist_le_two 3 1 4 h13.symm h14).trans (by omega)
    · exact (hdist_le_two 3 2 5 h23.symm h25).trans (by omega)
    · exact hdist_le_three 3 1 0 6 h13.symm h01.symm h06
  refine ⟨G, hG, fun huni ↦ ?_⟩
  have h3 := huni 3
  have hd3C : vertSetDist G 3 G.center = G.dist 3 0 := by
    rw [hcenter]
    obtain ⟨x, hx, hdx⟩ :=
      exists_dist_eq_vertSetDist_of_connected hG (Set.singleton_nonempty 0) 3
    rw [Set.mem_singleton_iff] at hx
    subst hx
    exact hdx.symm
  have hc30 : G.dist 3 0 = G.dist 0 3 := SimpleGraph.dist_comm
  rw [hd3C, hc30, hrad] at h3
  omega

end Section5Witnesses

end Papers.arxiv_2111_13238
