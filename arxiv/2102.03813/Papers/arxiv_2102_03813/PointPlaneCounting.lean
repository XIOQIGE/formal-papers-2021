module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bikramaditya Sahu, "A characterization of
   the planes meeting a hyperbolic quadric of $\PG(3,q)$ in a conic", arXiv:2102.03813,
   https://arxiv.org/abs/2102.03813. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_03813.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Point-Plane Incidence Counting and Size of the Secant Plane Family in $\mathrm{PG}(3, q)$

Complete formalization of Section 2 (`Preliminaries`, `main.tex` L53–206) of `arXiv:2102.03813v1`
(*A characterization of the planes meeting a hyperbolic quadric of $\mathrm{PG}(3,q)$ in a conic*,
Bikramaditya Sahu), proved under standard Lean axioms.

Given a nonempty family `𝒮` of projective planes in $\mathrm{PG}(3, q)$ (`Module.finrank F V = 4`,
`q = Nat.card F`) satisfying the point-plane incidence property `(P1)`, we establish the double
counting equations for point-plane pairs and ordered plane-pair triples, divisibility of the total
black-point count `|B|`, constancy of the black-point count `(q + 1) * r` in planes of `𝒮` and
`q + (q + 1) * r` in tangent planes, the determination `r = 1`, `|𝒮| = q^3 - q`, and
`|B| = (q + 1)^2`, equality between the number of tangent planes through any line and the number of
black points on that line, and under `(P2)` the restriction `|l ∩ B| ∈ {0, 1, 2, q + 1}`.

## Main declarations

- `Papers.arxiv_2102_03813.disjoint_blackPoints_whitePoints`,
  `Papers.arxiv_2102_03813.blackPoints_union_whitePoints`,
  `Papers.arxiv_2102_03813.ncard_blackPoints_add_whitePoints`:
  partition of `ℙ F V` into black and white points (`|B| + |W| = q^3 + q^2 + q + 1`).
- `Papers.arxiv_2102_03813.ncard_blackPoints_mul_add_whitePoints_mul`,
  `Papers.arxiv_2102_03813.ncard_incident_triples_eq`,
  `Papers.arxiv_2102_03813.ncard_incident_triples_odd_eq`:
  double-counting identities for point-plane pairs and incident triples.
- `Papers.arxiv_2102_03813.card_add_one_dvd_ncard_blackPoints_of_even`,
  `Papers.arxiv_2102_03813.card_add_one_div_two_dvd_ncard_blackPoints_of_odd`:
  divisibility of `|B|` by `q + 1` (for `q` even) and `(q + 1) / 2` (for `q` odd).
- `Papers.arxiv_2102_03813.planeBlackMultiplicity_le`,
  `Papers.arxiv_2102_03813.ncard_add_mul_planeBlackMultiplicity`,
  `Papers.arxiv_2102_03813.cube_sub_mul_planeBlackMultiplicity`,
  `Papers.arxiv_2102_03813.ncard_inter_blackPoints_of_mem`,
  `Papers.arxiv_2102_03813.exists_fixed_ncard_blackPoints_in_plane`:
  constancy of `|π ∩ B| = (q + 1) * r` for `π ∈ 𝒮` and `q^3 - q * r = |𝒮|`.
- `Papers.arxiv_2102_03813.ncard_inter_blackPoints_of_mem_tangentPlanes`,
  `Papers.arxiv_2102_03813.one_le_planeBlackMultiplicity_and_le_pred`:
  `|π ∩ B| = q + (q + 1) * r` for `π ∈ tangentPlanes 𝒮` and the bounds `1 ≤ r ≤ q - 1`.
- `Papers.arxiv_2102_03813.planeBlackMultiplicity_eq_one`,
  `Papers.arxiv_2102_03813.ncard_planes_eq_cube_sub_card`,
  `Papers.arxiv_2102_03813.ncard_blackPoints_eq_sq`,
  `Papers.arxiv_2102_03813.ncard_inter_blackPoints_eq_card_add_one`,
  `Papers.arxiv_2102_03813.size_sigma_and_blackPoints`:
  exact evaluation `r = 1`, `|𝒮| = q^3 - q`, `|B| = (q + 1)^2`, and `|π ∩ B| = q + 1` on `𝒮`.
- `Papers.arxiv_2102_03813.ncard_tangentPlanes_eq_sq`,
  `Papers.arxiv_2102_03813.ncard_inter_blackPoints_tangentPlane`,
  `Papers.arxiv_2102_03813.ncard_tangentPlanes_through_line_eq_ncard_blackPoints`,
  `Papers.arxiv_2102_03813.ncard_line_inter_blackPoints_mem`,
  `Papers.arxiv_2102_03813.exists_tangentPlane_containing_blackPoint`:
  tangent plane counts, line-tangent-plane duality, possible line intersection sizes
  `{0, 1, 2, q + 1}`, and existence of a tangent plane through every black point.

## Source correspondence

- `main.tex` (`arXiv:2102.03813v1`), Section 2:
  - Equation (1) (``, L56–58): `disjoint_blackPoints_whitePoints`,
    `blackPoints_union_whitePoints`, `ncard_blackPoints_add_whitePoints`.
  - Equation (2) (``, L60–65): `ncard_blackPoints_mul_add_whitePoints_mul`.
  - Equations (3)–(4) (``, ``, L67–77): `ncard_incident_triples_eq`,
    `ncard_incident_triples_odd_eq`.
  - Lemma 2.1 (``, L79–88): `card_add_one_dvd_ncard_blackPoints_of_even`,
    `card_add_one_div_two_dvd_ncard_blackPoints_of_odd`.
  - Lemma 2.2 (``, L90–105) & Equation (5) (``, L107–111):
    `planeBlackMultiplicity_le`, `ncard_add_mul_planeBlackMultiplicity`,
    `cube_sub_mul_planeBlackMultiplicity`, `ncard_inter_blackPoints_of_mem`,
    `exists_fixed_ncard_blackPoints_in_plane`.
  - Lemma 2.3 (``, L113–126): `ncard_inter_blackPoints_of_mem_tangentPlanes`.
  - Corollary 2.4 (``, L128–137): `one_le_planeBlackMultiplicity_and_le_pred`.
  - Lemma 2.5 (``, L139–167): `planeBlackMultiplicity_eq_one`,
    `ncard_planes_eq_cube_sub_card`, `ncard_blackPoints_eq_sq`,
    `ncard_inter_blackPoints_eq_card_add_one`, `size_sigma_and_blackPoints`.
  - Corollary 2.6 (``, L169–178): `ncard_tangentPlanes_eq_sq`,
    `ncard_inter_blackPoints_tangentPlane`.
  - Lemma 2.7 (``, L182–192):
    `ncard_tangentPlanes_through_line_eq_ncard_blackPoints`.
  - Corollary 2.8 (``, L194–200): `ncard_line_inter_blackPoints_mem`.
  - Corollary 2.9 (``, L204–206): `exists_tangentPlane_containing_blackPoint`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2102_03813

open Projectivization
open scoped LinearAlgebra.Projectivization

/-! ### 1. Finite double-counting and arithmetic helpers -/

section Helpers

private theorem double_count_partition_both {α β : Type*} [Finite α] [Finite β]
    {A A₁ A₂ : Set α} {B B₁ B₂ : Set β} (R : α → β → Prop)
    (hA_disj : Disjoint A₁ A₂) (hA_union : A₁ ∪ A₂ = A)
    (hB_disj : Disjoint B₁ B₂) (hB_union : B₁ ∪ B₂ = B)
    {c₁ c₂ d₁ d₂ : ℕ}
    (hc₁ : ∀ a ∈ A₁, {b ∈ B | R a b}.ncard = c₁)
    (hc₂ : ∀ a ∈ A₂, {b ∈ B | R a b}.ncard = c₂)
    (hd₁ : ∀ b ∈ B₁, {a ∈ A | R a b}.ncard = d₁)
    (hd₂ : ∀ b ∈ B₂, {a ∈ A | R a b}.ncard = d₂) :
    A₁.ncard * c₁ + A₂.ncard * c₂ = B₁.ncard * d₁ + B₂.ncard * d₂ := by
  classical
  let _ := Fintype.ofFinite α
  let _ := Fintype.ofFinite β
  have hL_fib : ∀ a : α, {b ∈ B | R a b}.ncard = ∑ b ∈ B.toFinset, if R a b then 1 else 0 := by
    intro a
    rw [Set.ncard_eq_toFinset_card', ← Finset.card_filter]
    congr 1; ext b; simp
  have hR_fib : ∀ b : β, {a ∈ A | R a b}.ncard = ∑ a ∈ A.toFinset, if R a b then 1 else 0 := by
    intro b
    rw [Set.ncard_eq_toFinset_card', ← Finset.card_filter]
    congr 1; ext a; simp
  have hcomm : ∑ a ∈ A.toFinset, {b ∈ B | R a b}.ncard =
      ∑ b ∈ B.toFinset, {a ∈ A | R a b}.ncard := by
    simp_rw [hL_fib, hR_fib]
    exact Finset.sum_comm
  have hA_fin : A.toFinset = A₁.toFinset ∪ A₂.toFinset := by
    rw [← hA_union, Set.toFinset_union]
  have hB_fin : B.toFinset = B₁.toFinset ∪ B₂.toFinset := by
    rw [← hB_union, Set.toFinset_union]
  have hL_sum : ∑ a ∈ A.toFinset, {b ∈ B | R a b}.ncard = A₁.ncard * c₁ + A₂.ncard * c₂ := by
    rw [hA_fin, Finset.sum_union (Set.disjoint_toFinset.mpr hA_disj),
      Finset.sum_congr rfl fun a ha ↦ hc₁ a (Set.mem_toFinset.mp ha),
      Finset.sum_congr rfl fun a ha ↦ hc₂ a (Set.mem_toFinset.mp ha),
      Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul,
      Set.ncard_eq_toFinset_card', Set.ncard_eq_toFinset_card']
  have hR_sum : ∑ b ∈ B.toFinset, {a ∈ A | R a b}.ncard = B₁.ncard * d₁ + B₂.ncard * d₂ := by
    rw [hB_fin, Finset.sum_union (Set.disjoint_toFinset.mpr hB_disj),
      Finset.sum_congr rfl fun b hb ↦ hd₁ b (Set.mem_toFinset.mp hb),
      Finset.sum_congr rfl fun b hb ↦ hd₂ b (Set.mem_toFinset.mp hb),
      Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul,
      Set.ncard_eq_toFinset_card', Set.ncard_eq_toFinset_card']
  linarith

private theorem double_count_partition_const {α β : Type*} [Finite α] [Finite β]
    {A A₁ A₂ : Set α} (B : Set β) (R : α → β → Prop)
    (hA_disj : Disjoint A₁ A₂) (hA_union : A₁ ∪ A₂ = A)
    {c₁ c₂ d : ℕ}
    (hc₁ : ∀ a ∈ A₁, {b ∈ B | R a b}.ncard = c₁)
    (hc₂ : ∀ a ∈ A₂, {b ∈ B | R a b}.ncard = c₂)
    (hd : ∀ b ∈ B, {a ∈ A | R a b}.ncard = d) :
    A₁.ncard * c₁ + A₂.ncard * c₂ = B.ncard * d := by
  have h := double_count_partition_both (B := B) (B₁ := B) (B₂ := ∅) (d₂ := 0) R
    hA_disj hA_union (Set.disjoint_empty B) (Set.union_empty B) hc₁ hc₂ hd (by simp)
  simpa using h

private theorem ncard_offDiag_pairs {α : Type*} [Finite α] (S : Set α) :
    {p : α × α | p.1 ∈ S ∧ p.2 ∈ S ∧ p.1 ≠ p.2}.ncard = S.ncard * (S.ncard - 1) := by
  classical
  let _ := Fintype.ofFinite α
  rw [Set.ncard_eq_toFinset_card', Set.ncard_eq_toFinset_card']
  have heq : {p : α × α | p.1 ∈ S ∧ p.2 ∈ S ∧ p.1 ≠ p.2}.toFinset = S.toFinset.offDiag := by
    ext ⟨a, b⟩
    simp [Finset.mem_offDiag]
  rw [heq, Finset.offDiag_card]
  cases S.toFinset.card with
  | zero => simp
  | succ n => simp [Nat.add_mul, Nat.mul_add]

private theorem cast_sq_sub_self {q : ℕ} (hq : 2 ≤ q) :
    ((q ^ 2 - q : ℕ) : ℤ) = (q : ℤ) ^ 2 - q := by
  have h1 : q ≤ q ^ 2 := by nlinarith
  rw [Nat.cast_sub h1, Nat.cast_pow]

private theorem cast_sq_sub_self_sub_one {q : ℕ} (hq : 2 ≤ q) :
    ((q ^ 2 - q - 1 : ℕ) : ℤ) = (q : ℤ) ^ 2 - q - 1 := by
  have h1 : 1 ≤ q ^ 2 - q := by
    have : 2 * q ≤ q ^ 2 := by nlinarith
    omega
  rw [Nat.cast_sub h1, cast_sq_sub_self hq, Nat.cast_one]

private theorem cast_sq_sub_one {q : ℕ} (hq : 2 ≤ q) :
    ((q ^ 2 - 1 : ℕ) : ℤ) = (q : ℤ) ^ 2 - 1 := by
  have h1 : 1 ≤ q ^ 2 := by nlinarith
  rw [Nat.cast_sub h1, Nat.cast_pow, Nat.cast_one]

private theorem coprime_add_one_sq_sub_sub_one {q : ℕ} (hq : 2 ≤ q) :
    Nat.Coprime (q + 1) (q ^ 2 - q - 1) := by
  have hid : q ^ 2 - q - 1 = (q + 1) * (q - 2) + 1 := by
    zify [hq]
    rw [cast_sq_sub_self_sub_one hq]
    ring
  rw [hid]
  exact Nat.coprime_of_dvd' fun p _ hp1 hp2 ↦ by
    have hdvd : p ∣ (q + 1) * (q - 2) := dvd_mul_of_dvd_left hp1 (q - 2)
    exact (Nat.dvd_add_right hdvd).mp hp2

private theorem coprime_add_one_sub_one_of_even {q : ℕ} (hq : 2 ≤ q) (heven : Even q) :
    Nat.Coprime (q + 1) (q - 1) := by
  refine Nat.coprime_of_dvd' fun p _ hp1 hp2 ↦ ?_
  have h2 : p ∣ 2 := by
    have hsum : (q - 1) + 2 = q + 1 := by omega
    exact (Nat.dvd_add_right hp2).mp (hsum ▸ hp1)
  rcases (Nat.dvd_prime Nat.prime_two).mp h2 with rfl | rfl
  · exact dvd_refl 1
  · obtain ⟨k, rfl⟩ := heven
    omega

end Helpers

/-! ### 2. Point partition and double-counting equations -/

section DoubleCounting

variable {F V : Type*} [Field F] [Finite F] [AddCommGroup V] [Module F V]

/-- The sets of black points and white points of `𝒮` are disjoint because `q^2 - q < q^2` for
every finite field `F` (`q ≥ 2`). -/
theorem disjoint_blackPoints_whitePoints {𝒮 : Set (Projectivization.Subspace F V)} :
    Disjoint (blackPoints 𝒮) (whitePoints 𝒮) := by
  rw [Set.disjoint_left]
  intro x hbx hwx
  rw [mem_blackPoints_iff] at hbx
  rw [mem_whitePoints_iff] at hwx
  have hq : 2 ≤ Nat.card F := two_le_card_field
  have : Nat.card F ≤ Nat.card F ^ 2 := by nlinarith
  omega

omit [Finite F] in
/-- Under the point-plane incidence property `(P1)`, every point of `ℙ F V` is either black or
white. -/
theorem blackPoints_union_whitePoints {𝒮 : Set (Projectivization.Subspace F V)}
    (hP1 : PointPlaneProperty 𝒮) :
    blackPoints 𝒮 ∪ whitePoints 𝒮 = Set.univ := by
  ext x
  simp only [Set.mem_union, mem_blackPoints_iff, mem_whitePoints_iff, Set.mem_univ, iff_true]
  exact pointPlaneProperty_iff.mp hP1 x

/-- The numbers of black and white points in $\mathrm{PG}(3, q)$ sum to `q^3 + q^2 + q + 1`. -/
theorem ncard_blackPoints_add_whitePoints (hV : Module.finrank F V = 4)
    {𝒮 : Set (Projectivization.Subspace F V)} (hP1 : PointPlaneProperty 𝒮) :
    (blackPoints 𝒮).ncard + (whitePoints 𝒮).ncard =
      Nat.card F ^ 3 + Nat.card F ^ 2 + Nat.card F + 1 := by
  have ⟨_, _⟩ := finite_ambient_and_subspace hV
  rw [← Set.ncard_union_eq disjoint_blackPoints_whitePoints (Set.toFinite _) (Set.toFinite _),
    blackPoints_union_whitePoints hP1, ncard_univ_points hV]

/-- Double-counting point-plane incidences `{(x, π) | π ∈ 𝒮 ∧ x ∈ π}` yields
`b * (q^2 - q) + w * q^2 = |𝒮| * (q^2 + q + 1)`. -/
theorem ncard_blackPoints_mul_add_whitePoints_mul (hV : Module.finrank F V = 4)
    {𝒮 : Set (Projectivization.Subspace F V)} (h𝒮_planes : 𝒮 ⊆ planes F V)
    (hP1 : PointPlaneProperty 𝒮) :
    (blackPoints 𝒮).ncard * (Nat.card F ^ 2 - Nat.card F) +
        (whitePoints 𝒮).ncard * Nat.card F ^ 2 =
      𝒮.ncard * (Nat.card F ^ 2 + Nat.card F + 1) := by
  have ⟨_, _⟩ := finite_ambient_and_subspace hV
  refine double_count_partition_const 𝒮 (fun x π ↦ x ∈ π)
    disjoint_blackPoints_whitePoints (blackPoints_union_whitePoints hP1)
    (fun x hx ↦ ?_) (fun x hx ↦ ?_) (fun π hπ ↦ ?_)
  · rw [← planesThroughPoint_def]
    exact mem_blackPoints_iff.mp hx
  · rw [← planesThroughPoint_def]
    exact mem_whitePoints_iff.mp hx
  · have hset : {x ∈ (Set.univ : Set (ℙ F V)) | x ∈ π} = (π : Set (ℙ F V)) := by ext x; simp
    rw [hset]
    exact ncard_plane_points hV (mem_planes_iff.mp (h𝒮_planes hπ))

/-- Double-counting ordered incident triples
`{(x, π, σ) | π ∈ 𝒮 ∧ σ ∈ 𝒮 ∧ π ≠ σ ∧ x ∈ π ∩ σ}` yields
`b * (q^2 - q) * (q^2 - q - 1) + w * q^2 * (q^2 - 1) = |𝒮| * (|𝒮| - 1) * (q + 1)`. -/
theorem ncard_incident_triples_eq (hV : Module.finrank F V = 4)
    {𝒮 : Set (Projectivization.Subspace F V)} (h𝒮_planes : 𝒮 ⊆ planes F V)
    (hP1 : PointPlaneProperty 𝒮) :
    (blackPoints 𝒮).ncard * (Nat.card F ^ 2 - Nat.card F) *
        (Nat.card F ^ 2 - Nat.card F - 1) +
      (whitePoints 𝒮).ncard * Nat.card F ^ 2 * (Nat.card F ^ 2 - 1) =
      𝒮.ncard * (𝒮.ncard - 1) * (Nat.card F + 1) := by
  have ⟨_, _⟩ := finite_ambient_and_subspace hV
  let P : Set (Projectivization.Subspace F V × Projectivization.Subspace F V) :=
    {p | p.1 ∈ 𝒮 ∧ p.2 ∈ 𝒮 ∧ p.1 ≠ p.2}
  have hpt : ∀ x : ℙ F V, {p ∈ P | x ∈ (p.1 : Set (ℙ F V)) ∩ p.2}.ncard =
      (planesThroughPoint 𝒮 x).ncard * ((planesThroughPoint 𝒮 x).ncard - 1) := by
    intro x
    have hset : {p ∈ P | x ∈ (p.1 : Set (ℙ F V)) ∩ p.2} =
        {p : Projectivization.Subspace F V × Projectivization.Subspace F V |
          p.1 ∈ planesThroughPoint 𝒮 x ∧ p.2 ∈ planesThroughPoint 𝒮 x ∧ p.1 ≠ p.2} := by
      ext ⟨π, σ⟩
      simp only [P, Set.mem_ofPred_eq, Set.mem_inter_iff, SetLike.mem_coe,
        mem_planesThroughPoint_iff]
      tauto
    rw [hset, ncard_offDiag_pairs]
  have hdc : (blackPoints 𝒮).ncard *
        ((Nat.card F ^ 2 - Nat.card F) * (Nat.card F ^ 2 - Nat.card F - 1)) +
      (whitePoints 𝒮).ncard * (Nat.card F ^ 2 * (Nat.card F ^ 2 - 1)) =
      P.ncard * (Nat.card F + 1) := by
    refine double_count_partition_const P (fun x p ↦ x ∈ (p.1 : Set (ℙ F V)) ∩ p.2)
      disjoint_blackPoints_whitePoints (blackPoints_union_whitePoints hP1)
      (fun x hx ↦ by rw [hpt x, mem_blackPoints_iff.mp hx])
      (fun x hx ↦ by rw [hpt x, mem_whitePoints_iff.mp hx])
      (fun ⟨π, σ⟩ ⟨hπ, hσ, hne⟩ ↦ ?_)
    have hset : {x ∈ (Set.univ : Set (ℙ F V)) | x ∈ (π : Set (ℙ F V)) ∩ σ} =
        (π : Set (ℙ F V)) ∩ σ := by ext x; simp
    rw [hset]
    exact ncard_inter_planes_of_ne hV (mem_planes_iff.mp (h𝒮_planes hπ))
      (mem_planes_iff.mp (h𝒮_planes hσ)) hne
  have hPcard : P.ncard = 𝒮.ncard * (𝒮.ncard - 1) := ncard_offDiag_pairs 𝒮
  rw [hPcard] at hdc
  linarith

/-- For odd `q = Nat.card F`, dividing the incident-triple identity by `2` gives
`b * (q * (q - 1) / 2) * (q^2 - q - 1) + w * (q^2 * (q - 1) * (q + 1) / 2) =
  |𝒮| * (|𝒮| - 1) * (q + 1) / 2`. -/
theorem ncard_incident_triples_odd_eq (hV : Module.finrank F V = 4)
    {𝒮 : Set (Projectivization.Subspace F V)} (h𝒮_planes : 𝒮 ⊆ planes F V)
    (hP1 : PointPlaneProperty 𝒮) (hodd : Odd (Nat.card F)) :
    (blackPoints 𝒮).ncard * (Nat.card F * (Nat.card F - 1) / 2) *
        (Nat.card F ^ 2 - Nat.card F - 1) +
      (whitePoints 𝒮).ncard * (Nat.card F ^ 2 * (Nat.card F - 1) * (Nat.card F + 1) / 2) =
      𝒮.ncard * (𝒮.ncard - 1) * (Nat.card F + 1) / 2 := by
  have heq3 := ncard_incident_triples_eq hV h𝒮_planes hP1
  set q := Nat.card F
  obtain ⟨k, hk⟩ := hodd
  have hqm1 : q - 1 = 2 * k := by omega
  have hqp1 : q + 1 = 2 * (k + 1) := by omega
  have ht1 : 2 * (q * (q - 1) / 2) = q ^ 2 - q := by
    have hmul : q * (q - 1) = 2 * (q * k) := by rw [hqm1]; ring
    rw [hmul, Nat.mul_div_cancel_left _ (by omega), ← hmul]
    have hq2 : q ≤ q ^ 2 := by nlinarith
    zify [hq2, (by omega : 1 ≤ q)]
    ring
  have ht2 : 2 * (q ^ 2 * (q - 1) * (q + 1) / 2) = q ^ 2 * (q ^ 2 - 1) := by
    have hmul : q ^ 2 * (q - 1) * (q + 1) = 2 * (q ^ 2 * (q - 1) * (k + 1)) := by
      rw [hqp1]; ring
    rw [hmul, Nat.mul_div_cancel_left _ (by omega), ← hmul]
    have h1 : 1 ≤ q ^ 2 := by nlinarith
    zify [h1, (by omega : 1 ≤ q)]
    ring
  have ht3 : 2 * (𝒮.ncard * (𝒮.ncard - 1) * (q + 1) / 2) =
      𝒮.ncard * (𝒮.ncard - 1) * (q + 1) := by
    have hmul : 𝒮.ncard * (𝒮.ncard - 1) * (q + 1) =
        2 * (𝒮.ncard * (𝒮.ncard - 1) * (k + 1)) := by rw [hqp1]; ring
    rw [hmul, Nat.mul_div_cancel_left _ (by omega)]
  have h2eq :
      2 * ((blackPoints 𝒮).ncard * (q * (q - 1) / 2) * (q ^ 2 - q - 1) +
        (whitePoints 𝒮).ncard * (q ^ 2 * (q - 1) * (q + 1) / 2)) =
      2 * (𝒮.ncard * (𝒮.ncard - 1) * (q + 1) / 2) := by
    calc
      2 * ((blackPoints 𝒮).ncard * (q * (q - 1) / 2) * (q ^ 2 - q - 1) +
          (whitePoints 𝒮).ncard * (q ^ 2 * (q - 1) * (q + 1) / 2))
        = (blackPoints 𝒮).ncard * (2 * (q * (q - 1) / 2)) * (q ^ 2 - q - 1) +
          (whitePoints 𝒮).ncard * (2 * (q ^ 2 * (q - 1) * (q + 1) / 2)) := by ring
      _ = (blackPoints 𝒮).ncard * (q ^ 2 - q) * (q ^ 2 - q - 1) +
          (whitePoints 𝒮).ncard * q ^ 2 * (q ^ 2 - 1) := by rw [ht1, ht2]; ring
      _ = 𝒮.ncard * (𝒮.ncard - 1) * (q + 1) := heq3
      _ = 2 * (𝒮.ncard * (𝒮.ncard - 1) * (q + 1) / 2) := ht3.symm
  exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2) h2eq

/-! ### 3. Divisibility of the black-point count -/

/-- When `q = Nat.card F` is even, `q + 1` divides `(blackPoints 𝒮).ncard`. -/
theorem card_add_one_dvd_ncard_blackPoints_of_even (hV : Module.finrank F V = 4)
    {𝒮 : Set (Projectivization.Subspace F V)} (h𝒮_planes : 𝒮 ⊆ planes F V)
    (hP1 : PointPlaneProperty 𝒮) (heven : Even (Nat.card F)) :
    (Nat.card F + 1) ∣ (blackPoints 𝒮).ncard := by
  have heq3 := ncard_incident_triples_eq hV h𝒮_planes hP1
  set q := Nat.card F
  have hq : 2 ≤ q := two_le_card_field
  have hsq1 : q ^ 2 - 1 = (q - 1) * (q + 1) := by
    zify [(by nlinarith : 1 ≤ q ^ 2), (by omega : 1 ≤ q)]
    ring
  have hdvd_prod : (q + 1) ∣
      (blackPoints 𝒮).ncard * ((q ^ 2 - q) * (q ^ 2 - q - 1)) := by
    have hdvd_rhs : (q + 1) ∣ 𝒮.ncard * (𝒮.ncard - 1) * (q + 1) := dvd_mul_left (q + 1) _
    have hdvd_w : (q + 1) ∣ (whitePoints 𝒮).ncard * q ^ 2 * (q ^ 2 - 1) := by
      rw [hsq1, ← mul_assoc]
      exact dvd_mul_left (q + 1) _
    have hsum : (blackPoints 𝒮).ncard * ((q ^ 2 - q) * (q ^ 2 - q - 1)) +
        (whitePoints 𝒮).ncard * q ^ 2 * (q ^ 2 - 1) =
        𝒮.ncard * (𝒮.ncard - 1) * (q + 1) := by linarith
    exact (Nat.dvd_add_iff_left hdvd_w).mpr (hsum ▸ hdvd_rhs)
  have hqq : q ^ 2 - q = q * (q - 1) := by
    zify [(by nlinarith : q ≤ q ^ 2), (by omega : 1 ≤ q)]
    ring
  have hcop_q : Nat.Coprime (q + 1) q := by simp
  have hcop_qm1 : Nat.Coprime (q + 1) (q - 1) := coprime_add_one_sub_one_of_even hq heven
  have hcop_quad : Nat.Coprime (q + 1) (q ^ 2 - q - 1) := coprime_add_one_sq_sub_sub_one hq
  have hcop0 : Nat.Coprime (q + 1) ((q * (q - 1)) * (q ^ 2 - q - 1)) :=
    (hcop_q.mul_right hcop_qm1).mul_right hcop_quad
  have hcop : Nat.Coprime (q + 1) ((q ^ 2 - q) * (q ^ 2 - q - 1)) := by
    rw [← hqq] at hcop0
    exact hcop0
  rw [mul_comm] at hdvd_prod
  exact hcop.dvd_of_dvd_mul_left hdvd_prod

/-- When `q = Nat.card F` is odd, `(q + 1) / 2` divides `(blackPoints 𝒮).ncard`. -/
theorem card_add_one_div_two_dvd_ncard_blackPoints_of_odd (hV : Module.finrank F V = 4)
    {𝒮 : Set (Projectivization.Subspace F V)} (h𝒮_planes : 𝒮 ⊆ planes F V)
    (hP1 : PointPlaneProperty 𝒮) (hodd : Odd (Nat.card F)) :
    ((Nat.card F + 1) / 2) ∣ (blackPoints 𝒮).ncard := by
  have heq4 := ncard_incident_triples_odd_eq hV h𝒮_planes hP1 hodd
  set q := Nat.card F
  have hq : 2 ≤ q := two_le_card_field
  obtain ⟨k, hk⟩ := hodd
  set m := (q + 1) / 2
  have hm_eq : m = k + 1 := by omega
  have hqm1_eq : q - 1 = 2 * (m - 1) := by omega
  have hqp1_eq : q + 1 = 2 * m := by omega
  have hqm1_div : q * (q - 1) / 2 = q * (m - 1) := by
    have hmul : q * (q - 1) = 2 * (q * (m - 1)) := by rw [hqm1_eq]; ring
    rw [hmul, Nat.mul_div_cancel_left _ (by omega)]
  have hw_div : q ^ 2 * (q - 1) * (q + 1) / 2 = q ^ 2 * (q - 1) * m := by
    have hmul : q ^ 2 * (q - 1) * (q + 1) = 2 * (q ^ 2 * (q - 1) * m) := by
      rw [hqp1_eq]; ring
    rw [hmul, Nat.mul_div_cancel_left _ (by omega)]
  have hrhs_div : 𝒮.ncard * (𝒮.ncard - 1) * (q + 1) / 2 = 𝒮.ncard * (𝒮.ncard - 1) * m := by
    have hmul : 𝒮.ncard * (𝒮.ncard - 1) * (q + 1) = 2 * (𝒮.ncard * (𝒮.ncard - 1) * m) := by
      rw [hqp1_eq]; ring
    rw [hmul, Nat.mul_div_cancel_left _ (by omega)]
  rw [hqm1_div, hw_div, hrhs_div] at heq4
  have hdvd_prod : m ∣ (blackPoints 𝒮).ncard * (q * (m - 1) * (q ^ 2 - q - 1)) := by
    have hdvd_rhs : m ∣ 𝒮.ncard * (𝒮.ncard - 1) * m := dvd_mul_left m _
    have hdvd_w : m ∣ (whitePoints 𝒮).ncard * (q ^ 2 * (q - 1) * m) := by
      rw [← mul_assoc]
      exact dvd_mul_left m _
    have hsum : (blackPoints 𝒮).ncard * (q * (m - 1) * (q ^ 2 - q - 1)) +
        (whitePoints 𝒮).ncard * (q ^ 2 * (q - 1) * m) =
        𝒮.ncard * (𝒮.ncard - 1) * m := by linarith
    exact (Nat.dvd_add_iff_left hdvd_w).mpr (hsum ▸ hdvd_rhs)
  have hcop_mm1 : Nat.Coprime m (m - 1) := by
    refine Nat.coprime_of_dvd' fun p _ hp1 hp2 ↦ ?_
    have : (m - 1) + 1 = m := by omega
    exact (Nat.dvd_add_right hp2).mp (this ▸ hp1)
  have hcop_q : Nat.Coprime m q := by
    refine Nat.coprime_of_dvd' fun p _ hp1 hp2 ↦ ?_
    have h2m : p ∣ 2 * m := dvd_mul_of_dvd_right hp1 2
    exact (Nat.dvd_add_right hp2).mp (hqp1_eq ▸ h2m)
  have hcop_quad : Nat.Coprime m (q ^ 2 - q - 1) :=
    (coprime_add_one_sq_sub_sub_one hq).coprime_dvd_left ⟨2, by omega⟩
  have hcop : Nat.Coprime m (q * (m - 1) * (q ^ 2 - q - 1)) :=
    (hcop_q.mul_right hcop_mm1).mul_right hcop_quad
  rw [mul_comm] at hdvd_prod
  exact hcop.dvd_of_dvd_mul_left hdvd_prod

end DoubleCounting

/-! ### 4. Fixed black-point count in planes of `𝒮` and in tangent planes -/

section PlaneMultiplicity

variable {F V : Type*} [Field F] [Finite F] [AddCommGroup V] [Module F V]

private theorem plane_black_white_partition (hV : Module.finrank F V = 4)
    {𝒮 : Set (Projectivization.Subspace F V)} (hP1 : PointPlaneProperty 𝒮)
    {π : Projectivization.Subspace F V} (hπ : Module.finrank F π.submodule = 3) :
    Disjoint ((π : Set (ℙ F V)) ∩ blackPoints 𝒮) ((π : Set (ℙ F V)) ∩ whitePoints 𝒮) ∧
      ((π : Set (ℙ F V)) ∩ blackPoints 𝒮) ∪ ((π : Set (ℙ F V)) ∩ whitePoints 𝒮) =
        (π : Set (ℙ F V)) ∧
      ((π : Set (ℙ F V)) ∩ blackPoints 𝒮).ncard +
        ((π : Set (ℙ F V)) ∩ whitePoints 𝒮).ncard =
        Nat.card F ^ 2 + Nat.card F + 1 := by
  have ⟨_, _⟩ := finite_ambient_and_subspace hV
  have hdisj : Disjoint ((π : Set (ℙ F V)) ∩ blackPoints 𝒮)
      ((π : Set (ℙ F V)) ∩ whitePoints 𝒮) :=
    disjoint_blackPoints_whitePoints.mono Set.inter_subset_right Set.inter_subset_right
  have hunion : ((π : Set (ℙ F V)) ∩ blackPoints 𝒮) ∪ ((π : Set (ℙ F V)) ∩ whitePoints 𝒮) =
      (π : Set (ℙ F V)) := by
    rw [← Set.inter_union_distrib_left, blackPoints_union_whitePoints hP1, Set.inter_univ]
  refine ⟨hdisj, hunion, ?_⟩
  rw [← Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _), hunion,
    ncard_plane_points hV hπ]

private theorem plane_black_multiplicity_spec (hV : Module.finrank F V = 4)
    {𝒮 : Set (Projectivization.Subspace F V)} (h𝒮_planes : 𝒮 ⊆ planes F V)
    (hP1 : PointPlaneProperty 𝒮) {π : Projectivization.Subspace F V} (hπ : π ∈ 𝒮) :
    planeBlackMultiplicity 𝒮 ≤ Nat.card F ∧
      ((π : Set (ℙ F V)) ∩ blackPoints 𝒮).ncard =
        (Nat.card F + 1) * planeBlackMultiplicity 𝒮 ∧
      𝒮.ncard + Nat.card F * planeBlackMultiplicity 𝒮 = Nat.card F ^ 3 := by
  have ⟨_, _⟩ := finite_ambient_and_subspace hV
  have hπ3 : Module.finrank F π.submodule = 3 := mem_planes_iff.mp (h𝒮_planes hπ)
  obtain ⟨hdisj, hunion, hbw⟩ := plane_black_white_partition hV hP1 hπ3
  set q := Nat.card F
  have hq : 2 ≤ q := two_le_card_field
  set b_π := ((π : Set (ℙ F V)) ∩ blackPoints 𝒮).ncard
  set w_π := ((π : Set (ℙ F V)) ∩ whitePoints 𝒮).ncard
  have hpt : ∀ x ∈ (π : Set (ℙ F V)),
      {σ ∈ 𝒮 \ {π} | x ∈ σ}.ncard = (planesThroughPoint 𝒮 x).ncard - 1 := by
    intro x hxπ
    have hset : {σ ∈ 𝒮 \ {π} | x ∈ σ} = planesThroughPoint 𝒮 x \ {π} := by
      ext σ
      simp only [Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_singleton_iff,
        mem_planesThroughPoint_iff]
      tauto
    rw [hset, Set.ncard_sdiff_singleton_of_mem (mem_planesThroughPoint_iff.mpr ⟨hπ, hxπ⟩)]
  have heq_inc : b_π * (q ^ 2 - q - 1) + w_π * (q ^ 2 - 1) = (𝒮.ncard - 1) * (q + 1) := by
    rw [← Set.ncard_sdiff_singleton_of_mem hπ]
    refine double_count_partition_const (𝒮 \ {π}) (fun x σ ↦ x ∈ σ) hdisj hunion
      (fun x hx ↦ by rw [hpt x hx.1, mem_blackPoints_iff.mp hx.2])
      (fun x hx ↦ by rw [hpt x hx.1, mem_whitePoints_iff.mp hx.2])
      (fun σ ⟨hσ𝒮, hσne⟩ ↦ ?_)
    have hset : {x ∈ (π : Set (ℙ F V)) | x ∈ σ} = (π : Set (ℙ F V)) ∩ σ := by ext x; simp
    rw [hset]
    exact ncard_inter_planes_of_ne hV hπ3 (mem_planes_iff.mp (h𝒮_planes hσ𝒮)) (Ne.symm hσne)
  have hdvd_b : (q + 1) ∣ b_π := by
    have hsq1 : q ^ 2 - 1 = (q - 1) * (q + 1) := by
      zify [(by nlinarith : 1 ≤ q ^ 2), (by omega : 1 ≤ q)]
      ring
    have hdvd_w : (q + 1) ∣ w_π * (q ^ 2 - 1) := by
      rw [hsq1, ← mul_assoc]
      exact dvd_mul_left (q + 1) _
    have hdvd_rhs : (q + 1) ∣ (𝒮.ncard - 1) * (q + 1) := dvd_mul_left (q + 1) _
    have hdvd_prod : (q + 1) ∣ b_π * (q ^ 2 - q - 1) :=
      (Nat.dvd_add_iff_left hdvd_w).mpr (heq_inc ▸ hdvd_rhs)
    rw [mul_comm] at hdvd_prod
    exact (coprime_add_one_sq_sub_sub_one hq).dvd_of_dvd_mul_left hdvd_prod
  obtain ⟨r_π, hb_eq⟩ := hdvd_b
  have hr_le : r_π ≤ q := by
    have : (q + 1) * r_π < (q + 1) * (q + 1) := by nlinarith
    exact Nat.lt_succ_iff.mp (lt_of_mul_lt_mul_left' this)
  have h𝒮_pos : 1 ≤ 𝒮.ncard := (Set.ncard_pos (Set.toFinite 𝒮)).mpr ⟨π, hπ⟩
  have h𝒮_eq : 𝒮.ncard + q * r_π = q ^ 3 := by
    have heqZ := congrArg (Nat.cast (R := ℤ)) heq_inc
    push_cast [cast_sq_sub_self_sub_one hq, cast_sq_sub_one hq, Nat.cast_sub h𝒮_pos] at heqZ
    have hbwZ := congrArg (Nat.cast (R := ℤ)) hbw
    push_cast at hbwZ
    have hbZ := congrArg (Nat.cast (R := ℤ)) hb_eq
    push_cast at hbZ
    zify
    have hpoly : ((q : ℤ) + 1) * (𝒮.ncard + q * r_π - q ^ 3) = 0 := by
      linear_combination -heqZ + ((q : ℤ) ^ 2 - 1) * hbwZ - (q : ℤ) * hbZ
    rcases mul_eq_zero.mp hpoly with hq1 | h0
    · omega
    · linarith
  have hr_eq : planeBlackMultiplicity 𝒮 = r_π := by
    rw [planeBlackMultiplicity_def]
    change (q ^ 3 - 𝒮.ncard) / q = r_π
    have hsub : q ^ 3 - 𝒮.ncard = q * r_π := by omega
    rw [hsub, Nat.mul_div_cancel_left _ (by omega : 0 < q)]
  exact ⟨hr_eq ▸ hr_le, hr_eq ▸ hb_eq, hr_eq.symm ▸ h𝒮_eq⟩

/-- Every plane `π ∈ 𝒮` contains `(q + 1) * planeBlackMultiplicity 𝒮` black points. -/
theorem ncard_inter_blackPoints_of_mem (hV : Module.finrank F V = 4)
    {𝒮 : Set (Projectivization.Subspace F V)} (h𝒮_planes : 𝒮 ⊆ planes F V)
    (hP1 : PointPlaneProperty 𝒮) {π : Projectivization.Subspace F V} (hπ : π ∈ 𝒮) :
    ((π : Set (ℙ F V)) ∩ blackPoints 𝒮).ncard =
      (Nat.card F + 1) * planeBlackMultiplicity 𝒮 :=
  (plane_black_multiplicity_spec hV h𝒮_planes hP1 hπ).2.1

/-- Every plane of `𝒮` contains the same fixed number of black points. -/
theorem exists_fixed_ncard_blackPoints_in_plane (hV : Module.finrank F V = 4)
    {𝒮 : Set (Projectivization.Subspace F V)} (h𝒮_planes : 𝒮 ⊆ planes F V)
    (hP1 : PointPlaneProperty 𝒮) :
    ∃ k : ℕ, ∀ π ∈ 𝒮, ((π : Set (ℙ F V)) ∩ blackPoints 𝒮).ncard = k :=
  ⟨(Nat.card F + 1) * planeBlackMultiplicity 𝒮,
    fun _ hπ ↦ ncard_inter_blackPoints_of_mem hV h𝒮_planes hP1 hπ⟩

/-- For a nonempty plane family `𝒮` satisfying `(P1)`, the multiplicity parameter `r` satisfies
`r ≤ q`. -/
theorem planeBlackMultiplicity_le (hV : Module.finrank F V = 4)
    {𝒮 : Set (Projectivization.Subspace F V)} (h𝒮_planes : 𝒮 ⊆ planes F V)
    (h𝒮_ne : 𝒮.Nonempty) (hP1 : PointPlaneProperty 𝒮) :
    planeBlackMultiplicity 𝒮 ≤ Nat.card F := by
  obtain ⟨π, hπ⟩ := h𝒮_ne
  exact (plane_black_multiplicity_spec hV h𝒮_planes hP1 hπ).1

/-- Identity `|𝒮| + q * r = q^3` relating `|𝒮|` and `r = planeBlackMultiplicity 𝒮`. -/
theorem ncard_add_mul_planeBlackMultiplicity (hV : Module.finrank F V = 4)
    {𝒮 : Set (Projectivization.Subspace F V)} (h𝒮_planes : 𝒮 ⊆ planes F V)
    (h𝒮_ne : 𝒮.Nonempty) (hP1 : PointPlaneProperty 𝒮) :
    𝒮.ncard + Nat.card F * planeBlackMultiplicity 𝒮 = Nat.card F ^ 3 := by
  obtain ⟨π, hπ⟩ := h𝒮_ne
  exact (plane_black_multiplicity_spec hV h𝒮_planes hP1 hπ).2.2

/-- Size formula `q^3 - q * r = |𝒮|` for a nonempty plane family `𝒮` satisfying `(P1)`. -/
theorem cube_sub_mul_planeBlackMultiplicity (hV : Module.finrank F V = 4)
    {𝒮 : Set (Projectivization.Subspace F V)} (h𝒮_planes : 𝒮 ⊆ planes F V)
    (h𝒮_ne : 𝒮.Nonempty) (hP1 : PointPlaneProperty 𝒮) :
    Nat.card F ^ 3 - Nat.card F * planeBlackMultiplicity 𝒮 = 𝒮.ncard := by
  have h := ncard_add_mul_planeBlackMultiplicity hV h𝒮_planes h𝒮_ne hP1
  omega

private theorem ncard_planesThroughPoint_tangentPlanes_eq_sub (hV : Module.finrank F V = 4)
    {𝒮 : Set (Projectivization.Subspace F V)} (h𝒮_planes : 𝒮 ⊆ planes F V) (x : ℙ F V) :
    (planesThroughPoint (tangentPlanes 𝒮) x).ncard =
      (Nat.card F ^ 2 + Nat.card F + 1) - (planesThroughPoint 𝒮 x).ncard := by
  have ⟨_, _⟩ := finite_ambient_and_subspace hV
  have hset : planesThroughPoint (tangentPlanes 𝒮) x =
      {σ ∈ planes F V | x ∈ σ} \ planesThroughPoint 𝒮 x := by
    ext σ
    simp only [mem_planesThroughPoint_iff, mem_tangentPlanes_iff, Set.mem_sdiff,
      Set.mem_ofPred_eq, mem_planes_iff]
    tauto
  have hsub : planesThroughPoint 𝒮 x ⊆ {σ ∈ planes F V | x ∈ σ} := by
    intro σ hσ
    rcases mem_planesThroughPoint_iff.mp hσ with ⟨hσ𝒮, hxσ⟩
    exact ⟨h𝒮_planes hσ𝒮, hxσ⟩
  rw [hset, Set.ncard_sdiff hsub (Set.toFinite _), ncard_all_planes_through_point hV x]

/-- Every black point `x ∈ blackPoints 𝒮` lies on `2 * q + 1` tangent planes. -/
theorem ncard_planesThroughPoint_tangentPlanes_of_black (hV : Module.finrank F V = 4)
    {𝒮 : Set (Projectivization.Subspace F V)} (h𝒮_planes : 𝒮 ⊆ planes F V)
    {x : ℙ F V} (hx : x ∈ blackPoints 𝒮) :
    (planesThroughPoint (tangentPlanes 𝒮) x).ncard = 2 * Nat.card F + 1 := by
  rw [ncard_planesThroughPoint_tangentPlanes_eq_sub hV h𝒮_planes x, mem_blackPoints_iff.mp hx]
  have hq : 2 ≤ Nat.card F := two_le_card_field
  have : Nat.card F ≤ Nat.card F ^ 2 := by nlinarith
  omega

/-- Every white point `x ∈ whitePoints 𝒮` lies on `q + 1` tangent planes. -/
theorem ncard_planesThroughPoint_tangentPlanes_of_white (hV : Module.finrank F V = 4)
    {𝒮 : Set (Projectivization.Subspace F V)} (h𝒮_planes : 𝒮 ⊆ planes F V)
    {x : ℙ F V} (hx : x ∈ whitePoints 𝒮) :
    (planesThroughPoint (tangentPlanes 𝒮) x).ncard = Nat.card F + 1 := by
  rw [ncard_planesThroughPoint_tangentPlanes_eq_sub hV h𝒮_planes x, mem_whitePoints_iff.mp hx]
  omega

/-- Any plane `π` of $\mathrm{PG}(3, q)$ not belonging to `𝒮` (`π ∈ tangentPlanes 𝒮`) contains
`q + (q + 1) * r` black points. -/
theorem ncard_inter_blackPoints_of_mem_tangentPlanes (hV : Module.finrank F V = 4)
    {𝒮 : Set (Projectivization.Subspace F V)} (h𝒮_planes : 𝒮 ⊆ planes F V)
    (h𝒮_ne : 𝒮.Nonempty) (hP1 : PointPlaneProperty 𝒮)
    {π : Projectivization.Subspace F V} (hπ : π ∈ tangentPlanes 𝒮) :
    ((π : Set (ℙ F V)) ∩ blackPoints 𝒮).ncard =
      Nat.card F + (Nat.card F + 1) * planeBlackMultiplicity 𝒮 := by
  have ⟨_, _⟩ := finite_ambient_and_subspace hV
  have hπ3 : Module.finrank F π.submodule = 3 := (mem_tangentPlanes_iff.mp hπ).1
  obtain ⟨hdisj, hunion, hbw⟩ := plane_black_white_partition hV hP1 hπ3
  have heq5 := ncard_add_mul_planeBlackMultiplicity hV h𝒮_planes h𝒮_ne hP1
  have hplanes := ncard_planes hV
  set q := Nat.card F
  set r := planeBlackMultiplicity 𝒮
  have hq : 2 ≤ q := two_le_card_field
  set b_π := ((π : Set (ℙ F V)) ∩ blackPoints 𝒮).ncard
  set w_π := ((π : Set (ℙ F V)) ∩ whitePoints 𝒮).ncard
  have hpt : ∀ x ∈ (π : Set (ℙ F V)),
      {σ ∈ tangentPlanes 𝒮 \ {π} | x ∈ σ}.ncard =
        (planesThroughPoint (tangentPlanes 𝒮) x).ncard - 1 := by
    intro x hxπ
    have hset : {σ ∈ tangentPlanes 𝒮 \ {π} | x ∈ σ} =
        planesThroughPoint (tangentPlanes 𝒮) x \ {π} := by
      ext σ
      simp only [Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_singleton_iff,
        mem_planesThroughPoint_iff]
      tauto
    rw [hset, Set.ncard_sdiff_singleton_of_mem (mem_planesThroughPoint_iff.mpr ⟨hπ, hxπ⟩)]
  have htan_card : (tangentPlanes 𝒮).ncard = q ^ 2 + q + 1 + q * r := by
    rw [tangentPlanes_eq_sdiff, Set.ncard_sdiff h𝒮_planes (Set.toFinite _), hplanes]
    omega
  have hdc : b_π * (2 * q) + w_π * q = (q ^ 2 + q + q * r) * (q + 1) := by
    have hcard_diff : (tangentPlanes 𝒮 \ {π}).ncard = q ^ 2 + q + q * r := by
      rw [Set.ncard_sdiff_singleton_of_mem hπ, htan_card]
      omega
    rw [← hcard_diff]
    refine double_count_partition_const (tangentPlanes 𝒮 \ {π}) (fun x σ ↦ x ∈ σ) hdisj hunion
      (fun x hx ↦ ?_) (fun x hx ↦ ?_) (fun σ ⟨hσT, hσne⟩ ↦ ?_)
    · rw [hpt x hx.1, ncard_planesThroughPoint_tangentPlanes_of_black hV h𝒮_planes hx.2]
      omega
    · rw [hpt x hx.1, ncard_planesThroughPoint_tangentPlanes_of_white hV h𝒮_planes hx.2]
      omega
    · have hset : {x ∈ (π : Set (ℙ F V)) | x ∈ σ} = (π : Set (ℙ F V)) ∩ σ := by ext x; simp
      rw [hset]
      exact ncard_inter_planes_of_ne hV hπ3 (mem_tangentPlanes_iff.mp hσT).1 (Ne.symm hσne)
  have heq_q : q * (2 * b_π + w_π) = q * ((q + 1 + r) * (q + 1)) := by
    have h1 : b_π * (2 * q) + w_π * q = q * (2 * b_π + w_π) := by ring
    have h2 : (q ^ 2 + q + q * r) * (q + 1) = q * ((q + 1 + r) * (q + 1)) := by ring
    linarith
  have heq_lin : 2 * b_π + w_π = (q + 1 + r) * (q + 1) :=
    Nat.eq_of_mul_eq_mul_left (by omega : 0 < q) heq_q
  nlinarith

private theorem ncard_blackPoints_eq_add_mul_planeBlackMultiplicity
    (hV : Module.finrank F V = 4) {𝒮 : Set (Projectivization.Subspace F V)}
    (h𝒮_planes : 𝒮 ⊆ planes F V) (h𝒮_ne : 𝒮.Nonempty) (hP1 : PointPlaneProperty 𝒮) :
    (blackPoints 𝒮).ncard =
      Nat.card F + planeBlackMultiplicity 𝒮 * (Nat.card F ^ 2 + Nat.card F + 1) := by
  have heq1 := ncard_blackPoints_add_whitePoints hV hP1
  have heq2 := ncard_blackPoints_mul_add_whitePoints_mul hV h𝒮_planes hP1
  have heq5 := ncard_add_mul_planeBlackMultiplicity hV h𝒮_planes h𝒮_ne hP1
  set q := Nat.card F
  set r := planeBlackMultiplicity 𝒮
  have hq : 2 ≤ q := two_le_card_field
  have heq1Z := congrArg (Nat.cast (R := ℤ)) heq1
  push_cast at heq1Z
  have heq2Z := congrArg (Nat.cast (R := ℤ)) heq2
  push_cast [cast_sq_sub_self hq] at heq2Z
  have heq5Z := congrArg (Nat.cast (R := ℤ)) heq5
  push_cast at heq5Z
  zify
  have hpoly : (q : ℤ) * ((blackPoints 𝒮).ncard - (q + r * (q ^ 2 + q + 1))) = 0 := by
    linear_combination (q : ℤ) ^ 2 * heq1Z - heq2Z - ((q : ℤ) ^ 2 + q + 1) * heq5Z
  rcases mul_eq_zero.mp hpoly with hq0 | hb0
  · omega
  · linarith

/-- The plane-blackness multiplicity `r = planeBlackMultiplicity 𝒮` satisfies
`1 ≤ r ≤ q - 1`. -/
theorem one_le_planeBlackMultiplicity_and_le_pred (hV : Module.finrank F V = 4)
    {𝒮 : Set (Projectivization.Subspace F V)} (h𝒮_planes : 𝒮 ⊆ planes F V)
    (h𝒮_ne : 𝒮.Nonempty) (hP1 : PointPlaneProperty 𝒮) :
    1 ≤ planeBlackMultiplicity 𝒮 ∧ planeBlackMultiplicity 𝒮 ≤ Nat.card F - 1 := by
  have ⟨_, _⟩ := finite_ambient_and_subspace hV
  have hr_le := planeBlackMultiplicity_le hV h𝒮_planes h𝒮_ne hP1
  have heq5 := ncard_add_mul_planeBlackMultiplicity hV h𝒮_planes h𝒮_ne hP1
  have heq3 := ncard_incident_triples_eq hV h𝒮_planes hP1
  have hb_formula := ncard_blackPoints_eq_add_mul_planeBlackMultiplicity hV h𝒮_planes h𝒮_ne hP1
  have hplanes := ncard_planes hV
  set q := Nat.card F
  set r := planeBlackMultiplicity 𝒮
  have hq : 2 ≤ q := two_le_card_field
  refine ⟨?_, ?_⟩
  · by_contra! hr0
    have hr_zero : r = 0 := by omega
    have hb_eq : (blackPoints 𝒮).ncard = q := by
      rw [hr_zero] at hb_formula
      omega
    have hsq1 : q ^ 2 - 1 = (q - 1) * (q + 1) := by
      zify [(by nlinarith : 1 ≤ q ^ 2), (by omega : 1 ≤ q)]; ring
    have hmul_q : q * (q ^ 2 - q) = (q - 1) * q ^ 2 := by
      have hqq : q ^ 2 - q = q * (q - 1) := by
        zify [(by nlinarith : q ≤ q ^ 2), (by omega : 1 ≤ q)]; ring
      rw [hqq]; ring
    have hdvd_prod : (q + 1) ∣ (q - 1) * (q ^ 2 * (q ^ 2 - q - 1)) := by
      have hdvd_w : (q + 1) ∣ (whitePoints 𝒮).ncard * q ^ 2 * (q ^ 2 - 1) := by
        rw [hsq1, ← mul_assoc]; exact dvd_mul_left (q + 1) _
      have hdvd_rhs : (q + 1) ∣ 𝒮.ncard * (𝒮.ncard - 1) * (q + 1) := dvd_mul_left (q + 1) _
      have hsum : (q - 1) * (q ^ 2 * (q ^ 2 - q - 1)) +
          (whitePoints 𝒮).ncard * q ^ 2 * (q ^ 2 - 1) =
          𝒮.ncard * (𝒮.ncard - 1) * (q + 1) := by
        rw [hb_eq, hmul_q, mul_assoc] at heq3
        exact heq3
      exact (Nat.dvd_add_iff_left hdvd_w).mpr (hsum ▸ hdvd_rhs)
    have hcop_q : Nat.Coprime (q + 1) q := by simp
    have hcop : Nat.Coprime (q + 1) (q ^ 2 * (q ^ 2 - q - 1)) :=
      (hcop_q.pow_right 2).mul_right (coprime_add_one_sq_sub_sub_one hq)
    rw [mul_comm] at hdvd_prod
    have hdvd_qm1 : (q + 1) ∣ (q - 1) := hcop.dvd_of_dvd_mul_left hdvd_prod
    have hle : q + 1 ≤ q - 1 := Nat.le_of_dvd (by omega) hdvd_qm1
    omega
  · by_contra! hrq
    have hr_eq_q : r = q := by omega
    have htan_pos : 0 < (tangentPlanes 𝒮).ncard := by
      rw [tangentPlanes_eq_sdiff, Set.ncard_sdiff h𝒮_planes (Set.toFinite _), hplanes]
      omega
    obtain ⟨π, hπ⟩ := (Set.ncard_pos (Set.toFinite _)).mp htan_pos
    have hbπ := ncard_inter_blackPoints_of_mem_tangentPlanes hV h𝒮_planes h𝒮_ne hP1 hπ
    change ((π : Set (ℙ F V)) ∩ blackPoints 𝒮).ncard = q + (q + 1) * r at hbπ
    rw [hr_eq_q] at hbπ
    have hle_plane : ((π : Set (ℙ F V)) ∩ blackPoints 𝒮).ncard ≤
        (π : Set (ℙ F V)).ncard :=
      Set.ncard_le_ncard Set.inter_subset_left (Set.toFinite _)
    have hcard_π := ncard_plane_points hV (mem_tangentPlanes_iff.mp hπ).1
    change (π : Set (ℙ F V)).ncard = q ^ 2 + q + 1 at hcard_π
    rw [hcard_π, hbπ] at hle_plane
    nlinarith

end PlaneMultiplicity

/-! ### 5. Exact evaluation of `r`, `|𝒮|`, `|B|`, and tangent-plane / line incidences -/

section SizeAndTangentPlanes

variable {F V : Type*} [Field F] [Finite F] [AddCommGroup V] [Module F V]

/-- For every nonempty plane family `𝒮` in $\mathrm{PG}(3, q)$ satisfying `(P1)`, the
plane-blackness multiplicity `r = planeBlackMultiplicity 𝒮` equals `1`. -/
theorem planeBlackMultiplicity_eq_one (hV : Module.finrank F V = 4)
    {𝒮 : Set (Projectivization.Subspace F V)} (h𝒮_planes : 𝒮 ⊆ planes F V)
    (h𝒮_ne : 𝒮.Nonempty) (hP1 : PointPlaneProperty 𝒮) :
    planeBlackMultiplicity 𝒮 = 1 := by
  have ⟨_, _⟩ := finite_ambient_and_subspace hV
  obtain ⟨hr1, hr_ub⟩ := one_le_planeBlackMultiplicity_and_le_pred hV h𝒮_planes h𝒮_ne hP1
  have hb_eq := ncard_blackPoints_eq_add_mul_planeBlackMultiplicity hV h𝒮_planes h𝒮_ne hP1
  have heq1 := ncard_blackPoints_add_whitePoints hV hP1
  have heq3 := ncard_incident_triples_eq hV h𝒮_planes hP1
  have heq5 := ncard_add_mul_planeBlackMultiplicity hV h𝒮_planes h𝒮_ne hP1
  set q := Nat.card F
  set r := planeBlackMultiplicity 𝒮
  have hq : 2 ≤ q := two_le_card_field
  have hb_mod : (blackPoints 𝒮).ncard = r * q * (q + 1) + (q + r) := by
    rw [hb_eq]; ring
  rcases Nat.even_or_odd q with heven | hodd
  · have hdvd : (q + 1) ∣ (blackPoints 𝒮).ncard :=
      card_add_one_dvd_ncard_blackPoints_of_even hV h𝒮_planes hP1 heven
    rw [hb_mod] at hdvd
    have hdvd_qr : (q + 1) ∣ (q + r) :=
      (Nat.dvd_add_right (dvd_mul_left (q + 1) (r * q))).mp hdvd
    obtain ⟨c, hc⟩ := hdvd_qr
    have hc1 : c = 1 := by
      have hlo : (q + 1) * 1 ≤ (q + 1) * c := by omega
      have hhi : (q + 1) * c < (q + 1) * 2 := by omega
      have := lt_of_mul_lt_mul_left' hhi
      have := le_of_mul_le_mul_left hlo (by omega : 0 < q + 1)
      omega
    rw [hc1, mul_one] at hc
    omega
  · have hdvd : ((q + 1) / 2) ∣ (blackPoints 𝒮).ncard :=
      card_add_one_div_two_dvd_ncard_blackPoints_of_odd hV h𝒮_planes hP1 hodd
    obtain ⟨k, hk⟩ := hodd
    set m := (q + 1) / 2
    have hm_eq : m = k + 1 := by omega
    have hbm : (blackPoints 𝒮).ncard = m * (2 * r * q + 2) + (r - 1) := by
      have hqp1 : q + 1 = 2 * m := by omega
      have hq_m : q + r = 2 * m + (r - 1) := by omega
      rw [hb_mod, hqp1, hq_m]
      ring
    rw [hbm] at hdvd
    have hdvd_rm1 : m ∣ (r - 1) :=
      (Nat.dvd_add_right (dvd_mul_right m (2 * r * q + 2))).mp hdvd
    by_contra hr_ne
    have hrm1_pos : 0 < r - 1 := by omega
    have hm_le : m ≤ r - 1 := Nat.le_of_dvd hrm1_pos hdvd_rm1
    have hq5 : 5 ≤ q := by omega
    have h𝒮_pos : 1 ≤ 𝒮.ncard := by
      obtain ⟨π, hπ⟩ := h𝒮_ne
      exact (Set.ncard_pos (Set.toFinite 𝒮)).mpr ⟨π, hπ⟩
    have heq3Z := congrArg (Nat.cast (R := ℤ)) heq3
    push_cast [cast_sq_sub_self hq, cast_sq_sub_self_sub_one hq, cast_sq_sub_one hq,
      Nat.cast_sub h𝒮_pos] at heq3Z
    have heq1Z := congrArg (Nat.cast (R := ℤ)) heq1
    push_cast at heq1Z
    have hbZ := congrArg (Nat.cast (R := ℤ)) hb_eq
    push_cast at hbZ
    have heq5Z := congrArg (Nat.cast (R := ℤ)) heq5
    push_cast at heq5Z
    have hw_sub : ((whitePoints 𝒮).ncard : ℤ) =
        (q : ℤ) ^ 3 + q ^ 2 + q + 1 - (blackPoints 𝒮).ncard := by linarith
    have hs_sub : (𝒮.ncard : ℤ) = (q : ℤ) ^ 3 - q * r := by linarith
    rw [hw_sub, hbZ, hs_sub] at heq3Z
    have hfactor : (q : ℤ) ^ 2 * ((r : ℤ) - 1) * ((q : ℤ) ^ 2 - q - r * (q + 1)) = 0 := by
      linear_combination heq3Z
    rcases mul_eq_zero.mp hfactor with hqr | hrem
    · rcases mul_eq_zero.mp hqr with hq0 | hr_one
      · have : (0 : ℤ) < (q : ℤ) ^ 2 := by positivity
        linarith
      · omega
    · have hdvd2 : ((q : ℤ) + 1) ∣ 2 :=
        ⟨(r : ℤ) + 2 - q, by linear_combination hrem⟩
      have hle2 : (q : ℤ) + 1 ≤ 2 := Int.le_of_dvd (by omega) hdvd2
      omega

/-- The family `𝒮` has cardinality `|𝒮| = q^3 - q`. -/
theorem ncard_planes_eq_cube_sub_card (hV : Module.finrank F V = 4)
    {𝒮 : Set (Projectivization.Subspace F V)} (h𝒮_planes : 𝒮 ⊆ planes F V)
    (h𝒮_ne : 𝒮.Nonempty) (hP1 : PointPlaneProperty 𝒮) :
    𝒮.ncard = Nat.card F ^ 3 - Nat.card F := by
  have h5 := cube_sub_mul_planeBlackMultiplicity hV h𝒮_planes h𝒮_ne hP1
  rw [planeBlackMultiplicity_eq_one hV h𝒮_planes h𝒮_ne hP1, mul_one] at h5
  exact h5.symm

/-- The set of black points has cardinality `|B| = (q + 1)^2`. -/
theorem ncard_blackPoints_eq_sq (hV : Module.finrank F V = 4)
    {𝒮 : Set (Projectivization.Subspace F V)} (h𝒮_planes : 𝒮 ⊆ planes F V)
    (h𝒮_ne : 𝒮.Nonempty) (hP1 : PointPlaneProperty 𝒮) :
    (blackPoints 𝒮).ncard = (Nat.card F + 1) ^ 2 := by
  have hb := ncard_blackPoints_eq_add_mul_planeBlackMultiplicity hV h𝒮_planes h𝒮_ne hP1
  rw [planeBlackMultiplicity_eq_one hV h𝒮_planes h𝒮_ne hP1, one_mul] at hb
  rw [hb]
  ring

/-- Every plane `π ∈ 𝒮` contains `q + 1` black points. -/
theorem ncard_inter_blackPoints_eq_card_add_one (hV : Module.finrank F V = 4)
    {𝒮 : Set (Projectivization.Subspace F V)} (h𝒮_planes : 𝒮 ⊆ planes F V)
    (hP1 : PointPlaneProperty 𝒮) {π : Projectivization.Subspace F V} (hπ : π ∈ 𝒮) :
    ((π : Set (ℙ F V)) ∩ blackPoints 𝒮).ncard = Nat.card F + 1 := by
  rw [ncard_inter_blackPoints_of_mem hV h𝒮_planes hP1 hπ,
    planeBlackMultiplicity_eq_one hV h𝒮_planes ⟨π, hπ⟩ hP1, mul_one]

/-- Combined evaluation of `r = 1`, `|B| = (q + 1)^2`, `|𝒮| = q^3 - q`, and `|π ∩ B| = q + 1`
for every `π ∈ 𝒮`. -/
theorem size_sigma_and_blackPoints (hV : Module.finrank F V = 4)
    {𝒮 : Set (Projectivization.Subspace F V)} (h𝒮_planes : 𝒮 ⊆ planes F V)
    (h𝒮_ne : 𝒮.Nonempty) (hP1 : PointPlaneProperty 𝒮) :
    planeBlackMultiplicity 𝒮 = 1 ∧
      (blackPoints 𝒮).ncard = (Nat.card F + 1) ^ 2 ∧
      𝒮.ncard = Nat.card F ^ 3 - Nat.card F ∧
      ∀ π ∈ 𝒮, ((π : Set (ℙ F V)) ∩ blackPoints 𝒮).ncard = Nat.card F + 1 :=
  ⟨planeBlackMultiplicity_eq_one hV h𝒮_planes h𝒮_ne hP1,
    ncard_blackPoints_eq_sq hV h𝒮_planes h𝒮_ne hP1,
    ncard_planes_eq_cube_sub_card hV h𝒮_planes h𝒮_ne hP1,
    fun _ hπ ↦ ncard_inter_blackPoints_eq_card_add_one hV h𝒮_planes hP1 hπ⟩

/-- There are `(q + 1)^2` tangent planes (planes of $\mathrm{PG}(3, q)$ not belonging to `𝒮`). -/
theorem ncard_tangentPlanes_eq_sq (hV : Module.finrank F V = 4)
    {𝒮 : Set (Projectivization.Subspace F V)} (h𝒮_planes : 𝒮 ⊆ planes F V)
    (h𝒮_ne : 𝒮.Nonempty) (hP1 : PointPlaneProperty 𝒮) :
    (tangentPlanes 𝒮).ncard = (Nat.card F + 1) ^ 2 := by
  have ⟨_, _⟩ := finite_ambient_and_subspace hV
  rw [tangentPlanes_eq_sdiff, Set.ncard_sdiff h𝒮_planes (Set.toFinite _), ncard_planes hV,
    ncard_planes_eq_cube_sub_card hV h𝒮_planes h𝒮_ne hP1]
  set q := Nat.card F
  have h1 : q ≤ q ^ 3 := Nat.le_self_pow (by omega) q
  have h2 : q ^ 3 - q ≤ q ^ 3 + q ^ 2 + q + 1 := by omega
  zify [h1, h2]
  ring

/-- Every tangent plane `π ∈ tangentPlanes 𝒮` contains `2 * q + 1` black points. -/
theorem ncard_inter_blackPoints_tangentPlane (hV : Module.finrank F V = 4)
    {𝒮 : Set (Projectivization.Subspace F V)} (h𝒮_planes : 𝒮 ⊆ planes F V)
    (h𝒮_ne : 𝒮.Nonempty) (hP1 : PointPlaneProperty 𝒮)
    {π : Projectivization.Subspace F V} (hπ : π ∈ tangentPlanes 𝒮) :
    ((π : Set (ℙ F V)) ∩ blackPoints 𝒮).ncard = 2 * Nat.card F + 1 := by
  rw [ncard_inter_blackPoints_of_mem_tangentPlanes hV h𝒮_planes h𝒮_ne hP1 hπ,
    planeBlackMultiplicity_eq_one hV h𝒮_planes h𝒮_ne hP1, mul_one]
  ring

/-- For any line `l` in $\mathrm{PG}(3, q)$, the number of tangent planes containing `l` equals
the number of black points contained in `l`. -/
theorem ncard_tangentPlanes_through_line_eq_ncard_blackPoints (hV : Module.finrank F V = 4)
    {𝒮 : Set (Projectivization.Subspace F V)} (h𝒮_planes : 𝒮 ⊆ planes F V)
    (h𝒮_ne : 𝒮.Nonempty) (hP1 : PointPlaneProperty 𝒮)
    {l : Projectivization.Subspace F V} (hl : Module.finrank F l.submodule = 2) :
    (planesThroughLine (tangentPlanes 𝒮) l).ncard =
      ((l : Set (ℙ F V)) ∩ blackPoints 𝒮).ncard := by
  have ⟨_, _⟩ := finite_ambient_and_subspace hV
  have htan_sq := ncard_tangentPlanes_eq_sq hV h𝒮_planes h𝒮_ne hP1
  have hline_pts := ncard_line_points hV hl
  set q := Nat.card F
  have hq : 2 ≤ q := two_le_card_field
  set s := ((l : Set (ℙ F V)) ∩ blackPoints 𝒮).ncard
  set t := (planesThroughLine (tangentPlanes 𝒮) l).ncard
  have hdisj_l : Disjoint ((l : Set (ℙ F V)) ∩ blackPoints 𝒮)
      ((l : Set (ℙ F V)) ∩ whitePoints 𝒮) :=
    disjoint_blackPoints_whitePoints.mono Set.inter_subset_right Set.inter_subset_right
  have hunion_l : ((l : Set (ℙ F V)) ∩ blackPoints 𝒮) ∪
      ((l : Set (ℙ F V)) ∩ whitePoints 𝒮) = (l : Set (ℙ F V)) := by
    rw [← Set.inter_union_distrib_left, blackPoints_union_whitePoints hP1, Set.inter_univ]
  have hcard_l : s + ((l : Set (ℙ F V)) ∩ whitePoints 𝒮).ncard = q + 1 := by
    rw [← Set.ncard_union_eq hdisj_l (Set.toFinite _) (Set.toFinite _), hunion_l, hline_pts]
  let T₂ : Set (Projectivization.Subspace F V) := {π ∈ tangentPlanes 𝒮 | ¬ l ≤ π}
  have hdisj_T : Disjoint (planesThroughLine (tangentPlanes 𝒮) l) T₂ := by
    rw [Set.disjoint_left]
    intro π h1 h2
    exact h2.2 (mem_planesThroughLine_iff.mp h1).2
  have hunion_T : planesThroughLine (tangentPlanes 𝒮) l ∪ T₂ = tangentPlanes 𝒮 := by
    ext π
    simp only [Set.mem_union, mem_planesThroughLine_iff, T₂, Set.mem_ofPred_eq]
    by_cases hle : l ≤ π <;> simp [hle]
  have hcard_T : t + T₂.ncard = (q + 1) ^ 2 := by
    rw [← Set.ncard_union_eq hdisj_T (Set.toFinite _) (Set.toFinite _), hunion_T, htan_sq]
  have hdc : s * (2 * q + 1) + ((l : Set (ℙ F V)) ∩ whitePoints 𝒮).ncard * (q + 1) =
      t * (q + 1) + T₂.ncard * 1 := by
    refine double_count_partition_both (fun x π ↦ x ∈ π) hdisj_l hunion_l hdisj_T hunion_T
      (fun x hx ↦ ?_) (fun x hx ↦ ?_) (fun π hπ ↦ ?_) (fun π hπ ↦ ?_)
    · rw [← planesThroughPoint_def]
      exact ncard_planesThroughPoint_tangentPlanes_of_black hV h𝒮_planes hx.2
    · rw [← planesThroughPoint_def]
      exact ncard_planesThroughPoint_tangentPlanes_of_white hV h𝒮_planes hx.2
    · rcases mem_planesThroughLine_iff.mp hπ with ⟨_, hlπ⟩
      have hset : {x ∈ (l : Set (ℙ F V)) | x ∈ π} = (l : Set (ℙ F V)) := by
        ext x
        simp only [Set.mem_ofPred_eq, SetLike.mem_coe, and_iff_left_iff_imp]
        exact fun hxl ↦ hlπ hxl
      rw [hset, hline_pts]
    · rcases hπ with ⟨hπT, hnot⟩
      have hset : {x ∈ (l : Set (ℙ F V)) | x ∈ π} = (l : Set (ℙ F V)) ∩ π := by ext x; simp
      rw [hset]
      exact ncard_inter_line_plane_of_not_le hV hl (mem_tangentPlanes_iff.mp hπT).1 hnot
  have hsq_eq : t * q + (q + 1) ^ 2 = s * q + (q + 1) ^ 2 := by nlinarith
  exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < q) (by linarith)

/-- For any line `l` in $\mathrm{PG}(3, q)$, the number of tangent planes containing `l` equals
`(q + 1) - (planesThroughLine 𝒮 l).ncard`. -/
theorem ncard_planesThroughLine_tangentPlanes_eq_sub (hV : Module.finrank F V = 4)
    {𝒮 : Set (Projectivization.Subspace F V)} (h𝒮_planes : 𝒮 ⊆ planes F V)
    {l : Projectivization.Subspace F V} (hl : Module.finrank F l.submodule = 2) :
    (planesThroughLine (tangentPlanes 𝒮) l).ncard =
      (Nat.card F + 1) - (planesThroughLine 𝒮 l).ncard := by
  have ⟨_, _⟩ := finite_ambient_and_subspace hV
  have hset : planesThroughLine (tangentPlanes 𝒮) l =
      {π ∈ planes F V | l ≤ π} \ planesThroughLine 𝒮 l := by
    ext π
    simp only [mem_planesThroughLine_iff, mem_tangentPlanes_iff, Set.mem_sdiff,
      Set.mem_ofPred_eq, mem_planes_iff]
    tauto
  have hsub : planesThroughLine 𝒮 l ⊆ {π ∈ planes F V | l ≤ π} := by
    intro π hπ
    rcases mem_planesThroughLine_iff.mp hπ with ⟨hπ𝒮, hlπ⟩
    exact ⟨h𝒮_planes hπ𝒮, hlπ⟩
  rw [hset, Set.ncard_sdiff hsub (Set.toFinite _), ncard_all_planes_through_line hV hl]

/-- Under `(P1)` and `(P2)`, every line `l` of $\mathrm{PG}(3, q)$ meets `blackPoints 𝒮` in `0`,
`1`, `2`, or `q + 1` points. -/
theorem ncard_line_inter_blackPoints_mem (hV : Module.finrank F V = 4)
    {𝒮 : Set (Projectivization.Subspace F V)} (h𝒮_planes : 𝒮 ⊆ planes F V)
    (h𝒮_ne : 𝒮.Nonempty) (hP1 : PointPlaneProperty 𝒮) (hP2 : LinePlaneProperty 𝒮)
    {l : Projectivization.Subspace F V} (hl : Module.finrank F l.submodule = 2) :
    ((l : Set (ℙ F V)) ∩ blackPoints 𝒮).ncard ∈
      ({0, 1, 2, Nat.card F + 1} : Set ℕ) := by
  rw [← ncard_tangentPlanes_through_line_eq_ncard_blackPoints hV h𝒮_planes h𝒮_ne hP1 hl,
    ncard_planesThroughLine_tangentPlanes_eq_sub hV h𝒮_planes hl]
  have hq : 2 ≤ Nat.card F := two_le_card_field
  have hmem := linePlaneProperty_iff.mp hP2 l hl
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem ⊢
  rcases hmem with h | h | h | h <;> rw [h] <;> omega

/-- Every black point is contained in at least one tangent plane. -/
theorem exists_tangentPlane_containing_blackPoint (hV : Module.finrank F V = 4)
    {𝒮 : Set (Projectivization.Subspace F V)} (h𝒮_planes : 𝒮 ⊆ planes F V)
    (h𝒮_ne : 𝒮.Nonempty) (hP1 : PointPlaneProperty 𝒮)
    {x : ℙ F V} (hx : x ∈ blackPoints 𝒮) :
    ∃ π ∈ tangentPlanes 𝒮, x ∈ π := by
  have ⟨_, _⟩ := finite_ambient_and_subspace hV
  have hq : 2 ≤ Nat.card F := two_le_card_field
  have hdiff_pos : 0 < ((Set.univ : Set (ℙ F V)) \ {x}).ncard := by
    rw [Set.ncard_sdiff_singleton_of_mem (Set.mem_univ x), ncard_univ_points hV]
    have : 1 ≤ Nat.card F ^ 3 := Nat.one_le_pow 3 _ (by omega)
    omega
  obtain ⟨y, hy⟩ := (Set.ncard_pos (Set.toFinite _)).mp hdiff_pos
  have hxy : x ≠ y := Ne.symm hy.2
  let l : Projectivization.Subspace F V := joinLine x y
  have hl : Module.finrank F l.submodule = 2 := finrank_submodule_joinLine_eq_two_iff.mpr hxy
  have hxl : x ∈ l := mem_joinLine_left x y
  have hpos_inter : 0 < ((l : Set (ℙ F V)) ∩ blackPoints 𝒮).ncard :=
    (Set.ncard_pos (Set.toFinite _)).mpr ⟨x, hxl, hx⟩
  rw [← ncard_tangentPlanes_through_line_eq_ncard_blackPoints hV h𝒮_planes h𝒮_ne hP1 hl]
    at hpos_inter
  obtain ⟨π, hπ⟩ := (Set.ncard_pos (Set.toFinite _)).mp hpos_inter
  rcases mem_planesThroughLine_iff.mp hπ with ⟨hπT, hlπ⟩
  exact ⟨π, hπT, hlπ hxl⟩

end SizeAndTangentPlanes

end Papers.arxiv_2102_03813
