module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Nan Chen, Quanling Deng, and Samuel N. Stechmann, "Superfloe Parameterization with Physics
Constraints for Uncertainty Quantification of Sea Ice Floes", arXiv:2105.13569 (2021),
https://arxiv.org/abs/2105.13569. Original paper copyright (c) 2021 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical models,
algorithms, identities, and errata analyses formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2105_13569.Defs
public import PaperLib.Geometry.Euclidean.AnnulusTrilateration

/-!
# Pairwise Sea-Ice Floe Contact Geometry, Forces, and Conservation Laws (`arXiv:2105.13569`)

Formalizes pairwise cylindrical floe contact geometry, two-circle overlap chord length, normal
Hookean elasticity, tangential slip velocity, Coulomb friction clamping, contact torque, Newton's
third law, Galilean boost invariance, and tangential energy dissipation from Chen, Deng, and
Stechmann, *Superfloe Parameterization with Physics Constraints for Uncertainty Quantification of
Sea Ice Floes* (`arXiv:2105.13569`).

## Main declarations

* `Papers.arxiv_2105_13569.floeDistance`, `Papers.arxiv_2105_13569.normalOverlap`,
  `Papers.arxiv_2105_13569.IsInContact`, `Papers.arxiv_2105_13569.contactNormal`,
  `Papers.arxiv_2105_13569.contactTangent`, `Papers.arxiv_2105_13569.overlapChordLength`,
  `Papers.arxiv_2105_13569.overlapChordLength_eq_dist_circleInter`: pairwise contact geometry,
  orthonormal frame antisymmetry, and bridge to `EuclideanGeometry.circleInterPos` /
  `EuclideanGeometry.circleInterNeg`.
* `Papers.arxiv_2105_13569.tangentialSlipVel`,
  `Papers.arxiv_2105_13569.normalContactForce`, `Papers.arxiv_2105_13569.coulombCap`,
  `Papers.arxiv_2105_13569.tangentialContactForce`,
  `Papers.arxiv_2105_13569.pairwiseContactForce`,
  `Papers.arxiv_2105_13569.pairwiseContactTorque`,
  `Papers.arxiv_2105_13569.norm_tangentialContactForce_le`,
  `Papers.arxiv_2105_13569.pairwiseContactForce_swap`,
  `Papers.arxiv_2105_13569.pairwiseContactForce_galilean`,
  `Papers.arxiv_2105_13569.pairwiseContactTorque_galilean`,
  `Papers.arxiv_2105_13569.pairwiseContactPower_nonpos`: pairwise forces, Coulomb bound,
  action-reaction symmetry, Galilean boost invariance (Section 2.1, line 229), and dissipation.
* `Papers.arxiv_2105_13569.sampleCollidingState`,
  `Papers.arxiv_2105_13569.sampleColliding_contact_witness`: non-vacuous benchmark collision
  witness on `Papers.arxiv_2105_13569.sampleLargeFloe` and
  `Papers.arxiv_2105_13569.sampleSmallFloe`.
-/

@[expose] public section

namespace Papers.arxiv_2105_13569

open Filter Real
open scoped BigOperators RealInnerProductSpace

/-! ### 1. Pairwise Contact Geometry -/

/-- Euclidean center-to-center distance $d^{lj} = |\mathbf{x}^l - \mathbf{x}^j|$. -/
noncomputable def floeDistance (x₁ x₂ : EuclideanSpace ℝ (Fin 2)) : ℝ := dist x₁ x₂

theorem floeDistance_def (x₁ x₂ : EuclideanSpace ℝ (Fin 2)) :
    floeDistance x₁ x₂ = dist x₁ x₂ := rfl

@[simp, grind =]
theorem floeDistance_self (x : EuclideanSpace ℝ (Fin 2)) : floeDistance x x = 0 := dist_self x

theorem floeDistance_comm (x₁ x₂ : EuclideanSpace ℝ (Fin 2)) :
    floeDistance x₁ x₂ = floeDistance x₂ x₁ := dist_comm x₁ x₂

/-- Normal overlap $\delta_n^{lj} = d^{lj} - (r^l + r^j)$ between two cylindrical floes. -/
noncomputable def normalOverlap (r₁ r₂ : ℝ) (x₁ x₂ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  dist x₁ x₂ - (r₁ + r₂)

theorem normalOverlap_def (r₁ r₂ : ℝ) (x₁ x₂ : EuclideanSpace ℝ (Fin 2)) :
    normalOverlap r₁ r₂ x₁ x₂ = dist x₁ x₂ - (r₁ + r₂) := rfl

theorem normalOverlap_comm (r₁ r₂ : ℝ) (x₁ x₂ : EuclideanSpace ℝ (Fin 2)) :
    normalOverlap r₁ r₂ x₁ x₂ = normalOverlap r₂ r₁ x₂ x₁ := by
  rw [normalOverlap_def, normalOverlap_def, dist_comm, add_comm r₁ r₂]

/-- Two floes at distinct centers `x₁ ≠ x₂` are in contact iff `δ_n < 0`. -/
def IsInContact (r₁ r₂ : ℝ) (x₁ x₂ : EuclideanSpace ℝ (Fin 2)) : Prop :=
  x₁ ≠ x₂ ∧ normalOverlap r₁ r₂ x₁ x₂ < 0

theorem isInContact_def (r₁ r₂ : ℝ) (x₁ x₂ : EuclideanSpace ℝ (Fin 2)) :
    IsInContact r₁ r₂ x₁ x₂ ↔ x₁ ≠ x₂ ∧ normalOverlap r₁ r₂ x₁ x₂ < 0 := Iff.rfl

theorem isInContact_comm {r₁ r₂ : ℝ} {x₁ x₂ : EuclideanSpace ℝ (Fin 2)} :
    IsInContact r₁ r₂ x₁ x₂ ↔ IsInContact r₂ r₁ x₂ x₁ := by
  rw [isInContact_def, isInContact_def, ne_comm, normalOverlap_comm]

/-- Outward unit normal $\mathbf{n}^{lj} = (d^{lj})^{-1}(\mathbf{x}^j - \mathbf{x}^l)$ pointing
from center `x₁` (`l`) toward center `x₂` (`j`) (totalized to `0` at `x₁ = x₂`). -/
noncomputable def contactNormal (x₁ x₂ : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  (dist x₁ x₂)⁻¹ • (x₂ - x₁)

theorem contactNormal_def (x₁ x₂ : EuclideanSpace ℝ (Fin 2)) :
    contactNormal x₁ x₂ = (dist x₁ x₂)⁻¹ • (x₂ - x₁) := rfl

@[simp, grind =]
theorem contactNormal_self (x : EuclideanSpace ℝ (Fin 2)) : contactNormal x x = 0 := by
  simp [contactNormal_def]

theorem contactNormal_swap (x₁ x₂ : EuclideanSpace ℝ (Fin 2)) :
    contactNormal x₂ x₁ = -contactNormal x₁ x₂ := by
  rw [contactNormal_def, contactNormal_def, dist_comm x₂ x₁, ← neg_sub x₂ x₁, smul_neg]

theorem norm_contactNormal {x₁ x₂ : EuclideanSpace ℝ (Fin 2)} (hne : x₁ ≠ x₂) :
    ‖contactNormal x₁ x₂‖ = 1 := by
  have hd : 0 < dist x₁ x₂ := dist_pos.mpr hne
  rw [contactNormal_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hd.le), ← dist_eq_norm,
    dist_comm x₂ x₁, inv_mul_cancel₀ hd.ne']

/-- Unit tangent vector $\mathbf{t}^{lj} = \mathrm{rot90}(\mathbf{n}^{lj})$ orthogonal to
`Papers.arxiv_2105_13569.contactNormal x₁ x₂`. -/
noncomputable def contactTangent (x₁ x₂ : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  EuclideanGeometry.rot90 (contactNormal x₁ x₂)

theorem contactTangent_def (x₁ x₂ : EuclideanSpace ℝ (Fin 2)) :
    contactTangent x₁ x₂ = EuclideanGeometry.rot90 (contactNormal x₁ x₂) := rfl

@[simp, grind =]
theorem contactTangent_self (x : EuclideanSpace ℝ (Fin 2)) : contactTangent x x = 0 := by
  rw [contactTangent_def, contactNormal_self, EuclideanGeometry.rot90_def]
  ext i; fin_cases i <;> simp

theorem contactTangent_swap (x₁ x₂ : EuclideanSpace ℝ (Fin 2)) :
    contactTangent x₂ x₁ = -contactTangent x₁ x₂ := by
  rw [contactTangent_def, contactNormal_swap, show -contactNormal x₁ x₂ = (-1 : ℝ) •
    contactNormal x₁ x₂ by simp, EuclideanGeometry.rot90_smul, neg_one_smul, contactTangent_def]

theorem norm_contactTangent {x₁ x₂ : EuclideanSpace ℝ (Fin 2)} (hne : x₁ ≠ x₂) :
    ‖contactTangent x₁ x₂‖ = 1 := by
  rw [contactTangent_def, EuclideanGeometry.norm_rot90, norm_contactNormal hne]

@[simp]
theorem inner_contactNormal_contactTangent (x₁ x₂ : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ (contactNormal x₁ x₂) (contactTangent x₁ x₂) = 0 :=
  EuclideanGeometry.inner_self_rot90 (contactNormal x₁ x₂)

@[simp]
theorem inner_contactTangent_contactNormal (x₁ x₂ : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ (contactTangent x₁ x₂) (contactNormal x₁ x₂) = 0 :=
  EuclideanGeometry.inner_rot90_self (contactNormal x₁ x₂)

theorem planarCross_contactNormal_contactTangent {x₁ x₂ : EuclideanSpace ℝ (Fin 2)}
    (hne : x₁ ≠ x₂) :
    EuclideanGeometry.planarCross (contactNormal x₁ x₂) (contactTangent x₁ x₂) = 1 := by
  rw [contactTangent_def, EuclideanGeometry.planarCross_self_rot90, norm_contactNormal hne, one_pow]

/-- Exact transverse chord length $c^{lj}$ of two overlapping circular disks of radii `r₁, r₂` at
center separation `d`: $0$ when disjoint ($r_1 + r_2 \le d$), $2 \min(r_1, r_2)$ when nested
($d \le |r_1 - r_2|$), and the circle–circle intersection chord $2 \sqrt{r_1^2 - a^2}$ when
$|r_1 - r_2| < d < r_1 + r_2$. -/
noncomputable def overlapChordLength (r₁ r₂ d : ℝ) : ℝ :=
  if r₁ + r₂ ≤ d then 0
  else if d ≤ |r₁ - r₂| then 2 * min r₁ r₂
  else 2 * Real.sqrt (max 0 (r₁ ^ 2 - ((d ^ 2 + r₁ ^ 2 - r₂ ^ 2) / (2 * d)) ^ 2))

theorem overlapChordLength_def (r₁ r₂ d : ℝ) :
    overlapChordLength r₁ r₂ d =
      if r₁ + r₂ ≤ d then 0
      else if d ≤ |r₁ - r₂| then 2 * min r₁ r₂
      else 2 * Real.sqrt (max 0 (r₁ ^ 2 - ((d ^ 2 + r₁ ^ 2 - r₂ ^ 2) / (2 * d)) ^ 2)) := rfl

theorem overlapChordLength_nonneg {r₁ r₂ d : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) :
    0 ≤ overlapChordLength r₁ r₂ d := by
  rw [overlapChordLength_def]; split_ifs
  · exact le_rfl
  · exact mul_nonneg (by positivity) (le_min hr₁ hr₂)
  · exact mul_nonneg (by positivity) (Real.sqrt_nonneg _)

theorem overlapChordLength_of_le_add {r₁ r₂ d : ℝ} (h : r₁ + r₂ ≤ d) :
    overlapChordLength r₁ r₂ d = 0 := by rw [overlapChordLength_def, ite_eq_left h]

theorem overlapChordLength_comm (r₁ r₂ d : ℝ) :
    overlapChordLength r₂ r₁ d = overlapChordLength r₁ r₂ d := by
  rw [overlapChordLength_def, overlapChordLength_def, add_comm r₂ r₁, abs_sub_comm r₂ r₁,
    min_comm r₂ r₁]
  split_ifs with h1 h2
  · rfl
  · rfl
  · by_cases hd0 : d = 0
    · exact absurd (hd0 ▸ abs_nonneg _) h2
    · congr 2; field_simp [hd0]; ring

/-- Bridge to `EuclideanGeometry.circleInterPos` and `EuclideanGeometry.circleInterNeg`: when two
overlapping circles have centers `x₁ ≠ x₂` at distance `|r₁ - r₂| < dist x₁ x₂ < r₁ + r₂`,
`Papers.arxiv_2105_13569.overlapChordLength` equals the Euclidean distance between their two
intersection points. -/
theorem overlapChordLength_eq_dist_circleInter {r₁ r₂ : ℝ} {x₁ x₂ : EuclideanSpace ℝ (Fin 2)}
    (hne : x₁ ≠ x₂) (hlo : |r₁ - r₂| < dist x₁ x₂) (hhi : dist x₁ x₂ < r₁ + r₂) :
    overlapChordLength r₁ r₂ (dist x₁ x₂) =
      dist (EuclideanGeometry.circleInterPos x₁ x₂ r₁ r₂)
        (EuclideanGeometry.circleInterNeg x₁ x₂ r₁ r₂) := by
  rw [overlapChordLength_def, ite_eq_right (not_le.mpr hhi), ite_eq_right (not_le.mpr hlo),
    EuclideanGeometry.circleInterPos_def, EuclideanGeometry.circleInterNeg_def]
  set d := dist x₁ x₂; set u := d⁻¹ • (x₂ - x₁)
  set h := Real.sqrt (max 0 (r₁ ^ 2 - ((d ^ 2 + r₁ ^ 2 - r₂ ^ 2) / (2 * d)) ^ 2))
  have hu : ‖u‖ = 1 := by
    have hd : 0 < d := dist_pos.mpr hne
    rw [show u = d⁻¹ • (x₂ - x₁) from rfl, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hd.le),
      ← dist_eq_norm, dist_comm x₂ x₁, inv_mul_cancel₀ hd.ne']
  have hsub : (x₁ + ((d ^ 2 + r₁ ^ 2 - r₂ ^ 2) / (2 * d)) • u + h • EuclideanGeometry.rot90 u) -
      (x₁ + ((d ^ 2 + r₁ ^ 2 - r₂ ^ 2) / (2 * d)) • u - h • EuclideanGeometry.rot90 u) =
      (2 * h) • EuclideanGeometry.rot90 u := by ext i; fin_cases i <;> simp <;> ring
  rw [dist_eq_norm, hsub, norm_smul, EuclideanGeometry.norm_rot90, hu, mul_one,
    Real.norm_of_nonneg (mul_nonneg (by positivity) (Real.sqrt_nonneg _))]

theorem overlapChordLength_pos {r₁ r₂ d : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hhi : d < r₁ + r₂) : 0 < overlapChordLength r₁ r₂ d := by
  rw [overlapChordLength_def, ite_eq_right (not_le.mpr hhi)]
  split_ifs with hlo
  · exact mul_pos (by positivity) (lt_min hr₁ hr₂)
  · have hd_pos : 0 < d := lt_of_le_of_lt (abs_nonneg _) (not_le.mp hlo)
    have hlo_lt : |r₁ - r₂| < d := not_le.mp hlo
    have h1 : 0 < (r₁ + r₂) ^ 2 - d ^ 2 := by nlinarith
    have h2 : 0 < d ^ 2 - (r₁ - r₂) ^ 2 := by
      have : (r₁ - r₂) ^ 2 < d ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (r₁ - r₂)]
      linarith
    have hid : 4 * d ^ 2 * (r₁ ^ 2 - ((d ^ 2 + r₁ ^ 2 - r₂ ^ 2) / (2 * d)) ^ 2) =
        ((r₁ + r₂) ^ 2 - d ^ 2) * (d ^ 2 - (r₁ - r₂) ^ 2) := by field_simp [hd_pos.ne']; ring
    have hrad : 0 < r₁ ^ 2 - ((d ^ 2 + r₁ ^ 2 - r₂ ^ 2) / (2 * d)) ^ 2 := by
      have hprod : 0 < 4 * d ^ 2 * (r₁ ^ 2 - ((d ^ 2 + r₁ ^ 2 - r₂ ^ 2) / (2 * d)) ^ 2) := by
        rw [hid]; exact mul_pos h1 h2
      nlinarith [sq_pos_of_pos hd_pos]
    rw [max_eq_right hrad.le]; exact mul_pos (by positivity) (Real.sqrt_pos.mpr hrad)

/-! ### 2. Contact Forces, Coulomb Friction, Torque, and Conservation Laws -/

/-- Relative contact tangential velocity
$v_{\mathbf{t}}^{lj} = [(\mathbf{v}^j + \boldsymbol{\omega}^j \times \mathbf{r}^j) -
(\mathbf{v}^l + \boldsymbol{\omega}^l \times \mathbf{r}^l)] \cdot \mathbf{t}^{lj}$,
where $\mathbf{r}^l = r^l \mathbf{n}^{lj}$ and $\mathbf{r}^j = -r^j \mathbf{n}^{lj}$ points from
floe $j$ toward floe $l$. -/
noncomputable def tangentialSlipVel (r₁ r₂ : ℝ) (s₁ s₂ : FloeState) : ℝ :=
  inner ℝ
    ((s₂.vel + s₂.angVel • EuclideanGeometry.rot90 ((-r₂) • contactNormal s₁.pos s₂.pos)) -
      (s₁.vel + s₁.angVel • EuclideanGeometry.rot90 (r₁ • contactNormal s₁.pos s₂.pos)))
    (contactTangent s₁.pos s₂.pos)

theorem tangentialSlipVel_def (r₁ r₂ : ℝ) (s₁ s₂ : FloeState) :
    tangentialSlipVel r₁ r₂ s₁ s₂ =
      inner ℝ
        ((s₂.vel + s₂.angVel • EuclideanGeometry.rot90 ((-r₂) • contactNormal s₁.pos s₂.pos)) -
          (s₁.vel + s₁.angVel • EuclideanGeometry.rot90 (r₁ • contactNormal s₁.pos s₂.pos)))
        (contactTangent s₁.pos s₂.pos) := rfl

@[simp, grind =]
theorem tangentialSlipVel_of_pos_eq {r₁ r₂ : ℝ} {s₁ s₂ : FloeState} (h : s₁.pos = s₂.pos) :
    tangentialSlipVel r₁ r₂ s₁ s₂ = 0 := by
  rw [tangentialSlipVel_def, h, contactTangent_self, inner_zero_right]

/-- Simplified scalar formula for `Papers.arxiv_2105_13569.tangentialSlipVel` at distinct
centers: `⟨v₂ - v₁, t₁₂⟩ - r₁ * ω₁ - r₂ * ω₂`. -/
theorem tangentialSlipVel_eq {r₁ r₂ : ℝ} {s₁ s₂ : FloeState} (hne : s₁.pos ≠ s₂.pos) :
    tangentialSlipVel r₁ r₂ s₁ s₂ =
      inner ℝ (s₂.vel - s₁.vel) (contactTangent s₁.pos s₂.pos) -
        r₁ * s₁.angVel - r₂ * s₂.angVel := by
  rw [tangentialSlipVel_def, EuclideanGeometry.rot90_smul, EuclideanGeometry.rot90_smul,
    ← contactTangent_def]
  have ht : inner ℝ (contactTangent s₁.pos s₂.pos) (contactTangent s₁.pos s₂.pos) = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_contactTangent hne, one_pow]
  have hvec :
      (s₂.vel + s₂.angVel • ((-r₂) • contactTangent s₁.pos s₂.pos)) -
        (s₁.vel + s₁.angVel • (r₁ • contactTangent s₁.pos s₂.pos)) =
      (s₂.vel - s₁.vel) - (r₁ * s₁.angVel + r₂ * s₂.angVel) • contactTangent s₁.pos s₂.pos := by
    ext i; fin_cases i <;> simp <;> ring
  rw [hvec, inner_sub_left, real_inner_smul_left, ht, mul_one]; ring

/-- Symmetry of relative tangential slip velocity under swapping `(l, j) ↔ (j, l)`. -/
theorem tangentialSlipVel_swap (r₁ r₂ : ℝ) (s₁ s₂ : FloeState) :
    tangentialSlipVel r₂ r₁ s₂ s₁ = tangentialSlipVel r₁ r₂ s₁ s₂ := by
  by_cases h : s₁.pos = s₂.pos
  · simp [h]
  · rw [tangentialSlipVel_eq (Ne.symm h), tangentialSlipVel_eq h, contactTangent_swap,
      inner_neg_right, ← neg_sub s₂.vel s₁.vel, inner_neg_left, neg_neg]; ring

/-- Scalar Hookean normal force $f_{\mathbf{n}}^{lj} = c^{lj} E^{lj} \delta_n^{lj} \le 0$ when
two distinct-center floes overlap (`δ_n < 0`), and `0` otherwise. -/
noncomputable def normalContactForceScalar (E r₁ r₂ : ℝ)
    (x₁ x₂ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if x₁ ≠ x₂ ∧ normalOverlap r₁ r₂ x₁ x₂ < 0 then
    overlapChordLength r₁ r₂ (dist x₁ x₂) * E * normalOverlap r₁ r₂ x₁ x₂
  else 0

theorem normalContactForceScalar_def (E r₁ r₂ : ℝ) (x₁ x₂ : EuclideanSpace ℝ (Fin 2)) :
    normalContactForceScalar E r₁ r₂ x₁ x₂ =
      if x₁ ≠ x₂ ∧ normalOverlap r₁ r₂ x₁ x₂ < 0 then
        overlapChordLength r₁ r₂ (dist x₁ x₂) * E * normalOverlap r₁ r₂ x₁ x₂
      else 0 := rfl

@[simp, grind =]
theorem normalContactForceScalar_self (E r₁ r₂ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    normalContactForceScalar E r₁ r₂ x x = 0 := by
  rw [normalContactForceScalar_def, ite_eq_right (by simp)]

theorem normalContactForceScalar_nonpos {E r₁ r₂ : ℝ} (hE : 0 ≤ E) (hr₁ : 0 ≤ r₁)
    (hr₂ : 0 ≤ r₂) (x₁ x₂ : EuclideanSpace ℝ (Fin 2)) :
    normalContactForceScalar E r₁ r₂ x₁ x₂ ≤ 0 := by
  rw [normalContactForceScalar_def]; split_ifs with h
  · exact mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (overlapChordLength_nonneg hr₁ hr₂) hE) h.2.le
  · exact le_rfl

theorem normalContactForceScalar_swap (E r₁ r₂ : ℝ) (x₁ x₂ : EuclideanSpace ℝ (Fin 2)) :
    normalContactForceScalar E r₂ r₁ x₂ x₁ = normalContactForceScalar E r₁ r₂ x₁ x₂ := by
  rw [normalContactForceScalar_def, normalContactForceScalar_def]
  by_cases h : x₁ = x₂
  · simp [h]
  · simp [h, Ne.symm h, normalOverlap_comm r₂ r₁ x₂ x₁, dist_comm x₂ x₁, overlapChordLength_comm]

/-- Normal contact force vector $\mathbf{f}_{\mathbf{n}}^{lj} = f_{\mathbf{n}}^{lj}
\mathbf{n}^{lj}$. -/
noncomputable def normalContactForce (E r₁ r₂ : ℝ)
    (x₁ x₂ : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  normalContactForceScalar E r₁ r₂ x₁ x₂ • contactNormal x₁ x₂

theorem normalContactForce_def (E r₁ r₂ : ℝ) (x₁ x₂ : EuclideanSpace ℝ (Fin 2)) :
    normalContactForce E r₁ r₂ x₁ x₂ =
      normalContactForceScalar E r₁ r₂ x₁ x₂ • contactNormal x₁ x₂ := rfl

theorem normalContactForce_swap (E r₁ r₂ : ℝ) (x₁ x₂ : EuclideanSpace ℝ (Fin 2)) :
    normalContactForce E r₂ r₁ x₂ x₁ = -normalContactForce E r₁ r₂ x₁ x₂ := by
  rw [normalContactForce_def, normalContactForce_def, normalContactForceScalar_swap,
    contactNormal_swap, smul_neg]

/-- Uncapped scalar Hookean tangential force $c^{lj} G^{lj} v_{\mathbf{t}}^{lj}$ when overlapping.
-/
noncomputable def rawTangentialContactForceScalar (G r₁ r₂ : ℝ) (s₁ s₂ : FloeState) : ℝ :=
  if s₁.pos ≠ s₂.pos ∧ normalOverlap r₁ r₂ s₁.pos s₂.pos < 0 then
    overlapChordLength r₁ r₂ (dist s₁.pos s₂.pos) * G * tangentialSlipVel r₁ r₂ s₁ s₂
  else 0

theorem rawTangentialContactForceScalar_def (G r₁ r₂ : ℝ) (s₁ s₂ : FloeState) :
    rawTangentialContactForceScalar G r₁ r₂ s₁ s₂ =
      if s₁.pos ≠ s₂.pos ∧ normalOverlap r₁ r₂ s₁.pos s₂.pos < 0 then
        overlapChordLength r₁ r₂ (dist s₁.pos s₂.pos) * G * tangentialSlipVel r₁ r₂ s₁ s₂
      else 0 := rfl

theorem rawTangentialContactForceScalar_swap (G r₁ r₂ : ℝ) (s₁ s₂ : FloeState) :
    rawTangentialContactForceScalar G r₂ r₁ s₂ s₁ =
      rawTangentialContactForceScalar G r₁ r₂ s₁ s₂ := by
  rw [rawTangentialContactForceScalar_def, rawTangentialContactForceScalar_def]
  by_cases h : s₁.pos = s₂.pos
  · simp [h]
  · simp [h, Ne.symm h, normalOverlap_comm r₂ r₁ s₂.pos s₁.pos, dist_comm s₂.pos s₁.pos,
      overlapChordLength_comm, tangentialSlipVel_swap]

/-- Coulomb friction clamping $\mathrm{clamp}(f_t, -\mu |f_n|, \mu |f_n|)$ enforcing
$|f_{\mathbf{t}}^{lj}| \le \mu^{lj} |f_{\mathbf{n}}^{lj}|$. -/
def coulombCap (μ fN fT : ℝ) : ℝ := max (-(μ * |fN|)) (min (μ * |fN|) fT)

theorem coulombCap_def (μ fN fT : ℝ) :
    coulombCap μ fN fT = max (-(μ * |fN|)) (min (μ * |fN|) fT) := rfl

theorem abs_coulombCap_le {μ : ℝ} (hμ : 0 ≤ μ) (fN fT : ℝ) :
    |coulombCap μ fN fT| ≤ μ * |fN| := by
  have hb : 0 ≤ μ * |fN| := mul_nonneg hμ (abs_nonneg _)
  rw [coulombCap_def, abs_le]
  exact ⟨le_max_left _ _, max_le (neg_le_self hb) (min_le_left _ _)⟩

theorem coulombCap_eq_self {μ fN fT : ℝ} (h : |fT| ≤ μ * |fN|) :
    coulombCap μ fN fT = fT := by
  rcases abs_le.mp h with ⟨hlo, hhi⟩
  rw [coulombCap_def, min_eq_right hhi, max_eq_right hlo]

theorem mul_coulombCap_nonneg {μ : ℝ} (hμ : 0 ≤ μ) (fN fT : ℝ) :
    0 ≤ fT * coulombCap μ fN fT := by
  have hb : 0 ≤ μ * |fN| := mul_nonneg hμ (abs_nonneg _)
  rw [coulombCap_def]
  rcases le_total 0 fT with h0 | h0
  · rw [max_eq_right (le_trans (neg_nonpos.mpr hb) (le_min hb h0))]
    exact mul_nonneg h0 (le_min hb h0)
  · rw [min_eq_right (h0.trans hb)]
    exact mul_nonneg_of_nonpos_of_nonpos h0 (max_le (neg_nonpos.mpr hb) h0)

/-- Coulomb-capped scalar tangential contact force. -/
noncomputable def tangentialContactForceScalar (p : FloeContactParams) (r₁ r₂ : ℝ)
    (s₁ s₂ : FloeState) : ℝ :=
  coulombCap p.frictionCoeff
    (normalContactForceScalar p.youngModulus r₁ r₂ s₁.pos s₂.pos)
    (rawTangentialContactForceScalar p.shearModulus r₁ r₂ s₁ s₂)

theorem tangentialContactForceScalar_def (p : FloeContactParams) (r₁ r₂ : ℝ)
    (s₁ s₂ : FloeState) :
    tangentialContactForceScalar p r₁ r₂ s₁ s₂ =
      coulombCap p.frictionCoeff
        (normalContactForceScalar p.youngModulus r₁ r₂ s₁.pos s₂.pos)
        (rawTangentialContactForceScalar p.shearModulus r₁ r₂ s₁ s₂) := rfl

theorem tangentialContactForceScalar_swap (p : FloeContactParams) (r₁ r₂ : ℝ)
    (s₁ s₂ : FloeState) :
    tangentialContactForceScalar p r₂ r₁ s₂ s₁ =
      tangentialContactForceScalar p r₁ r₂ s₁ s₂ := by
  rw [tangentialContactForceScalar_def, tangentialContactForceScalar_def,
    normalContactForceScalar_swap, rawTangentialContactForceScalar_swap]

/-- Tangential contact force vector
$\mathbf{f}_{\mathbf{t}}^{lj} = f_{\mathbf{t}}^{lj} \mathbf{t}^{lj}$
satisfying Coulomb friction (`Papers.arxiv_2105_13569.norm_tangentialContactForce_le`). -/
noncomputable def tangentialContactForce (p : FloeContactParams) (r₁ r₂ : ℝ)
    (s₁ s₂ : FloeState) : EuclideanSpace ℝ (Fin 2) :=
  tangentialContactForceScalar p r₁ r₂ s₁ s₂ • contactTangent s₁.pos s₂.pos

theorem tangentialContactForce_def (p : FloeContactParams) (r₁ r₂ : ℝ) (s₁ s₂ : FloeState) :
    tangentialContactForce p r₁ r₂ s₁ s₂ =
      tangentialContactForceScalar p r₁ r₂ s₁ s₂ • contactTangent s₁.pos s₂.pos := rfl

theorem tangentialContactForce_swap (p : FloeContactParams) (r₁ r₂ : ℝ) (s₁ s₂ : FloeState) :
    tangentialContactForce p r₂ r₁ s₂ s₁ = -tangentialContactForce p r₁ r₂ s₁ s₂ := by
  rw [tangentialContactForce_def, tangentialContactForce_def, tangentialContactForceScalar_swap,
    contactTangent_swap, smul_neg]

/-- Unconditional Coulomb friction bound $\|\mathbf{f}_{\mathbf{t}}^{lj}\| \le \mu^{lj}
\|\mathbf{f}_{\mathbf{n}}^{lj}\|$. -/
theorem norm_tangentialContactForce_le (p : FloeContactParams) [hp : IsPhysicalContactParams p]
    (r₁ r₂ : ℝ) (s₁ s₂ : FloeState) :
    ‖tangentialContactForce p r₁ r₂ s₁ s₂‖ ≤
      p.frictionCoeff * ‖normalContactForce p.youngModulus r₁ r₂ s₁.pos s₂.pos‖ := by
  by_cases h : s₁.pos = s₂.pos
  · simp [tangentialContactForce_def, normalContactForce_def, h]
  · rw [tangentialContactForce_def, normalContactForce_def, norm_smul, norm_smul,
      norm_contactTangent h, norm_contactNormal h, mul_one, mul_one, Real.norm_eq_abs,
      Real.norm_eq_abs]
    exact abs_coulombCap_le hp.frictionCoeff_nonneg _ _

/-- Total pairwise contact force $\mathbf{f}_{\mathbf{n}}^{lj} + \mathbf{f}_{\mathbf{t}}^{lj}$
exerted by floe `j` on floe `l`. -/
noncomputable def pairwiseContactForce (p : FloeContactParams) (r₁ r₂ : ℝ)
    (s₁ s₂ : FloeState) : EuclideanSpace ℝ (Fin 2) :=
  normalContactForce p.youngModulus r₁ r₂ s₁.pos s₂.pos +
    tangentialContactForce p r₁ r₂ s₁ s₂

theorem pairwiseContactForce_def (p : FloeContactParams) (r₁ r₂ : ℝ) (s₁ s₂ : FloeState) :
    pairwiseContactForce p r₁ r₂ s₁ s₂ =
      normalContactForce p.youngModulus r₁ r₂ s₁.pos s₂.pos +
        tangentialContactForce p r₁ r₂ s₁ s₂ := rfl

@[simp, grind =]
theorem pairwiseContactForce_self (p : FloeContactParams) (r : ℝ) (s : FloeState) :
    pairwiseContactForce p r r s s = 0 := by
  simp [pairwiseContactForce_def, normalContactForce_def, tangentialContactForce_def]

/-- **Newton's Third Law for pairwise floe collisions**: $\mathbf{f}^{jl} = -\mathbf{f}^{lj}$. -/
theorem pairwiseContactForce_swap (p : FloeContactParams) (r₁ r₂ : ℝ) (s₁ s₂ : FloeState) :
    pairwiseContactForce p r₂ r₁ s₂ s₁ = -pairwiseContactForce p r₁ r₂ s₁ s₂ := by
  rw [pairwiseContactForce_def, pairwiseContactForce_def, normalContactForce_swap,
    tangentialContactForce_swap, neg_add]

/-- Contact torque $(r^l \mathbf{n}^{lj} \times \mathbf{f}^{lj}) \cdot \hat{\mathbf{z}}$
acting on floe `l` due to floe `j`. -/
noncomputable def pairwiseContactTorque (p : FloeContactParams) (r₁ r₂ : ℝ)
    (s₁ s₂ : FloeState) : ℝ :=
  EuclideanGeometry.planarCross (r₁ • contactNormal s₁.pos s₂.pos)
    (pairwiseContactForce p r₁ r₂ s₁ s₂)

theorem pairwiseContactTorque_def (p : FloeContactParams) (r₁ r₂ : ℝ) (s₁ s₂ : FloeState) :
    pairwiseContactTorque p r₁ r₂ s₁ s₂ =
      EuclideanGeometry.planarCross (r₁ • contactNormal s₁.pos s₂.pos)
        (pairwiseContactForce p r₁ r₂ s₁ s₂) := rfl

@[simp, grind =]
theorem pairwiseContactTorque_self (p : FloeContactParams) (r : ℝ) (s : FloeState) :
    pairwiseContactTorque p r r s s = 0 := by
  simp [pairwiseContactTorque_def]

/-- Normal contact forces are purely central and contribute zero spin torque; only the tangential
component produces `r₁ * f_t`. -/
theorem pairwiseContactTorque_eq (p : FloeContactParams) {r₁ r₂ : ℝ} {s₁ s₂ : FloeState}
    (hne : s₁.pos ≠ s₂.pos) :
    pairwiseContactTorque p r₁ r₂ s₁ s₂ =
      r₁ * tangentialContactForceScalar p r₁ r₂ s₁ s₂ := by
  rw [pairwiseContactTorque_def, pairwiseContactForce_def, normalContactForce_def,
    tangentialContactForce_def, EuclideanGeometry.planarCross_add_right,
    EuclideanGeometry.planarCross_smul_left, EuclideanGeometry.planarCross_smul_right,
    EuclideanGeometry.planarCross_self, EuclideanGeometry.planarCross_smul_left,
    EuclideanGeometry.planarCross_smul_right, planarCross_contactNormal_contactTangent hne]
  ring

private lemma contactNormal_add_right (x₁ x₂ dx : EuclideanSpace ℝ (Fin 2)) :
    contactNormal (x₁ + dx) (x₂ + dx) = contactNormal x₁ x₂ := by
  rw [contactNormal_def, contactNormal_def, dist_add_right, add_sub_add_right_eq_sub]

private lemma tangentialSlipVel_galilean (r₁ r₂ : ℝ) (s₁ s₂ : FloeState)
    (dx dv : EuclideanSpace ℝ (Fin 2)) :
    tangentialSlipVel r₁ r₂
        { s₁ with pos := s₁.pos + dx, vel := s₁.vel + dv }
        { s₂ with pos := s₂.pos + dx, vel := s₂.vel + dv } =
      tangentialSlipVel r₁ r₂ s₁ s₂ := by
  rw [tangentialSlipVel_def, tangentialSlipVel_def, contactTangent_def, contactTangent_def]
  dsimp only; rw [contactNormal_add_right]; congr 1; abel

/-- **Galilean boost invariance of pairwise contact force** (Section 2.1, line 229): shifting
both floe positions by `dx` and both floe velocities by `dv` leaves
`Papers.arxiv_2105_13569.pairwiseContactForce` invariant. -/
theorem pairwiseContactForce_galilean (p : FloeContactParams) (r₁ r₂ : ℝ)
    (s₁ s₂ : FloeState) (dx dv : EuclideanSpace ℝ (Fin 2)) :
    pairwiseContactForce p r₁ r₂
        { s₁ with pos := s₁.pos + dx, vel := s₁.vel + dv }
        { s₂ with pos := s₂.pos + dx, vel := s₂.vel + dv } =
      pairwiseContactForce p r₁ r₂ s₁ s₂ := by
  simp only [pairwiseContactForce_def, normalContactForce_def, tangentialContactForce_def,
    tangentialContactForceScalar_def, normalContactForceScalar_def,
    rawTangentialContactForceScalar_def, contactTangent_def, ne_eq, add_right_cancel_iff,
    normalOverlap_def, dist_add_right, contactNormal_add_right, tangentialSlipVel_galilean]
  by_cases h : ¬s₁.pos = s₂.pos ∧ dist s₁.pos s₂.pos - (r₁ + r₂) < 0 <;> simp [h]

/-- **Galilean boost invariance of pairwise contact torque** (Section 2.1, line 229): shifting
both floe positions by `dx` and both floe velocities by `dv` leaves
`Papers.arxiv_2105_13569.pairwiseContactTorque` invariant. -/
theorem pairwiseContactTorque_galilean (p : FloeContactParams) (r₁ r₂ : ℝ)
    (s₁ s₂ : FloeState) (dx dv : EuclideanSpace ℝ (Fin 2)) :
    pairwiseContactTorque p r₁ r₂
        { s₁ with pos := s₁.pos + dx, vel := s₁.vel + dv }
        { s₂ with pos := s₂.pos + dx, vel := s₂.vel + dv } =
      pairwiseContactTorque p r₁ r₂ s₁ s₂ := by
  rw [pairwiseContactTorque_def, pairwiseContactTorque_def]
  dsimp only; rw [contactNormal_add_right, pairwiseContactForce_galilean]

/-- **Tangential contact energy dissipation**: for nonnegative radii `0 ≤ r₁, r₂`, the combined
translational and rotational power exerted by pairwise tangential friction is always nonpositive. -/
theorem pairwiseContactPower_nonpos (p : FloeContactParams) [hp : IsPhysicalContactParams p]
    {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) {s₁ s₂ : FloeState} (hne : s₁.pos ≠ s₂.pos) :
    inner ℝ (tangentialContactForce p r₁ r₂ s₁ s₂) s₁.vel +
      inner ℝ (tangentialContactForce p r₂ r₁ s₂ s₁) s₂.vel +
      pairwiseContactTorque p r₁ r₂ s₁ s₂ * s₁.angVel +
      pairwiseContactTorque p r₂ r₁ s₂ s₁ * s₂.angVel ≤ 0 := by
  rw [tangentialContactForce_swap p r₁ r₂ s₁ s₂, inner_neg_left,
    tangentialContactForce_def p r₁ r₂ s₁ s₂, real_inner_smul_left, real_inner_smul_left,
    pairwiseContactTorque_eq p hne, pairwiseContactTorque_eq p (Ne.symm hne),
    tangentialContactForceScalar_swap p r₁ r₂ s₁ s₂]
  set fT := tangentialContactForceScalar p r₁ r₂ s₁ s₂
  have hfac :
      fT * inner ℝ (contactTangent s₁.pos s₂.pos) s₁.vel +
        -(fT * inner ℝ (contactTangent s₁.pos s₂.pos) s₂.vel) +
        r₁ * fT * s₁.angVel + r₂ * fT * s₂.angVel =
      -(fT * (inner ℝ (s₂.vel - s₁.vel) (contactTangent s₁.pos s₂.pos) -
        r₁ * s₁.angVel - r₂ * s₂.angVel)) := by
    rw [inner_sub_left, real_inner_comm (contactTangent s₁.pos s₂.pos) s₁.vel,
      real_inner_comm (contactTangent s₁.pos s₂.pos) s₂.vel]; ring
  rw [hfac, ← tangentialSlipVel_eq hne, neg_nonpos]
  have hcap0 : ∀ fN : ℝ, coulombCap p.frictionCoeff fN 0 = 0 := fun fN ↦
    coulombCap_eq_self (by rw [abs_zero]; exact mul_nonneg hp.frictionCoeff_nonneg (abs_nonneg _))
  by_cases hcov : normalOverlap r₁ r₂ s₁.pos s₂.pos < 0
  · set cG := overlapChordLength r₁ r₂ (dist s₁.pos s₂.pos) * p.shearModulus
    set slip := tangentialSlipVel r₁ r₂ s₁ s₂
    have hcG : 0 ≤ cG := mul_nonneg (overlapChordLength_nonneg hr₁ hr₂) hp.shearModulus_nonneg
    have hraw := mul_coulombCap_nonneg hp.frictionCoeff_nonneg
      (normalContactForceScalar p.youngModulus r₁ r₂ s₁.pos s₂.pos) (cG * slip)
    have hfT : fT = coulombCap p.frictionCoeff
        (normalContactForceScalar p.youngModulus r₁ r₂ s₁.pos s₂.pos) (cG * slip) := by
      rw [show fT = tangentialContactForceScalar p r₁ r₂ s₁ s₂ from rfl,
        tangentialContactForceScalar_def, rawTangentialContactForceScalar_def,
        ite_eq_left ⟨hne, hcov⟩]
    rw [hfT]
    rcases eq_or_lt_of_le hcG with h0 | hpos
    · rw [← h0, zero_mul, hcap0, zero_mul]
    · exact nonneg_of_mul_nonneg_right (by linarith) hpos
  · have hfT0 : fT = 0 := by
      rw [show fT = tangentialContactForceScalar p r₁ r₂ s₁ s₂ from rfl,
        tangentialContactForceScalar_def, rawTangentialContactForceScalar_def,
        ite_eq_right fun h ↦ absurd h.2 hcov, hcap0]
    rw [hfT0, zero_mul]

/-! ### 3. Concrete Physical Contact Witnesses -/

/-- Benchmark overlapping physical floe pair constructed from
`Papers.arxiv_2105_13569.sampleLargeFloe` and `Papers.arxiv_2105_13569.sampleSmallFloe`
under `Papers.arxiv_2105_13569.table2ContactParams`. -/
noncomputable def sampleCollidingState : Fin 2 → FloeState
  | 0 => ⟨!₂[0, 0], 0, !₂[1 / 10, 0], 1 / 100000⟩
  | 1 => ⟨!₂[5000, 0], 0, !₂[0, 1 / 10], -(1 / 100000)⟩

theorem sampleCollidingState_def (j : Fin 2) :
    sampleCollidingState j = match j with
      | 0 => ⟨!₂[0, 0], 0, !₂[1 / 10, 0], 1 / 100000⟩
      | 1 => ⟨!₂[5000, 0], 0, !₂[0, 1 / 10], -(1 / 100000)⟩ := rfl

/-- Concrete verification that `Papers.arxiv_2105_13569.sampleLargeFloe` and
`Papers.arxiv_2105_13569.sampleSmallFloe` at `Papers.arxiv_2105_13569.sampleCollidingState`
are in active contact (`Papers.arxiv_2105_13569.IsInContact`), have strictly positive overlap
chord length, satisfy Newton's third law, and obey the Coulomb friction inequality. -/
theorem sampleColliding_contact_witness :
    IsInContact sampleLargeFloe.radius sampleSmallFloe.radius
      (sampleCollidingState 0).pos (sampleCollidingState 1).pos ∧
    0 < overlapChordLength sampleLargeFloe.radius sampleSmallFloe.radius
      (dist (sampleCollidingState 0).pos (sampleCollidingState 1).pos) ∧
    pairwiseContactForce table2ContactParams sampleLargeFloe.radius sampleSmallFloe.radius
      (sampleCollidingState 0) (sampleCollidingState 1) +
    pairwiseContactForce table2ContactParams sampleSmallFloe.radius sampleLargeFloe.radius
      (sampleCollidingState 1) (sampleCollidingState 0) = 0 ∧
    ‖tangentialContactForce table2ContactParams sampleLargeFloe.radius sampleSmallFloe.radius
      (sampleCollidingState 0) (sampleCollidingState 1)‖ ≤
      table2ContactParams.frictionCoeff *
        ‖normalContactForce table2ContactParams.youngModulus sampleLargeFloe.radius
          sampleSmallFloe.radius (sampleCollidingState 0).pos (sampleCollidingState 1).pos‖ := by
  have hdist : dist (sampleCollidingState 0).pos (sampleCollidingState 1).pos = 5000 := by
    rw [EuclideanSpace.dist_eq]; simp [sampleCollidingState, Fin.sum_univ_two]
  have hne : (sampleCollidingState 0).pos ≠ (sampleCollidingState 1).pos := by
    intro heq; rw [heq, dist_self] at hdist; norm_num at hdist
  have hrl : sampleLargeFloe.radius = 4220 := by rw [sampleLargeFloe_def]
  have hrs : sampleSmallFloe.radius = 1510 := by rw [sampleSmallFloe_def]
  refine ⟨⟨hne, by rw [normalOverlap_def, hdist, hrl, hrs]; norm_num⟩, ?_, ?_, ?_⟩
  · rw [hdist, hrl, hrs]; exact overlapChordLength_pos (by norm_num) (by norm_num) (by norm_num)
  · rw [pairwiseContactForce_swap table2ContactParams, neg_add_cancel]
  · exact norm_tangentialContactForce_le table2ContactParams _ _ _ _

end Papers.arxiv_2105_13569

end
