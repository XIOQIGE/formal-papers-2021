module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huanyin Chen, Marjan Sheibani, "Generalized
   Cline's formula and Jacobson's lemma in a ring", arXiv:2110.00922,
   https://arxiv.org/abs/2110.00922. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_00922.Defs

/-!
# Generalized Jacobson's Lemma for Generalized Drazin Inverses

Formalization of the generalized Drazin results in Section 4 of Chen and Sheibani,
*"Generalized Cline's formula and Jacobson's lemma in a ring"* (`arXiv:2110.00922v1`),
establishing Jacobson-type equivalences and explicit inverse formulas under cubic, two-step, and
three-element product relations in unital associative rings:

* Unit criterion for the spectral idempotent perturbation
  $1 - \alpha \alpha^\pi (1 + b d + (b d)^2)$ (`isUnit_one_sub_mul_gDrazinSpectralIdempotent_poly`).
* Generalized Drazin invertibility equivalence and explicit representation of $(1 - a c)^d$ under
  the six cubic relations $b(ac)^2 = b(ac)(db) = b(db)(ac) = b(db)^2$ and
  $c(ac)^2 = c(ac)(db) = c(db)(ac) = c(db)^2$
  (`isGDrazinInvertible_one_sub_iff_of_cubic_relations`,
  `gDrazinInverse_one_sub_eq_of_cubic_relations`), together with Jacobson's lemma
  `isGDrazinInvertible_one_sub_mul_comm` and Zhuang--Chen--Cui's formula
  `gDrazinInverse_one_sub_mul_comm`.
* Two-step specialization $b a c = b d b$, $c a c = c d b$
  (`isGDrazinInvertible_one_sub_iff_of_two_step_relations`,
  `gDrazinInverse_one_sub_eq_of_two_step_relations`) and three-element cubic specialization
  $(a c)^2 a = a c a b a = a b a c a = a (b a)^2$
  (`isGDrazinInvertible_one_sub_iff_of_three_elem_cubic`,
  `gDrazinInverse_one_sub_eq_of_three_elem_cubic`).

## Source correspondence

* Section 4 (`main.tex`, lines 315–455): `isUnit_one_sub_mul_gDrazinSpectralIdempotent_poly`,
  `isGDrazinInvertible_one_sub_of_cubic_relations`, `gDrazinInverse_one_sub_eq_of_cubic_relations`,
  `isGDrazinInvertible_one_sub_mul_comm`, `isGDrazinInvertible_one_sub_iff_of_cubic_relations`.
* Section 4 (`main.tex`, lines 457–468): `isGDrazinInvertible_one_sub_iff_of_two_step_relations`,
  `gDrazinInverse_one_sub_eq_of_two_step_relations`, `gDrazinInverse_one_sub_mul_comm`,
  `isGDrazinInvertible_one_sub_iff_of_three_elem_cubic`,
  `gDrazinInverse_one_sub_eq_of_three_elem_cubic`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2110_00922

/-! ### 1. Unit criterion and cubic-relation algebraic identities -/

section UnitAndCubicIdentities

variable {R : Type*} [Ring R]

/-- Every ring element $z$ commutes with $1 - z$. -/
theorem commute_one_sub_self (z : R) : Commute z (1 - z) :=
  (Commute.one_right z).sub_right (Commute.refl z)

private lemma commute_of_commute_one_sub {z y : R} (h : Commute z (1 - y)) : Commute z y := by
  simpa only [sub_sub_cancel] using (Commute.one_right z).sub_right h

private lemma one_sub_mul_quad (z : R) : (1 - z) * (1 + z + z ^ 2) = 1 - z ^ 3 := by noncomm_ring

private lemma quad_mul_one_sub (z : R) : (1 + z + z ^ 2) * (1 - z) = 1 - z ^ 3 := by noncomm_ring

/-- If $\alpha = 1 - b d$ is generalized Drazin invertible in a unital ring $R$, then
$1 - \alpha \alpha^\pi (1 + b d + (b d)^2)$ is a unit in $R$. -/
theorem isUnit_one_sub_mul_gDrazinSpectralIdempotent_poly {b d : R}
    (hα : IsGDrazinInvertible (1 - b * d)) :
    IsUnit (1 - (1 - b * d) * gDrazinSpectralIdempotent (1 - b * d) *
      (1 + b * d + (b * d) ^ 2)) := by
  let α : R := 1 - b * d
  have hbd : Commute (b * d) α := commute_one_sub_self (b * d)
  have hq : Commute (1 + b * d + (b * d) ^ 2) α :=
    ((Commute.one_left α).add_left hbd).add_left (hbd.pow_left 2)
  have hαp_bic : α * gDrazinSpectralIdempotent α ∈ bicommutant α :=
    mul_mem_bicommutant (self_mem_bicommutant α) (gDrazinSpectralIdempotent_mem_bicommutant α)
  exact hα.isRingQuasinilpotent_mul_gDrazinSpectralIdempotent.isUnit_one_sub (hαp_bic _ hq).symm

private lemma ac_cube_eq_ac_mul_db_mul_ac {a b c d : R}
    (hc2 : c * (a * c) ^ 2 = c * (d * b) * (a * c)) :
    (a * c) ^ 3 = a * c * d * b * a * c := by
  rw [pow_succ' (a * c) 2, mul_assoc a c ((a * c) ^ 2), hc2]; noncomm_ring

private lemma ac_cube_eq_ac_sq_mul_db {a b c d : R}
    (hc1 : c * (a * c) ^ 2 = c * (a * c) * (d * b)) :
    (a * c) ^ 3 = (a * c) ^ 2 * d * b := by
  rw [pow_succ' (a * c) 2, mul_assoc a c ((a * c) ^ 2), hc1, sq (a * c)]; noncomm_ring

private lemma ac_cube_eq_ac_mul_db_sq {a b c d : R} (hc3 : c * (a * c) ^ 2 = c * (d * b) ^ 2) :
    (a * c) ^ 3 = a * c * (d * b) ^ 2 := by
  rw [pow_succ' (a * c) 2, mul_assoc a c ((a * c) ^ 2), hc3]; noncomm_ring

/-- Under $b (a c)^2 = b (d b)^2$, $b a c a c d = (b d)^3$. -/
theorem bac_mul_ac_sq_mul_d {a b c d : R} (hb3 : b * (a * c) ^ 2 = b * (d * b) ^ 2) :
    b * a * c * a * c * d = (b * d) ^ 3 := by
  calc b * a * c * a * c * d = (b * (d * b) ^ 2) * d := by rw [← hb3, sq (a * c)]; noncomm_ring
    _ = (b * d) ^ 3 := by rw [sq (d * b), pow_succ' (b * d) 2, sq (b * d)]; noncomm_ring

private lemma bac_mul_one_sub {a b c d : R} (hb2 : b * (a * c) ^ 2 = b * (d * b) * (a * c)) :
    b * a * c * (1 - a * c) = (1 - b * d) * b * a * c := by
  calc b * a * c * (1 - a * c)
      = b * a * c - b * (a * c) ^ 2 := by rw [mul_sub, mul_one, sq (a * c)]; simp only [mul_assoc]
    _ = b * a * c - b * (d * b) * (a * c) := by rw [hb2]
    _ = (1 - b * d) * b * a * c := by noncomm_ring

private lemma bac_mul_quad_poly {a b c d : R} (hb2 : b * (a * c) ^ 2 = b * (d * b) * (a * c)) :
    b * a * c * (1 + a * c + (a * c) ^ 2) = (1 + b * d + (b * d) ^ 2) * b * a * c := by
  have h1 : b * a * c * (a * c) = b * d * b * a * c := by
    calc b * a * c * (a * c) = b * (a * c) ^ 2 := by rw [sq (a * c)]; simp only [mul_assoc]
      _ = b * (d * b) * (a * c) := hb2
      _ = b * d * b * a * c := by simp only [mul_assoc]
  have h2 : b * a * c * (a * c) ^ 2 = (b * d) ^ 2 * b * a * c := by
    calc b * a * c * (a * c) ^ 2 = (b * a * c * (a * c)) * (a * c) := by
          rw [sq (a * c)]; simp only [mul_assoc]
      _ = b * d * (b * (a * c) ^ 2) := by rw [h1, sq (a * c)]; simp only [mul_assoc]
      _ = b * d * (b * (d * b) * (a * c)) := by rw [hb2]
      _ = (b * d) ^ 2 * b * a * c := by rw [sq (b * d)]; simp only [mul_assoc]
  calc b * a * c * (1 + a * c + (a * c) ^ 2)
      = b * a * c + b * a * c * (a * c) + b * a * c * (a * c) ^ 2 := by
        rw [mul_add, mul_add, mul_one]
    _ = b * a * c + b * d * b * a * c + (b * d) ^ 2 * b * a * c := by rw [h1, h2]
    _ = (1 + b * d + (b * d) ^ 2) * b * a * c := by noncomm_ring

private lemma bac_mul_one_sub_cube {a b c d : R} (hb2 : b * (a * c) ^ 2 = b * (d * b) * (a * c)) :
    b * a * c * (1 - (a * c) ^ 3) = (1 - b * d) * (1 + b * d + (b * d) ^ 2) * b * a * c := by
  calc b * a * c * (1 - (a * c) ^ 3)
      = b * a * c * ((1 + a * c + (a * c) ^ 2) * (1 - a * c)) := by rw [quad_mul_one_sub]
    _ = (b * a * c * (1 + a * c + (a * c) ^ 2)) * (1 - a * c) := by simp only [mul_assoc]
    _ = (1 + b * d + (b * d) ^ 2) * (b * a * c * (1 - a * c)) := by
        rw [bac_mul_quad_poly hb2]; simp only [mul_assoc]
    _ = (1 + b * d + (b * d) ^ 2) * ((1 - b * d) * b * a * c) := by rw [bac_mul_one_sub hb2]
    _ = (1 - b * d) * (1 + b * d + (b * d) ^ 2) * b * a * c := by noncomm_ring

private lemma acd_mul_bd_cube {a b c d : R}
    (hb3 : b * (a * c) ^ 2 = b * (d * b) ^ 2)
    (hc2 : c * (a * c) ^ 2 = c * (d * b) * (a * c)) :
    a * c * d * (b * d) ^ 3 = (a * c) ^ 3 * a * c * d := by
  calc a * c * d * (b * d) ^ 3
      = a * c * d * (b * (d * b) ^ 2) * d := by
        rw [pow_succ' (b * d) 2, sq (b * d), sq (d * b)]; simp only [mul_assoc]
    _ = a * c * d * (b * (a * c) ^ 2) * d := by rw [← hb3]
    _ = (a * c * d * b * a * c) * a * c * d := by rw [sq (a * c)]; simp only [mul_assoc]
    _ = (a * c) ^ 3 * a * c * d := by rw [← ac_cube_eq_ac_mul_db_mul_ac hc2]

private lemma acd_mul_bd_pow_four {a b c d : R} (hc3 : c * (a * c) ^ 2 = c * (d * b) ^ 2) :
    a * c * d * (b * d) ^ 4 = (a * c) ^ 4 * a * c * d := by
  have h1 : a * c * (d * b) ^ 2 = (a * c) ^ 3 := (ac_cube_eq_ac_mul_db_sq hc3).symm
  calc a * c * d * (b * d) ^ 4
      = (a * c * (d * b) ^ 2) * ((d * b) ^ 2 * d) := by
        rw [show (4 : ℕ) = 2 + 2 from rfl, pow_add (b * d) 2 2, sq (b * d), sq (d * b)]
        simp only [mul_assoc]
    _ = (a * c) ^ 3 * ((d * b) ^ 2 * d) := by rw [h1]
    _ = (a * c) ^ 2 * (a * c * (d * b) ^ 2) * d := by
        rw [pow_succ (a * c) 2]; simp only [mul_assoc]
    _ = (a * c) ^ 4 * a * c * d := by
        rw [h1, ← pow_add, show 2 + 3 = 4 + 1 from rfl, pow_succ (a * c) 4]
        simp only [mul_assoc]

private lemma bd_pow_mul_bac {a b c d : R} (hb2 : b * (a * c) ^ 2 = b * (d * b) * (a * c)) (m : ℕ) :
    (b * d) ^ m * b * a * c = b * (a * c) ^ (m + 1) := by
  induction m with
  | zero => simp [mul_assoc]
  | succ m ih =>
    calc (b * d) ^ (m + 1) * b * a * c
        = (b * d) * ((b * d) ^ m * b * a * c) := by rw [pow_succ']; simp only [mul_assoc]
      _ = (b * d) * (b * (a * c) ^ (m + 1)) := by rw [ih]
      _ = (b * (d * b) * (a * c)) * (a * c) ^ m := by rw [pow_succ']; simp only [mul_assoc]
      _ = b * (a * c) ^ 2 * (a * c) ^ m := by rw [← hb2]
      _ = b * (a * c) ^ (m + 2) := by
          rw [mul_assoc, ← pow_add, show 2 + m = m + 2 from Nat.add_comm 2 m]

private lemma commute_bacacd_bd {a b c d : R} (hb3 : b * (a * c) ^ 2 = b * (d * b) ^ 2) :
    Commute (b * a * c * a * c * d) (b * d) := by
  rw [bac_mul_ac_sq_mul_d hb3]; exact (Commute.self_pow (b * d) 3).symm

private lemma one_sub_mul_ac_cube {a b c d : R}
    (hc2 : c * (a * c) ^ 2 = c * (d * b) * (a * c))
    (hc3 : c * (a * c) ^ 2 = c * (d * b) ^ 2) :
    (1 - a * c) * (a * c) ^ 3 = a * c * d * (1 - b * d) * b * a * c := by
  have h1 : (a * c) ^ 4 = a * c * d * (b * d) * b * a * c := by
    calc (a * c) ^ 4 = (a * c) ^ 3 * (a * c) := pow_succ (a * c) 3
      _ = (a * c * (d * b) ^ 2) * (a * c) := by rw [ac_cube_eq_ac_mul_db_sq hc3]
      _ = a * c * d * (b * d) * b * a * c := by rw [sq (d * b)]; simp only [mul_assoc]
  calc (1 - a * c) * (a * c) ^ 3
      = (a * c) ^ 3 - (a * c) ^ 4 := by rw [sub_mul, one_mul, ← pow_succ']
    _ = a * c * d * b * a * c - a * c * d * (b * d) * b * a * c := by
        rw [ac_cube_eq_ac_mul_db_mul_ac hc2, h1]
    _ = a * c * d * (1 - b * d) * b * a * c := by noncomm_ring

/-- Symmetry of the six cubic relations under swapping `(a, c)` with `(d, b)`. -/
theorem cubic_relations_symm {a b c d : R}
    (hb1 : b * (a * c) ^ 2 = b * (a * c) * (d * b))
    (hb2 : b * (a * c) ^ 2 = b * (d * b) * (a * c))
    (hb3 : b * (a * c) ^ 2 = b * (d * b) ^ 2)
    (hc1 : c * (a * c) ^ 2 = c * (a * c) * (d * b))
    (hc2 : c * (a * c) ^ 2 = c * (d * b) * (a * c))
    (hc3 : c * (a * c) ^ 2 = c * (d * b) ^ 2) :
    c * (d * b) ^ 2 = c * (d * b) * (a * c) ∧
    c * (d * b) ^ 2 = c * (a * c) * (d * b) ∧
    c * (d * b) ^ 2 = c * (a * c) ^ 2 ∧
    b * (d * b) ^ 2 = b * (d * b) * (a * c) ∧
    b * (d * b) ^ 2 = b * (a * c) * (d * b) ∧
    b * (d * b) ^ 2 = b * (a * c) ^ 2 :=
  ⟨hc3.symm.trans hc2, hc3.symm.trans hc1, hc3.symm,
   hb3.symm.trans hb2, hb3.symm.trans hb1, hb3.symm⟩

/-- The ring inverse $(1 - \alpha \alpha^\pi (1 + b d + (b d)^2))^{-1}$ for $\alpha = 1 - b d$. -/
noncomputable def gDrazinPolyUnit (b d : R) : R :=
  Ring.inverse (1 - (1 - b * d) * gDrazinSpectralIdempotent (1 - b * d) *
    (1 + b * d + (b * d) ^ 2))

/-- Definitional unfolding of `gDrazinPolyUnit`. -/
theorem gDrazinPolyUnit_def (b d : R) :
    gDrazinPolyUnit b d =
      Ring.inverse (1 - (1 - b * d) * gDrazinSpectralIdempotent (1 - b * d) *
        (1 + b * d + (b * d) ^ 2)) := rfl

/-- Explicit candidate formula for $(1 - a c)^d$ in terms of $\alpha = 1 - b d$. -/
noncomputable def gDrazinCandidate (a b c d : R) : R :=
  (1 - a * c * d * gDrazinSpectralIdempotent (1 - b * d) * gDrazinPolyUnit b d * b * a * c) *
    (1 + a * c + (a * c) ^ 2) +
    a * c * d * gDrazinInverse (1 - b * d) * b * a * c

/-- Definitional unfolding of `gDrazinCandidate`. -/
theorem gDrazinCandidate_def (a b c d : R) :
    gDrazinCandidate a b c d =
      (1 - a * c * d * gDrazinSpectralIdempotent (1 - b * d) * gDrazinPolyUnit b d * b * a * c) *
        (1 + a * c + (a * c) ^ 2) +
        a * c * d * gDrazinInverse (1 - b * d) * b * a * c := rfl

/-- For any $\gamma \in R$, $(1 - \gamma \gamma^\pi)^{-1}$ lies in $\mathrm{comm}^2(\gamma)$. -/
theorem ringInverse_one_sub_mul_spectralIdempotent_mem_bicommutant (γ : R) :
    Ring.inverse (1 - γ * gDrazinSpectralIdempotent γ) ∈ bicommutant γ :=
  ringInverse_mem_bicommutant
    (sub_mem_bicommutant (one_mem_bicommutant γ)
      (mul_mem_bicommutant (self_mem_bicommutant γ)
        (gDrazinSpectralIdempotent_mem_bicommutant γ)))

/-- `gDrazinPolyUnit b d` belongs to the double commutant of $1 - b d$. -/
theorem gDrazinPolyUnit_mem_bicommutant (b d : R) :
    gDrazinPolyUnit b d ∈ bicommutant (1 - b * d) := by
  let α : R := 1 - b * d
  have hbd : b * d ∈ bicommutant α := by
    have heq : b * d = 1 - α := by dsimp [α]; rw [sub_sub_cancel]
    rw [heq]; exact sub_mem_bicommutant (one_mem_bicommutant α) (self_mem_bicommutant α)
  have hq : 1 + b * d + (b * d) ^ 2 ∈ bicommutant α :=
    add_mem_bicommutant (add_mem_bicommutant (one_mem_bicommutant α) hbd)
      (pow_mem_bicommutant hbd 2)
  exact ringInverse_mem_bicommutant
    (sub_mem_bicommutant (one_mem_bicommutant α)
      (mul_mem_bicommutant
        (mul_mem_bicommutant (self_mem_bicommutant α) (gDrazinSpectralIdempotent_mem_bicommutant α))
        hq))

private lemma spectral_idempotent_poly_unit_absorption {b d : R}
    (hα : IsGDrazinInvertible (1 - b * d)) :
    let α : R := 1 - b * d
    let p : R := gDrazinSpectralIdempotent α
    let u : R := gDrazinPolyUnit b d
    p = (b * d) ^ 3 * p * u ∧ p = (b * d) ^ 6 * p * u ^ 2 := by
  intro α p u
  let q : R := 1 + b * d + (b * d) ^ 2
  have hu : IsUnit (1 - α * p * q) := isUnit_one_sub_mul_gDrazinSpectralIdempotent_poly hα
  have hp_idem : p * p = p := (isIdempotentElem_gDrazinSpectralIdempotent α).eq
  have hpα : Commute p α := (commute_gDrazinSpectralIdempotent α).symm
  have hpw : p * (1 - α * p * q) = (b * d) ^ 3 * p := by
    have h1 : 1 - α * q = (b * d) ^ 3 := by dsimp [α, q]; noncomm_ring
    calc p * (1 - α * p * q) = p - (p * α) * p * q := by noncomm_ring
      _ = p * (1 - α * q) := by
          rw [hpα.eq, mul_assoc α p p, hp_idem, ← hpα.eq]; noncomm_ring
      _ = (b * d) ^ 3 * p := by
          rw [h1]
          exact (commute_gDrazinSpectralIdempotent_of_commute
            ((commute_one_sub_self (b * d)).pow_left 3)).eq
  have h1 : p = (b * d) ^ 3 * p * u := by
    calc p = (p * (1 - α * p * q)) * u := by
          dsimp [u, gDrazinPolyUnit]; rw [mul_assoc, Ring.mul_inverse_cancel _ hu, mul_one]
      _ = (b * d) ^ 3 * p * u := by rw [hpw]
  have h2 : p = (b * d) ^ 6 * p * u ^ 2 := by
    calc p = ((b * d) ^ 3 * (b * d) ^ 3) * p * (u * u) := by
          (conv_lhs => rw [h1, h1]); noncomm_ring
      _ = (b * d) ^ 6 * p * u ^ 2 := by rw [← pow_add (b * d) 3 3, ← sq u]
  exact ⟨h1, h2⟩

private lemma gDrazinInverse_decomp_cube (b d : R) :
    let α : R := 1 - b * d
    gDrazinInverse α =
      (1 - gDrazinSpectralIdempotent α) * (1 + b * d + (b * d) ^ 2) +
        (b * d) ^ 3 * gDrazinInverse α := by
  intro α
  have hxα : gDrazinInverse α * α = 1 - gDrazinSpectralIdempotent α := by
    rw [← one_sub_gDrazinInverse_mul_eq α, sub_sub_cancel]
  have h1 : 1 - (b * d) ^ 3 = α * (1 + b * d + (b * d) ^ 2) := by dsimp [α]; noncomm_ring
  have hx_bd : Commute (gDrazinInverse α) (b * d) :=
    commute_gDrazinInverse_of_commute (commute_one_sub_self (b * d))
  calc gDrazinInverse α
      = gDrazinInverse α * (1 - (b * d) ^ 3) + gDrazinInverse α * (b * d) ^ 3 := by
        rw [mul_sub, mul_one, sub_add_cancel]
    _ = (1 - gDrazinSpectralIdempotent α) * (1 + b * d + (b * d) ^ 2) +
          (b * d) ^ 3 * gDrazinInverse α := by rw [h1, ← mul_assoc, (hx_bd.pow_right 3).eq, hxα]

end UnitAndCubicIdentities

/-! ### 2. Generalized Drazin invertibility under cubic relations -/

section GDrazinCubic

variable {R : Type*} [Ring R]

private lemma gDrazin_candidate_mul_one_sub {a b c d : R}
    (hb2 : b * (a * c) ^ 2 = b * (d * b) * (a * c))
    (hc2 : c * (a * c) ^ 2 = c * (d * b) * (a * c))
    (hα : IsGDrazinInvertible (1 - b * d)) :
    gDrazinCandidate a b c d * (1 - a * c) =
      1 - a * c * d * gDrazinSpectralIdempotent (1 - b * d) * gDrazinPolyUnit b d * b * a * c := by
  let α : R := 1 - b * d
  let p : R := gDrazinSpectralIdempotent α
  let q : R := 1 + b * d + (b * d) ^ 2
  let u : R := gDrazinPolyUnit b d
  have hu : IsUnit (1 - α * p * q) := isUnit_one_sub_mul_gDrazinSpectralIdempotent_poly hα
  have hp_idem : p * p = p := (isIdempotentElem_gDrazinSpectralIdempotent α).eq
  have hpα : Commute p α := (commute_gDrazinSpectralIdempotent α).symm
  have hxα : gDrazinInverse α * α = 1 - p := by
    rw [show p = 1 - gDrazinInverse α * α from (one_sub_gDrazinInverse_mul_eq α).symm,
      sub_sub_cancel]
  have hterm1 : (1 - a * c * d * p * u * b * a * c) * (1 + a * c + (a * c) ^ 2) * (1 - a * c) =
      1 - (a * c) ^ 3 - a * c * d * p * u * (α * q) * b * a * c := by
    calc (1 - a * c * d * p * u * b * a * c) * (1 + a * c + (a * c) ^ 2) * (1 - a * c)
        = (1 - a * c * d * p * u * b * a * c) * (1 - (a * c) ^ 3) := by
          rw [mul_assoc, quad_mul_one_sub]
      _ = 1 - (a * c) ^ 3 - a * c * d * p * u * (b * a * c * (1 - (a * c) ^ 3)) := by
          noncomm_ring
      _ = 1 - (a * c) ^ 3 - a * c * d * p * u * (α * q) * b * a * c := by
          rw [bac_mul_one_sub_cube hb2]; dsimp [α, q]; noncomm_ring
  have hterm2 : a * c * d * gDrazinInverse α * b * a * c * (1 - a * c) =
      (a * c) ^ 3 - a * c * d * p * b * a * c := by
    calc a * c * d * gDrazinInverse α * b * a * c * (1 - a * c)
        = a * c * d * gDrazinInverse α * (b * a * c * (1 - a * c)) := by noncomm_ring
      _ = a * c * d * (gDrazinInverse α * α) * b * a * c := by
          rw [bac_mul_one_sub hb2]; dsimp [α]; noncomm_ring
      _ = a * c * d * (1 - p) * b * a * c := by rw [hxα]
      _ = (a * c * d * b * a * c) - a * c * d * p * b * a * c := by noncomm_ring
      _ = (a * c) ^ 3 - a * c * d * p * b * a * c := by
          rw [← ac_cube_eq_ac_mul_db_mul_ac hc2]
  have hp_u_id : p + p * u * (α * q) = p * u := by
    have hq_α : Commute q α :=
      ((Commute.one_left α).add_left (commute_one_sub_self (b * d))).add_left
        ((commute_one_sub_self (b * d)).pow_left 2)
    have h1 : p * (1 - α * p * q) + p * (α * q) = p := by
      calc p * (1 - α * p * q) + p * (α * q)
          = p - (p * α) * p * q + p * (α * q) := by noncomm_ring
        _ = p := by rw [hpα.eq, mul_assoc α p p, hp_idem, ← hpα.eq]; noncomm_ring
    calc p + p * u * (α * q)
        = p * ((1 - α * p * q) * u) + p * ((α * q) * u) := by
          rw [mul_assoc p u (α * q),
            (gDrazinPolyUnit_mem_bicommutant b d (α * q)
              ((self_mem_commutant α).mul_left hq_α)).symm.eq]
          dsimp [u, gDrazinPolyUnit]
          rw [Ring.mul_inverse_cancel _ hu, mul_one]
      _ = (p * (1 - α * p * q) + p * (α * q)) * u := by noncomm_ring
      _ = p * u := by rw [h1]
  dsimp [gDrazinCandidate]
  calc ((1 - a * c * d * p * u * b * a * c) * (1 + a * c + (a * c) ^ 2) +
          a * c * d * gDrazinInverse α * b * a * c) * (1 - a * c)
      = (1 - (a * c) ^ 3 - a * c * d * p * u * (α * q) * b * a * c) +
          ((a * c) ^ 3 - a * c * d * p * b * a * c) := by rw [add_mul, hterm1, hterm2]
    _ = 1 - a * c * d * (p + p * u * (α * q)) * b * a * c := by noncomm_ring
    _ = 1 - a * c * d * p * u * b * a * c := by rw [hp_u_id]; noncomm_ring

private lemma gDrazin_candidate_idemp {a b c d : R}
    (hb2 : b * (a * c) ^ 2 = b * (d * b) * (a * c))
    (hb3 : b * (a * c) ^ 2 = b * (d * b) ^ 2)
    (hc2 : c * (a * c) ^ 2 = c * (d * b) * (a * c))
    (hα : IsGDrazinInvertible (1 - b * d)) :
    gDrazinCandidate a b c d * (1 - a * c) * gDrazinCandidate a b c d =
      gDrazinCandidate a b c d := by
  let α : R := 1 - b * d
  let p : R := gDrazinSpectralIdempotent α
  let x : R := gDrazinInverse α
  let q : R := 1 + b * d + (b * d) ^ 2
  let u : R := gDrazinPolyUnit b d
  let y : R := gDrazinCandidate a b c d
  have hyβ : y * (1 - a * c) = 1 - a * c * d * p * u * b * a * c :=
    gDrazin_candidate_mul_one_sub hb2 hc2 hα
  have hp_idem : p * p = p := (isIdempotentElem_gDrazinSpectralIdempotent α).eq
  have hpu : Commute p u :=
    (gDrazinPolyUnit_mem_bicommutant b d p (commute_gDrazinSpectralIdempotent α).symm).symm
  have hx_comm : Commute x (b * a * c * a * c * d) :=
    commute_gDrazinInverse_of_commute ((Commute.one_right _).sub_right (commute_bacacd_bd hb3))
  have hx_kill : a * c * d * p * u * (b * a * c * a * c * d * x * b * a * c) = 0 := by
    calc a * c * d * p * u * (b * a * c * a * c * d * x * b * a * c)
        = a * c * d * u * (p * ((b * a * c * a * c * d) * x)) * b * a * c := by
          rw [mul_assoc (a * c * d) p u, hpu.eq]; noncomm_ring
      _ = a * c * d * u * ((p * x) * (b * a * c * a * c * d)) * b * a * c := by
          rw [hx_comm.symm.eq]; noncomm_ring
      _ = 0 := by
          rw [gDrazinSpectralIdempotent_mul_gDrazinInverse, zero_mul, mul_zero,
            zero_mul, zero_mul, zero_mul]
  have hp_abs : p = (b * d) ^ 3 * p * u := (spectral_idempotent_poly_unit_absorption hα).1
  have hp_bd_comm : Commute p ((b * d) ^ 3) :=
    commute_gDrazinSpectralIdempotent_of_commute ((commute_one_sub_self (b * d)).pow_left 3)
  have h_mid :
      a * c * d * p * u *
        (b * a * c * a * c * d * p * u * b * a * c * (1 + a * c + (a * c) ^ 2)) =
      a * c * d * p * u * (b * a * c * (1 + a * c + (a * c) ^ 2)) := by
    have hu_bd : Commute u ((b * d) ^ 3) :=
      gDrazinPolyUnit_mem_bicommutant b d ((b * d) ^ 3) ((commute_one_sub_self (b * d)).pow_left 3)
    calc a * c * d * p * u *
          (b * a * c * a * c * d * p * u * b * a * c * (1 + a * c + (a * c) ^ 2))
        = a * c * d * ((p * u) * (b * a * c * a * c * d)) *
            (p * u) * (b * a * c * (1 + a * c + (a * c) ^ 2)) := by noncomm_ring
      _ = a * c * d * ((b * d) ^ 3 * p * u) * (p * u) * (q * b * a * c) := by
          rw [bac_mul_ac_sq_mul_d hb3, (hp_bd_comm.mul_left hu_bd).eq, bac_mul_quad_poly hb2]
          dsimp [q]; noncomm_ring
      _ = a * c * d * p * u * (b * a * c * (1 + a * c + (a * c) ^ 2)) := by
          rw [← hp_abs, bac_mul_quad_poly hb2, ← mul_assoc (a * c * d * p) p u,
            mul_assoc (a * c * d) p p, hp_idem]
  calc y * (1 - a * c) * y
      = y - (a * c * d * p * u * (b * a * c * (1 + a * c + (a * c) ^ 2)) -
          a * c * d * p * u *
            (b * a * c * a * c * d * p * u * b * a * c * (1 + a * c + (a * c) ^ 2)) +
          a * c * d * p * u * (b * a * c * a * c * d * x * b * a * c)) := by
        rw [hyβ]; dsimp [y, gDrazinCandidate, α, p, u, x]; noncomm_ring
    _ = y := by
        dsimp [α, p, u, x] at hx_kill h_mid
        rw [hx_kill, h_mid, sub_self, add_zero, sub_zero]

/-- Defect identity $(1 - a c) - (1 - a c) y (1 - a c) =
a c d \alpha (b d)^3 \alpha^\pi u^2 b a c$ for the candidate g-Drazin inverse $y$. -/
theorem one_sub_defect_eq {a b c d : R}
    (hb2 : b * (a * c) ^ 2 = b * (d * b) * (a * c))
    (hb3 : b * (a * c) ^ 2 = b * (d * b) ^ 2)
    (hc2 : c * (a * c) ^ 2 = c * (d * b) * (a * c))
    (hc3 : c * (a * c) ^ 2 = c * (d * b) ^ 2)
    (hα : IsGDrazinInvertible (1 - b * d)) :
    (1 - a * c) - (1 - a * c) * gDrazinCandidate a b c d * (1 - a * c) =
      a * c * d * (1 - b * d) * (b * d) ^ 3 * gDrazinSpectralIdempotent (1 - b * d) *
        gDrazinPolyUnit b d ^ 2 * b * a * c := by
  let α : R := 1 - b * d
  let p : R := gDrazinSpectralIdempotent α
  let u : R := gDrazinPolyUnit b d
  let y : R := gDrazinCandidate a b c d
  have hyβy : IsIdempotentElem (y * (1 - a * c)) := by
    rw [IsIdempotentElem, ← mul_assoc (y * (1 - a * c)) y (1 - a * c),
      gDrazin_candidate_idemp hb2 hb3 hc2 hα]
  have hidem : (1 - y * (1 - a * c)) * (1 - y * (1 - a * c)) = 1 - y * (1 - a * c) :=
    hyβy.one_sub.eq
  have h1my : 1 - y * (1 - a * c) = a * c * d * p * u * b * a * c := by
    rw [gDrazin_candidate_mul_one_sub hb2 hc2 hα, sub_sub_cancel]
  have hp_idem : p * p = p := (isIdempotentElem_gDrazinSpectralIdempotent α).eq
  have hpu : Commute p u :=
    (gDrazinPolyUnit_mem_bicommutant b d p (commute_gDrazinSpectralIdempotent α).symm).symm
  have hu_bd : Commute u ((b * d) ^ 3) :=
    gDrazinPolyUnit_mem_bicommutant b d ((b * d) ^ 3) ((commute_one_sub_self (b * d)).pow_left 3)
  have hcomm : Commute (p * u) ((b * d) ^ 3) :=
    (commute_gDrazinSpectralIdempotent_of_commute
      ((commute_one_sub_self (b * d)).pow_left 3)).mul_left hu_bd
  have hleft : (1 - a * c) * a * c * d * (b * d) ^ 3 = a * c * d * α * (b * d) ^ 3 := by
    calc (1 - a * c) * a * c * d * (b * d) ^ 3
        = ((1 - a * c) * (a * c) ^ 3) * a * c * d := by
          rw [mul_assoc (1 - a * c) a c, mul_assoc (1 - a * c) (a * c) d,
            mul_assoc (1 - a * c) (a * c * d) ((b * d) ^ 3), acd_mul_bd_cube hb3 hc2]
          noncomm_ring
      _ = a * c * d * α * (b * d) ^ 3 := by
          rw [one_sub_mul_ac_cube hc2 hc3]
          calc a * c * d * (1 - b * d) * b * a * c * a * c * d
              = a * c * d * α * (b * a * c * a * c * d) := by dsimp [α]; noncomm_ring
            _ = a * c * d * α * (b * d) ^ 3 := by rw [bac_mul_ac_sq_mul_d hb3]
  have hpu2 : p * u * p * u = p * u ^ 2 := by
    calc p * u * p * u = (p * p) * (u * u) := by rw [mul_assoc p u p, ← hpu.eq]; noncomm_ring
      _ = p * u ^ 2 := by rw [hp_idem, sq u]
  calc (1 - a * c) - (1 - a * c) * y * (1 - a * c)
      = (1 - a * c) * (1 - y * (1 - a * c)) := by noncomm_ring
    _ = (1 - a * c) * ((1 - y * (1 - a * c)) * (1 - y * (1 - a * c))) := by rw [hidem]
    _ = ((1 - a * c) * a * c * d * (b * d) ^ 3) * (p * u * p * u) * b * a * c := by
        rw [h1my]
        calc (1 - a * c) * ((a * c * d * p * u * b * a * c) * (a * c * d * p * u * b * a * c))
            = (1 - a * c) * a * c * d * (p * u) * (b * a * c * a * c * d) * (p * u) *
                b * a * c := by noncomm_ring
          _ = (1 - a * c) * a * c * d * ((p * u) * (b * d) ^ 3) * (p * u) * b * a * c := by
              rw [bac_mul_ac_sq_mul_d hb3]; noncomm_ring
          _ = ((1 - a * c) * a * c * d * (b * d) ^ 3) * (p * u * p * u) * b * a * c := by
              rw [hcomm.eq]; noncomm_ring
    _ = a * c * d * α * (b * d) ^ 3 * p * u ^ 2 * b * a * c := by rw [hleft, hpu2]; noncomm_ring

private lemma one_sub_defect_isRingQuasinilpotent {a b c d : R}
    (hb2 : b * (a * c) ^ 2 = b * (d * b) * (a * c))
    (hb3 : b * (a * c) ^ 2 = b * (d * b) ^ 2)
    (hc2 : c * (a * c) ^ 2 = c * (d * b) * (a * c))
    (hc3 : c * (a * c) ^ 2 = c * (d * b) ^ 2)
    (hα : IsGDrazinInvertible (1 - b * d)) :
    IsRingQuasinilpotent
      ((1 - a * c) - (1 - a * c) * gDrazinCandidate a b c d * (1 - a * c)) := by
  rw [one_sub_defect_eq hb2 hb3 hc2 hc3 hα]
  refine isRingQuasinilpotent_iff.mpr fun z hz ↦ ?_
  let α : R := 1 - b * d
  let p : R := gDrazinSpectralIdempotent α
  let u : R := gDrazinPolyUnit b d
  let m : R := a * c * d * α * (b * d) ^ 3 * p * u ^ 2 * b * a * c
  have hp_abs2 : p = (b * d) ^ 6 * p * u ^ 2 := (spectral_idempotent_poly_unit_absorption hα).2
  have hbd_α : Commute (b * d) α := commute_one_sub_self (b * d)
  have hu_α : Commute u α := gDrazinPolyUnit_mem_bicommutant b d α (self_mem_commutant α)
  have hpu : Commute p u :=
    (gDrazinPolyUnit_mem_bicommutant b d p (commute_gDrazinSpectralIdempotent α).symm).symm
  let r : R := b * a * c * z * a * c * d * (b * d) ^ 3
  have hr_comm : Commute r (α * p) := by
    rw [Commute, SemiconjBy]
    have hp_rw : α * p = α * (b * d) ^ 6 * p * u ^ 2 := by
      conv_lhs => rw [hp_abs2]
      noncomm_ring
    have h1 : r * (α * p) = b * a * c * (z * m) * a * c * d * (b * d) ^ 3 := by
      have hcomm_α_bd6 : α * (b * d) ^ 6 = (b * d) ^ 3 * α * (b * d) ^ 3 := by
        rw [show (6 : ℕ) = 3 + 3 from rfl, pow_add (b * d) 3 3,
          ← mul_assoc α ((b * d) ^ 3) ((b * d) ^ 3), (hbd_α.pow_left 3).symm.eq]
      have hcomm_pu2_bd3 : Commute (p * u ^ 2) ((b * d) ^ 3) :=
        (commute_gDrazinSpectralIdempotent_of_commute
          ((commute_one_sub_self (b * d)).pow_left 3)).mul_left
          ((gDrazinPolyUnit_mem_bicommutant b d ((b * d) ^ 3)
            ((commute_one_sub_self (b * d)).pow_left 3)).pow_left 2)
      have hbd6 : (b * d) ^ 6 = (b * a * c * a * c * d) * (b * d) ^ 3 := by
        rw [bac_mul_ac_sq_mul_d hb3, ← pow_add]
      calc r * (α * p)
          = b * a * c * z * a * c * d * ((b * d) ^ 3 * (α * (b * d) ^ 6 * p * u ^ 2)) := by
            dsimp [r]; rw [hp_rw]; simp only [mul_assoc]
        _ = b * a * c * z * a * c * d * ((b * d) ^ 6 * α * (p * u ^ 2) * (b * d) ^ 3) := by
            rw [hcomm_α_bd6]; simp only [← mul_assoc]
            rw [show (6 : ℕ) = 3 + 3 from rfl, pow_add (b * d) 3 3]; simp only [mul_assoc]
            rw [hcomm_pu2_bd3.symm.eq]; simp only [mul_assoc]
        _ = b * a * c * z * (a * c * d * α * (b * d) ^ 3 * p * u ^ 2) * (b * d) ^ 6 := by
            rw [(hbd_α.pow_left 6).eq, show (6 : ℕ) = 3 + 3 from rfl, pow_add (b * d) 3 3]
            simp only [mul_assoc]; rw [← mul_assoc p (u ^ 2) ((b * d) ^ 3), hcomm_pu2_bd3.eq]
            simp only [← mul_assoc]
            rw [mul_assoc _ ((b * d) ^ 3) p, mul_assoc _ ((b * d) ^ 3 * p) (u ^ 2),
              mul_assoc ((b * d) ^ 3) p (u ^ 2), hcomm_pu2_bd3.symm.eq]
            simp only [← mul_assoc]
            rw [mul_assoc _ ((b * d) ^ 3) p, mul_assoc _ ((b * d) ^ 3 * p) (u ^ 2),
              mul_assoc ((b * d) ^ 3) p (u ^ 2), hcomm_pu2_bd3.symm.eq]; simp only [mul_assoc]
        _ = b * a * c * (z * m) * a * c * d * (b * d) ^ 3 := by
            rw [hbd6]; dsimp [m]; noncomm_ring
    have h2 : (α * p) * r = b * a * c * (m * z) * a * c * d * (b * d) ^ 3 := by
      have hcomm1 : Commute (α * (b * d) ^ 3) (b * a * c * a * c * d) :=
        (Commute.sub_left (Commute.one_left _) (commute_bacacd_bd hb3).symm).mul_left
          (((commute_bacacd_bd hb3).pow_right 3).symm)
      have hbd6 : (b * d) ^ 6 = (b * d) ^ 3 * (b * a * c * a * c * d) := by
        rw [bac_mul_ac_sq_mul_d hb3, ← pow_add]
      calc (α * p) * r
          = ((α * (b * d) ^ 3) * (b * a * c * a * c * d)) * p * u ^ 2 *
              (b * a * c * z * a * c * d * (b * d) ^ 3) := by
            dsimp [r]; rw [hp_rw, hbd6]; noncomm_ring
        _ = b * a * c * (m * z) * a * c * d * (b * d) ^ 3 := by
            rw [hcomm1.eq]; dsimp [m]; noncomm_ring
    rw [h1, h2, hz.eq]
  have hr_u2 : Commute (r * u ^ 2) (α * p) :=
    hr_comm.mul_left ((hu_α.pow_left 2).mul_right (hpu.symm.pow_left 2))
  have hu_add : IsUnit (1 + (α * p) * (r * u ^ 2)) :=
    hα.isRingQuasinilpotent_mul_gDrazinSpectralIdempotent.isUnit_one_add hr_u2
  have hrew : 1 + m * z =
      1 + (a * c * d * α * (b * d) ^ 3 * p * u ^ 2) * (b * a * c * z) := by
    dsimp [m]; noncomm_ring
  rw [hrew, isUnit_one_add_mul_comm_iff]
  have hpα : Commute p α := (commute_gDrazinSpectralIdempotent α).symm
  have hcomm_inner : Commute α ((b * d) ^ 3 * p * u ^ 2) :=
    ((hbd_α.symm.pow_right 3).mul_right hpα.symm).mul_right (hu_α.symm.pow_right 2)
  have hu2_αp : Commute (u ^ 2) (α * p) :=
    (hu_α.pow_left 2).mul_right (hpu.symm.pow_left 2)
  have hrew2 : 1 + (b * a * c * z) * (a * c * d * α * (b * d) ^ 3 * p * u ^ 2) =
      1 + (α * p) * (r * u ^ 2) := by
    rw [hr_u2.symm.eq]; dsimp [r]
    calc 1 + b * a * c * z * (a * c * d * α * (b * d) ^ 3 * p * u ^ 2)
        = 1 + b * a * c * z * a * c * d * (((b * d) ^ 3 * p * u ^ 2) * α) := by
          rw [← hcomm_inner.eq]; noncomm_ring
      _ = 1 + (b * a * c * z * a * c * d * (b * d) ^ 3 * u ^ 2) * (α * p) := by
          rw [mul_assoc ((b * d) ^ 3) p (u ^ 2), mul_assoc ((b * d) ^ 3) (p * u ^ 2) α,
            (hpα.mul_left (hu_α.pow_left 2)).eq, ← mul_assoc α p (u ^ 2), hu2_αp.symm.eq]
          noncomm_ring
  rwa [hrew2]

private lemma commute_double_commutant_probe {a b c d s : R}
    (hb2 : b * (a * c) ^ 2 = b * (d * b) * (a * c))
    (hc1 : c * (a * c) ^ 2 = c * (a * c) * (d * b))
    (hs : Commute s (a * c)) :
    Commute (b * a * c * s * (a * c) ^ 2 * d) (1 - b * d) := by
  refine (Commute.one_right _).sub_right ?_
  rw [Commute, SemiconjBy]
  have h1 : (b * a * c * s * (a * c) ^ 2 * d) * (b * d) = b * a * c * s * (a * c) ^ 3 * d := by
    calc (b * a * c * s * (a * c) ^ 2 * d) * (b * d)
        = b * a * c * s * ((a * c) ^ 2 * d * b) * d := by noncomm_ring
      _ = b * a * c * s * (a * c) ^ 3 * d := by rw [← ac_cube_eq_ac_sq_mul_db hc1]
  have h2 : (b * d) * (b * a * c * s * (a * c) ^ 2 * d) = b * a * c * s * (a * c) ^ 3 * d := by
    calc (b * d) * (b * a * c * s * (a * c) ^ 2 * d)
        = (b * (d * b) * (a * c)) * s * (a * c) ^ 2 * d := by noncomm_ring
      _ = b * a * c * (a * c * s) * (a * c) ^ 2 * d := by
          rw [← hb2, sq (a * c)]; noncomm_ring
      _ = b * a * c * s * (a * c) ^ 3 * d := by
          rw [hs.symm.eq, pow_succ' (a * c) 2]; noncomm_ring
  exact h1.trans h2.symm

private lemma commute_pow_four_middle_of_bicommutant {a b c d s z : R}
    (hb2 : b * (a * c) ^ 2 = b * (d * b) * (a * c))
    (hc1 : c * (a * c) ^ 2 = c * (a * c) * (d * b))
    (hc2 : c * (a * c) ^ 2 = c * (d * b) * (a * c))
    (hc3 : c * (a * c) ^ 2 = c * (d * b) ^ 2)
    (hs : Commute s (a * c))
    (hz_bic : z ∈ bicommutant (1 - b * d)) :
    Commute s ((a * c) ^ 4 * (a * c * d * z * b * a * c)) := by
  let W : R := b * a * c * s * (a * c) ^ 2 * d
  have hW : Commute z W := hz_bic W (commute_double_commutant_probe hb2 hc1 hs)
  have hz_bd : Commute z (b * d) := commute_of_commute_one_sub (hz_bic _ (self_mem_commutant _))
  have h_left : a * c * d * W = s * (a * c) ^ 5 * d := by
    calc a * c * d * W
        = (a * c * d * b * a * c) * s * (a * c) ^ 2 * d := by dsimp [W]; noncomm_ring
      _ = ((a * c) ^ 3 * s) * (a * c) ^ 2 * d := by rw [← ac_cube_eq_ac_mul_db_mul_ac hc2]
      _ = s * ((a * c) ^ 3 * (a * c) ^ 2) * d := by rw [(hs.pow_right 3).symm.eq]; noncomm_ring
      _ = s * (a * c) ^ 5 * d := by rw [← pow_add]
  have h_right : W * b * a * c = b * (a * c) ^ 5 * s := by
    calc W * b * a * c
        = b * a * c * s * ((a * c) ^ 2 * d * b) * (a * c) := by dsimp [W]; noncomm_ring
      _ = b * a * c * (s * ((a * c) ^ 3 * (a * c))) := by
          rw [← ac_cube_eq_ac_sq_mul_db hc1]; noncomm_ring
      _ = b * ((a * c) * (a * c) ^ 4) * s := by
          rw [← pow_succ (a * c) 3, (hs.pow_right 4).eq]; noncomm_ring
      _ = b * (a * c) ^ 5 * s := by rw [← pow_succ' (a * c) 4]
  rw [Commute, SemiconjBy]
  calc s * ((a * c) ^ 4 * (a * c * d * z * b * a * c))
      = (s * (a * c) ^ 4) * (a * c) * d * z * b * a * c := by noncomm_ring
    _ = (s * (a * c) ^ 5 * d) * z * b * a * c := by
        rw [(hs.pow_right 4).eq, mul_assoc ((a * c) ^ 4) s (a * c), hs.eq,
          ← mul_assoc ((a * c) ^ 4) (a * c) s, ← pow_succ (a * c) 4,
          (hs.pow_right 5).symm.eq]
    _ = a * c * d * (W * z) * b * a * c := by rw [← h_left]; noncomm_ring
    _ = a * c * d * z * (W * b * a * c) := by rw [hW.symm.eq]; noncomm_ring
    _ = a * c * d * (z * (b * d) ^ 4) * b * a * c * s := by
        rw [h_right, ← bd_pow_mul_bac hb2 4]; noncomm_ring
    _ = (a * c * d * (b * d) ^ 4) * z * b * a * c * s := by
        rw [(hz_bd.pow_right 4).eq]; noncomm_ring
    _ = ((a * c) ^ 4 * (a * c * d * z * b * a * c)) * s := by
        rw [acd_mul_bd_pow_four hc3]; simp only [mul_assoc]

private lemma gDrazin_candidate_mem_bicommutant {a b c d : R}
    (hb2 : b * (a * c) ^ 2 = b * (d * b) * (a * c))
    (hb3 : b * (a * c) ^ 2 = b * (d * b) ^ 2)
    (hc1 : c * (a * c) ^ 2 = c * (a * c) * (d * b))
    (hc2 : c * (a * c) ^ 2 = c * (d * b) * (a * c))
    (hc3 : c * (a * c) ^ 2 = c * (d * b) ^ 2)
    (hα : IsGDrazinInvertible (1 - b * d)) :
    gDrazinCandidate a b c d ∈ bicommutant (1 - a * c) := by
  intro s hsβ
  rw [mem_commutant_iff] at hsβ
  let α : R := 1 - b * d
  let p : R := gDrazinSpectralIdempotent α
  let x : R := gDrazinInverse α
  let q : R := 1 + b * d + (b * d) ^ 2
  let u : R := gDrazinPolyUnit b d
  have hs : Commute s (a * c) := commute_of_commute_one_sub hsβ
  have hqp_comm : Commute s (1 + a * c + (a * c) ^ 2) :=
    ((Commute.one_right s).add_right hs).add_right (hs.pow_right 2)
  have hbd_bic : b * d ∈ bicommutant α := by
    have heq : b * d = 1 - α := by dsimp [α]; rw [sub_sub_cancel]
    rw [heq]; exact sub_mem_bicommutant (one_mem_bicommutant α) (self_mem_bicommutant α)
  have hp_bic : p ∈ bicommutant α := gDrazinSpectralIdempotent_mem_bicommutant α
  have hx_bic : x ∈ bicommutant α := gDrazinInverse_mem_bicommutant α
  have hu_bic : u ∈ bicommutant α := gDrazinPolyUnit_mem_bicommutant b d
  have hq_bic : q ∈ bicommutant α :=
    add_mem_bicommutant (add_mem_bicommutant (one_mem_bicommutant α) hbd_bic)
      (pow_mem_bicommutant hbd_bic 2)
  have hp_abs2 : p = (b * d) ^ 6 * p * u ^ 2 := (spectral_idempotent_poly_unit_absorption hα).2
  have hp_r_comm : ∀ r ∈ bicommutant α, Commute s (a * c * d * p * r * b * a * c) := by
    intro r hr
    let z : R := (b * d) ^ 2 * p * u ^ 2 * r
    have hz_bic : z ∈ bicommutant α :=
      mul_mem_bicommutant (mul_mem_bicommutant
        (mul_mem_bicommutant (pow_mem_bicommutant hbd_bic 2) hp_bic)
        (pow_mem_bicommutant hu_bic 2)) hr
    have hrew : a * c * d * p * r * b * a * c = (a * c) ^ 4 * (a * c * d * z * b * a * c) := by
      calc a * c * d * p * r * b * a * c
          = (a * c * d * (b * d) ^ 4) * ((b * d) ^ 2 * p * u ^ 2 * r) * b * a * c := by
            conv_lhs => rw [hp_abs2]
            rw [show (6 : ℕ) = 4 + 2 from rfl, pow_add (b * d) 4 2]; noncomm_ring
        _ = (a * c) ^ 4 * (a * c * d * z * b * a * c) := by
            rw [acd_mul_bd_pow_four hc3]; dsimp [z]; noncomm_ring
    rw [hrew]; exact commute_pow_four_middle_of_bicommutant hb2 hc1 hc2 hc3 hs hz_bic
  have hclaim2 : Commute s (a * c * d * p * u * b * a * c * (1 + a * c + (a * c) ^ 2)) :=
    (hp_r_comm u hu_bic).mul_right hqp_comm
  let C : R := (a * c) ^ 3 * (1 + a * c + (a * c) ^ 2)
  let D : R := a * c * d * p * q * b * a * c
  let A1 : R := a * c * d * x * b * a * c
  have hx_step : A1 = C - D + (a * c) ^ 3 * A1 := by
    have hq_term : a * c * d * (q * b * a * c) = C := by
      calc a * c * d * (q * b * a * c) = (a * c * d * b * a * c) * (1 + a * c + (a * c) ^ 2) := by
            rw [← bac_mul_quad_poly hb2]; noncomm_ring
        _ = C := by rw [← ac_cube_eq_ac_mul_db_mul_ac hc2]
    have hbd3_term : a * c * d * ((b * d) ^ 3 * x) * b * a * c = (a * c) ^ 3 * A1 := by
      calc a * c * d * ((b * d) ^ 3 * x) * b * a * c
          = (a * c * d * (b * d) ^ 3) * x * b * a * c := by noncomm_ring
        _ = (a * c) ^ 3 * A1 := by rw [acd_mul_bd_cube hb3 hc2]; dsimp [A1]; noncomm_ring
    calc A1 = a * c * d * ((1 - p) * q + (b * d) ^ 3 * x) * b * a * c := by
          conv_lhs => dsimp [A1, x]; rw [gDrazinInverse_decomp_cube b d]
      _ = C - D + (a * c) ^ 3 * A1 := by
          rw [← hq_term, ← hbd3_term]; dsimp [D]; noncomm_ring
  have hA1_exp : A1 = (C + (a * c) ^ 3 * C) - (D + (a * c) ^ 3 * D) +
      (a * c) ^ 2 * ((a * c) ^ 4 * A1) := by
    have hp6 : (a * c) ^ 3 * (a * c) ^ 3 = (a * c) ^ 2 * (a * c) ^ 4 := by
      rw [← pow_add, ← pow_add]
    calc A1 = C - D + (a * c) ^ 3 * (C - D + (a * c) ^ 3 * A1) := by
          conv_lhs => rw [hx_step]; rw [hx_step]
      _ = C + (a * c) ^ 3 * C - (D + (a * c) ^ 3 * D) +
            ((a * c) ^ 3 * (a * c) ^ 3) * A1 := by noncomm_ring
      _ = (C + (a * c) ^ 3 * C) - (D + (a * c) ^ 3 * D) +
            (a * c) ^ 2 * ((a * c) ^ 4 * A1) := by rw [hp6]; noncomm_ring
  have hC_comm : Commute s (C + (a * c) ^ 3 * C) :=
    ((hs.pow_right 3).mul_right hqp_comm).add_right
      ((hs.pow_right 3).mul_right ((hs.pow_right 3).mul_right hqp_comm))
  have hD_comm : Commute s (D + (a * c) ^ 3 * D) :=
    (hp_r_comm q hq_bic).add_right ((hs.pow_right 3).mul_right (hp_r_comm q hq_bic))
  have hclaim1 : Commute s A1 := by
    rw [hA1_exp]
    exact (hC_comm.sub_right hD_comm).add_right
      ((hs.pow_right 2).mul_right
        (commute_pow_four_middle_of_bicommutant hb2 hc1 hc2 hc3 hs hx_bic))
  have hy_eq : gDrazinCandidate a b c d = (1 + a * c + (a * c) ^ 2) -
      a * c * d * p * u * b * a * c * (1 + a * c + (a * c) ^ 2) + A1 := by
    dsimp [gDrazinCandidate, A1]; rw [sub_mul, one_mul]
  rw [hy_eq]; exact ((hqp_comm.sub_right hclaim2).add_right hclaim1).symm

private lemma isGDrazinInverseOf_one_sub_of_cubic_relations {a b c d : R}
    (hb2 : b * (a * c) ^ 2 = b * (d * b) * (a * c))
    (hb3 : b * (a * c) ^ 2 = b * (d * b) ^ 2)
    (hc1 : c * (a * c) ^ 2 = c * (a * c) * (d * b))
    (hc2 : c * (a * c) ^ 2 = c * (d * b) * (a * c))
    (hc3 : c * (a * c) ^ 2 = c * (d * b) ^ 2)
    (hα : IsGDrazinInvertible (1 - b * d)) :
    IsGDrazinInverseOf (1 - a * c) (gDrazinCandidate a b c d) := by
  have hyβy := gDrazin_candidate_idemp hb2 hb3 hc2 hα
  have hy_bic := gDrazin_candidate_mem_bicommutant hb2 hb3 hc1 hc2 hc3 hα
  have hcomm : Commute (1 - a * c) (gDrazinCandidate a b c d) :=
    commute_self_of_mem_bicommutant hy_bic
  have hqnil : IsRingQuasinilpotent
      ((1 - a * c) - (1 - a * c) ^ 2 * gDrazinCandidate a b c d) := by
    have hsq : (1 - a * c) ^ 2 * gDrazinCandidate a b c d =
        (1 - a * c) * gDrazinCandidate a b c d * (1 - a * c) := by
      calc (1 - a * c) ^ 2 * gDrazinCandidate a b c d
          = (1 - a * c) * ((1 - a * c) * gDrazinCandidate a b c d) := by noncomm_ring
        _ = (1 - a * c) * (gDrazinCandidate a b c d * (1 - a * c)) := by rw [hcomm.eq]
        _ = (1 - a * c) * gDrazinCandidate a b c d * (1 - a * c) := by noncomm_ring
    rw [hsq]; exact one_sub_defect_isRingQuasinilpotent hb2 hb3 hc2 hc3 hα
  exact ⟨hyβy.symm, hy_bic, hqnil⟩

/-- Under the five cubic relations $b(ac)^2 = b(db)(ac) = b(db)^2$ and
$c(ac)^2 = c(ac)(db) = c(db)(ac) = c(db)^2$, if $1 - b d \in R^d$, then $1 - a c \in R^d$. -/
theorem isGDrazinInvertible_one_sub_of_cubic_relations {a b c d : R}
    (hb2 : b * (a * c) ^ 2 = b * (d * b) * (a * c))
    (hb3 : b * (a * c) ^ 2 = b * (d * b) ^ 2)
    (hc1 : c * (a * c) ^ 2 = c * (a * c) * (d * b))
    (hc2 : c * (a * c) ^ 2 = c * (d * b) * (a * c))
    (hc3 : c * (a * c) ^ 2 = c * (d * b) ^ 2)
    (hα : IsGDrazinInvertible (1 - b * d)) :
    IsGDrazinInvertible (1 - a * c) :=
  ⟨_, isGDrazinInverseOf_one_sub_of_cubic_relations hb2 hb3 hc1 hc2 hc3 hα⟩

/-- Under the five cubic relations $b(ac)^2 = b(db)(ac) = b(db)^2$ and
$c(ac)^2 = c(ac)(db) = c(db)(ac) = c(db)^2$, if $\alpha = 1 - b d \in R^d$, then
$(1 - a c)^d = (1 - a c d \alpha^\pi (1 - \alpha \alpha^\pi (1 + b d + (b d)^2))^{-1} b a c)
(1 + a c + (a c)^2) + a c d \alpha^d b a c$. -/
theorem gDrazinInverse_one_sub_eq_of_cubic_relations {a b c d : R}
    (hb2 : b * (a * c) ^ 2 = b * (d * b) * (a * c))
    (hb3 : b * (a * c) ^ 2 = b * (d * b) ^ 2)
    (hc1 : c * (a * c) ^ 2 = c * (a * c) * (d * b))
    (hc2 : c * (a * c) ^ 2 = c * (d * b) * (a * c))
    (hc3 : c * (a * c) ^ 2 = c * (d * b) ^ 2)
    (hα : IsGDrazinInvertible (1 - b * d)) :
    let α : R := 1 - b * d
    let p : R := gDrazinSpectralIdempotent α
    let w : R := 1 - α * p * (1 + b * d + (b * d) ^ 2)
    gDrazinInverse (1 - a * c) =
      (1 - a * c * d * p * Ring.inverse w * b * a * c) * (1 + a * c + (a * c) ^ 2) +
        a * c * d * gDrazinInverse α * b * a * c :=
  (isGDrazinInverseOf_one_sub_of_cubic_relations hb2 hb3 hc1 hc2 hc3 hα).eq_gDrazinInverse.symm

/-- **Jacobson's lemma for generalized Drazin inverses**: in any unital ring $R$,
$1 - x y \in R^d$ if and only if $1 - y x \in R^d$. -/
theorem isGDrazinInvertible_one_sub_mul_comm (x y : R) :
    IsGDrazinInvertible (1 - x * y) ↔ IsGDrazinInvertible (1 - y * x) := by
  have fwd : ∀ u v : R, IsGDrazinInvertible (1 - v * u) → IsGDrazinInvertible (1 - u * v) :=
    fun u v h ↦ isGDrazinInvertible_one_sub_of_cubic_relations
      (by simp [sq, mul_assoc]) rfl
      (by simp [sq, mul_assoc]) (by simp [sq, mul_assoc]) rfl h
  exact ⟨fwd y x, fwd x y⟩

/-- **Generalized Jacobson's lemma for generalized Drazin inverses**: under the six cubic
relations $b(ac)^2 = b(ac)(db) = b(db)(ac) = b(db)^2$ and
$c(ac)^2 = c(ac)(db) = c(db)(ac) = c(db)^2$, $1 - b d \in R^d$ if and only if
$1 - a c \in R^d$. -/
theorem isGDrazinInvertible_one_sub_iff_of_cubic_relations {a b c d : R}
    (hb1 : b * (a * c) ^ 2 = b * (a * c) * (d * b))
    (hb2 : b * (a * c) ^ 2 = b * (d * b) * (a * c))
    (hb3 : b * (a * c) ^ 2 = b * (d * b) ^ 2)
    (hc1 : c * (a * c) ^ 2 = c * (a * c) * (d * b))
    (hc2 : c * (a * c) ^ 2 = c * (d * b) * (a * c))
    (hc3 : c * (a * c) ^ 2 = c * (d * b) ^ 2) :
    IsGDrazinInvertible (1 - b * d) ↔ IsGDrazinInvertible (1 - a * c) := by
  refine ⟨isGDrazinInvertible_one_sub_of_cubic_relations hb2 hb3 hc1 hc2 hc3, fun hac ↦ ?_⟩
  obtain ⟨hb1', hb2', hb3', hc1', hc2', hc3'⟩ :=
    cubic_relations_symm hb1 hb2 hb3 hc1 hc2 hc3
  have hca : IsGDrazinInvertible (1 - c * a) := (isGDrazinInvertible_one_sub_mul_comm a c).mp hac
  have hdb : IsGDrazinInvertible (1 - d * b) :=
    isGDrazinInvertible_one_sub_of_cubic_relations hb2' hb3' hc1' hc2' hc3' hca
  exact (isGDrazinInvertible_one_sub_mul_comm d b).mp hdb

end GDrazinCubic

/-! ### 3. Two-step and three-element specializations -/

section Specializations

variable {R : Type*} [Ring R]

private lemma cubic_of_two_step {a b c d : R}
    (hb : b * a * c = b * d * b) (hc : c * a * c = c * d * b) :
    b * (a * c) ^ 2 = b * (a * c) * (d * b) ∧
    b * (a * c) ^ 2 = b * (d * b) * (a * c) ∧
    b * (a * c) ^ 2 = b * (d * b) ^ 2 ∧
    c * (a * c) ^ 2 = c * (a * c) * (d * b) ∧
    c * (a * c) ^ 2 = c * (d * b) * (a * c) ∧
    c * (a * c) ^ 2 = c * (d * b) ^ 2 := by
  have hb2 : b * (a * c) ^ 2 = b * (d * b) * (a * c) := by
    rw [sq (a * c)]; simp only [← mul_assoc]; rw [hb]
  have hb3 : b * (a * c) ^ 2 = b * (d * b) ^ 2 := by
    rw [hb2, sq (d * b), mul_assoc b (d * b) (a * c), mul_assoc d b (a * c),
      ← mul_assoc b a c, hb]; simp only [mul_assoc]
  have hb1 : b * (a * c) ^ 2 = b * (a * c) * (d * b) := by
    rw [hb3, sq (d * b)]; simp only [← mul_assoc]; rw [← hb]
  have hc2 : c * (a * c) ^ 2 = c * (d * b) * (a * c) := by
    rw [sq (a * c)]; simp only [← mul_assoc]; rw [hc]
  have hc3 : c * (a * c) ^ 2 = c * (d * b) ^ 2 := by
    rw [hc2, sq (d * b), mul_assoc c (d * b) (a * c), mul_assoc d b (a * c),
      ← mul_assoc b a c, hb]; simp only [mul_assoc]
  have hc1 : c * (a * c) ^ 2 = c * (a * c) * (d * b) := by
    rw [hc3, sq (d * b)]; simp only [← mul_assoc]; rw [← hc]
  exact ⟨hb1, hb2, hb3, hc1, hc2, hc3⟩

/-- Under the two-step relations $b a c = b d b$ and $c a c = c d b$, $1 - b d \in R^d$ if and
only if $1 - a c \in R^d$. -/
theorem isGDrazinInvertible_one_sub_iff_of_two_step_relations {a b c d : R}
    (hb : b * a * c = b * d * b) (hc : c * a * c = c * d * b) :
    IsGDrazinInvertible (1 - b * d) ↔ IsGDrazinInvertible (1 - a * c) := by
  obtain ⟨hb1, hb2, hb3, hc1, hc2, hc3⟩ := cubic_of_two_step hb hc
  exact isGDrazinInvertible_one_sub_iff_of_cubic_relations hb1 hb2 hb3 hc1 hc2 hc3

/-- Under the two-step relations $b a c = b d b$ and $c a c = c d b$, if $\alpha = 1 - b d \in R^d$,
then
$(1 - a c)^d = (1 - a c d \alpha^\pi (1 - \alpha \alpha^\pi (1 + b d + (b d)^2))^{-1} b a c)
(1 + a c + (a c)^2) + a c d \alpha^d b a c$. -/
theorem gDrazinInverse_one_sub_eq_of_two_step_relations {a b c d : R}
    (hb : b * a * c = b * d * b) (hc : c * a * c = c * d * b)
    (hα : IsGDrazinInvertible (1 - b * d)) :
    let α : R := 1 - b * d
    let p : R := gDrazinSpectralIdempotent α
    let w : R := 1 - α * p * (1 + b * d + (b * d) ^ 2)
    gDrazinInverse (1 - a * c) =
      (1 - a * c * d * p * Ring.inverse w * b * a * c) * (1 + a * c + (a * c) ^ 2) +
        a * c * d * gDrazinInverse α * b * a * c := by
  obtain ⟨_, hb2, hb3, hc1, hc2, hc3⟩ := cubic_of_two_step hb hc
  exact gDrazinInverse_one_sub_eq_of_cubic_relations hb2 hb3 hc1 hc2 hc3 hα

/-- Candidate formula for $(1 - u v)^d$ in Zhuang--Chen--Cui's Jacobson lemma. -/
noncomputable def gDrazinMulCommCandidate (u v : R) : R :=
  let γ : R := 1 - v * u
  let p₀ : R := gDrazinSpectralIdempotent γ
  1 + u * gDrazinInverse γ * v - u * p₀ * Ring.inverse (1 - γ * p₀) * v

/-- Definitional unfolding of `gDrazinMulCommCandidate`. -/
theorem gDrazinMulCommCandidate_def (u v : R) :
    gDrazinMulCommCandidate u v =
      1 + u * gDrazinInverse (1 - v * u) * v -
        u * gDrazinSpectralIdempotent (1 - v * u) *
          Ring.inverse (1 - (1 - v * u) * gDrazinSpectralIdempotent (1 - v * u)) * v := rfl

/-- Right multiplication of `gDrazinMulCommCandidate u v` by $1 - u v$. -/
theorem gDrazinMulCommCandidate_mul_one_sub {u v : R}
    (hu : IsGDrazinInvertible (1 - v * u)) :
    let γ : R := 1 - v * u
    let p₀ : R := gDrazinSpectralIdempotent γ
    gDrazinMulCommCandidate u v * (1 - u * v) =
      1 - u * p₀ * Ring.inverse (1 - γ * p₀) * v := by
  intro γ p₀
  let z₀ : R := Ring.inverse (1 - γ * p₀)
  have hz₀_unit : IsUnit (1 - γ * p₀) := by
    simpa only [mul_one] using
      hu.isRingQuasinilpotent_mul_gDrazinSpectralIdempotent.isUnit_one_sub (Commute.one_left _)
  have hp_idem : p₀ * p₀ = p₀ := (isIdempotentElem_gDrazinSpectralIdempotent γ).eq
  have hpγ : Commute p₀ γ := (commute_gDrazinSpectralIdempotent γ).symm
  have hz₀_bic : z₀ ∈ bicommutant γ :=
    ringInverse_one_sub_mul_spectralIdempotent_mem_bicommutant γ
  have hγz₀ : Commute γ z₀ := commute_self_of_mem_bicommutant hz₀_bic
  have hvu : v * (1 - u * v) = γ * v := by dsimp [γ]; noncomm_ring
  have hpz_id : p₀ + p₀ * z₀ * γ = p₀ * z₀ := by
    calc p₀ + p₀ * z₀ * γ
        = p₀ * ((1 - γ * p₀) * z₀) + p₀ * (γ * z₀) := by
          rw [Ring.mul_inverse_cancel _ hz₀_unit, mul_one, mul_assoc p₀ z₀ γ, hγz₀.eq]
      _ = p₀ * z₀ - (p₀ * (γ * p₀)) * z₀ + p₀ * (γ * z₀) := by noncomm_ring
      _ = p₀ * z₀ - ((p₀ * p₀) * γ) * z₀ + p₀ * (γ * z₀) := by
          rw [hpγ.symm.eq]; noncomm_ring
      _ = p₀ * z₀ := by rw [hp_idem]; noncomm_ring
  have hx₀γ : gDrazinInverse γ * γ = 1 - p₀ := by
    rw [show p₀ = 1 - gDrazinInverse γ * γ from (one_sub_gDrazinInverse_mul_eq γ).symm,
      sub_sub_cancel]
  dsimp [gDrazinMulCommCandidate]
  calc (1 + u * gDrazinInverse γ * v - u * p₀ * z₀ * v) * (1 - u * v)
      = (1 - u * v) + u * (gDrazinInverse γ * (v * (1 - u * v))) -
          u * (p₀ * z₀ * (v * (1 - u * v))) := by noncomm_ring
    _ = (1 - u * v) + u * ((gDrazinInverse γ * γ) * v) - u * ((p₀ * z₀ * γ) * v) := by
          rw [hvu]; noncomm_ring
    _ = 1 - u * (p₀ + p₀ * z₀ * γ) * v := by rw [hx₀γ]; noncomm_ring
    _ = 1 - u * p₀ * z₀ * v := by rw [hpz_id]; noncomm_ring

private lemma isGDrazinInverseOf_one_sub_mul_comm {u v : R}
    (hu : IsGDrazinInvertible (1 - v * u)) :
    IsGDrazinInverseOf (1 - u * v) (gDrazinMulCommCandidate u v) := by
  let γ : R := 1 - v * u
  let p₀ : R := gDrazinSpectralIdempotent γ
  let x₀ : R := gDrazinInverse γ
  let z₀ : R := Ring.inverse (1 - γ * p₀)
  let Y : R := gDrazinMulCommCandidate u v
  have hγp_qnil : IsRingQuasinilpotent (γ * p₀) :=
    hu.isRingQuasinilpotent_mul_gDrazinSpectralIdempotent
  have hz₀_unit : IsUnit (1 - γ * p₀) := by
    simpa only [mul_one] using hγp_qnil.isUnit_one_sub (Commute.one_left _)
  have hp_idem : p₀ * p₀ = p₀ := (isIdempotentElem_gDrazinSpectralIdempotent γ).eq
  have hpγ : Commute p₀ γ := (commute_gDrazinSpectralIdempotent γ).symm
  have hz₀_bic : z₀ ∈ bicommutant γ :=
    ringInverse_one_sub_mul_spectralIdempotent_mem_bicommutant γ
  have hpz₀ : Commute p₀ z₀ := (hz₀_bic p₀ (commute_gDrazinSpectralIdempotent γ).symm).symm
  have hvu_γ : Commute (v * u) γ := by
    have heq : v * u = 1 - γ := by dsimp [γ]; noncomm_ring
    rw [heq]; exact (commute_one_sub_self γ).symm
  have hx₀γ : x₀ * γ = 1 - p₀ := by
    rw [show p₀ = 1 - x₀ * γ from (one_sub_gDrazinInverse_mul_eq γ).symm, sub_sub_cancel]
  have hp₀_abs : p₀ = p₀ * (v * u) * z₀ := by
    have h1 : p₀ * (1 - γ * p₀) = p₀ * (v * u) := by
      calc p₀ * (1 - γ * p₀) = p₀ - p₀ * (γ * p₀) := by noncomm_ring
        _ = p₀ - (p₀ * p₀) * γ := by rw [hpγ.symm.eq]; noncomm_ring
        _ = p₀ * (v * u) := by rw [hp_idem]; dsimp [γ]; noncomm_ring
    calc p₀ = (p₀ * (1 - γ * p₀)) * z₀ := by
          rw [mul_assoc, Ring.mul_inverse_cancel _ hz₀_unit, mul_one]
      _ = p₀ * (v * u) * z₀ := by rw [h1]
  have hYβ := gDrazinMulCommCandidate_mul_one_sub hu
  have hYβY : Y * (1 - u * v) * Y = Y := by
    have hkill : p₀ * z₀ * (v * u * x₀) = 0 := by
      calc p₀ * z₀ * (v * u * x₀)
          = z₀ * (p₀ * ((v * u) * x₀)) := by rw [hpz₀.eq]; noncomm_ring
        _ = z₀ * ((p₀ * x₀) * (v * u)) := by
            dsimp [x₀]; rw [(commute_gDrazinInverse_of_commute hvu_γ).symm.eq]; noncomm_ring
        _ = 0 := by rw [gDrazinSpectralIdempotent_mul_gDrazinInverse, zero_mul, mul_zero]
    have hmid : p₀ * z₀ * (v * u * p₀ * z₀) = p₀ * z₀ := by
      have hvu_z₀ : Commute (v * u) z₀ := (hz₀_bic (v * u) hvu_γ).symm
      calc p₀ * z₀ * (v * u * p₀ * z₀)
          = p₀ * (z₀ * (v * u)) * p₀ * z₀ := by noncomm_ring
        _ = (p₀ * (v * u) * z₀) * (p₀ * z₀) := by rw [hvu_z₀.symm.eq]; noncomm_ring
        _ = (p₀ * p₀) * z₀ := by rw [← hp₀_abs]; noncomm_ring
        _ = p₀ * z₀ := by rw [hp_idem]
    calc Y * (1 - u * v) * Y
        = (1 - u * p₀ * z₀ * v) * Y := by rw [hYβ]
      _ = Y - u * p₀ * z₀ * v - u * (p₀ * z₀ * (v * u * x₀)) * v +
            u * (p₀ * z₀ * (v * u * p₀ * z₀)) * v := by
          dsimp [Y, gDrazinMulCommCandidate, γ, p₀, x₀, z₀]; noncomm_ring
      _ = Y := by rw [hkill, hmid]; noncomm_ring
  have hY_bic : Y ∈ bicommutant (1 - u * v) := by
    intro s hsβ
    rw [mem_commutant_iff] at hsβ
    have hs : Commute s (u * v) := commute_of_commute_one_sub hsβ
    have hvsu : Commute (v * s * u) γ := by
      refine (Commute.one_right _).sub_right ?_
      rw [Commute, SemiconjBy]
      calc (v * s * u) * (v * u) = v * (s * (u * v)) * u := by noncomm_ring
        _ = (v * u) * (v * s * u) := by rw [hs.eq]; noncomm_ring
    have hx₀_vsu : Commute x₀ (v * s * u) := commute_gDrazinInverse_of_commute hvsu
    have hp_vsu : Commute p₀ (v * s * u) := commute_gDrazinSpectralIdempotent_of_commute hvsu
    have hz₀_vsu : Commute z₀ (v * s * u) := hz₀_bic _ hvsu
    have hp₀_vu : Commute p₀ (v * u) := commute_gDrazinSpectralIdempotent_of_commute hvu_γ
    have hz₀_vu : Commute z₀ (v * u) := hz₀_bic (v * u) hvu_γ
    have hx₀_vu : Commute x₀ (v * u) := commute_gDrazinInverse_of_commute hvu_γ
    have h_pz_comm : Commute s (u * p₀ * z₀ * v) := by
      rw [Commute, SemiconjBy]
      calc s * (u * p₀ * z₀ * v)
          = (s * (u * v)) * (u * p₀ * z₀ * z₀ * v) := by
            conv_lhs => rw [hp₀_abs]
            rw [hp₀_vu.eq]; noncomm_ring
        _ = u * ((v * s * u) * p₀) * z₀ * z₀ * v := by rw [hs.eq]; noncomm_ring
        _ = u * p₀ * ((v * s * u) * z₀) * z₀ * v := by rw [hp_vsu.symm.eq]; noncomm_ring
        _ = u * p₀ * (z₀ ^ 2 * (v * s * u)) * v := by
            simp only [← mul_assoc]
            rw [mul_assoc (u * p₀ * v * s * u) z₀ z₀, ← sq z₀,
              mul_assoc (u * p₀) v s, mul_assoc (u * p₀) (v * s) u,
              mul_assoc (u * p₀) (v * s * u) (z₀ ^ 2),
              (hz₀_vsu.pow_left 2).symm.eq]; simp only [mul_assoc]
        _ = u * p₀ * z₀ * z₀ * (v * (s * (u * v))) := by rw [sq z₀]; simp only [mul_assoc]
        _ = u * p₀ * z₀ * z₀ * (v * ((u * v) * s)) := by rw [hs.eq]
        _ = u * p₀ * (z₀ ^ 2 * (v * u)) * v * s := by rw [sq z₀]; simp only [mul_assoc]
        _ = (u * (p₀ * (v * u) * z₀) * z₀ * v) * s := by
            rw [(hz₀_vu.pow_left 2).eq, sq z₀]; simp only [mul_assoc]
        _ = (u * p₀ * z₀ * v) * s := by rw [← hp₀_abs]
    have hx₀_dec : x₀ = (1 - p₀) + (v * u) * x₀ := by
      calc x₀ = x₀ * γ + x₀ * (v * u) := by dsimp [γ]; noncomm_ring
        _ = (1 - p₀) + (v * u) * x₀ := by rw [hx₀γ, hx₀_vu.eq]
    have h_x_comm : Commute s (u * x₀ * v) := by
      have hp_comm : Commute s (u * p₀ * v) := by
        rw [Commute, SemiconjBy]
        calc s * (u * p₀ * v)
            = (s * (u * v)) * (u * p₀ * z₀ * v) := by
              conv_lhs => rw [hp₀_abs]
              rw [hp₀_vu.eq]; noncomm_ring
          _ = u * ((v * s * u) * p₀) * z₀ * v := by rw [hs.eq]; noncomm_ring
          _ = u * p₀ * (z₀ * (v * s * u)) * v := by
              rw [hp_vsu.symm.eq, ← mul_assoc u p₀ (v * s * u),
                mul_assoc (u * p₀) (v * s * u) z₀, hz₀_vsu.symm.eq]
          _ = u * p₀ * z₀ * (v * (s * (u * v))) := by simp only [mul_assoc]
          _ = u * p₀ * z₀ * (v * ((u * v) * s)) := by rw [hs.eq]
          _ = u * p₀ * (z₀ * (v * u)) * v * s := by simp only [mul_assoc]
          _ = (u * (p₀ * (v * u) * z₀) * v) * s := by rw [hz₀_vu.eq]; simp only [mul_assoc]
          _ = (u * p₀ * v) * s := by rw [← hp₀_abs]
      have hux_step : u * x₀ * v = u * v - u * p₀ * v + (u * v) * (u * x₀ * v) := by
        calc u * x₀ * v = u * ((1 - p₀) + (v * u) * x₀) * v := by conv_lhs => rw [hx₀_dec]
          _ = u * v - u * p₀ * v + (u * v) * (u * x₀ * v) := by noncomm_ring
      rw [hux_step, Commute, SemiconjBy]
      have hstep2 : s * ((u * v) * (u * x₀ * v)) = ((u * v) * (u * x₀ * v)) * s := by
        calc s * ((u * v) * (u * x₀ * v))
            = (s * (u * v)) * (u * x₀ * v) := by noncomm_ring
          _ = u * ((v * s * u) * x₀) * v := by rw [hs.eq]; noncomm_ring
          _ = u * (x₀ * (v * u)) * v * s := by
              rw [hx₀_vsu.symm.eq]; simp only [mul_assoc]; rw [hs.eq]; simp only [mul_assoc]
          _ = ((u * v) * (u * x₀ * v)) * s := by rw [hx₀_vu.eq]; simp only [mul_assoc]
      rw [mul_add, mul_sub, hs.eq, hp_comm.eq, hstep2]; noncomm_ring
    dsimp [Y, gDrazinMulCommCandidate]
    exact (((Commute.one_right s).add_right h_x_comm).sub_right h_pz_comm).symm
  have hcomm : Commute (1 - u * v) Y := commute_self_of_mem_bicommutant hY_bic
  have hqnil : IsRingQuasinilpotent ((1 - u * v) - (1 - u * v) ^ 2 * Y) := by
    have hdef : (1 - u * v) - (1 - u * v) ^ 2 * Y = (u * γ * p₀ * z₀) * v := by
      have huv : (1 - u * v) * u = u * γ := by dsimp [γ]; noncomm_ring
      calc (1 - u * v) - (1 - u * v) ^ 2 * Y
          = (1 - u * v) - (1 - u * v) * ((1 - u * v) * Y) := by
            rw [sq (1 - u * v)]; noncomm_ring
        _ = (1 - u * v) * (1 - Y * (1 - u * v)) := by rw [hcomm.eq]; noncomm_ring
        _ = ((1 - u * v) * u) * (p₀ * z₀ * v) := by rw [hYβ]; dsimp [p₀, z₀, γ]; noncomm_ring
        _ = (u * γ * p₀ * z₀) * v := by rw [huv]; noncomm_ring
    rw [hdef, isRingQuasinilpotent_mul_comm]
    have hcyc : v * (u * γ * p₀ * z₀) = γ * p₀ := by
      have h1 : v * u = 1 - γ := by dsimp [γ]; noncomm_ring
      have hp₀_gamma : p₀ = (1 - γ) * p₀ * z₀ := by
        calc p₀ = (v * u) * p₀ * z₀ := by
              rw [← (commute_gDrazinSpectralIdempotent_of_commute hvu_γ).eq]; exact hp₀_abs
          _ = (1 - γ) * p₀ * z₀ := by rw [h1]
      calc v * (u * γ * p₀ * z₀)
          = ((v * u) * γ) * p₀ * z₀ := by noncomm_ring
        _ = γ * ((1 - γ) * p₀ * z₀) := by
            rw [h1, (commute_one_sub_self γ).symm.eq]; noncomm_ring
        _ = γ * p₀ := by rw [← hp₀_gamma]
    rwa [hcyc]
  exact ⟨hYβY.symm, hY_bic, hqnil⟩

/-- **Zhuang--Chen--Cui formula for the generalized Drazin inverse of $1 - u v$**: if
$1 - v u \in R^d$, then
$(1 - u v)^d = 1 + u (1 - v u)^d v - u (1 - v u)^\pi (1 - (1 - v u)(1 - v u)^\pi)^{-1} v$. -/
theorem gDrazinInverse_one_sub_mul_comm {u v : R}
    (hu : IsGDrazinInvertible (1 - v * u)) :
    let γ : R := 1 - v * u
    let p₀ : R := gDrazinSpectralIdempotent γ
    gDrazinInverse (1 - u * v) =
      1 + u * gDrazinInverse γ * v - u * p₀ * Ring.inverse (1 - γ * p₀) * v :=
  (isGDrazinInverseOf_one_sub_mul_comm hu).eq_gDrazinInverse.symm

private lemma cubic_of_three_elem {a b c : R}
    (h1 : (a * c) ^ 2 * a = a * c * a * b * a)
    (h2 : (a * c) ^ 2 * a = a * b * a * c * a)
    (h3 : (a * c) ^ 2 * a = a * (b * a) ^ 2) :
    a * (c * a) ^ 2 = a * (c * a) * (b * a) ∧
    a * (c * a) ^ 2 = a * (b * a) * (c * a) ∧
    a * (c * a) ^ 2 = a * (b * a) ^ 2 := by
  have hca : a * (c * a) ^ 2 = (a * c) ^ 2 * a := by
    rw [sq (c * a), sq (a * c)]; noncomm_ring
  exact ⟨by rw [hca, h1]; noncomm_ring,
    by rw [hca, h2]; noncomm_ring, hca.trans h3⟩

/-- Under the three-element cubic relations $(a c)^2 a = a c a b a = a b a c a = a (b a)^2$,
$1 - b a \in R^d$ if and only if $1 - a c \in R^d$. -/
theorem isGDrazinInvertible_one_sub_iff_of_three_elem_cubic {a b c : R}
    (h1 : (a * c) ^ 2 * a = a * c * a * b * a)
    (h2 : (a * c) ^ 2 * a = a * b * a * c * a)
    (h3 : (a * c) ^ 2 * a = a * (b * a) ^ 2) :
    IsGDrazinInvertible (1 - b * a) ↔ IsGDrazinInvertible (1 - a * c) := by
  obtain ⟨ha1, ha2, ha3⟩ := cubic_of_three_elem h1 h2 h3
  rw [isGDrazinInvertible_one_sub_mul_comm b a,
    isGDrazinInvertible_one_sub_iff_of_cubic_relations ha1 ha2 ha3 ha1 ha2 ha3,
    isGDrazinInvertible_one_sub_mul_comm c a]

/-- Under the three-element cubic relations $(a c)^2 a = a c a b a = a b a c a = a (b a)^2$, if
$\alpha = 1 - b a \in R^d$, then
$(1 - a c)^d = (1 - a c a \alpha^\pi (1 - \alpha \alpha^\pi (1 + b a + (b a)^2))^{-1} b a c)
(1 + a c + (a c)^2) + a c a \alpha^d b a c$. -/
theorem gDrazinInverse_one_sub_eq_of_three_elem_cubic {a b c : R}
    (h1 : (a * c) ^ 2 * a = a * c * a * b * a)
    (h2 : (a * c) ^ 2 * a = a * b * a * c * a)
    (h3 : (a * c) ^ 2 * a = a * (b * a) ^ 2)
    (hα : IsGDrazinInvertible (1 - b * a)) :
    let α : R := 1 - b * a
    let p : R := gDrazinSpectralIdempotent α
    let w : R := 1 - α * p * (1 + b * a + (b * a) ^ 2)
    gDrazinInverse (1 - a * c) =
      (1 - a * c * a * p * Ring.inverse w * b * a * c) * (1 + a * c + (a * c) ^ 2) +
        a * c * a * gDrazinInverse α * b * a * c := by
  intro α p w
  obtain ⟨ha1, ha2, ha3⟩ := cubic_of_three_elem h1 h2 h3
  let x : R := gDrazinInverse α
  let q : R := 1 + b * a + (b * a) ^ 2
  let u : R := gDrazinPolyUnit b a
  let z₀ : R := Ring.inverse (1 - α * p)
  have hα₁ : IsGDrazinInvertible (1 - a * b) := (isGDrazinInvertible_one_sub_mul_comm b a).mp hα
  let α₁ : R := 1 - a * b
  let p₁ : R := gDrazinSpectralIdempotent α₁
  let x₁ : R := gDrazinInverse α₁
  let q₁ : R := 1 + a * b + (a * b) ^ 2
  let w₁ : R := 1 - α₁ * p₁ * q₁
  let u₁ : R := gDrazinPolyUnit a b
  have hη : IsGDrazinInvertible (1 - c * a) :=
    isGDrazinInvertible_one_sub_of_cubic_relations ha2 ha3 ha1 ha2 ha3 hα₁
  let η : R := 1 - c * a
  let p_η : R := gDrazinSpectralIdempotent η
  let x_η : R := gDrazinInverse η
  let q_η : R := 1 + c * a + (c * a) ^ 2
  let z_η : R := Ring.inverse (1 - η * p_η)
  have hz₀_unit : IsUnit (1 - α * p) := by
    simpa only [mul_one] using
      hα.isRingQuasinilpotent_mul_gDrazinSpectralIdempotent.isUnit_one_sub (Commute.one_left _)
  have hw_unit : IsUnit w := isUnit_one_sub_mul_gDrazinSpectralIdempotent_poly hα
  have hw₁_unit : IsUnit w₁ := isUnit_one_sub_mul_gDrazinSpectralIdempotent_poly hα₁
  have hzη_unit : IsUnit (1 - η * p_η) := by
    simpa only [mul_one] using
      hη.isRingQuasinilpotent_mul_gDrazinSpectralIdempotent.isUnit_one_sub (Commute.one_left _)
  have hp_idem : p * p = p := (isIdempotentElem_gDrazinSpectralIdempotent α).eq
  have hpα : Commute p α := (commute_gDrazinSpectralIdempotent α).symm
  have hz₀_bic : z₀ ∈ bicommutant α :=
    ringInverse_one_sub_mul_spectralIdempotent_mem_bicommutant α
  have hu_bic : u ∈ bicommutant α := gDrazinPolyUnit_mem_bicommutant b a
  have hba_α : Commute (b * a) α := commute_one_sub_self (b * a)
  have hp_z₀ : Commute p z₀ := (hz₀_bic p (commute_gDrazinSpectralIdempotent α).symm).symm
  have hp_u : Commute p u := (hu_bic p (commute_gDrazinSpectralIdempotent α).symm).symm
  have hu_z₀ : Commute u z₀ := (hz₀_bic u (mem_commutant_of_mem_bicommutant hu_bic)).symm
  have hp_ba : Commute p (b * a) := commute_gDrazinSpectralIdempotent_of_commute hba_α
  have hu_ba : Commute u (b * a) := hu_bic (b * a) hba_α
  have hz₀_ba : Commute z₀ (b * a) := hz₀_bic (b * a) hba_α
  have hx₁_eq : x₁ = 1 + a * x * b - a * p * z₀ * b := gDrazinInverse_one_sub_mul_comm hα
  have hp₁_eq : p₁ = a * p * z₀ * b := by
    have hab : α₁ * a = a * α := by dsimp [α₁, α]; noncomm_ring
    have h1 : p + α * p * z₀ = p * z₀ := by
      calc p + α * p * z₀
          = p * ((1 - α * p) * z₀) + α * (p * z₀) := by
            rw [Ring.mul_inverse_cancel _ hz₀_unit, mul_one, mul_assoc]
        _ = p * z₀ - (p * (α * p)) * z₀ + (α * p) * z₀ := by noncomm_ring
        _ = p * z₀ - ((p * p) * α) * z₀ + (α * p) * z₀ := by rw [hpα.symm.eq]; noncomm_ring
        _ = p * z₀ := by rw [hp_idem, hpα.eq]; noncomm_ring
    have hαx : α * x = 1 - p := by
      rw [show p = 1 - α * x from gDrazinSpectralIdempotent_def α, sub_sub_cancel]
    have hα₁_x₁ : α₁ * x₁ = 1 - a * p * z₀ * b := by
      calc α₁ * x₁
          = α₁ + (α₁ * a) * (x * b) - (α₁ * a) * (p * z₀ * b) := by
            rw [show x₁ = 1 + a * x * b - a * p * z₀ * b from hx₁_eq]; noncomm_ring
        _ = (1 - a * b) + a * ((α * x) * b) - (a * α) * (p * z₀ * b) := by
            rw [hab]; dsimp [α₁]; noncomm_ring
        _ = 1 - a * (p + α * p * z₀) * b := by rw [hαx]; noncomm_ring
        _ = 1 - a * p * z₀ * b := by rw [h1]; noncomm_ring
    calc p₁ = 1 - α₁ * x₁ := gDrazinSpectralIdempotent_def α₁
      _ = a * p * z₀ * b := by rw [hα₁_x₁, sub_sub_cancel]
  have hu_b : u * b = b * u₁ := by
    have hwb : w * b = b * w₁ := by
      have hbα : α * b = b * α₁ := by dsimp [α, α₁]; noncomm_ring
      have hbq : q * b = b * q₁ := by dsimp [q, q₁]; noncomm_ring
      have h1 : p * (1 - α * p) = p * (b * a) := by
        calc p * (1 - α * p) = p - p * (α * p) := by noncomm_ring
          _ = p - (p * p) * α := by rw [hpα.symm.eq]; noncomm_ring
          _ = p * (b * a) := by rw [hp_idem]; dsimp [α]; noncomm_ring
      calc w * b = b - α * ((p * (1 - α * p)) * z₀) * (q * b) := by
            dsimp [w, q]
            rw [mul_assoc p (1 - α * p) z₀, Ring.mul_inverse_cancel _ hz₀_unit, mul_one]
            noncomm_ring
        _ = b - (α * b) * (a * p * z₀ * b) * q₁ := by
            rw [h1, hbq, hp_ba.eq]; noncomm_ring
        _ = b * w₁ := by rw [hbα, ← hp₁_eq]; dsimp [w₁]; noncomm_ring
    calc u * b = u * (b * w₁) * u₁ := by
          dsimp [u₁, gDrazinPolyUnit]
          rw [mul_assoc u (b * w₁), mul_assoc b w₁,
            Ring.mul_inverse_cancel _ hw₁_unit, mul_one]
      _ = b * u₁ := by
          rw [← hwb]; dsimp [u, gDrazinPolyUnit]
          rw [← mul_assoc _ w, Ring.inverse_mul_cancel _ hw_unit, one_mul]
  have hp₁u₁ : p₁ * u₁ = a * p * z₀ * u * b := by
    rw [hp₁_eq, mul_assoc (a * p * z₀) b u₁, ← hu_b]; noncomm_ring
  have hxη_eq : x_η = (1 - c * a * b * a * p * z₀ * u * b * a * c * a) * q_η +
      c * a * b * x₁ * a * c * a := by
    have h41 := gDrazinInverse_one_sub_eq_of_cubic_relations ha2 ha3 ha1 ha2 ha3 hα₁
    have hx₁_def : gDrazinInverse (1 - a * b) = x₁ := rfl
    dsimp [x_η, q_η]; rw [h41, hx₁_def]
    dsimp [p₁, w₁, u₁, gDrazinPolyUnit] at hp₁u₁
    rw [mul_assoc (c * a * b) (gDrazinSpectralIdempotent (1 - a * b)), hp₁u₁]; noncomm_ring
  have hpη_eq : p_η = c * a * b * a * p * z₀ * u * b * a * c * a := by
    have hxη_cand : x_η = gDrazinCandidate c a a b :=
      (isGDrazinInverseOf_one_sub_of_cubic_relations ha2 ha3 ha1 ha2 ha3 hα₁).eq_gDrazinInverse.symm
    have hxη_η : x_η * η = 1 - c * a * b * p₁ * u₁ * a * c * a := by
      rw [hxη_cand]; dsimp [η, p₁, u₁, α₁]
      exact gDrazin_candidate_mul_one_sub ha2 ha2 hα₁
    calc p_η = 1 - x_η * η := (one_sub_gDrazinInverse_mul_eq η).symm
      _ = c * a * b * a * p * z₀ * u * b * a * c * a := by
          rw [hxη_η, sub_sub_cancel, mul_assoc (c * a * b) p₁ u₁, hp₁u₁]; noncomm_ring
  have hp_ba_u : (b * a) ^ 3 * p * u = p := (spectral_idempotent_poly_unit_absorption hα).1.symm
  have hp_ba_z₀ : (b * a) * p * z₀ = p := by
    have h1 : p * (1 - α * p) = p * (b * a) := by
      calc p * (1 - α * p) = p - p * (α * p) := by noncomm_ring
        _ = p - (p * p) * α := by rw [hpα.symm.eq]; noncomm_ring
        _ = p * (b * a) := by rw [hp_idem]; dsimp [α]; noncomm_ring
    calc (b * a) * p * z₀ = (p * (1 - α * p)) * z₀ := by rw [h1, hp_ba.eq]
      _ = p := by rw [mul_assoc, Ring.mul_inverse_cancel _ hz₀_unit, mul_one]
  have hp_z₀_eq : p * z₀ = (b * a) ^ 2 * p * u := by
    calc p * z₀ = z₀ * ((b * a) ^ 3 * p * u) := by
          rw [hp_z₀.eq]; conv_lhs => rw [← hp_ba_u]
      _ = (z₀ * (b * a)) * ((b * a) ^ 2 * p) * u := by rw [pow_succ' (b * a) 2]; noncomm_ring
      _ = ((b * a) * (z₀ * p)) * (b * a) ^ 2 * u := by
          rw [hz₀_ba.eq, (hp_ba.pow_right 2).symm.eq]; noncomm_ring
      _ = ((b * a) * p * z₀) * (b * a) ^ 2 * u := by rw [hp_z₀.symm.eq]; noncomm_ring
      _ = (b * a) ^ 2 * p * u := by rw [hp_ba_z₀, (hp_ba.pow_right 2).eq]
  have hp_z₀_sq_eq : p * z₀ ^ 2 = (b * a) * p * u := by
    calc p * z₀ ^ 2 = (b * a) ^ 2 * (p * z₀) * u := by
          conv_lhs => rw [sq z₀, ← mul_assoc, hp_z₀_eq, mul_assoc ((b * a) ^ 2 * p) u z₀, hu_z₀.eq]
          simp only [mul_assoc]
      _ = (b * a) * ((b * a) ^ 3 * p * u) * u := by
          rw [hp_z₀_eq, pow_succ' (b * a) 2]; noncomm_ring
      _ = (b * a) * p * u := by rw [hp_ba_u]
  have hpη_zη_eq : p_η * z_η = c * a * b * a * ((b * a) * p * u * u) * b * a * c * a := by
    have hη1 : η * (c * a * b * a) = c * a * α * b * a := by
      have h_acaba : a * c * a * b * a = a * (b * a) ^ 2 := h1.symm.trans h3
      calc η * (c * a * b * a)
          = c * a * b * a - c * (a * c * a * b * a) := by dsimp [η]; noncomm_ring
        _ = c * a * b * a - c * (a * (b * a) ^ 2) := by rw [h_acaba]
        _ = c * a * α * b * a := by dsimp [α]; rw [sq (b * a)]; noncomm_ring
    have hmid_ba4 : (b * a * c * a) * (c * a * b * a) = (b * a) ^ 4 := by
      calc (b * a * c * a) * (c * a * b * a)
          = b * ((a * c) ^ 2 * a) * b * a := by rw [sq (a * c)]; noncomm_ring
        _ = b * (a * (b * a) ^ 2) * b * a := by rw [h3]
        _ = (b * a) ^ 4 := by
            rw [pow_succ' (b * a) 3, pow_succ' (b * a) 2, sq (b * a)]; noncomm_ring
    have hp_step : ∀ k : R, Commute k (p * z₀ * u) → Commute k α → Commute k (b * a) →
        (p * z₀ * u) * ((b * a) ^ 4 * α) * (k * p * z₀ * u) = α * k * p * z₀ * u := by
      intro k hk_pzu hk_α hk_ba
      have hk_assoc : k * p * z₀ * u = k * (p * z₀ * u) := by noncomm_ring
      have hcomm_pu : Commute (p * z₀ * u) ((b * a) ^ 4 * α) :=
        (((hp_ba.pow_right 4).mul_left (hz₀_ba.pow_right 4)).mul_left
          (hu_ba.pow_right 4)).mul_right
          ((hpα.mul_left (hz₀_bic α (self_mem_commutant α))).mul_left
            (hu_bic α (self_mem_commutant α)))
      calc (p * z₀ * u) * ((b * a) ^ 4 * α) * (k * p * z₀ * u)
          = α * k * ((b * a) ^ 3 * ((b * a) * p * z₀) * u) * (p * z₀ * u) := by
            rw [hcomm_pu.eq, hk_assoc,
              mul_assoc ((b * a) ^ 4 * α) (p * z₀ * u) (k * (p * z₀ * u)),
              ← mul_assoc (p * z₀ * u) k (p * z₀ * u), hk_pzu.symm.eq,
              mul_assoc k (p * z₀ * u) (p * z₀ * u), ← mul_assoc ((b * a) ^ 4 * α) k,
              (hba_α.pow_left 4).eq, mul_assoc α ((b * a) ^ 4) k,
              (hk_ba.pow_right 4).symm.eq, pow_succ (b * a) 3]; noncomm_ring
        _ = α * k * (((b * a) ^ 3 * p * u) * (p * z₀ * u)) := by rw [hp_ba_z₀]; noncomm_ring
        _ = α * k * ((p * p) * z₀ * u) := by rw [hp_ba_u]; noncomm_ring
        _ = α * k * p * z₀ * u := by rw [hp_idem]; noncomm_ring
    have hcand : (1 - η * p_η) * (c * a * b * a * p * z₀ ^ 2 * u * b * a * c * a) = p_η := by
      have h1 : η * ((c * a * b * a * p * z₀ * u * b * a * c * a) *
          (c * a * b * a * p * z₀ ^ 2 * u * b * a * c * a)) =
          c * a * b * a * (α * z₀ * p * z₀ * u) * b * a * c * a := by
        have hpzu_comm : p * z₀ * u ∈ commutant α :=
          mem_commutant_iff.mpr ((hpα.mul_left (hz₀_bic α (self_mem_commutant α))).mul_left
            (hu_bic α (self_mem_commutant α)))
        have hstep1 := hp_step z₀ (hz₀_bic _ hpzu_comm)
          (hz₀_bic α (self_mem_commutant α)) hz₀_ba
        have hα_pzu : Commute α (p * z₀ * u) :=
          ((commute_gDrazinSpectralIdempotent α).mul_right
            (hz₀_bic α (self_mem_commutant α)).symm).mul_right
            (hu_bic α (self_mem_commutant α)).symm
        have hzpz : p * z₀ ^ 2 = z₀ * p * z₀ := by rw [sq z₀, ← mul_assoc p z₀ z₀, hp_z₀.eq]
        calc η * ((c * a * b * a * p * z₀ * u * b * a * c * a) *
              (c * a * b * a * p * z₀ ^ 2 * u * b * a * c * a))
            = (η * (c * a * b * a)) * (p * z₀ * u) *
                ((b * a * c * a) * (c * a * b * a)) * (p * z₀ ^ 2 * u * b * a * c * a) := by
              noncomm_ring
          _ = c * a * (α * ((b * a) * (p * z₀ * u))) * (b * a) ^ 4 *
                (z₀ * p * z₀ * u) * b * a * c * a := by
              rw [hη1, hmid_ba4, hzpz]; noncomm_ring
          _ = c * a * b * a * ((p * z₀ * u) * ((b * a) ^ 4 * α) * (z₀ * p * z₀ * u)) *
                b * a * c * a := by
              rw [← mul_assoc α (b * a), ← hba_α.eq, mul_assoc (b * a) α,
                hα_pzu.eq, (hba_α.pow_left 4).eq]; noncomm_ring
          _ = c * a * b * a * (α * z₀ * p * z₀ * u) * b * a * c * a := by rw [hstep1]
      have hdiff : p * z₀ ^ 2 * u - α * z₀ * p * z₀ * u = p * z₀ * u := by
        calc p * z₀ ^ 2 * u - α * z₀ * p * z₀ * u
            = (p * z₀ * z₀ - α * (p * p) * z₀ * z₀) * u := by
              rw [sq z₀, mul_assoc α z₀ p, hp_z₀.symm.eq, hp_idem]; noncomm_ring
          _ = ((1 - α * p) * (p * z₀)) * z₀ * u := by noncomm_ring
          _ = ((1 - α * p) * z₀) * p * z₀ * u := by rw [hp_z₀.eq]; noncomm_ring
          _ = p * z₀ * u := by rw [Ring.mul_inverse_cancel _ hz₀_unit, one_mul]
      calc (1 - η * p_η) * (c * a * b * a * p * z₀ ^ 2 * u * b * a * c * a)
          = c * a * b * a * p * z₀ ^ 2 * u * b * a * c * a -
              η * ((c * a * b * a * p * z₀ * u * b * a * c * a) *
                (c * a * b * a * p * z₀ ^ 2 * u * b * a * c * a)) := by
            (conv_lhs => rw [hpη_eq]); rw [sub_mul, one_mul, mul_assoc η]
        _ = c * a * b * a * (p * z₀ ^ 2 * u - α * z₀ * p * z₀ * u) * b * a * c * a := by
            rw [h1]; noncomm_ring
        _ = p_η := by rw [hdiff, hpη_eq]; noncomm_ring
    have hcomm_zη : Commute (1 - η * p_η) p_η :=
      ((Commute.one_right p_η).sub_right
        ((commute_gDrazinSpectralIdempotent η).symm.mul_right (Commute.refl p_η))).symm
    have hzη_left : (1 - η * p_η) * (p_η * z_η) = p_η := by
      rw [← mul_assoc, hcomm_zη.eq, mul_assoc, Ring.mul_inverse_cancel _ hzη_unit, mul_one]
    have hunit_cancel : p_η * z_η = c * a * b * a * p * z₀ ^ 2 * u * b * a * c * a :=
      hzη_unit.mul_left_cancel (hzη_left.trans hcand.symm)
    rw [hunit_cancel, mul_assoc (c * a * b * a) p (z₀ ^ 2), hp_z₀_sq_eq]; noncomm_ring
  have hzcc : gDrazinInverse (1 - a * c) = 1 + a * x_η * c - a * p_η * z_η * c :=
    gDrazinInverse_one_sub_mul_comm hη
  have h_ac_cube : (a * c) ^ 3 = a * c * a * b * a * c := by
    rw [pow_succ (a * c) 2, ← mul_assoc ((a * c) ^ 2) a c, h1]
  have h_ac_pow4 : (a * c) ^ 4 = a * c * a * b * a * c * a * c := by
    rw [pow_succ (a * c) 3, h_ac_cube]; noncomm_ring
  have h_aca_ba2 : a * c * a * (b * a) ^ 2 = (a * c) ^ 3 * a := by
    rw [mul_assoc (a * c) a ((b * a) ^ 2), ← h3, pow_succ' (a * c) 2]; noncomm_ring
  have h_aca_ba : a * c * a * (b * a) = (a * c) ^ 2 * a := by rw [← mul_assoc (a * c * a) b a, ← h1]
  have hba_bac1 : (b * a) * b * a * c * a * c = b * (a * c) ^ 3 := by
    calc (b * a) * b * a * c * a * c = b * (a * b * a * c * a) * c := by noncomm_ring
      _ = b * ((a * c) ^ 2 * a) * c := by rw [← h2]
      _ = b * (a * c) ^ 3 := by rw [pow_succ (a * c) 2]; noncomm_ring
  have hba2_bac : (b * a) ^ 2 * b * a * c = b * (a * c) ^ 3 := by
    calc (b * a) ^ 2 * b * a * c = b * (a * (b * a) ^ 2) * c := by rw [sq (b * a)]; noncomm_ring
      _ = b * (a * c) ^ 3 := by rw [← h3, pow_succ (a * c) 2]; noncomm_ring
  have hba3_bac : (b * a) ^ 3 * b * a * c = b * (a * c) ^ 4 := by
    calc (b * a) ^ 3 * b * a * c
        = (b * a) * ((b * a) ^ 2 * b * a * c) := by rw [pow_succ' (b * a) 2]; noncomm_ring
      _ = ((b * a) * b * a * c * a * c) * (a * c) := by
          rw [hba2_bac, pow_succ (a * c) 2, sq (a * c)]; noncomm_ring
      _ = b * (a * c) ^ 4 := by
          rw [hba_bac1, mul_assoc b ((a * c) ^ 3) (a * c), ← pow_succ (a * c) 3]
  have hx_rel : ((a * c) ^ 2 * a) * x * (b * a * c * a * c) =
      a * c * a * x * b * a * c - (a * c) ^ 3 - (a * c) ^ 4 +
        a * c * a * p * (1 + b * a) * b * a * c := by
    let M : R := a * c * a * x * b * a * c
    have hx_ba : Commute x (b * a) := commute_gDrazinInverse_of_commute hba_α
    have hx_dec2 : x = (1 - p) * (1 + b * a) + (b * a) ^ 2 * x := by
      have h1' : 1 - (b * a) ^ 2 = α * (1 + b * a) := by dsimp [α]; noncomm_ring
      calc x = x * (1 - (b * a) ^ 2) + x * (b * a) ^ 2 := by noncomm_ring
        _ = (1 - p) * (1 + b * a) + (b * a) ^ 2 * x := by
            rw [h1', ← mul_assoc, (hx_ba.pow_right 2).eq,
              show p = 1 - x * α from (one_sub_gDrazinInverse_mul_eq α).symm, sub_sub_cancel]
    have hM_step : M = (a * c) ^ 3 + (a * c) ^ 4 - a * c * a * p * (1 + b * a) * b * a * c +
        (a * c) ^ 2 * M := by
      have h1_part : a * c * a * (1 + b * a) * b * a * c = (a * c) ^ 3 + (a * c) ^ 4 := by
        have ht_a : a * c * a * b * a * c = (a * c) ^ 3 := h_ac_cube.symm
        have ht_b : a * c * a * (b * a) * b * a * c = (a * c) ^ 4 := by
          calc a * c * a * (b * a) * b * a * c
              = a * c * (a * (b * a) ^ 2) * c := by rw [sq (b * a)]; noncomm_ring
            _ = a * c * ((a * c) ^ 2 * a) * c := by rw [← h3]
            _ = (a * c) ^ 4 := by rw [pow_succ' (a * c) 3, pow_succ (a * c) 2]; noncomm_ring
        calc a * c * a * (1 + b * a) * b * a * c
            = a * c * a * b * a * c + (a * c * a * (b * a)) * b * a * c := by noncomm_ring
          _ = (a * c) ^ 3 + (a * c) ^ 4 := by rw [ht_a, ht_b]
      have h2_part : a * c * a * ((b * a) ^ 2 * x) * b * a * c = (a * c) ^ 2 * M := by
        calc a * c * a * ((b * a) ^ 2 * x) * b * a * c
            = (a * c * a * (b * a) ^ 2) * x * b * a * c := by noncomm_ring
          _ = (a * c) ^ 2 * M := by rw [h_aca_ba2, pow_succ (a * c) 2]; dsimp [M]; noncomm_ring
      calc M = a * c * a * ((1 - p) * (1 + b * a) + (b * a) ^ 2 * x) * b * a * c := by
            dsimp [M]; conv_lhs => rw [hx_dec2]
        _ = (a * c) ^ 3 + (a * c) ^ 4 - a * c * a * p * (1 + b * a) * b * a * c +
              (a * c) ^ 2 * M := by
            rw [sub_mul, one_mul, mul_add (a * c * a), mul_sub (a * c * a), add_mul, sub_mul,
              add_mul, sub_mul, add_mul, sub_mul, h1_part, h2_part]; noncomm_ring
    have hba_shift : (b * a) * (b * a * c * a * c) = (b * a) ^ 2 * (b * a * c) := by
      rw [← mul_assoc (b * a) (b * a * c * a) c, ← mul_assoc (b * a) (b * a * c) a,
        ← mul_assoc (b * a) (b * a) c, ← mul_assoc (b * a) b a, hba_bac1, ← hba2_bac]; noncomm_ring
    have hM_conj : ((a * c) ^ 2 * a) * x * (b * a * c * a * c) = (a * c) ^ 2 * M := by
      calc ((a * c) ^ 2 * a) * x * (b * a * c * a * c)
          = a * c * a * ((b * a) * x) * (b * a * c * a * c) := by rw [← h_aca_ba]; noncomm_ring
        _ = a * c * a * (x * ((b * a) * (b * a * c * a * c))) := by rw [hx_ba.symm.eq]; noncomm_ring
        _ = a * c * a * (x * ((b * a) ^ 2 * (b * a * c))) := by rw [hba_shift]
        _ = (a * c * a * (b * a) ^ 2) * x * (b * a * c) := by
            rw [← mul_assoc x ((b * a) ^ 2), (hx_ba.pow_right 2).eq]; noncomm_ring
        _ = (a * c) ^ 2 * M := by rw [h_aca_ba2, pow_succ (a * c) 2]; dsimp [M]; noncomm_ring
    rw [hM_conj]
    calc (a * c) ^ 2 * M = M - ((a * c) ^ 3 + (a * c) ^ 4 -
            a * c * a * p * (1 + b * a) * b * a * c) := by (conv_rhs => rw [hM_step]); noncomm_ring
      _ = M - (a * c) ^ 3 - (a * c) ^ 4 + a * c * a * p * (1 + b * a) * b * a * c := by noncomm_ring
  have hp_combine :
      a * c * a * p * (1 + b * a) * b * a * c -
        a * c * a * b * a * p * z₀ * u * b * a * c * a * q_η * c -
        a * c * a * b * a * p * z₀ * b * a * c * a * c - a * (p_η * z_η) * c =
      - (a * c * a * p * u * b * a * c * (1 + a * c + (a * c) ^ 2)) := by
    have hT4 : a * c * a * p * b * a * c = a * c * a * p * u * b * (a * c) ^ 4 := by
      calc a * c * a * p * b * a * c
          = a * c * a * (((b * a) ^ 3 * p) * u) * b * a * c := by rw [hp_ba_u]
        _ = a * c * a * p * ((b * a) ^ 3 * u) * b * a * c := by
            rw [(hp_ba.pow_right 3).symm.eq]; noncomm_ring
        _ = a * c * a * p * (u * (b * a) ^ 3) * b * a * c := by rw [(hu_ba.pow_right 3).symm.eq]
        _ = a * c * a * p * u * ((b * a) ^ 3 * b * a * c) := by noncomm_ring
        _ = a * c * a * p * u * b * (a * c) ^ 4 := by rw [hba3_bac]; noncomm_ring
    have hT5 : a * c * a * p * (b * a) * b * a * c = a * c * a * p * u * b * (a * c) ^ 5 := by
      calc a * c * a * p * (b * a) * b * a * c
          = a * c * a * (((b * a) ^ 3 * p) * u) * (b * a) * b * a * c := by rw [hp_ba_u]
        _ = a * c * a * p * ((b * a) ^ 3 * u) * (b * a) * b * a * c := by
            rw [(hp_ba.pow_right 3).symm.eq]; noncomm_ring
        _ = a * c * a * p * u * ((b * a) * ((b * a) ^ 3 * b * a * c)) := by
            rw [(hu_ba.pow_right 3).symm.eq]; noncomm_ring
        _ = a * c * a * p * u * (((b * a) * b * a * c * a * c) * (a * c) ^ 2) := by
            rw [hba3_bac, pow_succ (a * c) 3, pow_succ (a * c) 2, sq (a * c)]; noncomm_ring
        _ = a * c * a * p * u * b * (a * c) ^ 5 := by
            rw [hba_bac1, mul_assoc b ((a * c) ^ 3), ← pow_add]; noncomm_ring
    have ht1 : a * c * a * b * a * p * z₀ * b * a * c * a * c =
        a * c * a * p * u * b * (a * c) ^ 5 := by
      calc a * c * a * b * a * p * z₀ * b * a * c * a * c
          = a * c * a * ((b * a) * p * z₀) * b * a * c * a * c := by noncomm_ring
        _ = (a * c * a * p * b * a * c) * (a * c) := by rw [hp_ba_z₀]; noncomm_ring
        _ = a * c * a * p * u * b * (a * c) ^ 5 := by rw [hT4, pow_succ (a * c) 4]; noncomm_ring
    have ht2 : a * (p_η * z_η) * c = a * c * a * p * u * b * a * c := by
      have hpu_ba3 : p * u * ((b * a) ^ 3 * b * a * c) = p * (b * a * c) := by
        rw [mul_assoc ((b * a) ^ 3 * b) a c, mul_assoc ((b * a) ^ 3) b (a * c), ← mul_assoc b a c,
          ← mul_assoc (p * u) ((b * a) ^ 3) (b * a * c), mul_assoc p u ((b * a) ^ 3),
          (hu_ba.pow_right 3).eq, ← mul_assoc p ((b * a) ^ 3) u, (hp_ba.pow_right 3).eq, hp_ba_u]
      calc a * (p_η * z_η) * c
          = a * c * a * ((b * a) ^ 2 * p * u * u) * b * a * c * a * c := by
            rw [hpη_zη_eq, sq (b * a)]; noncomm_ring
        _ = a * c * a * p * u * u * (((b * a) ^ 2 * b * a * c) * (a * c)) := by
            rw [(hp_ba.pow_right 2).symm.eq, mul_assoc p ((b * a) ^ 2) u,
              (hu_ba.pow_right 2).symm.eq, ← mul_assoc p u ((b * a) ^ 2),
              mul_assoc (p * u) ((b * a) ^ 2) u, (hu_ba.pow_right 2).symm.eq]; noncomm_ring
        _ = a * c * a * p * u * u * ((b * a) ^ 3 * b * a * c) := by
            rw [hba2_bac, mul_assoc b ((a * c) ^ 3) (a * c), ← pow_succ (a * c) 3, ← hba3_bac]
        _ = a * c * a * p * u * b * a * c := by
            rw [mul_assoc (a * c * a) p u, hp_u.eq, ← mul_assoc (a * c * a) u p,
              mul_assoc (a * c * a * u) p u, mul_assoc (a * c * a * u) (p * u), hpu_ba3]
            noncomm_ring
    have ht3 : a * c * a * b * a * p * z₀ * u * b * a * c * a * q_η * c =
        a * c * a * p * u * b * (a * c) ^ 2 + a * c * a * p * u * b * (a * c) ^ 3 +
          a * c * a * p * u * b * (a * c) ^ 4 := by
      have hl : a * c * a * b * a * p * z₀ * u = a * c * a * p * u := by
        rw [mul_assoc (a * c * a) b a, mul_assoc (a * c * a) (b * a) p,
          mul_assoc (a * c * a) ((b * a) * p) z₀, hp_ba_z₀]
      have hqη_c : b * a * c * a * (q_η * c) =
          b * (a * c) ^ 2 + b * (a * c) ^ 3 + b * (a * c) ^ 4 := by
        dsimp [q_η]; rw [sq (c * a), pow_succ' (a * c) 3, pow_succ' (a * c) 2, sq (a * c)]
        noncomm_ring
      calc a * c * a * b * a * p * z₀ * u * b * a * c * a * q_η * c
          = a * c * a * p * u * (b * (a * c) ^ 2 + b * (a * c) ^ 3 + b * (a * c) ^ 4) := by
            rw [← hqη_c, ← hl]; noncomm_ring
        _ = a * c * a * p * u * b * (a * c) ^ 2 + a * c * a * p * u * b * (a * c) ^ 3 +
              a * c * a * p * u * b * (a * c) ^ 4 := by noncomm_ring
    have hL : a * c * a * p * (1 + b * a) * b * a * c =
        a * c * a * p * u * b * (a * c) ^ 4 + a * c * a * p * u * b * (a * c) ^ 5 := by
      rw [mul_add (a * c * a * p), mul_one, add_mul, add_mul, add_mul, hT4, hT5]
    have hR : a * c * a * p * u * b * a * c * (1 + a * c + (a * c) ^ 2) =
        a * c * a * p * u * b * a * c + a * c * a * p * u * b * (a * c) ^ 2 +
          a * c * a * p * u * b * (a * c) ^ 3 := by
      rw [sq (a * c), pow_succ (a * c) 2]; noncomm_ring
    rw [hL, ht3, ht1, ht2, hR]; noncomm_ring
  have hq_exp : 1 + a * q_η * c = (1 + a * c + (a * c) ^ 2) + (a * c) ^ 3 := by
    dsimp [q_η]; rw [sq (c * a), pow_succ (a * c) 2, sq (a * c)]; noncomm_ring
  calc gDrazinInverse (1 - a * c)
      = 1 + a * x_η * c - a * (p_η * z_η) * c := by rw [hzcc]; noncomm_ring
    _ = (1 + a * q_η * c) - a * c * a * b * a * p * z₀ * u * b * a * c * a * q_η * c +
          (a * c * a * b * a * c * a * c + ((a * c) ^ 2 * a) * x * (b * a * c * a * c) -
            a * c * a * b * a * p * z₀ * b * a * c * a * c) - a * (p_η * z_η) * c := by
        rw [hxη_eq, hx₁_eq, h1]; noncomm_ring
    _ = (1 + a * c + (a * c) ^ 2) + a * c * a * x * b * a * c +
          (a * c * a * p * (1 + b * a) * b * a * c -
            a * c * a * b * a * p * z₀ * u * b * a * c * a * q_η * c -
            a * c * a * b * a * p * z₀ * b * a * c * a * c - a * (p_η * z_η) * c) := by
        rw [hq_exp, ← h_ac_pow4, hx_rel]; noncomm_ring
    _ = (1 - a * c * a * p * Ring.inverse w * b * a * c) * (1 + a * c + (a * c) ^ 2) +
          a * c * a * x * b * a * c := by rw [hp_combine]; dsimp [u]; noncomm_ring

end Specializations

end Papers.arxiv_2110_00922
