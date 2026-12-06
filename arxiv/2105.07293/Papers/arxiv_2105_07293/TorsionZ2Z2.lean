module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrej Dujella, Gökhan Soydan, "On elliptic
   curves induced by rational Diophantine quadruples", arXiv:2105.07293,
   https://arxiv.org/abs/2105.07293, DOI: https://doi.org/10.3792/pjaa.98.001. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_07293.Descent
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.VariableChange

import Mathlib.NumberTheory.LegendreSymbol.Basic

/-!
# Torsion $\mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/2\mathbb{Z}$

This module formalizes Section 2 of `arXiv:2105.07293v1` on induced elliptic curves with torsion
subgroup $\mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/2\mathbb{Z}$:

1. **Subquadruples of Gibbs's rational Diophantine sextuples** (`gibbsQuad1`, `gibbsQuad2`,
   `gibbsQuad3`): verification of `IsRationalDiophantineQuadruple` and exact torsion isomorphism
   $E(\mathbb{Q})_{\mathrm{tors}} \cong \mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/2\mathbb{Z}$
   via good prime reductions ($p = 23, 41, 11$) and $2$-adic/$3$-adic/$5$-adic $2$-descent (exact
   Mordell–Weil rank $9$ is proved in `RanksZ2Z2Gibbs`).
2. **Two-parameter family `(a, t)`** (`sec2B`, `sec2C`, `sec2D`, `sec2ModelCurve`): regularity of
   the triples $\{a, b, c\}$ and $\{b, c, d\}$, `IsRationalDiophantineQuadruple`, the explicit
   `WeierstrassCurve.VariableChange ℚ` to $y^2 = x^3 + A_1 x^2 + B_1 x$, and the $8$-linear-factor
   splitting of $B_1$ when $a = (v^2 - 1)/(2v)$.
3. **Infinite family with torsion $\mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/2\mathbb{Z}$**: the
   specialization $a = 1$, $t = 11n + 4$ ($n \ge 1$) yields infinitely many distinct rational
   Diophantine quadruples (`Set.Infinite`) with torsion $\mathbb{Z}/2\mathbb{Z} \times
   \mathbb{Z}/2\mathbb{Z}$, certified via good reduction at $p = 11$ and non-squareness mod $11$.
4. **High-rank examples** (`rank10Quad1`, `rank10Quad2`): parameter evaluation,
   `IsRationalDiophantineQuadruple`, and exact torsion $\mathbb{Z}/2\mathbb{Z} \times
   \mathbb{Z}/2\mathbb{Z}$ (exact Mordell–Weil rank $10$ is proved in `RanksZ2Z2Rank10`).

## Source correspondence

* `arXiv:2105.07293v1`, Section 2 (Sections 2.1 and 2.2) and main theorem (`k = 2`).

## Formalization notes

None.
-/

public section

open WeierstrassCurve Affine

namespace Papers.arxiv_2105_07293

/-! ### Computational certificates for finite-field counts, valuations, and 2-descent -/

section Certificates

private def modPow (b : ℕ) : ℕ → ℕ → ℕ
  | 0, m => 1 % m
  | e + 1, m => (b * modPow b e m) % m

private lemma modPow_eq (b e m : ℕ) : modPow b e m = b ^ e % m := by
  induction e with
  | zero => simp [modPow]
  | succ e ih => rw [modPow, ih, pow_succ, mul_comm (b ^ e), Nat.mul_mod_mod]

private lemma modPow_lt (b e m : ℕ) (hm : 0 < m) : modPow b e m < m :=
  modPow_eq b e m ▸ Nat.mod_lt _ hm

private def sumRange (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => sumRange f n + f n

private lemma sumRange_eq (f : ℕ → ℕ) (n : ℕ) : sumRange f n = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp [sumRange]
  | succ n ih => rw [sumRange, ih, Finset.sum_range_succ]

private def zmodSqrtsCount (p r : ℕ) : ℕ :=
  if r % p = 0 then 1 else if modPow (r % p) (p / 2) p = 1 then 2 else 0

private def shortCurvePointCount (p a₂ a₄ : ℕ) : ℕ :=
  1 + sumRange (fun x ↦ zmodSqrtsCount p (x ^ 3 + a₂ * x ^ 2 + a₄ * x)) p

private lemma card_filter_sq_eq (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (r : ℕ) :
    (Finset.univ.filter fun y : ZMod p ↦ y ^ 2 = (r : ZMod p)).card = zmodSqrtsCount p r := by
  have hp : p.Prime := Fact.out
  have hcard := legendreSym.card_sqrts (p := p) hp2 (r : ℤ)
  have hset :
      ({x : ZMod p | x ^ 2 = ((r : ℤ) : ZMod p)}.toFinset : Finset (ZMod p)) =
        Finset.univ.filter fun y : ZMod p ↦ y ^ 2 = (r : ZMod p) := by ext y; simp
  rw [hset] at hcard
  by_cases hr : r % p = 0
  · have hr0 : ((r : ℤ) : ZMod p) = 0 := by
      rw [Int.cast_natCast, ZMod.natCast_eq_zero_iff]; exact Nat.dvd_of_mod_eq_zero hr
    rw [(legendreSym.eq_zero_iff p (r : ℤ)).mpr hr0, zero_add] at hcard
    simpa [zmodSqrtsCount, hr] using (by omega :
      (Finset.univ.filter fun y : ZMod p ↦ y ^ 2 = (r : ZMod p)).card = 1)
  · have hr0 : ((r : ℤ) : ZMod p) ≠ 0 := by
      rw [Int.cast_natCast, Ne, ZMod.natCast_eq_zero_iff]
      exact fun hd ↦ hr (Nat.mod_eq_zero_of_dvd hd)
    have hpow_cast : ((modPow (r % p) (p / 2) p : ℕ) : ZMod p) = (r : ZMod p) ^ (p / 2) := by
      rw [modPow_eq, ZMod.natCast_mod, Nat.cast_pow, ZMod.natCast_mod]
    have heq_iff : modPow (r % p) (p / 2) p = 1 ↔ (r : ZMod p) ^ (p / 2) = 1 := by
      refine ⟨fun h ↦ by rw [← hpow_cast, h, Nat.cast_one], fun h ↦ ?_⟩
      have hv : ((modPow (r % p) (p / 2) p : ℕ) : ZMod p).val = (1 : ZMod p).val := by
        rw [hpow_cast, h]
      rwa [ZMod.val_natCast_of_lt (modPow_lt _ _ _ hp.pos), ZMod.val_one p] at hv
    have hr_nat : (r : ZMod p) ≠ 0 := by simpa using hr0
    by_cases hpow : modPow (r % p) (p / 2) p = 1
    · have hsq : IsSquare (r : ZMod p) := (ZMod.euler_criterion p hr_nat).mpr (heq_iff.mp hpow)
      rw [(legendreSym.eq_one_iff p hr0).mpr (by simpa using hsq)] at hcard
      simpa [zmodSqrtsCount, hr, hpow] using (by omega :
        (Finset.univ.filter fun y : ZMod p ↦ y ^ 2 = (r : ZMod p)).card = 2)
    · have hnsq : ¬ IsSquare (r : ZMod p) := fun hs ↦
        hpow (heq_iff.mpr ((ZMod.euler_criterion p hr_nat).mp hs))
      rw [(legendreSym.eq_neg_one_iff p).mpr (by simpa using hnsq)] at hcard
      simpa [zmodSqrtsCount, hr, hpow] using (by omega :
        (Finset.univ.filter fun y : ZMod p ↦ y ^ 2 = (r : ZMod p)).card = 0)

private lemma sum_zmod_eq_sum_range (p : ℕ) [Fact p.Prime] (f : ZMod p → ℕ) :
    (∑ x : ZMod p, f x) = ∑ n ∈ Finset.range p, f (n : ZMod p) := by
  have himg : (Finset.range p).image ((↑) : ℕ → ZMod p) = Finset.univ := by
    ext x; simp only [Finset.mem_image, Finset.mem_range, Finset.mem_univ, iff_true]
    exact ⟨x.val, ZMod.val_lt x, ZMod.natCast_zmod_val x⟩
  have hinj : Set.InjOn ((↑) : ℕ → ZMod p) (Finset.range p) := fun m hm n hn hmn ↦ by
    simp only [Finset.coe_range, Set.mem_Iio] at hm hn
    have hval := congrArg ZMod.val hmn
    rwa [ZMod.val_natCast_of_lt hm, ZMod.val_natCast_of_lt hn] at hval
  rw [← himg, Finset.sum_image (fun m hm n hn hmn ↦ hinj hm hn hmn)]

private lemma card_zmod_shortCurve (p a₂ a₄ : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    (V : WeierstrassCurve (ZMod p)) [V.IsElliptic]
    (ha₁ : V.a₁ = 0) (ha₂ : V.a₂ = (a₂ : ZMod p)) (ha₃ : V.a₃ = 0)
    (ha₄ : V.a₄ = (a₄ : ZMod p)) (ha₆ : V.a₆ = 0) :
    Nat.card V.toAffine.Point = shortCurvePointCount p a₂ a₄ := by
  rw [card_zmod_point_eq_card_filter, shortCurvePointCount, sumRange_eq]
  congr 1
  simp only [ha₁, ha₂, ha₃, ha₄, ha₆, zero_mul, add_zero, Finset.card_filter, Fintype.sum_prod_type]
  rw [sum_zmod_eq_sum_range]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hcast :
      ((n : ZMod p) ^ 3 + (a₂ : ZMod p) * (n : ZMod p) ^ 2 + (a₄ : ZMod p) * (n : ZMod p)) =
        ((n ^ 3 + a₂ * n ^ 2 + a₄ * n : ℕ) : ZMod p) := by push_cast; rfl
  rw [← Finset.card_filter, hcast]
  exact card_filter_sq_eq p hp2 (n ^ 3 + a₂ * n ^ 2 + a₄ * n)

private lemma no_order_three_of_scaled_good_prime {a b c d : ℚ}
    (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : ¬ p ∣ 3)
    (K : ℕ) (hK : K ≠ 0) (A₂ A₄ : ℤ) (r₂ r₄ : ℕ)
    (hA₂ : (K : ℚ) ^ 2 * (inducedCurve a b c d).a₂ = A₂)
    (hA₄ : (K : ℚ) ^ 4 * (inducedCurve a b c d).a₄ = A₄)
    (hr₂ : A₂ % (p : ℤ) = r₂) (hr₄ : A₄ % (p : ℤ) = r₄)
    (hΔp : ((16 : ℤ) * (r₄ : ℤ) ^ 2 * ((r₂ : ℤ) ^ 2 - 4 * r₄)) % p ≠ 0)
    (hndvd : ¬ 3 ∣ shortCurvePointCount p r₂ r₄) :
    ∀ P : (inducedCurve a b c d).toAffine.Point, addOrderOf P ≠ 3 := by
  have : Fact p.Prime := ⟨hp⟩
  have hr₂' : (A₂ : ZMod p) = (r₂ : ZMod p) := by rw [← ZMod.intCast_mod, hr₂, Int.cast_natCast]
  have hr₄' : (A₄ : ZMod p) = (r₄ : ZMod p) := by rw [← ZMod.intCast_mod, hr₄, Int.cast_natCast]
  have hΔp' : (16 : ZMod p) * (r₄ : ZMod p) ^ 2 * ((r₂ : ZMod p) ^ 2 - 4 * (r₄ : ZMod p)) ≠ 0 := by
    intro h0; apply hΔp; apply Int.emod_eq_zero_of_dvd
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; exact h0
  let E_Z : WeierstrassCurve ℤ := { a₁ := 0, a₂ := A₂, a₃ := 0, a₄ := A₄, a₆ := 0 }
  have hΔ_eq : E_Z.Δ = 16 * A₄ ^ 2 * (A₂ ^ 2 - 4 * A₄) := by simp [E_Z, Δ, b₂, b₄, b₆, b₈]; ring
  have hΔ_mod : (E_Z.Δ : ZMod p) ≠ 0 := by rw [hΔ_eq]; push_cast; rw [hr₂', hr₄']; exact hΔp'
  have hΔ : ¬ ((p : ℤ) ∣ E_Z.Δ) := by rwa [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  let V : WeierstrassCurve (ZMod p) := E_Z.map (Int.castRingHom (ZMod p))
  have : V.IsElliptic :=
    (isElliptic_iff V).mpr (isUnit_iff_ne_zero.mpr (by rw [map_Δ]; exact hΔ_mod))
  have hcard : Nat.card V.toAffine.Point = shortCurvePointCount p r₂ r₄ :=
    card_zmod_shortCurve p r₂ r₄ hp2 V (by simp [V, E_Z]) (by simpa [V, E_Z] using hr₂')
      (by simp [V, E_Z]) (by simpa [V, E_Z] using hr₄') (by simp [V, E_Z])
  have hno3_Z := no_point_of_order_eq_of_good_prime E_Z p hΔ hp3 (hcard ▸ hndvd)
  let C : VariableChange ℚ :=
    { u := Units.mk0 (1 / (K : ℚ)) (one_div_ne_zero (Nat.cast_ne_zero.mpr hK)),
      r := 0, s := 0, t := 0 }
  have hu : ((C.u⁻¹ : ℚˣ) : ℚ) = (K : ℚ) := by simp [C]
  have hr : C.r = 0 := rfl; have hs : C.s = 0 := rfl; have ht : C.t = 0 := rfl
  have h2 : (K : ℚ) ^ 2 * ((b - a) * (d - c) + (c - a) * (d - b)) = A₂ := by
    simpa [inducedCurve_a₂] using hA₂
  have h4 : (K : ℚ) ^ 4 * ((b - a) * (d - c) * ((c - a) * (d - b))) = A₄ := by
    simpa [inducedCurve_a₄] using hA₄
  have hC_smul : C • inducedCurve a b c d = E_Z.baseChange ℚ := by
    ext
    · rw [variableChange_a₁, WeierstrassCurve.baseChange, map_a₁, inducedCurve_a₁, hs]; simp [E_Z]
    · rw [variableChange_a₂, WeierstrassCurve.baseChange, map_a₂, inducedCurve_a₁, inducedCurve_a₂,
        hu, hr, hs]; simp only [E_Z, eq_intCast]; linear_combination h2
    · rw [variableChange_a₃, WeierstrassCurve.baseChange, map_a₃, inducedCurve_a₁, inducedCurve_a₃,
        hr, ht]; simp [E_Z]
    · rw [variableChange_a₄, WeierstrassCurve.baseChange, map_a₄, inducedCurve_a₁, inducedCurve_a₃,
        inducedCurve_a₄, hu, hr, hs, ht]; simp only [E_Z, eq_intCast]; linear_combination h4
    · rw [variableChange_a₆, WeierstrassCurve.baseChange, map_a₆, inducedCurve_a₁, inducedCurve_a₃,
        inducedCurve_a₆, hr, ht]; simp [E_Z]
  let e : (E_Z.baseChange ℚ).toAffine.Point ≃+ (inducedCurve a b c d).toAffine.Point :=
    (AddEquiv.cast (M := fun W : WeierstrassCurve ℚ ↦ W.toAffine.Point) hC_smul.symm).trans
      (Affine.Point.addEquivVariableChange (inducedCurve a b c d) C)
  exact fun P hP ↦ hno3_Z (e.symm P) (by rw [e.symm.addOrderOf_eq, hP])

private lemma pr2 : Nat.Prime 2 := by decide
private lemma pr11 : Nat.Prime 11 := by decide
private lemma pr17 : Nat.Prime 17 := by decide

private lemma padicValRat_eq_of_split {p : ℕ} (hp : p.Prime) {q : ℚ} (e : ℤ)
    (m : ℤ) (n : ℕ) (hm : m.natAbs % p ≠ 0) (hn : n % p ≠ 0)
    (hq : q = (p : ℚ) ^ e * (m / n)) : padicValRat p q = e := by
  have : Fact p.Prime := ⟨hp⟩
  have hm0 : m ≠ 0 := fun h ↦ hm (by simp [h])
  have hmq : (m : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hm0
  have hnq : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr fun h ↦ hn (by simp [h])
  have hmval : padicValRat p (m : ℚ) = 0 := by
    rw [padicValRat.of_int]
    exact_mod_cast padicValInt.eq_zero_of_not_dvd
      (fun hd ↦ hm (Nat.mod_eq_zero_of_dvd (Int.natCast_dvd.mp hd)))
  have hnval : padicValRat p (n : ℚ) = 0 := by
    rw [← Int.cast_natCast, padicValRat.of_int]
    exact_mod_cast padicValInt.eq_zero_of_not_dvd
      (fun hd ↦ hn (Nat.mod_eq_zero_of_dvd (Int.natCast_dvd.mp hd)))
  rw [hq, padicValRat.mul (zpow_ne_zero e (Nat.cast_ne_zero.mpr hp.ne_zero)) (div_ne_zero hmq hnq),
    padicValRat.zpow, padicValRat.self hp.one_lt, padicValRat.div hmq hnq, hmval, hnval]
  ring

private lemma not_isSquare_of_odd_padicValRat {p : ℕ} (hp : p.Prime) {q : ℚ}
    (e : ℤ) (he : e % 2 ≠ 0) (hval : padicValRat p q = e) : ¬ IsSquare q := by
  intro hsq
  obtain ⟨_, h⟩ := Rat.isSquare_iff_even_factorization.mp hsq
  obtain ⟨k, hk⟩ := hval ▸ h p hp
  omega

private lemma torsion_z2z2_of_pos_padicVal {a b c d : ℚ}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : ¬ p ∣ 3)
    (K : ℕ) (hK : K ≠ 0) (A₂ A₄ : ℤ) (r₂ r₄ : ℕ)
    (hA₂ : (K : ℚ) ^ 2 * (inducedCurve a b c d).a₂ = A₂)
    (hA₄ : (K : ℚ) ^ 4 * (inducedCurve a b c d).a₄ = A₄)
    (hr₂ : A₂ % (p : ℤ) = r₂) (hr₄ : A₄ % (p : ℤ) = r₄)
    (hΔp : ((16 : ℤ) * (r₄ : ℤ) ^ 2 * ((r₂ : ℤ) ^ 2 - 4 * r₄)) % p ≠ 0)
    (hndvd : ¬ 3 ∣ shortCurvePointCount p r₂ r₄)
    (hp1 : 0 < (b - a) * (d - c)) (hp2' : 0 < (c - a) * (d - b))
    (q : ℕ) (hq : q.Prime) (e : ℤ) (he : e % 2 ≠ 0) (m n : ℕ) (hm : m % q ≠ 0) (hn : n % q ≠ 0)
    (hsplit : (b - a) * (d - c) = (q : ℚ) ^ e * (m / n)) :
    Nonempty (AddCommGroup.torsion (inducedCurve a b c d).toAffine.Point ≃+ ZMod 2 × ZMod 2) :=
  torsion_addEquiv_z2_prod_z2_of_no_order_three_four
    (exists_k_mem_two_four_six_eight_torsion_addEquiv hab hac had hbc hbd hcd)
    (no_order_three_of_scaled_good_prime p hp hp2 hp3 K hK A₂ A₄ r₂ r₄ hA₂ hA₄ hr₂ hr₄ hΔp hndvd)
    (no_order_four_of_pos_of_not_isSquare
      (inducedCurve_isElliptic_of_pairwise_ne hab hac had hbc hbd hcd) hab hac had hbc hbd hcd
      hp1 hp2' (not_isSquare_of_odd_padicValRat hq e he
        (padicValRat_eq_of_split hq e m n (by simpa using hm) hn (by simpa using hsplit))))

end Certificates

/-! ### Section 2.1: Subquadruples of Gibbs's sextuples -/

section Section21

/-- First subquadruple of Gibbs's sextuples (`arXiv:2105.07293v1`, Section 2.1;
computational rank $9$). -/
def gibbsQuad1 : ℚ × ℚ × ℚ × ℚ :=
  (1218560 / 31752611, 111 / 77, 34191 / 19712, 1155 / 16)

theorem gibbsQuad1_def :
    gibbsQuad1 = (1218560 / 31752611, 111 / 77, 34191 / 19712, 1155 / 16) := by rw [gibbsQuad1]

/-- Second subquadruple of Gibbs's sextuples (`arXiv:2105.07293v1`, Section 2.1;
computational rank $9$). -/
def gibbsQuad2 : ℚ × ℚ × ℚ × ℚ :=
  (8064 / 597529, 1408 / 75, 16225 / 48, 3337875 / 16)

theorem gibbsQuad2_def :
    gibbsQuad2 = (8064 / 597529, 1408 / 75, 16225 / 48, 3337875 / 16) := by rw [gibbsQuad2]

/-- Third subquadruple of Gibbs's sextuples (`arXiv:2105.07293v1`, Section 2.1;
computational rank $9$). -/
def gibbsQuad3 : ℚ × ℚ × ℚ × ℚ :=
  (43875 / 232324, 71200 / 47961, 1633824 / 623045, 671 / 20)

theorem gibbsQuad3_def :
    gibbsQuad3 = (43875 / 232324, 71200 / 47961, 1633824 / 623045, 671 / 20) := by rw [gibbsQuad3]

/-- `gibbsQuad1` is a rational Diophantine quadruple. -/
theorem isRationalDiophantineQuadruple_gibbsQuad1 :
    IsRationalDiophantineQuadruple
      gibbsQuad1.1 gibbsQuad1.2.1 gibbsQuad1.2.2.1 gibbsQuad1.2.2.2 := by
  rw [gibbsQuad1_def]
  exact isRationalDiophantineQuadruple_of_witnesses
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (r_ab := 19199 / 18689) (r_ac := 19301 / 18689) (r_ad := 3299 / 1699)
    (r_bc := 2305 / 1232) (r_bd := 41 / 4) (r_cd := 719 / 64)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- `gibbsQuad2` is a rational Diophantine quadruple. -/
theorem isRationalDiophantineQuadruple_gibbsQuad2 :
    IsRationalDiophantineQuadruple
      gibbsQuad2.1 gibbsQuad2.2.1 gibbsQuad2.2.2.1 gibbsQuad2.2.2.2 := by
  rw [gibbsQuad2_def]
  exact isRationalDiophantineQuadruple_of_witnesses
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (r_ab := 4327 / 3865) (r_ac := 1823 / 773) (r_ad := 41023 / 773)
    (r_bc := 239 / 3) (r_bd := 1979) (r_cd := 134359 / 16)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- `gibbsQuad3` is a rational Diophantine quadruple. -/
theorem isRationalDiophantineQuadruple_gibbsQuad3 :
    IsRationalDiophantineQuadruple
      gibbsQuad3.1 gibbsQuad3.2.1 gibbsQuad3.2.2.1 gibbsQuad3.2.2.2 := by
  rw [gibbsQuad3_def]
  exact isRationalDiophantineQuadruple_of_witnesses
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (r_ab := 19907 / 17593) (r_ac := 104027 / 85073) (r_ad := 2611 / 964)
    (r_bc := 57001 / 25769) (r_bd := 1561 / 219) (r_cd := 16649 / 1765)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- The elliptic curve induced by `gibbsQuad1` has rational torsion subgroup isomorphic to
$\mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/2\mathbb{Z}$. -/
theorem gibbsQuad1_torsion :
    Nonempty (AddCommGroup.torsion (inducedCurve
      gibbsQuad1.1 gibbsQuad1.2.1 gibbsQuad1.2.2.1 gibbsQuad1.2.2.2).toAffine.Point ≃+
      ZMod 2 × ZMod 2) := by
  rw [gibbsQuad1_def]
  exact torsion_z2z2_of_pos_padicVal
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    23 (by decide) (by decide) (by decide) 8372672 (by decide)
    15342029883293553 58295560372982091240798342493296 7 5
    (by simp only [inducedCurve_a₂]; norm_num) (by simp only [inducedCurve_a₄]; norm_num)
    (by decide) (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    3 (by decide) 1 (by decide) 13125247023463 398304752384
    (by decide) (by decide) (by norm_num)

/-- The elliptic curve induced by `gibbsQuad2` has rational torsion subgroup isomorphic to
$\mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/2\mathbb{Z}$. -/
theorem gibbsQuad2_torsion :
    Nonempty (AddCommGroup.torsion (inducedCurve
      gibbsQuad2.1 gibbsQuad2.2.1 gibbsQuad2.2.2.1 gibbsQuad2.2.2.2).toAffine.Point ≃+
      ZMod 2 × ZMod 2) := by
  rw [gibbsQuad2_def]
  exact torsion_z2z2_of_pos_padicVal
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    41 (by decide) (by decide) (by decide) 185520 (by decide)
    2561193627614655241 326343511881369637424290089000140800 11 28
    (by simp only [inducedCurve_a₂]; norm_num) (by simp only [inducedCurve_a₄]; norm_num)
    (by decide) (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    2 (by decide) 7 (by decide) 164159657389 5377761
    (by decide) (by decide) (by norm_num)

/-- The elliptic curve induced by `gibbsQuad3` has rational torsion subgroup isomorphic to
$\mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/2\mathbb{Z}$. -/
theorem gibbsQuad3_torsion :
    Nonempty (AddCommGroup.torsion (inducedCurve
      gibbsQuad3.1 gibbsQuad3.2.1 gibbsQuad3.2.2.1 gibbsQuad3.2.2.2).toAffine.Point ≃+
      ZMod 2 × ZMod 2) := by
  rw [gibbsQuad3_def]
  exact torsion_z2z2_of_pos_padicVal
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    11 (by decide) (by decide) (by decide) 372619740 (by decide)
    16398048888678989806 60280107010044823404717526598492012625 10 5
    (by simp only [inducedCurve_a₂]; norm_num) (by simp only [inducedCurve_a₄]; norm_num)
    (by decide) (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    5 (by decide) 1 (by decide) 184693687806131 23044891392144
    (by decide) (by decide) (by norm_num)

end Section21

/-! ### Section 2.2: Two-parameter family `(a, t)` and infinite `ZMod 2 × ZMod 2` family -/

section Section22

/-- Second coordinate `b(a, t)` of the two-parameter Diophantine quadruple family
(`arXiv:2105.07293v1`, Section 2.2). -/
def sec2B (a t : ℚ) : ℚ :=
  (t ^ 2 - 2 * a * t - 4 * t + 3) * (t ^ 2 - 2 * a * t + 4 * t + 3) / (16 * t ^ 2 * a)

theorem sec2B_def (a t : ℚ) :
    sec2B a t =
      (t ^ 2 - 2 * a * t - 4 * t + 3) * (t ^ 2 - 2 * a * t + 4 * t + 3) / (16 * t ^ 2 * a) := by
  rw [sec2B]

/-- Third coordinate `c(a, t)` of the two-parameter Diophantine quadruple family
(`arXiv:2105.07293v1`, Section 2.2). -/
def sec2C (a t : ℚ) : ℚ :=
  (t ^ 2 + 2 * a * t + 4 * t + 3) * (t ^ 2 + 2 * a * t - 4 * t + 3) / (16 * t ^ 2 * a)

theorem sec2C_def (a t : ℚ) :
    sec2C a t =
      (t ^ 2 + 2 * a * t + 4 * t + 3) * (t ^ 2 + 2 * a * t - 4 * t + 3) / (16 * t ^ 2 * a) := by
  rw [sec2C]

/-- Fourth coordinate `d(a, t)` of the two-parameter Diophantine quadruple family
(`arXiv:2105.07293v1`, Section 2.2). -/
def sec2D (a t : ℚ) : ℚ :=
  (t - 1) * (t + 3) * (t - 3) * (t + 1) / (4 * t ^ 2 * a)

theorem sec2D_def (a t : ℚ) :
    sec2D a t = (t - 1) * (t + 3) * (t - 3) * (t + 1) / (4 * t ^ 2 * a) := by rw [sec2D]

private lemma sec2B_sub (a t : ℚ) (ha : a ≠ 0) (ht : t ≠ 0) :
    sec2B a t - a = (t ^ 2 - 6 * a * t - 9) * (t ^ 2 + 2 * a * t - 1) / (16 * a * t ^ 2) := by
  rw [sec2B_def]; field_simp [ha, ht]; ring

private lemma sec2D_sub_C (a t : ℚ) (ha : a ≠ 0) (ht : t ≠ 0) :
    sec2D a t - sec2C a t =
      (t ^ 2 - 2 * a * t - 9) * (3 * t ^ 2 + 2 * a * t - 3) / (16 * a * t ^ 2) := by
  rw [sec2D_def, sec2C_def]; field_simp [ha, ht]; ring

private lemma sec2C_sub (a t : ℚ) (ha : a ≠ 0) (ht : t ≠ 0) :
    sec2C a t - a = (t ^ 2 - 2 * a * t - 1) * (t ^ 2 + 6 * a * t - 9) / (16 * a * t ^ 2) := by
  rw [sec2C_def]; field_simp [ha, ht]; ring

private lemma sec2D_sub_B (a t : ℚ) (ha : a ≠ 0) (ht : t ≠ 0) :
    sec2D a t - sec2B a t =
      (3 * t ^ 2 - 2 * a * t - 3) * (t ^ 2 + 2 * a * t - 9) / (16 * a * t ^ 2) := by
  rw [sec2D_def, sec2B_def]; field_simp [ha, ht]; ring

/-- Regularity of the triple `{a, sec2B a t, sec2C a t}` for `a ≠ 0` and `t ≠ 0`. -/
theorem sec2_triple_abc_regular {a t : ℚ} (ha : a ≠ 0) (ht : t ≠ 0) :
    let b := sec2B a t; let c := sec2C a t
    let r := (t ^ 2 - 2 * a * t + 3) / (4 * t)
    r ^ 2 = a * b + 1 ∧ c = a + b + 2 * r ∧ (c - a - b) ^ 2 = 4 * (a * b + 1) := by
  dsimp only; rw [sec2B_def, sec2C_def]
  refine ⟨?_, ?_, ?_⟩ <;> field_simp [ha, ht] <;> ring

/-- Regularity of the triple `{sec2B a t, sec2C a t, sec2D a t}` for `a ≠ 0` and `t ≠ 0`. -/
theorem sec2_triple_bcd_regular {a t : ℚ} (ha : a ≠ 0) (ht : t ≠ 0) :
    let b := sec2B a t; let c := sec2C a t; let d := sec2D a t
    let s := (-4 * a ^ 2 * t ^ 2 + t ^ 4 - 10 * t ^ 2 + 9) / (16 * a * t ^ 2)
    s ^ 2 = b * c + 1 ∧ d = b + c + 2 * s ∧ (d - b - c) ^ 2 = 4 * (b * c + 1) := by
  dsimp only; rw [sec2B_def, sec2C_def, sec2D_def]
  refine ⟨?_, ?_, ?_⟩ <;> field_simp [ha, ht] <;> ring

/-- Whenever `a, b, c, d` are nonzero and pairwise distinct (`a ≠ 0`, `t ≠ 0`),
`(a, sec2B a t, sec2C a t, sec2D a t)` is a rational Diophantine quadruple. -/
theorem sec2_isRationalDiophantineQuadruple {a t : ℚ} (ha : a ≠ 0) (ht : t ≠ 0)
    (hb : sec2B a t ≠ 0) (hc : sec2C a t ≠ 0) (hd : sec2D a t ≠ 0)
    (hab : a ≠ sec2B a t) (hac : a ≠ sec2C a t) (had : a ≠ sec2D a t)
    (hbc : sec2B a t ≠ sec2C a t) (hbd : sec2B a t ≠ sec2D a t) (hcd : sec2C a t ≠ sec2D a t) :
    IsRationalDiophantineQuadruple a (sec2B a t) (sec2C a t) (sec2D a t) := by
  refine isRationalDiophantineQuadruple_of_witnesses ha hb hc hd hab hac had hbc hbd hcd
    (r_ab := (t ^ 2 - 2 * a * t + 3) / (4 * t))
    (r_ac := (2 * a * t + t ^ 2 + 3) / (4 * t))
    (r_ad := (t ^ 2 - 3) / (2 * t))
    (r_bc := (-4 * a ^ 2 * t ^ 2 + t ^ 4 - 10 * t ^ 2 + 9) / (16 * a * t ^ 2))
    (r_bd := (-2 * a * t ^ 3 - 6 * a * t + t ^ 4 - 10 * t ^ 2 + 9) / (8 * a * t ^ 2))
    (r_cd := (2 * a * t ^ 3 + 6 * a * t + t ^ 4 - 10 * t ^ 2 + 9) / (8 * a * t ^ 2))
    ?_ ?_ ?_ ?_ ?_ ?_
  all_goals simp only [sec2B_def, sec2C_def, sec2D_def]; field_simp [ha, ht]; ring

/-- Coefficient $A_1(a, t)$ of the transformed model `y^2 = x^3 + A_1 x^2 + B_1 x`
(`arXiv:2105.07293v1`, Section 2.2). -/
def sec2A1 (a t : ℚ) : ℚ :=
  6 * t ^ 8 - 48 * t ^ 6 * a ^ 2 + 96 * t ^ 4 * a ^ 4 - 120 * t ^ 6 +
    992 * t ^ 4 * a ^ 2 + 708 * t ^ 4 - 432 * t ^ 2 * a ^ 2 - 1080 * t ^ 2 + 486

theorem sec2A1_def (a t : ℚ) :
    sec2A1 a t =
      6 * t ^ 8 - 48 * t ^ 6 * a ^ 2 + 96 * t ^ 4 * a ^ 4 - 120 * t ^ 6 +
        992 * t ^ 4 * a ^ 2 + 708 * t ^ 4 - 432 * t ^ 2 * a ^ 2 - 1080 * t ^ 2 + 486 := by
  rw [sec2A1]

/-- Coefficient $B_1(a, t)$ of the transformed model `y^2 = x^3 + A_1 x^2 + B_1 x`
(`arXiv:2105.07293v1`, Section 2.2). -/
def sec2B1 (a t : ℚ) : ℚ :=
  (t ^ 2 + 2 * a * t - 1) * (t ^ 2 - 6 * a * t - 9) * (3 * t ^ 2 + 2 * a * t - 3) *
    (t ^ 2 - 2 * a * t - 9) * (t ^ 2 + 6 * a * t - 9) * (t ^ 2 - 2 * a * t - 1) *
    (t ^ 2 + 2 * a * t - 9) * (3 * t ^ 2 - 2 * a * t - 3)

theorem sec2B1_def (a t : ℚ) :
    sec2B1 a t =
      (t ^ 2 + 2 * a * t - 1) * (t ^ 2 - 6 * a * t - 9) * (3 * t ^ 2 + 2 * a * t - 3) *
        (t ^ 2 - 2 * a * t - 9) * (t ^ 2 + 6 * a * t - 9) * (t ^ 2 - 2 * a * t - 1) *
        (t ^ 2 + 2 * a * t - 9) * (3 * t ^ 2 - 2 * a * t - 3) := by
  rw [sec2B1]

/-- The transformed Weierstrass model $y^2 = x^3 + A_1 x^2 + B_1 x$ of the Section 2.2 family. -/
def sec2ModelCurve (a t : ℚ) : WeierstrassCurve ℚ :=
  { a₁ := 0, a₂ := sec2A1 a t, a₃ := 0, a₄ := sec2B1 a t, a₆ := 0 }

@[simp] theorem sec2ModelCurve_a₁ (a t : ℚ) : (sec2ModelCurve a t).a₁ = 0 := by rw [sec2ModelCurve]
@[simp] theorem sec2ModelCurve_a₂ (a t : ℚ) : (sec2ModelCurve a t).a₂ = sec2A1 a t := by
  rw [sec2ModelCurve]
@[simp] theorem sec2ModelCurve_a₃ (a t : ℚ) : (sec2ModelCurve a t).a₃ = 0 := by rw [sec2ModelCurve]
@[simp] theorem sec2ModelCurve_a₄ (a t : ℚ) : (sec2ModelCurve a t).a₄ = sec2B1 a t := by
  rw [sec2ModelCurve]
@[simp] theorem sec2ModelCurve_a₆ (a t : ℚ) : (sec2ModelCurve a t).a₆ = 0 := by rw [sec2ModelCurve]

theorem sec2ModelCurve_def (a t : ℚ) :
    sec2ModelCurve a t = { a₁ := 0, a₂ := sec2A1 a t, a₃ := 0, a₄ := sec2B1 a t, a₆ := 0 } := by
  rw [sec2ModelCurve]

/-- Explicit `VariableChange ℚ` with `u = 1 / (16 * a * t ^ 2)` mapping `inducedCurve` of the
Section 2.2 family to `sec2ModelCurve a t`. -/
def sec2VariableChange (a t : ℚ) (ha : a ≠ 0) (ht : t ≠ 0) :
    WeierstrassCurve.VariableChange ℚ :=
  { u := Units.mk0 (1 / (16 * a * t ^ 2))
      (one_div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) ha) (pow_ne_zero 2 ht))),
    r := 0, s := 0, t := 0 }

/-- The change of variables `sec2VariableChange a t ha ht` transforms
`inducedCurve a (sec2B a t) (sec2C a t) (sec2D a t)` into `sec2ModelCurve a t`. -/
theorem sec2VariableChange_smul_inducedCurve {a t : ℚ} (ha : a ≠ 0) (ht : t ≠ 0) :
    sec2VariableChange a t ha ht • inducedCurve a (sec2B a t) (sec2C a t) (sec2D a t) =
      sec2ModelCurve a t := by
  have hu : (((sec2VariableChange a t ha ht).u⁻¹ : ℚˣ) : ℚ) = 16 * a * t ^ 2 := by
    simp [sec2VariableChange]
  have hr : (sec2VariableChange a t ha ht).r = 0 := rfl
  have hs : (sec2VariableChange a t ha ht).s = 0 := rfl
  have ht' : (sec2VariableChange a t ha ht).t = 0 := rfl
  ext
  · rw [variableChange_a₁, sec2ModelCurve_a₁, inducedCurve_a₁, hs]; ring
  · rw [variableChange_a₂, sec2ModelCurve_a₂, inducedCurve_a₁, inducedCurve_a₂, hu, hr, hs,
      sec2B_sub a t ha ht, sec2D_sub_C a t ha ht, sec2C_sub a t ha ht, sec2D_sub_B a t ha ht,
      sec2A1_def]
    field_simp [ha, ht]; ring
  · rw [variableChange_a₃, sec2ModelCurve_a₃, inducedCurve_a₁, inducedCurve_a₃, hr, ht']; ring
  · rw [variableChange_a₄, sec2ModelCurve_a₄, inducedCurve_a₁, inducedCurve_a₃, inducedCurve_a₄,
      hu, hr, hs, ht', sec2B_sub a t ha ht, sec2D_sub_C a t ha ht, sec2C_sub a t ha ht,
      sec2D_sub_B a t ha ht, sec2B1_def]
    field_simp [ha, ht]; ring
  · rw [variableChange_a₆, sec2ModelCurve_a₆, inducedCurve_a₁, inducedCurve_a₃, inducedCurve_a₆,
      hr, ht']; ring

/-- Explicit isomorphism of rational point groups between `sec2ModelCurve a t` and the
induced curve of the Section 2.2 family. -/
def sec2ModelCurveAddEquiv {a t : ℚ} (ha : a ≠ 0) (ht : t ≠ 0) :
    (sec2ModelCurve a t).toAffine.Point ≃+
      (inducedCurve a (sec2B a t) (sec2C a t) (sec2D a t)).toAffine.Point :=
  (AddEquiv.cast (M := fun W : WeierstrassCurve ℚ ↦ W.toAffine.Point)
    (sec2VariableChange_smul_inducedCurve ha ht).symm).trans
    (Affine.Point.addEquivVariableChange _ (sec2VariableChange a t ha ht))

/-- When $a = (v^2 - 1)/(2v)$, four quadratic factors of `sec2B1 a t` split into eight linear
factors in $t$ (`arXiv:2105.07293v1`, Section 2.2). -/
theorem sec2B1_factorization_of_a_eq {v t : ℚ} (hv : v ≠ 0) :
    sec2B1 ((v ^ 2 - 1) / (2 * v)) t =
      (t - 3 * v) * (t - v) * (t + v) * (t + 3 * v) *
        (t * v - 3) * (t * v - 1) * (t * v + 1) * (t * v + 3) *
        (t ^ 2 * v - t * v ^ 2 + t - 9 * v) * (t ^ 2 * v + t * v ^ 2 - t - 9 * v) *
        (3 * t ^ 2 * v - t * v ^ 2 + t - 3 * v) * (3 * t ^ 2 * v + t * v ^ 2 - t - 3 * v) /
        v ^ 8 := by
  rw [sec2B1_def]
  have h1 : t ^ 2 + 2 * ((v ^ 2 - 1) / (2 * v)) * t - 1 = (t + v) * (t * v - 1) / v := by
    field_simp [hv]; ring
  have h2 : t ^ 2 - 6 * ((v ^ 2 - 1) / (2 * v)) * t - 9 = (t - 3 * v) * (t * v + 3) / v := by
    field_simp [hv]; ring
  have h3 : 3 * t ^ 2 + 2 * ((v ^ 2 - 1) / (2 * v)) * t - 3 =
      (3 * t ^ 2 * v + t * v ^ 2 - t - 3 * v) / v := by field_simp [hv]; ring
  have h4 : t ^ 2 - 2 * ((v ^ 2 - 1) / (2 * v)) * t - 9 =
      (t ^ 2 * v - t * v ^ 2 + t - 9 * v) / v := by field_simp [hv]; ring
  have h5 : t ^ 2 + 6 * ((v ^ 2 - 1) / (2 * v)) * t - 9 = (t + 3 * v) * (t * v - 3) / v := by
    field_simp [hv]; ring
  have h6 : t ^ 2 - 2 * ((v ^ 2 - 1) / (2 * v)) * t - 1 = (t - v) * (t * v + 1) / v := by
    field_simp [hv]; ring
  have h7 : t ^ 2 + 2 * ((v ^ 2 - 1) / (2 * v)) * t - 9 =
      (t ^ 2 * v + t * v ^ 2 - t - 9 * v) / v := by field_simp [hv]; ring
  have h8 : 3 * t ^ 2 - 2 * ((v ^ 2 - 1) / (2 * v)) * t - 3 =
      (3 * t ^ 2 * v - t * v ^ 2 + t - 3 * v) / v := by field_simp [hv]; ring
  rw [h1, h2, h3, h4, h5, h6, h7, h8]; simp only [div_eq_mul_inv]; ring

private def sec2A1Int (t : ℤ) : ℤ :=
  6 * t ^ 8 - 48 * t ^ 6 + 96 * t ^ 4 - 120 * t ^ 6 + 992 * t ^ 4 + 708 * t ^ 4 -
    432 * t ^ 2 - 1080 * t ^ 2 + 486

private def sec2B1Int (t : ℤ) : ℤ :=
  (t ^ 2 + 2 * t - 1) * (t ^ 2 - 6 * t - 9) * (3 * t ^ 2 + 2 * t - 3) * (t ^ 2 - 2 * t - 9) *
    (t ^ 2 + 6 * t - 9) * (t ^ 2 - 2 * t - 1) * (t ^ 2 + 2 * t - 9) * (3 * t ^ 2 - 2 * t - 3)

private lemma fam_A1_mod11 {t : ℤ} (ht : (t : ZMod 11) = 4) : (sec2A1Int t : ZMod 11) = 6 := by
  dsimp only [sec2A1Int]; push_cast; rw [ht]; decide

private lemma fam_B1_mod11 {t : ℤ} (ht : (t : ZMod 11) = 4) : (sec2B1Int t : ZMod 11) = 4 := by
  dsimp only [sec2B1Int]; push_cast; rw [ht]; decide

private lemma fam_card_11 : ¬ 3 ∣ shortCurvePointCount 11 6 4 := by decide

private lemma fam_P1_mod11 {t : ℤ} (ht : (t : ZMod 11) = 4) :
    (((t ^ 2 - 6 * t - 9) * (t ^ 2 - 2 * t - 9) *
      (t ^ 2 + 2 * t - 1) * (3 * t ^ 2 + 2 * t - 3) : ℤ) : ZMod 11) = 10 := by
  push_cast; rw [ht]; decide

private lemma int_emod_11_of_zmod {x : ℤ} {r : ℕ} (hr : r < 11)
    (hx : (x : ZMod 11) = (r : ZMod 11)) : x % 11 = r := by
  have hz : ((x - r : ℤ) : ZMod 11) = 0 := by push_cast; rw [hx]; ring
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hz
  obtain ⟨q, hq⟩ := hz
  omega

private lemma not_isSquare_ten_mod11 : ¬ IsSquare (10 : ZMod 11) := by decide

private lemma fam_strict_order {t : ℚ} (ht : 15 ≤ t) :
    1 < sec2B 1 t ∧ sec2B 1 t < sec2C 1 t ∧ sec2C 1 t < sec2D 1 t := by
  have ht0 : 0 < t := by linarith
  have hden16 : 0 < 16 * t ^ 2 * 1 := by positivity
  rw [sec2B_def, sec2C_def, sec2D_def]
  refine ⟨?_, ?_, ?_⟩
  · rw [one_lt_div hden16]
    have : 0 < (t ^ 2 - 6 * t - 9) * (t ^ 2 + 2 * t - 1) := mul_pos (by nlinarith) (by nlinarith)
    nlinarith
  · rw [div_lt_div_iff_of_pos_right hden16]; nlinarith
  · rw [div_lt_div_iff₀ hden16 (by positivity)]
    have : 0 < (t ^ 2 - 2 * t - 9) * (3 * t ^ 2 + 2 * t - 3) :=
      mul_pos (by nlinarith) (by nlinarith)
    nlinarith

private lemma not_isSquare_rat_of_not_isSquare_zmod (p : ℕ) (hp : p.Prime) {m : ℤ}
    (hm : ¬ IsSquare (m : ZMod p)) : ¬ IsSquare (m : ℚ) := by
  have : Fact p.Prime := ⟨hp⟩
  rintro ⟨q, hq⟩
  have hmul : (m : ℤ) * (q.den : ℤ) ^ 2 = q.num ^ 2 := by
    have hq' : (m : ℚ) = q ^ 2 := by linear_combination hq
    rw [(Rat.num_div_den q).symm, div_pow] at hq'
    exact_mod_cast (show (m : ℚ) * (q.den : ℚ) ^ 2 = (q.num : ℚ) ^ 2 by
      rw [hq', div_mul_cancel₀ _ (pow_ne_zero 2 (Nat.cast_ne_zero.mpr q.den_nz))])
  have hdvd_den : ¬ p ∣ q.den := fun hd ↦ hp.not_dvd_one (q.reduced ▸ Nat.dvd_gcd
    (Int.natCast_dvd.mp (Int.Prime.dvd_pow' hp (hmul ▸
      dvd_mul_of_dvd_right (dvd_pow (Int.natCast_dvd_natCast.mpr hd) (by decide)) _))) hd)
  have hden_zmod : ((q.den : ℤ) : ZMod p) ≠ 0 := by
    rw [Int.cast_natCast, Ne, ZMod.natCast_eq_zero_iff]; exact hdvd_den
  have hmod : (m : ZMod p) * ((q.den : ℤ) : ZMod p) ^ 2 = ((q.num : ℤ) : ZMod p) ^ 2 := by
    have := congrArg (Int.cast : ℤ → ZMod p) hmul; push_cast at this ⊢; exact this
  refine hm ⟨((q.num : ℤ) : ZMod p) * ((q.den : ℤ) : ZMod p)⁻¹, ?_⟩
  have hinv : ((q.den : ℤ) : ZMod p) * ((q.den : ℤ) : ZMod p)⁻¹ = 1 := mul_inv_cancel₀ hden_zmod
  calc (m : ZMod p)
      = (m : ZMod p) * (((q.den : ℤ) : ZMod p) * ((q.den : ℤ) : ZMod p)⁻¹) ^ 2 := by
          rw [hinv, one_pow, mul_one]
    _ = ((m : ZMod p) * ((q.den : ℤ) : ZMod p) ^ 2) * ((q.den : ℤ) : ZMod p)⁻¹ ^ 2 := by ring
    _ = (((q.num : ℤ) : ZMod p) * ((q.den : ℤ) : ZMod p)⁻¹) *
          (((q.num : ℤ) : ZMod p) * ((q.den : ℤ) : ZMod p)⁻¹) := by rw [hmod]; ring

/-- For every `n ≥ 1`, the specialization `a = 1`, `t = 11 * n + 4` yields a rational Diophantine
quadruple. -/
theorem fam_isRationalDiophantineQuadruple (n : ℕ) (hn : 1 ≤ n) :
    IsRationalDiophantineQuadruple 1 (sec2B 1 (11 * (n : ℚ) + 4))
      (sec2C 1 (11 * (n : ℚ) + 4)) (sec2D 1 (11 * (n : ℚ) + 4)) := by
  have hn' : (1 : ℚ) ≤ n := by exact_mod_cast hn
  have ht : (15 : ℚ) ≤ 11 * (n : ℚ) + 4 := by linarith
  obtain ⟨h1b, hbc, hcd⟩ := fam_strict_order ht
  exact sec2_isRationalDiophantineQuadruple one_ne_zero (by linarith)
    (by linarith) (by linarith) (by linarith)
    h1b.ne (h1b.trans hbc).ne (h1b.trans (hbc.trans hcd)).ne hbc.ne (hbc.trans hcd).ne hcd.ne

/-- For every `n ≥ 1`, the elliptic curve induced by the quadruple `(1, b, c, d)` at
`t = 11 * n + 4` has torsion subgroup isomorphic to `ZMod 2 × ZMod 2`. -/
theorem fam_torsion (n : ℕ) (hn : 1 ≤ n) :
    Nonempty (AddCommGroup.torsion (inducedCurve 1 (sec2B 1 (11 * (n : ℚ) + 4))
      (sec2C 1 (11 * (n : ℚ) + 4)) (sec2D 1 (11 * (n : ℚ) + 4))).toAffine.Point ≃+
      ZMod 2 × ZMod 2) := by
  set t : ℚ := 11 * (n : ℚ) + 4
  have hn' : (1 : ℚ) ≤ n := by exact_mod_cast hn
  have ht : (15 : ℚ) ≤ t := by linarith
  have ht0 : t ≠ 0 := by linarith
  obtain ⟨h1b, hbc, hcd⟩ := fam_strict_order ht
  have hk := exists_k_mem_two_four_six_eight_torsion_addEquiv
    (a := 1) (b := sec2B 1 t) (c := sec2C 1 t) (d := sec2D 1 t)
    h1b.ne (h1b.trans hbc).ne (h1b.trans (hbc.trans hcd)).ne hbc.ne (hbc.trans hcd).ne hcd.ne
  have hE := inducedCurve_isElliptic_of_pairwise_ne
    (a := 1) (b := sec2B 1 t) (c := sec2C 1 t) (d := sec2D 1 t)
    h1b.ne (h1b.trans hbc).ne (h1b.trans (hbc.trans hcd)).ne hbc.ne (hbc.trans hcd).ne hcd.ne
  let tz : ℤ := 11 * (n : ℤ) + 4
  have htz : (tz : ℚ) = t := by dsimp only [tz, t]; push_cast; ring
  have htz_pos : 0 < tz := by dsimp only [tz]; omega
  let K : ℕ := 16 * tz.natAbs ^ 2
  have hK : K ≠ 0 := by dsimp only [K]; positivity
  have htz_abs : (tz.natAbs : ℚ) = tz := by
    rw [← Int.cast_natCast, Int.natAbs_of_nonneg htz_pos.le]
  have hKq : (K : ℚ) = 16 * t ^ 2 := by dsimp only [K]; push_cast; rw [htz_abs, htz]
  have htz_mod : (tz : ZMod 11) = (4 : ZMod 11) := by
    dsimp only [tz]; push_cast; rw [show (11 : ZMod 11) = 0 by decide]; ring
  have hno3 := no_order_three_of_scaled_good_prime
    (a := 1) (b := sec2B 1 t) (c := sec2C 1 t) (d := sec2D 1 t)
    11 pr11 (by decide) (by decide) K hK (sec2A1Int tz) (sec2B1Int tz) 6 4
    (by
      rw [inducedCurve_a₂, hKq, sec2B_sub 1 t one_ne_zero ht0, sec2D_sub_C 1 t one_ne_zero ht0,
        sec2C_sub 1 t one_ne_zero ht0, sec2D_sub_B 1 t one_ne_zero ht0]
      simp only [sec2A1Int]; push_cast; rw [htz]; field_simp [ht0]; ring)
    (by
      rw [inducedCurve_a₄, hKq, sec2B_sub 1 t one_ne_zero ht0, sec2D_sub_C 1 t one_ne_zero ht0,
        sec2C_sub 1 t one_ne_zero ht0, sec2D_sub_B 1 t one_ne_zero ht0]
      simp only [sec2B1Int]; push_cast; rw [htz]; field_simp [ht0])
    (int_emod_11_of_zmod (by decide) (fam_A1_mod11 htz_mod))
    (int_emod_11_of_zmod (by decide) (fam_B1_mod11 htz_mod))
    (by decide) fam_card_11
  let P₁ : ℤ := (tz ^ 2 - 6 * tz - 9) * (tz ^ 2 - 2 * tz - 9) *
    (tz ^ 2 + 2 * tz - 1) * (3 * tz ^ 2 + 2 * tz - 3)
  have hP1_eq : (16 * t ^ 2) ^ 2 * ((sec2B 1 t - 1) * (sec2D 1 t - sec2C 1 t)) = (P₁ : ℚ) := by
    rw [sec2B_sub 1 t one_ne_zero ht0, sec2D_sub_C 1 t one_ne_zero ht0]
    dsimp only [P₁]; push_cast; rw [htz]; field_simp [ht0]
  have hnsq_P1 : ¬ IsSquare (P₁ : ℚ) := not_isSquare_rat_of_not_isSquare_zmod 11 pr11
    (by rw [fam_P1_mod11 htz_mod]; exact not_isSquare_ten_mod11)
  have hnsq_p1 : ¬ IsSquare ((sec2B 1 t - 1) * (sec2D 1 t - sec2C 1 t)) := fun ⟨s, hs⟩ ↦
    hnsq_P1 ⟨16 * t ^ 2 * s, by linear_combination -hP1_eq + (16 * t ^ 2) ^ 2 * hs⟩
  exact torsion_addEquiv_z2_prod_z2_of_no_order_three_four hk hno3
    (no_order_four_of_pos_of_not_isSquare hE h1b.ne (h1b.trans hbc).ne
      (h1b.trans (hbc.trans hcd)).ne hbc.ne (hbc.trans hcd).ne hcd.ne
      (mul_pos (sub_pos.mpr h1b) (sub_pos.mpr hcd))
      (mul_pos (sub_pos.mpr (h1b.trans hbc)) (sub_pos.mpr (hbc.trans hcd))) hnsq_p1)

/-- There exist infinitely many rational Diophantine quadruples whose induced elliptic curve has
rational torsion subgroup isomorphic to `ℤ/2ℤ × ℤ/2ℤ` (`arXiv:2105.07293v1`, Abstract, Section 1,
and Section 2). -/
theorem infinite_quadrupleFinset_torsion_z2_prod_z2 :
    Set.Infinite {S : Finset ℚ | ∃ a b c d : ℚ,
      S = quadrupleFinset a b c d ∧ IsRationalDiophantineQuadruple a b c d ∧
      Nonempty (AddCommGroup.torsion
        (inducedCurve a b c d).toAffine.Point ≃+ ZMod 2 × ZMod 2)} := by
  let tSeq : ℕ → ℚ := fun k ↦ 11 * ((k + 1 : ℕ) : ℚ) + 4
  let aSeq : ℕ → ℚ := fun _ ↦ 1; let bSeq : ℕ → ℚ := fun k ↦ sec2B 1 (tSeq k)
  let cSeq : ℕ → ℚ := fun k ↦ sec2C 1 (tSeq k); let dSeq : ℕ → ℚ := fun k ↦ sec2D 1 (tSeq k)
  have hmax : ∀ k : ℕ, aSeq k < dSeq k ∧ bSeq k < dSeq k ∧ cSeq k < dSeq k := fun k ↦ by
    have ht : (15 : ℚ) ≤ tSeq k := by
      have : (1 : ℚ) ≤ ((k + 1 : ℕ) : ℚ) := by norm_cast; omega
      dsimp only [tSeq]; linarith
    obtain ⟨h1b, hbc, hcd⟩ := fam_strict_order ht
    exact ⟨h1b.trans (hbc.trans hcd), hbc.trans hcd, hcd⟩
  have hd_strict : StrictMono dSeq := fun m n hmn ↦ by
    have hm15 : (15 : ℚ) ≤ tSeq m := by
      have : (1 : ℚ) ≤ ((m + 1 : ℕ) : ℚ) := by norm_cast; omega
      dsimp only [tSeq]; linarith
    have hlt : tSeq m < tSeq n := by
      have : ((m + 1 : ℕ) : ℚ) < ((n + 1 : ℕ) : ℚ) := by norm_cast; omega
      dsimp only [tSeq]; linarith
    have hm0 : 0 < tSeq m := by linarith
    have hn0 : 0 < tSeq n := by linarith
    dsimp only [dSeq]
    rw [sec2D_def, sec2D_def, div_lt_div_iff₀ (by positivity) (by positivity)]
    have hdiff :
        (tSeq n - 1) * (tSeq n + 3) * (tSeq n - 3) * (tSeq n + 1) * (4 * tSeq m ^ 2 * 1) -
        (tSeq m - 1) * (tSeq m + 3) * (tSeq m - 3) * (tSeq m + 1) * (4 * tSeq n ^ 2 * 1) =
        4 * (tSeq n - tSeq m) * (tSeq n + tSeq m) * (tSeq m * tSeq n - 3) *
          (tSeq m * tSeq n + 3) := by ring
    have hpos : 0 < 4 * (tSeq n - tSeq m) * (tSeq n + tSeq m) * (tSeq m * tSeq n - 3) *
        (tSeq m * tSeq n + 3) :=
      mul_pos (mul_pos (mul_pos (mul_pos (by norm_num) (sub_pos.mpr hlt)) (by linarith))
        (by nlinarith)) (by nlinarith)
    linarith
  refine Set.infinite_of_injective_forall_mem
    (quadrupleFinset_injective_of_strict_max hmax hd_strict.injective) fun k ↦
    ⟨1, bSeq k, cSeq k, dSeq k, ?_,
      fam_isRationalDiophantineQuadruple (k + 1) (by omega), fam_torsion (k + 1) (by omega)⟩
  dsimp only [aSeq, bSeq, cSeq, dSeq]
  rw [quadrupleFinset_def, quadrupleFinset_def]; ext x
  simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

/-- First rank-10 rational Diophantine quadruple from Section 2.2 (`t = 142/53`, `v = 142/23`,
`arXiv:2105.07293v1`, Section 2.2; computational rank $10$). -/
def rank10Quad1 : ℚ × ℚ × ℚ × ℚ :=
  (19635 / 6532, -46592463 / 201832268, 84196064 / 50458067, -1144273 / 8775316)

theorem rank10Quad1_def :
    rank10Quad1 =
      (19635 / 6532, -46592463 / 201832268, 84196064 / 50458067, -1144273 / 8775316) := by
  rw [rank10Quad1]

/-- Second rank-10 rational Diophantine quadruple from Section 2.2 (`t = 59/4`, `v = 59/34`,
`arXiv:2105.07293v1`, Section 2.2; computational rank $10$). -/
def rank10Quad2 : ℚ × ℚ × ℚ × ℚ :=
  (2325 / 4012, 187020623 / 9949760, 261411943 / 9949760, 13104399 / 146320)

theorem rank10Quad2_def :
    rank10Quad2 =
      (2325 / 4012, 187020623 / 9949760, 261411943 / 9949760, 13104399 / 146320) := by
  rw [rank10Quad2]

/-- `rank10Quad1` is the Section 2.2 family evaluated at `v = 142/23`, `t = 142/53`. -/
theorem rank10Quad1_eq_sec2 :
    let v : ℚ := 142 / 23
    let t : ℚ := 142 / 53
    let a : ℚ := (v ^ 2 - 1) / (2 * v)
    rank10Quad1 = (a, sec2B a t, sec2C a t, sec2D a t) := by
  dsimp only; rw [rank10Quad1_def, sec2B_def, sec2C_def, sec2D_def]; norm_num

/-- `rank10Quad2` is the Section 2.2 family evaluated at `v = 59/34`, `t = 59/4`. -/
theorem rank10Quad2_eq_sec2 :
    let v : ℚ := 59 / 34
    let t : ℚ := 59 / 4
    let a : ℚ := (v ^ 2 - 1) / (2 * v)
    rank10Quad2 = (a, sec2B a t, sec2C a t, sec2D a t) := by
  dsimp only; rw [rank10Quad2_def, sec2B_def, sec2C_def, sec2D_def]; norm_num

/-- `rank10Quad1` is a rational Diophantine quadruple. -/
theorem isRationalDiophantineQuadruple_rank10Quad1 :
    IsRationalDiophantineQuadruple
      rank10Quad1.1 rank10Quad1.2.1 rank10Quad1.2.2.1 rank10Quad1.2.2.2 := by
  rw [rank10Quad1_eq_sec2]
  exact sec2_isRationalDiophantineQuadruple (by norm_num) (by norm_num)
    (by rw [sec2B_def]; norm_num) (by rw [sec2C_def]; norm_num) (by rw [sec2D_def]; norm_num)
    (by rw [sec2B_def]; norm_num) (by rw [sec2C_def]; norm_num) (by rw [sec2D_def]; norm_num)
    (by rw [sec2B_def, sec2C_def]; norm_num) (by rw [sec2B_def, sec2D_def]; norm_num)
    (by rw [sec2C_def, sec2D_def]; norm_num)

/-- `rank10Quad2` is a rational Diophantine quadruple. -/
theorem isRationalDiophantineQuadruple_rank10Quad2 :
    IsRationalDiophantineQuadruple
      rank10Quad2.1 rank10Quad2.2.1 rank10Quad2.2.2.1 rank10Quad2.2.2.2 := by
  rw [rank10Quad2_eq_sec2]
  exact sec2_isRationalDiophantineQuadruple (by norm_num) (by norm_num)
    (by rw [sec2B_def]; norm_num) (by rw [sec2C_def]; norm_num) (by rw [sec2D_def]; norm_num)
    (by rw [sec2B_def]; norm_num) (by rw [sec2C_def]; norm_num) (by rw [sec2D_def]; norm_num)
    (by rw [sec2B_def, sec2C_def]; norm_num) (by rw [sec2B_def, sec2D_def]; norm_num)
    (by rw [sec2C_def, sec2D_def]; norm_num)

/-- The elliptic curve induced by `rank10Quad1` has rational torsion subgroup isomorphic to
$\mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/2\mathbb{Z}$. -/
theorem rank10Quad1_torsion :
    Nonempty (AddCommGroup.torsion (inducedCurve
      rank10Quad1.1 rank10Quad1.2.1 rank10Quad1.2.2.1 rank10Quad1.2.2.2).toAffine.Point ≃+
      ZMod 2 × ZMod 2) := by
  rw [rank10Quad1_def]
  have : Fact (Nat.Prime 2) := ⟨pr2⟩
  have hk := exists_k_mem_two_four_six_eight_torsion_addEquiv
    (a := 19635 / 6532) (b := -46592463 / 201832268)
    (c := 84196064 / 50458067) (d := -1144273 / 8775316)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hE := inducedCurve_isElliptic_of_pairwise_ne
    (a := 19635 / 6532) (b := -46592463 / 201832268)
    (c := 84196064 / 50458067) (d := -1144273 / 8775316)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hno3 := no_order_three_of_scaled_good_prime
    (a := 19635 / 6532) (b := -46592463 / 201832268)
    (c := 84196064 / 50458067) (d := -1144273 / 8775316)
    17 pr17 (by decide) (by decide) 100916134 (by decide)
    57935116832053856 (-81132113157894430419288760530180) 8 1
    (by simp only [inducedCurve_a₂]; norm_num) (by simp only [inducedCurve_a₄]; norm_num)
    (by decide) (by decide) (by decide) (by decide)
  set p1 : ℚ := (-46592463 / 201832268 - 19635 / 6532) * (-1144273 / 8775316 - 84196064 / 50458067)
  set p2' : ℚ := (84196064 / 50458067 - 19635 / 6532) * (-1144273 / 8775316 - -46592463 / 201832268)
  have hv1 : padicValRat 2 p1 = -1 := padicValRat_eq_of_split pr2 (-1)
    29651603324740185 2546016525376489 (by decide) (by decide) (by norm_num [p1])
  have hv2n : padicValRat 2 (-p2') = -1 := padicValRat_eq_of_split pr2 (-1)
    684044908713257 2546016525376489 (by decide) (by decide) (by norm_num [p2'])
  have hno4 := no_order_four_of_not_isSquare hE
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (Or.inl (not_isSquare_of_odd_padicValRat pr2 (-1) (by decide) hv1))
    (not_isSquare_of_odd_padicValRat pr2 (-1) (by decide) (by rw [padicValRat.neg, hv1]))
    (not_isSquare_of_odd_padicValRat pr2 (-1) (by decide) hv2n)
  exact torsion_addEquiv_z2_prod_z2_of_no_order_three_four hk hno3 hno4

/-- The elliptic curve induced by `rank10Quad2` has rational torsion subgroup isomorphic to
$\mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/2\mathbb{Z}$. -/
theorem rank10Quad2_torsion :
    Nonempty (AddCommGroup.torsion (inducedCurve
      rank10Quad2.1 rank10Quad2.2.1 rank10Quad2.2.2.1 rank10Quad2.2.2.2).toAffine.Point ≃+
      ZMod 2 × ZMod 2) := by
  rw [rank10Quad2_def]
  exact torsion_z2z2_of_pos_padicVal
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    13 (by decide) (by decide) (by decide) 9949760 (by decide)
    294128528429463734 20543476674876757983384046750611289 6 8
    (by simp only [inducedCurve_a₂]; norm_num) (by simp only [inducedCurve_a₄]; norm_num)
    (by decide) (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    11 pr11 1 (by decide) 10375792186374977 98997724057600
    (by decide) (by decide) (by norm_num)

end Section22

end Papers.arxiv_2105_07293

end
