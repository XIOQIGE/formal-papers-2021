module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Yoav A. Gath, "Distribution and Moments of the Error Term in the Lattice Point Counting Problem
for 3-Dimensional Cygan-Korányi Balls", arXiv:2110.10796 (v1), https://arxiv.org/abs/2110.10796.
Original paper copyright (c) 2021 Yoav A. Gath, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv_2110_10796/README.md.
-/

public import Papers.arxiv_2110_10796.Geometry

/-!
# Lattice Point Counting Function and Normalized Error Term

Lattice point counting function $N_q(x)$, error term $\mathcal{E}_q(x)$, critical exponent
$\kappa_q$, and normalized error term $\widehat{\mathcal{E}}_1(x) = \mathcal{E}_1(x) / x^2$ for
Cygan–Korányi balls.

## Main declarations

* `Papers.arxiv_2110_10796.cyganLatticePoint`: embedding $\mathbb{Z}^{2q+1} \to
  \mathbb{R}^{2q+1}$.
* `Papers.arxiv_2110_10796.cyganKoranyiCount`: lattice count $N_q(x)$.
* `Papers.arxiv_2110_10796.cyganKoranyiError`: error term $\mathcal{E}_q(x)$.
* `Papers.arxiv_2110_10796.cyganKoranyiExponent`: critical error exponent $\kappa_q$.
* `Papers.arxiv_2110_10796.normalizedCyganError`,
  `Papers.arxiv_2110_10796.intervalIntegrable_pow_normalizedCyganError`: normalized error
  $\widehat{\mathcal{E}}_1(x)$ and local interval integrability of all powers.

## Source correspondence

Formalizes Section 1.1 counting definitions from `main.tex`
(`arXiv:2110.10796v1`, lines 103–138).

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set

namespace Papers.arxiv_2110_10796

/-- Canonical embedding of an integer lattice vector $\mathbf{z} \in \mathbb{Z}^{2q+1}$ into
`EuclideanSpace ℝ (Fin (2 * q + 1))`. -/
noncomputable def cyganLatticePoint (q : ℕ) (z : Fin (2 * q + 1) → ℤ) :
    EuclideanSpace ℝ (Fin (2 * q + 1)) :=
  WithLp.toLp 2 fun i ↦ (z i : ℝ)

/-- Definitional unfolding of `cyganLatticePoint`. -/
theorem cyganLatticePoint_def (q : ℕ) (z : Fin (2 * q + 1) → ℤ) :
    cyganLatticePoint q z = WithLp.toLp 2 fun i ↦ (z i : ℝ) := by rfl

@[simp, grind =]
theorem cyganLatticePoint_apply (q : ℕ) (z : Fin (2 * q + 1) → ℤ) (i : Fin (2 * q + 1)) :
    cyganLatticePoint q z i = (z i : ℝ) := by rfl

/-- `cyganLatticePoint q` is injective. -/
theorem cyganLatticePoint_injective (q : ℕ) : Function.Injective (cyganLatticePoint q) := by
  intro z₁ z₂ h
  ext i
  have h' := congrFun (congrArg WithLp.ofLp h) i
  simp only [cyganLatticePoint_def] at h'
  exact Int.cast_injective h'

/-- The Cygan–Korányi lattice point counting function
$N_q(x) = |\{\mathbf{z} \in \mathbb{Z}^{2q+1} : |\mathbf{z}|_{\mathrm{Cyg}} \le x\}|$. -/
noncomputable def cyganKoranyiCount (q : ℕ) (x : ℝ) : ℕ :=
  Nat.card {z : Fin (2 * q + 1) → ℤ // cyganKoranyiNorm q (cyganLatticePoint q z) ≤ x}

/-- Definitional unfolding of `cyganKoranyiCount`. -/
theorem cyganKoranyiCount_def (q : ℕ) (x : ℝ) :
    cyganKoranyiCount q x =
      Nat.card {z : Fin (2 * q + 1) → ℤ // cyganKoranyiNorm q (cyganLatticePoint q z) ≤ x} := by
  rfl

/-- Finite integer bounding box enclosing all lattice points with Cygan–Korányi norm `≤ x`. -/
noncomputable def cyganBox (q : ℕ) (x : ℝ) : Finset (Fin (2 * q + 1) → ℤ) :=
  Fintype.piFinset fun i : Fin (2 * q + 1) ↦
    if i.val < 2 * q then Finset.Icc (-⌊x⌋) ⌊x⌋ else Finset.Icc (-⌊x ^ 2⌋) ⌊x ^ 2⌋

/-- Definitional unfolding of `cyganBox`. -/
theorem cyganBox_def (q : ℕ) (x : ℝ) :
    cyganBox q x =
      Fintype.piFinset fun i : Fin (2 * q + 1) ↦
        if i.val < 2 * q then Finset.Icc (-⌊x⌋) ⌊x⌋ else Finset.Icc (-⌊x ^ 2⌋) ⌊x ^ 2⌋ := by rfl

/-- Any integer vector with Cygan–Korányi norm at most `x` belongs to `cyganBox q x`. -/
theorem mem_cyganBox_of_norm_le {q : ℕ} {x : ℝ} {z : Fin (2 * q + 1) → ℤ}
    (hz : cyganKoranyiNorm q (cyganLatticePoint q z) ≤ x) :
    z ∈ cyganBox q x := by
  have hx : 0 ≤ x := (cyganKoranyiNorm_nonneg q _).trans hz
  have h4 : (∑ i : Fin (2 * q), (z (Fin.castLE (by omega) i) : ℝ) ^ 2) ^ 2 +
      (z (Fin.last (2 * q)) : ℝ) ^ 2 ≤ x ^ 4 := by
    have hpow := pow_le_pow_left₀ (cyganKoranyiNorm_nonneg q _) hz 4
    rw [cyganKoranyiNorm_pow_four] at hpow
    simpa [cyganLatticePoint_apply] using hpow
  rw [cyganBox_def, Fintype.mem_piFinset]
  intro i
  split_ifs with hi
  · let j : Fin (2 * q) := ⟨i.val, hi⟩
    have hj_eq : Fin.castLE (by omega) j = i := by ext; rfl
    have hsq_le_sum : (z i : ℝ) ^ 2 ≤
        ∑ k : Fin (2 * q), (z (Fin.castLE (by omega) k) : ℝ) ^ 2 := by
      have h1 := Finset.single_le_sum
        (f := fun k : Fin (2 * q) ↦ (z (Fin.castLE (by omega) k) : ℝ) ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)
      simpa [hj_eq] using h1
    have hsum_sq :
        (∑ k : Fin (2 * q), (z (Fin.castLE (by omega) k) : ℝ) ^ 2) ^ 2 ≤ (x ^ 2) ^ 2 := by
      nlinarith [sq_nonneg (z (Fin.last (2 * q)) : ℝ)]
    have hsum_le : ∑ k : Fin (2 * q), (z (Fin.castLE (by omega) k) : ℝ) ^ 2 ≤ x ^ 2 :=
      le_of_pow_le_pow_left₀ two_ne_zero (sq_nonneg x) hsum_sq
    have hzi_sq : (z i : ℝ) ^ 2 ≤ x ^ 2 := hsq_le_sum.trans hsum_le
    have habs : -x ≤ (z i : ℝ) ∧ (z i : ℝ) ≤ x := abs_le_of_sq_le_sq' hzi_sq hx
    rw [Finset.mem_Icc]
    have hneg : -z i ≤ ⌊x⌋ := Int.le_floor.mpr (by push_cast; linarith)
    exact ⟨by omega, Int.le_floor.mpr habs.2⟩
  · have hi_last : i = Fin.last (2 * q) := by ext; dsimp; omega
    have hzi_sq : (z i : ℝ) ^ 2 ≤ (x ^ 2) ^ 2 := by
      rw [hi_last]
      nlinarith [sq_nonneg (∑ k : Fin (2 * q), (z (Fin.castLE (by omega) k) : ℝ) ^ 2)]
    have habs : -(x ^ 2) ≤ (z i : ℝ) ∧ (z i : ℝ) ≤ x ^ 2 :=
      abs_le_of_sq_le_sq' hzi_sq (sq_nonneg x)
    rw [Finset.mem_Icc]
    have hneg : -z i ≤ ⌊x ^ 2⌋ := Int.le_floor.mpr (by push_cast; linarith)
    exact ⟨by omega, Int.le_floor.mpr habs.2⟩

/-- For every $q \in \mathbb{N}$ and $x \in \mathbb{R}$, only finitely many lattice points satisfy
`cyganKoranyiNorm q (cyganLatticePoint q z) ≤ x`. -/
theorem finite_cyganKoranyiNorm_le (q : ℕ) (x : ℝ) :
    {z : Fin (2 * q + 1) → ℤ | cyganKoranyiNorm q (cyganLatticePoint q z) ≤ x}.Finite :=
  (cyganBox q x).finite_toSet.subset fun _ hz ↦ mem_cyganBox_of_norm_le hz

/-- Explicit `Finset` box filter representation of `cyganKoranyiCount q x`. -/
theorem cyganKoranyiCount_eq_card_filter (q : ℕ) (x : ℝ) :
    cyganKoranyiCount q x =
      ((cyganBox q x).filter
        (fun z ↦ cyganKoranyiNorm q (cyganLatticePoint q z) ≤ x)).card := by
  classical
  rw [cyganKoranyiCount_def]
  let S : Finset (Fin (2 * q + 1) → ℤ) :=
    (cyganBox q x).filter (fun z ↦ cyganKoranyiNorm q (cyganLatticePoint q z) ≤ x)
  have hset :
      {z : Fin (2 * q + 1) → ℤ | cyganKoranyiNorm q (cyganLatticePoint q z) ≤ x} = (S : Set _) := by
    ext z
    simp only [S, mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, iff_and_self]
    exact fun hz ↦ mem_cyganBox_of_norm_le hz
  refine (Nat.card_congr (Equiv.subtypeEquivRight fun z ↦ ?_)).trans (Nat.card_eq_fintype_card.trans
    (Fintype.card_coe S))
  exact Set.ext_iff.mp hset z

/-- `cyganKoranyiCount q` is monotone nondecreasing in the radius $x$. -/
theorem cyganKoranyiCount_mono (q : ℕ) : Monotone (cyganKoranyiCount q) := by
  intro x y hxy
  rw [cyganKoranyiCount_def, cyganKoranyiCount_def]
  have hfin : Finite
      {z : Fin (2 * q + 1) → ℤ // cyganKoranyiNorm q (cyganLatticePoint q z) ≤ y} :=
    (finite_cyganKoranyiNorm_le q y).to_subtype
  exact Nat.card_le_card_of_injective
    (fun z ↦ ⟨z.1, z.2.trans hxy⟩)
    (fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h))

/-- `cyganKoranyiCount q` is Borel measurable on $\mathbb{R}$. -/
theorem measurable_cyganKoranyiCount (q : ℕ) : Measurable (cyganKoranyiCount q) := by
  have hmono : Monotone (fun x : ℝ ↦ (cyganKoranyiCount q x : ℝ)) :=
    fun _ _ h ↦ Nat.cast_le.mpr (cyganKoranyiCount_mono q h)
  have hcast : Measurable (fun x : ℝ ↦ (cyganKoranyiCount q x : ℝ)) := hmono.measurable
  intro s _
  have hpre : cyganKoranyiCount q ⁻¹' s =
      (fun x : ℝ ↦ (cyganKoranyiCount q x : ℝ)) ⁻¹' ((Nat.cast : ℕ → ℝ) '' s) := by
    ext x
    simp [Nat.cast_injective.mem_set_image]
  rw [hpre]
  exact hcast (s.to_countable.image _).measurableSet

/-- Concrete sanity check at $q = 1$, $x = 1$: `cyganKoranyiCount 1 1 = 7`. -/
theorem cyganKoranyiCount_one_one : cyganKoranyiCount 1 1 = 7 := by
  rw [cyganKoranyiCount_eq_card_filter, cyganBox_def]
  have hbox :
      (Fintype.piFinset fun i : Fin (2 * 1 + 1) ↦
        if i.val < 2 * 1 then Finset.Icc (-⌊(1 : ℝ)⌋) ⌊(1 : ℝ)⌋
        else Finset.Icc (-⌊(1 : ℝ) ^ 2⌋) ⌊(1 : ℝ) ^ 2⌋) =
      Fintype.piFinset fun _ : Fin 3 ↦ Finset.Icc (-1 : ℤ) 1 := by
    ext z
    simp only [Fintype.mem_piFinset, Int.floor_one, one_pow]
    refine forall_congr' fun i ↦ ?_
    split_ifs <;> rfl
  have hfilt :
      ((Fintype.piFinset fun _ : Fin 3 ↦ Finset.Icc (-1 : ℤ) 1).filter
          (fun z ↦ cyganKoranyiNorm 1 (cyganLatticePoint 1 z) ≤ 1)) =
        ((Fintype.piFinset fun _ : Fin 3 ↦ Finset.Icc (-1 : ℤ) 1).filter
          (fun z : Fin 3 → ℤ ↦ (z 0 ^ 2 + z 1 ^ 2) ^ 2 + z 2 ^ 2 ≤ 1)) := by
    refine Finset.filter_congr fun z _ ↦ ?_
    have h4 : cyganKoranyiNorm 1 (cyganLatticePoint 1 z) ^ 4 =
        ((z 0 ^ 2 + z 1 ^ 2) ^ 2 + z 2 ^ 2 : ℤ) := by
      rw [cyganKoranyiNorm_pow_four, Fin.sum_univ_two]
      simp [cyganLatticePoint_apply]
    constructor
    · intro h
      have hpow : cyganKoranyiNorm 1 (cyganLatticePoint 1 z) ^ 4 ≤ 1 := by
        simpa using pow_le_pow_left₀ (cyganKoranyiNorm_nonneg 1 _) h 4
      rw [h4] at hpow
      exact_mod_cast hpow
    · intro h
      have hpow : cyganKoranyiNorm 1 (cyganLatticePoint 1 z) ^ 4 ≤ 1 ^ 4 := by
        rw [h4, one_pow]
        exact_mod_cast h
      exact le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) zero_le_one hpow
  rw [hbox, hfilt]
  decide

/-- Dilation characterization of the lattice point counting function for $x > 0$:
$N_q(x) = |\mathbb{Z}^{2q+1} \cap \delta_x \mathcal{B}|$. -/
theorem cyganKoranyiCount_eq_card_inter_dilation (q : ℕ) {x : ℝ} (hx : 0 < x) :
    cyganKoranyiCount q x =
      Nat.card {z : Fin (2 * q + 1) → ℤ //
        cyganLatticePoint q z ∈ cyganKoranyiDilation q x '' cyganKoranyiUnitBall q} := by
  rw [cyganKoranyiCount_def]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun z ↦ ?_)
  constructor
  · intro hz
    refine ⟨cyganKoranyiDilation q x⁻¹ (cyganLatticePoint q z), ?_, ?_⟩
    · rw [mem_cyganKoranyiUnitBall, cyganKoranyiNorm_dilation, abs_of_pos (inv_pos.mpr hx),
        inv_mul_le_iff₀ hx, mul_one]
      exact hz
    · rw [cyganKoranyiDilation_mul, mul_inv_cancel₀ hx.ne', cyganKoranyiDilation_one]
  · rintro ⟨u, hu, hu_eq⟩
    rw [mem_cyganKoranyiUnitBall] at hu
    rw [← hu_eq, cyganKoranyiNorm_dilation, abs_of_pos hx]
    nlinarith

/-- The lattice point counting **error term**
$\mathcal{E}_q(x) = N_q(x) - \mathrm{vol}(\mathcal{B}) x^{2q+2}$. -/
noncomputable def cyganKoranyiError (q : ℕ) (x : ℝ) : ℝ :=
  (cyganKoranyiCount q x : ℝ) - volume.real (cyganKoranyiUnitBall q) * x ^ (2 * q + 2)

/-- Definitional unfolding of `cyganKoranyiError`. -/
theorem cyganKoranyiError_def (q : ℕ) (x : ℝ) :
    cyganKoranyiError q x =
      (cyganKoranyiCount q x : ℝ) - volume.real (cyganKoranyiUnitBall q) * x ^ (2 * q + 2) := by rfl

/-- The **critical error exponent**
$\kappa_q = \sup\{\alpha > 0 : |\mathcal{E}_q(x)| \ll x^{2q+2-\alpha}\}$. -/
noncomputable def cyganKoranyiExponent (q : ℕ) : ℝ :=
  sSup {α : ℝ | 0 < α ∧ (cyganKoranyiError q) =O[atTop] (fun x : ℝ ↦ x ^ ((2 * q + 2 : ℝ) - α))}

/-- Definitional unfolding of `cyganKoranyiExponent`. -/
theorem cyganKoranyiExponent_def (q : ℕ) :
    cyganKoranyiExponent q =
      sSup {α : ℝ | 0 < α ∧
        (cyganKoranyiError q) =O[atTop] (fun x : ℝ ↦ x ^ ((2 * q + 2 : ℝ) - α))} := by rfl

/-- The **normalized error term** $\widehat{\mathcal{E}}_1(x) = \mathcal{E}_1(x) / x^2$. -/
noncomputable def normalizedCyganError (x : ℝ) : ℝ :=
  cyganKoranyiError 1 x / x ^ 2

/-- Definitional unfolding of `normalizedCyganError`. -/
theorem normalizedCyganError_def (x : ℝ) :
    normalizedCyganError x = cyganKoranyiError 1 x / x ^ 2 := by rfl

/-- `normalizedCyganError` is Borel measurable on $\mathbb{R}$. -/
theorem measurable_normalizedCyganError : Measurable normalizedCyganError := by
  have hdef : normalizedCyganError = fun x : ℝ ↦
      ((cyganKoranyiCount 1 x : ℝ) -
        volume.real (cyganKoranyiUnitBall 1) * x ^ (2 * 1 + 2)) / x ^ 2 :=
    funext fun x ↦ by rw [normalizedCyganError_def, cyganKoranyiError_def]
  rw [hdef]
  have hnat : Measurable (fun x : ℝ ↦ (cyganKoranyiCount 1 x : ℝ)) :=
    measurable_from_top.comp (measurable_cyganKoranyiCount 1)
  exact (hnat.sub (measurable_const.mul (measurable_id.pow_const 4))).div
    (measurable_id.pow_const 2)

/-- Every power `normalizedCyganError x ^ j` is interval-integrable on $[a, b]$ for $0 < a \le b$.
-/
theorem intervalIntegrable_pow_normalizedCyganError {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (j : ℕ) :
    IntervalIntegrable (fun x : ℝ ↦ normalizedCyganError x ^ j) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ normalizedCyganError x ^ j)
      (volume.restrict (Ioc a b)) :=
    (measurable_normalizedCyganError.pow_const j).aestronglyMeasurable
  let C : ℝ := ((cyganKoranyiCount 1 b : ℝ) + volume.real (cyganKoranyiUnitBall 1) * b ^ 4) / a ^ 2
  refine IntegrableOn.of_bound measure_Ioc_lt_top hmeas (C ^ j) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  have hax : a ≤ x := hx.1.le
  have hxb : x ≤ b := hx.2
  have hx_pos : 0 < x := ha.trans_le hax
  have hcount : (cyganKoranyiCount 1 x : ℝ) ≤ cyganKoranyiCount 1 b :=
    Nat.cast_le.mpr (cyganKoranyiCount_mono 1 hxb)
  have hx4 : x ^ (2 * 1 + 2) ≤ b ^ 4 := by
    rw [show 2 * 1 + 2 = 4 by norm_num]
    exact pow_le_pow_left₀ hx_pos.le hxb 4
  have hx2 : a ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ ha.le hax 2
  have herr : |cyganKoranyiError 1 x| ≤
      (cyganKoranyiCount 1 b : ℝ) + volume.real (cyganKoranyiUnitBall 1) * b ^ 4 := by
    rw [cyganKoranyiError_def]
    calc |(cyganKoranyiCount 1 x : ℝ) - volume.real (cyganKoranyiUnitBall 1) * x ^ (2 * 1 + 2)|
        ≤ |(cyganKoranyiCount 1 x : ℝ)| +
            |volume.real (cyganKoranyiUnitBall 1) * x ^ (2 * 1 + 2)| := abs_sub _ _
      _ = (cyganKoranyiCount 1 x : ℝ) +
            volume.real (cyganKoranyiUnitBall 1) * x ^ (2 * 1 + 2) := by
          rw [abs_of_nonneg (Nat.cast_nonneg _),
            abs_of_nonneg (mul_nonneg measureReal_nonneg (pow_nonneg hx_pos.le _))]
      _ ≤ (cyganKoranyiCount 1 b : ℝ) + volume.real (cyganKoranyiUnitBall 1) * b ^ 4 := by
          gcongr
  have hnorm : ‖normalizedCyganError x‖ ≤ C := by
    rw [Real.norm_eq_abs, normalizedCyganError_def, abs_div, abs_of_pos (sq_pos_of_pos hx_pos)]
    exact div_le_div₀ (by positivity) herr (sq_pos_of_pos ha) hx2
  rw [Real.norm_eq_abs, abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) hnorm j

end Papers.arxiv_2110_10796
