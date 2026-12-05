module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bojan Mohar, "Min-max theorem for the game
   of Cops and Robber on geodesic spaces", arXiv:2112.03018, https://arxiv.org/abs/2112.03018.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_03018.Subdivision

import Mathlib.Analysis.MeanInequalities
import Mathlib.Basic.Real.ConjExponents
import Papers.arxiv_2112_03018.Minimax

/-!
# Section 3 Example 3: The $\ell_p$-Cylinder $B \times_p I$

Formalization of Section 3, Example 3 of Bojan Mohar, *Min-max theorem for the game of Cops and
Robber on geodesic spaces* (`arXiv:2112.03018`,
`CR_geodesic_spaces_minmaxthm.tex`, lines 188–206), studying the
cylinder `WithLp p (B × unitInterval)` (and in particular `WithLp (ENNReal.ofReal p)
(B × unitInterval)` for `1 < p`) over a compact nonempty geodesic space `B`.

## Main declarations

- **Geometry and non-vacuity**:
  - `Papers.arxiv_2112_03018.cylinder_geodesic_compact_and_diam`: confirms that
    `WithLp p (B × unitInterval)` (`1 ≤ p`) is nonempty, compact, geodesic, and contains points at
    distance `1`, with `dist_withLp_prod_le_add` and `dist_toLp_snd_eq` for general `ℓ_p` products.
- **Cylinder lower bound**:
  - `Papers.arxiv_2112_03018.valCAt_le_valCAt_withLpProd_of_nonempty`,
    `Papers.arxiv_2112_03018.valC_le_valC_withLpProd_of_nonempty`,
    `Papers.arxiv_2112_03018.valCAt_le_valCAt_withLpProd`,
    `Papers.arxiv_2112_03018.valC_le_valC_withLpProd`: `valCAt B k τ ≤ valCAt (WithLp p (B × T))
    k τ` and `valC B k ≤ valC (WithLp p (B × T)) k` for all `1 ≤ p ≤ ∞` and compact nonempty `T`
    (specialized to `T = unitInterval`).
  - `Papers.arxiv_2112_03018.valCAt_le_valCAt_cylinder`,
    `Papers.arxiv_2112_03018.valC_le_valC_cylinder`: real-exponent `ENNReal.ofReal p` forms.
- **Young tangent helpers (`rpow_tangent_ineq`, `young_case1_le`, `young_case2_le`,
  `young_case2_sub2a_le`, `exists_slope_params`) & cylinder upper bound**:
  - `Papers.arxiv_2112_03018.valRAt_withLpProd_le_iSup_infVal`,
    `Papers.arxiv_2112_03018.valRAt_withLpProd_le_iSup_stdVal`: for `1 < p < ∞` and any
    strictly decreasing agility `τ`, a two-phase Young-inequality Lyapunov cop strategy achieves
    `valRAt Cyl k τ ≤ ⨆ x : B × (Fin k → B), infVal x.1 x.2 τ ≤ ⨆ x, stdVal x.1 x.2`.
  - `Papers.arxiv_2112_03018.valRAt_cylinder_le_iSup_infVal`,
    `Papers.arxiv_2112_03018.valRAt_cylinder_le_iSup_stdVal`: real-exponent `ENNReal.ofReal p`
    forms (`1 < p`).
  - `Papers.arxiv_2112_03018.valC_withLpProd_le_iSup_stdVal`,
    `Papers.arxiv_2112_03018.valC_cylinder_le_iSup_stdVal`: standard-game lower-value upper
    bound `valC Cyl k ≤ ⨆ x : B × (Fin k → B), stdVal x.1 x.2` via `valC_eq_sSup_decreasing`.
- **Full cylinder game equality (`1 < p < ∞` and `1 < p`)**:
  - `Papers.arxiv_2112_03018.valRAt_withLpProd_le_valR_of_decreasing`,
    `Papers.arxiv_2112_03018.valRAt_cylinder_le_valR`: decreasing-agility upper bound
    `valRAt Cyl k τ ≤ valR B k`.
  - `Papers.arxiv_2112_03018.valC_withLpProd_eq`,
    `Papers.arxiv_2112_03018.valR_withLpProd_eq`,
    `Papers.arxiv_2112_03018.valC_cylinder_eq`, `Papers.arxiv_2112_03018.valR_cylinder_eq`:
    `\underline{\mathrm{Val}}_C(B \times_p I, k) = \underline{\mathrm{Val}}_C(B, k) =
    \overline{\mathrm{Val}}_R(B \times_p I, k) = \overline{\mathrm{Val}}_R(B, k)`.
  - `Papers.arxiv_2112_03018.copsWin_withLpProd_iff`,
    `Papers.arxiv_2112_03018.copsWin_cylinder_iff`,
    `Papers.arxiv_2112_03018.robberWins_withLpProd_iff`,
    `Papers.arxiv_2112_03018.robberWins_cylinder_iff`,
    `Papers.arxiv_2112_03018.copNumber_withLpProd`,
    `Papers.arxiv_2112_03018.copNumber_cylinder`: winning equivalence and `c(B ×_p I) = c(B)`.

## Source correspondence

- `CR_geodesic_spaces_minmaxthm.tex`:
  - Section 3, Example 3 (`3. The cylinder`, lines 188–206).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2112_03018

section CylinderInstances

local instance instIsGeodesicSpaceUnitIntervalCyl : TauCeti.IsGeodesicSpace unitInterval :=
  instIsGeodesicSpaceUnitInterval

local instance instCompactSpaceWithLpProdCyl {p : ENNReal} {α β : Type*} [TopologicalSpace α]
    [TopologicalSpace β] [CompactSpace α] [CompactSpace β] :
    CompactSpace (WithLp p (α × β)) :=
  instCompactSpaceWithLpProd

local instance instIsGeodesicSpaceWithLpProdCyl {p : ENNReal} [Fact (1 ≤ p)] {α β : Type*}
    [PseudoMetricSpace α] [PseudoMetricSpace β] [TauCeti.IsGeodesicSpace α]
    [TauCeti.IsGeodesicSpace β] : TauCeti.IsGeodesicSpace (WithLp p (α × β)) :=
  instIsGeodesicSpaceWithLpProd

local instance instNonemptyWithLpProdCyl {p : ENNReal} {α β : Type*} [Nonempty α] [Nonempty β] :
    Nonempty (WithLp p (α × β)) :=
  ⟨WithLp.toLp p (Classical.arbitrary α, Classical.arbitrary β)⟩

/-- Triangle-coordinate bound on the `ℓ_p` product (`1 ≤ p ≤ ∞`):
`dist x y ≤ dist x.fst y.fst + dist x.snd y.snd`. -/
lemma dist_withLp_prod_le_add {α β : Type*} [PseudoMetricSpace α] [PseudoMetricSpace β]
    (p : ENNReal) [Fact (1 ≤ p)] (x y : WithLp p (α × β)) :
    dist x y ≤ dist x.fst y.fst + dist x.snd y.snd := by
  let mid : WithLp p (α × β) := WithLp.toLp p (y.fst, x.snd)
  have h1 : dist x mid = dist x.fst y.fst := by
    rcases p.dichotomy with rfl | hp
    · simp [WithLp.prod_dist_eq_sup, mid, WithLp.toLp_fst, WithLp.toLp_snd]
    · have hp0 : 0 < p.toReal := zero_lt_one.trans_le hp
      rw [WithLp.prod_dist_eq_add hp0]
      simp only [mid, WithLp.toLp_fst, WithLp.toLp_snd, dist_self,
        Real.zero_rpow hp0.ne', add_zero]
      rw [← Real.rpow_mul dist_nonneg, mul_one_div_cancel hp0.ne', Real.rpow_one]
  have h2 : dist mid y = dist x.snd y.snd := by
    rcases p.dichotomy with rfl | hp
    · simp [WithLp.prod_dist_eq_sup, mid, WithLp.toLp_fst, WithLp.toLp_snd]
    · have hp0 : 0 < p.toReal := zero_lt_one.trans_le hp
      rw [WithLp.prod_dist_eq_add hp0]
      simp only [mid, WithLp.toLp_fst, WithLp.toLp_snd, dist_self,
        Real.zero_rpow hp0.ne', zero_add]
      rw [← Real.rpow_mul dist_nonneg, mul_one_div_cancel hp0.ne', Real.rpow_one]
  calc
    dist x y ≤ dist x mid + dist mid y := dist_triangle x mid y
    _ = dist x.fst y.fst + dist x.snd y.snd := by rw [h1, h2]

private lemma dist_fiber_unitInterval {B : Type*} [PseudoMetricSpace B] (p : ENNReal)
    [Fact (1 ≤ p)] (b : B) (s t : unitInterval) :
    dist (WithLp.toLp p (b, s)) (WithLp.toLp p (b, t)) = dist s t := by
  rcases p.dichotomy with rfl | hp
  · simp [WithLp.prod_dist_eq_sup, WithLp.toLp_fst, WithLp.toLp_snd]
  · have hp0 : 0 < p.toReal := zero_lt_one.trans_le hp
    rw [WithLp.prod_dist_eq_add hp0]
    simp only [WithLp.toLp_fst, WithLp.toLp_snd, dist_self, Real.zero_rpow hp0.ne', zero_add]
    rw [← Real.rpow_mul dist_nonneg, mul_one_div_cancel hp0.ne', Real.rpow_one]

/-- Non-vacuity check for Example 3: the `ℓ_p` cylinder `WithLp p (B × unitInterval)` (`1 ≤ p`)
over a compact nonempty geodesic space `B` is nonempty, compact, geodesic, and contains points at
distance `1`. -/
theorem cylinder_geodesic_compact_and_diam {B : Type*} [PseudoMetricSpace B] [CompactSpace B]
    [Nonempty B] [TauCeti.IsGeodesicSpace B] (p : ENNReal) [Fact (1 ≤ p)] :
    Nonempty (WithLp p (B × unitInterval)) ∧ CompactSpace (WithLp p (B × unitInterval)) ∧
      TauCeti.IsGeodesicSpace (WithLp p (B × unitInterval)) ∧
      ∃ x y : WithLp p (B × unitInterval), dist x y = 1 := by
  refine ⟨inferInstance, inferInstance, inferInstance, ?_⟩
  let b₀ : B := Classical.arbitrary B
  refine ⟨WithLp.toLp p (b₀, (0 : unitInterval)), WithLp.toLp p (b₀, (1 : unitInterval)), ?_⟩
  rw [dist_fiber_unitInterval]
  simp [Subtype.dist_eq, Real.dist_eq]

end CylinderInstances

section CylinderLowerBound

private def liftRobberStrategy {B T : Type*} [PseudoMetricSpace B] [PseudoMetricSpace T] {k : ℕ}
    (p : ENNReal) [Fact (1 ≤ p)] (t₀ : T) (s : RobberStrategy B k) :
    RobberStrategy (WithLp p (B × T)) k where
  initR := WithLp.toLp p (s.initR, t₀)
  initC i := WithLp.toLp p (s.initC i, t₀)
  moveStrat :=
    { move := fun r c σ ↦
        WithLp.toLp p (s.moveStrat.move r.fst (fun i ↦ (c i).fst) σ, r.snd)
      dist_move_le := fun r c σ hσ ↦ by
        have hstep : dist r.fst (s.moveStrat.move r.fst (fun i ↦ (c i).fst) σ) ≤ σ 0 :=
          s.moveStrat.dist_move_le r.fst (fun i ↦ (c i).fst) σ hσ
        rcases p.dichotomy with rfl | hp
        · simp only [WithLp.prod_dist_eq_sup, WithLp.toLp_fst, WithLp.toLp_snd, dist_self]
          exact max_le hstep hσ
        · have hp0 : 0 < p.toReal := zero_lt_one.trans_le hp
          rw [WithLp.prod_dist_eq_add hp0]
          simp only [WithLp.toLp_fst, WithLp.toLp_snd, dist_self,
            Real.zero_rpow hp0.ne', add_zero]
          rw [← Real.rpow_mul dist_nonneg, mul_one_div_cancel hp0.ne', Real.rpow_one]
          exact hstep }

/-- General product lower bound (fixed agility): for any compact nonempty factor `T`, `1 ≤ p ≤ ∞`,
and nonnegative agility `τ`, `\underline{\mathrm{Val}}_C(B, k, \tau) \le
\underline{\mathrm{Val}}_C(B \times_p T, k, \tau)`. -/
theorem valCAt_le_valCAt_withLpProd_of_nonempty {B T : Type*} [PseudoMetricSpace B]
    [CompactSpace B] [Nonempty B] [PseudoMetricSpace T] [CompactSpace T] [Nonempty T]
    (k : ℕ) [NeZero k] (p : ENNReal) [Fact (1 ≤ p)] {τ : ℕ → ℝ} (hτ : IsNonnegAgility τ) :
    valCAt B k τ ≤ valCAt (WithLp p (B × T)) k τ := by
  let : CompactSpace (WithLp p (B × T)) := instCompactSpaceWithLpProdCyl
  let : Nonempty (WithLp p (B × T)) := instNonemptyWithLpProdCyl
  let t₀ : T := Classical.arbitrary T
  rw [valCAt_def]
  refine ciSup_le fun s ↦ ?_
  let s' := liftRobberStrategy p t₀ s
  refine le_valCAt_of_strategy s' fun q ↦ ?_
  refine le_gameOutcomeFrom_iff.2 fun n ↦ ?_
  let traj := trajectory s'.initR s'.initC τ s'.moveStrat q
  let rs : ℕ → B := fun m ↦ (traj m).1.fst
  let cs : ℕ → Fin k → B := fun m i ↦ ((traj m).2 i).fst
  have hrs0 : rs 0 = s.initR := by simp [rs, traj, s', liftRobberStrategy]
  have hcs0 : cs 0 = s.initC := by funext i; simp [cs, traj, s', liftRobberStrategy]
  have hstep : ∀ m < n, rs (m + 1) = s.moveStrat.move (rs m) (cs m) (shift^[m] τ) ∧
      ∀ i, dist (cs m i) (cs (m + 1) i) ≤ τ m := by
    intro m _
    refine ⟨?_, fun i ↦ ?_⟩
    · simp only [rs, traj, trajectory_succ, s', liftRobberStrategy, WithLp.toLp_fst]
      rfl
    · have hc : dist ((traj m).2 i) ((traj (m + 1)).2 i) ≤ τ m :=
        trajectory_cop_dist_le s'.initR s'.initC s'.moveStrat q (hτ m) i
      exact (WithLp.dist_fst_le ((traj m).2 i) ((traj (m + 1)).2 i)).trans hc
  obtain ⟨n', qB, hqB⟩ :=
    exists_trajectory_of_path s.moveStrat s.initR s.initC τ (rs n) (cs n) n rs cs hrs0 hcs0
      rfl rfl hstep
  have hbdd : BddBelow (Set.range fun q' : CopStrategy B k ↦ gameOutcome τ s q') :=
    ⟨0, Set.forall_mem_range.2 fun q' ↦ gameOutcome_nonneg τ s q'⟩
  refine (ciInf_le hbdd qB).trans ?_
  have hle_step : gameOutcome τ s qB ≤ copDist (rs n) (cs n) := by
    have h := gameOutcomeFrom_le_step s.initR s.initC τ s.moveStrat qB n'
    rwa [hqB] at h
  refine hle_step.trans ?_
  obtain ⟨i, hi⟩ := exists_copDist_eq (traj n).1 (traj n).2
  rw [hi]
  exact (copDist_le (rs n) (cs n) i).trans (WithLp.dist_fst_le (traj n).1 ((traj n).2 i))

/-- General product lower bound (standard value): for any compact nonempty factor `T` and
`1 ≤ p ≤ ∞`, `\underline{\mathrm{Val}}_C(B, k) \le \underline{\mathrm{Val}}_C(B \times_p T, k)`.
-/
theorem valC_le_valC_withLpProd_of_nonempty {B T : Type*} [PseudoMetricSpace B] [CompactSpace B]
    [Nonempty B] [PseudoMetricSpace T] [CompactSpace T] [Nonempty T] (k : ℕ) [NeZero k]
    (p : ENNReal) [Fact (1 ≤ p)] :
    valC B k ≤ valC (WithLp p (B × T)) k := by
  let : CompactSpace (WithLp p (B × T)) := instCompactSpaceWithLpProdCyl
  let : Nonempty (WithLp p (B × T)) := instNonemptyWithLpProdCyl
  exact valC_le_iff.2 fun _ hτ ↦
    (valCAt_le_valCAt_withLpProd_of_nonempty k p hτ.isNonneg).trans (le_valC_of_agility hτ)

/-- **Example 3 (lower bound, fixed agility)**: for any `1 ≤ p ≤ ∞` and nonnegative agility `τ`,
`\underline{\mathrm{Val}}_C(B, k, \tau) \le \underline{\mathrm{Val}}_C(B \times_p I, k, \tau)`.
-/
theorem valCAt_le_valCAt_withLpProd {B : Type*} [PseudoMetricSpace B] [CompactSpace B]
    [Nonempty B] (k : ℕ) [NeZero k] (p : ENNReal) [Fact (1 ≤ p)] {τ : ℕ → ℝ}
    (hτ : IsNonnegAgility τ) :
    valCAt B k τ ≤ valCAt (WithLp p (B × unitInterval)) k τ :=
  valCAt_le_valCAt_withLpProd_of_nonempty k p hτ

/-- **Example 3 (lower bound, standard value)**: for any `1 ≤ p ≤ ∞`,
`\underline{\mathrm{Val}}_C(B, k) \le \underline{\mathrm{Val}}_C(B \times_p I, k)`. -/
theorem valC_le_valC_withLpProd {B : Type*} [PseudoMetricSpace B] [CompactSpace B] [Nonempty B]
    (k : ℕ) [NeZero k] (p : ENNReal) [Fact (1 ≤ p)] :
    valC B k ≤ valC (WithLp p (B × unitInterval)) k :=
  valC_le_valC_withLpProd_of_nonempty k p

/-- Real-exponent specialization of `valCAt_le_valCAt_withLpProd` for `1 ≤ p`. -/
theorem valCAt_le_valCAt_cylinder {B : Type*} [PseudoMetricSpace B] [CompactSpace B] [Nonempty B]
    (k : ℕ) [NeZero k] (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)] {τ : ℕ → ℝ}
    (hτ : IsNonnegAgility τ) :
    valCAt B k τ ≤ valCAt (WithLp (ENNReal.ofReal p) (B × unitInterval)) k τ :=
  valCAt_le_valCAt_withLpProd k (ENNReal.ofReal p) hτ

/-- Real-exponent specialization of `valC_le_valC_withLpProd` for `1 ≤ p`. -/
theorem valC_le_valC_cylinder {B : Type*} [PseudoMetricSpace B] [CompactSpace B] [Nonempty B]
    (k : ℕ) [NeZero k] (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)] :
    valC B k ≤ valC (WithLp (ENNReal.ofReal p) (B × unitInterval)) k :=
  valC_le_valC_withLpProd k (ENNReal.ofReal p)

end CylinderLowerBound

section YoungTangent

/-- Young's inequality tangent bound for `rpow` exponents `1 < pr`. -/
lemma rpow_tangent_ineq {pr a b c d : ℝ} (hpr : 1 < pr)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hcd : c ^ pr + d ^ pr ≤ a ^ pr + b ^ pr) :
    c * a ^ (pr - 1) + d * b ^ (pr - 1) ≤ a ^ pr + b ^ pr := by
  let qr := Real.conjExponent pr
  have hpq : pr.HolderConjugate qr := Real.HolderConjugate.conjExponent hpr
  have haq : (a ^ (pr - 1)) ^ qr = a ^ pr := by
    rw [← Real.rpow_mul ha, hpq.sub_one_mul_conj]
  have hbq : (b ^ (pr - 1)) ^ qr = b ^ pr := by
    rw [← Real.rpow_mul hb, hpq.sub_one_mul_conj]
  have h1 := Real.young_inequality_of_nonneg (a := c) (b := a ^ (pr - 1)) hc
    (Real.rpow_nonneg ha _) hpq
  have h2 := Real.young_inequality_of_nonneg (a := d) (b := b ^ (pr - 1)) hd
    (Real.rpow_nonneg hb _) hpq
  rw [haq] at h1
  rw [hbq] at h2
  have hp_pos : 0 < pr := hpq.pos
  have hq_pos : 0 < qr := hpq.symm.pos
  have hsum : (c ^ pr + d ^ pr) / pr ≤ (a ^ pr + b ^ pr) / pr :=
    div_le_div_of_nonneg_right hcd hp_pos.le
  calc
    c * a ^ (pr - 1) + d * b ^ (pr - 1)
        ≤ (c ^ pr / pr + a ^ pr / qr) + (d ^ pr / pr + b ^ pr / qr) := add_le_add h1 h2
    _ = (c ^ pr + d ^ pr) / pr + (a ^ pr + b ^ pr) / qr := by ring
    _ ≤ (a ^ pr + b ^ pr) / pr + (a ^ pr + b ^ pr) / qr := add_le_add hsum le_rfl
    _ = (a ^ pr + b ^ pr) * (pr⁻¹ + qr⁻¹) := by ring
    _ = a ^ pr + b ^ pr := by rw [hpq.inv_add_inv_eq_one, mul_one]

/-- Young tangent Case 1 bound (`c ≤ a ≤ φ * t`, `a^pr + b^pr = t^pr`). -/
lemma young_case1_le {pr s φ L t a b c d : ℝ} (hpr : 1 < pr)
    (hs : 0 < s) (hφ : 0 < φ) (hφs : φ ^ pr + s ^ pr = 1) (hL : L = (s / φ) ^ (pr - 1))
    (ht : 0 < t) (ha0 : 0 ≤ a) (haφ : a ≤ φ * t) (hb0 : 0 < b) (hab : a ^ pr + b ^ pr = t ^ pr)
    (hc0 : 0 ≤ c) (hca : c ≤ a) (hd0 : 0 ≤ d) (hcd : c ^ pr + d ^ pr ≤ t ^ pr) :
    L * (d - b) ≤ a - c := by
  have hL0 : 0 < L := by rw [hL]; exact Real.rpow_pos_of_pos (div_pos hs hφ) _
  by_cases hdb : d ≤ b
  · have h1 : L * (d - b) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hL0.le (sub_nonpos.mpr hdb)
    exact h1.trans (sub_nonneg.mpr hca)
  have htan := rpow_tangent_ineq hpr ha0 hb0.le hc0 hd0 (hab ▸ hcd)
  have ha_eq : a ^ pr = a * a ^ (pr - 1) := by
    rw [← Real.rpow_one_add' ha0 (by linarith : (1 : ℝ) + (pr - 1) ≠ 0)]
    ring_nf
  have hb_eq : b ^ pr = b * b ^ (pr - 1) := by
    rw [← Real.rpow_one_add' hb0.le (by linarith : (1 : ℝ) + (pr - 1) ≠ 0)]
    ring_nf
  have hmul : (d - b) * b ^ (pr - 1) ≤ (a - c) * a ^ (pr - 1) := by linarith
  have hb_pow_pos : 0 < b ^ (pr - 1) := Real.rpow_pos_of_pos hb0 _
  have hsub_st : s * t ≤ b := by
    have hpow : (s * t) ^ pr ≤ b ^ pr := by
      have h2 : a ^ pr ≤ (φ * t) ^ pr := Real.rpow_le_rpow ha0 haφ (by linarith)
      have hsum : (φ * t) ^ pr + (s * t) ^ pr = t ^ pr := by
        rw [Real.mul_rpow hφ.le ht.le, Real.mul_rpow hs.le ht.le, ← add_mul, hφs, one_mul]
      linarith
    exact (Real.rpow_le_rpow_iff (mul_nonneg hs.le ht.le) hb0.le (by linarith)).mp hpow
  have hab_ratio : a / b ≤ φ / s := by
    rw [div_le_div_iff₀ hb0 hs]
    calc
      a * s ≤ (φ * t) * s := mul_le_mul_of_nonneg_right haφ hs.le
      _ = φ * (s * t) := by ring
      _ ≤ φ * b := mul_le_mul_of_nonneg_left hsub_st hφ.le
  have hrpow_ratio : (a / b) ^ (pr - 1) ≤ L⁻¹ := by
    have hinv : L⁻¹ = (φ / s) ^ (pr - 1) := by
      rw [hL, ← Real.inv_rpow (div_nonneg hs.le hφ.le), inv_div]
    rw [hinv]
    exact Real.rpow_le_rpow (div_nonneg ha0 hb0.le) hab_ratio (by linarith)
  have hdiv : d - b ≤ (a / b) ^ (pr - 1) * (a - c) := by
    rw [Real.div_rpow ha0 hb0.le, div_mul_eq_mul_div, le_div_iff₀ hb_pow_pos]
    linarith
  have hle_inv : d - b ≤ L⁻¹ * (a - c) :=
    hdiv.trans (mul_le_mul_of_nonneg_right hrpow_ratio (sub_nonneg.mpr hca))
  calc
    L * (d - b) ≤ L * (L⁻¹ * (a - c)) := mul_le_mul_of_nonneg_left hle_inv hL0.le
    _ = a - c := by field_simp [hL0.ne']

/-- Young tangent Case 2 linear bound (`c + L * d ≤ (φ + L * s) * t`). -/
lemma young_case2_le {pr s φ L t c d : ℝ} (hpr : 1 < pr)
    (hs : 0 < s) (hφ : 0 < φ) (hφs : φ ^ pr + s ^ pr = 1) (hL : L = (s / φ) ^ (pr - 1))
    (ht : 0 < t) (hc0 : 0 ≤ c) (hd0 : 0 ≤ d) (hcd : c ^ pr + d ^ pr ≤ t ^ pr) :
    c + L * d ≤ (φ + L * s) * t := by
  let a := φ * t
  let b := s * t
  have ha0 : 0 < a := mul_pos hφ ht
  have hb0 : 0 < b := mul_pos hs ht
  have hab : a ^ pr + b ^ pr = t ^ pr := by
    dsimp only [a, b]
    rw [Real.mul_rpow hφ.le ht.le, Real.mul_rpow hs.le ht.le, ← add_mul, hφs, one_mul]
  have htan := rpow_tangent_ineq hpr ha0.le hb0.le hc0 hd0 (hab ▸ hcd)
  have ha_eq : a ^ pr = a * a ^ (pr - 1) := by
    rw [← Real.rpow_one_add' ha0.le (by linarith : (1 : ℝ) + (pr - 1) ≠ 0)]
    ring_nf
  have hb_eq : b ^ pr = b * b ^ (pr - 1) := by
    rw [← Real.rpow_one_add' hb0.le (by linarith : (1 : ℝ) + (pr - 1) ≠ 0)]
    ring_nf
  have hapow : 0 < a ^ (pr - 1) := Real.rpow_pos_of_pos ha0 _
  have hratio : b ^ (pr - 1) / a ^ (pr - 1) = L := by
    rw [← Real.div_rpow hb0.le ha0.le, hL]
    congr 1
    dsimp only [a, b]
    field_simp [ht.ne']
  have hdiv := (div_le_div_iff_of_pos_right hapow).mpr htan
  have hlhs : (c * a ^ (pr - 1) + d * b ^ (pr - 1)) / a ^ (pr - 1) = c + L * d := by
    rw [add_div, mul_div_cancel_right₀ _ hapow.ne', mul_div_assoc, hratio, mul_comm d L]
  have hrhs : (a ^ pr + b ^ pr) / a ^ (pr - 1) = (φ + L * s) * t := by
    rw [ha_eq, hb_eq, add_div, mul_div_cancel_right₀ _ hapow.ne', mul_div_assoc, hratio]
    dsimp only [a, b]
    ring
  linarith

/-- Young tangent Case 2 subcase bound (`φ * t ≤ a`, `b ≤ s * t`). -/
lemma young_case2_sub2a_le {pr s φ L t a b c d : ℝ} (hpr : 1 < pr)
    (hs : 0 < s) (hφ : 0 < φ) (hL : L = (s / φ) ^ (pr - 1))
    (ha0 : 0 < a) (haφ : φ * t ≤ a) (hb0 : 0 ≤ b) (hbs : b ≤ s * t)
    (hab : a ^ pr + b ^ pr = t ^ pr) (hc0 : 0 ≤ c) (hd0 : 0 ≤ d)
    (hcd : c ^ pr + d ^ pr ≤ t ^ pr) :
    c - a ≤ max 0 (L * (b - d)) := by
  by_cases hca : c ≤ a
  · exact (sub_nonpos.mpr hca).trans (le_max_left _ _)
  have hac : a < c := lt_of_not_ge hca
  have htan := rpow_tangent_ineq hpr ha0.le hb0 hc0 hd0 (hab ▸ hcd)
  have ha_eq : a ^ pr = a * a ^ (pr - 1) := by
    rw [← Real.rpow_one_add' ha0.le (by linarith : (1 : ℝ) + (pr - 1) ≠ 0)]
    ring_nf
  have hb_eq : b ^ pr = b * b ^ (pr - 1) := by
    rw [← Real.rpow_one_add' hb0 (by linarith : (1 : ℝ) + (pr - 1) ≠ 0)]
    ring_nf
  have hmul : (c - a) * a ^ (pr - 1) ≤ (b - d) * b ^ (pr - 1) := by linarith
  have ha_pow_pos : 0 < a ^ (pr - 1) := Real.rpow_pos_of_pos ha0 _
  have hb_pow_nn : 0 ≤ b ^ (pr - 1) := Real.rpow_nonneg hb0 _
  have hlhs_pos : 0 < (c - a) * a ^ (pr - 1) := mul_pos (sub_pos.mpr hac) ha_pow_pos
  have hbd_pos : 0 < b - d := by
    by_contra hbd
    have h1 : (b - d) * b ^ (pr - 1) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hbd) hb_pow_nn
    linarith
  have hba_ratio : b / a ≤ s / φ := by
    rw [div_le_div_iff₀ ha0 hφ]
    calc
      b * φ ≤ (s * t) * φ := mul_le_mul_of_nonneg_right hbs hφ.le
      _ = s * (φ * t) := by ring
      _ ≤ s * a := mul_le_mul_of_nonneg_left haφ hs.le
  have hrpow_ratio : (b / a) ^ (pr - 1) ≤ L := by
    rw [hL]
    exact Real.rpow_le_rpow (div_nonneg hb0 ha0.le) hba_ratio (by linarith)
  have hdiv : c - a ≤ (b / a) ^ (pr - 1) * (b - d) := by
    rw [Real.div_rpow hb0 ha0.le, div_mul_eq_mul_div, le_div_iff₀ ha_pow_pos]
    linarith
  have hle : c - a ≤ L * (b - d) :=
    hdiv.trans (mul_le_mul_of_nonneg_right hrpow_ratio hbd_pos.le)
  exact hle.trans (le_max_right _ _)

/-- Choice of small-slope Young parameters `(s, φ, L)` with `φ ^ pr + s ^ pr = 1` and
`L = (s / φ) ^ (pr - 1) < ε / 4`. -/
lemma exists_slope_params {pr ε : ℝ} (hpr : 1 < pr) (hε : 0 < ε) :
    ∃ s φ L : ℝ, 0 < s ∧ s < 1 ∧ 0 < φ ∧ φ < 1 ∧ φ ^ pr + s ^ pr = 1 ∧
      L = (s / φ) ^ (pr - 1) ∧ 0 < L ∧ L < ε / 4 := by
  let c₀ : ℝ := (1 / 2 : ℝ) ^ (1 / pr)
  have hpr0 : 0 < pr := zero_lt_one.trans hpr
  have hpr_sub : 0 < pr - 1 := sub_pos.mpr hpr
  have hc₀_pos : 0 < c₀ := Real.rpow_pos_of_pos (by norm_num) _
  have hc₀_lt : c₀ < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by positivity)
  let δ : ℝ := (ε / 4) ^ (1 / (pr - 1))
  have hδ_pos : 0 < δ := Real.rpow_pos_of_pos (by positivity) _
  let s : ℝ := min (c₀ / 2) (c₀ * δ / 2)
  have hs_pos : 0 < s := lt_min (by positivity) (by positivity)
  have hs_le : s ≤ c₀ / 2 := min_le_left _ _
  have hs_lt_c₀ : s < c₀ := hs_le.trans_lt (half_lt_self hc₀_pos)
  have hs_lt_one : s < 1 := hs_lt_c₀.trans hc₀_lt
  have hc₀_pow : c₀ ^ pr = 1 / 2 := by
    dsimp only [c₀]
    rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel hpr0.ne', Real.rpow_one]
  have hspr_lt : s ^ pr < 1 / 2 :=
    (Real.rpow_lt_rpow hs_pos.le hs_lt_c₀ hpr0).trans_eq hc₀_pow
  have h1ms : 1 / 2 < 1 - s ^ pr := by linarith
  have h1ms_lt : 1 - s ^ pr < 1 := by linarith [Real.rpow_pos_of_pos hs_pos pr]
  let φ : ℝ := (1 - s ^ pr) ^ (1 / pr)
  have hφ_pos : 0 < φ := Real.rpow_pos_of_pos (by linarith) _
  have hφ_lt : φ < 1 := Real.rpow_lt_one (by linarith) h1ms_lt (by positivity)
  have hφ_ge_c₀ : c₀ ≤ φ := Real.rpow_le_rpow (by norm_num) h1ms.le (by positivity)
  have hφs : φ ^ pr + s ^ pr = 1 := by
    dsimp only [φ]
    rw [← Real.rpow_mul (by linarith), one_div_mul_cancel hpr0.ne', Real.rpow_one]
    ring
  let L : ℝ := (s / φ) ^ (pr - 1)
  have hL_pos : 0 < L := Real.rpow_pos_of_pos (div_pos hs_pos hφ_pos) _
  have hs_div_lt : s / φ < δ := by
    have h1 : s / φ ≤ s / c₀ := div_le_div_of_nonneg_left hs_pos.le hc₀_pos hφ_ge_c₀
    have h2 : s / c₀ ≤ (c₀ * δ / 2) / c₀ :=
      div_le_div_of_nonneg_right (min_le_right _ _) hc₀_pos.le
    have h3 : (c₀ * δ / 2) / c₀ = δ / 2 := by field_simp [hc₀_pos.ne']
    linarith [half_lt_self hδ_pos]
  have hL_lt : L < ε / 4 := by
    have hδ_pow : δ ^ (pr - 1) = ε / 4 := by
      dsimp only [δ]
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hpr_sub.ne', Real.rpow_one]
    exact (Real.rpow_lt_rpow (div_nonneg hs_pos.le hφ_pos.le) hs_div_lt hpr_sub).trans_eq hδ_pow
  exact ⟨s, φ, L, hs_pos, hs_lt_one, hφ_pos, hφ_lt, hφs, rfl, hL_pos, hL_lt⟩

end YoungTangent

section PhaseTwoStep

private noncomputable def cylUnitStep (c r' : unitInterval) (d : ℝ) : unitInterval :=
  let := Classical.propDecidable
  if hd : d ≤ 0 then c
  else if hreach : |(c : ℝ) - (r' : ℝ)| ≤ d then r'
  else if hlt : (c : ℝ) < (r' : ℝ) then
    ⟨(c : ℝ) + d, add_nonneg (unitInterval.nonneg c) (not_le.mp hd).le, by
      have hgt : d < |(c : ℝ) - (r' : ℝ)| := not_le.mp hreach
      rw [abs_of_neg (sub_neg.mpr hlt), neg_sub] at hgt
      linarith [unitInterval.le_one r']⟩
  else
    ⟨(c : ℝ) - d, by
      have hgt : d < |(c : ℝ) - (r' : ℝ)| := not_le.mp hreach
      rw [abs_of_nonneg (sub_nonneg.mpr (not_lt.mp hlt))] at hgt
      linarith [unitInterval.nonneg r'],
      by linarith [(not_le.mp hd).le, unitInterval.le_one c]⟩

private lemma dist_cylUnitStep_left (c r' : unitInterval) {d : ℝ} (hd : 0 ≤ d) :
    dist c (cylUnitStep c r' d) ≤ d := by
  dsimp only [cylUnitStep]
  split_ifs with h0 hreach hlt
  · simpa only [dist_self] using hd
  · simpa only [Subtype.dist_eq, Real.dist_eq] using hreach
  · rw [Subtype.dist_eq, Real.dist_eq]
    simp only [sub_add_cancel_left, abs_neg, abs_of_nonneg hd, le_refl]
  · rw [Subtype.dist_eq, Real.dist_eq]
    simp only [sub_sub_cancel, abs_of_nonneg hd, le_refl]

private lemma dist_cylUnitStep_right (c r' : unitInterval) {d : ℝ} (hd : 0 ≤ d) :
    dist (cylUnitStep c r' d) r' = max 0 (dist c r' - d) := by
  dsimp only [cylUnitStep]
  split_ifs with h0 hreach hlt
  · have hd0 : d = 0 := le_antisymm h0 hd
    subst hd0
    simp only [sub_zero, max_eq_right dist_nonneg]
  · rw [dist_self, eq_comm, max_eq_left]
    rw [Subtype.dist_eq, Real.dist_eq]
    linarith
  · rw [Subtype.dist_eq, Real.dist_eq, Subtype.dist_eq, Real.dist_eq]
    have hgt : d < |(c : ℝ) - (r' : ℝ)| := not_le.mp hreach
    rw [abs_of_neg (sub_neg.mpr hlt), neg_sub] at hgt ⊢
    rw [abs_of_neg (by linarith), max_eq_right (by linarith)]
    ring
  · rw [Subtype.dist_eq, Real.dist_eq, Subtype.dist_eq, Real.dist_eq]
    have hgt : d < |(c : ℝ) - (r' : ℝ)| := not_le.mp hreach
    rw [abs_of_nonneg (sub_nonneg.mpr (not_lt.mp hlt))] at hgt ⊢
    rw [abs_of_nonneg (by linarith), max_eq_right (by linarith)]
    ring

private lemma cylUnitStep_gt_of_gt {c r' : unitInterval} {d : ℝ} (hd : 0 < d)
    (hreach : d < |(c : ℝ) - (r' : ℝ)|) (hgt : (r' : ℝ) < (c : ℝ)) :
    (cylUnitStep c r' d : ℝ) = (c : ℝ) - d ∧ (r' : ℝ) < (cylUnitStep c r' d : ℝ) := by
  dsimp only [cylUnitStep]
  rw [dite_eq_right (not_le.mpr hd), dite_eq_right (not_le.mpr hreach),
    dite_eq_right (not_lt.mpr hgt.le)]
  rw [abs_of_nonneg (sub_nonneg.mpr hgt.le)] at hreach
  exact ⟨rfl, by linarith⟩

private lemma cylUnitStep_lt_of_pos_lt {c r' : unitInterval} {d : ℝ} (hd : 0 < d)
    (hreach : d < |(c : ℝ) - (r' : ℝ)|) (hlt : (c : ℝ) < (r' : ℝ)) :
    (cylUnitStep c r' d : ℝ) = (c : ℝ) + d ∧ (cylUnitStep c r' d : ℝ) < (r' : ℝ) := by
  dsimp only [cylUnitStep]
  rw [dite_eq_right (not_le.mpr hd), dite_eq_right (not_le.mpr hreach), dite_eq_left hlt]
  rw [abs_of_neg (sub_neg.mpr hlt), neg_sub] at hreach
  exact ⟨rfl, by linarith⟩

/-- Horizontal `ℓ_p` fiber distance when the second coordinate is held fixed. -/
lemma dist_toLp_snd_eq {α β : Type*} [PseudoMetricSpace α] [PseudoMetricSpace β]
    {p : ENNReal} [Fact (1 ≤ p)] (x : WithLp p (α × β)) (a' : α) :
    dist x (WithLp.toLp p (a', x.snd)) = dist x.fst a' := by
  rcases p.dichotomy with rfl | hp
  · simp [WithLp.prod_dist_eq_sup, WithLp.toLp_fst, WithLp.toLp_snd]
  · have hp0 : 0 < p.toReal := zero_lt_one.trans_le hp
    rw [WithLp.prod_dist_eq_add hp0]
    simp only [WithLp.toLp_fst, WithLp.toLp_snd, dist_self, Real.zero_rpow hp0.ne', add_zero]
    rw [← Real.rpow_mul dist_nonneg, mul_one_div_cancel hp0.ne', Real.rpow_one]

private noncomputable def cylPhaseTwoStep {B : Type*} [MetricSpace B] [TauCeti.IsGeodesicSpace B]
    (p : ENNReal) (s φ : ℝ) (c r' : WithLp p (B × unitInterval)) (t : ℝ) :
    WithLp p (B × unitInterval) :=
  let := Classical.propDecidable
  if t ≤ 0 then c
  else
    let pr := p.toReal
    let dB' := dist c.fst r'.fst
    if dB' ≤ φ * t then
      let remI := (t ^ pr - dB' ^ pr) ^ (1 / pr)
      WithLp.toLp p (r'.fst, cylUnitStep c.snd r'.snd remI)
    else
      let dI := min (dist c.snd r'.snd) (s * t)
      let dB := (t ^ pr - dI ^ pr) ^ (1 / pr)
      WithLp.toLp p (geodesicStep c.fst r'.fst dB, cylUnitStep c.snd r'.snd dI)

private lemma dist_cylPhaseTwoStep_le {B : Type*} [MetricSpace B] [TauCeti.IsGeodesicSpace B]
    {p : ENNReal} [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ⊤)
    {s φ t : ℝ} (hs0 : 0 < s) (hφ0 : 0 < φ)
    (hφs : φ ^ p.toReal + s ^ p.toReal = 1) (ht : 0 ≤ t)
    (c r' : WithLp p (B × unitInterval)) :
    dist c (cylPhaseTwoStep p s φ c r' t) ≤ t := by
  by_cases ht0 : t ≤ 0
  · have hteq : t = 0 := le_antisymm ht0 ht
    subst hteq
    simp [cylPhaseTwoStep]
  have ht_pos : 0 < t := lt_of_not_ge ht0
  have hpr : 1 < p.toReal := by
    have h1 : (1 : ENNReal).toReal < p.toReal :=
      (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp_top).mpr hp1
    simpa using h1
  have hpr0 : 0 < p.toReal := zero_lt_one.trans hpr
  dsimp only [cylPhaseTwoStep]
  rw [ite_eq_right ht0]
  set pr := p.toReal
  set dB' := dist c.fst r'.fst
  split_ifs with hB
  · set remI := (t ^ pr - dB' ^ pr) ^ (1 / pr)
    have hφ1 : φ ^ pr ≤ 1 := by
      have hs_pos : 0 ≤ s ^ pr := Real.rpow_nonneg hs0.le pr
      linarith
    have hsub_nn : 0 ≤ t ^ pr - dB' ^ pr := by
      have h1 : dB' ^ pr ≤ (φ * t) ^ pr := Real.rpow_le_rpow dist_nonneg hB hpr0.le
      have h2 : (φ * t) ^ pr = φ ^ pr * t ^ pr := Real.mul_rpow hφ0.le ht_pos.le
      have h3 : φ ^ pr * t ^ pr ≤ 1 * t ^ pr :=
        mul_le_mul_of_nonneg_right hφ1 (Real.rpow_nonneg ht_pos.le pr)
      linarith
    have hrem_nn : 0 ≤ remI := Real.rpow_nonneg hsub_nn _
    have hrem_pow : remI ^ pr = t ^ pr - dB' ^ pr := by
      dsimp only [remI]
      rw [← Real.rpow_mul hsub_nn, one_div_mul_cancel hpr0.ne', Real.rpow_one]
    rw [WithLp.prod_dist_eq_add hpr0, WithLp.toLp_fst, WithLp.toLp_snd]
    have hI : dist c.snd (cylUnitStep c.snd r'.snd remI) ^ pr ≤ remI ^ pr :=
      Real.rpow_le_rpow dist_nonneg (dist_cylUnitStep_left c.snd r'.snd hrem_nn) hpr0.le
    have hsum : dist c.fst r'.fst ^ pr + dist c.snd (cylUnitStep c.snd r'.snd remI) ^ pr ≤
        t ^ pr := by
      change dB' ^ pr + dist c.snd (cylUnitStep c.snd r'.snd remI) ^ pr ≤ t ^ pr
      linarith
    calc
      (dist c.fst r'.fst ^ pr + dist c.snd (cylUnitStep c.snd r'.snd remI) ^ pr) ^ (1 / pr)
          ≤ (t ^ pr) ^ (1 / pr) := Real.rpow_le_rpow
            (add_nonneg (Real.rpow_nonneg dist_nonneg _) (Real.rpow_nonneg dist_nonneg _))
            hsum (by positivity)
      _ = t := by
          rw [← Real.rpow_mul ht_pos.le, mul_one_div_cancel hpr0.ne', Real.rpow_one]
  · set dI := min (dist c.snd r'.snd) (s * t)
    set dB := (t ^ pr - dI ^ pr) ^ (1 / pr)
    have hdI_nn : 0 ≤ dI := le_min dist_nonneg (mul_nonneg hs0.le ht_pos.le)
    have hdI_le : dI ≤ s * t := min_le_right _ _
    have hs_pow_le : s ^ pr ≤ 1 := by
      have h1 : 0 ≤ φ ^ pr := Real.rpow_nonneg hφ0.le pr
      linarith
    have hsub_nn : 0 ≤ t ^ pr - dI ^ pr := by
      have h1 : dI ^ pr ≤ (s * t) ^ pr := Real.rpow_le_rpow hdI_nn hdI_le hpr0.le
      have h2 : (s * t) ^ pr = s ^ pr * t ^ pr := Real.mul_rpow hs0.le ht_pos.le
      have h3 : s ^ pr * t ^ pr ≤ 1 * t ^ pr :=
        mul_le_mul_of_nonneg_right hs_pow_le (Real.rpow_nonneg ht_pos.le pr)
      linarith
    have hdB_nn : 0 ≤ dB := Real.rpow_nonneg hsub_nn _
    have hdB_pow : dB ^ pr = t ^ pr - dI ^ pr := by
      dsimp only [dB]
      rw [← Real.rpow_mul hsub_nn, one_div_mul_cancel hpr0.ne', Real.rpow_one]
    rw [WithLp.prod_dist_eq_add hpr0, WithLp.toLp_fst, WithLp.toLp_snd]
    have hB_pow : dist c.fst (geodesicStep c.fst r'.fst dB) ^ pr ≤ dB ^ pr :=
      Real.rpow_le_rpow dist_nonneg (dist_geodesicStep_left hdB_nn) hpr0.le
    have hI_pow : dist c.snd (cylUnitStep c.snd r'.snd dI) ^ pr ≤ dI ^ pr :=
      Real.rpow_le_rpow dist_nonneg (dist_cylUnitStep_left c.snd r'.snd hdI_nn) hpr0.le
    have hsum : dist c.fst (geodesicStep c.fst r'.fst dB) ^ pr +
        dist c.snd (cylUnitStep c.snd r'.snd dI) ^ pr ≤ t ^ pr := by linarith
    calc
      (dist c.fst (geodesicStep c.fst r'.fst dB) ^ pr +
          dist c.snd (cylUnitStep c.snd r'.snd dI) ^ pr) ^ (1 / pr)
          ≤ (t ^ pr) ^ (1 / pr) := Real.rpow_le_rpow
            (add_nonneg (Real.rpow_nonneg dist_nonneg _) (Real.rpow_nonneg dist_nonneg _))
            hsum (by positivity)
      _ = t := by
          rw [← Real.rpow_mul ht_pos.le, mul_one_div_cancel hpr0.ne', Real.rpow_one]

private lemma cylPhaseTwoStep_descent {B : Type*} [MetricSpace B] [TauCeti.IsGeodesicSpace B]
    {p : ENNReal} [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ⊤)
    {s φ L t : ℝ} (hs0 : 0 < s) (hφ0 : 0 < φ)
    (hφs : φ ^ p.toReal + s ^ p.toReal = 1) (hL : L = (s / φ) ^ (p.toReal - 1))
    (ht : 0 < t) {r r' c : WithLp p (B × unitInterval)} (hrr' : dist r r' ≤ t) :
    let c' := cylPhaseTwoStep p s φ c r' t
    let D := dist r.fst c.fst
    let D' := dist r'.fst c'.fst
    let gap := |(c.snd : ℝ) - (r.snd : ℝ)|
    let gap' := |(c'.snd : ℝ) - (r'.snd : ℝ)|
    (D' + L * gap' ≤ D + L * gap) ∧
      (0 < gap → 0 < gap' →
        ((c.snd : ℝ) < (r.snd : ℝ) ∧ (c'.snd : ℝ) < (r'.snd : ℝ) ∧
          (c.snd : ℝ) + s * t ≤ (c'.snd : ℝ)) ∨
        ((r.snd : ℝ) < (c.snd : ℝ) ∧ (r'.snd : ℝ) < (c'.snd : ℝ) ∧
          (c'.snd : ℝ) ≤ (c.snd : ℝ) - s * t) ∨
        D' + L * gap' ≤ D + L * gap - 2 * L * gap) := by
  intro c' D D' gap gap'
  have hpr : 1 < p.toReal := by
    have h1 : (1 : ENNReal).toReal < p.toReal :=
      (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp_top).mpr hp1
    simpa using h1
  have hpr0 : 0 < p.toReal := zero_lt_one.trans hpr
  have hL0 : 0 < L := by rw [hL]; exact Real.rpow_pos_of_pos (div_pos hs0 hφ0) _
  let pr := p.toReal
  let d_rB := dist r.fst r'.fst
  let d_rI := |(r.snd : ℝ) - (r'.snd : ℝ)|
  have hdr_pow : d_rB ^ pr + d_rI ^ pr ≤ t ^ pr := by
    have hpow := Real.rpow_le_rpow dist_nonneg hrr' hpr0.le
    rw [WithLp.prod_dist_eq_add hpr0, ← Real.rpow_mul
      (add_nonneg (Real.rpow_nonneg dist_nonneg _) (Real.rpow_nonneg dist_nonneg _)),
      one_div_mul_cancel hpr0.ne', Real.rpow_one] at hpow
    simpa [d_rB, d_rI, Subtype.dist_eq, Real.dist_eq] using hpow
  let Dmid := dist c.fst r'.fst
  let gapMid := |(c.snd : ℝ) - (r'.snd : ℝ)|
  have hDmid_tri : Dmid ≤ D + d_rB := by
    calc Dmid = dist c.fst r'.fst := rfl
      _ ≤ dist c.fst r.fst + dist r.fst r'.fst := dist_triangle _ _ _
      _ = D + d_rB := by rw [dist_comm c.fst r.fst]
  have hgapMid_tri : gapMid ≤ gap + d_rI := by
    simpa [gapMid, gap, d_rI, Subtype.dist_eq, Real.dist_eq] using
      dist_triangle c.snd r.snd r'.snd
  have hcommon : ∀ d_cI : ℝ,
      0 < d_cI → s * t ≤ d_cI →
      (c'.snd = cylUnitStep c.snd r'.snd d_cI) →
      (gapMid ≤ d_cI → D' ≤ D + L * gap) →
      (d_cI < gapMid → D' + L * (gap + d_rI - d_cI) ≤ D + L * gap) →
      (D' + L * gap' ≤ D + L * gap) ∧
        (0 < gap → 0 < gap' →
          ((c.snd : ℝ) < (r.snd : ℝ) ∧ (c'.snd : ℝ) < (r'.snd : ℝ) ∧
            (c.snd : ℝ) + s * t ≤ (c'.snd : ℝ)) ∨
          ((r.snd : ℝ) < (c.snd : ℝ) ∧ (r'.snd : ℝ) < (c'.snd : ℝ) ∧
            (c'.snd : ℝ) ≤ (c.snd : ℝ) - s * t) ∨
          D' + L * gap' ≤ D + L * gap - 2 * L * gap) := by
    intro d_cI hdcI_pos hst_le hc'snd hzero_case hpos_case
    have hgap'_eq : gap' = max 0 (gapMid - d_cI) := by
      have h := dist_cylUnitStep_right c.snd r'.snd hdcI_pos.le
      rw [← hc'snd] at h
      simpa [gap', gapMid, Subtype.dist_eq, Real.dist_eq] using h
    have hle_main : D' + L * gap' ≤ D + L * gap := by
      rw [hgap'_eq]
      by_cases hzero : gapMid ≤ d_cI
      · rw [max_eq_left (sub_nonpos.mpr hzero), mul_zero, add_zero]
        exact hzero_case hzero
      · have hdcI_lt : d_cI < gapMid := lt_of_not_ge hzero
        rw [max_eq_right (sub_nonneg.mpr hdcI_lt.le)]
        have hcore := hpos_case hdcI_lt
        have hmul : L * (gapMid - d_cI) ≤ L * (gap + d_rI - d_cI) :=
          mul_le_mul_of_nonneg_left (by linarith) hL0.le
        linarith
    refine ⟨hle_main, fun hgap_pos hgap'_pos ↦ ?_⟩
    have hdcI_lt : d_cI < gapMid := by
      by_contra h
      have h0 : gapMid - d_cI ≤ 0 := sub_nonpos.mpr (not_lt.mp h)
      rw [hgap'_eq, max_eq_left h0] at hgap'_pos
      linarith
    have hgap'_exact : gap' = gapMid - d_cI := by
      rw [hgap'_eq, max_eq_right (sub_nonneg.mpr hdcI_lt.le)]
    have hcore := hpos_case hdcI_lt
    have hcr_ne : (c.snd : ℝ) ≠ (r.snd : ℝ) := by
      intro h; simp [gap, h] at hgap_pos
    have hcr'_ne : (c.snd : ℝ) ≠ (r'.snd : ℝ) := by
      intro h; simp [gapMid, h] at hdcI_lt; linarith
    rcases lt_or_gt_of_ne hcr_ne with hlt1 | hgt1 <;>
        rcases lt_or_gt_of_ne hcr'_ne with hlt2 | hgt2
    · left
      have hstep := cylUnitStep_lt_of_pos_lt hdcI_pos hdcI_lt hlt2
      rw [← hc'snd] at hstep
      exact ⟨hlt1, hstep.2, by linarith⟩
    · right; right
      have hgap_val : gap = (r.snd : ℝ) - (c.snd : ℝ) := by
        dsimp only [gap]; rw [abs_of_neg (sub_neg.mpr hlt1), neg_sub]
      have hgapMid_val : gapMid = (c.snd : ℝ) - (r'.snd : ℝ) := by
        dsimp only [gapMid]; rw [abs_of_nonneg (sub_nonneg.mpr hgt2.le)]
      have hd_rI_val : d_rI = (r.snd : ℝ) - (r'.snd : ℝ) := by
        dsimp only [d_rI]; rw [abs_of_nonneg (by linarith)]
      have hgap_cross : gap' = gap + d_rI - d_cI - 2 * gap := by linarith
      rw [hgap_cross]
      linarith
    · right; right
      have hgap_val : gap = (c.snd : ℝ) - (r.snd : ℝ) := by
        dsimp only [gap]; rw [abs_of_nonneg (sub_nonneg.mpr hgt1.le)]
      have hgapMid_val : gapMid = (r'.snd : ℝ) - (c.snd : ℝ) := by
        dsimp only [gapMid]; rw [abs_of_neg (sub_neg.mpr hlt2), neg_sub]
      have hd_rI_val : d_rI = (r'.snd : ℝ) - (r.snd : ℝ) := by
        dsimp only [d_rI]; rw [abs_of_neg (by linarith), neg_sub]
      have hgap_cross : gap' = gap + d_rI - d_cI - 2 * gap := by linarith
      rw [hgap_cross]
      linarith
    · right; left
      have hstep := cylUnitStep_gt_of_gt hdcI_pos hdcI_lt hgt2
      rw [← hc'snd] at hstep
      exact ⟨hgt1, hstep.2, by linarith⟩
  by_cases hB : Dmid ≤ φ * t
  · set remI := (t ^ pr - Dmid ^ pr) ^ (1 / pr)
    have hD'_zero : D' = 0 := by
      dsimp only [D', c', cylPhaseTwoStep]
      split_ifs with ht0
      · linarith
      · change dist r'.fst r'.fst = 0
        exact dist_self _
    have hc'snd : c'.snd = cylUnitStep c.snd r'.snd remI := by
      dsimp only [c', cylPhaseTwoStep]
      split_ifs with ht0
      · linarith
      · rfl
    have hrem_pow_ge : (s * t) ^ pr ≤ t ^ pr - Dmid ^ pr := by
      have h1 : Dmid ^ pr ≤ (φ * t) ^ pr := Real.rpow_le_rpow dist_nonneg hB hpr0.le
      have hsum : (φ * t) ^ pr + (s * t) ^ pr = t ^ pr := by
        rw [Real.mul_rpow hφ0.le ht.le, Real.mul_rpow hs0.le ht.le, ← add_mul, hφs, one_mul]
      linarith
    have hst_nn : 0 ≤ s * t := mul_nonneg hs0.le ht.le
    have hrem_nn : 0 ≤ t ^ pr - Dmid ^ pr :=
      (Real.rpow_nonneg hst_nn pr).trans hrem_pow_ge
    have hrem_ge_st : s * t ≤ remI := by
      have hpow : ((s * t) ^ pr) ^ (1 / pr) ≤ remI :=
        Real.rpow_le_rpow (Real.rpow_nonneg hst_nn pr) hrem_pow_ge (by positivity)
      rwa [← Real.rpow_mul hst_nn, mul_one_div_cancel hpr0.ne', Real.rpow_one] at hpow
    have hrem_pos : 0 < remI := (mul_pos hs0 ht).trans_le hrem_ge_st
    have hrem_pow : Dmid ^ pr + remI ^ pr = t ^ pr := by
      dsimp only [remI]
      rw [← Real.rpow_mul hrem_nn, one_div_mul_cancel hpr0.ne', Real.rpow_one]
      ring
    refine hcommon remI hrem_pos hrem_ge_st hc'snd ?_ ?_
    · intro _
      rw [hD'_zero]
      exact add_nonneg dist_nonneg (mul_nonneg hL0.le (abs_nonneg _))
    · intro _
      rw [hD'_zero, zero_add]
      by_cases hdr_le : Dmid ≤ d_rB
      · have hrem_ge_dr : d_rI ≤ remI := by
          have hpow : d_rI ^ pr ≤ remI ^ pr := by
            have h1 : Dmid ^ pr ≤ d_rB ^ pr := Real.rpow_le_rpow dist_nonneg hdr_le hpr0.le
            linarith
          exact (Real.rpow_le_rpow_iff (abs_nonneg _) hrem_pos.le hpr0).mp hpow
        have h1 : L * (d_rI - remI) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hL0.le (by linarith)
        have h2 : 0 ≤ D := dist_nonneg
        linarith
      · have hdr_lt : d_rB ≤ Dmid := (lt_of_not_ge hdr_le).le
        have hy := young_case1_le hpr hs0 hφ0 hφs hL ht dist_nonneg hB hrem_pos hrem_pow
          dist_nonneg hdr_lt (abs_nonneg _) hdr_pow
        have h1 : L * (gap + d_rI - remI) = L * gap + L * (d_rI - remI) := by ring
        linarith
  · have hB_gt : φ * t < Dmid := lt_of_not_ge hB
    set dI := min gapMid (s * t)
    set dB := (t ^ pr - dI ^ pr) ^ (1 / pr)
    have hD'_eq : D' = max 0 (Dmid - dB) := by
      dsimp only [D', c', cylPhaseTwoStep]
      rw [ite_eq_right (not_le.mpr ht), ite_eq_right hB]
      have hdI_nn : 0 ≤ dI := le_min (abs_nonneg _) (mul_nonneg hs0.le ht.le)
      have hdI_le : dI ≤ s * t := min_le_right _ _
      have hs_pow_le : s ^ pr ≤ 1 := by
        have h1 : 0 ≤ φ ^ pr := Real.rpow_nonneg hφ0.le pr
        linarith
      have hsub_nn : 0 ≤ t ^ pr - dI ^ pr := by
        have h1 : dI ^ pr ≤ (s * t) ^ pr := Real.rpow_le_rpow hdI_nn hdI_le hpr0.le
        have h2 : (s * t) ^ pr = s ^ pr * t ^ pr := Real.mul_rpow hs0.le ht.le
        have h3 : s ^ pr * t ^ pr ≤ 1 * t ^ pr :=
          mul_le_mul_of_nonneg_right hs_pow_le (Real.rpow_nonneg ht.le pr)
        linarith
      have hdB_nn : 0 ≤ dB := Real.rpow_nonneg hsub_nn _
      change dist r'.fst (geodesicStep c.fst r'.fst dB) = max 0 (Dmid - dB)
      rw [dist_comm, geodesicStep_dist_right hdB_nn]
    have hc'snd : c'.snd = cylUnitStep c.snd r'.snd dI := by
      dsimp only [c', cylPhaseTwoStep]
      rw [ite_eq_right (not_le.mpr ht), ite_eq_right hB]
      rfl
    have hφ_pow_ge : (φ * t) ^ pr ≤ t ^ pr - dI ^ pr := by
      have hdI_nn : 0 ≤ dI := le_min (abs_nonneg _) (mul_nonneg hs0.le ht.le)
      have h1 : dI ^ pr ≤ (s * t) ^ pr := Real.rpow_le_rpow hdI_nn (min_le_right _ _) hpr0.le
      have hsum : (φ * t) ^ pr + (s * t) ^ pr = t ^ pr := by
        rw [Real.mul_rpow hφ0.le ht.le, Real.mul_rpow hs0.le ht.le, ← add_mul, hφs, one_mul]
      linarith
    have hdB_ge_φt : φ * t ≤ dB := by
      have hφt_nn : 0 ≤ φ * t := mul_nonneg hφ0.le ht.le
      have hpow : ((φ * t) ^ pr) ^ (1 / pr) ≤ dB :=
        Real.rpow_le_rpow (Real.rpow_nonneg hφt_nn pr) hφ_pow_ge (by positivity)
      rwa [← Real.rpow_mul hφt_nn, mul_one_div_cancel hpr0.ne', Real.rpow_one] at hpow
    have hdB_pos : 0 < dB := (mul_pos hφ0 ht).trans_le hdB_ge_φt
    have hdB_pow : dB ^ pr + dI ^ pr = t ^ pr := by
      have hsub_nn : 0 ≤ t ^ pr - dI ^ pr :=
        (Real.rpow_nonneg (mul_nonneg hφ0.le ht.le) pr).trans hφ_pow_ge
      dsimp only [dB]
      rw [← Real.rpow_mul hsub_nn, one_div_mul_cancel hpr0.ne', Real.rpow_one]
      ring
    by_cases hgapMid_le : gapMid ≤ s * t
    · have hdI_eq : dI = gapMid := min_eq_left hgapMid_le
      have hgap'_zero : gap' = 0 := by
        have h := dist_cylUnitStep_right c.snd r'.snd (by positivity : 0 ≤ dI)
        rw [← hc'snd] at h
        have h1 : dist c.snd r'.snd - dI ≤ 0 := by
          change gapMid - dI ≤ 0
          linarith
        rw [max_eq_left h1] at h
        simpa [gap', Subtype.dist_eq, Real.dist_eq] using h
      have hD'_le : D' ≤ D + L * gap := by
        rw [hD'_eq]
        refine max_le (add_nonneg dist_nonneg (mul_nonneg hL0.le (abs_nonneg _))) ?_
        have hy := young_case2_sub2a_le hpr hs0 hφ0 hL hdB_pos hdB_ge_φt
          (le_min (abs_nonneg _) (mul_nonneg hs0.le ht.le)) (min_le_right _ _) hdB_pow
          dist_nonneg (abs_nonneg _) hdr_pow
        have hmax : max 0 (L * (dI - d_rI)) ≤ L * gap := by
          refine max_le (mul_nonneg hL0.le (abs_nonneg _)) ?_
          exact mul_le_mul_of_nonneg_left (by linarith) hL0.le
        linarith
      refine ⟨by rw [hgap'_zero, mul_zero, add_zero]; exact hD'_le, fun _ hgap'_pos ↦ ?_⟩
      linarith
    · have hst_lt : s * t < gapMid := lt_of_not_ge hgapMid_le
      have hdI_eq : dI = s * t := min_eq_right hst_lt.le
      have hst_pos : 0 < s * t := mul_pos hs0 ht
      have hc'snd' : c'.snd = cylUnitStep c.snd r'.snd (s * t) := by rwa [hdI_eq] at hc'snd
      refine hcommon (s * t) hst_pos le_rfl hc'snd' (fun h ↦ absurd h (not_le.mpr hst_lt)) ?_
      intro _
      have hdB_eq : dB = φ * t := by
        have hpow : dB ^ pr = (φ * t) ^ pr := by
          have hsum : (φ * t) ^ pr + (s * t) ^ pr = t ^ pr := by
            rw [Real.mul_rpow hφ0.le ht.le, Real.mul_rpow hs0.le ht.le, ← add_mul, hφs, one_mul]
          rw [hdI_eq] at hdB_pow
          linarith
        exact (Real.rpow_left_inj hdB_pos.le (mul_nonneg hφ0.le ht.le) hpr0.ne').mp hpow
      rw [hD'_eq, hdB_eq, max_eq_right (sub_nonneg.mpr hB_gt.le)]
      have hy := young_case2_le hpr hs0 hφ0 hφs hL ht dist_nonneg (abs_nonneg _) hdr_pow
      linarith

end PhaseTwoStep

section CylinderUpperBound

private noncomputable def cylTwoPhaseCopStrategy {B : Type*} [MetricSpace B] [CompactSpace B]
    [TauCeti.IsGeodesicSpace B] {k : ℕ} [NeZero k] {p : ENNReal} [Fact (1 ≤ p)]
    (hp1 : 1 < p) (hp_top : p ≠ ⊤) (N₀ : ℕ) (τ : ℕ → ℝ) {s φ : ℝ}
    (hs0 : 0 < s) (hφ0 : 0 < φ) (hφs : φ ^ p.toReal + s ^ p.toReal = 1) :
    CopStrategy (WithLp p (B × unitInterval)) k where
  move r' c σ :=
    let := Classical.propDecidable
    if ∃ m < N₀, σ 0 = τ m then
      let m := sInf {a : ℕ | a < N₀ ∧ σ 0 = τ a}
      let cB' := optCopStep (N₀ - (m + 1)) r'.fst (fun j ↦ (c j).fst) σ
      fun i ↦ WithLp.toLp p (cB' i, (c i).snd)
    else
      fun i ↦ cylPhaseTwoStep p s φ (c i) r' (σ 0)
  dist_move_le r' c σ hσ i := by
    dsimp only
    split_ifs with h
    · rw [dist_toLp_snd_eq]
      exact dist_optCopStep_apply_le r'.fst (fun j ↦ (c j).fst) hσ i
    · exact dist_cylPhaseTwoStep_le hp1 hp_top hs0 hφ0 hφs hσ (c i) r'

private lemma cylTwoPhaseCopStrategy_phase1 {B : Type*} [MetricSpace B] [CompactSpace B]
    [TauCeti.IsGeodesicSpace B] {k : ℕ} [NeZero k] {p : ENNReal} [Fact (1 ≤ p)]
    (hp1 : 1 < p) (hp_top : p ≠ ⊤) (N₀ : ℕ) {τ : ℕ → ℝ} (hτ : IsDecreasingAgility τ)
    {s φ : ℝ} (hs0 : 0 < s) (hφ0 : 0 < φ) (hφs : φ ^ p.toReal + s ^ p.toReal = 1)
    (sRob : RobberStrategy (WithLp p (B × unitInterval)) k) :
    let q := cylTwoPhaseCopStrategy hp1 hp_top N₀ τ hs0 hφ0 hφs
    let traj := trajectory sRob.initR sRob.initC τ sRob.moveStrat q
    ∀ m ≤ N₀,
      finiteVal (N₀ - m) (traj m).1.fst (fun i ↦ ((traj m).2 i).fst) (shift^[m] τ) ≤
        finiteVal N₀ sRob.initR.fst (fun i ↦ (sRob.initC i).fst) τ := by
  intro q traj m hm
  induction m with
  | zero => simp [traj]
  | succ m ih =>
    have hm_lt : m < N₀ := Nat.lt_of_succ_le hm
    have hprev := ih hm_lt.le
    have hrob : dist (traj m).1.fst (traj (m + 1)).1.fst ≤ (shift^[m] τ) 0 := by
      have h1 := trajectory_robber_dist_le sRob.initR sRob.initC sRob.moveStrat q
        (hτ.isAgility.nonneg m) (n := m)
      have h2 := WithLp.dist_fst_le (traj m).1 (traj (m + 1)).1
      simpa [shift_iterate] using h2.trans h1
    have hc_eq : (fun i ↦ ((traj (m + 1)).2 i).fst) =
        optCopStep (N₀ - (m + 1)) (traj (m + 1)).1.fst (fun i ↦ ((traj m).2 i).fst)
          (shift^[m] τ) := by
      funext i
      change (q.move (traj (m + 1)).1 (traj m).2 (shift^[m] τ) i).fst = _
      have hex : ∃ m' < N₀, (shift^[m] τ) 0 = τ m' :=
        ⟨m, hm_lt, by simp [shift_iterate]⟩
      have hmem := Nat.sInf_mem (s := {a : ℕ | a < N₀ ∧ (shift^[m] τ) 0 = τ a}) hex
      have hsInf_eq : sInf {a : ℕ | a < N₀ ∧ (shift^[m] τ) 0 = τ a} = m := by
        have hspec : τ m = τ (sInf {a : ℕ | a < N₀ ∧ (shift^[m] τ) 0 = τ a}) := by
          simpa [shift_iterate] using hmem.2
        exact hτ.injective hspec.symm
      dsimp only [q, cylTwoPhaseCopStrategy]
      split_ifs
      change (WithLp.toLp p _).fst = _
      rw [hsInf_eq]
      rfl
    have hτm : 0 ≤ (shift^[m] τ) 0 := by
      simpa [shift_iterate] using hτ.isAgility.nonneg m
    have hstep := finiteVal_optCopStep_le_succ (N := N₀ - (m + 1)) hτm hrob
      (c := fun i ↦ ((traj m).2 i).fst)
    rw [← hc_eq, show shift (shift^[m] τ) = shift^[m + 1] τ by
      rw [← Function.iterate_succ_apply' shift m τ]] at hstep
    rw [show N₀ - (m + 1) + 1 = N₀ - m by omega] at hstep
    exact hstep.trans hprev

private lemma cylTwoPhaseCopStrategy_phase2 {B : Type*} [MetricSpace B] [CompactSpace B]
    [TauCeti.IsGeodesicSpace B] {k : ℕ} [NeZero k] {p : ENNReal} [Fact (1 ≤ p)]
    (hp1 : 1 < p) (hp_top : p ≠ ⊤) (N₀ : ℕ) {τ : ℕ → ℝ} (hτ : IsDecreasingAgility τ)
    {s φ : ℝ} (hs0 : 0 < s) (hφ0 : 0 < φ) (hφs : φ ^ p.toReal + s ^ p.toReal = 1)
    (sRob : RobberStrategy (WithLp p (B × unitInterval)) k) (j : ℕ) (i : Fin k) :
    let q := cylTwoPhaseCopStrategy hp1 hp_top N₀ τ hs0 hφ0 hφs
    let traj := trajectory sRob.initR sRob.initC τ sRob.moveStrat q
    (traj (N₀ + j + 1)).2 i =
      cylPhaseTwoStep p s φ ((traj (N₀ + j)).2 i) (traj (N₀ + j + 1)).1 (τ (N₀ + j)) := by
  intro q traj
  change q.move (traj (N₀ + j + 1)).1 (traj (N₀ + j)).2 (shift^[N₀ + j] τ) i = _
  have hno : ¬ ∃ m < N₀, (shift^[N₀ + j] τ) 0 = τ m := by
    rintro ⟨m, hm, heq⟩
    simp only [shift_iterate, zero_add] at heq
    have hlt : m < N₀ + j := by omega
    exact (hτ.strictAnti hlt).ne heq
  dsimp only [q, cylTwoPhaseCopStrategy]
  rw [ite_eq_right hno]
  simp [shift_iterate]

/-- **Example 3 (upper bound, decreasing agility, `infVal` supremum)**: for `1 < p < ∞` and any
strictly decreasing agility `τ`,
`\overline{\mathrm{Val}}_R(B \times_p I, k, \tau) \le \sup_{(r, c)} \Val(r, c, \tau)`. -/
theorem valRAt_withLpProd_le_iSup_infVal {B : Type*} [MetricSpace B] [CompactSpace B]
    [Nonempty B] [TauCeti.IsGeodesicSpace B] (k : ℕ) [NeZero k] {p : ENNReal} [Fact (1 ≤ p)]
    (hp1 : 1 < p) (hp_top : p ≠ ⊤) {τ : ℕ → ℝ} (hτ : IsDecreasingAgility τ) :
    valRAt (WithLp p (B × unitInterval)) k τ ≤
      ⨆ x : B × (Fin k → B), infVal x.1 x.2 τ := by
  have hpr : 1 < p.toReal := by
    have h1 : (1 : ENNReal).toReal < p.toReal :=
      (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp_top).mpr hp1
    simpa using h1
  let V : ℝ := ⨆ x : B × (Fin k → B), infVal x.1 x.2 τ
  have hbddV : BddAbove (Set.range fun x : B × (Fin k → B) ↦ infVal x.1 x.2 τ) :=
    ⟨Metric.diam (Set.univ : Set B), by
      rintro _ ⟨x, rfl⟩
      exact (infVal_le_copDist x.1 x.2 τ).trans (copDist_le_diam x.1 x.2)⟩
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨s, φ, L, hs0, hs1, hφ0, hφ1, hφs, hL, hL0, hL_lt⟩ :=
    exists_slope_params hpr hε
  obtain ⟨N₀, hN₀⟩ := exists_forall_isEpsApprox (X := B) (k := k) (show 0 < ε / 4 by positivity) τ
  let q := cylTwoPhaseCopStrategy (B := B) (k := k) hp1 hp_top N₀ τ hs0 hφ0 hφs
  refine (valRAt_le_of_strategy q fun sRob ↦ ?_).trans (le_refl _)
  let traj := trajectory sRob.initR sRob.initC τ sRob.moveStrat q
  have hfin_N₀ := cylTwoPhaseCopStrategy_phase1 hp1 hp_top N₀ hτ hs0 hφ0 hφs sRob N₀ (le_refl N₀)
  rw [Nat.sub_self, finiteVal_zero] at hfin_N₀
  have happrox := hN₀ N₀ (le_refl N₀) sRob.initR.fst (fun i ↦ (sRob.initC i).fst)
  have hinf_le_V : infVal sRob.initR.fst (fun i ↦ (sRob.initC i).fst) τ ≤ V :=
    le_ciSup hbddV (sRob.initR.fst, fun i ↦ (sRob.initC i).fst)
  have hcop_lt : copDist (traj N₀).1.fst (fun i ↦ ((traj N₀).2 i).fst) < V + ε / 4 := by
    linarith
  obtain ⟨i₀, hi₀⟩ := exists_copDist_eq (traj N₀).1.fst (fun i ↦ ((traj N₀).2 i).fst)
  let D : ℕ → ℝ := fun m ↦ dist (traj m).1.fst ((traj m).2 i₀).fst
  let gap : ℕ → ℝ := fun m ↦ |(((traj m).2 i₀).snd : ℝ) - ((traj m).1.snd : ℝ)|
  let Φ : ℕ → ℝ := fun m ↦ D m + L * gap m
  have hD_N₀ : D N₀ < V + ε / 4 := by
    change dist (traj N₀).1.fst ((traj N₀).2 i₀).fst < V + ε / 4
    linarith [hi₀]
  have hgap_N₀ : gap N₀ ≤ 1 := by
    dsimp only [gap]
    have h1 : (((traj N₀).2 i₀).snd : ℝ) ≤ 1 := unitInterval.le_one _
    have h2 : (0 : ℝ) ≤ ((traj N₀).2 i₀).snd := unitInterval.nonneg _
    have h3 : ((traj N₀).1.snd : ℝ) ≤ 1 := unitInterval.le_one _
    have h4 : (0 : ℝ) ≤ (traj N₀).1.snd := unitInterval.nonneg _
    exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
  have hΦ_N₀ : Φ N₀ < V + ε / 2 := by
    have hLgap : L * gap N₀ ≤ L * 1 := mul_le_mul_of_nonneg_left hgap_N₀ hL0.le
    linarith
  have hstep_all : ∀ j : ℕ,
      (Φ (N₀ + j + 1) ≤ Φ (N₀ + j)) ∧
      (0 < gap (N₀ + j) → 0 < gap (N₀ + j + 1) →
        (((traj (N₀ + j)).2 i₀).snd : ℝ) < ((traj (N₀ + j)).1.snd : ℝ) ∧
          (((traj (N₀ + j + 1)).2 i₀).snd : ℝ) < ((traj (N₀ + j + 1)).1.snd : ℝ) ∧
          (((traj (N₀ + j)).2 i₀).snd : ℝ) + s * τ (N₀ + j) ≤
            (((traj (N₀ + j + 1)).2 i₀).snd : ℝ) ∨
        ((traj (N₀ + j)).1.snd : ℝ) < (((traj (N₀ + j)).2 i₀).snd : ℝ) ∧
          ((traj (N₀ + j + 1)).1.snd : ℝ) < (((traj (N₀ + j + 1)).2 i₀).snd : ℝ) ∧
          (((traj (N₀ + j + 1)).2 i₀).snd : ℝ) ≤
            (((traj (N₀ + j)).2 i₀).snd : ℝ) - s * τ (N₀ + j) ∨
        Φ (N₀ + j + 1) ≤ Φ (N₀ + j) - 2 * L * gap (N₀ + j)) := by
    intro j
    have hrr' : dist (traj (N₀ + j)).1 (traj (N₀ + j + 1)).1 ≤ τ (N₀ + j) :=
      trajectory_robber_dist_le sRob.initR sRob.initC sRob.moveStrat q
        (hτ.isAgility.nonneg (N₀ + j))
    have hc' : (traj (N₀ + j + 1)).2 i₀ =
        cylPhaseTwoStep p s φ ((traj (N₀ + j)).2 i₀) (traj (N₀ + j + 1)).1 (τ (N₀ + j)) :=
      cylTwoPhaseCopStrategy_phase2 hp1 hp_top N₀ hτ hs0 hφ0 hφs sRob j i₀
    have hdes := cylPhaseTwoStep_descent hp1 hp_top hs0 hφ0 hφs hL
      (hτ.isAgility.pos (N₀ + j)) (c := (traj (N₀ + j)).2 i₀) hrr'
    dsimp only [Φ, D, gap]
    rwa [hc']
  have hΦ_le_N₀ : ∀ j : ℕ, Φ (N₀ + j) ≤ Φ N₀ := by
    intro j
    induction j with
    | zero => simp
    | succ j ih => exact (hstep_all j).1.trans ih
  by_contra hnot
  push Not at hnot
  have hfar : ∀ j : ℕ, V + ε < dist (traj (N₀ + j)).1 ((traj (N₀ + j)).2 i₀) := by
    intro j
    have h1 := gameOutcomeFrom_le_step sRob.initR sRob.initC τ sRob.moveStrat q (N₀ + j)
    have h2 : copDist (traj (N₀ + j)).1 (traj (N₀ + j)).2 ≤
        dist (traj (N₀ + j)).1 ((traj (N₀ + j)).2 i₀) :=
      copDist_le _ _ i₀
    change gameOutcome τ sRob q ≤ _ at h1
    linarith
  have hgap_lb : ∀ j : ℕ, ε / 2 < gap (N₀ + j) := by
    intro j
    have htri : dist (traj (N₀ + j)).1 ((traj (N₀ + j)).2 i₀) ≤
        D (N₀ + j) + gap (N₀ + j) := by
      have h := dist_withLp_prod_le_add p (traj (N₀ + j)).1 ((traj (N₀ + j)).2 i₀)
      simpa [D, gap, Subtype.dist_eq, Real.dist_eq, abs_sub_comm] using h
    have h1 := hfar j
    have h2 : D (N₀ + j) + L * gap (N₀ + j) < V + ε / 2 := (hΦ_le_N₀ j).trans_lt hΦ_N₀
    have h3 : 0 ≤ L * gap (N₀ + j) := mul_nonneg hL0.le (abs_nonneg _)
    linarith
  have hΦ_nonneg : ∀ m, 0 ≤ Φ m := fun m ↦
    add_nonneg dist_nonneg (mul_nonneg hL0.le (abs_nonneg _))
  have hcross_fin : ∃ J₀ : ℕ, ∀ j ≥ J₀, ¬ (Φ (N₀ + j + 1) ≤ Φ (N₀ + j) - L * ε) := by
    by_contra hinf
    push Not at hinf
    have hchain : ∀ K : ℕ, ∃ j : ℕ, Φ (N₀ + j) ≤ Φ N₀ - K * (L * ε) := by
      intro K
      induction K with
      | zero => exact ⟨0, by simp⟩
      | succ K ih =>
        obtain ⟨j₁, hj₁⟩ := ih
        obtain ⟨j₂, hj₂_ge, hj₂_drop⟩ := hinf j₁
        have hmono : Φ (N₀ + j₂) ≤ Φ (N₀ + j₁) := by
          have hdiff : ∀ d : ℕ, Φ (N₀ + (j₁ + d)) ≤ Φ (N₀ + j₁) := by
            intro d
            induction d with
            | zero => simp
            | succ d ihd =>
              rw [show N₀ + (j₁ + (d + 1)) = N₀ + (j₁ + d) + 1 by omega]
              exact (hstep_all (j₁ + d)).1.trans ihd
          rw [show j₂ = j₁ + (j₂ - j₁) by omega]
          exact hdiff (j₂ - j₁)
        refine ⟨j₂ + 1, ?_⟩
        rw [Nat.cast_add, Nat.cast_one, show N₀ + (j₂ + 1) = N₀ + j₂ + 1 by omega]
        nlinarith [hj₂_drop, hmono, hj₁]
    obtain ⟨K, hK⟩ := exists_nat_gt (Φ N₀ / (L * ε))
    obtain ⟨j, hj⟩ := hchain K
    have hle_pos : 0 < L * ε := mul_pos hL0 hε
    have hK_mul : Φ N₀ < K * (L * ε) := (div_lt_iff₀ hle_pos).mp hK
    linarith [hΦ_nonneg (N₀ + j)]
  obtain ⟨J₀, hJ₀⟩ := hcross_fin
  have hno_cross : ∀ j ≥ J₀,
      (((traj (N₀ + j)).2 i₀).snd : ℝ) < ((traj (N₀ + j)).1.snd : ℝ) ∧
        (((traj (N₀ + j + 1)).2 i₀).snd : ℝ) < ((traj (N₀ + j + 1)).1.snd : ℝ) ∧
        (((traj (N₀ + j)).2 i₀).snd : ℝ) + s * τ (N₀ + j) ≤
          (((traj (N₀ + j + 1)).2 i₀).snd : ℝ) ∨
      ((traj (N₀ + j)).1.snd : ℝ) < (((traj (N₀ + j)).2 i₀).snd : ℝ) ∧
        ((traj (N₀ + j + 1)).1.snd : ℝ) < (((traj (N₀ + j + 1)).2 i₀).snd : ℝ) ∧
        (((traj (N₀ + j + 1)).2 i₀).snd : ℝ) ≤
          (((traj (N₀ + j)).2 i₀).snd : ℝ) - s * τ (N₀ + j) := by
    intro j hj
    have hg0 := hgap_lb j
    have hg1 := hgap_lb (j + 1)
    rw [← Nat.add_assoc] at hg1
    have h1 := (hstep_all j).2 (by linarith) (by linarith)
    rcases h1 with h | h | hdrop
    · exact Or.inl h
    · exact Or.inr h
    · exfalso
      apply hJ₀ j hj
      have hg := hgap_lb j
      nlinarith [hL0]
  have hne_J₀ : (((traj (N₀ + J₀)).2 i₀).snd : ℝ) ≠ ((traj (N₀ + J₀)).1.snd : ℝ) := by
    intro heq
    have hg := hgap_lb J₀
    simp only [gap, heq, sub_self, abs_zero] at hg
    linarith
  rcases lt_or_gt_of_ne hne_J₀ with hup0 | hdn0
  · have hup_all : ∀ u : ℕ,
        (((traj (N₀ + (J₀ + u))).2 i₀).snd : ℝ) < ((traj (N₀ + (J₀ + u))).1.snd : ℝ) ∧
        (((traj (N₀ + J₀)).2 i₀).snd : ℝ) + s * partialSum (shift^[N₀ + J₀] τ) u ≤
          (((traj (N₀ + (J₀ + u))).2 i₀).snd : ℝ) := by
      intro u
      induction u with
      | zero => simp [hup0]
      | succ u ihu =>
        rcases hno_cross (J₀ + u) (by omega) with hup | hdn
        · rw [show N₀ + (J₀ + (u + 1)) = N₀ + (J₀ + u) + 1 by omega]
          refine ⟨hup.2.1, ?_⟩
          rw [partialSum_succ, shift_iterate, show u + (N₀ + J₀) = N₀ + (J₀ + u) by omega]
          linarith [ihu.2, hup.2.2]
        · exfalso
          linarith [ihu.1, hdn.1]
    obtain ⟨u, hu⟩ := (hτ.isAgility.shift_iterate (N₀ + J₀)).exists_partialSum_ge (2 / s)
    have hmul : 2 ≤ s * partialSum (shift^[N₀ + J₀] τ) u := by
      have := mul_le_mul_of_nonneg_left hu hs0.le
      rwa [mul_div_cancel₀ _ hs0.ne'] at this
    linarith [(hup_all u).2, unitInterval.nonneg ((traj (N₀ + J₀)).2 i₀).snd,
      unitInterval.le_one ((traj (N₀ + (J₀ + u))).2 i₀).snd]
  · have hdn_all : ∀ u : ℕ,
        ((traj (N₀ + (J₀ + u))).1.snd : ℝ) < (((traj (N₀ + (J₀ + u))).2 i₀).snd : ℝ) ∧
        (((traj (N₀ + (J₀ + u))).2 i₀).snd : ℝ) ≤
          (((traj (N₀ + J₀)).2 i₀).snd : ℝ) - s * partialSum (shift^[N₀ + J₀] τ) u := by
      intro u
      induction u with
      | zero => simp [hdn0]
      | succ u ihu =>
        rcases hno_cross (J₀ + u) (by omega) with hup | hdn
        · exfalso
          linarith [ihu.1, hup.1]
        · rw [show N₀ + (J₀ + (u + 1)) = N₀ + (J₀ + u) + 1 by omega]
          refine ⟨hdn.2.1, ?_⟩
          rw [partialSum_succ, shift_iterate, show u + (N₀ + J₀) = N₀ + (J₀ + u) by omega]
          linarith [ihu.2, hdn.2.2]
    obtain ⟨u, hu⟩ := (hτ.isAgility.shift_iterate (N₀ + J₀)).exists_partialSum_ge (2 / s)
    have hmul : 2 ≤ s * partialSum (shift^[N₀ + J₀] τ) u := by
      have := mul_le_mul_of_nonneg_left hu hs0.le
      rwa [mul_div_cancel₀ _ hs0.ne'] at this
    linarith [(hdn_all u).2, unitInterval.le_one ((traj (N₀ + J₀)).2 i₀).snd,
      unitInterval.nonneg ((traj (N₀ + (J₀ + u))).2 i₀).snd]

/-- **Example 3 (upper bound, decreasing agility, `stdVal` supremum)**: for `1 < p < ∞` and any
strictly decreasing agility `τ`,
`\overline{\mathrm{Val}}_R(B \times_p I, k, \tau) \le \sup_{(r, c)} \Val(r, c)`. -/
theorem valRAt_withLpProd_le_iSup_stdVal {B : Type*} [MetricSpace B] [CompactSpace B]
    [Nonempty B] [TauCeti.IsGeodesicSpace B] (k : ℕ) [NeZero k] {p : ENNReal} [Fact (1 ≤ p)]
    (hp1 : 1 < p) (hp_top : p ≠ ⊤) {τ : ℕ → ℝ} (hτ : IsDecreasingAgility τ) :
    valRAt (WithLp p (B × unitInterval)) k τ ≤
      ⨆ x : B × (Fin k → B), stdVal x.1 x.2 := by
  have hbdd : BddAbove (Set.range fun x : B × (Fin k → B) ↦ stdVal x.1 x.2) :=
    ⟨Metric.diam (Set.univ : Set B), by
      rintro _ ⟨x, rfl⟩
      exact (stdVal_le_copDist x.1 x.2).trans (copDist_le_diam x.1 x.2)⟩
  refine (valRAt_withLpProd_le_iSup_infVal k hp1 hp_top hτ).trans ?_
  exact ciSup_le fun x ↦ (infVal_le_stdVal x.1 x.2 hτ.isAgility).trans (le_ciSup hbdd x)

/-- Real-exponent specialization of `valRAt_withLpProd_le_iSup_infVal` for `1 < p`. -/
theorem valRAt_cylinder_le_iSup_infVal {B : Type*} [MetricSpace B] [CompactSpace B] [Nonempty B]
    [TauCeti.IsGeodesicSpace B] (k : ℕ) [NeZero k] {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    (hp : 1 < p) {τ : ℕ → ℝ} (hτ : IsDecreasingAgility τ) :
    valRAt (WithLp (ENNReal.ofReal p) (B × unitInterval)) k τ ≤
      ⨆ x : B × (Fin k → B), infVal x.1 x.2 τ := by
  have hp1 : (1 : ENNReal) < ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (zero_lt_one.trans hp)).mpr hp
  exact valRAt_withLpProd_le_iSup_infVal k hp1 ENNReal.ofReal_ne_top hτ

/-- Real-exponent specialization of `valRAt_withLpProd_le_iSup_stdVal` for `1 < p`. -/
theorem valRAt_cylinder_le_iSup_stdVal {B : Type*} [MetricSpace B] [CompactSpace B] [Nonempty B]
    [TauCeti.IsGeodesicSpace B] (k : ℕ) [NeZero k] {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    (hp : 1 < p) {τ : ℕ → ℝ} (hτ : IsDecreasingAgility τ) :
    valRAt (WithLp (ENNReal.ofReal p) (B × unitInterval)) k τ ≤
      ⨆ x : B × (Fin k → B), stdVal x.1 x.2 := by
  have hp1 : (1 : ENNReal) < ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (zero_lt_one.trans hp)).mpr hp
  exact valRAt_withLpProd_le_iSup_stdVal k hp1 ENNReal.ofReal_ne_top hτ

/-- **Example 3 (`valC` upper bound, `stdVal` supremum)**: for `1 < p < ∞`,
`\underline{\mathrm{Val}}_C(B \times_p I, k) \le \sup_{(r, c)} \Val(r, c)`. -/
theorem valC_withLpProd_le_iSup_stdVal {B : Type*} [MetricSpace B] [CompactSpace B]
    [Nonempty B] [TauCeti.IsGeodesicSpace B] (k : ℕ) [NeZero k] {p : ENNReal} [Fact (1 ≤ p)]
    (hp1 : 1 < p) (hp_top : p ≠ ⊤) :
    valC (WithLp p (B × unitInterval)) k ≤
      ⨆ x : B × (Fin k → B), stdVal x.1 x.2 := by
  rw [valC_eq_sSup_decreasing]
  refine csSup_le ?_ ?_
  · refine ⟨valCAt (WithLp p (B × unitInterval)) k (harmonicAgility 1), harmonicAgility 1,
      isDecreasingAgility_harmonicAgility one_pos, rfl⟩
  · rintro _ ⟨τ, hτ, rfl⟩
    exact (valCAt_le_valRAt τ).trans (valRAt_withLpProd_le_iSup_stdVal k hp1 hp_top hτ)

/-- Real-exponent specialization of `valC_withLpProd_le_iSup_stdVal` for `1 < p`. -/
theorem valC_cylinder_le_iSup_stdVal {B : Type*} [MetricSpace B] [CompactSpace B] [Nonempty B]
    [TauCeti.IsGeodesicSpace B] (k : ℕ) [NeZero k] {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    (hp : 1 < p) :
    valC (WithLp (ENNReal.ofReal p) (B × unitInterval)) k ≤
      ⨆ x : B × (Fin k → B), stdVal x.1 x.2 := by
  have hp1 : (1 : ENNReal) < ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (zero_lt_one.trans hp)).mpr hp
  exact valC_withLpProd_le_iSup_stdVal k hp1 ENNReal.ofReal_ne_top

end CylinderUpperBound

section CylinderEquality

/-- **Example 3 (decreasing-agility upper bound in terms of `valR B k`)**: for `1 < p < ∞` and
any strictly decreasing agility `τ`, `\overline{\mathrm{Val}}_R(B \times_p I, k, \tau) \le
\overline{\mathrm{Val}}_R(B, k)`. -/
theorem valRAt_withLpProd_le_valR_of_decreasing {B : Type*} [MetricSpace B] [CompactSpace B]
    [Nonempty B] [TauCeti.IsGeodesicSpace B] (k : ℕ) [NeZero k] {p : ENNReal} [Fact (1 ≤ p)]
    (hp1 : 1 < p) (hp_top : p ≠ ⊤) {τ : ℕ → ℝ} (hτ : IsDecreasingAgility τ) :
    valRAt (WithLp p (B × unitInterval)) k τ ≤ valR B k :=
  (valRAt_withLpProd_le_iSup_stdVal k hp1 hp_top hτ).trans (valR_eq_iSup_stdVal (X := B)).symm.le

/-- Real-exponent specialization of `valRAt_withLpProd_le_valR_of_decreasing` for `1 < p`. -/
theorem valRAt_cylinder_le_valR {B : Type*} [MetricSpace B] [CompactSpace B] [Nonempty B]
    [TauCeti.IsGeodesicSpace B] (k : ℕ) [NeZero k] {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    (hp : 1 < p) {τ : ℕ → ℝ} (hτ : IsDecreasingAgility τ) :
    valRAt (WithLp (ENNReal.ofReal p) (B × unitInterval)) k τ ≤ valR B k := by
  have hp1 : (1 : ENNReal) < ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (zero_lt_one.trans hp)).mpr hp
  exact valRAt_withLpProd_le_valR_of_decreasing k hp1 ENNReal.ofReal_ne_top hτ

/-- **Example 3 (lower game value equality)**: for `1 < p < ∞` and any `k ≥ 1`,
`\underline{\mathrm{Val}}_C(B \times_p I, k) = \underline{\mathrm{Val}}_C(B, k)`. -/
theorem valC_withLpProd_eq {B : Type*} [MetricSpace B] [CompactSpace B] [Nonempty B]
    [TauCeti.IsGeodesicSpace B] (k : ℕ) [NeZero k] {p : ENNReal} [Fact (1 ≤ p)]
    (hp1 : 1 < p) (hp_top : p ≠ ⊤) :
    valC (WithLp p (B × unitInterval)) k = valC B k :=
  le_antisymm
    ((valC_withLpProd_le_iSup_stdVal k hp1 hp_top).trans (valC_eq_iSup_stdVal (X := B)).symm.le)
    (valC_le_valC_withLpProd k p)

/-- **Example 3 (upper game value equality)**: for `1 < p < ∞` and any `k ≥ 1`,
`\overline{\mathrm{Val}}_R(B \times_p I, k) = \overline{\mathrm{Val}}_R(B, k)`. -/
theorem valR_withLpProd_eq {B : Type*} [MetricSpace B] [CompactSpace B] [Nonempty B]
    [TauCeti.IsGeodesicSpace B] (k : ℕ) [NeZero k] {p : ENNReal} [Fact (1 ≤ p)]
    (hp1 : 1 < p) (hp_top : p ≠ ⊤) :
    valR (WithLp p (B × unitInterval)) k = valR B k := by
  let : CompactSpace (WithLp p (B × unitInterval)) := instCompactSpaceWithLpProd
  let : TauCeti.IsGeodesicSpace (WithLp p (B × unitInterval)) := instIsGeodesicSpaceWithLpProd
  let : Nonempty (WithLp p (B × unitInterval)) :=
    ⟨WithLp.toLp p (Classical.arbitrary B, 0)⟩
  calc
    valR (WithLp p (B × unitInterval)) k
        = valC (WithLp p (B × unitInterval)) k := (valC_eq_valR).symm
    _ = valC B k := valC_withLpProd_eq k hp1 hp_top
    _ = valR B k := valC_eq_valR

/-- Real-exponent specialization of `valC_withLpProd_eq` for `1 < p`. -/
theorem valC_cylinder_eq {B : Type*} [MetricSpace B] [CompactSpace B] [Nonempty B]
    [TauCeti.IsGeodesicSpace B] (k : ℕ) [NeZero k] (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)]
    (hp : 1 < p) :
    valC (WithLp (ENNReal.ofReal p) (B × unitInterval)) k = valC B k := by
  have hp1 : (1 : ENNReal) < ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (zero_lt_one.trans hp)).mpr hp
  exact valC_withLpProd_eq k hp1 ENNReal.ofReal_ne_top

/-- **Example 3 (real-exponent cylinder theorem)**: for any `1 < p` and `k ≥ 1`,
`\overline{\mathrm{Val}}_R(B \times_p I, k) = \overline{\mathrm{Val}}_R(B, k)`. -/
theorem valR_cylinder_eq {B : Type*} [MetricSpace B] [CompactSpace B] [Nonempty B]
    [TauCeti.IsGeodesicSpace B] (k : ℕ) [NeZero k] (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)]
    (hp : 1 < p) :
    valR (WithLp (ENNReal.ofReal p) (B × unitInterval)) k = valR B k := by
  have hp1 : (1 : ENNReal) < ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (zero_lt_one.trans hp)).mpr hp
  exact valR_withLpProd_eq k hp1 ENNReal.ofReal_ne_top

/-- Cops win on the `ℓ_p` cylinder (`1 < p < ∞`) if and only if they win on `B`. -/
theorem copsWin_withLpProd_iff {B : Type*} [MetricSpace B] [CompactSpace B] [Nonempty B]
    [TauCeti.IsGeodesicSpace B] (k : ℕ) [NeZero k] {p : ENNReal} [Fact (1 ≤ p)]
    (hp1 : 1 < p) (hp_top : p ≠ ⊤) :
    CopsWin (WithLp p (B × unitInterval)) k ↔ CopsWin B k := by
  rw [copsWin_def, copsWin_def, valC_withLpProd_eq k hp1 hp_top]

/-- Real-exponent specialization of `copsWin_withLpProd_iff` for `1 < p`. -/
theorem copsWin_cylinder_iff {B : Type*} [MetricSpace B] [CompactSpace B] [Nonempty B]
    [TauCeti.IsGeodesicSpace B] (k : ℕ) [NeZero k] (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)]
    (hp : 1 < p) :
    CopsWin (WithLp (ENNReal.ofReal p) (B × unitInterval)) k ↔ CopsWin B k := by
  rw [copsWin_def, copsWin_def, valC_cylinder_eq k p hp]

/-- The robber wins on the `ℓ_p` cylinder (`1 < p < ∞`) if and only if they win on `B`. -/
theorem robberWins_withLpProd_iff {B : Type*} [MetricSpace B] [CompactSpace B] [Nonempty B]
    [TauCeti.IsGeodesicSpace B] (k : ℕ) [NeZero k] {p : ENNReal} [Fact (1 ≤ p)]
    (hp1 : 1 < p) (hp_top : p ≠ ⊤) :
    RobberWins (WithLp p (B × unitInterval)) k ↔ RobberWins B k := by
  rw [robberWins_def, robberWins_def, valR_withLpProd_eq k hp1 hp_top]

/-- Real-exponent specialization of `robberWins_withLpProd_iff` for `1 < p`. -/
theorem robberWins_cylinder_iff {B : Type*} [MetricSpace B] [CompactSpace B] [Nonempty B]
    [TauCeti.IsGeodesicSpace B] (k : ℕ) [NeZero k] (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)]
    (hp : 1 < p) :
    RobberWins (WithLp (ENNReal.ofReal p) (B × unitInterval)) k ↔ RobberWins B k := by
  rw [robberWins_def, robberWins_def, valR_cylinder_eq k p hp]

/-- The cop number of the `ℓ_p` cylinder (`1 < p < ∞`) equals the cop number of `B`. -/
theorem copNumber_withLpProd {B : Type*} [MetricSpace B] [CompactSpace B] [Nonempty B]
    [TauCeti.IsGeodesicSpace B] {p : ENNReal} [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ⊤) :
    copNumber (WithLp p (B × unitInterval)) = copNumber B := by
  rw [copNumber_def, copNumber_def]
  refine le_antisymm ?_ ?_
  · refine le_iInf fun k ↦ le_iInf fun hk ↦ le_iInf fun hwin ↦ ?_
    have hwin' : CopsWin (WithLp p (B × unitInterval)) k :=
      (copsWin_withLpProd_iff k hp1 hp_top).2 hwin
    exact iInf_le_of_le k (iInf_le_of_le hk (iInf_le_of_le hwin' le_rfl))
  · refine le_iInf fun k ↦ le_iInf fun hk ↦ le_iInf fun hwin ↦ ?_
    have hwin' : CopsWin B k := (copsWin_withLpProd_iff k hp1 hp_top).1 hwin
    exact iInf_le_of_le k (iInf_le_of_le hk (iInf_le_of_le hwin' le_rfl))

/-- Real-exponent specialization of `copNumber_withLpProd` for `1 < p`. -/
theorem copNumber_cylinder {B : Type*} [MetricSpace B] [CompactSpace B] [Nonempty B]
    [TauCeti.IsGeodesicSpace B] (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p) :
    copNumber (WithLp (ENNReal.ofReal p) (B × unitInterval)) = copNumber B := by
  have hp1 : (1 : ENNReal) < ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (zero_lt_one.trans hp)).mpr hp
  exact copNumber_withLpProd hp1 ENNReal.ofReal_ne_top

end CylinderEquality

end Papers.arxiv_2112_03018

end
