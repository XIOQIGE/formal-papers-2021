module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: JOZEF BOBOK, JERNEJ ČINČ, PIOTR OPROCHA,
   SERGE TROUBETZKOY, "S-limit shadowing is generic for continuous Lebesgue measure-preserving
   circle maps", arXiv:2104.03999, https://arxiv.org/abs/2104.03999, DOI:
   https://doi.org/10.1017/etds.2021.112. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_03999.PerturbationLifts

/-!
# Section 3.3 Coarse $\mathbb{Q}_\pi$ Subdivisions and $\beta$-Perturbations (`arXiv:2104.03999`)

Coarse $\mathbb{Q}_\pi$ subdivisions capturing `nonDiffSet G` and prior partition cutpoints,
together with the Stage-1 odd full-lap $\beta$-perturbation (`Eq. e:7`) producing the intermediate
map `σ`, refined $\mathbb{Q}_\pi$ subdivision `q`, and glued lift `Sigma`, proved under standard
Lean axioms.

## Main declarations

- `Papers.«arxiv-2104.03999».exists_coarse_qPi_subdivision`: coarse `qPiSet` subdivision of
  `[p₀, p₀ + 1]` capturing `nonDiffSet G` and optional cutpoints.
- `Papers.«arxiv-2104.03999».exists_beta_perturbation_of_isNicePALift`: Stage-1 $\beta$-perturbation
  constructing `σ`, refined $\mathbb{Q}_\pi$ nodes `q`, subcell orientation/image bounds, and
  conditional `IsCircleLMPLift` transfer.

## Source correspondence

- `main.tex`:
  - Section 3.3 (`\label{sec:PartitionsSpecialPerturbations}`, `\label{e:7}`, `\label{e:9}`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2104_03999

open Dynamics Filter MeasureTheory Set
open scoped Topology

section CoarseSubdivision

private lemma exists_coarse_qPi_subdivision_aux {G : ℝ → ℝ} (hG_nice : IsNicePALift G)
    {p₀ ε ρ : ℝ} (hp₀ : p₀ ∈ qPiSet) (hε : 0 < ε) (hρ : 0 < ρ)
    (extra : Finset ℝ) (hextra : ∀ x ∈ extra, x ∈ qPiSet) :
    ∃ (K : ℕ) (p : Fin (K + 1) → ℝ) (M_slope : Fin K → ℝ),
      3 ≤ K ∧ Order.IsStrictIntervalSubdivision p p₀ (p₀ + 1) ∧
      (∀ i : Fin (K + 1), p i ∈ qPiSet) ∧
      (∀ x ∈ extra, x ∈ Set.Icc p₀ (p₀ + 1) → x ∈ Set.range p) ∧
      (∀ r : Fin K, p r.succ - p r.castSucc < ε) ∧
      (∀ r : Fin K, M_slope r ≠ 0 ∧
        ∀ x ∈ Set.Icc (p r.castSucc) (p r.succ),
          G x = G (p r.castSucc) + M_slope r * (x - p r.castSucc)) ∧
      (∀ r : Fin K, |G (p r.succ) - G (p r.castSucc)| < min (ρ / 2) (1 / 16)) := by
  classical
  obtain ⟨hG_pa, hG_nd, _⟩ := isNicePALift_iff.mp hG_nice
  have hGcont := (isPiecewiseAffineLift_iff.mp hG_pa).1
  have hη : 0 < min (ρ / 2) (1 / 16 : ℝ) := lt_min (half_pos hρ) (by norm_num)
  obtain ⟨δ_G, hδG_pos, hδG⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hGcont.continuousOn)
    (min (ρ / 2) (1 / 16)) hη
  let target : ℝ := min δ_G ε
  have htgt_pos : 0 < target := lt_min hδG_pos hε
  let N_grid : ℕ := max 3 (Nat.ceil (1 / target) + 1)
  have hN3 : 3 ≤ N_grid := le_max_left 3 _
  have hN_inv : 1 / (N_grid : ℝ) < target := by
    have h1 : 1 / target < (N_grid : ℝ) := by
      have hc : 1 / target ≤ Nat.ceil (1 / target) := Nat.le_ceil _
      have hcast : ((Nat.ceil (1 / target) + 1 : ℕ) : ℝ) ≤ (N_grid : ℝ) := by
        exact_mod_cast le_max_right 3 (Nat.ceil (1 / target) + 1)
      push_cast at hcast
      linarith
    exact (div_lt_iff₀ (by positivity : (0 : ℝ) < N_grid)).mpr
      ((div_lt_iff₀ htgt_pos).mp h1 |>.trans_le (by rw [mul_comm]))
  obtain ⟨S_nd, hSnd_sub, hSnd_cov⟩ := nonDiffFinsetInIcc hG_pa p₀
  let gridQ : Fin (N_grid + 1) → ℚ := fun j ↦ (j.val : ℚ) / (N_grid : ℚ)
  let gridPts : Finset ℝ := Finset.univ.image fun j : Fin (N_grid + 1) ↦ p₀ + (gridQ j : ℝ)
  let raw : Finset ℝ := extra ∪ S_nd ∪ gridPts
  let Q_fin : Finset ℝ := raw.filter fun x ↦ p₀ ≤ x ∧ x ≤ p₀ + 1
  have hp₀_grid : p₀ ∈ gridPts := Finset.mem_image.mpr
    ⟨0, Finset.mem_univ _, by simp [gridQ]⟩
  have hp₁_grid : p₀ + 1 ∈ gridPts := Finset.mem_image.mpr
    ⟨Fin.last N_grid, Finset.mem_univ _, by
      have hNne : (N_grid : ℚ) ≠ 0 := by exact_mod_cast (by omega : N_grid ≠ 0)
      dsimp only [gridQ]
      simp only [Fin.val_last, div_self hNne, Rat.cast_one]⟩
  have hgrid_sub_Q : gridPts ⊆ Q_fin := fun x hx ↦ by
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
    refine Finset.mem_filter.mpr ⟨Finset.mem_union_right _ hx, ?_, ?_⟩
    · have : (0 : ℝ) ≤ (gridQ j : ℝ) := by dsimp only [gridQ]; positivity
      linarith
    · have hle : gridQ j ≤ 1 := by
        dsimp only [gridQ]
        rw [div_le_one (by exact_mod_cast (by omega : 0 < N_grid) : (0 : ℚ) < N_grid)]
        exact_mod_cast (Nat.lt_succ_iff.mp j.isLt)
      have hle' : (gridQ j : ℝ) ≤ 1 := by exact_mod_cast hle
      linarith
  have hcard_ge : 4 ≤ Q_fin.card := by
    have hinj : Function.Injective (fun j : Fin (N_grid + 1) ↦ p₀ + (gridQ j : ℝ)) := by
      intro i j hij
      have h2 : gridQ i = gridQ j := Rat.cast_injective (add_left_cancel hij)
      have hNne : (N_grid : ℚ) ≠ 0 := by exact_mod_cast (by omega : N_grid ≠ 0)
      have h3 : (i.val : ℚ) = (j.val : ℚ) := by
        dsimp only [gridQ] at h2
        rwa [div_eq_div_iff hNne hNne, mul_eq_mul_right_iff, or_iff_left hNne] at h2
      exact Fin.ext (by exact_mod_cast h3)
    have hgc : gridPts.card = N_grid + 1 :=
      (Finset.card_image_of_injective Finset.univ hinj).trans (Finset.card_fin (N_grid + 1))
    linarith [Finset.card_le_card hgrid_sub_Q]
  let K : ℕ := Q_fin.card - 1
  have hK3 : 3 ≤ K := by omega
  have hQcard : Q_fin.card = K + 1 := by omega
  let p : Fin (K + 1) → ℝ := Q_fin.orderEmbOfFin hQcard
  have hQ_bounds : ∀ x ∈ Q_fin, p₀ ≤ x ∧ x ≤ p₀ + 1 := fun x hx ↦
    (Finset.mem_filter.mp hx).2
  have hp₀Q : p₀ ∈ Q_fin := hgrid_sub_Q hp₀_grid
  have hp₁Q : p₀ + 1 ∈ Q_fin := hgrid_sub_Q hp₁_grid
  have hp0 : p 0 = p₀ := by
    have hz : p ⟨0, by omega⟩ = Q_fin.min' ⟨p₀, hp₀Q⟩ := Finset.orderEmbOfFin_zero hQcard (by omega)
    exact hz.trans (le_antisymm (Q_fin.min'_le p₀ hp₀Q)
      (Q_fin.le_min' ⟨p₀, hp₀Q⟩ p₀ fun q hq ↦ (hQ_bounds q hq).1))
  have hp_last : p (Fin.last K) = p₀ + 1 := by
    have hl : p ⟨(K + 1) - 1, by omega⟩ = Q_fin.max' ⟨p₀ + 1, hp₁Q⟩ :=
      Finset.orderEmbOfFin_last hQcard (by omega)
    exact hl.trans (le_antisymm
      (Q_fin.max'_le ⟨p₀ + 1, hp₁Q⟩ (p₀ + 1) fun q hq ↦ (hQ_bounds q hq).2)
      (Q_fin.le_max' (p₀ + 1) hp₁Q))
  have hp_sub : Order.IsStrictIntervalSubdivision p p₀ (p₀ + 1) :=
    Order.isStrictIntervalSubdivision_iff.mpr
      ⟨(Q_fin.orderEmbOfFin hQcard).strictMono, hp0, hp_last⟩
  have hp_range : Set.range p = (↑Q_fin : Set ℝ) := Finset.range_orderEmbOfFin Q_fin hQcard
  have hp_qPi : ∀ i : Fin (K + 1), p i ∈ qPiSet := fun i ↦ by
    have hmem : p i ∈ Q_fin := Finset.mem_coe.mp (hp_range ▸ Set.mem_range_self i)
    have hraw := (Finset.mem_filter.mp hmem).1
    rcases Finset.mem_union.mp hraw with h1 | h3
    · rcases Finset.mem_union.mp h1 with hex | hnd
      · exact hextra _ hex
      · exact hG_nd (hSnd_sub (Finset.mem_coe.mpr hnd))
    · obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h3
      rw [← hj]
      exact add_rat_mem_qPiSet hp₀ (gridQ j)
  have hp_cov : ∀ x ∈ extra, x ∈ Set.Icc p₀ (p₀ + 1) → x ∈ Set.range p := fun x hx hIcc ↦ by
    rw [hp_range]
    exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
      ⟨Finset.mem_union_left _ (Finset.mem_union_left _ hx), hIcc.1, hIcc.2⟩)
  have hp_not_in : ∀ r : Fin K, ∀ x ∈ Q_fin, x ∉ Set.Ioo (p r.castSucc) (p r.succ) :=
    fun r x hxQ hxIoo ↦ by
      obtain ⟨j, hj⟩ := hp_range.symm.subset (Finset.mem_coe.mpr hxQ)
      have h1 := hp_sub.strictMono.lt_iff_lt.mp (hj ▸ hxIoo.1)
      have h2 := hp_sub.strictMono.lt_iff_lt.mp (hj ▸ hxIoo.2)
      simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at h1 h2
      omega
  have hp_step : ∀ r : Fin K, p r.succ - p r.castSucc ≤ 1 / (N_grid : ℝ) := fun r ↦ by
    by_contra! hgt
    let u : ℝ := p r.castSucc - p₀
    have hu0 : 0 ≤ u := sub_nonneg.mpr (hp_sub.isIntervalSubdivision.mem_Icc r.castSucc).1
    have hu1 : p r.succ ≤ p₀ + 1 := (hp_sub.isIntervalSubdivision.mem_Icc r.succ).2
    have hu_lt : u * (N_grid : ℝ) < (N_grid : ℝ) := by
      have h1 : u < 1 := by
        dsimp only [u]; linarith [hp_sub.apply_castSucc_lt_succ r, hu1]
      exact (mul_lt_iff_lt_one_left (by positivity : (0 : ℝ) < N_grid)).mpr h1
    let k₀ : ℕ := Nat.floor (u * (N_grid : ℝ))
    have hk₀_le : (k₀ : ℝ) ≤ u * (N_grid : ℝ) := Nat.floor_le (by positivity)
    have hlt_k₀ : u * (N_grid : ℝ) < (k₀ : ℝ) + 1 := Nat.lt_floor_add_one _
    have hk₀_lt : k₀ + 1 ≤ N_grid := by
      have : (k₀ : ℝ) < (N_grid : ℝ) := hk₀_le.trans_lt hu_lt
      exact_mod_cast (by exact_mod_cast this : k₀ < N_grid)
    let j : Fin (N_grid + 1) := ⟨k₀ + 1, by omega⟩
    let w : ℝ := p₀ + (gridQ j : ℝ)
    have hwQ : w ∈ Q_fin := hgrid_sub_Q (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)
    have hw_eq : w = p₀ + ((k₀ : ℝ) + 1) / (N_grid : ℝ) := by
      dsimp only [w, gridQ, j]; push_cast; rfl
    have hw_gt : p r.castSucc < w := by
      rw [hw_eq]
      have hNpos : (0 : ℝ) < N_grid := by positivity
      have hlt' : u < ((k₀ : ℝ) + 1) / (N_grid : ℝ) := (lt_div_iff₀ hNpos).mpr hlt_k₀
      dsimp only [u] at hlt'; linarith
    have hw_lt : w < p r.succ := by
      rw [hw_eq]
      have hNpos : (0 : ℝ) < N_grid := by positivity
      have hle' : (k₀ : ℝ) / (N_grid : ℝ) ≤ u := (div_le_iff₀ hNpos).mpr hk₀_le
      dsimp only [u] at hle'
      have hsplit : ((k₀ : ℝ) + 1) / (N_grid : ℝ) =
          (k₀ : ℝ) / (N_grid : ℝ) + 1 / (N_grid : ℝ) := by ring
      linarith
    exact hp_not_in r w hwQ ⟨hw_gt, hw_lt⟩
  have hp_lt_eps : ∀ r : Fin K, p r.succ - p r.castSucc < ε := fun r ↦
    (hp_step r).trans_lt (hN_inv.trans_le (min_le_right _ _))
  have hp_lt_dG : ∀ r : Fin K, p r.succ - p r.castSucc < δ_G := fun r ↦
    (hp_step r).trans_lt (hN_inv.trans_le (min_le_left _ _))
  have hdisj_nd : ∀ r : Fin K, Disjoint (nonDiffSet G) (Set.Ioo (p r.castSucc) (p r.succ)) :=
    fun r ↦ Set.disjoint_left.mpr fun x hxnd hxIoo ↦ by
      have hxIcc : x ∈ Set.Icc p₀ (p₀ + 1) :=
        ⟨(hp_sub.isIntervalSubdivision.mem_Icc r.castSucc).1.trans hxIoo.1.le,
         hxIoo.2.le.trans (hp_sub.isIntervalSubdivision.mem_Icc r.succ).2⟩
      have hxS : x ∈ S_nd := Finset.mem_coe.mp (hSnd_cov ⟨hxnd, hxIcc⟩)
      have hxQ : x ∈ Q_fin := Finset.mem_filter.mpr
        ⟨Finset.mem_union_left _ (Finset.mem_union_right _ hxS), hxIcc.1, hxIcc.2⟩
      exact hp_not_in r x hxQ hxIoo
  have haff_ex := fun r : Fin K ↦
    affine_on_Icc_of_isPiecewiseAffineLift_disjoint hG_pa (hp_sub.apply_castSucc_lt_succ r)
      (hdisj_nd r)
  refine ⟨K, p, fun r ↦ (haff_ex r).choose, hK3, hp_sub, hp_qPi, hp_cov, hp_lt_eps,
    fun r ↦ (haff_ex r).choose_spec, fun r ↦ ?_⟩
  have hd_lt : dist (p r.succ) (p r.castSucc) < δ_G := by
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr (hp_sub.apply_castSucc_lt_succ r))]
    exact hp_lt_dG r
  simpa only [Real.dist_eq] using hδG (p r.succ) (hp_sub.isIntervalSubdivision.mem_Icc r.succ)
    (p r.castSucc) (hp_sub.isIntervalSubdivision.mem_Icc r.castSucc) hd_lt

/-- Public coarse `qPiSet` subdivision builder for a lift `G` satisfying `IsNicePALift G`. -/
theorem exists_coarse_qPi_subdivision {G : ℝ → ℝ} (hG_nice : IsNicePALift G)
    {p₀ ε ρ : ℝ} (hp₀ : p₀ ∈ qPiSet) (hε : 0 < ε) (hρ : 0 < ρ)
    (extra : Finset ℝ) (hextra : ∀ x ∈ extra, x ∈ qPiSet) :
    ∃ (K : ℕ) (p : Fin (K + 1) → ℝ) (M_slope : Fin K → ℝ),
      3 ≤ K ∧ Order.IsStrictIntervalSubdivision p p₀ (p₀ + 1) ∧
      (∀ i : Fin (K + 1), p i ∈ qPiSet) ∧
      (∀ x ∈ extra, x ∈ Set.Icc p₀ (p₀ + 1) → x ∈ Set.range p) ∧
      (∀ r : Fin K, p r.succ - p r.castSucc < ε) ∧
      (∀ r : Fin K, M_slope r ≠ 0 ∧
        ∀ x ∈ Set.Icc (p r.castSucc) (p r.succ),
          G x = G (p r.castSucc) + M_slope r * (x - p r.castSucc)) ∧
      (∀ r : Fin K, |G (p r.succ) - G (p r.castSucc)| < min (ρ / 2) (1 / 16)) :=
  exists_coarse_qPi_subdivision_aux hG_nice hp₀ hε hρ extra hextra

end CoarseSubdivision

section BetaStageHelpers

private lemma orient_eq_affine_cell {G : ℝ → ℝ} {a b M : ℝ} (hab : a < b) (hM : M ≠ 0)
    (haff : ∀ x ∈ Set.Icc a b, G x = G a + M * (x - a)) :
    ∀ x ∈ Set.Icc a b,
      G x = orientAffineMap (decide (G a < G b)) a b (min (G a) (G b)) (max (G a) (G b)) x := by
  have hGb : G b = G a + M * (b - a) := haff b ⟨hab.le, le_rfl⟩
  have hne : G a ≠ G b := fun h ↦ by
    have : M * (b - a) = 0 := by linarith
    rcases mul_eq_zero.mp this with hm | hba
    · exact hM hm
    · exact (sub_pos.mpr hab).ne' hba
  intro x hx
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · simp only [decide_eq_true hlt, orientAffineMap_true, posAffineMap_def,
      min_eq_left hlt.le, max_eq_right hlt.le]
    rw [haff x hx, hGb]
    have : (G a + M * (b - a) - G a) / (b - a) = M := by
      rw [add_sub_cancel_left, mul_div_cancel_right₀ _ (sub_ne_zero.mpr hab.ne')]
    rw [this]
  · simp only [decide_eq_false (not_lt.mpr hgt.le), orientAffineMap_false, negAffineMap_def,
      min_eq_right hgt.le, max_eq_left hgt.le]
    rw [haff x hx, hGb]
    have : (G a - (G a + M * (b - a))) / (b - a) = -M := by
      have h1 : G a - (G a + M * (b - a)) = (-M) * (b - a) := by ring
      rw [h1, mul_div_cancel_right₀ _ (sub_ne_zero.mpr hab.ne')]
    rw [this]
    ring

private lemma posAffine_beta_compose_eq (pos_r : Bool) (c d q₀ q₁ p₀ p₁ : ℝ)
    (n : ℕ) (l : Fin (2 * n + 1))
    (hq₀ : q₀ = posAffineMap 0 1 p₀ p₁ ((l.val : ℝ) / ((2 * n + 1 : ℕ) : ℝ)))
    (hq₁ : q₁ = posAffineMap 0 1 p₀ p₁ (((l.val + 1 : ℕ) : ℝ) / ((2 * n + 1 : ℕ) : ℝ)))
    (hp₀₁ : p₀ < p₁) (hq₀₁ : q₀ < q₁)
    (x_std : Fin (2 * n + 2) → ℝ)
    (hx_std : x_std = fun j : Fin (2 * n + 2) ↦ (j.val : ℝ) / ((2 * n + 1 : ℕ) : ℝ))
    {x : ℝ} (hx : x ∈ Set.Icc q₀ q₁) :
    orientAffineMap pos_r 0 1 c d
        (betaLapsReal n x_std (posAffineMap p₀ p₁ 0 1 x)) =
      orientAffineMap (xor pos_r (decide (l.val % 2 = 1))) q₀ q₁ c d x := by
  have hBpos : (0 : ℝ) < ((2 * n + 1 : ℕ) : ℝ) := by positivity
  have hx_std_sub : Order.IsStrictIntervalSubdivision x_std 0 1 := by
    rw [Order.isStrictIntervalSubdivision_iff]
    refine ⟨?_, ?_, ?_⟩
    · rw [hx_std]
      intro i j hij
      exact div_lt_div_of_pos_right (by exact_mod_cast hij) hBpos
    · simp [hx_std]
    · rw [hx_std]
      simp only [Fin.val_last]
      exact div_self hBpos.ne'
  let u : ℝ := posAffineMap q₀ q₁ 0 1 x
  have hu01 : u ∈ Set.Icc (0 : ℝ) 1 := by
    dsimp only [u]
    rw [posAffineMap_def, zero_add, sub_zero]
    have hpos : 0 < q₁ - q₀ := sub_pos.mpr hq₀₁
    refine ⟨mul_nonneg (div_nonneg zero_le_one hpos.le) (sub_nonneg.mpr hx.1), ?_⟩
    rw [div_mul_eq_mul_div, one_mul, div_le_one hpos]
    exact sub_le_sub_right hx.2 q₀
  have hpos_p : posAffineMap p₀ p₁ 0 1 x = ((l.val : ℝ) + u) / ((2 * n + 1 : ℕ) : ℝ) := by
    have hp_ne : p₁ - p₀ ≠ 0 := (sub_pos.mpr hp₀₁).ne'
    have hq_sub : q₁ - q₀ = (p₁ - p₀) / ((2 * n + 1 : ℕ) : ℝ) := by
      rw [hq₁, hq₀]
      simp only [posAffineMap_def, sub_zero, div_one]
      push_cast; field_simp; ring
    dsimp only [u]
    simp only [posAffineMap_def, zero_add, sub_zero]
    rw [hq_sub, hq₀]
    simp only [posAffineMap_def, sub_zero, div_one]
    field_simp
    ring
  have hmem_l : posAffineMap p₀ p₁ 0 1 x ∈ Set.Icc (x_std l.castSucc) (x_std l.succ) := by
    rw [hpos_p, hx_std]
    simp only [Fin.val_castSucc, Fin.val_succ]
    refine ⟨div_le_div_of_nonneg_right (by linarith [hu01.1]) hBpos.le,
      div_le_div_of_nonneg_right (by push_cast; linarith [hu01.2]) hBpos.le⟩
  have hbeta := betaLapsReal_piece_eq_secantAffineMap hx_std_sub l hmem_l
  rw [TauCeti.secantAffineMap_apply, smul_eq_mul, hx_std] at hbeta
  simp only [Fin.val_castSucc, Fin.val_succ] at hbeta
  have hdx : (((l.val + 1 : ℕ) : ℝ) / ((2 * n + 1 : ℕ) : ℝ) -
      (l.val : ℝ) / ((2 * n + 1 : ℕ) : ℝ)) = 1 / ((2 * n + 1 : ℕ) : ℝ) := by
    push_cast; ring
  have hdiff_x : posAffineMap p₀ p₁ 0 1 x - (l.val : ℝ) / ((2 * n + 1 : ℕ) : ℝ) =
      u / ((2 * n + 1 : ℕ) : ℝ) := by
    rw [hpos_p]; ring
  rw [hdx, hdiff_x] at hbeta
  have hdiv : (1 / ((2 * n + 1 : ℕ) : ℝ))⁻¹ * (u / ((2 * n + 1 : ℕ) : ℝ)) *
      (betaNodeVals n l.succ - betaNodeVals n l.castSucc) =
      (betaNodeVals n l.succ - betaNodeVals n l.castSucc) * u := by
    field_simp
  rw [hdiv] at hbeta
  conv_lhs => rw [hx_std]
  rw [hbeta, ← orientAffineMap_zero_one_comp_posAffineMap _ q₀ q₁ c d x]
  change orientAffineMap pos_r 0 1 c d
      (betaNodeVals n l.castSucc + (betaNodeVals n l.succ - betaNodeVals n l.castSucc) * u) =
    orientAffineMap (xor pos_r (decide (l.val % 2 = 1))) 0 1 c d u
  rcases Nat.mod_two_eq_zero_or_one l.val with hl | hl
  · have hl1 : (l.val + 1) % 2 = 1 := by omega
    rw [betaNodeVals_of_even hl, betaNodeVals_of_odd (by simpa using hl1)]
    have hxor : xor pos_r (decide (l.val % 2 = 1)) = pos_r := by simp [hl]
    rw [hxor]
    simp only [sub_zero, one_mul, zero_add]
  · have hl1 : (l.val + 1) % 2 = 0 := by omega
    rw [betaNodeVals_of_odd hl, betaNodeVals_of_even (by simpa using hl1)]
    have hxor : xor pos_r (decide (l.val % 2 = 1)) = !pos_r := by cases pos_r <;> simp [hl]
    rw [hxor]
    cases pos_r <;> simp only [Bool.not_false, Bool.not_true, orientAffineMap_false,
      orientAffineMap_true, negAffineMap_def, posAffineMap_def] <;> ring

private lemma orientAffineMap_zero_one_endpoints {a b : ℝ} (hab : a ≠ b) :
    orientAffineMap (decide (a < b)) 0 1 (min a b) (max a b) 0 = a ∧
      orientAffineMap (decide (a < b)) 0 1 (min a b) (max a b) 1 = b := by
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · simp only [decide_eq_true hlt, orientAffineMap_true, posAffineMap_left,
      posAffineMap_right zero_ne_one, min_eq_left hlt.le, max_eq_right hlt.le, and_self]
  · simp only [decide_eq_false (not_lt.mpr hgt.le), orientAffineMap_false, negAffineMap_left,
      negAffineMap_right zero_ne_one, min_eq_right hgt.le, max_eq_left hgt.le, and_self]

/-- **Section 3.3 Stage-1 $\beta$-Perturbation (`g ↦ σ`, `Eq. e:7`)**: constructs the refined
$\mathbb{Q}_\pi$ subdivision `q`, odd-lap piecewise-affine perturbation `σ` with lift `Sigma`,
cell target intervals `[c_j j, d_j j]`, orientation flags `s_j j`, minimum span `L_min`, mesh
bound `goal_mesh ≤ min ε (min (1 / 4) (L_min / 5))`, conditional `IsCircleLMPLift` transfer,
and cutpoint refinement for any prior `P_opt` in `qPiSet`. -/
theorem exists_beta_perturbation_of_isNicePALift {g : CircleMap} {G : ℝ → ℝ}
    (hG_lift : IsCircleMapLift G g) (hG_nice : IsNicePALift G)
    {ε ρ : ℝ} (hε : 0 < ε) (hρ : 0 < ρ)
    (P_opt : Option MarkedCirclePartition)
    (hP_opt : ∀ P₀, P_opt = some P₀ → MarkedPartitionInQPi P₀) :
    ∃ (M : ℕ) (p₀ : ℝ) (d : ℤ) (q : Fin (M + 1) → ℝ)
      (c_j d_j : Fin M → ℝ) (s_j : Fin M → Bool)
      (Sigma : ℝ → ℝ) (σ : CircleMap) (L_min goal_mesh : ℝ),
      3 ≤ M ∧
      p₀ ∈ qPiSet ∧
      Order.IsStrictIntervalSubdivision q p₀ (p₀ + 1) ∧
      (∀ idx : Fin (M + 1), q idx ∈ qPiSet) ∧
      0 < L_min ∧
      0 < goal_mesh ∧
      goal_mesh ≤ ε ∧
      goal_mesh ≤ 1 / 4 ∧
      goal_mesh ≤ L_min / 5 ∧
      (∀ j : Fin M, q j.succ - q j.castSucc < goal_mesh) ∧
      (∀ j : Fin M, c_j j < d_j j) ∧
      (∀ j : Fin M, L_min ≤ d_j j - c_j j) ∧
      (∀ j : Fin M, d_j j - c_j j < min (ρ / 2) (1 / 16)) ∧
      (∀ j : Fin M, (∃ qc : ℚ, c_j j = (qc : ℝ)) ∧ (∃ qd : ℚ, d_j j = (qd : ℝ))) ∧
      (∀ j : Fin M, ∀ x ∈ Set.Icc (q j.castSucc) (q j.succ),
        G x ∈ Set.Icc (c_j j) (d_j j)) ∧
      Continuous Sigma ∧
      (∀ x : ℝ, Sigma (x + 1) = Sigma x + (d : ℝ)) ∧
      IsCircleMapLift Sigma σ ∧
      (∀ j : Fin M, ∀ x ∈ Set.Icc (q j.castSucc) (q j.succ),
        Sigma x = orientAffineMap (s_j j) (q j.castSucc) (q j.succ) (c_j j) (d_j j) x) ∧
      (MeasurePreserving g volume volume → IsCircleLMPLift Sigma) ∧
      (∀ P₀, P_opt = some P₀ → ∀ x ∈ P₀.cutpoints,
        ∃ j : Fin M, (q j.castSucc : UnitAddCircle) = x) := by
  classical
  let p₀ : ℝ := P_opt.elim (Real.pi - 3) (fun P₀ ↦ P₀.q 0)
  have hp₀_qPi : p₀ ∈ qPiSet := by
    cases hopt : P_opt with
    | none =>
      have hp0_eq : p₀ = ((-3 : ℚ) : ℝ) + Real.pi := by dsimp [p₀]; rw [hopt]; norm_num; ring
      rw [hp0_eq]
      exact rat_add_pi_mem_qPiSet (-3)
    | some P₀ =>
      have hP₀ := markedPartitionInQPi_iff.mp (hP_opt P₀ hopt)
      simpa [p₀, hopt] using hP₀.1 0
  let extra : Finset ℝ := P_opt.elim ∅ fun P₀ ↦
    (Finset.univ.image P₀.q) ∪ (Finset.univ.image P₀.a) ∪
      (Finset.univ.image P₀.b) ∪ (Finset.univ.image P₀.c) ∪ (Finset.univ.image P₀.d)
  have hextra_qPi : ∀ x ∈ extra, x ∈ qPiSet := fun x hx ↦ by
    cases hopt : P_opt with
    | none => simp [extra, hopt] at hx
    | some P₀ =>
      simp only [extra, hopt, Option.elim_some, Finset.mem_union, Finset.mem_image,
        Finset.mem_univ, true_and] at hx
      have hP₀ := markedPartitionInQPi_iff.mp (hP_opt P₀ hopt)
      rcases hx with ((((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩) | ⟨i, rfl⟩) | ⟨i, rfl⟩)
      · exact hP₀.1 i
      · exact (hP₀.2 i).1
      · exact (hP₀.2 i).2.1
      · exact (hP₀.2 i).2.2.1
      · exact (hP₀.2 i).2.2.2
  obtain ⟨K, p, M_slope, hK3, hp_sub, hp_qPi, hp_cov, _, hG_aff, hG_span⟩ :=
    exists_coarse_qPi_subdivision_aux hG_nice hp₀_qPi hε hρ extra hextra_qPi
  have hKpos : 0 < K := by omega
  let L : Fin K → ℝ := fun r ↦ |G (p r.succ) - G (p r.castSucc)|
  have hL_pos : ∀ r : Fin K, 0 < L r := fun r ↦ by
    have hGb := (hG_aff r).2 (p r.succ) ⟨(hp_sub.apply_castSucc_lt_succ r).le, le_rfl⟩
    have hne : G (p r.succ) - G (p r.castSucc) ≠ 0 := by
      rw [hGb, add_sub_cancel_left]
      exact mul_ne_zero (hG_aff r).1 (sub_ne_zero.mpr (hp_sub.apply_castSucc_lt_succ r).ne')
    exact abs_pos.mpr hne
  let r₀ : Fin K := ⟨0, hKpos⟩
  let L_min : ℝ := Finset.univ.inf' ⟨r₀, Finset.mem_univ r₀⟩ L
  have hLmin_pos : 0 < L_min := (Finset.lt_inf'_iff _).mpr fun r _ ↦ hL_pos r
  let goal_mesh : ℝ := min (min ε (1 / 4 : ℝ)) (L_min / 5)
  have hgm_pos : 0 < goal_mesh := lt_min (lt_min hε (by norm_num)) (by positivity)
  let n : ℕ := Nat.ceil (1 / goal_mesh) + 1
  let B : ℕ := 2 * n + 1
  have hB3 : 3 ≤ B := by omega
  have hB_inv : 1 / (B : ℝ) < goal_mesh := by
    have h1 : 1 / goal_mesh < (B : ℝ) := by
      have hc : 1 / goal_mesh ≤ Nat.ceil (1 / goal_mesh) := Nat.le_ceil _
      have hnb : (n : ℝ) ≤ (B : ℝ) := by exact_mod_cast (by omega : n ≤ B)
      have hn' : (Nat.ceil (1 / goal_mesh) : ℝ) < (n : ℝ) := by
        dsimp only [n]; push_cast; linarith
      linarith
    exact (div_lt_iff₀ (by positivity : (0 : ℝ) < B)).mpr
      (((div_lt_iff₀ hgm_pos).mp h1).trans_le (by rw [mul_comm]))
  let M : ℕ := K * B
  have hM3 : 3 ≤ M := by
    have : 3 * 3 ≤ K * B := Nat.mul_le_mul hK3 hB3
    omega
  have hMpos : 0 < M := by omega
  let coarseIdx : Fin M → Fin K := fun j ↦
    ⟨j.val / B, Nat.div_lt_of_lt_mul (mul_comm K B ▸ j.isLt)⟩
  let lapIdx : Fin M → Fin B := fun j ↦ ⟨j.val % B, Nat.mod_lt j.val (by omega)⟩
  let q : Fin (M + 1) → ℝ := fun idx ↦
    if h : idx.val = M then p (Fin.last K)
    else
      let hlt : idx.val < K * B := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp idx.isLt) h
      let r : Fin K := ⟨idx.val / B, Nat.div_lt_of_lt_mul (mul_comm K B ▸ hlt)⟩
      posAffineMap 0 1 (p r.castSucc) (p r.succ) (((idx.val % B : ℕ) : ℝ) / B)
  have hq_castSucc : ∀ j : Fin M,
      q j.castSucc = posAffineMap 0 1 (p (coarseIdx j).castSucc) (p (coarseIdx j).succ)
        ((lapIdx j : ℝ) / B) := fun j ↦ by
    dsimp only [q]
    split_ifs with h
    · exact absurd h j.isLt.ne
    · simp only [Fin.val_castSucc, coarseIdx, lapIdx]
  have hq_succ : ∀ j : Fin M,
      q j.succ = posAffineMap 0 1 (p (coarseIdx j).castSucc) (p (coarseIdx j).succ)
        ((((lapIdx j).val + 1 : ℕ) : ℝ) / B) := fun j ↦ by
    have hdiv_mod := Nat.div_add_mod j.val B
    by_cases hl : (lapIdx j).val + 1 = B
    · have hstep : j.val + 1 = (j.val / B + 1) * B := by
        have : j.val % B + 1 = B := hl
        calc j.val + 1 = B * (j.val / B) + j.val % B + 1 := by rw [hdiv_mod]
          _ = B * (j.val / B) + B := by omega
          _ = (j.val / B + 1) * B := by ring
      have hB_self : ((((lapIdx j).val + 1 : ℕ) : ℝ) / B) = 1 := by
        rw [hl]; exact div_self (by positivity)
      rw [hB_self, posAffineMap_right (zero_ne_one' ℝ)]
      by_cases hrl : (coarseIdx j).val + 1 = K
      · have hj1 : j.succ.val = M := by
          simp only [Fin.val_succ, hstep, M]
          rw [show j.val / B + 1 = K from hrl, mul_comm]
        dsimp only [q]
        split_ifs
        exact congrArg p (Fin.ext (by simp [hrl]))
      · have hr_lt : j.val / B + 1 < K := by
          have h1 : (coarseIdx j).val < K := (coarseIdx j).isLt
          dsimp only [coarseIdx] at h1 hrl
          omega
        have hj1_lt : j.val + 1 < M := by
          rw [hstep]
          exact Nat.mul_lt_mul_of_pos_right hr_lt (by omega : 0 < B)
        have hj1_ne : j.succ.val ≠ M := by simpa [Fin.val_succ] using hj1_lt.ne
        dsimp only [q]
        split_ifs with h
        · exact absurd h hj1_ne
        · have hdiv_s : (j.val + 1) / B = j.val / B + 1 := by
            rw [hstep, Nat.mul_div_left _ (by omega : 0 < B)]
          have hmod_s : (j.val + 1) % B = 0 := by
            rw [hstep, Nat.mul_mod_left]
          simp only [Fin.val_succ, hdiv_s, hmod_s, Nat.cast_zero, zero_div, posAffineMap_left]
          exact congrArg p (Fin.ext rfl)
    · have hl_lt : (lapIdx j).val + 1 < B := by omega
      have hneM : j.succ.val ≠ M := by
        intro heq
        have hj1 : j.val + 1 = K * B := by simpa [M] using heq
        have hdvd : B ∣ j.val + 1 := ⟨K, by rw [hj1, mul_comm]⟩
        have hmod : (j.val + 1) % B = 0 := Nat.mod_eq_zero_of_dvd hdvd
        have : (j.val + 1) % B = j.val % B + 1 := by
          rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < B), Nat.mod_eq_of_lt hl_lt]
        have : (lapIdx j).val + 1 = 0 := by dsimp [lapIdx]; omega
        omega
      have hdiv_eq : (j.val + 1) / B = j.val / B := by
        calc (j.val + 1) / B = (B * (j.val / B) + (j.val % B + 1)) / B := by
              rw [← add_assoc, Nat.div_add_mod]
          _ = j.val / B := by
              rw [Nat.mul_add_div (by omega : 0 < B), Nat.div_eq_of_lt hl_lt, add_zero]
      have hmod_eq : (j.val + 1) % B = (lapIdx j).val + 1 := by
        rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < B), Nat.mod_eq_of_lt hl_lt]
      dsimp only [q]
      split_ifs with h
      · exact absurd h hneM
      · simp only [Fin.val_succ, hdiv_eq, hmod_eq, coarseIdx, lapIdx]
  have hq_strictMono : StrictMono q := Fin.strictMono_iff_lt_succ.mpr fun j ↦ by
    rw [hq_castSucc j, hq_succ j, posAffineMap_def, posAffineMap_def]
    have hp_lt := hp_sub.apply_castSucc_lt_succ (coarseIdx j)
    have hlt_x : ((lapIdx j : ℝ) / B) < (((lapIdx j).val + 1 : ℕ) : ℝ) / B :=
      div_lt_div_of_pos_right (by push_cast; linarith) (by positivity)
    nlinarith
  have hq0 : q 0 = p₀ := by
    have h := hq_castSucc ⟨0, hMpos⟩
    have h0 : (⟨0, hMpos⟩ : Fin M).castSucc = 0 := Fin.ext rfl
    rw [h0] at h
    simpa [coarseIdx, lapIdx, hp_sub.isIntervalSubdivision.apply_zero] using h
  have hq_last : q (Fin.last M) = p₀ + 1 := by
    dsimp only [q]
    split_ifs with h
    · exact hp_sub.isIntervalSubdivision.apply_last
    · simp at h
  have hq_sub : Order.IsStrictIntervalSubdivision q p₀ (p₀ + 1) :=
    Order.isStrictIntervalSubdivision_iff.mpr ⟨hq_strictMono, hq0, hq_last⟩
  have hq_qPi : ∀ idx : Fin (M + 1), q idx ∈ qPiSet := fun idx ↦ by
    dsimp only [q]
    split_ifs with h
    · exact hp_qPi (Fin.last K)
    · have hrat : (((((idx.val % B : ℕ) : ℚ) / (B : ℚ)) : ℚ) : ℝ) =
          ((idx.val % B : ℕ) : ℝ) / B := by push_cast; rfl
      rw [← hrat]
      exact posAffineMap_rat_mem_qPiSet (hp_qPi _) (hp_qPi _) _
  have hq_step_lt : ∀ j : Fin M, q j.succ - q j.castSucc < goal_mesh := fun j ↦ by
    rw [hq_castSucc j, hq_succ j]
    simp only [posAffineMap_def, sub_zero, div_one]
    have hdiff : (((lapIdx j).val + 1 : ℕ) : ℝ) / B - (lapIdx j : ℝ) / B = 1 / (B : ℝ) := by
      push_cast; ring
    have hspan : p (coarseIdx j).succ - p (coarseIdx j).castSucc ≤ 1 := by
      linarith [(hp_sub.isIntervalSubdivision.mem_Icc (coarseIdx j).castSucc).1,
        (hp_sub.isIntervalSubdivision.mem_Icc (coarseIdx j).succ).2]
    calc (p (coarseIdx j).castSucc +
            (p (coarseIdx j).succ - p (coarseIdx j).castSucc) *
              ((((lapIdx j).val + 1 : ℕ) : ℝ) / B)) -
          (p (coarseIdx j).castSucc +
            (p (coarseIdx j).succ - p (coarseIdx j).castSucc) *
              ((lapIdx j : ℝ) / B))
        = (p (coarseIdx j).succ - p (coarseIdx j).castSucc) *
            ((((lapIdx j).val + 1 : ℕ) : ℝ) / B - (lapIdx j : ℝ) / B) := by ring
      _ = (p (coarseIdx j).succ - p (coarseIdx j).castSucc) * (1 / (B : ℝ)) := by rw [hdiff]
      _ ≤ 1 * (1 / (B : ℝ)) := mul_le_mul_of_nonneg_right hspan (by positivity)
      _ = 1 / (B : ℝ) := one_mul _
      _ < goal_mesh := hB_inv
  let pos_r : Fin K → Bool := fun r ↦ decide (G (p r.castSucc) < G (p r.succ))
  let c_r : Fin K → ℝ := fun r ↦ min (G (p r.castSucc)) (G (p r.succ))
  let d_r : Fin K → ℝ := fun r ↦ max (G (p r.castSucc)) (G (p r.succ))
  have hc_lt_d : ∀ r : Fin K, c_r r < d_r r := fun r ↦ by
    dsimp only [c_r, d_r]
    rw [min_lt_max]
    exact fun heq ↦ (hL_pos r).ne' (by dsimp [L]; rw [heq, sub_self, abs_zero])
  have hd_sub_c : ∀ r : Fin K, d_r r - c_r r = L r := fun r ↦ by
    dsimp only [c_r, d_r, L]
    rw [max_sub_min_eq_abs, abs_sub_comm]
  let x_std : Fin (B + 1) → ℝ := fun j ↦ (j.val : ℝ) / B
  have hx_std_sub : Order.IsStrictIntervalSubdivision x_std 0 1 := by
    rw [Order.isStrictIntervalSubdivision_iff]
    refine ⟨fun i j hij ↦ div_lt_div_of_pos_right (by exact_mod_cast hij) (by positivity), ?_, ?_⟩
    · simp [x_std]
    · dsimp only [x_std]; simp only [Fin.val_last]; exact div_self (by positivity)
  let x_beta : Fin (2 * n + 2) → ℝ := fun j ↦ x_std ⟨j.val, by omega⟩
  have hx_beta_sub : Order.IsStrictIntervalSubdivision x_beta 0 1 := by
    simpa [x_beta] using hx_std_sub
  let sigmaPiece : Fin K → ℝ → ℝ := fun r x ↦
    orientAffineMap (pos_r r) 0 1 (c_r r) (d_r r)
      (betaLapsReal n x_beta (posAffineMap (p r.castSucc) (p r.succ) 0 1 x))
  have hG_ne : ∀ r : Fin K, G (p r.castSucc) ≠ G (p r.succ) := fun r heq ↦
    (hL_pos r).ne' (by dsimp [L]; rw [heq, sub_self, abs_zero])
  have hsigmaPiece_left : ∀ r : Fin K, sigmaPiece r (p r.castSucc) = G (p r.castSucc) := fun r ↦ by
    dsimp only [sigmaPiece, pos_r, c_r, d_r]
    rw [posAffineMap_left, betaLapsReal_zero hx_beta_sub]
    exact (orientAffineMap_zero_one_endpoints (hG_ne r)).1
  have hsigmaPiece_right : ∀ r : Fin K, sigmaPiece r (p r.succ) = G (p r.succ) := fun r ↦ by
    dsimp only [sigmaPiece, pos_r, c_r, d_r]
    rw [posAffineMap_right (hp_sub.apply_castSucc_lt_succ r).ne, betaLapsReal_one hx_beta_sub]
    exact (orientAffineMap_zero_one_endpoints (hG_ne r)).2
  have hsigma_match : ∀ r : Fin K, ∀ hr : r.val + 1 < K,
      sigmaPiece r (p r.succ) =
        sigmaPiece ⟨r.val + 1, hr⟩ (p (⟨r.val + 1, hr⟩ : Fin K).castSucc) := fun r hr ↦ by
    rw [hsigmaPiece_right r, hsigmaPiece_left ⟨r.val + 1, hr⟩]
    rfl
  let Sigma₀ : ℝ → ℝ := glueOnSubdivision p sigmaPiece
  have hG_pa := (isNicePALift_iff.mp hG_nice).1
  obtain ⟨hGcont, ⟨d, hGdeg⟩, _⟩ := isPiecewiseAffineLift_iff.mp hG_pa
  have hSigma₀_cont : ContinuousOn Sigma₀ (Set.Icc p₀ (p₀ + 1)) :=
    continuousOn_glueOnSubdivision hKpos hp_sub hsigma_match fun r ↦
      ((continuous_orientAffineMap _ _ _ _ _).comp
        ((continuous_betaLapsReal hx_beta_sub).comp (continuous_posAffineMap _ _ _ _))).continuousOn
  have hSigma₀_deg : Sigma₀ (p₀ + 1) = Sigma₀ p₀ + (d : ℝ) := by
    let rL : Fin K := ⟨K - 1, Nat.sub_lt hKpos Nat.one_pos⟩
    have hrL_succ : rL.succ = Fin.last K := Fin.ext (by simp [rL]; omega)
    have hr0_cast : r₀.castSucc = 0 := Fin.ext rfl
    have h0_mem : p₀ ∈ Set.Icc (p r₀.castSucc) (p r₀.succ) := by
      rw [hr0_cast, hp_sub.isIntervalSubdivision.apply_zero]
      exact ⟨le_rfl, (hp_sub.isIntervalSubdivision.apply_zero ▸
        hp_sub.apply_castSucc_lt_succ r₀).le⟩
    have h1_mem : p₀ + 1 ∈ Set.Icc (p rL.castSucc) (p rL.succ) := by
      rw [hrL_succ, hp_sub.isIntervalSubdivision.apply_last]
      exact ⟨(hp_sub.isIntervalSubdivision.apply_last ▸ hrL_succ ▸
        hp_sub.apply_castSucc_lt_succ rL).le, le_rfl⟩
    dsimp only [Sigma₀]
    calc glueOnSubdivision p sigmaPiece (p₀ + 1)
        = sigmaPiece rL (p rL.succ) := by
            rw [glueOnSubdivision_eq_piece hp_sub.strictMono hsigma_match rL h1_mem,
              hrL_succ, hp_sub.isIntervalSubdivision.apply_last]
      _ = G (p₀ + 1) := by
            rw [hsigmaPiece_right rL, hrL_succ, hp_sub.isIntervalSubdivision.apply_last]
      _ = G p₀ + (d : ℝ) := hGdeg p₀
      _ = sigmaPiece r₀ (p r₀.castSucc) + (d : ℝ) := by
            rw [hsigmaPiece_left r₀, hr0_cast, hp_sub.isIntervalSubdivision.apply_zero]
      _ = glueOnSubdivision p sigmaPiece p₀ + (d : ℝ) := by
            rw [glueOnSubdivision_eq_piece hp_sub.strictMono hsigma_match r₀ h0_mem,
              hr0_cast, hp_sub.isIntervalSubdivision.apply_zero]
  let Sigma : ℝ → ℝ := shiftedPeriodicLift p₀ d Sigma₀
  have hSigma_cont : Continuous Sigma := continuous_shiftedPeriodicLift hSigma₀_cont hSigma₀_deg
  have hSigma_deg : ∀ x : ℝ, Sigma (x + 1) = Sigma x + (d : ℝ) :=
    shiftedPeriodicLift_add_one p₀ d Sigma₀
  have hSigma_Icc : ∀ x ∈ Set.Icc p₀ (p₀ + 1), Sigma x = Sigma₀ x := fun x hx ↦
    shiftedPeriodicLift_eq_of_mem_Icc hSigma₀_deg hx
  let σ : CircleMap := liftToCircleMap Sigma hSigma_cont hSigma_deg
  have hSigma_lift : IsCircleMapLift Sigma σ := by
    rw [show (σ : UnitAddCircle → UnitAddCircle) = liftToCircle Sigma from
      funext (liftToCircleMap_apply Sigma hSigma_cont hSigma_deg)]
    exact isCircleMapLift_liftToCircle hSigma_cont hSigma_deg
  have hSigma_piece : ∀ (r : Fin K) (x : ℝ), x ∈ Set.Icc (p r.castSucc) (p r.succ) →
      Sigma x = sigmaPiece r x := fun r x hx ↦ by
    have hx_p₀ : x ∈ Set.Icc p₀ (p₀ + 1) :=
      ⟨(hp_sub.isIntervalSubdivision.mem_Icc r.castSucc).1.trans hx.1,
       hx.2.trans (hp_sub.isIntervalSubdivision.mem_Icc r.succ).2⟩
    rw [hSigma_Icc x hx_p₀]
    dsimp only [Sigma₀]
    exact glueOnSubdivision_eq_piece hp_sub.strictMono hsigma_match r hx
  have hSigma_lam : ∀ r : Fin K, LambdaEquivOn (Set.Icc (p r.castSucc) (p r.succ)) Sigma G :=
    fun r ↦ by
      rw [lambdaEquivOn_iff]; intro A hA
      have hpre1 : Sigma ⁻¹' A ∩ Set.Icc (p r.castSucc) (p r.succ) =
          sigmaPiece r ⁻¹' A ∩ Set.Icc (p r.castSucc) (p r.succ) := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_preimage]
        exact ⟨fun ⟨hAx, hx⟩ ↦ ⟨hSigma_piece r x hx ▸ hAx, hx⟩,
          fun ⟨hAx, hx⟩ ↦ ⟨(hSigma_piece r x hx).symm ▸ hAx, hx⟩⟩
      have hG_or := orient_eq_affine_cell (hp_sub.apply_castSucc_lt_succ r)
        (hG_aff r).1 (hG_aff r).2
      have hpre2 : G ⁻¹' A ∩ Set.Icc (p r.castSucc) (p r.succ) =
          orientAffineMap (pos_r r) (p r.castSucc) (p r.succ) (c_r r) (d_r r) ⁻¹' A ∩
            Set.Icc (p r.castSucc) (p r.succ) := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_preimage]
        exact ⟨fun ⟨hAx, hx⟩ ↦ ⟨hG_or x hx ▸ hAx, hx⟩,
          fun ⟨hAx, hx⟩ ↦ ⟨(hG_or x hx).symm ▸ hAx, hx⟩⟩
      rw [hpre1, hpre2]
      have hcomp := lambdaEquivOn_orientAffineMap_comp
        (hp_sub.apply_castSucc_lt_succ r) (c_r r) (d_r r) (pos_r r)
        (betaLapsLMP n x_beta hx_beta_sub)
      simp only [betaLapsLMP_coe, intervalMapReal_betaLapsMap] at hcomp
      exact (lambdaEquivOn_iff.mp hcomp) A hA
  let s_j : Fin M → Bool := fun j ↦ xor (pos_r (coarseIdx j)) (decide ((lapIdx j).val % 2 = 1))
  have hq_sub_p : ∀ j : Fin M,
      Set.Icc (q j.castSucc) (q j.succ) ⊆
        Set.Icc (p (coarseIdx j).castSucc) (p (coarseIdx j).succ) :=
    fun j x hx ↦ by
      have hp_lt := hp_sub.apply_castSucc_lt_succ (coarseIdx j)
      have h0 : (0 : ℝ) ≤ (lapIdx j : ℝ) / B := by positivity
      have h1 : (((lapIdx j).val + 1 : ℕ) : ℝ) / B ≤ 1 := by
        rw [div_le_one (by positivity : (0 : ℝ) < B)]
        exact_mod_cast (lapIdx j).isLt
      have hql : p (coarseIdx j).castSucc ≤ q j.castSucc := by
        rw [hq_castSucc j, posAffineMap_def, sub_zero, div_one, sub_zero]
        exact le_add_of_nonneg_right (mul_nonneg (sub_pos.mpr hp_lt).le h0)
      have hqr : q j.succ ≤ p (coarseIdx j).succ := by
        rw [hq_succ j, posAffineMap_def, sub_zero, div_one, sub_zero]
        nlinarith [sub_pos.mpr hp_lt]
      exact ⟨hql.trans hx.1, hx.2.trans hqr⟩
  have hSigma_subcell : ∀ j : Fin M, ∀ x ∈ Set.Icc (q j.castSucc) (q j.succ),
      Sigma x = orientAffineMap (s_j j) (q j.castSucc) (q j.succ)
        (c_r (coarseIdx j)) (d_r (coarseIdx j)) x := fun j x hx ↦ by
    rw [hSigma_piece (coarseIdx j) x (hq_sub_p j hx)]
    exact posAffine_beta_compose_eq (pos_r (coarseIdx j)) (c_r (coarseIdx j)) (d_r (coarseIdx j))
      (q j.castSucc) (q j.succ) (p (coarseIdx j).castSucc) (p (coarseIdx j).succ)
      n (lapIdx j) (by simpa [B] using hq_castSucc j) (by simpa [B] using hq_succ j)
      (hp_sub.apply_castSucc_lt_succ (coarseIdx j)) (hq_sub.apply_castSucc_lt_succ j)
      x_beta (by funext k; rfl) hx
  have hG_rat_node : ∀ v : Fin (K + 1), ∃ qv : ℚ, G (p v) = (qv : ℝ) := fun v ↦
    (isNicePALift_iff.mp hG_nice).2.2 (p v) (hp_qPi v)
  have hcd_rat : ∀ j : Fin M,
      (∃ qc : ℚ, c_r (coarseIdx j) = (qc : ℝ)) ∧
        (∃ qd : ℚ, d_r (coarseIdx j) = (qd : ℝ)) := fun j ↦ by
    obtain ⟨q1, hq1⟩ := hG_rat_node (coarseIdx j).castSucc
    obtain ⟨q2, hq2⟩ := hG_rat_node (coarseIdx j).succ
    dsimp only [c_r, d_r]
    rw [hq1, hq2]
    exact ⟨⟨min q1 q2, by push_cast; rfl⟩, ⟨max q1 q2, by push_cast; rfl⟩⟩
  have hG_cell : ∀ j : Fin M, ∀ x ∈ Set.Icc (q j.castSucc) (q j.succ),
      G x ∈ Set.Icc (c_r (coarseIdx j)) (d_r (coarseIdx j)) := fun j x hx ↦ by
    have hxp := hq_sub_p j hx
    rw [orient_eq_affine_cell (hp_sub.apply_castSucc_lt_succ (coarseIdx j))
        (hG_aff _).1 (hG_aff _).2 x hxp,
      ← orientAffineMap_zero_one_comp_posAffineMap]
    refine orientAffineMap_mem_Icc (hc_lt_d _).le (pos_r (coarseIdx j)) ⟨?_, ?_⟩
    · have hlt := sub_pos.mpr (hp_sub.apply_castSucc_lt_succ (coarseIdx j))
      rw [posAffineMap_def]
      linarith [mul_nonneg (div_nonneg zero_le_one hlt.le) (sub_nonneg.mpr hxp.1)]
    · have hlt := sub_pos.mpr (hp_sub.apply_castSucc_lt_succ (coarseIdx j))
      rw [posAffineMap_def, zero_add, sub_zero, div_mul_eq_mul_div, one_mul, div_le_one hlt]
      exact sub_le_sub_right hxp.2 _
  have hSigma_lmp : MeasurePreserving g volume volume → IsCircleLMPLift Sigma := fun hg_mp ↦
    isCircleLMPLift_of_lambdaEquivOn_subdivision
      (isCircleLMPLift_iff.mpr ⟨⟨g, hg_mp⟩, hG_lift⟩)
      hSigma_cont hSigma_deg hp_sub.isIntervalSubdivision hSigma_lam
  have hcut : ∀ P₀, P_opt = some P₀ → ∀ x ∈ P₀.cutpoints,
      ∃ j : Fin M, (q j.castSucc : UnitAddCircle) = x := fun P₀ hopt x hx ↦ by
    have h_ex : ∃ y ∈ extra, y ∈ Set.Icc p₀ (p₀ + 1) ∧ (y : UnitAddCircle) = x := by
      simp only [P₀.mem_cutpoints_iff, P₀.mem_vertices_iff] at hx
      have hp₀_eq : P₀.q 0 = p₀ := by dsimp [p₀]; rw [hopt]; rfl
      rcases hx with ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩
      · refine ⟨P₀.q i.castSucc, ?_,
          Set.Ico_subset_Icc_self (hp₀_eq ▸ P₀.q_castSucc_mem_Ico i), rfl⟩
        simp [extra, hopt]
      · refine ⟨P₀.a i, ?_, Set.Ioo_subset_Icc_self (hp₀_eq ▸ P₀.a_mem_Ioo i), rfl⟩
        simp [extra, hopt]
      · have hb_Ioo : P₀.b i ∈ Set.Ioo (P₀.q 0) (P₀.q 0 + 1) :=
          ⟨(P₀.a_mem_Ioo i).1.trans (P₀.a_lt_b i),
           ((P₀.b_lt_c i).trans ((P₀.c_lt_d i).trans (P₀.d_lt i))).trans_le
             (P₀.span_one ▸ P₀.strictMono_q.monotone (Fin.le_last _))⟩
        refine ⟨P₀.b i, ?_, Set.Ioo_subset_Icc_self (hp₀_eq ▸ hb_Ioo), rfl⟩
        simp [extra, hopt]
      · have hc_Ioo : P₀.c i ∈ Set.Ioo (P₀.q 0) (P₀.q 0 + 1) :=
          ⟨(P₀.a_mem_Ioo i).1.trans ((P₀.a_lt_b i).trans (P₀.b_lt_c i)),
           ((P₀.c_lt_d i).trans (P₀.d_lt i)).trans_le
             (P₀.span_one ▸ P₀.strictMono_q.monotone (Fin.le_last _))⟩
        refine ⟨P₀.c i, ?_, Set.Ioo_subset_Icc_self (hp₀_eq ▸ hc_Ioo), rfl⟩
        simp [extra, hopt]
      · have hd_Ioo : P₀.d i ∈ Set.Ioo (P₀.q 0) (P₀.q 0 + 1) :=
          ⟨(P₀.a_mem_Ioo i).1.trans
              ((P₀.a_lt_b i).trans ((P₀.b_lt_c i).trans (P₀.c_lt_d i))),
           (P₀.d_lt i).trans_le (P₀.span_one ▸ P₀.strictMono_q.monotone (Fin.le_last _))⟩
        refine ⟨P₀.d i, ?_, Set.Ioo_subset_Icc_self (hp₀_eq ▸ hd_Ioo), rfl⟩
        simp [extra, hopt]
    obtain ⟨y, hy_ex, hy_Icc, rfl⟩ := h_ex
    obtain ⟨r, hr⟩ := hp_cov y hy_ex hy_Icc
    rw [← hr]
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp r.isLt) with hr_lt | hr_eq
    · refine ⟨⟨r.val * B, (Nat.mul_lt_mul_right (by omega : 0 < B)).mpr hr_lt⟩, ?_⟩
      have h1 := hq_castSucc ⟨r.val * B, (Nat.mul_lt_mul_right (by omega : 0 < B)).mpr hr_lt⟩
      have hdiv : (r.val * B) / B = r.val := Nat.mul_div_left r.val (by omega)
      have hmod : (r.val * B) % B = 0 := Nat.mul_mod_left r.val B
      simp only [coarseIdx, lapIdx, hdiv, hmod, Nat.cast_zero, zero_div, posAffineMap_left] at h1
      rw [h1]
      exact congrArg (fun k ↦ (p k : UnitAddCircle)) (Fin.ext rfl)
    · refine ⟨⟨0, hMpos⟩, ?_⟩
      have hlast : p r = p₀ + 1 := by
        rw [show r = Fin.last K from Fin.ext hr_eq, hp_sub.isIntervalSubdivision.apply_last]
      rw [hlast, show (⟨0, hMpos⟩ : Fin M).castSucc = 0 from Fin.ext rfl, hq0,
        AddCircle.coe_add_period 1 p₀]
  exact ⟨M, p₀, d, q, fun j ↦ c_r (coarseIdx j), fun j ↦ d_r (coarseIdx j), s_j, Sigma, σ,
    L_min, goal_mesh, hM3, hp₀_qPi, hq_sub, hq_qPi, hLmin_pos, hgm_pos,
    (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
    min_le_right _ _, hq_step_lt, fun j ↦ hc_lt_d (coarseIdx j),
    fun j ↦ (hd_sub_c (coarseIdx j)).symm ▸ Finset.inf'_le L (Finset.mem_univ (coarseIdx j)),
    fun j ↦ (hd_sub_c (coarseIdx j)).symm ▸ hG_span (coarseIdx j), hcd_rat, hG_cell,
    hSigma_cont, hSigma_deg, hSigma_lift, hSigma_subcell, hSigma_lmp, hcut⟩

end BetaStageHelpers

end Papers.arxiv_2104_03999
