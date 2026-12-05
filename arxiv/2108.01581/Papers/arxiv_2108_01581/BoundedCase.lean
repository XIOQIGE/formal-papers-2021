module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jared Krandel, Raanan Schul, "Iterating the
   Big‐Pieces operator and larger sets", arXiv:2108.01581, https://arxiv.org/abs/2108.01581,
   DOI: https://doi.org/10.1112/blms.12683. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2108_01581.CoronaTree
import TauCeti.MeasureTheory.Measure.Hausdorff

/-!
# Dyadic Corona Construction for Bounded Iterated Big-Pieces Sets

This module formalizes the bounded-diameter case of the Big-Pieces superset theorem for iterated
Big-Pieces sets `E ∈ bigPiecesWith k C_E θ₁ (bigPiecesWith k C₁ θ₂ ℱ)`. Given a bounded
$k$-Ahlfors–David regular set $E$ belonging to $\mathrm{BP}(\mathrm{BP}(\mathcal{F}))$, we construct
a closed superset $F \supseteq E$ belonging to $\mathrm{BP}(\mathcal{F})$ with explicit quantitative
regularity and Big-Pieces constants, verified under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2108_01581.boundedCoronaADRConst`,
  `Papers.arxiv_2108_01581.boundedCoronaBPConst`: explicit quantitative Ahlfors–David regularity
  and Big-Pieces constants for the bounded-case corona superset
  (`Papers.arxiv_2108_01581.one_lt_boundedCoronaADRConst`,
  `Papers.arxiv_2108_01581.boundedCoronaBPConst_pos`).
* `Papers.arxiv_2108_01581.exists_superset_bigPiecesWith_zero`: zero-dimensional case ($k = 0$)
  via counting measure finiteness and point isolation.
* `Papers.arxiv_2108_01581.exists_superset_bigPiecesWith_pos_of_isBounded`: positive-dimensional
  bounded case ($0 < k$) constructing a closed superset $F \supseteq E$ within distance
  $\mathrm{infDist}(x, E) \le \frac{1}{3}\,\mathrm{diam}(E)$ via the dyadic corona stopping tree in
  `Papers.arxiv_2108_01581.CoronaTree`.
* `Papers.arxiv_2108_01581.exists_superset_bigPiecesWith_of_isBounded`: unified bounded-diameter
  Big-Pieces superset theorem for arbitrary real dimension $k$.

## Implementation notes

* The dyadic corona argument uses positive dimension $0 < k$ (so positive-measure intersections are
  nontrivial); the zero-dimensional case $k = 0$ is proved separately via counting measure
  (`TauCeti.hausdorffMeasure_zero_eq_count`), while $k < 0$ is vacuous by `IsADRWith.nonneg_dim`.
* Because $F = E \cup U$ is the closure of the union $U$ of corona pieces
  ($\mathcal{H}^k(E \setminus U) = 0$), every point $x \in F$ lies arbitrarily close to $U$,
  allowing the lower regularity and scale-climbing steps to shift $x$ to a nearby point
  $x' \in F_Q \subseteq U$.

## Source correspondence

* `\label{t:thm-1}` (bounded-diameter case $\mathrm{diam}(E) < \infty$, `BP_-_FINAL.tex`,
  Section 3, `arXiv:2108.01581`) —
  `Papers.arxiv_2108_01581.exists_superset_bigPiecesWith_pos_of_isBounded`,
  `Papers.arxiv_2108_01581.exists_superset_bigPiecesWith_zero`,
  `Papers.arxiv_2108_01581.exists_superset_bigPiecesWith_of_isBounded`,
  `Papers.arxiv_2108_01581.boundedCoronaADRConst`,
  `Papers.arxiv_2108_01581.boundedCoronaBPConst`.

## Formalization Notes

* Uses `IsADRWith` with upper regularity at all positive scales $r > 0$ (see `Defs.lean`,
  `Counterexamples.lean`, and `README.md#formalization-notes`).
-/

@[expose] public section

namespace Papers.arxiv_2108_01581

open Filter MeasureTheory Set
open scoped ENNReal MeasureTheory Topology

section Constants

private lemma pieceADRConst_eq (k C₁ : ℝ) :
    max C₁ (C₁ / ((1 : ℝ) / 102400) ^ k) + 1 = extensionADRConst k C₁ 20 := by
  rw [extensionADRConst_def, extensionBallRatio_def]
  norm_num

private lemma pieceBPConst_eq (k C₁ θ₂ : ℝ) :
    θ₂ * ((1 : ℝ) / 102400) ^ k / (C₁ ^ 2 * (4 : ℝ) ^ k) =
      extensionBPConst k C₁ θ₂ 20 := by
  rw [extensionBPConst_def, extensionBallRatio_def]
  norm_num

/-- Explicit Ahlfors–David regularity constant for the bounded-case corona superset. -/
noncomputable def boundedCoronaADRConst (k C_E θ₁ C₁ : ℝ) : ℝ :=
  if k = 0 then C_E * C₁
  else
    let C' := max C₁ (C₁ / ((1 : ℝ) / 102400) ^ k) + 1
    let C_up := C' * (2 : ℝ) ^ k + coronaDescendantConst k C_E θ₁ C₁ * C_E * (160 : ℝ) ^ k + 1
    let c_low := (1 / 2) * min (C'⁻¹ * ((1 : ℝ) / 2) ^ k)
      (min (θ₁ / (C_E * C' ^ 2 * (32 : ℝ) ^ k)) (C_E⁻¹ * ((1 : ℝ) / 4) ^ k))
    max C_up c_low⁻¹ + 1

/-- Explicit equational unfolding of `boundedCoronaADRConst`. -/
lemma boundedCoronaADRConst_def (k C_E θ₁ C₁ : ℝ) :
    boundedCoronaADRConst k C_E θ₁ C₁ =
      if k = 0 then C_E * C₁
      else
        let C' := max C₁ (C₁ / ((1 : ℝ) / 102400) ^ k) + 1
        let C_up := C' * (2 : ℝ) ^ k + coronaDescendantConst k C_E θ₁ C₁ * C_E * (160 : ℝ) ^ k + 1
        let c_low := (1 / 2) * min (C'⁻¹ * ((1 : ℝ) / 2) ^ k)
          (min (θ₁ / (C_E * C' ^ 2 * (32 : ℝ) ^ k)) (C_E⁻¹ * ((1 : ℝ) / 4) ^ k))
        max C_up c_low⁻¹ + 1 :=
  rfl

/-- `1 < boundedCoronaADRConst k C_E θ₁ C₁` whenever `1 < C_E`, `0 < θ₁`, and `1 < C₁`. -/
lemma one_lt_boundedCoronaADRConst {k C_E θ₁ C₁ : ℝ}
    (hCE : 1 < C_E) (hθ₁ : 0 < θ₁) (hC₁ : 1 < C₁) :
    1 < boundedCoronaADRConst k C_E θ₁ C₁ := by
  rw [boundedCoronaADRConst_def]
  split_ifs with hk
  · nlinarith
  · dsimp only
    rw [pieceADRConst_eq]
    have hCE_pos : 0 < C_E := zero_lt_one.trans hCE
    have hC' : 0 < extensionADRConst k C₁ 20 := zero_lt_one.trans (one_lt_extensionADRConst hC₁)
    have hdesc : 0 < coronaDescendantConst k C_E θ₁ C₁ :=
      coronaDescendantConst_pos hCE hθ₁ hC₁
    have h2 : 0 < (2 : ℝ) ^ k := Real.rpow_pos_of_pos (by norm_num) k
    have h160 : 0 < (160 : ℝ) ^ k := Real.rpow_pos_of_pos (by norm_num) k
    have hCup : 0 < extensionADRConst k C₁ 20 * (2 : ℝ) ^ k +
        coronaDescendantConst k C_E θ₁ C₁ * C_E * (160 : ℝ) ^ k + 1 := by positivity
    have hle := le_max_left
      (extensionADRConst k C₁ 20 * (2 : ℝ) ^ k +
        coronaDescendantConst k C_E θ₁ C₁ * C_E * (160 : ℝ) ^ k + 1)
      (((1 / 2) * min ((extensionADRConst k C₁ 20)⁻¹ * ((1 : ℝ) / 2) ^ k)
        (min (θ₁ / (C_E * (extensionADRConst k C₁ 20) ^ 2 * (32 : ℝ) ^ k))
          (C_E⁻¹ * ((1 : ℝ) / 4) ^ k)))⁻¹)
    linarith

/-- Explicit Big-Pieces constant for the bounded-case corona superset. -/
noncomputable def boundedCoronaBPConst (k C_E θ₁ C₁ θ₂ : ℝ) : ℝ :=
  if k = 0 then min 1 (min θ₁ θ₂) / (C_E * C₁)
  else
    let C' := max C₁ (C₁ / ((1 : ℝ) / 102400) ^ k) + 1
    let θ₂' := θ₂ * ((1 : ℝ) / 102400) ^ k / (C₁ ^ 2 * (4 : ℝ) ^ k)
    let c_bp := θ₂' * min C'⁻¹ (θ₁ / (C_E * C' ^ 2 * (1680 : ℝ) ^ k)) * ((1 : ℝ) / 4) ^ k
    c_bp / (boundedCoronaADRConst k C_E θ₁ C₁ * (5 : ℝ) ^ k)

/-- Explicit equational unfolding of `boundedCoronaBPConst`. -/
lemma boundedCoronaBPConst_def (k C_E θ₁ C₁ θ₂ : ℝ) :
    boundedCoronaBPConst k C_E θ₁ C₁ θ₂ =
      if k = 0 then min 1 (min θ₁ θ₂) / (C_E * C₁)
      else
        let C' := max C₁ (C₁ / ((1 : ℝ) / 102400) ^ k) + 1
        let θ₂' := θ₂ * ((1 : ℝ) / 102400) ^ k / (C₁ ^ 2 * (4 : ℝ) ^ k)
        let c_bp := θ₂' * min C'⁻¹ (θ₁ / (C_E * C' ^ 2 * (1680 : ℝ) ^ k)) * ((1 : ℝ) / 4) ^ k
        c_bp / (boundedCoronaADRConst k C_E θ₁ C₁ * (5 : ℝ) ^ k) :=
  rfl

/-- `0 < boundedCoronaBPConst k C_E θ₁ C₁ θ₂` whenever `1 < C_E`, `0 < θ₁`, `1 < C₁`, and
`0 < θ₂`. -/
lemma boundedCoronaBPConst_pos {k C_E θ₁ C₁ θ₂ : ℝ}
    (hCE : 1 < C_E) (hθ₁ : 0 < θ₁) (hC₁ : 1 < C₁) (hθ₂ : 0 < θ₂) :
    0 < boundedCoronaBPConst k C_E θ₁ C₁ θ₂ := by
  rw [boundedCoronaBPConst_def]
  have hCE_pos : 0 < C_E := zero_lt_one.trans hCE
  have hC₁_pos : 0 < C₁ := zero_lt_one.trans hC₁
  split_ifs with hk
  · have hnum : 0 < min 1 (min θ₁ θ₂) := lt_min one_pos (lt_min hθ₁ hθ₂)
    positivity
  · dsimp only
    rw [pieceADRConst_eq, pieceBPConst_eq]
    have hC' : 0 < extensionADRConst k C₁ 20 := zero_lt_one.trans (one_lt_extensionADRConst hC₁)
    have hθ₂' : 0 < extensionBPConst k C₁ θ₂ 20 :=
      extensionBPConst_pos hC₁_pos hθ₂ (by positivity)
    have h1680 : 0 < (1680 : ℝ) ^ k := Real.rpow_pos_of_pos (by norm_num) k
    have hq4 : 0 < ((1 : ℝ) / 4) ^ k := Real.rpow_pos_of_pos (by norm_num) k
    have h5 : 0 < (5 : ℝ) ^ k := Real.rpow_pos_of_pos (by norm_num) k
    have hmin : 0 < min (extensionADRConst k C₁ 20)⁻¹
        (θ₁ / (C_E * (extensionADRConst k C₁ 20) ^ 2 * (1680 : ℝ) ^ k)) :=
      lt_min (by positivity) (by positivity)
    have hCF : 0 < boundedCoronaADRConst k C_E θ₁ C₁ :=
      zero_lt_one.trans (one_lt_boundedCoronaADRConst hCE hθ₁ hC₁)
    positivity

end Constants

section ZeroDim

/-- Isolating ball around any point of a finite subset of a metric space. -/
private lemma exists_ball_inter_eq_singleton_of_finite {X : Type*} [MetricSpace X] {S : Set X}
    (hS : S.Finite) {x : X} (hx : x ∈ S) :
    ∃ R : ℝ, 0 < R ∧ Metric.ball x R ∩ S = {x} := by
  have hcl : IsClosed (S \ {x}) := hS.sdiff.isClosed
  have hx_compl : x ∈ (S \ {x})ᶜ := fun h ↦ h.2 rfl
  obtain ⟨R, hR_pos, hR_sub⟩ := Metric.isOpen_iff.mp hcl.isOpen_compl x hx_compl
  refine ⟨R, hR_pos, Subset.antisymm ?_ ?_⟩
  · intro y ⟨hyb, hyS⟩
    by_contra hyx
    exact hR_sub hyb ⟨hyS, hyx⟩
  · rintro y rfl
    exact ⟨Metric.mem_ball_self hR_pos, hx⟩

/-- Upper cardinality bound for a finite union of `0`-ADR sets indexed by a finite set `S_E`. -/
private lemma zeroDim_union_ncard_lt
    {X : Type*} {C_E C₁ : ℝ} {E : Set X} (hE_fin : E.Finite) (hE_card : (E.ncard : ℝ) < C_E)
    {H : ↥hE_fin.toFinset → Set X}
    (hH_fin : ∀ x, (H x).Finite) (hH_card : ∀ x, ((H x).ncard : ℝ) < C₁) (hC₁ : 0 < C₁) :
    ((⋃ x : ↥hE_fin.toFinset, H x).ncard : ℝ) < C_E * C₁ := by
  classical
  let S_E := hE_fin.toFinset
  let F := ⋃ x : ↥S_E, H x
  let T_fin : Finset X := Finset.univ.biUnion fun x : ↥S_E ↦ (hH_fin x).toFinset
  have hF_fin : F.Finite := Set.finite_iUnion hH_fin
  have hsub : hF_fin.toFinset ⊆ T_fin := by
    intro z hz
    rw [Finite.mem_toFinset] at hz
    rcases mem_iUnion.mp hz with ⟨x, hzx⟩
    exact Finset.mem_biUnion.mpr ⟨x, Finset.mem_univ x, (hH_fin x).mem_toFinset.mpr hzx⟩
  have hle1 : hF_fin.toFinset.card ≤ ∑ x : ↥S_E, (hH_fin x).toFinset.card :=
    (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hle_real : (F.ncard : ℝ) ≤ ∑ x : ↥S_E, ((H x).ncard : ℝ) := by
    rw [Set.ncard_eq_toFinset_card F hF_fin]
    have hcast : (hF_fin.toFinset.card : ℝ) ≤
        ∑ x : ↥S_E, ((hH_fin x).toFinset.card : ℝ) := by exact_mod_cast hle1
    refine hcast.trans_eq (Finset.sum_congr rfl fun x _ ↦ ?_)
    exact_mod_cast (Set.ncard_eq_toFinset_card (H x) (hH_fin x)).symm
  have hsum_le : ∑ x : ↥S_E, ((H x).ncard : ℝ) ≤ (S_E.card : ℝ) * C₁ := by
    calc ∑ x : ↥S_E, ((H x).ncard : ℝ)
      _ ≤ ∑ _x : ↥S_E, C₁ := Finset.sum_le_sum fun x _ ↦ (hH_card x).le
      _ = (S_E.card : ℝ) * C₁ := by simp
  have hSE_eq : (S_E.card : ℝ) = (E.ncard : ℝ) := by
    exact_mod_cast (Set.ncard_eq_toFinset_card E hE_fin).symm
  calc (F.ncard : ℝ)
    _ ≤ (S_E.card : ℝ) * C₁ := hle_real.trans hsum_le
    _ = (E.ncard : ℝ) * C₁ := by rw [hSE_eq]
    _ < C_E * C₁ := mul_lt_mul_of_pos_right hE_card hC₁

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- Every `0`-Ahlfors–David regular set with constant `C` is finite and has cardinality strictly
below `C`. -/
lemma finite_and_ncard_lt_of_isADRWith_zero {C : ℝ} {E : Set X}
    (h : IsADRWith 0 C E) : E.Finite ∧ (E.ncard : ℝ) < C := by
  obtain ⟨x₀, hx₀⟩ := h.nonempty
  have hC_pos : 0 < C := h.C_pos
  have hfin_bound : ∀ S : Finset X, (S : Set X) ⊆ E → (S.card : ℝ) < C := by
    intro S hSE
    let R : ℝ := 1 + ∑ y ∈ S, dist y x₀
    have hR_pos : 0 < R := by
      have hsum : 0 ≤ ∑ y ∈ S, dist y x₀ := Finset.sum_nonneg fun _ _ ↦ dist_nonneg
      linarith
    have hsub : (S : Set X) ⊆ E ∩ Metric.ball x₀ R := by
      intro y hy
      refine ⟨hSE hy, Metric.mem_ball.mpr ?_⟩
      have hle : dist y x₀ ≤ ∑ z ∈ S, dist z x₀ :=
        Finset.single_le_sum (f := fun z ↦ dist z x₀) (fun _ _ ↦ dist_nonneg) hy
      dsimp only [R]
      linarith
    have hlt : (S.card : ℝ≥0∞) < ENNReal.ofReal C := by
      calc (S.card : ℝ≥0∞)
        _ = Measure.count (S : Set X) := by simp
        _ ≤ Measure.count (E ∩ Metric.ball x₀ R) := measure_mono hsub
        _ = μH[(0 : ℝ)] (E ∩ Metric.ball x₀ R) := by rw [TauCeti.hausdorffMeasure_zero_eq_count]
        _ < ENNReal.ofReal (C * R ^ (0 : ℝ)) := h.hausdorffMeasure_inter_ball_lt hx₀ hR_pos
        _ = ENNReal.ofReal C := by simp
    have hcast : (S.card : ℝ≥0∞) = ENNReal.ofReal (S.card : ℝ) := by simp
    rw [hcast] at hlt
    exact (ENNReal.ofReal_lt_ofReal_iff hC_pos).mp hlt
  have hfin : E.Finite := by
    by_contra hinf
    obtain ⟨S, hSE, hcard⟩ := Set.Infinite.exists_subset_card_eq hinf (Nat.ceil C + 1)
    have hlt := hfin_bound S hSE
    have hle : C ≤ (Nat.ceil C : ℝ) := Nat.le_ceil C
    have hcard_cast : (S.card : ℝ) = (Nat.ceil C : ℝ) + 1 := by exact_mod_cast hcard
    linarith
  refine ⟨hfin, ?_⟩
  have hlt := hfin_bound hfin.toFinset (by simp)
  rwa [Set.ncard_eq_toFinset_card E hfin]

/-- **Zero-dimensional Big-Pieces superset theorem**: every set `E` belonging to
`bigPiecesWith 0 C_E θ₁ (bigPiecesWith 0 C₁ θ₂ ℱ)` admits a finite Ahlfors–David regular superset
`F ⊇ E` belonging to
`bigPiecesWith 0 (boundedCoronaADRConst 0 C_E θ₁ C₁) (boundedCoronaBPConst 0 C_E θ₁ C₁ θ₂) ℱ`. -/
theorem exists_superset_bigPiecesWith_zero
    {C_E θ₁ C₁ θ₂ : ℝ} {ℱ : Set (Set X)} {E : Set X}
    (hE : E ∈ bigPiecesWith 0 C_E θ₁ (bigPiecesWith 0 C₁ θ₂ ℱ)) :
    ∃ F : Set X, E ⊆ F ∧
      F ∈ bigPiecesWith 0 (boundedCoronaADRConst 0 C_E θ₁ C₁)
        (boundedCoronaBPConst 0 C_E θ₁ C₁ θ₂) ℱ := by
  classical
  rcases mem_bigPiecesWith_iff.mp hE with ⟨hE_adr, hE_bp⟩
  have hCE : 1 < C_E := hE_adr.one_lt_C
  have hθ₁ : 0 < θ₁ := hE_bp.θ_pos
  obtain ⟨hE_fin, hE_card⟩ := finite_and_ncard_lt_of_isADRWith_zero hE_adr
  let S_E : Finset X := hE_fin.toFinset
  have hpick_H : ∀ x : X, x ∈ S_E → ∃ H ∈ bigPiecesWith 0 C₁ θ₂ ℱ, x ∈ H := by
    intro x hx_fin
    have hx : x ∈ E := hE_fin.mem_toFinset.mp hx_fin
    obtain ⟨Rx, hRx_pos, hRx_eq⟩ := exists_ball_inter_eq_singleton_of_finite hE_fin hx
    obtain ⟨H, hH_mem, hH_meas⟩ := (hasBigPiecesWith_iff.mp hE_bp).2 x hx Rx hRx_pos
    refine ⟨H, hH_mem, ?_⟩
    have hpos : 0 < μH[(0 : ℝ)] (Metric.ball x Rx ∩ E ∩ H) := by
      have h1 : μH[(0 : ℝ)] (Metric.ball x Rx ∩ E) = 1 := by
        rw [hRx_eq, TauCeti.hausdorffMeasure_zero_eq_count, Measure.count_singleton]
      rw [h1, mul_one] at hH_meas
      exact (ENNReal.ofReal_pos.mpr hθ₁).trans_le hH_meas
    rcases nonempty_of_measure_ne_zero hpos.ne' with ⟨y, hyE, hyH⟩
    rw [hRx_eq, mem_singleton_iff] at hyE
    rwa [← hyE]
  choose H hH_mem hx_in_H using fun x : ↥S_E ↦ hpick_H x.1 x.2
  obtain ⟨x₀, hx₀⟩ := hE_adr.nonempty
  rcases mem_bigPiecesWith_iff.mp (hH_mem ⟨x₀, hE_fin.mem_toFinset.mpr hx₀⟩) with
    ⟨hH₀_adr, hH₀_bp⟩
  have hC₁ : 1 < C₁ := hH₀_adr.one_lt_C
  have hθ₂ : 0 < θ₂ := hH₀_bp.θ_pos
  let F : Set X := ⋃ x : ↥S_E, H x
  have hEF : E ⊆ F := fun x hx ↦
    mem_iUnion.mpr ⟨⟨x, hE_fin.mem_toFinset.mpr hx⟩, hx_in_H ⟨x, hE_fin.mem_toFinset.mpr hx⟩⟩
  have hH_fin : ∀ x : ↥S_E, (H x).Finite := fun x ↦
    (finite_and_ncard_lt_of_isADRWith_zero (mem_bigPiecesWith_iff.mp (hH_mem x)).1).1
  have hH_card : ∀ x : ↥S_E, ((H x).ncard : ℝ) < C₁ := fun x ↦
    (finite_and_ncard_lt_of_isADRWith_zero (mem_bigPiecesWith_iff.mp (hH_mem x)).1).2
  have hF_fin : F.Finite := Set.finite_iUnion hH_fin
  have hF_card_lt : (F.ncard : ℝ) < C_E * C₁ :=
    zeroDim_union_ncard_lt hE_fin hE_card hH_fin hH_card (zero_lt_one.trans hC₁)
  have hCF_eq : boundedCoronaADRConst 0 C_E θ₁ C₁ = C_E * C₁ := by
    rw [boundedCoronaADRConst_def]; simp only [ite_true]
  have hθF_eq : boundedCoronaBPConst 0 C_E θ₁ C₁ θ₂ = min 1 (min θ₁ θ₂) / (C_E * C₁) := by
    rw [boundedCoronaBPConst_def]; simp only [ite_true]
  refine ⟨F, hEF, mem_bigPiecesWith_iff.mpr ⟨?_, ?_⟩⟩
  · rw [isADRWith_iff, hCF_eq]
    refine ⟨hF_fin.isClosed, hE_adr.nontrivial.mono hEF, by nlinarith, ?_, ?_⟩
    · intro z hz r hr _
      rw [TauCeti.hausdorffMeasure_zero_eq_count, Real.rpow_zero, mul_one]
      have h1 : (1 : ℝ≥0∞) ≤ Measure.count (F ∩ Metric.ball z r) :=
        (Measure.count_singleton z).symm.trans_le
          (measure_mono (singleton_subset_iff.mpr ⟨hz, Metric.mem_ball_self hr⟩))
      have hlt1 : (C_E * C₁)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by nlinarith)
      have hlt_enn : ENNReal.ofReal (C_E * C₁)⁻¹ < 1 := by
        simpa using (ENNReal.ofReal_lt_ofReal_iff one_pos).mpr hlt1
      exact hlt_enn.trans_le h1
    · intro z _ r _
      rw [TauCeti.hausdorffMeasure_zero_eq_count, Real.rpow_zero, mul_one]
      calc Measure.count (F ∩ Metric.ball z r)
        _ ≤ Measure.count F := measure_mono inter_subset_left
        _ = ENNReal.ofReal (F.ncard : ℝ) := by
          rw [Measure.count_apply_finite F hF_fin, Set.ncard_eq_toFinset_card F hF_fin]; simp
        _ < ENNReal.ofReal (C_E * C₁) :=
          (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hF_card_lt
  · rw [hasBigPiecesWith_iff]
    refine ⟨boundedCoronaBPConst_pos hCE hθ₁ hC₁ hθ₂, fun z hz R hR ↦ ?_⟩
    rw [hθF_eq]
    rcases mem_iUnion.mp hz with ⟨x, hzx⟩
    obtain ⟨Rz, hRz_pos, hRz_eq⟩ := exists_ball_inter_eq_singleton_of_finite (hH_fin x) hzx
    obtain ⟨G, hG_mem, hG_meas⟩ :=
      (hasBigPiecesWith_iff.mp (mem_bigPiecesWith_iff.mp (hH_mem x)).2).2 z hzx Rz hRz_pos
    have hzG : z ∈ G := by
      have hpos : 0 < μH[(0 : ℝ)] (Metric.ball z Rz ∩ H x ∩ G) := by
        have h1 : μH[(0 : ℝ)] (Metric.ball z Rz ∩ H x) = 1 := by
          rw [hRz_eq, TauCeti.hausdorffMeasure_zero_eq_count, Measure.count_singleton]
        rw [h1, mul_one] at hG_meas
        exact (ENNReal.ofReal_pos.mpr hθ₂).trans_le hG_meas
      rcases nonempty_of_measure_ne_zero hpos.ne' with ⟨w, hwH, hwG⟩
      rw [hRz_eq, mem_singleton_iff] at hwH
      rwa [← hwH]
    refine ⟨G, hG_mem, ?_⟩
    rw [TauCeti.hausdorffMeasure_zero_eq_count]
    have h_rhs : (1 : ℝ≥0∞) ≤ Measure.count (Metric.ball z R ∩ F ∩ G) :=
      (Measure.count_singleton z).symm.trans_le
        (measure_mono (singleton_subset_iff.mpr ⟨⟨Metric.mem_ball_self hR, hz⟩, hzG⟩))
    have h_lhs1 : Measure.count (Metric.ball z R ∩ F) ≤ ENNReal.ofReal (C_E * C₁) := by
      calc Measure.count (Metric.ball z R ∩ F)
        _ ≤ Measure.count F := measure_mono inter_subset_right
        _ = ENNReal.ofReal (F.ncard : ℝ) := by
          rw [Measure.count_apply_finite F hF_fin, Set.ncard_eq_toFinset_card F hF_fin]; simp
        _ ≤ ENNReal.ofReal (C_E * C₁) := ENNReal.ofReal_le_ofReal hF_card_lt.le
    have hmin_pos : 0 < min 1 (min θ₁ θ₂) := lt_min one_pos (lt_min hθ₁ hθ₂)
    have hprod : min 1 (min θ₁ θ₂) / (C_E * C₁) * (C_E * C₁) ≤ 1 := by
      rw [div_mul_cancel₀ _ (by positivity)]
      exact min_le_left _ _
    calc ENNReal.ofReal (min 1 (min θ₁ θ₂) / (C_E * C₁)) * Measure.count (Metric.ball z R ∩ F)
      _ ≤ ENNReal.ofReal (min 1 (min θ₁ θ₂) / (C_E * C₁)) * ENNReal.ofReal (C_E * C₁) :=
        mul_le_mul_of_nonneg_left h_lhs1 bot_le
      _ = ENNReal.ofReal (min 1 (min θ₁ θ₂) / (C_E * C₁) * (C_E * C₁)) :=
        (ENNReal.ofReal_mul (by positivity)).symm
      _ ≤ ENNReal.ofReal 1 := ENNReal.ofReal_le_ofReal hprod
      _ = 1 := ENNReal.ofReal_one
      _ ≤ Measure.count (Metric.ball z R ∩ F ∩ G) := h_rhs

end ZeroDim

section PosDim

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

omit [MeasurableSpace X] [BorelSpace X] in
private lemma ofReal_lt_ediam_of_lt_diam {S : Set X} (hbd : Bornology.IsBounded S)
    (hpos : 0 < Metric.diam S) {r : ℝ} (hr : r < Metric.diam S) :
    ENNReal.ofReal r < Metric.ediam S := by
  have hediam : Metric.ediam S = ENNReal.ofReal (Metric.diam S) :=
    (ENNReal.ofReal_toReal hbd.ediam_ne_top).symm
  rw [hediam]
  exact (ENNReal.ofReal_lt_ofReal_iff hpos).mpr hr

/-- The bounded-case corona superset
`E ∪ ⋃ q ∈ dyadicCoronaCubes T hk hE, dyadicCoronaPiece T hk hE q`. -/
private noncomputable def dyadicCoronaSuperset
    {k C_E θ₁ C₁ θ₂ : ℝ} {ℱ : Set (Set X)} {E : Set X}
    (T : Metric.DyadicCubeTree E) (hk : 0 < k)
    (hE : E ∈ bigPiecesWith k C_E θ₁ (bigPiecesWith k C₁ θ₂ ℱ)) : Set X :=
  E ∪ ⋃ q ∈ dyadicCoronaCubes T hk hE, dyadicCoronaPiece T hk hE q

/-- Every point of `dyadicCoronaSuperset` lies within `(13 / 60) * Metric.diam E` of some point of
`E`, hence at infimum distance `≤ (1 / 3) * Metric.diam E` from `E`. -/
private lemma dist_to_E_le_of_mem_superset
    {k C_E θ₁ C₁ θ₂ : ℝ} {ℱ : Set (Set X)} {E : Set X}
    (T : Metric.DyadicCubeTree E) (hk : 0 < k)
    (hE : E ∈ bigPiecesWith k C_E θ₁ (bigPiecesWith k C₁ θ₂ ℱ))
    (hbase : T.baseScale = 2 * Metric.diam E)
    {x : X} (hx : x ∈ dyadicCoronaSuperset T hk hE) :
    ∃ z ∈ E, dist x z ≤ (13 / 60) * Metric.diam E := by
  rcases hx with hxE | hxU
  · refine ⟨x, hxE, ?_⟩
    rw [dist_self]
    exact mul_nonneg (by norm_num) Metric.diam_nonneg
  · rcases mem_iUnion₂.mp hxU with ⟨q, hq, hxq⟩
    have hqc : q.2 ∈ T.centers q.1 := centers_mem_of_mem_dyadicCoronaCubes T hk hE hq
    refine ⟨q.2, T.centers_subset q.1 hqc, ?_⟩
    have hxb : dist x q.2 < (13 / 120) * T.scale q.1 :=
      Metric.mem_ball.mp (dyadicCoronaPiece_subset_ball T hk hE q hxq)
    have hs : T.scale q.1 ≤ 2 * Metric.diam E := by
      calc T.scale q.1
        _ ≤ T.scale 0 := T.scale_anti (Nat.zero_le q.1)
        _ = 2 * Metric.diam E := by rw [T.scale_zero, hbase]
    linarith

private lemma infDist_le_third_diam_of_mem_superset
    {k C_E θ₁ C₁ θ₂ : ℝ} {ℱ : Set (Set X)} {E : Set X}
    (T : Metric.DyadicCubeTree E) (hk : 0 < k)
    (hE : E ∈ bigPiecesWith k C_E θ₁ (bigPiecesWith k C₁ θ₂ ℱ))
    (hbase : T.baseScale = 2 * Metric.diam E)
    {x : X} (hx : x ∈ dyadicCoronaSuperset T hk hE) :
    Metric.infDist x E ≤ (1 / 3) * Metric.diam E := by
  obtain ⟨z, hzE, hxz⟩ := dist_to_E_le_of_mem_superset T hk hE hbase hx
  have hle := (Metric.infDist_le_dist_of_mem hzE).trans hxz
  linarith [Metric.diam_nonneg (s := E)]

private lemma isBounded_and_diam_le_superset
    {k C_E θ₁ C₁ θ₂ : ℝ} {ℱ : Set (Set X)} {E : Set X}
    (T : Metric.DyadicCubeTree E) (hk : 0 < k)
    (hE : E ∈ bigPiecesWith k C_E θ₁ (bigPiecesWith k C₁ θ₂ ℱ))
    (hbd : Bornology.IsBounded E) (hbase : T.baseScale = 2 * Metric.diam E) :
    Bornology.IsBounded (dyadicCoronaSuperset T hk hE) ∧
      Metric.diam (dyadicCoronaSuperset T hk hE) ≤ (43 / 30) * Metric.diam E := by
  have hF_ne : (dyadicCoronaSuperset T hk hE).Nonempty :=
    (mem_bigPiecesWith_iff.mp hE).1.nonempty.mono subset_union_left
  have hdist : ∀ x ∈ dyadicCoronaSuperset T hk hE, ∀ y ∈ dyadicCoronaSuperset T hk hE,
      dist x y ≤ (43 / 30) * Metric.diam E := by
    intro x hx y hy
    obtain ⟨zx, hzx, hxx⟩ := dist_to_E_le_of_mem_superset T hk hE hbase hx
    obtain ⟨zy, hzy, hyy⟩ := dist_to_E_le_of_mem_superset T hk hE hbase hy
    have hzxy : dist zx zy ≤ Metric.diam E := Metric.dist_le_diam_of_mem hbd hzx hzy
    have htri : dist x y ≤ dist x zx + dist zx zy + dist zy y := dist_triangle4 x zx zy y
    rw [dist_comm zy y] at htri
    linarith
  refine ⟨Metric.isBounded_iff.mpr ⟨(43 / 30) * Metric.diam E, hdist⟩, ?_⟩
  exact Metric.diam_le_of_forall_dist_le
    (mul_nonneg (by norm_num) Metric.diam_nonneg) hdist

/-- `dyadicCoronaSuperset T hk hE` is closed. -/
private lemma isClosed_dyadicCoronaSuperset
    {k C_E θ₁ C₁ θ₂ : ℝ} {ℱ : Set (Set X)} {E : Set X}
    (T : Metric.DyadicCubeTree E) (hk : 0 < k)
    (hE : E ∈ bigPiecesWith k C_E θ₁ (bigPiecesWith k C₁ θ₂ ℱ)) :
    IsClosed (dyadicCoronaSuperset T hk hE) := by
  classical
  rcases mem_bigPiecesWith_iff.mp hE with ⟨hE_adr, -⟩
  rw [← closure_subset_iff_isClosed]
  intro x hx_cl
  by_cases hxE : x ∈ E
  · exact subset_union_left hxE
  · right
    have hx_clU : x ∈ closure (⋃ q ∈ dyadicCoronaCubes T hk hE, dyadicCoronaPiece T hk hE q) := by
      change x ∈ closure (dyadicCoronaSuperset T hk hE) at hx_cl
      rw [dyadicCoronaSuperset, closure_union, hE_adr.isClosed.closure_eq] at hx_cl
      exact hx_cl.resolve_left hxE
    have hd_pos : 0 < Metric.infDist x E :=
      (hE_adr.isClosed.notMem_iff_infDist_pos hE_adr.nonempty).mp hxE
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp T.tendsto_scale_zero)
      ((60 / 13 : ℝ) * Metric.infDist x E) (by positivity)
    have hscale_lt : ∀ n ≥ N, T.scale n < (60 / 13 : ℝ) * Metric.infDist x E := by
      intro n hn
      have h := hN n hn
      rw [Real.dist_eq, sub_zero, abs_of_pos (T.scale_pos n)] at h
      exact h
    let Sfin : Finset (ℕ × X) :=
      ((Finset.range N).biUnion fun n ↦ (T.centers n).image fun z ↦ (n, z)).filter
        fun q ↦ q ∈ dyadicCoronaCubes T hk hE
    let U_S : Set X := ⋃ q ∈ Sfin, dyadicCoronaPiece T hk hE q
    have hUS_closed : IsClosed U_S :=
      Sfin.finite_toSet.isClosed_biUnion fun q _ ↦ isClosed_dyadicCoronaPiece T hk hE q
    have hUS_sub : U_S ⊆ ⋃ q ∈ dyadicCoronaCubes T hk hE, dyadicCoronaPiece T hk hE q :=
      iUnion₂_subset fun q hq ↦ subset_iUnion₂_of_subset q (Finset.mem_filter.mp hq).2 Subset.rfl
    have hinter_sub :
        (⋃ q ∈ dyadicCoronaCubes T hk hE, dyadicCoronaPiece T hk hE q) ∩
          Metric.ball x (Metric.infDist x E / 2) ⊆ U_S := by
      intro y ⟨hyU, hyB⟩
      rcases mem_iUnion₂.mp hyU with ⟨q, hq, hyq⟩
      have hqc : q.2 ∈ T.centers q.1 := centers_mem_of_mem_dyadicCoronaCubes T hk hE hq
      have hq2E : q.2 ∈ E := T.centers_subset q.1 hqc
      have hd_le : Metric.infDist x E ≤ dist x q.2 := Metric.infDist_le_dist_of_mem hq2E
      have hxy : dist y x < Metric.infDist x E / 2 := Metric.mem_ball.mp hyB
      have hyq2 : dist y q.2 < (13 / 120) * T.scale q.1 :=
        Metric.mem_ball.mp (dyadicCoronaPiece_subset_ball T hk hE q hyq)
      have htri : dist x q.2 ≤ dist x y + dist y q.2 := dist_triangle x y q.2
      rw [dist_comm x y] at htri
      have hscale_gt : (60 / 13 : ℝ) * Metric.infDist x E < T.scale q.1 := by linarith
      have hq1_lt : q.1 < N := by
        by_contra hge
        push Not at hge
        linarith [hscale_lt q.1 hge]
      refine mem_iUnion₂.mpr ⟨q, Finset.mem_filter.mpr ⟨?_, hq⟩, hyq⟩
      exact Finset.mem_biUnion.mpr ⟨q.1, Finset.mem_range.mpr hq1_lt,
        Finset.mem_image.mpr ⟨q.2, hqc, rfl⟩⟩
    have hx_clUS : x ∈ closure U_S := by
      rw [Metric.mem_closure_iff] at hx_clU ⊢
      intro ε hε
      let r : ℝ := min ε (Metric.infDist x E / 2)
      obtain ⟨y, hyU, hyx⟩ := hx_clU r (lt_min hε (half_pos hd_pos))
      have hyB : y ∈ Metric.ball x (Metric.infDist x E / 2) := by
        rw [Metric.mem_ball, dist_comm]
        exact hyx.trans_le (min_le_right _ _)
      have hyε : dist x y < ε := hyx.trans_le (min_le_left _ _)
      exact ⟨y, hinter_sub ⟨hyU, hyB⟩, hyε⟩
    rw [hUS_closed.closure_eq] at hx_clUS
    exact hUS_sub hx_clUS

/-- The complement of the union of all corona pieces inside `E` has `μH[k]`-measure zero. -/
private lemma hausdorffMeasure_E_diff_pieces_eq_zero
    {k C_E θ₁ C₁ θ₂ : ℝ} {ℱ : Set (Set X)} {E : Set X}
    (T : Metric.DyadicCubeTree E) (hk : 0 < k)
    (hE : E ∈ bigPiecesWith k C_E θ₁ (bigPiecesWith k C₁ θ₂ ℱ))
    (hbd : Bornology.IsBounded E) (hbase : T.baseScale = 2 * Metric.diam E)
    (hinner : T.innerConst = 1 / 3) (houter : T.outerConst = 2) :
    μH[k] (E \ ⋃ q ∈ dyadicCoronaCubes T hk hE, dyadicCoronaPiece T hk hE q) = 0 := by
  rcases mem_bigPiecesWith_iff.mp hE with ⟨hE_adr, hE_bp⟩
  let c₀ : ℝ := min (1 / 2) (θ₁ / (C_E ^ 2 * (24 : ℝ) ^ k))
  have hCE_pos : 0 < C_E := hE_adr.C_pos
  have hθ₁_pos : 0 < θ₁ := hE_bp.θ_pos
  have h24_pos : 0 < (24 : ℝ) ^ k := Real.rpow_pos_of_pos (by norm_num) k
  have hc₀_pos : 0 < c₀ := lt_min (by positivity) (by positivity)
  have hc₀_le : c₀ ≤ 1 / 2 := min_le_left _ _
  have h1mc₀_nonneg : 0 ≤ 1 - c₀ := by linarith
  have h1mc₀_lt_one : 1 - c₀ < 1 := by linarith
  have hle_m : ∀ m : ℕ,
      μH[k] (E \ ⋃ q ∈ dyadicCoronaCubes T hk hE, dyadicCoronaPiece T hk hE q) ≤
        ENNReal.ofReal ((1 - c₀) ^ m) * μH[k] E := by
    intro m
    have hsub : E \ ⋃ q ∈ dyadicCoronaCubes T hk hE, dyadicCoronaPiece T hk hE q ⊆
        E \ ⋃ j ∈ Finset.range m, ⋃ q ∈ dyadicCoronaStage T hk hE j,
          dyadicCoronaPiece T hk hE q := by
      refine sdiff_subset_sdiff_right (iUnion₂_subset fun j _ ↦ iUnion₂_subset fun q hq ↦ ?_)
      exact subset_iUnion₂_of_subset q (mem_iUnion.mpr ⟨j, hq⟩) Subset.rfl
    exact (measure_mono hsub).trans
      (residual_dyadicCoronaStage_le T hk hE hbd hbase hinner houter m).2
  have hpow_lim : Tendsto (fun m : ℕ ↦ (1 - c₀) ^ m) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one h1mc₀_nonneg h1mc₀_lt_one
  have h_enn_lim :
      Tendsto (fun m : ℕ ↦ ENNReal.ofReal ((1 - c₀) ^ m) * μH[k] E) atTop (𝓝 0) := by
    have h1 : Tendsto (fun m : ℕ ↦ ENNReal.ofReal ((1 - c₀) ^ m)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, ENNReal.ofReal_zero] using
        ENNReal.continuous_ofReal.continuousAt.tendsto.comp hpow_lim
    have hE_ne_top : μH[k] E ≠ ⊤ := (hE_adr.hausdorffMeasure_lt_top_of_isBounded hbd).ne
    simpa only [zero_mul] using ENNReal.Tendsto.mul_const h1 (Or.inr hE_ne_top)
  exact le_bot_iff.mp (ge_of_tendsto h_enn_lim (Eventually.of_forall hle_m))

/-- Every point of `dyadicCoronaSuperset` can be approximated arbitrarily closely by a point in
some corona piece. -/
private lemma exists_mem_piece_ball_of_mem_superset
    {k C_E θ₁ C₁ θ₂ : ℝ} {ℱ : Set (Set X)} {E : Set X}
    (T : Metric.DyadicCubeTree E) (hk : 0 < k)
    (hE : E ∈ bigPiecesWith k C_E θ₁ (bigPiecesWith k C₁ θ₂ ℱ))
    (hbd : Bornology.IsBounded E) (hbase : T.baseScale = 2 * Metric.diam E)
    (hinner : T.innerConst = 1 / 3) (houter : T.outerConst = 2)
    {x : X} (hx : x ∈ dyadicCoronaSuperset T hk hE) {r : ℝ} (hr : 0 < r) :
    ∃ q ∈ dyadicCoronaCubes T hk hE, ∃ x' ∈ dyadicCoronaPiece T hk hE q, dist x' x < r := by
  rcases hx with hxE | hxU
  · rcases mem_bigPiecesWith_iff.mp hE with ⟨hE_adr, -⟩
    let U : Set X := ⋃ q ∈ dyadicCoronaCubes T hk hE, dyadicCoronaPiece T hk hE q
    have hpos : 0 < μH[k] (E ∩ Metric.ball x r) := hE_adr.hausdorffMeasure_inter_ball_pos hxE hr
    have hnull : μH[k] (E \ U) = 0 :=
      hausdorffMeasure_E_diff_pieces_eq_zero T hk hE hbd hbase hinner houter
    have hsub : E ∩ Metric.ball x r ⊆ (U ∩ Metric.ball x r) ∪ (E \ U) := by
      intro z ⟨hzE, hzb⟩
      by_cases hzU : z ∈ U
      · exact Or.inl ⟨hzU, hzb⟩
      · exact Or.inr ⟨hzE, hzU⟩
    have hle : μH[k] (E ∩ Metric.ball x r) ≤ μH[k] (U ∩ Metric.ball x r) := by
      calc μH[k] (E ∩ Metric.ball x r)
        _ ≤ μH[k] ((U ∩ Metric.ball x r) ∪ (E \ U)) := measure_mono hsub
        _ ≤ μH[k] (U ∩ Metric.ball x r) + μH[k] (E \ U) := measure_union_le _ _
        _ = μH[k] (U ∩ Metric.ball x r) := by rw [hnull, add_zero]
    obtain ⟨x', hx'U, hx'b⟩ := nonempty_of_measure_ne_zero (hpos.trans_le hle).ne'
    rcases mem_iUnion₂.mp hx'U with ⟨q, hq, hx'q⟩
    exact ⟨q, hq, x', hx'q, Metric.mem_ball.mp hx'b⟩
  · rcases mem_iUnion₂.mp hxU with ⟨q, hq, hxq⟩
    exact ⟨q, hq, x, hxq, by rwa [dist_self]⟩

/-- Lower Hausdorff measure bound on a single corona piece in terms of its cube scale `T.scale q.1`.
-/
private lemma hausdorffMeasure_dyadicCoronaPiece_ge_scale
    {k C_E θ₁ C₁ θ₂ : ℝ} {ℱ : Set (Set X)} {E : Set X}
    (T : Metric.DyadicCubeTree E) (hk : 0 < k)
    (hE : E ∈ bigPiecesWith k C_E θ₁ (bigPiecesWith k C₁ θ₂ ℱ))
    (hbd : Bornology.IsBounded E) (hbase : T.baseScale = 2 * Metric.diam E)
    {q : ℕ × X} (hq : q ∈ dyadicCoronaCubes T hk hE) :
    ENNReal.ofReal ((θ₁ / (C_E * extensionADRConst k C₁ 20 ^ 2 * (24 : ℝ) ^ k)) *
      T.scale q.1 ^ k) ≤ μH[k] (dyadicCoronaPiece T hk hE q) := by
  rcases mem_bigPiecesWith_iff.mp hE with ⟨hE_adr, hE_bp⟩
  have hqc : q.2 ∈ T.centers q.1 := centers_mem_of_mem_dyadicCoronaCubes T hk hE hq
  let Fq : Set X := dyadicCoronaPiece T hk hE q
  let C' : ℝ := extensionADRConst k C₁ 20
  have hFq_adr : IsADRWith k C' Fq :=
    (mem_bigPiecesWith_iff.mp (dyadicCoronaPiece_mem_bigPiecesWith T hk hE hqc)).1
  have hFq_bd : Bornology.IsBounded Fq := isBounded_dyadicCoronaPiece T hk hE q
  have hd_pos : 0 < Metric.diam Fq := hFq_adr.diam_pos hFq_bd
  obtain ⟨y, hy⟩ := hFq_adr.nonempty
  have hd2_ediam : ENNReal.ofReal (Metric.diam Fq / 2) < Metric.ediam Fq :=
    ofReal_lt_ediam_of_lt_diam hFq_bd hd_pos (half_lt_self hd_pos)
  have hlow_Fq : ENNReal.ofReal (C'⁻¹ * (Metric.diam Fq / 2) ^ k) ≤ μH[k] Fq :=
    (hFq_adr.lt_hausdorffMeasure_inter_ball hy (half_pos hd_pos) hd2_ediam).le.trans
      (measure_mono inter_subset_left)
  have hdiam_pow := diam_dyadicCoronaPiece_rpow_ge T hk hE hbd hbase hqc
  have hCE_pos : 0 < C_E := hE_adr.C_pos
  have hC'_pos : 0 < C' := hFq_adr.C_pos
  have hθ₁_pos : 0 < θ₁ := hE_bp.θ_pos
  have hs_pos : 0 < T.scale q.1 := T.scale_pos q.1
  have halg : (θ₁ / (C_E * C' ^ 2 * (24 : ℝ) ^ k)) * T.scale q.1 ^ k ≤
      C'⁻¹ * (Metric.diam Fq / 2) ^ k := by
    have hpow2 : (Metric.diam Fq / 2) ^ k = ((1 / 2 : ℝ) ^ k) * Metric.diam Fq ^ k := by
      rw [← Real.mul_rpow (by positivity) hd_pos.le]
      congr 1
      ring
    have hpow12 : (T.scale q.1 / 12) ^ k = ((1 / 12 : ℝ) ^ k) * T.scale q.1 ^ k := by
      rw [← Real.mul_rpow (by positivity) hs_pos.le]
      congr 1
      ring
    have hpow24 : (24 : ℝ) ^ k = ((1 / 2 : ℝ) ^ k * (1 / 12 : ℝ) ^ k)⁻¹ := by
      rw [← Real.mul_rpow (by positivity) (by positivity), ← Real.inv_rpow (by positivity)]
      congr 1
      norm_num
    have hmul : C'⁻¹ * ((1 / 2 : ℝ) ^ k * ((T.scale q.1 / 12) ^ k * (θ₁ / (C_E * C')))) ≤
        C'⁻¹ * ((1 / 2 : ℝ) ^ k * Metric.diam Fq ^ k) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdiam_pow (by positivity))
        (inv_nonneg.mpr hC'_pos.le)
    rw [hpow2]
    refine le_trans ?_ hmul
    rw [hpow12, hpow24]
    have h12 : (0 : ℝ) < (1 / 12 : ℝ) ^ k := by positivity
    have h2 : (0 : ℝ) < (1 / 2 : ℝ) ^ k := by positivity
    exact le_of_eq (by field_simp)
  exact (ENNReal.ofReal_le_ofReal halg).trans hlow_Fq

/-- Upper Hausdorff measure bound on large-scale (`20 * R < T.scale q.1`) corona pieces meeting
`Metric.ball x R`. -/
private lemma hausdorffMeasure_largePieces_inter_ball_le
    {k C_E θ₁ C₁ θ₂ : ℝ} {ℱ : Set (Set X)} {E : Set X}
    (T : Metric.DyadicCubeTree E) (hk : 0 < k)
    (hE : E ∈ bigPiecesWith k C_E θ₁ (bigPiecesWith k C₁ θ₂ ℱ))
    (hinner : T.innerConst = 1 / 3) (x : X) {R : ℝ} (hR : 0 < R) :
    let 𝒜₁ : Set (ℕ × X) :=
      {q ∈ dyadicCoronaCubes T hk hE |
        (dyadicCoronaPiece T hk hE q ∩ Metric.ball x R).Nonempty ∧ 20 * R < T.scale q.1}
    μH[k] (⋃ q ∈ 𝒜₁, dyadicCoronaPiece T hk hE q ∩ Metric.ball x R) ≤
      ENNReal.ofReal (extensionADRConst k C₁ 20 * (2 : ℝ) ^ k * R ^ k) := by
  intro 𝒜₁
  have hsub : 𝒜₁.Subsingleton := by
    intro q₁ hq₁ q₂ hq₂
    by_contra hne
    obtain ⟨y₁, hy₁F, hy₁B⟩ := hq₁.2.1
    obtain ⟨y₂, hy₂F, hy₂B⟩ := hq₂.2.1
    have hsep := dist_gt_of_mem_dyadicCoronaPiece_ne T hk hE hinner hq₁.1 hq₂.1 hne hy₁F hy₂F
    have hmin : 2 * R < (1 / 10) * min (T.scale q₁.1) (T.scale q₂.1) := by
      have hm := lt_min hq₁.2.2 hq₂.2.2
      linarith
    have hy₁x : dist y₁ x < R := Metric.mem_ball.mp hy₁B
    have hy₂x : dist y₂ x < R := Metric.mem_ball.mp hy₂B
    have htri : dist y₁ y₂ ≤ dist y₁ x + dist x y₂ := dist_triangle y₁ x y₂
    rw [dist_comm x y₂] at htri
    linarith
  by_cases hne : (⋃ q ∈ 𝒜₁, dyadicCoronaPiece T hk hE q ∩ Metric.ball x R).Nonempty
  · obtain ⟨y, hy⟩ := hne
    rcases mem_iUnion₂.mp hy with ⟨q, hq, hyF, hyB⟩
    have hunion_eq :
        (⋃ q' ∈ 𝒜₁, dyadicCoronaPiece T hk hE q' ∩ Metric.ball x R) =
          dyadicCoronaPiece T hk hE q ∩ Metric.ball x R := by
      refine Subset.antisymm (iUnion₂_subset fun q' hq' ↦ ?_)
        (subset_iUnion₂_of_subset q hq Subset.rfl)
      rw [hsub hq' hq]
    have hqc : q.2 ∈ T.centers q.1 := centers_mem_of_mem_dyadicCoronaCubes T hk hE hq.1
    have hFq_adr := (mem_bigPiecesWith_iff.mp (dyadicCoronaPiece_mem_bigPiecesWith T hk hE hqc)).1
    have hball_sub : Metric.ball x R ⊆ Metric.ball y (2 * R) := by
      intro z hz
      rw [Metric.mem_ball] at hz hyB ⊢
      have htri : dist z y ≤ dist z x + dist x y := dist_triangle z x y
      rw [dist_comm x y] at htri
      linarith
    have h2R_pow : (2 * R) ^ k = (2 : ℝ) ^ k * R ^ k := Real.mul_rpow (by norm_num) hR.le
    calc μH[k] (⋃ q' ∈ 𝒜₁, dyadicCoronaPiece T hk hE q' ∩ Metric.ball x R)
      _ = μH[k] (dyadicCoronaPiece T hk hE q ∩ Metric.ball x R) := by rw [hunion_eq]
      _ ≤ μH[k] (dyadicCoronaPiece T hk hE q ∩ Metric.ball y (2 * R)) :=
        measure_mono (inter_subset_inter_right _ hball_sub)
      _ ≤ ENNReal.ofReal (extensionADRConst k C₁ 20 * (2 * R) ^ k) :=
        (hFq_adr.hausdorffMeasure_inter_ball_lt hyF (by positivity)).le
      _ = ENNReal.ofReal (extensionADRConst k C₁ 20 * (2 : ℝ) ^ k * R ^ k) := by
        rw [h2R_pow, mul_assoc]
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, measure_empty]
    exact bot_le

/-- Upper Hausdorff measure bound on small-scale (`T.scale q.1 ≤ 20 * R`) corona pieces meeting
`Metric.ball x R`. -/
private lemma hausdorffMeasure_smallPieces_inter_ball_le
    {k C_E θ₁ C₁ θ₂ : ℝ} {ℱ : Set (Set X)} {E : Set X}
    (T : Metric.DyadicCubeTree E) (hk : 0 < k)
    (hE : E ∈ bigPiecesWith k C_E θ₁ (bigPiecesWith k C₁ θ₂ ℱ))
    (hbd : Bornology.IsBounded E)
    (hbase : T.baseScale = 2 * Metric.diam E)
    (hinner : T.innerConst = 1 / 3) (houter : T.outerConst = 2)
    (x : X) {R : ℝ} (hR : 0 < R) :
    let 𝒜₂ : Set (ℕ × X) :=
      {q ∈ dyadicCoronaCubes T hk hE |
        (dyadicCoronaPiece T hk hE q ∩ Metric.ball x R).Nonempty ∧ T.scale q.1 ≤ 20 * R}
    μH[k] (⋃ q ∈ 𝒜₂, dyadicCoronaPiece T hk hE q ∩ Metric.ball x R) ≤
      ENNReal.ofReal (coronaDescendantConst k C_E θ₁ C₁ * C_E * (160 : ℝ) ^ k * R ^ k) := by
  intro 𝒜₂
  rcases mem_bigPiecesWith_iff.mp hE with ⟨hE_adr, -⟩
  let ℳ : Set (ℕ × X) :=
    {p ∈ 𝒜₂ | ∀ q ∈ 𝒜₂, p ∈ dyadicCoronaDescendants T hk hE q → q = p}
  have hcov : ∀ q ∈ 𝒜₂, ∃ p ∈ ℳ, q ∈ dyadicCoronaDescendants T hk hE p := by
    intro q hq
    classical
    let S : Set ℕ := {n : ℕ | ∃ p ∈ 𝒜₂, q ∈ dyadicCoronaDescendants T hk hE p ∧ p.1 = n}
    have hS_ne : S.Nonempty := ⟨q.1, q, hq, self_mem_dyadicCoronaDescendants T hk hE q, rfl⟩
    let n₀ : ℕ := Nat.find hS_ne
    obtain ⟨p₀, hp₀_𝒜₂, hq_p₀, hp₀_lvl⟩ := Nat.find_spec hS_ne
    refine ⟨p₀, ⟨hp₀_𝒜₂, fun p' hp'_𝒜₂ hp₀_p' ↦ ?_⟩, hq_p₀⟩
    have hp'_cent := centers_mem_of_mem_dyadicCoronaCubes T hk hE hp'_𝒜₂.1
    have hq_p' : q ∈ dyadicCoronaDescendants T hk hE p' :=
      dyadicCoronaDescendants_trans T hk hE hp₀_p' hq_p₀
    have hp'S : p'.1 ∈ S := ⟨p', hp'_𝒜₂, hq_p', rfl⟩
    have hmin_lvl : p₀.1 ≤ p'.1 := by
      rw [hp₀_lvl]
      exact Nat.find_min' hS_ne hp'S
    by_contra hne
    have hlt := (dyadicCoronaDescendants_props T hk hE hp'_cent hp₀_p').2.2.1 (Ne.symm hne)
    omega
  have hunion_sub :
      (⋃ q ∈ 𝒜₂, dyadicCoronaPiece T hk hE q ∩ Metric.ball x R) ⊆
        ⋃ p ∈ ℳ, ⋃ q ∈ dyadicCoronaDescendants T hk hE p, dyadicCoronaPiece T hk hE q := by
    refine iUnion₂_subset fun q hq ↦ ?_
    obtain ⟨p, hp, hqp⟩ := hcov q hq
    exact inter_subset_left.trans
      (subset_iUnion₂_of_subset p hp (subset_iUnion₂_of_subset q hqp Subset.rfl))
  have hℳ_sub : ℳ ⊆ dyadicCoronaCubes T hk hE := fun _ hp ↦ hp.1.1
  have hℳ_count : ℳ.Countable := (countable_dyadicCoronaCubes T hk hE).mono hℳ_sub
  have hℳ_disj : ℳ.PairwiseDisjoint (fun p ↦ T.cube p.1 p.2) := by
    intro p₁ hp₁ p₂ hp₂ hne
    by_contra hndisj
    rcases le_total p₁.1 p₂.1 with hle | hle
    · have hdesc := mem_dyadicCoronaDescendants_of_not_disjoint_cube T hk hE
        (hℳ_sub hp₁) (hℳ_sub hp₂) hle hndisj
      exact hne (hp₂.2 p₁ hp₁.1 hdesc)
    · have hdesc := mem_dyadicCoronaDescendants_of_not_disjoint_cube T hk hE
        (hℳ_sub hp₂) (hℳ_sub hp₁) hle (fun hd ↦ hndisj hd.symm)
      exact hne (hp₁.2 p₂ hp₂.1 hdesc).symm
  have hcube_sum :
      (∑' p : ↥ℳ, μH[k] (T.cube p.1.1 p.1.2)) = μH[k] (⋃ p ∈ ℳ, T.cube p.1 p.2) :=
    (measure_biUnion hℳ_count hℳ_disj fun p hp ↦
      T.measurableSet_cube (centers_mem_of_mem_dyadicCoronaCubes T hk hE (hℳ_sub hp))).symm
  have hcube_union_le :
      μH[k] (⋃ p ∈ ℳ, T.cube p.1 p.2) ≤ ENNReal.ofReal (C_E * (160 * R) ^ k) := by
    by_cases hℳ_ne : ℳ.Nonempty
    · obtain ⟨q₀, hq₀⟩ := hℳ_ne
      have hq₀c := centers_mem_of_mem_dyadicCoronaCubes T hk hE (hℳ_sub hq₀)
      have hball80 : ∀ p ∈ ℳ, ∀ y ∈ T.cube p.1 p.2, dist y x < 80 * R := by
        intro p hp y hy
        obtain ⟨w, hwF, hwB⟩ := hp.1.2.1
        have hpc := centers_mem_of_mem_dyadicCoronaCubes T hk hE (hℳ_sub hp)
        have hscale_le : T.scale p.1 ≤ 20 * R := hp.1.2.2
        have hyp : dist y p.2 < 2 * T.scale p.1 := by
          have h := T.cube_subset_ball p.1 p.2 hpc hy
          rw [houter, mul_assoc, ← T.scale_def] at h
          exact Metric.mem_ball.mp h.1
        have hwp : dist w p.2 < (13 / 120) * T.scale p.1 :=
          Metric.mem_ball.mp (dyadicCoronaPiece_subset_ball T hk hE p hwF)
        have hwx : dist w x < R := Metric.mem_ball.mp hwB
        have htri1 : dist y x ≤ dist y w + dist w x := dist_triangle y w x
        have htri2 : dist y w ≤ dist y p.2 + dist p.2 w := dist_triangle y p.2 w
        rw [dist_comm p.2 w] at htri2
        linarith
      have hsub_E : (⋃ p ∈ ℳ, T.cube p.1 p.2) ⊆ E ∩ Metric.ball q₀.2 (160 * R) := by
        refine iUnion₂_subset fun p hp y hy ↦ ⟨T.cube_subset p.1 p.2
          (centers_mem_of_mem_dyadicCoronaCubes T hk hE (hℳ_sub hp)) hy, Metric.mem_ball.mpr ?_⟩
        have hyx : dist y x < 80 * R := hball80 p hp y hy
        have hq₀x : dist q₀.2 x < 80 * R := hball80 q₀ hq₀ q₀.2 (T.mem_cube_self hq₀c)
        have htri : dist y q₀.2 ≤ dist y x + dist x q₀.2 := dist_triangle y x q₀.2
        rw [dist_comm x q₀.2] at htri
        linarith
      exact (measure_mono hsub_E).trans
        (hE_adr.hausdorffMeasure_inter_ball_lt (T.centers_subset q₀.1 hq₀c) (by positivity)).le
    · rw [Set.not_nonempty_iff_eq_empty.mp hℳ_ne]
      simp
  have h160_pow : (160 * R) ^ k = (160 : ℝ) ^ k * R ^ k := Real.mul_rpow (by norm_num) hR.le
  calc μH[k] (⋃ q ∈ 𝒜₂, dyadicCoronaPiece T hk hE q ∩ Metric.ball x R)
    _ ≤ μH[k] (⋃ p ∈ ℳ, ⋃ q ∈ dyadicCoronaDescendants T hk hE p,
          dyadicCoronaPiece T hk hE q) :=
      measure_mono hunion_sub
    _ ≤ ∑' p : ↥ℳ, μH[k] (⋃ q ∈ dyadicCoronaDescendants T hk hE p.1,
          dyadicCoronaPiece T hk hE q) :=
      measure_biUnion_le _ hℳ_count _
    _ ≤ ∑' p : ↥ℳ, ENNReal.ofReal (coronaDescendantConst k C_E θ₁ C₁) *
          μH[k] (T.cube p.1.1 p.1.2) :=
      tsum_le_tsum fun p ↦ (hausdorffMeasure_biUnion_dyadicCoronaDescendants T hk hE hbd
        hbase hinner houter (hℳ_sub p.2)).2
    _ = ENNReal.ofReal (coronaDescendantConst k C_E θ₁ C₁) *
          ∑' p : ↥ℳ, μH[k] (T.cube p.1.1 p.1.2) :=
      ENNReal.tsum_mul_left
    _ = ENNReal.ofReal (coronaDescendantConst k C_E θ₁ C₁) * μH[k] (⋃ p ∈ ℳ, T.cube p.1 p.2) := by
      rw [hcube_sum]
    _ ≤ ENNReal.ofReal (coronaDescendantConst k C_E θ₁ C₁) *
          ENNReal.ofReal (C_E * (160 * R) ^ k) :=
      mul_le_mul_of_nonneg_left hcube_union_le bot_le
    _ = ENNReal.ofReal (coronaDescendantConst k C_E θ₁ C₁ * C_E * (160 : ℝ) ^ k * R ^ k) := by
      rw [← ENNReal.ofReal_mul (coronaDescendantConst_pos hE_adr.one_lt_C
        (mem_bigPiecesWith_iff.mp hE).2.θ_pos
        (inner_params_pos_of_dyadicCubeTree T hk hE).1).le, h160_pow]
      congr 1
      ring

/-- Upper Ahlfors–David regularity of `dyadicCoronaSuperset T hk hE`. -/
private lemma dyadicCoronaSuperset_upper_adr
    {k C_E θ₁ C₁ θ₂ : ℝ} {ℱ : Set (Set X)} {E : Set X}
    (T : Metric.DyadicCubeTree E) (hk : 0 < k)
    (hE : E ∈ bigPiecesWith k C_E θ₁ (bigPiecesWith k C₁ θ₂ ℱ))
    (hbd : Bornology.IsBounded E)
    (hbase : T.baseScale = 2 * Metric.diam E)
    (hinner : T.innerConst = 1 / 3) (houter : T.outerConst = 2)
    (x : X) {R : ℝ} (hR : 0 < R) :
    μH[k] (dyadicCoronaSuperset T hk hE ∩ Metric.ball x R) <
      ENNReal.ofReal (boundedCoronaADRConst k C_E θ₁ C₁ * R ^ k) := by
  rcases mem_bigPiecesWith_iff.mp hE with ⟨hE_adr, hE_bp⟩
  rcases inner_params_pos_of_dyadicCubeTree T hk hE with ⟨hC₁, -⟩
  let U : Set X := ⋃ q ∈ dyadicCoronaCubes T hk hE, dyadicCoronaPiece T hk hE q
  have hnull : μH[k] (E \ U) = 0 :=
    hausdorffMeasure_E_diff_pieces_eq_zero T hk hE hbd hbase hinner houter
  have hsub_U :
      dyadicCoronaSuperset T hk hE ∩ Metric.ball x R ⊆ (U ∩ Metric.ball x R) ∪ (E \ U) := by
    intro z ⟨hzF, hzb⟩
    rcases hzF with hzE | hzU
    · by_cases hzU : z ∈ U
      · exact Or.inl ⟨hzU, hzb⟩
      · exact Or.inr ⟨hzE, hzU⟩
    · exact Or.inl ⟨hzU, hzb⟩
  let 𝒜₁ : Set (ℕ × X) :=
    {q ∈ dyadicCoronaCubes T hk hE |
      (dyadicCoronaPiece T hk hE q ∩ Metric.ball x R).Nonempty ∧ 20 * R < T.scale q.1}
  let 𝒜₂ : Set (ℕ × X) :=
    {q ∈ dyadicCoronaCubes T hk hE |
      (dyadicCoronaPiece T hk hE q ∩ Metric.ball x R).Nonempty ∧ T.scale q.1 ≤ 20 * R}
  have hU_split : U ∩ Metric.ball x R ⊆
      (⋃ q ∈ 𝒜₁, dyadicCoronaPiece T hk hE q ∩ Metric.ball x R) ∪
        (⋃ q ∈ 𝒜₂, dyadicCoronaPiece T hk hE q ∩ Metric.ball x R) := by
    intro z ⟨hzU, hzb⟩
    rcases mem_iUnion₂.mp hzU with ⟨q, hq, hzq⟩
    by_cases hbig : 20 * R < T.scale q.1
    · exact Or.inl (mem_iUnion₂.mpr ⟨q, ⟨hq, ⟨z, hzq, hzb⟩, hbig⟩, hzq, hzb⟩)
    · push Not at hbig
      exact Or.inr (mem_iUnion₂.mpr ⟨q, ⟨hq, ⟨z, hzq, hzb⟩, hbig⟩, hzq, hzb⟩)
  have h1 := hausdorffMeasure_largePieces_inter_ball_le T hk hE hinner x hR
  have h2 := hausdorffMeasure_smallPieces_inter_ball_le T hk hE hbd hbase hinner houter x hR
  let C' : ℝ := extensionADRConst k C₁ 20
  let C_up : ℝ := C' * (2 : ℝ) ^ k + coronaDescendantConst k C_E θ₁ C₁ * C_E * (160 : ℝ) ^ k + 1
  have hC'_pos : 0 < C' := zero_lt_one.trans (one_lt_extensionADRConst hC₁)
  have hdesc_pos : 0 < coronaDescendantConst k C_E θ₁ C₁ :=
    coronaDescendantConst_pos hE_adr.one_lt_C hE_bp.θ_pos hC₁
  have hCE_pos : 0 < C_E := hE_adr.C_pos
  have hR_pow : 0 < R ^ k := Real.rpow_pos_of_pos hR k
  have hsum_le : μH[k] (dyadicCoronaSuperset T hk hE ∩ Metric.ball x R) ≤
      ENNReal.ofReal ((C' * (2 : ℝ) ^ k +
        coronaDescendantConst k C_E θ₁ C₁ * C_E * (160 : ℝ) ^ k) * R ^ k) := by
    calc μH[k] (dyadicCoronaSuperset T hk hE ∩ Metric.ball x R)
      _ ≤ μH[k] ((U ∩ Metric.ball x R) ∪ (E \ U)) := measure_mono hsub_U
      _ ≤ μH[k] (U ∩ Metric.ball x R) + μH[k] (E \ U) := measure_union_le _ _
      _ = μH[k] (U ∩ Metric.ball x R) := by rw [hnull, add_zero]
      _ ≤ μH[k] ((⋃ q ∈ 𝒜₁, dyadicCoronaPiece T hk hE q ∩ Metric.ball x R) ∪
            (⋃ q ∈ 𝒜₂, dyadicCoronaPiece T hk hE q ∩ Metric.ball x R)) :=
        measure_mono hU_split
      _ ≤ μH[k] (⋃ q ∈ 𝒜₁, dyadicCoronaPiece T hk hE q ∩ Metric.ball x R) +
            μH[k] (⋃ q ∈ 𝒜₂, dyadicCoronaPiece T hk hE q ∩ Metric.ball x R) :=
        measure_union_le _ _
      _ ≤ ENNReal.ofReal (C' * (2 : ℝ) ^ k * R ^ k) +
            ENNReal.ofReal (coronaDescendantConst k C_E θ₁ C₁ * C_E * (160 : ℝ) ^ k * R ^ k) :=
        add_le_add h1 h2
      _ = ENNReal.ofReal ((C' * (2 : ℝ) ^ k +
            coronaDescendantConst k C_E θ₁ C₁ * C_E * (160 : ℝ) ^ k) * R ^ k) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_mul]
  have hstrict :
      (C' * (2 : ℝ) ^ k + coronaDescendantConst k C_E θ₁ C₁ * C_E * (160 : ℝ) ^ k) * R ^ k <
        boundedCoronaADRConst k C_E θ₁ C₁ * R ^ k := by
    have hCF_eq : C_up < boundedCoronaADRConst k C_E θ₁ C₁ := by
      rw [boundedCoronaADRConst_def]
      simp only [hk.ne', ↓reduceIte]
      rw [pieceADRConst_eq]
      exact lt_of_le_of_lt (le_max_left _ _) (lt_add_one _)
    have hlt_const :
        C' * (2 : ℝ) ^ k + coronaDescendantConst k C_E θ₁ C₁ * C_E * (160 : ℝ) ^ k <
          boundedCoronaADRConst k C_E θ₁ C₁ := by
      linarith
    exact mul_lt_mul_of_pos_right hlt_const hR_pow
  exact hsum_le.trans_lt
    ((ENNReal.ofReal_lt_ofReal_iff (mul_pos (zero_lt_one.trans
      (one_lt_boundedCoronaADRConst hE_adr.one_lt_C hE_bp.θ_pos hC₁)) hR_pow)).mpr hstrict)

/-- Lower measure bound on `dyadicCoronaSuperset ∩ Metric.ball x R` via the scale-tailored
constant `c_low`. -/
private lemma dyadicCoronaSuperset_lower_ball_c_low
    {k C_E θ₁ C₁ θ₂ : ℝ} {ℱ : Set (Set X)} {E : Set X}
    (T : Metric.DyadicCubeTree E) (hk : 0 < k)
    (hE : E ∈ bigPiecesWith k C_E θ₁ (bigPiecesWith k C₁ θ₂ ℱ))
    (hbd : Bornology.IsBounded E) (hbase : T.baseScale = 2 * Metric.diam E)
    (hinner : T.innerConst = 1 / 3) (houter : T.outerConst = 2)
    {x : X} (hx : x ∈ dyadicCoronaSuperset T hk hE) {R : ℝ} (hR : 0 < R)
    (hRediam : ENNReal.ofReal R < Metric.ediam (dyadicCoronaSuperset T hk hE)) :
    let C' := extensionADRConst k C₁ 20
    let c_low := (1 / 2) * min (C'⁻¹ * ((1 : ℝ) / 2) ^ k)
      (min (θ₁ / (C_E * C' ^ 2 * (32 : ℝ) ^ k)) (C_E⁻¹ * ((1 : ℝ) / 4) ^ k))
    ENNReal.ofReal (c_low * R ^ k) ≤ μH[k] (dyadicCoronaSuperset T hk hE ∩ Metric.ball x R) := by
  intro C' c_low
  rcases mem_bigPiecesWith_iff.mp hE with ⟨hE_adr, hE_bp⟩
  obtain ⟨hF_bd, hF_diam_le⟩ := isBounded_and_diam_le_superset T hk hE hbd hbase
  have hR_lt_diamE : R / 4 < Metric.diam E := by
    have hedF : Metric.ediam (dyadicCoronaSuperset T hk hE) =
        ENNReal.ofReal (Metric.diam (dyadicCoronaSuperset T hk hE)) :=
      (ENNReal.ofReal_toReal hF_bd.ediam_ne_top).symm
    rw [hedF] at hRediam
    have hdiamF_pos : 0 < Metric.diam (dyadicCoronaSuperset T hk hE) :=
      (hE_adr.diam_pos hbd).trans_le (Metric.diam_mono subset_union_left hF_bd)
    have hR_lt := (ENNReal.ofReal_lt_ofReal_iff hdiamF_pos).mp hRediam
    linarith
  have hCE_pos : 0 < C_E := hE_adr.C_pos
  have hθ₁_pos : 0 < θ₁ := hE_bp.θ_pos
  obtain ⟨q, hq, x', hx'q, hx'x⟩ :=
    exists_mem_piece_ball_of_mem_superset T hk hE hbd hbase hinner houter hx (r := R / 4)
      (by positivity)
  have hqc : q.2 ∈ T.centers q.1 := centers_mem_of_mem_dyadicCoronaCubes T hk hE hq
  let Fq : Set X := dyadicCoronaPiece T hk hE q
  have hFq_adr : IsADRWith k C' Fq :=
    (mem_bigPiecesWith_iff.mp (dyadicCoronaPiece_mem_bigPiecesWith T hk hE hqc)).1
  have hC'_pos : 0 < C' := hFq_adr.C_pos
  have hFq_bd : Bornology.IsBounded Fq := isBounded_dyadicCoronaPiece T hk hE q
  have hFq_sub : Fq ⊆ dyadicCoronaSuperset T hk hE :=
    fun z hz ↦ subset_union_right (mem_iUnion₂.mpr ⟨q, hq, hz⟩)
  by_cases hdiam_q : R / 2 < Metric.diam Fq
  · have hball_sub : Metric.ball x' (R / 2) ⊆ Metric.ball x R := by
      intro z hz
      rw [Metric.mem_ball] at hz ⊢
      linarith [dist_triangle z x' x]
    have hR2_ediam : ENNReal.ofReal (R / 2) < Metric.ediam Fq :=
      ofReal_lt_ediam_of_lt_diam hFq_bd (hFq_adr.diam_pos hFq_bd) hdiam_q
    have h1 := (hFq_adr.lt_hausdorffMeasure_inter_ball hx'q (by positivity) hR2_ediam).le
    have hc_le : c_low ≤ C'⁻¹ * ((1 : ℝ) / 2) ^ k :=
      (mul_le_of_le_one_left (by positivity) (by norm_num)).trans (min_le_left _ _)
    have hR2_pow : (R / 2) ^ k = ((1 : ℝ) / 2) ^ k * R ^ k := by
      rw [← Real.mul_rpow (by positivity) hR.le]
      congr 1; ring
    calc ENNReal.ofReal (c_low * R ^ k)
      _ ≤ ENNReal.ofReal (C'⁻¹ * (R / 2) ^ k) := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [hR2_pow, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right hc_le (Real.rpow_nonneg hR.le k)
      _ ≤ μH[k] (Fq ∩ Metric.ball x' (R / 2)) := h1
      _ ≤ μH[k] (dyadicCoronaSuperset T hk hE ∩ Metric.ball x R) :=
        measure_mono (inter_subset_inter hFq_sub hball_sub)
  · push Not at hdiam_q
    have hFq_ball : Fq ⊆ dyadicCoronaSuperset T hk hE ∩ Metric.ball x R := by
      intro z hz
      refine ⟨hFq_sub hz, Metric.mem_ball.mpr ?_⟩
      have hzx' : dist z x' ≤ Metric.diam Fq := Metric.dist_le_diam_of_mem hFq_bd hz hx'q
      linarith [dist_triangle z x' x]
    by_cases hscale_q : (3 / 4) * R < T.scale q.1
    · have hFq_ge := hausdorffMeasure_dyadicCoronaPiece_ge_scale T hk hE hbd hbase hq
      have hc_le : c_low ≤ θ₁ / (C_E * C' ^ 2 * (32 : ℝ) ^ k) :=
        (mul_le_of_le_one_left (by positivity) (by norm_num)).trans
          ((min_le_right _ _).trans (min_le_left _ _))
      have h34_pow : ((3 / 4 : ℝ) * R) ^ k ≤ T.scale q.1 ^ k :=
        Real.rpow_le_rpow (by positivity) hscale_q.le hk.le
      have h32 : ((3 / 4 : ℝ) * R) ^ k / (24 : ℝ) ^ k = R ^ k / (32 : ℝ) ^ k := by
        rw [Real.mul_rpow (by positivity) hR.le, mul_div_right_comm,
          ← Real.div_rpow (by positivity) (by positivity),
          ← Real.div_rpow hR.le (by positivity), ← Real.mul_rpow (by positivity) hR.le]
        congr 1; ring
      have halg : c_low * R ^ k ≤ (θ₁ / (C_E * C' ^ 2 * (24 : ℝ) ^ k)) * T.scale q.1 ^ k := by
        calc c_low * R ^ k
          _ ≤ (θ₁ / (C_E * C' ^ 2 * (32 : ℝ) ^ k)) * R ^ k :=
            mul_le_mul_of_nonneg_right hc_le (Real.rpow_nonneg hR.le k)
          _ = (θ₁ / (C_E * C' ^ 2)) * (R ^ k / (32 : ℝ) ^ k) := by ring
          _ = (θ₁ / (C_E * C' ^ 2)) * (((3 / 4 : ℝ) * R) ^ k / (24 : ℝ) ^ k) := by rw [h32]
          _ ≤ (θ₁ / (C_E * C' ^ 2)) * (T.scale q.1 ^ k / (24 : ℝ) ^ k) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h34_pow (by positivity))
              (by positivity)
          _ = (θ₁ / (C_E * C' ^ 2 * (24 : ℝ) ^ k)) * T.scale q.1 ^ k := by ring
      exact (ENNReal.ofReal_le_ofReal halg).trans (hFq_ge.trans (measure_mono hFq_ball))
    · push Not at hscale_q
      have hq2_x : dist q.2 x < (3 / 4) * R := by
        have hx'q2 : dist x' q.2 < (13 / 120) * T.scale q.1 :=
          Metric.mem_ball.mp (dyadicCoronaPiece_subset_ball T hk hE q hx'q)
        have htri : dist q.2 x ≤ dist q.2 x' + dist x' x := dist_triangle q.2 x' x
        rw [dist_comm q.2 x'] at htri
        linarith
      have hball_sub : Metric.ball q.2 (R / 4) ⊆ Metric.ball x R := by
        intro z hz
        rw [Metric.mem_ball] at hz ⊢
        linarith [dist_triangle z q.2 x]
      have hR4_ediam : ENNReal.ofReal (R / 4) < Metric.ediam E :=
        ofReal_lt_ediam_of_lt_diam hbd (hE_adr.diam_pos hbd) hR_lt_diamE
      have hE_low := (hE_adr.lt_hausdorffMeasure_inter_ball (T.centers_subset q.1 hqc)
        (by positivity) hR4_ediam).le
      have hc_le : c_low ≤ C_E⁻¹ * ((1 : ℝ) / 4) ^ k :=
        (mul_le_of_le_one_left (by positivity) (by norm_num)).trans
          ((min_le_right _ _).trans (min_le_right _ _))
      have hR4_pow : (R / 4) ^ k = ((1 : ℝ) / 4) ^ k * R ^ k := by
        rw [← Real.mul_rpow (by positivity) hR.le]
        congr 1; ring
      calc ENNReal.ofReal (c_low * R ^ k)
        _ ≤ ENNReal.ofReal (C_E⁻¹ * (R / 4) ^ k) := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [hR4_pow, ← mul_assoc]
          exact mul_le_mul_of_nonneg_right hc_le (Real.rpow_nonneg hR.le k)
        _ ≤ μH[k] (E ∩ Metric.ball q.2 (R / 4)) := hE_low
        _ ≤ μH[k] (dyadicCoronaSuperset T hk hE ∩ Metric.ball x R) :=
          measure_mono (inter_subset_inter subset_union_left hball_sub)

/-- Lower Ahlfors–David regularity of `dyadicCoronaSuperset T hk hE`. -/
private lemma dyadicCoronaSuperset_lower_adr
    {k C_E θ₁ C₁ θ₂ : ℝ} {ℱ : Set (Set X)} {E : Set X}
    (T : Metric.DyadicCubeTree E) (hk : 0 < k)
    (hE : E ∈ bigPiecesWith k C_E θ₁ (bigPiecesWith k C₁ θ₂ ℱ))
    (hbd : Bornology.IsBounded E) (hbase : T.baseScale = 2 * Metric.diam E)
    (hinner : T.innerConst = 1 / 3) (houter : T.outerConst = 2)
    {x : X} (hx : x ∈ dyadicCoronaSuperset T hk hE) {R : ℝ} (hR : 0 < R)
    (hRediam : ENNReal.ofReal R < Metric.ediam (dyadicCoronaSuperset T hk hE)) :
    ENNReal.ofReal ((boundedCoronaADRConst k C_E θ₁ C₁)⁻¹ * R ^ k) <
      μH[k] (dyadicCoronaSuperset T hk hE ∩ Metric.ball x R) := by
  rcases mem_bigPiecesWith_iff.mp hE with ⟨hE_adr, hE_bp⟩
  rcases inner_params_pos_of_dyadicCubeTree T hk hE with ⟨hC₁, -⟩
  let C' : ℝ := extensionADRConst k C₁ 20
  let c_low : ℝ := (1 / 2) * min (C'⁻¹ * ((1 : ℝ) / 2) ^ k)
    (min (θ₁ / (C_E * C' ^ 2 * (32 : ℝ) ^ k)) (C_E⁻¹ * ((1 : ℝ) / 4) ^ k))
  have hCE_pos : 0 < C_E := hE_adr.C_pos
  have hθ₁_pos : 0 < θ₁ := hE_bp.θ_pos
  have hC'_pos : 0 < C' := zero_lt_one.trans (one_lt_extensionADRConst hC₁)
  have hc_low_pos : 0 < c_low := by
    have h1 : 0 < C'⁻¹ * ((1 : ℝ) / 2) ^ k := by positivity
    have h2 : 0 < θ₁ / (C_E * C' ^ 2 * (32 : ℝ) ^ k) := by positivity
    have h3 : 0 < C_E⁻¹ * ((1 : ℝ) / 4) ^ k := by positivity
    exact mul_pos (by norm_num) (lt_min h1 (lt_min h2 h3))
  have hinv_lt : (boundedCoronaADRConst k C_E θ₁ C₁)⁻¹ < c_low := by
    have hlt : c_low⁻¹ < boundedCoronaADRConst k C_E θ₁ C₁ := by
      rw [boundedCoronaADRConst_def]
      simp only [hk.ne', ↓reduceIte]
      rw [pieceADRConst_eq]
      exact lt_of_le_of_lt (le_max_right _ _) (lt_add_one _)
    simpa only [inv_inv] using inv_strictAnti₀ (inv_pos.mpr hc_low_pos) hlt
  have hstrict :
      ENNReal.ofReal ((boundedCoronaADRConst k C_E θ₁ C₁)⁻¹ * R ^ k) <
        ENNReal.ofReal (c_low * R ^ k) :=
    (ENNReal.ofReal_lt_ofReal_iff (mul_pos hc_low_pos (Real.rpow_pos_of_pos hR k))).mpr
      (mul_lt_mul_of_pos_right hinv_lt (Real.rpow_pos_of_pos hR k))
  exact hstrict.trans_le
    (dyadicCoronaSuperset_lower_ball_c_low T hk hE hbd hbase hinner houter hx hR hRediam)

/-- Scale-climbing piece selection: given `x' ∈ dyadicCoronaPiece T hk hE q` and
`0 < R' < 70 * T.scale 0`, produces a corona ancestor `q_j` and point
`y ∈ dyadicCoronaPiece T hk hE q_j` with `R' < 70 * T.scale q_j.1` and `dist x' y < R' / 2`. -/
private lemma exists_scale_ancestor_piece_near
    {k C_E θ₁ C₁ θ₂ : ℝ} {ℱ : Set (Set X)} {E : Set X}
    (T : Metric.DyadicCubeTree E) (hk : 0 < k)
    (hE : E ∈ bigPiecesWith k C_E θ₁ (bigPiecesWith k C₁ θ₂ ℱ))
    (hratio : T.scaleRatio = 1 / 8) (houter : T.outerConst = 2)
    {q : ℕ × X} (hq : q ∈ dyadicCoronaCubes T hk hE)
    {x' : X} (hx' : x' ∈ dyadicCoronaPiece T hk hE q)
    {R' : ℝ} (hR'_pos : 0 < R') (hR'_lt : R' < 70 * T.scale 0) :
    ∃ q_j ∈ dyadicCoronaCubes T hk hE, ∃ y ∈ dyadicCoronaPiece T hk hE q_j,
      R' < 70 * T.scale q_j.1 ∧ dist x' y < R' / 2 := by
  rcases mem_iUnion.mp hq with ⟨m, hqm⟩
  obtain ⟨q_j, hq_j_mem, hq_j_lt, hcase⟩ :=
    exists_dyadicCoronaStage_scale_ancestor T hk hE hR'_lt m hqm
  rcases hcase with rfl | ⟨p, hp_child, hqp, hp_le⟩
  · exact ⟨q_j, hq_j_mem, x', hx', hq_j_lt, by simpa [dist_self] using half_pos hR'_pos⟩
  · have hq_j_c : q_j.2 ∈ T.centers q_j.1 := centers_mem_of_mem_dyadicCoronaCubes T hk hE hq_j_mem
    have hFqj_adr :=
      (mem_bigPiecesWith_iff.mp (dyadicCoronaPiece_mem_bigPiecesWith T hk hE hq_j_c)).1
    have hp_cent : p.2 ∈ T.centers p.1 := (dyadicCoronaChildren_subset T hk hE hp_child).1
    rcases dyadicCoronaDescendants_props T hk hE hp_cent hqp with ⟨hqc, hpq, _, hsub_q⟩
    have hq2_in_p : q.2 ∈ T.cube p.1 p.2 := hsub_q (T.mem_cube_self hqc)
    have hinf_le : Metric.infDist q.2 (dyadicCoronaPiece T hk hE q_j) ≤ 34 * T.scale p.1 :=
      infDist_dyadicCoronaPiece_le_of_mem_children T hk hE hratio houter hp_child hq2_in_p
    have hinf_lt : Metric.infDist q.2 (dyadicCoronaPiece T hk hE q_j) <
        (34 + 1 / 2 : ℝ) * T.scale p.1 :=
      hinf_le.trans_lt (by linarith [T.scale_pos p.1])
    obtain ⟨y, hyF, hq2y⟩ := (Metric.infDist_lt_iff hFqj_adr.nonempty).mp hinf_lt
    have hx'q2 : dist x' q.2 < (13 / 120) * T.scale q.1 :=
      Metric.mem_ball.mp (dyadicCoronaPiece_subset_ball T hk hE q hx')
    have hsq_le : T.scale q.1 ≤ T.scale p.1 := T.scale_anti hpq
    have hx'y : dist x' y < R' / 2 := by
      have htri : dist x' y ≤ dist x' q.2 + dist q.2 y := dist_triangle x' q.2 y
      have h35 : (35 : ℝ) * T.scale p.1 ≤ R' / 2 := by linarith
      linarith [T.scale_pos p.1]
    exact ⟨q_j, hq_j_mem, y, hyF, hq_j_lt, hx'y⟩

private lemma piece_ball_lower_for_hasBigPieces
    {k C_E θ₁ C₁ θ₂ : ℝ} {ℱ : Set (Set X)} {E : Set X}
    (T : Metric.DyadicCubeTree E) (hk : 0 < k)
    (hE : E ∈ bigPiecesWith k C_E θ₁ (bigPiecesWith k C₁ θ₂ ℱ))
    (hbd : Bornology.IsBounded E) (hbase : T.baseScale = 2 * Metric.diam E)
    {q_j : ℕ × X} (hq_j : q_j ∈ dyadicCoronaCubes T hk hE)
    {y : X} (hyF : y ∈ dyadicCoronaPiece T hk hE q_j)
    {R₁ : ℝ} (hR₁_pos : 0 < R₁) (hq_j_scale : R₁ / 4 < 70 * T.scale q_j.1) :
    let C' := extensionADRConst k C₁ 20
    let c_m := min C'⁻¹ (θ₁ / (C_E * C' ^ 2 * (1680 : ℝ) ^ k))
    ENNReal.ofReal (c_m * ((1 : ℝ) / 4) ^ k * R₁ ^ k) ≤
      μH[k] (Metric.ball y (R₁ / 2) ∩ dyadicCoronaPiece T hk hE q_j) := by
  intro C' c_m
  rcases mem_bigPiecesWith_iff.mp hE with ⟨hE_adr, hE_bp⟩
  have hq_j_c : q_j.2 ∈ T.centers q_j.1 := centers_mem_of_mem_dyadicCoronaCubes T hk hE hq_j
  let Fq : Set X := dyadicCoronaPiece T hk hE q_j
  have hFq_adr : IsADRWith k C' Fq :=
    (mem_bigPiecesWith_iff.mp (dyadicCoronaPiece_mem_bigPiecesWith T hk hE hq_j_c)).1
  have hFq_bd : Bornology.IsBounded Fq := isBounded_dyadicCoronaPiece T hk hE q_j
  have hC'_pos : 0 < C' := hFq_adr.C_pos
  have hCE_pos : 0 < C_E := hE_adr.C_pos
  have hθ₁_pos : 0 < θ₁ := hE_bp.θ_pos
  have hR₁4_pow : (R₁ / 4) ^ k = ((1 : ℝ) / 4) ^ k * R₁ ^ k := by
    rw [← Real.mul_rpow (by positivity) hR₁_pos.le]
    congr 1; ring
  by_cases hdiam_j : R₁ / 4 < Metric.diam Fq
  · have hR₁4_ediam : ENNReal.ofReal (R₁ / 4) < Metric.ediam Fq :=
      ofReal_lt_ediam_of_lt_diam hFq_bd (hFq_adr.diam_pos hFq_bd) hdiam_j
    have hlow := (hFq_adr.lt_hausdorffMeasure_inter_ball hyF (by positivity) hR₁4_ediam).le
    have hball_sub : Fq ∩ Metric.ball y (R₁ / 4) ⊆ Metric.ball y (R₁ / 2) ∩ Fq :=
      fun z ⟨hzF, hzb⟩ ↦ ⟨Metric.ball_subset_ball (by linarith) hzb, hzF⟩
    have hcm_le : c_m * ((1 : ℝ) / 4) ^ k * R₁ ^ k ≤ C'⁻¹ * (R₁ / 4) ^ k := by
      rw [hR₁4_pow, mul_assoc]
      exact mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
    exact (ENNReal.ofReal_le_ofReal hcm_le).trans (hlow.trans (measure_mono hball_sub))
  · push Not at hdiam_j
    have hFq_in : Fq ⊆ Metric.ball y (R₁ / 2) ∩ Fq := by
      intro z hz
      refine ⟨Metric.mem_ball.mpr ?_, hz⟩
      have hzy : dist z y ≤ Metric.diam Fq := Metric.dist_le_diam_of_mem hFq_bd hz hyF
      linarith
    have hFq_ge := hausdorffMeasure_dyadicCoronaPiece_ge_scale T hk hE hbd hbase hq_j
    have hscale_gt : (R₁ / 4) / 70 < T.scale q_j.1 := by linarith
    have hpow_gt : ((R₁ / 4) / 70) ^ k ≤ T.scale q_j.1 ^ k :=
      Real.rpow_le_rpow (by positivity) hscale_gt.le hk.le
    have h1680 :
        ((R₁ / 4) / 70) ^ k / (24 : ℝ) ^ k = ((1 : ℝ) / 4) ^ k * R₁ ^ k / (1680 : ℝ) ^ k := by
      rw [Real.div_rpow (by positivity) (by norm_num), div_div,
        ← Real.mul_rpow (by norm_num) (by norm_num), hR₁4_pow]
      norm_num
    have halg : c_m * ((1 : ℝ) / 4) ^ k * R₁ ^ k ≤
        (θ₁ / (C_E * C' ^ 2 * (24 : ℝ) ^ k)) * T.scale q_j.1 ^ k := by
      calc c_m * ((1 : ℝ) / 4) ^ k * R₁ ^ k
        _ ≤ (θ₁ / (C_E * C' ^ 2 * (1680 : ℝ) ^ k)) * (((1 : ℝ) / 4) ^ k * R₁ ^ k) := by
          rw [mul_assoc c_m]
          exact mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
        _ = (θ₁ / (C_E * C' ^ 2)) * (((1 : ℝ) / 4) ^ k * R₁ ^ k / (1680 : ℝ) ^ k) := by ring
        _ = (θ₁ / (C_E * C' ^ 2)) * (((R₁ / 4) / 70) ^ k / (24 : ℝ) ^ k) := by rw [h1680]
        _ ≤ (θ₁ / (C_E * C' ^ 2)) * (T.scale q_j.1 ^ k / (24 : ℝ) ^ k) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hpow_gt (by positivity))
            (by positivity)
        _ = (θ₁ / (C_E * C' ^ 2 * (24 : ℝ) ^ k)) * T.scale q_j.1 ^ k := by ring
    exact (ENNReal.ofReal_le_ofReal halg).trans (hFq_ge.trans (measure_mono hFq_in))

/-- Quantitative Big-Pieces property of `dyadicCoronaSuperset T hk hE`. -/
private lemma dyadicCoronaSuperset_hasBigPieces
    {k C_E θ₁ C₁ θ₂ : ℝ} {ℱ : Set (Set X)} {E : Set X}
    (T : Metric.DyadicCubeTree E) (hk : 0 < k)
    (hE : E ∈ bigPiecesWith k C_E θ₁ (bigPiecesWith k C₁ θ₂ ℱ))
    (hbd : Bornology.IsBounded E)
    (hratio : T.scaleRatio = 1 / 8) (hbase : T.baseScale = 2 * Metric.diam E)
    (hinner : T.innerConst = 1 / 3) (houter : T.outerConst = 2)
    (hF_upper : ∀ x ∈ dyadicCoronaSuperset T hk hE, ∀ R : ℝ, 0 < R →
      μH[k] (dyadicCoronaSuperset T hk hE ∩ Metric.ball x R) <
        ENNReal.ofReal (boundedCoronaADRConst k C_E θ₁ C₁ * R ^ k)) :
    HasBigPiecesWith k (boundedCoronaBPConst k C_E θ₁ C₁ θ₂) ℱ (dyadicCoronaSuperset T hk hE) := by
  rcases mem_bigPiecesWith_iff.mp hE with ⟨hE_adr, hE_bp⟩
  rcases inner_params_pos_of_dyadicCubeTree T hk hE with ⟨hC₁, hθ₂⟩
  have hθF_pos : 0 < boundedCoronaBPConst k C_E θ₁ C₁ θ₂ :=
    boundedCoronaBPConst_pos hE_adr.one_lt_C hE_bp.θ_pos hC₁ hθ₂
  refine ⟨hθF_pos, fun x hx R hR ↦ ?_⟩
  obtain ⟨hF_bd, hF_diam_le⟩ := isBounded_and_diam_le_superset T hk hE hbd hbase
  let R₁ : ℝ := min R (Metric.diam (dyadicCoronaSuperset T hk hE))
  have hdiamF_pos : 0 < Metric.diam (dyadicCoronaSuperset T hk hE) :=
    (hE_adr.diam_pos hbd).trans_le (Metric.diam_mono subset_union_left hF_bd)
  have hR₁_pos : 0 < R₁ := lt_min hR hdiamF_pos
  have hR'lt : R₁ / 4 < 70 * T.scale 0 := by
    have hle1 : R₁ ≤ (43 / 30) * Metric.diam E := (min_le_right _ _).trans hF_diam_le
    rw [T.scale_zero, hbase]
    linarith [hE_adr.diam_pos hbd]
  obtain ⟨q, hq, x', hx'q, hx'x⟩ :=
    exists_mem_piece_ball_of_mem_superset T hk hE hbd hbase hinner houter hx (r := R₁ / 100)
      (by positivity)
  obtain ⟨q_j, hq_j, y, hyF, hq_j_scale, hx'y⟩ :=
    exists_scale_ancestor_piece_near T hk hE hratio houter hq hx'q (R' := R₁ / 4)
      (by positivity) hR'lt
  have hq_j_c : q_j.2 ∈ T.centers q_j.1 := centers_mem_of_mem_dyadicCoronaCubes T hk hE hq_j
  let Fq : Set X := dyadicCoronaPiece T hk hE q_j
  let C' : ℝ := extensionADRConst k C₁ 20
  let θ₂' : ℝ := extensionBPConst k C₁ θ₂ 20
  rcases mem_bigPiecesWith_iff.mp (dyadicCoronaPiece_mem_bigPiecesWith T hk hE hq_j_c) with
    ⟨hFq_adr, hFq_bp⟩
  obtain ⟨G, hG_mem, hG_meas⟩ := (hasBigPiecesWith_iff.mp hFq_bp).2 y hyF (R₁ / 2) (by positivity)
  refine ⟨G, hG_mem, ?_⟩
  have hball_y_x : Metric.ball y (R₁ / 2) ⊆ Metric.ball x R := by
    intro z hz
    rw [Metric.mem_ball] at hz ⊢
    have hR₁_le : R₁ ≤ R := min_le_left _ _
    have hyx : dist y x < R₁ / 4 := by
      have htri := dist_triangle y x' x
      rw [dist_comm y x'] at htri
      linarith
    linarith [dist_triangle z y x]
  have hFq_sub : Fq ⊆ dyadicCoronaSuperset T hk hE :=
    fun z hz ↦ subset_union_right (mem_iUnion₂.mpr ⟨q_j, hq_j, hz⟩)
  have hsub_G :
      Metric.ball y (R₁ / 2) ∩ Fq ∩ G ⊆ Metric.ball x R ∩ dyadicCoronaSuperset T hk hE ∩ G :=
    inter_subset_inter_left G (inter_subset_inter hball_y_x hFq_sub)
  let c_m : ℝ := min C'⁻¹ (θ₁ / (C_E * C' ^ 2 * (1680 : ℝ) ^ k))
  let c_bp : ℝ := θ₂' * c_m * ((1 : ℝ) / 4) ^ k
  have hFq_ball_ge :=
    piece_ball_lower_for_hasBigPieces T hk hE hbd hbase hq_j hyF hR₁_pos hq_j_scale
  have hF_ball_le :
      μH[k] (Metric.ball x R ∩ dyadicCoronaSuperset T hk hE) ≤
        ENNReal.ofReal (boundedCoronaADRConst k C_E θ₁ C₁ * (5 : ℝ) ^ k * R₁ ^ k) := by
    have hsub5 : Metric.ball x R ∩ dyadicCoronaSuperset T hk hE ⊆
        dyadicCoronaSuperset T hk hE ∩ Metric.ball x (5 * R₁) := by
      intro z ⟨hzB, hzF⟩
      refine ⟨hzF, Metric.mem_ball.mpr ?_⟩
      rcases le_or_gt R (Metric.diam (dyadicCoronaSuperset T hk hE)) with hR_le | hR_gt
      · have hR₁_eq : R₁ = R := min_eq_left hR_le
        have hzx : dist z x < R := Metric.mem_ball.mp hzB
        linarith
      · have hR₁_eq : R₁ = Metric.diam (dyadicCoronaSuperset T hk hE) := min_eq_right hR_gt.le
        have hzx : dist z x ≤ Metric.diam (dyadicCoronaSuperset T hk hE) :=
          Metric.dist_le_diam_of_mem hF_bd hzF hx
        linarith
    have h5_pow : (5 * R₁) ^ k = (5 : ℝ) ^ k * R₁ ^ k := Real.mul_rpow (by norm_num) hR₁_pos.le
    calc μH[k] (Metric.ball x R ∩ dyadicCoronaSuperset T hk hE)
      _ ≤ μH[k] (dyadicCoronaSuperset T hk hE ∩ Metric.ball x (5 * R₁)) := measure_mono hsub5
      _ ≤ ENNReal.ofReal (boundedCoronaADRConst k C_E θ₁ C₁ * (5 * R₁) ^ k) :=
        (hF_upper x hx (5 * R₁) (by positivity)).le
      _ = ENNReal.ofReal (boundedCoronaADRConst k C_E θ₁ C₁ * (5 : ℝ) ^ k * R₁ ^ k) := by
        rw [h5_pow, mul_assoc]
  have hθF_eq :
      boundedCoronaBPConst k C_E θ₁ C₁ θ₂ =
        c_bp / (boundedCoronaADRConst k C_E θ₁ C₁ * (5 : ℝ) ^ k) := by
    rw [boundedCoronaBPConst_def]
    simp only [hk.ne', ↓reduceIte]
    rw [pieceADRConst_eq, pieceBPConst_eq]
  have hCF_pos : 0 < boundedCoronaADRConst k C_E θ₁ C₁ :=
    zero_lt_one.trans (one_lt_boundedCoronaADRConst hE_adr.one_lt_C hE_bp.θ_pos hC₁)
  have hprod_eq :
      boundedCoronaBPConst k C_E θ₁ C₁ θ₂ *
          (boundedCoronaADRConst k C_E θ₁ C₁ * (5 : ℝ) ^ k * R₁ ^ k) =
        c_bp * R₁ ^ k := by
    rw [hθF_eq]
    have h5_pos : (0 : ℝ) < (5 : ℝ) ^ k := Real.rpow_pos_of_pos (by norm_num) k
    field_simp
  calc ENNReal.ofReal (boundedCoronaBPConst k C_E θ₁ C₁ θ₂) *
        μH[k] (Metric.ball x R ∩ dyadicCoronaSuperset T hk hE)
    _ ≤ ENNReal.ofReal (boundedCoronaBPConst k C_E θ₁ C₁ θ₂) *
          ENNReal.ofReal (boundedCoronaADRConst k C_E θ₁ C₁ * (5 : ℝ) ^ k * R₁ ^ k) :=
      mul_le_mul_of_nonneg_left hF_ball_le bot_le
    _ = ENNReal.ofReal (c_bp * R₁ ^ k) := by
      rw [← ENNReal.ofReal_mul hθF_pos.le, hprod_eq]
    _ = ENNReal.ofReal θ₂' * ENNReal.ofReal (c_m * ((1 : ℝ) / 4) ^ k * R₁ ^ k) := by
      rw [← ENNReal.ofReal_mul (hFq_bp.θ_pos.le)]
      congr 1; dsimp only [c_bp]; ring
    _ ≤ ENNReal.ofReal θ₂' * μH[k] (Metric.ball y (R₁ / 2) ∩ Fq) :=
      mul_le_mul_of_nonneg_left hFq_ball_ge bot_le
    _ ≤ μH[k] (Metric.ball y (R₁ / 2) ∩ Fq ∩ G) := hG_meas
    _ ≤ μH[k] (Metric.ball x R ∩ dyadicCoronaSuperset T hk hE ∩ G) := measure_mono hsub_G

/-- **Positive-dimensional bounded Big-Pieces superset theorem**: every bounded set `E` belonging
to `bigPiecesWith k C_E θ₁ (bigPiecesWith k C₁ θ₂ ℱ)` with `0 < k` admits a closed superset
`F ⊇ E` with `∀ x ∈ F, Metric.infDist x E ≤ (1 / 3) * Metric.diam E` and
`F ∈ bigPiecesWith k (boundedCoronaADRConst k C_E θ₁ C₁) (boundedCoronaBPConst k C_E θ₁ C₁ θ₂) ℱ`.
-/
theorem exists_superset_bigPiecesWith_pos_of_isBounded
    {k C_E θ₁ C₁ θ₂ : ℝ} {ℱ : Set (Set X)} {E : Set X}
    (hk : 0 < k)
    (hE : E ∈ bigPiecesWith k C_E θ₁ (bigPiecesWith k C₁ θ₂ ℱ))
    (hbd : Bornology.IsBounded E) :
    ∃ F : Set X, E ⊆ F ∧ (∀ x ∈ F, Metric.infDist x E ≤ (1 / 3) * Metric.diam E) ∧
      F ∈ bigPiecesWith k (boundedCoronaADRConst k C_E θ₁ C₁)
        (boundedCoronaBPConst k C_E θ₁ C₁ θ₂) ℱ := by
  rcases mem_bigPiecesWith_iff.mp hE with ⟨hE_adr, hE_bp⟩
  have hE_borel : MeasurableSet[borel X] E := by
    rw [← BorelSpace.measurable_eq (α := X)]
    exact hE_adr.isClosed.measurableSet
  obtain ⟨T, hratio, hbase, hinner, houter⟩ :=
    Metric.exists_dyadicCubeTree hE_borel hE_adr.isDoubling_subtype hE_adr.nontrivial hbd
  rcases inner_params_pos_of_dyadicCubeTree T hk hE with ⟨hC₁, -⟩
  let F : Set X := dyadicCoronaSuperset T hk hE
  have hF_upper : ∀ x ∈ F, ∀ R : ℝ, 0 < R →
      μH[k] (F ∩ Metric.ball x R) <
        ENNReal.ofReal (boundedCoronaADRConst k C_E θ₁ C₁ * R ^ k) :=
    fun x _ R hR ↦ dyadicCoronaSuperset_upper_adr T hk hE hbd hbase hinner houter x hR
  have hF_adr : IsADRWith k (boundedCoronaADRConst k C_E θ₁ C₁) F := by
    rw [isADRWith_iff]
    refine ⟨isClosed_dyadicCoronaSuperset T hk hE, hE_adr.nontrivial.mono subset_union_left,
      one_lt_boundedCoronaADRConst hE_adr.one_lt_C hE_bp.θ_pos hC₁, ?_, hF_upper⟩
    intro x hx R hR hRediam
    exact dyadicCoronaSuperset_lower_adr T hk hE hbd hbase hinner houter hx hR hRediam
  have hF_bp :
      HasBigPiecesWith k (boundedCoronaBPConst k C_E θ₁ C₁ θ₂) ℱ F :=
    dyadicCoronaSuperset_hasBigPieces T hk hE hbd hratio hbase hinner houter hF_upper
  exact ⟨F, subset_union_left,
    fun x hx ↦ infDist_le_third_diam_of_mem_superset T hk hE hbase hx,
    mem_bigPiecesWith_iff.mpr ⟨hF_adr, hF_bp⟩⟩

/-- **Bounded Big-Pieces superset theorem**: every bounded set `E` belonging to
`bigPiecesWith k C_E θ₁ (bigPiecesWith k C₁ θ₂ ℱ)` admits a closed superset `F ⊇ E` belonging to
`bigPiecesWith k (boundedCoronaADRConst k C_E θ₁ C₁) (boundedCoronaBPConst k C_E θ₁ C₁ θ₂) ℱ`.
-/
theorem exists_superset_bigPiecesWith_of_isBounded
    {k C_E θ₁ C₁ θ₂ : ℝ} {ℱ : Set (Set X)} {E : Set X}
    (hE : E ∈ bigPiecesWith k C_E θ₁ (bigPiecesWith k C₁ θ₂ ℱ))
    (hbd : Bornology.IsBounded E) :
    ∃ F : Set X, E ⊆ F ∧
      F ∈ bigPiecesWith k (boundedCoronaADRConst k C_E θ₁ C₁)
        (boundedCoronaBPConst k C_E θ₁ C₁ θ₂) ℱ := by
  rcases lt_trichotomy k 0 with hk_neg | rfl | hk_pos
  · exact absurd hk_neg (not_lt.mpr (mem_bigPiecesWith_iff.mp hE).1.nonneg_dim)
  · exact exists_superset_bigPiecesWith_zero hE
  · obtain ⟨F, hEF, -, hF⟩ := exists_superset_bigPiecesWith_pos_of_isBounded hk_pos hE hbd
    exact ⟨F, hEF, hF⟩

end PosDim

end Papers.arxiv_2108_01581

