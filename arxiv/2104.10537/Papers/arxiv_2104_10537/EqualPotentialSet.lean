module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lukas Neumann, Michael Oberguggenberger,
   Manas R. Sahoo, Abhrojyoti Sen, "Initial-boundary value problem for 1D pressureless gas
   dynamics", arXiv:2104.10537, https://arxiv.org/abs/2104.10537, DOI:
   https://doi.org/10.1016/j.jde.2022.01.058. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Star
public import Papers.arxiv_2104_10537.BoundaryPotential
public import Papers.arxiv_2104_10537.InitialPotential

import Mathlib.Topology.Order.IntermediateValue

/-!
# Equal-Potential Set and Rarefaction Structure

This module formalizes the equal-potential set $I(t) = [l(t), r(t)]$ where the initial and
boundary generalized potentials coincide (`arXiv:2104.10537v1`, Section 2, Lemma 2.7 and
Corollary 2.8) under standard Lean axioms.

## Main declarations

- `equalPotentialSet`, `equalLeft`, `equalRight`, `isClosed_equalPotentialSet`,
  `exists_initPotential_lt_bdryPotential`, `isCompact_equalPotentialSet`,
  `equalPotentialSet_nonempty_iff`, `equalPotentialSet_eq_Icc`, `equalLeft_le_equalRight`:
  closed compact interval structure of $I(t) = \{x \ge 0 \mid F(x, t) = G(x, t)\}$.
- `bdryPotential_lt_initPotential_of_lt_equalLeft`,
  `initPotential_lt_bdryPotential_of_equalRight_lt`,
  `initPotential_lt_bdryPotential_of_equalPotentialSet_empty`,
  `interior_equalPotentialSet_nonempty_iff`, `equalPotentialSet_zero_time`: strict ordering
  outside $I(t)$ and small-time collapse at $t = 0$.
- `initPotential_eq_zero_and_bdryPotential_eq_zero_of_mem_equalPotentialSet`,
  `tauMin_eq_zero_and_tauMax_eq_zero_on_Ioc_equalPotentialSet`, `tauMin_equalLeft_eq_zero`,
  `yMin_equalRight_eq_zero`, `yMin_eq_zero_and_yMax_eq_zero_on_Ico_equalPotentialSet`,
  `interior_equalPotentialSet_nonempty_of_lt`, `starConvex_zero_iUnion_equalPotentialSet`:
  rarefaction characterization when $\mathrm{int}(I(t)) \ne \emptyset$.
- `interior_equalPotentialSet_eq_empty_of_lt`, `subsingleton_equalPotentialSet_of_lt`,
  `equalLeft_eq_equalRight_of_lt`: persistence of singleton or empty equal-potential sets forward
  in time.

## Source correspondence

- `IBV_PGD_ArXiv18_04_21.tex` (`arXiv:2104.10537v1`):
  - Equation (line 335): `equalPotentialSet`, `equalLeft`, `equalRight`,
    `equalPotentialSet_eq_Icc`.
  - Lemma `` (lines 338--357):
    `initPotential_eq_zero_and_bdryPotential_eq_zero_of_mem_equalPotentialSet`,
    `tauMin_eq_zero_and_tauMax_eq_zero_on_Ioc_equalPotentialSet`, `tauMin_equalLeft_eq_zero`,
    `yMin_equalRight_eq_zero`, `yMin_eq_zero_and_yMax_eq_zero_on_Ico_equalPotentialSet`,
    `interior_equalPotentialSet_nonempty_of_lt`, `starConvex_zero_iUnion_equalPotentialSet`.
  - Corollary `` (lines 358--363): `interior_equalPotentialSet_eq_empty_of_lt`,
    `subsingleton_equalPotentialSet_of_lt`, `equalLeft_eq_equalRight_of_lt`.

## Formalization Notes

None.
-/

public section

open MeasureTheory Set Filter
open scoped Topology

namespace Papers.arxiv_2104_10537

/-! ### Equal-Potential Set and Interval Endpoints -/

/-- The spatial set $I(t) = \{x \ge 0 \mid F(x, t) = G(x, t)\}$ of equal generalized potentials. -/
def equalPotentialSet (ρ₀ u₀ ρ_b u_b : ℝ → ℝ) (t : ℝ) : Set ℝ :=
  {x ∈ Set.Ici 0 | initPotential ρ₀ u₀ x t = bdryPotential ρ_b u_b x t}

/-- Unfolding equation for `equalPotentialSet`. -/
theorem equalPotentialSet_def (ρ₀ u₀ ρ_b u_b : ℝ → ℝ) (t : ℝ) :
    equalPotentialSet ρ₀ u₀ ρ_b u_b t =
      {x ∈ Set.Ici 0 | initPotential ρ₀ u₀ x t = bdryPotential ρ_b u_b x t} := by rfl

@[simp, grind =]
theorem mem_equalPotentialSet_iff {ρ₀ u₀ ρ_b u_b : ℝ → ℝ} {t x : ℝ} :
    x ∈ equalPotentialSet ρ₀ u₀ ρ_b u_b t ↔
      0 ≤ x ∧ initPotential ρ₀ u₀ x t = bdryPotential ρ_b u_b x t := by rfl

/-- Left endpoint $l(t) = \inf I(t)$ of the equal-potential interval. -/
noncomputable def equalLeft (ρ₀ u₀ ρ_b u_b : ℝ → ℝ) (t : ℝ) : ℝ :=
  sInf (equalPotentialSet ρ₀ u₀ ρ_b u_b t)

/-- Unfolding equation for `equalLeft`. -/
theorem equalLeft_def (ρ₀ u₀ ρ_b u_b : ℝ → ℝ) (t : ℝ) :
    equalLeft ρ₀ u₀ ρ_b u_b t = sInf (equalPotentialSet ρ₀ u₀ ρ_b u_b t) := by rfl

/-- Right endpoint $r(t) = \sup I(t)$ of the equal-potential interval. -/
noncomputable def equalRight (ρ₀ u₀ ρ_b u_b : ℝ → ℝ) (t : ℝ) : ℝ :=
  sSup (equalPotentialSet ρ₀ u₀ ρ_b u_b t)

/-- Unfolding equation for `equalRight`. -/
theorem equalRight_def (ρ₀ u₀ ρ_b u_b : ℝ → ℝ) (t : ℝ) :
    equalRight ρ₀ u₀ ρ_b u_b t = sSup (equalPotentialSet ρ₀ u₀ ρ_b u_b t) := by rfl

section EqualPotentialSet

variable {ρ₀ u₀ ρ_b u_b : ℝ → ℝ}
  (hρ₀_meas : Measurable ρ₀) (hu₀_meas : Measurable u₀)
  (hρ₀_pos : ∀ x ≥ 0, 0 < ρ₀ x)
  (hρ₀_bdd : ∀ R ≥ 0, Bornology.IsBounded (ρ₀ '' Set.Icc 0 R))
  (hu₀_bdd : Bornology.IsBounded (u₀ '' Set.Ici 0))
  (hρb_meas : Measurable ρ_b) (hub_meas : Measurable u_b)
  (hρb_pos : ∀ t ≥ 0, 0 < ρ_b t) (hub_pos : ∀ t ≥ 0, 0 < u_b t)
  (hρb_bdd : ∀ R ≥ 0, Bornology.IsBounded (ρ_b '' Set.Icc 0 R))
  (hub_bdd : Bornology.IsBounded (u_b '' Set.Ici 0))
include hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd

private lemma continuousOn_bdry_sub_init {t : ℝ} (ht : 0 ≤ t) :
    ContinuousOn (fun x ↦ bdryPotential ρ_b u_b x t - initPotential ρ₀ u₀ x t) (Set.Ici 0) := by
  have hmk : Continuous (fun x : ℝ ↦ (x, t)) := Continuous.prodMk_left t
  have hG : ContinuousOn (fun x ↦ bdryPotential ρ_b u_b x t) (Set.Ici 0) :=
    ContinuousOn.comp
      (g := fun p : ℝ × ℝ ↦ bdryPotential ρ_b u_b p.1 p.2)
      (f := fun x : ℝ ↦ (x, t))
      (continuousOn_bdryPotential hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd)
      hmk.continuousOn fun x (hx : 0 ≤ x) ↦ ⟨hx, ht⟩
  have hF : ContinuousOn (fun x ↦ initPotential ρ₀ u₀ x t) (Set.Ici 0) :=
    ((continuous_initPotential hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd).comp hmk).continuousOn
  exact hG.sub hF

private lemma monotoneOn_bdry_sub_init (t : ℝ) :
    MonotoneOn (fun x ↦ bdryPotential ρ_b u_b x t - initPotential ρ₀ u₀ x t) (Set.Ici 0) :=
  fun _ hx₁ _ hx₂ hx ↦ sub_le_sub
    (monotoneOn_bdryPotential_space hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t hx₁ hx₂ hx)
    (antitone_initPotential_space hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd t hx)

/-- For $t \ge 0$, `equalPotentialSet` is closed in $\mathbb{R}$. -/
theorem isClosed_equalPotentialSet {t : ℝ} (ht : 0 ≤ t) :
    IsClosed (equalPotentialSet ρ₀ u₀ ρ_b u_b t) := by
  have heq : equalPotentialSet ρ₀ u₀ ρ_b u_b t =
      Set.Ici 0 ∩ (fun x ↦ bdryPotential ρ_b u_b x t - initPotential ρ₀ u₀ x t) ⁻¹' {0} := by
    ext x
    simp only [mem_equalPotentialSet_iff, Set.mem_inter_iff, Set.mem_Ici, Set.mem_preimage,
      Set.mem_singleton_iff]
    exact ⟨fun ⟨hx, h⟩ ↦ ⟨hx, by linarith⟩, fun ⟨hx, h⟩ ↦ ⟨hx, by linarith⟩⟩
  rw [heq]
  exact (continuousOn_bdry_sub_init hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht).preimage_isClosed_of_isClosed
      isClosed_Ici isClosed_singleton

/-- For $t \ge 0$, there exists $X_0 \ge 0$ beyond which $F(x, t) < G(x, t) = 0$. -/
theorem exists_initPotential_lt_bdryPotential {t : ℝ} (ht : 0 ≤ t) :
    ∃ X₀ ≥ 0, ∀ x ≥ X₀, initPotential ρ₀ u₀ x t < bdryPotential ρ_b u_b x t := by
  obtain ⟨Mb, hMb, hub_le⟩ := exists_pos_ub_le hub_bdd
  set C := ∫ η in (0 : ℝ)..1, ρ₀ η
  have hC : 0 < C := intervalIntegral_ρ₀_pos hρ₀_meas hρ₀_pos hρ₀_bdd le_rfl zero_lt_one
  set N := t * (∫ η in (0 : ℝ)..1, u₀ η * ρ₀ η) + ∫ η in (0 : ℝ)..1, η * ρ₀ η
  refine ⟨max (t * Mb) (N / C + 1), (mul_nonneg ht hMb.le).trans (le_max_left _ _), fun x hx ↦ ?_⟩
  have hG0 : bdryPotential ρ_b u_b x t = 0 :=
    (bdryPotential_eq_zero_of_large_x hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd
      hMb hub_le ht ((le_max_left _ _).trans hx)).1
  have hFle := initPotential_le hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd zero_le_one x t
  have haff := initPotentialFun_eq_affine hρ₀_meas hu₀_meas hρ₀_bdd hu₀_bdd zero_le_one x t
  have hxN : N < x * C := (div_lt_iff₀ hC).mp ((lt_add_one (N / C)).trans_le
    ((le_max_right _ _).trans hx))
  linarith

/-- For $t \ge 0$, `equalPotentialSet` is compact. -/
theorem isCompact_equalPotentialSet {t : ℝ} (ht : 0 ≤ t) :
    IsCompact (equalPotentialSet ρ₀ u₀ ρ_b u_b t) := by
  obtain ⟨X₀, _, hX₀⟩ := exists_initPotential_lt_bdryPotential hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd
    hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht
  refine (isCompact_Icc (a := (0 : ℝ)) (b := X₀)).of_isClosed_subset
    (isClosed_equalPotentialSet hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht) fun x hx ↦ ⟨hx.1, ?_⟩
  by_contra! hgt
  exact (hX₀ x hgt.le).ne hx.2

/-- For $t \ge 0$, $I(t)$ is nonempty if and only if $G(0, t) \le F(0, t)$. -/
theorem equalPotentialSet_nonempty_iff {t : ℝ} (ht : 0 ≤ t) :
    (equalPotentialSet ρ₀ u₀ ρ_b u_b t).Nonempty ↔
      bdryPotential ρ_b u_b 0 t ≤ initPotential ρ₀ u₀ 0 t := by
  have hmono := monotoneOn_bdry_sub_init hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t
  refine ⟨fun ⟨x, hx0, hxeq⟩ ↦ ?_, fun hle ↦ ?_⟩
  · have h := hmono le_rfl hx0 hx0
    linarith
  · obtain ⟨X₀, hX₀0, hX₀⟩ := exists_initPotential_lt_bdryPotential hρ₀_meas hu₀_meas hρ₀_pos
      hρ₀_bdd hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht
    have hcont : ContinuousOn (fun x ↦ bdryPotential ρ_b u_b x t - initPotential ρ₀ u₀ x t)
        (Set.Icc 0 X₀) :=
      (continuousOn_bdry_sub_init hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
        hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht).mono Set.Icc_subset_Ici_self
    have h0mem : (0 : ℝ) ∈ Set.Icc (bdryPotential ρ_b u_b 0 t - initPotential ρ₀ u₀ 0 t)
        (bdryPotential ρ_b u_b X₀ t - initPotential ρ₀ u₀ X₀ t) :=
      ⟨by linarith, (sub_pos.mpr (hX₀ X₀ le_rfl)).le⟩
    obtain ⟨x, hx, hfx⟩ := intermediate_value_Icc hX₀0 hcont h0mem
    exact ⟨x, hx.1, by linarith⟩

/-- When $I(t)$ is nonempty ($t \ge 0$), $I(t)$ coincides with the closed interval
$[l(t), r(t)]$. -/
theorem equalPotentialSet_eq_Icc {t : ℝ} (ht : 0 ≤ t)
    (hne : (equalPotentialSet ρ₀ u₀ ρ_b u_b t).Nonempty) :
    equalPotentialSet ρ₀ u₀ ρ_b u_b t =
      Set.Icc (equalLeft ρ₀ u₀ ρ_b u_b t) (equalRight ρ₀ u₀ ρ_b u_b t) := by
  have hK := isCompact_equalPotentialSet hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht
  have hl : equalLeft ρ₀ u₀ ρ_b u_b t ∈ equalPotentialSet ρ₀ u₀ ρ_b u_b t := hK.sInf_mem hne
  have hr : equalRight ρ₀ u₀ ρ_b u_b t ∈ equalPotentialSet ρ₀ u₀ ρ_b u_b t := hK.sSup_mem hne
  have hmono := monotoneOn_bdry_sub_init hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t
  ext x
  refine ⟨fun hx ↦ ⟨csInf_le hK.bddBelow hx, le_csSup hK.bddAbove hx⟩, fun ⟨hxl, hxr⟩ ↦ ?_⟩
  have hx0 : 0 ≤ x := hl.1.trans hxl
  have h1 := hmono hl.1 hx0 hxl
  have h2 := hmono hx0 hr.1 hxr
  exact ⟨hx0, by linarith [hl.2, hr.2]⟩

/-- When $I(t)$ is nonempty ($t \ge 0$), $l(t) \in I(t)$ and $r(t) \in I(t)$ with
$0 \le l(t) \le r(t)$. -/
theorem equalLeft_le_equalRight {t : ℝ} (ht : 0 ≤ t)
    (hne : (equalPotentialSet ρ₀ u₀ ρ_b u_b t).Nonempty) :
    0 ≤ equalLeft ρ₀ u₀ ρ_b u_b t ∧
      equalLeft ρ₀ u₀ ρ_b u_b t ≤ equalRight ρ₀ u₀ ρ_b u_b t ∧
      equalLeft ρ₀ u₀ ρ_b u_b t ∈ equalPotentialSet ρ₀ u₀ ρ_b u_b t ∧
      equalRight ρ₀ u₀ ρ_b u_b t ∈ equalPotentialSet ρ₀ u₀ ρ_b u_b t := by
  have hK := isCompact_equalPotentialSet hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht
  have hl := hK.sInf_mem hne
  have hr := hK.sSup_mem hne
  exact ⟨hl.1, csInf_le hK.bddBelow hr, hl, hr⟩

/-- To the left of $l(t)$ ($0 \le x < l(t)$, $t \ge 0$, $I(t) \ne \emptyset$),
$G(x, t) < F(x, t)$. -/
theorem bdryPotential_lt_initPotential_of_lt_equalLeft {t x : ℝ} (ht : 0 ≤ t)
    (hne : (equalPotentialSet ρ₀ u₀ ρ_b u_b t).Nonempty) (hx0 : 0 ≤ x)
    (hxl : x < equalLeft ρ₀ u₀ ρ_b u_b t) :
    bdryPotential ρ_b u_b x t < initPotential ρ₀ u₀ x t := by
  have hl := (equalLeft_le_equalRight hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht hne).2.2.1
  have hle := monotoneOn_bdry_sub_init hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t hx0 hl.1 hxl.le
  have hnot : x ∉ equalPotentialSet ρ₀ u₀ ρ_b u_b t := by
    rw [equalPotentialSet_eq_Icc hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht hne]
    exact fun h ↦ hxl.not_ge h.1
  have hne_val : initPotential ρ₀ u₀ x t ≠ bdryPotential ρ_b u_b x t := fun h ↦ hnot ⟨hx0, h⟩
  exact lt_of_le_of_ne (by linarith [hl.2]) hne_val.symm

/-- To the right of $r(t)$ ($r(t) < x$, $t \ge 0$, $I(t) \ne \emptyset$), $F(x, t) < G(x, t)$. -/
theorem initPotential_lt_bdryPotential_of_equalRight_lt {t x : ℝ} (ht : 0 ≤ t)
    (hne : (equalPotentialSet ρ₀ u₀ ρ_b u_b t).Nonempty)
    (hxr : equalRight ρ₀ u₀ ρ_b u_b t < x) :
    initPotential ρ₀ u₀ x t < bdryPotential ρ_b u_b x t := by
  obtain ⟨hl0, hlr, _, hr⟩ := equalLeft_le_equalRight hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht hne
  have hx0 : 0 ≤ x := (hl0.trans hlr).trans hxr.le
  have hle := monotoneOn_bdry_sub_init hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t hr.1 hx0 hxr.le
  have hnot : x ∉ equalPotentialSet ρ₀ u₀ ρ_b u_b t := by
    rw [equalPotentialSet_eq_Icc hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht hne]
    exact fun h ↦ hxr.not_ge h.2
  have hne_val : initPotential ρ₀ u₀ x t ≠ bdryPotential ρ_b u_b x t := fun h ↦ hnot ⟨hx0, h⟩
  exact lt_of_le_of_ne (by linarith [hr.2]) hne_val

/-- When $I(t) = \emptyset$ ($t \ge 0$), $F(x, t) < G(x, t)$ for every $x \ge 0$. -/
theorem initPotential_lt_bdryPotential_of_equalPotentialSet_empty {t x : ℝ} (ht : 0 ≤ t)
    (hemp : equalPotentialSet ρ₀ u₀ ρ_b u_b t = ∅) (hx : 0 ≤ x) :
    initPotential ρ₀ u₀ x t < bdryPotential ρ_b u_b x t := by
  have h0 : ¬ bdryPotential ρ_b u_b 0 t ≤ initPotential ρ₀ u₀ 0 t := by
    rw [← equalPotentialSet_nonempty_iff hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht, hemp]
    exact Set.not_nonempty_empty
  have hle := monotoneOn_bdry_sub_init hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t le_rfl hx hx
  linarith

/-- For $t \ge 0$, $\mathrm{int}(I(t)) \ne \emptyset$ iff $I(t) \ne \emptyset$ and
$l(t) < r(t)$. -/
theorem interior_equalPotentialSet_nonempty_iff {t : ℝ} (ht : 0 ≤ t) :
    (interior (equalPotentialSet ρ₀ u₀ ρ_b u_b t)).Nonempty ↔
      (equalPotentialSet ρ₀ u₀ ρ_b u_b t).Nonempty ∧
        equalLeft ρ₀ u₀ ρ_b u_b t < equalRight ρ₀ u₀ ρ_b u_b t := by
  refine ⟨fun hint ↦ ?_, fun ⟨hne, hlt⟩ ↦ ?_⟩
  · have hne : (equalPotentialSet ρ₀ u₀ ρ_b u_b t).Nonempty := hint.mono interior_subset
    rw [equalPotentialSet_eq_Icc hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht hne, interior_Icc,
      Set.nonempty_Ioo] at hint
    exact ⟨hne, hint⟩
  · rw [equalPotentialSet_eq_Icc hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht hne, interior_Icc, Set.nonempty_Ioo]
    exact hlt

omit hu₀_meas hu₀_bdd in
/-- At $t = 0$, the equal-potential set collapses to $\{0\}$. -/
theorem equalPotentialSet_zero_time :
    equalPotentialSet ρ₀ u₀ ρ_b u_b 0 = {0} := by
  ext x
  simp only [mem_equalPotentialSet_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨hx, heq⟩ ↦ ?_, ?_⟩
  · rcases hx.eq_or_lt with rfl | hpos
    · rfl
    · have hF := initPotential_zero_time_neg hρ₀_meas hρ₀_pos hρ₀_bdd (u₀ := u₀) hpos
      have hG := bdryPotential_zero_time hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx
      linarith
  · rintro rfl
    exact ⟨le_rfl, (initPotential_zero_zero hρ₀_meas hρ₀_pos hρ₀_bdd (u₀ := u₀)).trans
      (bdryPotential_zero_time hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd le_rfl).symm⟩

private lemma bdryPotential_equalLeft_eq_equalRight {t : ℝ} (ht : 0 ≤ t)
    (hne : (equalPotentialSet ρ₀ u₀ ρ_b u_b t).Nonempty) :
    bdryPotential ρ_b u_b (equalLeft ρ₀ u₀ ρ_b u_b t) t =
      bdryPotential ρ_b u_b (equalRight ρ₀ u₀ ρ_b u_b t) t := by
  obtain ⟨hl0, hlr, hl, hr⟩ := equalLeft_le_equalRight hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht hne
  have hG := monotoneOn_bdryPotential_space hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t
    hl0 (hl0.trans hlr) hlr
  have hF := antitone_initPotential_space hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd t hlr
  linarith [hl.2, hr.2]

/-! ### Rarefaction Characterization and Forward Persistence -/

/-- If $t > 0$ and $\mathrm{int}(I(t)) \ne \emptyset$, then $F(x, t) = G(x, t) = 0$ for every
$x \in I(t)$, and $0 < l(t)$. -/
theorem initPotential_eq_zero_and_bdryPotential_eq_zero_of_mem_equalPotentialSet {t : ℝ}
    (ht : 0 < t) (hint : (interior (equalPotentialSet ρ₀ u₀ ρ_b u_b t)).Nonempty) :
    0 < equalLeft ρ₀ u₀ ρ_b u_b t ∧
      ∀ x ∈ equalPotentialSet ρ₀ u₀ ρ_b u_b t,
        initPotential ρ₀ u₀ x t = 0 ∧ bdryPotential ρ_b u_b x t = 0 := by
  obtain ⟨hne, hlt⟩ := (interior_equalPotentialSet_nonempty_iff hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd
    hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht.le).mp hint
  obtain ⟨hl0, _, _, _⟩ := equalLeft_le_equalRight hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht.le hne
  have heqG := bdryPotential_equalLeft_eq_equalRight hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht.le hne
  have hzeroG := bdryPotential_eq_zero_on_Icc_of_eq hρb_meas hub_meas hρb_pos hub_pos hρb_bdd
    hub_bdd hl0 hlt heqG
  have hIcc := equalPotentialSet_eq_Icc hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht.le hne
  have hl_pos : 0 < equalLeft ρ₀ u₀ ρ_b u_b t := hl0.lt_of_ne' fun h0 ↦ by
    have hGl : bdryPotential ρ_b u_b (equalLeft ρ₀ u₀ ρ_b u_b t) t = 0 :=
      hzeroG _ ⟨le_rfl, hlt.le⟩
    rw [h0] at hGl
    exact (bdryPotential_zero_space_neg hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht).ne hGl
  refine ⟨hl_pos, fun x hx ↦ ?_⟩
  have hGx : bdryPotential ρ_b u_b x t = 0 := hzeroG x (hIcc ▸ hx)
  exact ⟨hx.2.trans hGx, hGx⟩

/-- When $t > 0$ and $\mathrm{int}(I(t)) \ne \emptyset$, $\tau_*(x, t) = \tau^*(x, t) = 0$ for all
$x \in (l(t), r(t)]$. -/
theorem tauMin_eq_zero_and_tauMax_eq_zero_on_Ioc_equalPotentialSet {t : ℝ} (ht : 0 < t)
    (hint : (interior (equalPotentialSet ρ₀ u₀ ρ_b u_b t)).Nonempty) :
    ∀ x ∈ Set.Ioc (equalLeft ρ₀ u₀ ρ_b u_b t) (equalRight ρ₀ u₀ ρ_b u_b t),
      tauMin ρ_b u_b x t = 0 ∧ tauMax ρ_b u_b x t = 0 := by
  obtain ⟨hne, _⟩ := (interior_equalPotentialSet_nonempty_iff hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd
    hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht.le).mp hint
  obtain ⟨hl0, _, _, _⟩ := equalLeft_le_equalRight hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht.le hne
  exact tauMin_tauMax_eq_zero_on_Ioc_of_eq hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hl0
    (bdryPotential_equalLeft_eq_equalRight hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht.le hne)

/-- When $t > 0$ and $\mathrm{int}(I(t)) \ne \emptyset$, $\tau_*(l(t), t) = 0$. -/
theorem tauMin_equalLeft_eq_zero {t : ℝ} (ht : 0 < t)
    (hint : (interior (equalPotentialSet ρ₀ u₀ ρ_b u_b t)).Nonempty) :
    tauMin ρ_b u_b (equalLeft ρ₀ u₀ ρ_b u_b t) t = 0 := by
  obtain ⟨hne, hlt⟩ := (interior_equalPotentialSet_nonempty_iff hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd
    hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht.le).mp hint
  obtain ⟨hl0, _, _, _⟩ := equalLeft_le_equalRight hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht.le hne
  exact tauMin_left_eq_zero_of_eq hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hl0 hlt
    (bdryPotential_equalLeft_eq_equalRight hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht.le hne)

/-- When $t > 0$ and $\mathrm{int}(I(t)) \ne \emptyset$, $y_*(x, t) = 0$ for all $x \in I(t)$, and
in particular $y_*(r(t), t) = 0$. -/
theorem yMin_equalRight_eq_zero {t : ℝ} (ht : 0 < t)
    (hint : (interior (equalPotentialSet ρ₀ u₀ ρ_b u_b t)).Nonempty) :
    yMin ρ₀ u₀ (equalRight ρ₀ u₀ ρ_b u_b t) t = 0 ∧
      ∀ x ∈ equalPotentialSet ρ₀ u₀ ρ_b u_b t, yMin ρ₀ u₀ x t = 0 := by
  obtain ⟨hne, _⟩ := (interior_equalPotentialSet_nonempty_iff hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd
    hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht.le).mp hint
  have hr := (equalLeft_le_equalRight hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht.le hne).2.2.2
  have hzero := (initPotential_eq_zero_and_bdryPotential_eq_zero_of_mem_equalPotentialSet
    hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd
    ht hint).2
  have hall : ∀ x ∈ equalPotentialSet ρ₀ u₀ ρ_b u_b t, yMin ρ₀ u₀ x t = 0 := fun x hx ↦
    le_antisymm (yMin_le_of_mem_initArgmin hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      ⟨le_rfl, (initPotentialFun_zero ρ₀ u₀ x t).trans (hzero x hx).1.symm⟩)
      (yMin_nonneg hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd x t)
  exact ⟨hall _ hr, hall⟩

/-- When $t > 0$ and $\mathrm{int}(I(t)) \ne \emptyset$, $y_*(x, t) = y^*(x, t) = 0$ for all
$x \in [l(t), r(t))$. -/
theorem yMin_eq_zero_and_yMax_eq_zero_on_Ico_equalPotentialSet {t : ℝ} (ht : 0 < t)
    (hint : (interior (equalPotentialSet ρ₀ u₀ ρ_b u_b t)).Nonempty) :
    ∀ x ∈ Set.Ico (equalLeft ρ₀ u₀ ρ_b u_b t) (equalRight ρ₀ u₀ ρ_b u_b t),
      yMin ρ₀ u₀ x t = 0 ∧ yMax ρ₀ u₀ x t = 0 := by
  obtain ⟨hne, _⟩ := (interior_equalPotentialSet_nonempty_iff hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd
    hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht.le).mp hint
  have hIcc := equalPotentialSet_eq_Icc hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht.le hne
  obtain ⟨hyr, hyall⟩ := yMin_equalRight_eq_zero hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht hint
  intro x ⟨hxl, hxr⟩
  have hym : yMax ρ₀ u₀ x t = 0 := le_antisymm
    ((yMax_le_yMin_of_lt hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hxr t).trans_eq hyr)
    (yMax_nonneg hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd x t)
  exact ⟨hyall x (hIcc ▸ ⟨hxl, hxr.le⟩), hym⟩

/-- Along any segment from $(0, 0)$ to a zero-potential point $(x, t)$ ($x \ge 0$, $t > 0$,
$F(x, t) = G(x, t) = 0$), every rescaled point $(c x, c t)$ for $c \in [0, 1]$ lies in
$I(c t)$. -/
theorem mul_mem_equalPotentialSet_of_eq_zero {x t c : ℝ} (hx : 0 ≤ x) (ht : 0 < t)
    (hF0 : initPotential ρ₀ u₀ x t = 0) (hG0 : bdryPotential ρ_b u_b x t = 0)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    c * x ∈ equalPotentialSet ρ₀ u₀ ρ_b u_b (c * t) := by
  rcases hc1.eq_or_lt with rfl | hclt
  · simpa using ⟨hx, hF0.trans hG0.symm⟩
  · have hne : (c * x, c * t) ≠ (x, t) := fun h ↦ by
      have := (Prod.ext_iff.mp h).2; nlinarith
    have hsegF : (c * x, c * t) ∈ segment ℝ ((0 : ℝ), (0 : ℝ)) (x, t) :=
      ⟨1 - c, c, sub_nonneg.mpr hc1, hc0, sub_add_cancel 1 c, by ext <;> simp⟩
    have hsegG : (c * x, c * t) ∈ segment ℝ (x, t) ((0 : ℝ), (0 : ℝ)) :=
      ⟨c, 1 - c, hc0, sub_nonneg.mpr hc1, add_sub_cancel c 1, by ext <;> simp⟩
    have hargF := initArgmin_eq_singleton_along_segment hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      ⟨le_rfl, (initPotentialFun_zero ρ₀ u₀ x t).trans hF0.symm⟩ hsegF hne
    have hargG := bdryArgmin_eq_singleton_along_segment hρb_meas hub_meas hρb_pos hub_pos hρb_bdd
      hub_bdd hx ⟨le_rfl, (bdryPotentialFun_zero ρ_b u_b x t).trans hG0.symm⟩ hsegG hne
    have hFc : initPotential ρ₀ u₀ (c * x) (c * t) = 0 := by
      have h0 : (0 : ℝ) ∈ initArgmin ρ₀ u₀ (c * x) (c * t) := hargF ▸ rfl
      exact h0.2.symm.trans (initPotentialFun_zero ρ₀ u₀ (c * x) (c * t))
    have hGc : bdryPotential ρ_b u_b (c * x) (c * t) = 0 := by
      have h0 : (0 : ℝ) ∈ bdryArgmin ρ_b u_b (c * x) (c * t) := hargG ▸ rfl
      exact h0.2.symm.trans (bdryPotentialFun_zero ρ_b u_b (c * x) (c * t))
    exact ⟨mul_nonneg hc0 hx, hFc.trans hGc.symm⟩

/-- If $0 < t' < t$ and $\mathrm{int}(I(t)) \ne \emptyset$, then
$\mathrm{int}(I(t')) \ne \emptyset$. -/
theorem interior_equalPotentialSet_nonempty_of_lt {t' t : ℝ} (ht' : 0 < t') (htt : t' < t)
    (hint : (interior (equalPotentialSet ρ₀ u₀ ρ_b u_b t)).Nonempty) :
    (interior (equalPotentialSet ρ₀ u₀ ρ_b u_b t')).Nonempty := by
  have ht : 0 < t := ht'.trans htt
  obtain ⟨hne, hlt⟩ := (interior_equalPotentialSet_nonempty_iff hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd
    hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht.le).mp hint
  obtain ⟨hl0, hlr, hl, hr⟩ := equalLeft_le_equalRight hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht.le hne
  have hzero := (initPotential_eq_zero_and_bdryPotential_eq_zero_of_mem_equalPotentialSet
    hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd
    ht hint).2
  set c := t' / t
  have hc0 : 0 < c := div_pos ht' ht
  have hc1 : c ≤ 1 := (div_le_one ht).mpr htt.le
  have hct : c * t = t' := div_mul_cancel₀ t' ht.ne'
  have hcl : c * equalLeft ρ₀ u₀ ρ_b u_b t ∈ equalPotentialSet ρ₀ u₀ ρ_b u_b t' :=
    hct ▸ mul_mem_equalPotentialSet_of_eq_zero hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hl0 ht (hzero _ hl).1 (hzero _ hl).2
      hc0.le hc1
  have hcr : c * equalRight ρ₀ u₀ ρ_b u_b t ∈ equalPotentialSet ρ₀ u₀ ρ_b u_b t' :=
    hct ▸ mul_mem_equalPotentialSet_of_eq_zero hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd (hl0.trans hlr) ht (hzero _ hr).1
      (hzero _ hr).2 hc0.le hc1
  rw [interior_equalPotentialSet_nonempty_iff hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht'.le]
  have hK' := isCompact_equalPotentialSet hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht'.le
  exact ⟨⟨_, hcl⟩, (csInf_le hK'.bddBelow hcl).trans_lt
    ((mul_lt_mul_of_pos_left hlt hc0).trans_le (le_csSup hK'.bddAbove hcr))⟩

/-- When $t > 0$ and $\mathrm{int}(I(t)) \ne \emptyset$, the space-time equal-potential region
$\{(x, s) \mid s \in [0, t], x \in I(s)\}$ is star-shaped with respect to $(0, 0)$. -/
theorem starConvex_zero_iUnion_equalPotentialSet {t : ℝ} (ht : 0 < t)
    (hint : (interior (equalPotentialSet ρ₀ u₀ ρ_b u_b t)).Nonempty) :
    StarConvex ℝ (0 : ℝ × ℝ)
      {p : ℝ × ℝ | p.2 ∈ Set.Icc 0 t ∧ p.1 ∈ equalPotentialSet ρ₀ u₀ ρ_b u_b p.2} := by
  rintro ⟨x, s⟩ ⟨⟨hs0, hst⟩, hxs⟩ a b ha hb hab
  change 0 ≤ s at hs0
  change s ≤ t at hst
  change x ∈ equalPotentialSet ρ₀ u₀ ρ_b u_b s at hxs
  have hb1 : b ≤ 1 := by linarith
  simp only [smul_zero, zero_add, Prod.smul_mk, smul_eq_mul, Set.mem_ofPred_eq]
  refine ⟨⟨mul_nonneg hb hs0, by nlinarith⟩, ?_⟩
  rcases hs0.eq_or_lt with rfl | hs_pos
  · have hx0 : x = 0 := by
      rwa [equalPotentialSet_zero_time hρ₀_meas hρ₀_pos hρ₀_bdd
        hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd, Set.mem_singleton_iff] at hxs
    subst hx0; simp [equalPotentialSet_zero_time hρ₀_meas hρ₀_pos hρ₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd]
  · have hint_s : (interior (equalPotentialSet ρ₀ u₀ ρ_b u_b s)).Nonempty := by
      rcases hst.eq_or_lt with rfl | hslt
      · exact hint
      · exact interior_equalPotentialSet_nonempty_of_lt hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
          hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hs_pos hslt hint
    have hzero := (initPotential_eq_zero_and_bdryPotential_eq_zero_of_mem_equalPotentialSet
      hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd
      hs_pos hint_s).2 x hxs
    exact mul_mem_equalPotentialSet_of_eq_zero hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hxs.1 hs_pos hzero.1 hzero.2 hb hb1

/-- If $0 < t' < t$ and $\mathrm{int}(I(t')) = \emptyset$, then
$\mathrm{int}(I(t)) = \emptyset$. -/
theorem interior_equalPotentialSet_eq_empty_of_lt {t' t : ℝ} (ht' : 0 < t') (htt : t' < t)
    (hemp : interior (equalPotentialSet ρ₀ u₀ ρ_b u_b t') = ∅) :
    interior (equalPotentialSet ρ₀ u₀ ρ_b u_b t) = ∅ := by
  by_contra hne
  exact Set.nonempty_iff_ne_empty.mp (interior_equalPotentialSet_nonempty_of_lt
    hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd
    ht' htt (Set.nonempty_iff_ne_empty.mpr hne)) hemp

/-- If $0 < t' < t$ and $I(t')$ has at most one point, then $I(t)$ has at most one point. -/
theorem subsingleton_equalPotentialSet_of_lt {t' t : ℝ} (ht' : 0 < t') (htt : t' < t)
    (hsub : (equalPotentialSet ρ₀ u₀ ρ_b u_b t').Subsingleton) :
    (equalPotentialSet ρ₀ u₀ ρ_b u_b t).Subsingleton := by
  have ht : 0 < t := ht'.trans htt
  have hemp' : interior (equalPotentialSet ρ₀ u₀ ρ_b u_b t') = ∅ := by
    by_contra hne
    obtain ⟨hne_set, hlt⟩ := (interior_equalPotentialSet_nonempty_iff hρ₀_meas hu₀_meas hρ₀_pos
      hρ₀_bdd hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht'.le).mp
        (Set.nonempty_iff_ne_empty.mpr hne)
    obtain ⟨_, _, hl, hr⟩ := equalLeft_le_equalRight hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht'.le hne_set
    exact hlt.ne (hsub hl hr)
  have hemp := interior_equalPotentialSet_eq_empty_of_lt hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht' htt hemp'
  intro x hx y hy
  have hne_t : (equalPotentialSet ρ₀ u₀ ρ_b u_b t).Nonempty := ⟨x, hx⟩
  have hnot : ¬ equalLeft ρ₀ u₀ ρ_b u_b t < equalRight ρ₀ u₀ ρ_b u_b t := fun hlt ↦
    Set.nonempty_iff_ne_empty.mp ((interior_equalPotentialSet_nonempty_iff hρ₀_meas hu₀_meas
      hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht.le).mpr
        ⟨hne_t, hlt⟩) hemp
  have hIcc := equalPotentialSet_eq_Icc hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht.le hne_t
  rw [hIcc] at hx hy
  linarith [hx.1, hx.2, hy.1, hy.2]

/-- If $0 < t' < t$, $I(t')$ and $I(t)$ are nonempty, and $l(t') = r(t')$, then $l(t) = r(t)$ and
$I(t) = \{l(t)\}$. -/
theorem equalLeft_eq_equalRight_of_lt {t' t : ℝ} (ht' : 0 < t') (htt : t' < t)
    (hne' : (equalPotentialSet ρ₀ u₀ ρ_b u_b t').Nonempty)
    (hne : (equalPotentialSet ρ₀ u₀ ρ_b u_b t).Nonempty)
    (heq' : equalLeft ρ₀ u₀ ρ_b u_b t' = equalRight ρ₀ u₀ ρ_b u_b t') :
    equalLeft ρ₀ u₀ ρ_b u_b t = equalRight ρ₀ u₀ ρ_b u_b t ∧
      equalPotentialSet ρ₀ u₀ ρ_b u_b t = {equalLeft ρ₀ u₀ ρ_b u_b t} := by
  have hsub' : (equalPotentialSet ρ₀ u₀ ρ_b u_b t').Subsingleton := by
    rw [equalPotentialSet_eq_Icc hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht'.le hne', heq', Set.Icc_self]
    exact Set.subsingleton_singleton
  have hsub := subsingleton_equalPotentialSet_of_lt hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht' htt hsub'
  obtain ⟨_, _, hl, hr⟩ := equalLeft_le_equalRight hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd (ht'.trans htt).le hne
  have hlr : equalLeft ρ₀ u₀ ρ_b u_b t = equalRight ρ₀ u₀ ρ_b u_b t := hsub hl hr
  refine ⟨hlr, ?_⟩
  rw [equalPotentialSet_eq_Icc hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd (ht'.trans htt).le hne, hlr, Set.Icc_self]

end EqualPotentialSet

end Papers.arxiv_2104_10537
