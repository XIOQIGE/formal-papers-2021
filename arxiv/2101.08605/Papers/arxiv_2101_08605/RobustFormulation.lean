module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Denis Trillet, Pierre Duysinx, Eduardo
   Fernández, "Analytical relationships for imposing minimum length scale in the robust Topology
   Optimization formulation", arXiv:2101.08605, https://arxiv.org/abs/2101.08605. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Papers.arxiv_2101_08605.ThreeFieldScheme

/-!
# Robust Topology Optimization Formulations (Eq. 4 and Section 6.3)

Formalizes the full min-max robust topology optimization problem (Eq. 4, `Eq:compMini`) and
the comparison between the two simplified monotone-objective formulations **P.I** and **P.II**
in Section 6.3 (Eq. 21, `EQ:OPTIS_Non_Robust`) of Denis Trillet, Pierre Duysinx, and Eduardo
Fernández, *Note on the minimum length scale and its defining parameters* (`arXiv:2101.08605`).

## Main declarations

- `boxDomain`: box design-variable domain `{ρ | ∀ i, ρ i ∈ Set.Icc 0 1}`.
- `fullRobustObjective`: worst-case objective `max (c ρ̄_ero) (max (c ρ̄_int) (c ρ̄_dil))`
  (Eq. 4).
- `dilatedVolumeFeasible`: feasible set `{ρ ∈ boxDomain ι | ∑ i, vol i * ρ̄_dil i ≤ vMaxDil}`
  (Eq. 4 and Problem P.II in Eq. 21).
- `simplifiedObjective`: eroded-field objective `c ρ̄_ero` used in P.I and P.II (Eq. 21).
- `problemIFeasible` / `problemIIFeasible`: feasible sets of formulations P.I and P.II (Eq. 21).
- `fullRobustObjective_eq_simplifiedObjective_of_antitone`: reduction of the min-max objective
  to `c ρ̄_ero` when `c` is antitone with respect to the density field (`Article.tex:936`).
- `problemI_feasible_invariant_etaDil`, `problemI_objective_invariant_etaDil`,
  `problemI_infValue_invariant_etaDil`, `problemI_minimizers_invariant_etaDil`: invariance of
  P.I under arbitrary changes of the dilation threshold `η_dil` (`Article.tex:969, 973`).
- `problemI_eq_problemII_at_etaInt`: equivalence of P.I with P.II at `η_dil = η_int` when
  `vMaxDil = vMaxInt` (`Article.tex:973`).
- `problemI_vs_problemII_separation`: explicit single-element (`Unit`) witness showing that
  lowering `η_dil` from `1 / 2` to `1 / 4` strictly shrinks the feasible set and strictly
  raises the optimal value of P.II while leaving P.I unchanged.

## Source correspondence

- `Eq:compMini` (`Article.tex:184–192`): `boxDomain`, `fullRobustObjective`,
  `dilatedVolumeFeasible`.
- `EQ:OPTIS_Non_Robust` (`Article.tex:953–966`): `simplifiedObjective`, `problemIFeasible`,
  `problemIIFeasible`.
- Section 6.3 (`Article.tex:934–1030`): `fullRobustObjective_eq_simplifiedObjective_of_antitone`,
  `problemI_feasible_invariant_etaDil`, `problemI_objective_invariant_etaDil`,
  `problemI_infValue_invariant_etaDil`, `problemI_minimizers_invariant_etaDil`,
  `problemI_eq_problemII_at_etaInt`, `problemI_vs_problemII_separation`.
-/

public section

namespace Papers.arxiv_2101_08605

noncomputable section

private lemma threeFieldProjection_fst {ι : Type*} (β η_ero η_int η_dil : ℝ)
    (ρtilde : ι → ℝ) :
    (threeFieldProjection β η_ero η_int η_dil ρtilde).1 =
      fun i ↦ smoothedHeaviside β η_ero (ρtilde i) :=
  rfl

private lemma threeFieldProjection_snd_fst {ι : Type*} (β η_ero η_int η_dil : ℝ)
    (ρtilde : ι → ℝ) :
    (threeFieldProjection β η_ero η_int η_dil ρtilde).2.1 =
      fun i ↦ smoothedHeaviside β η_int (ρtilde i) :=
  rfl

private lemma threeFieldProjection_snd_snd {ι : Type*} (β η_ero η_int η_dil : ℝ)
    (ρtilde : ι → ℝ) :
    (threeFieldProjection β η_ero η_int η_dil ρtilde).2.2 =
      fun i ↦ smoothedHeaviside β η_dil (ρtilde i) :=
  rfl

/-! ### Box design domain and full min-max robust formulation (Eq. 4) -/

/-- Box design-variable domain `[0, 1]^ι` (`0 ≤ ρ_i ≤ 1` for all `i`, Eq. 4 & Eq. 21). -/
@[expose]
def boxDomain (ι : Type*) : Set (ι → ℝ) :=
  {ρ | ∀ i, ρ i ∈ Set.Icc (0 : ℝ) 1}

lemma boxDomain_def (ι : Type*) :
    boxDomain ι = {ρ | ∀ i, ρ i ∈ Set.Icc (0 : ℝ) 1} :=
  rfl

@[simp]
lemma mem_boxDomain {ι : Type*} {ρ : ι → ℝ} :
    ρ ∈ boxDomain ι ↔ ∀ i, ρ i ∈ Set.Icc (0 : ℝ) 1 :=
  Iff.rfl

/-- Worst-case objective `max(c(ρ̄_ero), c(ρ̄_int), c(ρ̄_dil))` of the full min-max robust
topology optimization formulation (Eq. 4 of `arXiv:2101.08605`). -/
@[expose]
def fullRobustObjective {ι : Type*} (c : (ι → ℝ) → ℝ) (β η_ero η_int η_dil : ℝ)
    (ρtilde : (ι → ℝ) → (ι → ℝ)) (ρ : ι → ℝ) : ℝ :=
  let p := threeFieldProjection β η_ero η_int η_dil (ρtilde ρ)
  max (c p.1) (max (c p.2.1) (c p.2.2))

lemma fullRobustObjective_apply {ι : Type*} (c : (ι → ℝ) → ℝ) (β η_ero η_int η_dil : ℝ)
    (ρtilde : (ι → ℝ) → (ι → ℝ)) (ρ : ι → ℝ) :
    fullRobustObjective c β η_ero η_int η_dil ρtilde ρ =
      let p := threeFieldProjection β η_ero η_int η_dil (ρtilde ρ)
      max (c p.1) (max (c p.2.1) (c p.2.2)) :=
  rfl

/-- Feasible design set `{ρ ∈ [0, 1]^ι | vᵀ ρ̄_dil ≤ V*_dil}` enforcing the volume bound on
the dilated field (Eq. 4 and Problem P.II in Eq. 21 of `arXiv:2101.08605`). -/
@[expose]
def dilatedVolumeFeasible {ι : Type*} [Fintype ι] (vol : ι → ℝ) (vMaxDil : ℝ)
    (β η_ero η_int η_dil : ℝ) (ρtilde : (ι → ℝ) → (ι → ℝ)) : Set (ι → ℝ) :=
  {ρ ∈ boxDomain ι |
    ∑ i, vol i * (threeFieldProjection β η_ero η_int η_dil (ρtilde ρ)).2.2 i ≤ vMaxDil}

lemma dilatedVolumeFeasible_def {ι : Type*} [Fintype ι] (vol : ι → ℝ) (vMaxDil : ℝ)
    (β η_ero η_int η_dil : ℝ) (ρtilde : (ι → ℝ) → (ι → ℝ)) :
    dilatedVolumeFeasible vol vMaxDil β η_ero η_int η_dil ρtilde =
      {ρ ∈ boxDomain ι |
        ∑ i, vol i * (threeFieldProjection β η_ero η_int η_dil (ρtilde ρ)).2.2 i ≤ vMaxDil} :=
  rfl

@[simp]
lemma mem_dilatedVolumeFeasible {ι : Type*} [Fintype ι] {vol : ι → ℝ} {vMaxDil : ℝ}
    {β η_ero η_int η_dil : ℝ} {ρtilde : (ι → ℝ) → (ι → ℝ)} {ρ : ι → ℝ} :
    ρ ∈ dilatedVolumeFeasible vol vMaxDil β η_ero η_int η_dil ρtilde ↔
      ρ ∈ boxDomain ι ∧
        ∑ i, vol i * (threeFieldProjection β η_ero η_int η_dil (ρtilde ρ)).2.2 i ≤ vMaxDil :=
  Iff.rfl

/-! ### Simplified monotone-objective formulations P.I and P.II (Eq. 21) -/

/-- Simplified objective `c(ρ̄_ero)` evaluated solely on the eroded design field in
formulations P.I and P.II (Eq. 21 of `arXiv:2101.08605`). -/
@[expose]
def simplifiedObjective {ι : Type*} (c : (ι → ℝ) → ℝ) (β η_ero η_int η_dil : ℝ)
    (ρtilde : (ι → ℝ) → (ι → ℝ)) (ρ : ι → ℝ) : ℝ :=
  c (threeFieldProjection β η_ero η_int η_dil (ρtilde ρ)).1

@[simp]
lemma simplifiedObjective_apply {ι : Type*} (c : (ι → ℝ) → ℝ) (β η_ero η_int η_dil : ℝ)
    (ρtilde : (ι → ℝ) → (ι → ℝ)) (ρ : ι → ℝ) :
    simplifiedObjective c β η_ero η_int η_dil ρtilde ρ =
      c (threeFieldProjection β η_ero η_int η_dil (ρtilde ρ)).1 :=
  rfl

lemma simplifiedObjective_le_fullRobustObjective {ι : Type*} (c : (ι → ℝ) → ℝ)
    (β η_ero η_int η_dil : ℝ) (ρtilde : (ι → ℝ) → (ι → ℝ)) (ρ : ι → ℝ) :
    simplifiedObjective c β η_ero η_int η_dil ρtilde ρ ≤
      fullRobustObjective c β η_ero η_int η_dil ρtilde ρ :=
  le_max_left _ _

/-- When `c` decreases monotonically with the density field (such as structural or thermal
compliance) and `0 < η_dil ≤ η_int ≤ η_ero`, `0 < β`, the worst-case min-max objective
coincides with the eroded-field objective `simplifiedObjective` (`Article.tex:936`). -/
theorem fullRobustObjective_eq_simplifiedObjective_of_antitone {ι : Type*}
    {c : (ι → ℝ) → ℝ} (hc : Antitone c) {β η_ero η_int η_dil : ℝ}
    (hβ : 0 < β) (hdil : η_dil ≤ η_int) (hero : η_int ≤ η_ero)
    {ρtilde : (ι → ℝ) → (ι → ℝ)} {ρ : ι → ℝ}
    (hρ : ∀ i, ρtilde ρ i ∈ Set.Icc (0 : ℝ) 1) :
    fullRobustObjective c β η_ero η_int η_dil ρtilde ρ =
      simplifiedObjective c β η_ero η_int η_dil ρtilde ρ := by
  obtain ⟨h1, h2⟩ := threeFieldProjection_ordered hβ hdil hero hρ
  have hc1 : c (threeFieldProjection β η_ero η_int η_dil (ρtilde ρ)).2.1 ≤
      c (threeFieldProjection β η_ero η_int η_dil (ρtilde ρ)).1 := hc h1
  have hc2 : c (threeFieldProjection β η_ero η_int η_dil (ρtilde ρ)).2.2 ≤
      c (threeFieldProjection β η_ero η_int η_dil (ρtilde ρ)).2.1 := hc h2
  rw [fullRobustObjective_apply, simplifiedObjective_apply]
  dsimp only
  rw [max_eq_left hc2, max_eq_left hc1]

/-- Feasible design set `{ρ ∈ [0, 1]^ι | vᵀ ρ̄_int ≤ V*_int}` of simplified formulation P.I,
which imposes the volume restriction directly on the intermediate field (Eq. 21 of
`arXiv:2101.08605`). -/
@[expose]
def problemIFeasible {ι : Type*} [Fintype ι] (vol : ι → ℝ) (vMaxInt : ℝ)
    (β η_ero η_int η_dil : ℝ) (ρtilde : (ι → ℝ) → (ι → ℝ)) : Set (ι → ℝ) :=
  {ρ ∈ boxDomain ι |
    ∑ i, vol i * (threeFieldProjection β η_ero η_int η_dil (ρtilde ρ)).2.1 i ≤ vMaxInt}

lemma problemIFeasible_def {ι : Type*} [Fintype ι] (vol : ι → ℝ) (vMaxInt : ℝ)
    (β η_ero η_int η_dil : ℝ) (ρtilde : (ι → ℝ) → (ι → ℝ)) :
    problemIFeasible vol vMaxInt β η_ero η_int η_dil ρtilde =
      {ρ ∈ boxDomain ι |
        ∑ i, vol i * (threeFieldProjection β η_ero η_int η_dil (ρtilde ρ)).2.1 i ≤ vMaxInt} :=
  rfl

@[simp]
lemma mem_problemIFeasible {ι : Type*} [Fintype ι] {vol : ι → ℝ} {vMaxInt : ℝ}
    {β η_ero η_int η_dil : ℝ} {ρtilde : (ι → ℝ) → (ι → ℝ)} {ρ : ι → ℝ} :
    ρ ∈ problemIFeasible vol vMaxInt β η_ero η_int η_dil ρtilde ↔
      ρ ∈ boxDomain ι ∧
        ∑ i, vol i * (threeFieldProjection β η_ero η_int η_dil (ρtilde ρ)).2.1 i ≤ vMaxInt :=
  Iff.rfl

/-- Feasible design set `{ρ ∈ [0, 1]^ι | vᵀ ρ̄_dil ≤ V*_dil}` of simplified formulation P.II,
which imposes the volume restriction on the dilated field (Eq. 21 of `arXiv:2101.08605`). -/
@[expose]
def problemIIFeasible {ι : Type*} [Fintype ι] (vol : ι → ℝ) (vMaxDil : ℝ)
    (β η_ero η_int η_dil : ℝ) (ρtilde : (ι → ℝ) → (ι → ℝ)) : Set (ι → ℝ) :=
  dilatedVolumeFeasible vol vMaxDil β η_ero η_int η_dil ρtilde

@[simp]
lemma problemIIFeasible_eq_dilatedVolumeFeasible {ι : Type*} [Fintype ι] (vol : ι → ℝ)
    (vMaxDil : ℝ) (β η_ero η_int η_dil : ℝ) (ρtilde : (ι → ℝ) → (ι → ℝ)) :
    problemIIFeasible vol vMaxDil β η_ero η_int η_dil ρtilde =
      dilatedVolumeFeasible vol vMaxDil β η_ero η_int η_dil ρtilde :=
  rfl

lemma mem_problemIIFeasible {ι : Type*} [Fintype ι] {vol : ι → ℝ} {vMaxDil : ℝ}
    {β η_ero η_int η_dil : ℝ} {ρtilde : (ι → ℝ) → (ι → ℝ)} {ρ : ι → ℝ} :
    ρ ∈ problemIIFeasible vol vMaxDil β η_ero η_int η_dil ρtilde ↔
      ρ ∈ boxDomain ι ∧
        ∑ i, vol i * (threeFieldProjection β η_ero η_int η_dil (ρtilde ρ)).2.2 i ≤ vMaxDil :=
  Iff.rfl

/-! ### Invariance of P.I under `η_dil` and equivalence with P.II at `η_dil = η_int` -/

/-- In formulation P.I, the feasible set `{ρ ∈ [0, 1]^ι | vᵀ ρ̄_int ≤ V*_int}` is completely
independent of the dilation threshold `η_dil` (Section 6.3, Eq. 21 of `arXiv:2101.08605`). -/
theorem problemI_feasible_invariant_etaDil {ι : Type*} [Fintype ι]
    (vol : ι → ℝ) (vMaxInt β η_ero η_int η_dil₁ η_dil₂ : ℝ)
    (ρtilde : (ι → ℝ) → (ι → ℝ)) :
    problemIFeasible vol vMaxInt β η_ero η_int η_dil₁ ρtilde =
      problemIFeasible vol vMaxInt β η_ero η_int η_dil₂ ρtilde := by
  ext ρ
  simp only [mem_problemIFeasible, threeFieldProjection_snd_fst]

/-- In formulation P.I, the objective function `c(ρ̄_ero)` is independent of the dilation
threshold `η_dil` (Section 6.3, Eq. 21 of `arXiv:2101.08605`). -/
theorem problemI_objective_invariant_etaDil {ι : Type*}
    (c : (ι → ℝ) → ℝ) (β η_ero η_int η_dil₁ η_dil₂ : ℝ)
    (ρtilde : (ι → ℝ) → (ι → ℝ)) :
    simplifiedObjective c β η_ero η_int η_dil₁ ρtilde =
      simplifiedObjective c β η_ero η_int η_dil₂ ρtilde := by
  ext ρ
  simp only [simplifiedObjective_apply, threeFieldProjection_fst]

/-- In formulation P.I, the infimal objective value `inf {c(ρ̄_ero(ρ)) | ρ ∈ Feas_I}` is
invariant under any change of the dilation threshold `η_dil` (Section 6.3 of
`arXiv:2101.08605`). -/
theorem problemI_infValue_invariant_etaDil {ι : Type*} [Fintype ι]
    (c : (ι → ℝ) → ℝ) (vol : ι → ℝ) (vMaxInt β η_ero η_int η_dil₁ η_dil₂ : ℝ)
    (ρtilde : (ι → ℝ) → (ι → ℝ)) :
    sInf (simplifiedObjective c β η_ero η_int η_dil₁ ρtilde ''
        problemIFeasible vol vMaxInt β η_ero η_int η_dil₁ ρtilde) =
      sInf (simplifiedObjective c β η_ero η_int η_dil₂ ρtilde ''
        problemIFeasible vol vMaxInt β η_ero η_int η_dil₂ ρtilde) := by
  rw [problemI_objective_invariant_etaDil c β η_ero η_int η_dil₁ η_dil₂ ρtilde,
      problemI_feasible_invariant_etaDil vol vMaxInt β η_ero η_int η_dil₁ η_dil₂ ρtilde]

/-- In formulation P.I, the set of global minimizers
`{ρ ∈ Feas_I | ∀ ρ' ∈ Feas_I, obj(ρ) ≤ obj(ρ')}` is invariant under any change of the
dilation threshold `η_dil` (Section 6.3 of `arXiv:2101.08605`). -/
theorem problemI_minimizers_invariant_etaDil {ι : Type*} [Fintype ι]
    (c : (ι → ℝ) → ℝ) (vol : ι → ℝ) (vMaxInt β η_ero η_int η_dil₁ η_dil₂ : ℝ)
    (ρtilde : (ι → ℝ) → (ι → ℝ)) :
    {ρ ∈ problemIFeasible vol vMaxInt β η_ero η_int η_dil₁ ρtilde |
        ∀ ρ' ∈ problemIFeasible vol vMaxInt β η_ero η_int η_dil₁ ρtilde,
          simplifiedObjective c β η_ero η_int η_dil₁ ρtilde ρ ≤
            simplifiedObjective c β η_ero η_int η_dil₁ ρtilde ρ'} =
      {ρ ∈ problemIFeasible vol vMaxInt β η_ero η_int η_dil₂ ρtilde |
        ∀ ρ' ∈ problemIFeasible vol vMaxInt β η_ero η_int η_dil₂ ρtilde,
          simplifiedObjective c β η_ero η_int η_dil₂ ρtilde ρ ≤
            simplifiedObjective c β η_ero η_int η_dil₂ ρtilde ρ'} := by
  rw [problemI_objective_invariant_etaDil c β η_ero η_int η_dil₁ η_dil₂ ρtilde,
      problemI_feasible_invariant_etaDil vol vMaxInt β η_ero η_int η_dil₁ η_dil₂ ρtilde]

/-- Formulation P.I (with any `η_dil_any`) has the exact same feasible set as formulation P.II
evaluated at `η_dil = η_int` when `vMaxDil = vMaxInt` (`Article.tex:973`). -/
theorem problemI_eq_problemII_at_etaInt {ι : Type*} [Fintype ι]
    (vol : ι → ℝ) (vMaxInt β η_ero η_int η_dil_any : ℝ)
    (ρtilde : (ι → ℝ) → (ι → ℝ)) :
    problemIFeasible vol vMaxInt β η_ero η_int η_dil_any ρtilde =
      problemIIFeasible vol vMaxInt β η_ero η_int η_int ρtilde := by
  ext ρ
  simp only [mem_problemIFeasible, mem_problemIIFeasible, threeFieldProjection_snd_fst,
    threeFieldProjection_snd_snd]

/-- When `vMaxDil = vMaxInt`, the infimal objective value of P.I (for any `η_dil_any`) equals
the infimal objective value of P.II with `η_dil = η_int` (`Article.tex:973`). -/
theorem problemI_infValue_eq_problemII_at_etaInt {ι : Type*} [Fintype ι]
    (c : (ι → ℝ) → ℝ) (vol : ι → ℝ) (vMaxInt β η_ero η_int η_dil_any : ℝ)
    (ρtilde : (ι → ℝ) → (ι → ℝ)) :
    sInf (simplifiedObjective c β η_ero η_int η_dil_any ρtilde ''
        problemIFeasible vol vMaxInt β η_ero η_int η_dil_any ρtilde) =
      sInf (simplifiedObjective c β η_ero η_int η_int ρtilde ''
        problemIIFeasible vol vMaxInt β η_ero η_int η_int ρtilde) := by
  rw [problemI_objective_invariant_etaDil c β η_ero η_int η_dil_any η_int ρtilde,
      problemI_eq_problemII_at_etaInt vol vMaxInt β η_ero η_int η_dil_any ρtilde]

/-! ### Explicit separation witness between P.I and P.II under varying `η_dil` -/

private lemma unit_sum_eq (f : Unit → ℝ) :
    ∑ i : Unit, (1 : ℝ) * f i = f () := by
  simp

private lemma smoothedHeaviside_two_half_half :
    smoothedHeaviside 2 (1 / 2) (1 / 2) = 1 / 2 := by
  rw [smoothedHeaviside_def]
  have h0 : (2 : ℝ) * (1 / 2 - 1 / 2) = 0 := by norm_num
  have h1 : (2 : ℝ) * (1 - 1 / 2) = 1 := by norm_num
  have h2 : (2 : ℝ) * (1 / 2) = 1 := by norm_num
  rw [h0, h1, h2, Real.tanh_zero, add_zero]
  have hpos : 0 < Real.tanh 1 := by
    rw [Real.tanh_eq]
    exact div_pos (by linarith [Real.exp_lt_exp.mpr (by norm_num : (-1 : ℝ) < 1)]) (by positivity)
  have hne : Real.tanh 1 ≠ 0 := hpos.ne'
  field_simp [hne]
  norm_num

private lemma tanh_half_gt_one_third :
    (1 / 3 : ℝ) < Real.tanh (1 / 2) := by
  rw [Real.tanh_eq]
  have hepos : 0 < Real.exp (1 / 2) := Real.exp_pos _
  have hehalf : Real.exp (1 / 2) * Real.exp (1 / 2) = Real.exp 1 := by
    rw [← Real.exp_add]; congr 1; norm_num
  have heneg : Real.exp (-(1 / 2)) * Real.exp (1 / 2) = 1 := by
    rw [← Real.exp_add]; simp
  have hnum : Real.exp (1 / 2) - Real.exp (-(1 / 2)) =
      (Real.exp 1 - 1) / Real.exp (1 / 2) := by
    rw [eq_div_iff hepos.ne', sub_mul, hehalf, heneg]
  have hden : Real.exp (1 / 2) + Real.exp (-(1 / 2)) =
      (Real.exp 1 + 1) / Real.exp (1 / 2) := by
    rw [eq_div_iff hepos.ne', add_mul, hehalf, heneg]
  rw [hnum, hden, div_div_div_cancel_right₀ hepos.ne']
  have hexp : (2 : ℝ) < Real.exp 1 := by
    linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
  rw [div_lt_div_iff₀ (by norm_num) (by linarith)]
  linarith

private lemma half_lt_smoothedHeaviside_two_quarter_half :
    (1 / 2 : ℝ) < smoothedHeaviside 2 (1 / 4) (1 / 2) := by
  rw [smoothedHeaviside_def]
  have ha : (2 : ℝ) * (1 / 4) = 1 / 2 := by norm_num
  have hb : (2 : ℝ) * (1 / 2 - 1 / 4) = 1 / 2 := by norm_num
  have hc : (2 : ℝ) * (1 - 1 / 4) = 3 / 2 := by norm_num
  rw [ha, hb, hc]
  have h1 : (1 / 3 : ℝ) < Real.tanh (1 / 2) := tanh_half_gt_one_third
  have h2 : Real.tanh (3 / 2) < 1 := by
    rw [Real.tanh_eq, div_lt_one (by positivity)]
    linarith [Real.exp_pos (-(3 / 2))]
  have hpos2 : 0 < Real.tanh (3 / 2) := by
    rw [Real.tanh_eq]
    exact div_pos (by linarith [Real.exp_lt_exp.mpr (by norm_num : -(3 / 2 : ℝ) < 3 / 2)])
      (by positivity)
  rw [div_lt_div_iff₀ (by norm_num) (by linarith)]
  linarith

private lemma continuous_smoothedHeaviside_two_quarter :
    Continuous (smoothedHeaviside 2 (1 / 4)) := by
  have htanh : Continuous Real.tanh := by
    rw [funext Real.tanh_eq]
    refine Continuous.div (Real.continuous_exp.sub (Real.continuous_exp.comp continuous_neg))
      (Real.continuous_exp.add (Real.continuous_exp.comp continuous_neg)) fun x ↦ ?_
    positivity
  have heq : smoothedHeaviside 2 (1 / 4) = fun t ↦
      (Real.tanh (2 * (1 / 4)) + Real.tanh (2 * (t - 1 / 4))) /
        (Real.tanh (2 * (1 / 4)) + Real.tanh (2 * (1 - 1 / 4))) :=
    funext (smoothedHeaviside_def 2 (1 / 4))
  rw [heq]
  exact (continuous_const.add
    (htanh.comp (continuous_const.mul (continuous_id.sub continuous_const)))).div_const _

/-- Explicit single-element (`Unit`) separation witness illustrating Section 6.3 of
`arXiv:2101.08605`: with `vol = 1`, `V*_int = V*_dil = 1 / 2`, `β = 2`, `η_ero = 3 / 4`,
`η_int = 1 / 2`, and `c(ρ) = -ρ()`, lowering the dilation threshold `η_dil` from `1 / 2` to
`1 / 4` leaves the feasible set and optimal value of P.I completely unchanged, whereas it
strictly shrinks the feasible set of P.II and strictly increases its optimal objective value. -/
theorem problemI_vs_problemII_separation :
    let vol : Unit → ℝ := fun _ ↦ 1
    let vMaxInt : ℝ := 1 / 2
    let vMaxDil : ℝ := 1 / 2
    let β : ℝ := 2
    let η_ero : ℝ := 3 / 4
    let η_int : ℝ := 1 / 2
    let c : (Unit → ℝ) → ℝ := fun ρ ↦ -ρ ()
    let ρtilde : (Unit → ℝ) → (Unit → ℝ) := fun ρ ↦ ρ
    problemIFeasible vol vMaxInt β η_ero η_int (1 / 2) ρtilde =
      problemIFeasible vol vMaxInt β η_ero η_int (1 / 4) ρtilde ∧
    sInf (simplifiedObjective c β η_ero η_int (1 / 2) ρtilde ''
        problemIFeasible vol vMaxInt β η_ero η_int (1 / 2) ρtilde) =
      sInf (simplifiedObjective c β η_ero η_int (1 / 4) ρtilde ''
        problemIFeasible vol vMaxInt β η_ero η_int (1 / 4) ρtilde) ∧
    problemIIFeasible vol vMaxDil β η_ero η_int (1 / 4) ρtilde ⊂
      problemIIFeasible vol vMaxDil β η_ero η_int (1 / 2) ρtilde ∧
    sInf (simplifiedObjective c β η_ero η_int (1 / 2) ρtilde ''
        problemIIFeasible vol vMaxDil β η_ero η_int (1 / 2) ρtilde) <
      sInf (simplifiedObjective c β η_ero η_int (1 / 4) ρtilde ''
        problemIIFeasible vol vMaxDil β η_ero η_int (1 / 4) ρtilde) := by
  intro vol vMaxInt vMaxDil β η_ero η_int c ρtilde
  have hI_feas :=
    problemI_feasible_invariant_etaDil vol vMaxInt β η_ero η_int (1 / 2) (1 / 4) ρtilde
  have hI_inf :=
    problemI_infValue_invariant_etaDil c vol vMaxInt β η_ero η_int (1 / 2) (1 / 4) ρtilde
  have hII_sub : problemIIFeasible vol vMaxDil β η_ero η_int (1 / 4) ρtilde ⊆
      problemIIFeasible vol vMaxDil β η_ero η_int (1 / 2) ρtilde := by
    intro ρ hρ
    rw [mem_problemIIFeasible] at hρ ⊢
    rw [unit_sum_eq, threeFieldProjection_snd_snd] at hρ ⊢
    refine ⟨hρ.1, le_trans ?_ hρ.2⟩
    exact smoothedHeaviside_anti_eta (by norm_num : (0 : ℝ) < 2)
      (hρ.1 ()).1 (hρ.1 ()).2 (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2)
  have hhalf_mem : (fun _ : Unit ↦ (1 / 2 : ℝ)) ∈
      problemIIFeasible vol vMaxDil β η_ero η_int (1 / 2) ρtilde := by
    rw [mem_problemIIFeasible, unit_sum_eq, threeFieldProjection_snd_snd]
    dsimp only [β, vMaxDil, ρtilde]
    exact ⟨fun _ ↦ ⟨by norm_num, by norm_num⟩, by rw [smoothedHeaviside_two_half_half]⟩
  have hhalf_not_mem : (fun _ : Unit ↦ (1 / 2 : ℝ)) ∉
      problemIIFeasible vol vMaxDil β η_ero η_int (1 / 4) ρtilde := by
    rw [mem_problemIIFeasible, unit_sum_eq, threeFieldProjection_snd_snd]
    rintro ⟨_, hle⟩
    linarith [half_lt_smoothedHeaviside_two_quarter_half]
  have hII_ssub : problemIIFeasible vol vMaxDil β η_ero η_int (1 / 4) ρtilde ⊂
      problemIIFeasible vol vMaxDil β η_ero η_int (1 / 2) ρtilde :=
    ⟨hII_sub, fun hsub ↦ hhalf_not_mem (hsub hhalf_mem)⟩
  have hII_half_bdd : BddBelow (simplifiedObjective c β η_ero η_int (1 / 2) ρtilde ''
      problemIIFeasible vol vMaxDil β η_ero η_int (1 / 2) ρtilde) := by
    refine ⟨-1, ?_⟩
    rintro y ⟨ρ, hρ, rfl⟩
    rw [mem_problemIIFeasible] at hρ
    rw [simplifiedObjective_apply, threeFieldProjection_fst]
    have hle1 := (smoothedHeaviside_mem_Icc (by norm_num : (0 : ℝ) < 2)
      (by norm_num : (0 : ℝ) < 3 / 4) (by norm_num : (3 / 4 : ℝ) < 1) (hρ.1 ())).2
    dsimp [c, β, η_ero]
    linarith
  have hII_half_le : sInf (simplifiedObjective c β η_ero η_int (1 / 2) ρtilde ''
      problemIIFeasible vol vMaxDil β η_ero η_int (1 / 2) ρtilde) ≤
      -smoothedHeaviside 2 (3 / 4) (1 / 2) :=
    csInf_le hII_half_bdd ⟨fun _ ↦ 1 / 2, hhalf_mem, rfl⟩
  have hcont := continuous_smoothedHeaviside_two_quarter.continuousAt (x := (1 / 2 : ℝ))
  rw [Metric.continuousAt_iff] at hcont
  have hgap : 0 < smoothedHeaviside 2 (1 / 4) (1 / 2) - 1 / 2 :=
    sub_pos.mpr half_lt_smoothedHeaviside_two_quarter_half
  obtain ⟨δ, hδpos, hδ⟩ := hcont (smoothedHeaviside 2 (1 / 4) (1 / 2) - 1 / 2) hgap
  let tmax : ℝ := 1 / 2 - min (1 / 4) (δ / 2)
  have htmax_lt : tmax < 1 / 2 := by
    dsimp [tmax]
    have hmin : 0 < min (1 / 4 : ℝ) (δ / 2) := lt_min (by norm_num) (half_pos hδpos)
    linarith
  have hmono_ero := smoothedHeaviside_strictMono (by norm_num : (0 : ℝ) < 2)
    (by norm_num : (0 : ℝ) < 3 / 4) (by norm_num : (3 / 4 : ℝ) < 1)
  have hmono_dil := smoothedHeaviside_strictMono (by norm_num : (0 : ℝ) < 2)
    (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (1 / 4 : ℝ) < 1)
  have hII_quarter_ne : (simplifiedObjective c β η_ero η_int (1 / 4) ρtilde ''
      problemIIFeasible vol vMaxDil β η_ero η_int (1 / 4) ρtilde).Nonempty := by
    refine ⟨simplifiedObjective c β η_ero η_int (1 / 4) ρtilde (fun _ ↦ 0),
      ⟨fun _ ↦ 0, ?_, rfl⟩⟩
    rw [mem_problemIIFeasible, unit_sum_eq, threeFieldProjection_snd_snd]
    dsimp only [β, vMaxDil, ρtilde]
    refine ⟨fun _ ↦ ⟨le_rfl, zero_le_one⟩, ?_⟩
    rw [smoothedHeaviside_zero]
    norm_num
  have hII_quarter_ge : -smoothedHeaviside 2 (3 / 4) tmax ≤
      sInf (simplifiedObjective c β η_ero η_int (1 / 4) ρtilde ''
        problemIIFeasible vol vMaxDil β η_ero η_int (1 / 4) ρtilde) := by
    refine le_csInf hII_quarter_ne ?_
    rintro y ⟨ρ, hρ, rfl⟩
    rw [mem_problemIIFeasible, unit_sum_eq, threeFieldProjection_snd_snd] at hρ
    have hρ_le_tmax : ρ () ≤ tmax := by
      by_contra hgt
      push Not at hgt
      rcases le_or_gt (ρ ()) (1 / 2) with hle_half | hgt_half
      · have hdist : dist (ρ ()) (1 / 2) < δ := by
          rw [Real.dist_eq, abs_of_nonpos (by linarith)]
          dsimp [tmax] at hgt
          have hmin : min (1 / 4 : ℝ) (δ / 2) ≤ δ / 2 := min_le_right _ _
          linarith
        have hnear := hδ hdist
        rw [Real.dist_eq, abs_lt] at hnear
        linarith [hρ.2]
      · have hlt_val := hmono_dil hgt_half
        linarith [half_lt_smoothedHeaviside_two_quarter_half, hρ.2]
    rw [simplifiedObjective_apply, threeFieldProjection_fst]
    dsimp [c, β, η_ero]
    linarith [hmono_ero.monotone hρ_le_tmax]
  have hstrict : sInf (simplifiedObjective c β η_ero η_int (1 / 2) ρtilde ''
      problemIIFeasible vol vMaxDil β η_ero η_int (1 / 2) ρtilde) <
      sInf (simplifiedObjective c β η_ero η_int (1 / 4) ρtilde ''
        problemIIFeasible vol vMaxDil β η_ero η_int (1 / 4) ρtilde) := by
    have hlt_ero : -smoothedHeaviside 2 (3 / 4) (1 / 2) < -smoothedHeaviside 2 (3 / 4) tmax :=
      neg_lt_neg (hmono_ero htmax_lt)
    linarith
  exact ⟨hI_feas, hI_inf, hII_ssub, hstrict⟩

end

end Papers.arxiv_2101_08605
