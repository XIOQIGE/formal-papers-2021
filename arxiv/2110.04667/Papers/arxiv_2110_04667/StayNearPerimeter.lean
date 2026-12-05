module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shivam Bajaj, Eric Torng, Shaunak D.
   Bopardikar, Alexander Von Moll, Isaac Weintraub, Eloy Garcia, David W. Casbeer, "Competitive
   Perimeter Defense of Conical Environments", arXiv:2110.04667,
   https://arxiv.org/abs/2110.04667. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Papers.arxiv_2110_04667.Defs

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Stay Near Perimeter Algorithm (Section 4.3)

This module formalizes Section 4.3 (Algorithm `algo:SNP` and Lemma `lem:1captureset`,
`main.tex:446-570`) of *Competitive Perimeter Defense of Conical Environments*
(`arXiv:2110.04667`). Refutations of Theorem `thm:SNP` (`main.tex:571-628`) live in
`Papers.arxiv_2110_04667.StayNearPerimeterRefutation`.

## Main definitions

* `Papers.arxiv_2110_04667.snpThetaS`, `Papers.arxiv_2110_04667.snpNumSectors`,
  `Papers.arxiv_2110_04667.snpRestingRadius`, `Papers.arxiv_2110_04667.snpRestingAngle`,
  `Papers.arxiv_2110_04667.snpRestingPt`, `Papers.arxiv_2110_04667.snpMaxDist`:
  sector geometry, resting points `(ρ / cos θ_s, (l - (n_s + 1)/2) 2 θ_s)`, and inter-sector
  distance bound `D` (`main.tex:450-458, 572-577`).
* `Papers.arxiv_2110_04667.inSnpSector`, `Papers.arxiv_2110_04667.inSnpInterval`,
  `Papers.arxiv_2110_04667.snpSectorCount`, `Papers.arxiv_2110_04667.snpEta`,
  `Papers.arxiv_2110_04667.snpChooseC1`, `Papers.arxiv_2110_04667.snpShouldSwitch`:
  sector/interval partitioning and comparisons **C1** and **C2** (`main.tex:508-534`).
* `Papers.arxiv_2110_04667.SnpSlotAction`, `Papers.arxiv_2110_04667.snpState`,
  `Papers.arxiv_2110_04667.snpTrajectory`, `Papers.arxiv_2110_04667.snpAlg`:
  the causal Stay Near Perimeter (SNP) online algorithm (`algo:SNP`, `main.tex:479-506`).

## Main results

* `Papers.arxiv_2110_04667.dist_snpRestingPt_perim_le`: a vehicle positioned at resting
  point `(x_l, α_l)` captures every intruder in sector `N_l` upon reaching the perimeter `ρ`.
* `Papers.arxiv_2110_04667.snp_one_capture_set` (Lemma `lem:1captureset`, `main.tex:562-569`):
  starting from resting point `N_i` at iteration `j ≥ 1`, SNP captures every intruder in either
  `S_i^{j+1}` or `S_o^{j+2}`.
-/

public section

namespace Papers.arxiv_2110_04667

/-! ### Sector geometry, resting points, and inter-sector distance `D` -/

/-- Sector half-angle `θ_s = arctan(r / ρ)` (`main.tex:450, 573`). -/
noncomputable def snpThetaS (P : ProblemInstance) : ℝ :=
  Real.arctan (P.r / P.rho)

theorem snpThetaS_pos (P : ProblemInstance) : 0 < snpThetaS P := by
  unfold snpThetaS
  exact Real.arctan_pos.mpr (div_pos P.r_pos P.rho_pos)

theorem snpThetaS_lt_pi_div_four (P : ProblemInstance) : snpThetaS P < Real.pi / 4 := by
  unfold snpThetaS
  rw [← Real.arctan_one]
  exact Real.arctan_strictMono ((div_lt_one P.rho_pos).mpr P.r_lt_rho)

theorem cos_snpThetaS_pos (P : ProblemInstance) : 0 < Real.cos (snpThetaS P) :=
  Real.cos_pos_of_mem_Ioo
    ⟨by linarith [snpThetaS_pos P, Real.pi_pos],
      by linarith [snpThetaS_lt_pi_div_four P, Real.pi_pos]⟩

/-- Number of sectors `n_s = ⌈θ / θ_s⌉` (`main.tex:450, 573`). -/
noncomputable def snpNumSectors (P : ProblemInstance) : ℕ :=
  Nat.ceil (P.theta / snpThetaS P)

theorem snpNumSectors_pos (P : ProblemInstance) : 0 < snpNumSectors P := by
  unfold snpNumSectors
  exact Nat.ceil_pos.mpr (div_pos P.theta_pos (snpThetaS_pos P))

/-- Resting radius `x_l = ρ / cos θ_s` (`main.tex:455, 534, 575`; `main.tex:450` has a
typographical `cos θ`). -/
noncomputable def snpRestingRadius (P : ProblemInstance) : ℝ :=
  P.rho / Real.cos (snpThetaS P)

theorem snpRestingRadius_pos (P : ProblemInstance) : 0 < snpRestingRadius P :=
  div_pos P.rho_pos (cos_snpThetaS_pos P)

theorem snpRestingRadius_eq_sqrt (P : ProblemInstance) :
    snpRestingRadius P = Real.sqrt (P.rho ^ 2 + P.r ^ 2) := by
  unfold snpRestingRadius snpThetaS
  rw [Real.cos_arctan, div_div_eq_mul_div, div_one]
  have hρ : 0 ≤ P.rho := le_of_lt P.rho_pos
  have h1 : P.rho * Real.sqrt (1 + (P.r / P.rho) ^ 2) =
      Real.sqrt (P.rho ^ 2 * (1 + (P.r / P.rho) ^ 2)) := by
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hρ]
  rw [h1]
  congr 1
  field_simp [ne_of_gt P.rho_pos]

/-- Angular coordinate `α_l = ((l + 1) - (n_s + 1) / 2) · 2 θ_s` of resting point `l`
(0-indexed `l : Fin n_s`, matching 1-indexed `l ∈ {1, ..., n_s}` in `main.tex:450`). -/
noncomputable def snpRestingAngle (P : ProblemInstance) (l : Fin (snpNumSectors P)) : ℝ :=
  (((l.val + 1 : ℕ) : ℝ) - ((snpNumSectors P : ℝ) + 1) / 2) * (2 * snpThetaS P)

theorem abs_snpRestingAngle_le (P : ProblemInstance) (l : Fin (snpNumSectors P)) :
    |snpRestingAngle P l| ≤ ((snpNumSectors P : ℝ) - 1) * snpThetaS P := by
  unfold snpRestingAngle
  have hθs := snpThetaS_pos P
  have hl_lt : (l.val : ℝ) + 1 ≤ (snpNumSectors P : ℝ) := by exact_mod_cast l.isLt
  have hl_ge : (0 : ℝ) ≤ (l.val : ℝ) := Nat.cast_nonneg _
  push_cast
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

theorem snpRestingAngle_mem_Ioo (P : ProblemInstance) (l : Fin (snpNumSectors P)) :
    -P.theta < snpRestingAngle P l ∧ snpRestingAngle P l < P.theta := by
  have hθs := snpThetaS_pos P
  have hlt : ((snpNumSectors P : ℝ) - 1) * snpThetaS P < P.theta := by
    have hceil : ((snpNumSectors P : ℝ) - 1) < P.theta / snpThetaS P := by
      have h := Nat.ceil_lt_add_one (le_of_lt (div_pos P.theta_pos hθs))
      unfold snpNumSectors
      linarith
    exact (lt_div_iff₀ hθs).mp hceil
  have habs := abs_le.mp (abs_snpRestingAngle_le P l)
  exact ⟨by linarith, by linarith⟩

/-- Euclidean resting point `(x_l, α_l)` of sector `N_l`. -/
noncomputable def snpRestingPt (P : ProblemInstance) (l : Fin (snpNumSectors P)) :
    EuclideanSpace ℝ (Fin 2) :=
  polarPt (snpRestingRadius P) (snpRestingAngle P l)

theorem snpRestingPt_inCone (P : ProblemInstance) (hR : snpRestingRadius P ≤ 1)
    (l : Fin (snpNumSectors P)) : inCone P.theta (snpRestingPt P l) := by
  have hmem := snpRestingAngle_mem_Ioo P l
  exact inCone_polarPt (le_of_lt (snpRestingRadius_pos P)) hR (le_of_lt hmem.1) (le_of_lt hmem.2)

/-- Distance bound `D` between the two farthest resting points (`main.tex:453-458, 574-577`). -/
noncomputable def snpMaxDist (P : ProblemInstance) : ℝ :=
  if ((snpNumSectors P : ℝ) - 1) * snpThetaS P < Real.pi / 2 then
    2 * snpRestingRadius P * Real.sin (((snpNumSectors P : ℝ) - 1) * snpThetaS P)
  else
    2 * snpRestingRadius P

theorem snpMaxDist_nonneg (P : ProblemInstance) : 0 ≤ snpMaxDist P := by
  have hR := snpRestingRadius_pos P
  have hn : (1 : ℝ) ≤ (snpNumSectors P : ℝ) := by exact_mod_cast snpNumSectors_pos P
  have hθs := snpThetaS_pos P
  unfold snpMaxDist
  split_ifs with hlt
  · have hsin : 0 ≤ Real.sin (((snpNumSectors P : ℝ) - 1) * snpThetaS P) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith) (by linarith [Real.pi_pos])
    positivity
  · positivity

theorem snpMaxDist_pos_of_two_le (P : ProblemInstance) (h2 : 2 ≤ snpNumSectors P) :
    0 < snpMaxDist P := by
  have hR := snpRestingRadius_pos P
  have hn : (2 : ℝ) ≤ (snpNumSectors P : ℝ) := by exact_mod_cast h2
  have hθs := snpThetaS_pos P
  unfold snpMaxDist
  split_ifs with hlt
  · have hsin : 0 < Real.sin (((snpNumSectors P : ℝ) - 1) * snpThetaS P) :=
      Real.sin_pos_of_pos_of_lt_pi (by nlinarith) (by linarith [Real.pi_pos])
    positivity
  · positivity

/-- Resting-point capture property (`main.tex:450`): a vehicle at `snpRestingPt P l` is within
distance `P.r` of every perimeter point `(ρ, γ)` with `|γ - α_l| ≤ θ_s`. -/
theorem dist_snpRestingPt_perim_le (P : ProblemInstance) (l : Fin (snpNumSectors P)) {γ : ℝ}
    (hγ : |γ - snpRestingAngle P l| ≤ snpThetaS P) :
    dist (snpRestingPt P l) (polarPt P.rho γ) ≤ P.r := by
  refine dist_le_of_sq_le (le_of_lt P.r_pos) ?_
  unfold snpRestingPt
  rw [dist_polarPt_sq]
  have hcos_pos := cos_snpThetaS_pos P
  have hcos_le : Real.cos (snpThetaS P) ≤ Real.cos (snpRestingAngle P l - γ) := by
    have habs : |snpRestingAngle P l - γ| ≤ snpThetaS P := by rwa [abs_sub_comm]
    rw [← Real.cos_abs (snpRestingAngle P l - γ)]
    exact Real.antitoneOn_cos
      ⟨abs_nonneg _, le_trans habs (by linarith [snpThetaS_lt_pi_div_four P, Real.pi_pos])⟩
      ⟨le_of_lt (snpThetaS_pos P), by linarith [snpThetaS_lt_pi_div_four P, Real.pi_pos]⟩
      habs
  have hR : snpRestingRadius P = P.rho / Real.cos (snpThetaS P) := rfl
  have hR2 : snpRestingRadius P ^ 2 = P.rho ^ 2 + P.r ^ 2 := by
    rw [snpRestingRadius_eq_sqrt, Real.sq_sqrt (by positivity)]
  have hmul : 2 * snpRestingRadius P * P.rho * Real.cos (snpThetaS P) = 2 * P.rho ^ 2 := by
    rw [hR]
    field_simp [ne_of_gt hcos_pos]
  have h2Rρ : 0 ≤ 2 * snpRestingRadius P * P.rho := by
    have := snpRestingRadius_pos P; have := P.rho_pos; positivity
  nlinarith

/-! ### Sectors, time intervals, and comparisons C1 and C2 -/

/-- Sector `N_l` (`main.tex:450, 509`), partitioning `[-θ, θ]` into disjoint angular slices of
width `2 θ_s` centered at `snpRestingAngle P l`. -/
def inSnpSector (P : ProblemInstance) (l : Fin (snpNumSectors P)) (α : ℝ) : Prop :=
  (if l.val = 0 then snpRestingAngle P l - snpThetaS P ≤ α
    else snpRestingAngle P l - snpThetaS P < α) ∧
  α ≤ snpRestingAngle P l + snpThetaS P

theorem abs_sub_snpRestingAngle_of_inSnpSector (P : ProblemInstance) {l : Fin (snpNumSectors P)}
    {α : ℝ} (h : inSnpSector P l α) : |α - snpRestingAngle P l| ≤ snpThetaS P := by
  rcases h with ⟨hlo, hhi⟩
  split_ifs at hlo
  · exact abs_le.mpr ⟨by linarith, by linarith⟩
  · exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem inSnpSector_self (P : ProblemInstance) (l : Fin (snpNumSectors P)) :
    inSnpSector P l (snpRestingAngle P l) := by
  have hθs := snpThetaS_pos P
  constructor
  · split_ifs <;> linarith
  · linarith

theorem inSnpSector_unique (P : ProblemInstance) {l₁ l₂ : Fin (snpNumSectors P)} {α : ℝ}
    (h1 : inSnpSector P l₁ α) (h2 : inSnpSector P l₂ α) : l₁ = l₂ := by
  by_contra hne
  have hθs := snpThetaS_pos P
  wlog hlt : l₁.val < l₂.val generalizing l₁ l₂
  · exact this h2 h1 (Ne.symm hne)
      (lt_of_le_of_ne (not_lt.mp hlt) (fun heq ↦ hne (Fin.ext heq.symm)))
  have hl2_ne0 : l₂.val ≠ 0 := by omega
  have hlo2 : snpRestingAngle P l₂ - snpThetaS P < α := by
    have := h2.1
    simp only [hl2_ne0, ↓reduceIte] at this
    exact this
  have hhi1 : α ≤ snpRestingAngle P l₁ + snpThetaS P := h1.2
  have hdiff : snpRestingAngle P l₁ + 2 * snpThetaS P ≤ snpRestingAngle P l₂ := by
    unfold snpRestingAngle
    have hcast : (l₁.val : ℝ) + 1 ≤ (l₂.val : ℝ) := by exact_mod_cast hlt
    push_cast
    nlinarith
  linarith

/-- Membership of arrival time `t` in the `m`-th time interval `[(m - 1) D, m D)` (`m ≥ 1`,
`main.tex:508, 512`). For `m = 0`, the predicate is `False`. -/
def inSnpInterval (P : ProblemInstance) (m : ℕ) (t : ℝ) : Prop :=
  1 ≤ m ∧ ((m - 1 : ℕ) : ℝ) * snpMaxDist P ≤ t ∧ t < (m : ℝ) * snpMaxDist P

/-- Set `S_l^m` predicate: intruder `u` arrives in sector `N_l` during interval `m`. -/
def inSnpSet (P : ProblemInstance) (l : Fin (snpNumSectors P)) (m : ℕ) (u : Intruder P) : Prop :=
  inSnpSector P l u.angle ∧ inSnpInterval P m u.arrivalTime

/-- Count `|S_l^m|` of intruders in `I` arriving in sector `N_l` during interval `m`. -/
noncomputable def snpSectorCount (P : ProblemInstance) (I : InputInstance P)
    (l : Fin (snpNumSectors P)) (m : ℕ) : ℕ := by
  classical
  exact (I.filter fun u ↦ decide (inSnpSet P l m u)).length

/-- Comparison score `η_i^l` at iteration `j` (`main.tex:520-522`). -/
noncomputable def snpEta (P : ProblemInstance) (I : InputInstance P) (j : ℕ)
    (i l : Fin (snpNumSectors P)) : ℕ :=
  if l = i then
    snpSectorCount P I i (j + 1) + snpSectorCount P I i (j + 2) + snpSectorCount P I i (j + 3)
  else
    snpSectorCount P I l (j + 2) + snpSectorCount P I l (j + 3)

/-- Sector `N_o` selected by comparison **C1** with exact tie-breaking (`main.tex:526-530`):
maximum `η_i^l`, preferring `i` on ties, then maximum `|S_l^{j+2}|`, then least index `l`. -/
noncomputable def snpChooseC1 (P : ProblemInstance) (I : InputInstance P) (j : ℕ)
    (i : Fin (snpNumSectors P)) : Fin (snpNumSectors P) := by
  classical
  let maxEta : ℕ := Finset.univ.sup (fun l ↦ snpEta P I j i l)
  if snpEta P I j i i = maxEta then
    exact i
  else
    let bestEta : Finset (Fin (snpNumSectors P)) :=
      Finset.univ.filter (fun l ↦ snpEta P I j i l = maxEta)
    let maxNext : ℕ := bestEta.sup (fun l ↦ snpSectorCount P I l (j + 2))
    let bestNext : Finset (Fin (snpNumSectors P)) :=
      bestEta.filter (fun l ↦ snpSectorCount P I l (j + 2) = maxNext)
    if hne : bestNext.Nonempty then
      exact bestNext.min' hne
    else
      exact i

/-- Comparison **C2** (`main.tex:496, 532`): switch to `o = snpChooseC1 P I j i` iff `o ≠ i` and
`|S_o^{j+2}| ≥ |S_i^{j+1}|`. -/
noncomputable def snpShouldSwitch (P : ProblemInstance) (I : InputInstance P) (j : ℕ)
    (i : Fin (snpNumSectors P)) : Bool :=
  let o := snpChooseC1 P I j i
  decide (o ≠ i ∧ snpSectorCount P I i (j + 1) ≤ snpSectorCount P I o (j + 2))

/-- Initial sector `N_{i_0}` chosen at time `D` maximizing `|S_l^1|` (`main.tex:485-486, 534`),
breaking ties by least index. -/
noncomputable def snpInitSector (P : ProblemInstance) (I : InputInstance P) :
    Fin (snpNumSectors P) := by
  classical
  let maxOne : ℕ := Finset.univ.sup (fun l ↦ snpSectorCount P I l 1)
  let bestOne : Finset (Fin (snpNumSectors P)) :=
    Finset.univ.filter (fun l ↦ snpSectorCount P I l 1 = maxOne)
  if hne : bestOne.Nonempty then
    exact bestOne.min' hne
  else
    exact ⟨0, snpNumSectors_pos P⟩

/-! ### SNP automaton and continuous-time trajectory -/

/-- Action executed by SNP during a `D`-length slot `[(m + 3) D + Δ, (m + 4) D + Δ]`. -/
inductive SnpSlotAction (n : ℕ) where
  /-- Remain at resting point `i` throughout the slot. -/
  | stay (i : Fin n)
  /-- Move from resting point `i` to resting point `o` during the slot. -/
  | move (i o : Fin n)
  deriving DecidableEq

/-- Inductively computed SNP slot action sequence (`m = 0` is `[3D + Δ, 4D + Δ]`, capturing
`S_{i_0}^1`; for `m ≥ 0`, `stay i` at `m` triggers decision `j = m + 1` at `(m + 4) D + Δ`,
while `move i o` at `m` forces `stay o` at `m + 1` to capture `S_o^{m+2}`). -/
noncomputable def snpState (P : ProblemInstance) (I : InputInstance P) :
    ℕ → SnpSlotAction (snpNumSectors P)
  | 0 => .stay (snpInitSector P I)
  | m + 1 =>
    match snpState P I m with
    | .move _ o => .stay o
    | .stay i =>
      if snpShouldSwitch P I (m + 1) i then
        .move i (snpChooseC1 P I (m + 1) i)
      else
        .stay i

private def snpActionStart {n : ℕ} : SnpSlotAction n → Fin n
  | .stay i => i
  | .move i _ => i

private def snpActionEnd {n : ℕ} : SnpSlotAction n → Fin n
  | .stay i => i
  | .move _ o => o

private theorem snpActionStart_succ (P : ProblemInstance) (I : InputInstance P) (m : ℕ) :
    snpActionStart (snpState P I (m + 1)) = snpActionEnd (snpState P I m) := by
  simp only [snpState]
  cases snpState P I m with
  | stay i =>
    dsimp only
    split_ifs <;> rfl
  | move i o =>
    rfl

/-- Unit-speed path inside `E(θ)` from `snpRestingPt P i` to `snpRestingPt P o` over `[t₁, t₂]`
of duration `t₂ - t₁ = snpMaxDist P` (`main.tex:551-560`). -/
private noncomputable def snpMovePos (P : ProblemInstance) (i o : Fin (snpNumSectors P))
    (t₁ t₂ t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  if ((snpNumSectors P : ℝ) - 1) * snpThetaS P < Real.pi / 2 then
    linearMove (snpRestingPt P i) (snpRestingPt P o) t₁ t₂ t
  else if t ≤ (t₁ + t₂) / 2 then
    linearMove (snpRestingPt P i) 0 t₁ ((t₁ + t₂) / 2) t
  else
    linearMove 0 (snpRestingPt P o) ((t₁ + t₂) / 2) t₂ t

private theorem snpMovePos_left (P : ProblemInstance) (i o : Fin (snpNumSectors P))
    {t₁ t₂ : ℝ} (h : t₁ < t₂) : snpMovePos P i o t₁ t₂ t₁ = snpRestingPt P i := by
  unfold snpMovePos
  split_ifs with hlt hmid
  · exact linearMove_le_left _ _ h le_rfl
  · exact linearMove_le_left _ _ (by linarith) le_rfl
  · exact absurd (by linarith : t₁ ≤ (t₁ + t₂) / 2) hmid

private theorem snpMovePos_right (P : ProblemInstance) (i o : Fin (snpNumSectors P))
    {t₁ t₂ : ℝ} (h : t₁ < t₂) : snpMovePos P i o t₁ t₂ t₂ = snpRestingPt P o := by
  unfold snpMovePos
  split_ifs with hlt hmid
  · exact linearMove_ge_right _ _ h le_rfl
  · exact absurd hmid (not_le.mpr (by linarith))
  · exact linearMove_ge_right _ _ (by linarith) le_rfl

private theorem dist_snpMovePos_le (P : ProblemInstance) (i o : Fin (snpNumSectors P))
    {t₁ t₂ : ℝ} (hD : snpMaxDist P ≤ t₂ - t₁) (h : t₁ < t₂) (x y : ℝ) :
    dist (snpMovePos P i o t₁ t₂ x) (snpMovePos P i o t₁ t₂ y) ≤ |x - y| := by
  unfold snpMovePos
  by_cases hlt : ((snpNumSectors P : ℝ) - 1) * snpThetaS P < Real.pi / 2
  · simp only [hlt, ↓reduceIte]
    have hdist : dist (snpRestingPt P i) (snpRestingPt P o) ≤ snpMaxDist P := by
      unfold snpRestingPt snpMaxDist
      simp only [hlt, ↓reduceIte]
      rw [dist_polarPt_same_radius _ _ _ (le_of_lt (snpRestingRadius_pos P))]
      have hi := abs_le.mp (abs_snpRestingAngle_le P i)
      have ho := abs_le.mp (abs_snpRestingAngle_le P o)
      set ψ : ℝ := ((snpNumSectors P : ℝ) - 1) * snpThetaS P
      have habs : |(snpRestingAngle P i - snpRestingAngle P o) / 2| ≤ ψ := by
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have : |snpRestingAngle P i - snpRestingAngle P o| ≤ 2 * ψ :=
          abs_le.mpr ⟨by linarith, by linarith⟩
        linarith
      have hψ0 : 0 ≤ ψ := by
        have hn : (1 : ℝ) ≤ (snpNumSectors P : ℝ) := by exact_mod_cast snpNumSectors_pos P
        have := snpThetaS_pos P; nlinarith
      have hsin_le : |Real.sin ((snpRestingAngle P i - snpRestingAngle P o) / 2)| ≤ Real.sin ψ := by
        set δ : ℝ := (snpRestingAngle P i - snpRestingAngle P o) / 2
        have hδ_le : |δ| ≤ ψ := habs
        have h1 : |Real.sin δ| = Real.sin |δ| := by
          rcases le_total 0 δ with hnn | hnp
          · rw [abs_of_nonneg hnn]
            have hδ_pi : δ ≤ Real.pi := by
              have := abs_le.mp hδ_le; linarith [Real.pi_pos]
            exact abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hnn hδ_pi)
          · have hneg_le : -δ ≤ Real.pi := by
              have := abs_le.mp hδ_le; linarith [Real.pi_pos]
            have hsin_nn : 0 ≤ Real.sin (-δ) :=
              Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) hneg_le
            have hsin_np : Real.sin δ ≤ 0 := by rw [Real.sin_neg] at hsin_nn; linarith
            rw [abs_of_nonpos hsin_np, abs_of_nonpos hnp, Real.sin_neg]
        rw [h1]
        exact Real.monotoneOn_sin
          ⟨by linarith [abs_nonneg δ, Real.pi_pos], le_trans hδ_le (le_of_lt hlt)⟩
          ⟨by linarith [Real.pi_pos], le_of_lt hlt⟩
          hδ_le
      have hR := snpRestingRadius_pos P
      nlinarith
    exact dist_linearMove_le _ _ h (le_trans hdist hD) x y
  · simp only [hlt, ↓reduceIte]
    have hD_eq : snpMaxDist P = 2 * snpRestingRadius P := by
      unfold snpMaxDist; simp only [hlt, ↓reduceIte]
    have hnorm_i : dist (snpRestingPt P i) 0 = snpRestingRadius P := by
      rw [dist_zero_right, snpRestingPt, norm_polarPt _ _ (le_of_lt (snpRestingRadius_pos P))]
    have hnorm_o : dist 0 (snpRestingPt P o) = snpRestingRadius P := by
      rw [dist_zero_left, snpRestingPt, norm_polarPt _ _ (le_of_lt (snpRestingRadius_pos P))]
    set tMid := (t₁ + t₂) / 2
    have htMid : tMid = (t₁ + t₂) / 2 := rfl
    have hR_le : snpRestingRadius P ≤ tMid - t₁ := by linarith
    have hR_le2 : snpRestingRadius P ≤ t₂ - tMid := by linarith
    have hf : ∀ a b, dist (if a ≤ tMid then linearMove (snpRestingPt P i) 0 t₁ tMid a
        else linearMove 0 (snpRestingPt P o) tMid t₂ a)
        (if b ≤ tMid then linearMove (snpRestingPt P i) 0 t₁ tMid b
        else linearMove 0 (snpRestingPt P o) tMid t₂ b) ≤ |a - b| := by
      refine dist_le_of_split (c := tMid) ?_ ?_
      · intro a b ha hb
        simp only [ha, hb, ↓reduceIte]
        exact dist_linearMove_le _ _ (by linarith) (by linarith) a b
      · intro a b ha hb
        have heq : ∀ z, tMid ≤ z →
            (if z ≤ tMid then linearMove (snpRestingPt P i) 0 t₁ tMid z
              else linearMove 0 (snpRestingPt P o) tMid t₂ z) =
            linearMove 0 (snpRestingPt P o) tMid t₂ z := by
          intro z hz
          rcases eq_or_lt_of_le hz with rfl | hgt
          · simp only [le_rfl, ↓reduceIte,
              linearMove_ge_right _ _ (by linarith : t₁ < tMid) le_rfl,
              linearMove_le_left _ _ (by linarith : tMid < t₂) le_rfl]
          · simp only [not_le.mpr hgt, ↓reduceIte]
        rw [heq a ha, heq b hb]
        exact dist_linearMove_le _ _ (by linarith) (by linarith) a b
    exact hf x y

private theorem snpMovePos_inCone (P : ProblemInstance) (hR : snpRestingRadius P ≤ 1)
    (i o : Fin (snpNumSectors P)) (t₁ t₂ t : ℝ) :
    inCone P.theta (snpMovePos P i o t₁ t₂ t) := by
  unfold snpMovePos
  split_ifs with hlt _
  · set ψ : ℝ := ((snpNumSectors P : ℝ) - 1) * snpThetaS P
    have hψ_lt : ψ < P.theta := by
      have hθs := snpThetaS_pos P
      have hceil : ((snpNumSectors P : ℝ) - 1) < P.theta / snpThetaS P := by
        have h := Nat.ceil_lt_add_one (le_of_lt (div_pos P.theta_pos hθs))
        unfold snpNumSectors
        linarith
      exact (lt_div_iff₀ hθs).mp hceil
    have hi_ψ : inCone ψ (snpRestingPt P i) :=
      inCone_polarPt (le_of_lt (snpRestingRadius_pos P)) hR
        (abs_le.mp (abs_snpRestingAngle_le P i)).1 (abs_le.mp (abs_snpRestingAngle_le P i)).2
    have ho_ψ : inCone ψ (snpRestingPt P o) :=
      inCone_polarPt (le_of_lt (snpRestingRadius_pos P)) hR
        (abs_le.mp (abs_snpRestingAngle_le P o)).1 (abs_le.mp (abs_snpRestingAngle_le P o)).2
    have hmem : inCone ψ (linearMove (snpRestingPt P i) (snpRestingPt P o) t₁ t₂ t) :=
      linearMove_inCone_of_le_pi_div_two (le_of_lt hlt) hi_ψ ho_ψ
    rw [inCone_iff] at hmem
    rcases hmem with ⟨y, α, hy0, hy1, hαl, hαu, hpt⟩
    rw [hpt]
    exact inCone_polarPt hy0 hy1 (by linarith) (by linarith)
  · exact linearMove_inCone_to_zero (snpRestingPt_inCone P hR i)
  · exact linearMove_inCone_from_zero (snpRestingPt_inCone P hR o)

/-- Wait-time offset `Δ = (1 - ρ) / v - 3 D` so that intruders in interval `m` (`[(m-1)D, mD)`)
reach the perimeter during `[(m + 2) D + Δ, (m + 3) D + Δ)`. -/
noncomputable def snpDelay (P : ProblemInstance) : ℝ :=
  P.travelTime - 3 * snpMaxDist P

/-- Start time `(m + 3) D + Δ` of slot `m : ℕ` (when intruders from interval `m + 1` begin
reaching the perimeter `ρ`). -/
noncomputable def snpSlotStart (P : ProblemInstance) (m : ℕ) : ℝ :=
  ((m + 3 : ℕ) : ℝ) * snpMaxDist P + snpDelay P

/-- Continuous-time position function of Algorithm `algo:SNP` (`main.tex:479-506`) when
`2 ≤ n_s` (so `D > 0`). -/
noncomputable def snpPos (P : ProblemInstance) (I : InputInstance P) (t : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  if t ≤ snpMaxDist P then
    0
  else if t ≤ 3 * snpMaxDist P then
    linearMove 0 (snpRestingPt P (snpInitSector P I)) (snpMaxDist P) (3 * snpMaxDist P) t
  else if t ≤ snpSlotStart P 0 then
    snpRestingPt P (snpInitSector P I)
  else
    let m : ℕ := Int.toNat ⌊(t - snpSlotStart P 0) / snpMaxDist P⌋
    match snpState P I m with
    | .stay i => snpRestingPt P i
    | .move i o => snpMovePos P i o (snpSlotStart P m) (snpSlotStart P (m + 1)) t

private theorem snpPos_eq_slot (P : ProblemInstance) (hD_pos : 0 < snpMaxDist P)
    (h3D : 3 * snpMaxDist P ≤ P.travelTime) (I : InputInstance P) (m : ℕ) {t : ℝ}
    (htl : snpSlotStart P m ≤ t) (htu : t ≤ snpSlotStart P (m + 1)) :
    snpPos P I t =
      match snpState P I m with
      | .stay i => snpRestingPt P i
      | .move i o => snpMovePos P i o (snpSlotStart P m) (snpSlotStart P (m + 1)) t := by
  have hΔ : 0 ≤ snpDelay P := sub_nonneg.mpr h3D
  have hslot0 : snpSlotStart P 0 = 3 * snpMaxDist P + snpDelay P := by
    unfold snpSlotStart; push_cast; ring
  have hslot_succ : snpSlotStart P (m + 1) = snpSlotStart P m + snpMaxDist P := by
    unfold snpSlotStart; push_cast; ring
  have hslot_m : snpSlotStart P m = snpSlotStart P 0 + (m : ℝ) * snpMaxDist P := by
    unfold snpSlotStart; push_cast; ring
  have hlt_lt : snpSlotStart P m < snpSlotStart P (m + 1) := by linarith
  rcases eq_or_lt_of_le htl with rfl | htl_lt
  · have hrhs : (match snpState P I m with
        | .stay i => snpRestingPt P i
        | .move i o => snpMovePos P i o (snpSlotStart P m) (snpSlotStart P (m + 1))
            (snpSlotStart P m)) = snpRestingPt P (snpActionStart (snpState P I m)) := by
      cases snpState P I m with
      | stay i => rfl
      | move i o => exact snpMovePos_left P i o hlt_lt
    rw [hrhs]
    cases m with
    | zero =>
      unfold snpPos
      have hgt1 : ¬ snpSlotStart P 0 ≤ snpMaxDist P := by linarith
      simp only [hgt1, ↓reduceIte, snpState, snpActionStart]
      by_cases h3 : snpSlotStart P 0 ≤ 3 * snpMaxDist P
      · simp only [h3, ↓reduceIte]
        have hEq : snpSlotStart P 0 = 3 * snpMaxDist P := by linarith
        rw [hEq, linearMove_ge_right _ _ (by linarith) le_rfl]
      · simp only [h3, le_rfl, ↓reduceIte]
    | succ k =>
      unfold snpPos
      have hgt0 : snpSlotStart P 0 < snpSlotStart P (k + 1) := by
        rw [hslot_m]; push_cast; nlinarith
      have hgt1 : ¬ snpSlotStart P (k + 1) ≤ snpMaxDist P := by linarith
      have hgt3 : ¬ snpSlotStart P (k + 1) ≤ 3 * snpMaxDist P := by linarith
      have hgtS : ¬ snpSlotStart P (k + 1) ≤ snpSlotStart P 0 := not_le.mpr hgt0
      simp only [hgt1, hgt3, hgtS, ↓reduceIte]
      have hfl : ⌊(snpSlotStart P (k + 1) - snpSlotStart P 0) / snpMaxDist P⌋ = (k + 1 : ℕ) := by
        rw [hslot_m, add_sub_cancel_left, mul_div_cancel_right₀ _ (ne_of_gt hD_pos)]
        exact Int.floor_natCast (k + 1)
      simp only [hfl, Int.toNat_natCast]
      cases snpState P I (k + 1) with
      | stay i => rfl
      | move i o => exact snpMovePos_left P i o hlt_lt
  · rcases eq_or_lt_of_le htu with rfl | htu_lt
    · have hrhs : (match snpState P I m with
          | .stay i => snpRestingPt P i
          | .move i o => snpMovePos P i o (snpSlotStart P m) (snpSlotStart P (m + 1))
              (snpSlotStart P (m + 1))) = snpRestingPt P (snpActionEnd (snpState P I m)) := by
        cases snpState P I m with
        | stay i => rfl
        | move i o => exact snpMovePos_right P i o hlt_lt
      rw [hrhs, ← snpActionStart_succ P I m]
      unfold snpPos
      have hgt0 : snpSlotStart P 0 < snpSlotStart P (m + 1) := by
        have hle : snpSlotStart P 0 ≤ snpSlotStart P m := by rw [hslot_m]; nlinarith
        linarith
      have hgt1 : ¬ snpSlotStart P (m + 1) ≤ snpMaxDist P := by linarith
      have hgt3 : ¬ snpSlotStart P (m + 1) ≤ 3 * snpMaxDist P := by linarith
      have hgtS : ¬ snpSlotStart P (m + 1) ≤ snpSlotStart P 0 := not_le.mpr hgt0
      simp only [hgt1, hgt3, hgtS, ↓reduceIte]
      have hfl : ⌊(snpSlotStart P (m + 1) - snpSlotStart P 0) / snpMaxDist P⌋ = (m + 1 : ℕ) := by
        have hm1 :
            snpSlotStart P (m + 1) = snpSlotStart P 0 + ((m + 1 : ℕ) : ℝ) * snpMaxDist P := by
          unfold snpSlotStart; push_cast; ring
        rw [hm1, add_sub_cancel_left, mul_div_cancel_right₀ _ (ne_of_gt hD_pos)]
        exact Int.floor_natCast (m + 1)
      simp only [hfl, Int.toNat_natCast]
      have hlt_next : snpSlotStart P (m + 1) < snpSlotStart P (m + 2) := by
        unfold snpSlotStart; push_cast; linarith
      cases snpState P I (m + 1) with
      | stay i => rfl
      | move i o => exact snpMovePos_left P i o hlt_next
    · unfold snpPos
      have hgt0 : snpSlotStart P 0 < t := by
        have hle : snpSlotStart P 0 ≤ snpSlotStart P m := by rw [hslot_m]; nlinarith
        linarith
      have hgt1 : ¬ t ≤ snpMaxDist P := by linarith
      have hgt3 : ¬ t ≤ 3 * snpMaxDist P := by linarith
      have hgtS : ¬ t ≤ snpSlotStart P 0 := not_le.mpr hgt0
      simp only [hgt1, hgt3, hgtS, ↓reduceIte]
      have hfl : ⌊(t - snpSlotStart P 0) / snpMaxDist P⌋ = m := by
        rw [Int.floor_eq_iff]
        constructor
        · rw [le_div_iff₀ hD_pos]
          push_cast
          linarith
        · rw [div_lt_iff₀ hD_pos]
          push_cast
          linarith
      simp only [hfl, Int.toNat_natCast]

private theorem snpPos_lipschitz (P : ProblemInstance) (hD_pos : 0 < snpMaxDist P)
    (h3D : 3 * snpMaxDist P ≤ P.travelTime) (hInit : snpRestingRadius P ≤ 2 * snpMaxDist P)
    (I : InputInstance P) : LipschitzWith 1 (snpPos P I) := by
  have hΔ : 0 ≤ snpDelay P := sub_nonneg.mpr h3D
  have hslot0 : snpSlotStart P 0 = 3 * snpMaxDist P + snpDelay P := by
    unfold snpSlotStart; push_cast; ring
  have hnorm_i0 : dist 0 (snpRestingPt P (snpInitSector P I)) = snpRestingRadius P := by
    rw [dist_zero_left, snpRestingPt, norm_polarPt _ _ (le_of_lt (snpRestingRadius_pos P))]
  have hinit_le : ∀ x y, x ≤ snpSlotStart P 0 → y ≤ snpSlotStart P 0 →
      dist (snpPos P I x) (snpPos P I y) ≤ |x - y| := by
    have hD3 : ∀ x y, x ≤ 3 * snpMaxDist P → y ≤ 3 * snpMaxDist P →
        dist (snpPos P I x) (snpPos P I y) ≤ |x - y| := by
      intro x y hx hy
      have heq : ∀ z, z ≤ 3 * snpMaxDist P →
          snpPos P I z = linearMove 0 (snpRestingPt P (snpInitSector P I))
            (snpMaxDist P) (3 * snpMaxDist P) z := by
        intro z hz
        unfold snpPos
        by_cases h1 : z ≤ snpMaxDist P
        · simp only [h1, ↓reduceIte,
            linearMove_le_left _ _ (by linarith : snpMaxDist P < 3 * snpMaxDist P) h1]
        · simp only [h1, hz, ↓reduceIte]
      rw [heq x hx, heq y hy]
      exact dist_linearMove_le _ _ (by linarith) (by linarith) x y
    intro x y hx hy
    have h3_le : 3 * snpMaxDist P ≤ snpSlotStart P 0 := by linarith
    have hconst : ∀ z, 3 * snpMaxDist P ≤ z → z ≤ snpSlotStart P 0 →
        snpPos P I z = snpRestingPt P (snpInitSector P I) := by
      intro z hz1 hz2
      rcases eq_or_lt_of_le hz1 with rfl | hgt
      · unfold snpPos
        simp only [not_le.mpr (by linarith : snpMaxDist P < 3 * snpMaxDist P), le_rfl, ↓reduceIte,
          linearMove_ge_right _ _ (by linarith : snpMaxDist P < 3 * snpMaxDist P) le_rfl]
      · unfold snpPos
        simp only [not_le.mpr (by linarith : snpMaxDist P < z), not_le.mpr hgt, hz2, ↓reduceIte]
    rcases le_total x (3 * snpMaxDist P) with hx3 | h3x <;>
      rcases le_total y (3 * snpMaxDist P) with hy3 | h3y
    · exact hD3 x y hx3 hy3
    · have h1 := hD3 x (3 * snpMaxDist P) hx3 le_rfl
      rw [hconst y h3y hy, ← hconst (3 * snpMaxDist P) le_rfl h3_le]
      calc
        dist (snpPos P I x) (snpPos P I (3 * snpMaxDist P)) ≤ |x - 3 * snpMaxDist P| := h1
        _ = 3 * snpMaxDist P - x := by rw [abs_of_nonpos (by linarith)]; ring
        _ ≤ y - x := by linarith
        _ = |x - y| := by rw [abs_of_nonpos (by linarith)]; ring
    · have h1 := hD3 (3 * snpMaxDist P) y le_rfl hy3
      rw [hconst x h3x hx, ← hconst (3 * snpMaxDist P) le_rfl h3_le]
      calc
        dist (snpPos P I (3 * snpMaxDist P)) (snpPos P I y) ≤ |3 * snpMaxDist P - y| := h1
        _ = 3 * snpMaxDist P - y := abs_of_nonneg (by linarith)
        _ ≤ x - y := by linarith
        _ = |x - y| := (abs_of_nonneg (by linarith)).symm
    · rw [hconst x h3x hx, hconst y h3y hy, dist_self]
      exact abs_nonneg _
  have hslot_le : ∀ (m : ℕ) (x y : ℝ),
      snpSlotStart P m ≤ x → x ≤ snpSlotStart P (m + 1) →
      snpSlotStart P m ≤ y → y ≤ snpSlotStart P (m + 1) →
      dist (snpPos P I x) (snpPos P I y) ≤ |x - y| := by
    intro m x y hxl hxu hyl hyu
    rw [snpPos_eq_slot P hD_pos h3D I m hxl hxu, snpPos_eq_slot P hD_pos h3D I m hyl hyu]
    have hdiff : snpSlotStart P (m + 1) - snpSlotStart P m = snpMaxDist P := by
      unfold snpSlotStart; push_cast; ring
    cases snpState P I m with
    | stay i => simp [abs_nonneg]
    | move i o =>
      exact dist_snpMovePos_le P i o (le_of_eq hdiff.symm) (by linarith) x y
  have hprefix : ∀ (n : ℕ) (x y : ℝ), x ≤ snpSlotStart P n → y ≤ snpSlotStart P n →
      dist (snpPos P I x) (snpPos P I y) ≤ |x - y| := by
    intro n
    induction n with
    | zero => exact hinit_le
    | succ m ih =>
      intro x y hx hy
      set c := snpSlotStart P m
      have hc_le : c ≤ snpSlotStart P (m + 1) := by unfold c snpSlotStart; push_cast; linarith
      rcases le_total x c with hxc | hcx <;> rcases le_total y c with hyc | hcy
      · exact ih x y hxc hyc
      · have h1 := ih x c hxc le_rfl
        have h2 := hslot_le m c y le_rfl hc_le hcy hy
        calc
          dist (snpPos P I x) (snpPos P I y)
              ≤ dist (snpPos P I x) (snpPos P I c) + dist (snpPos P I c) (snpPos P I y) :=
            dist_triangle _ _ _
          _ ≤ |x - c| + |c - y| := add_le_add h1 h2
          _ = |x - y| := by
            rw [abs_of_nonpos (sub_nonpos.mpr hxc), abs_of_nonpos (sub_nonpos.mpr hcy),
              abs_of_nonpos (sub_nonpos.mpr (le_trans hxc hcy))]
            ring
      · have h1 := hslot_le m x c hcx hx le_rfl hc_le
        have h2 := ih c y le_rfl hyc
        calc
          dist (snpPos P I x) (snpPos P I y)
              ≤ dist (snpPos P I x) (snpPos P I c) + dist (snpPos P I c) (snpPos P I y) :=
            dist_triangle _ _ _
          _ ≤ |x - c| + |c - y| := add_le_add h1 h2
          _ = |x - y| := by
            rw [abs_of_nonneg (sub_nonneg.mpr hcx), abs_of_nonneg (sub_nonneg.mpr hyc),
              abs_of_nonneg (sub_nonneg.mpr (le_trans hyc hcx))]
            ring
      · exact hslot_le m x y hcx hx hcy hy
  refine lipschitzWith_one_of_dist_le fun x y ↦ ?_
  set M : ℝ := max x y
  set n : ℕ := Int.toNat (max 0 ⌈(M - snpSlotStart P 0) / snpMaxDist P⌉)
  have hn : M ≤ snpSlotStart P n := by
    have hnn : 0 ≤ max 0 ⌈(M - snpSlotStart P 0) / snpMaxDist P⌉ := le_max_left _ _
    have hcast : (n : ℝ) = (max 0 ⌈(M - snpSlotStart P 0) / snpMaxDist P⌉ : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hnn
    have hge : (M - snpSlotStart P 0) / snpMaxDist P ≤ (n : ℝ) := by
      rw [hcast]
      exact le_trans (Int.le_ceil _) (by exact_mod_cast le_max_right (0 : ℤ) _)
    have hmul := (div_le_iff₀ hD_pos).mp hge
    have hslot_n : snpSlotStart P n = snpSlotStart P 0 + (n : ℝ) * snpMaxDist P := by
      unfold snpSlotStart; push_cast; ring
    linarith
  exact hprefix n x y (le_trans (le_max_left x y) hn) (le_trans (le_max_right x y) hn)

private theorem snpPos_inCone (P : ProblemInstance) (hR : snpRestingRadius P ≤ 1)
    (I : InputInstance P) (t : ℝ) : inCone P.theta (snpPos P I t) := by
  unfold snpPos
  split_ifs
  · exact inCone_zero (le_of_lt P.theta_pos)
  · exact linearMove_inCone_from_zero (snpRestingPt_inCone P hR (snpInitSector P I))
  · exact snpRestingPt_inCone P hR (snpInitSector P I)
  · dsimp only
    cases snpState P I (Int.toNat ⌊(t - snpSlotStart P 0) / snpMaxDist P⌋) with
    | stay i => exact snpRestingPt_inCone P hR i
    | move i o => exact snpMovePos_inCone P hR i o _ _ t

/-- Stay Near Perimeter (SNP) trajectory on input `I` (`algo:SNP`, `main.tex:479-506`). -/
noncomputable def snpTrajectory (P : ProblemInstance) (hD_pos : 0 < snpMaxDist P)
    (h3D : 3 * snpMaxDist P ≤ P.travelTime) (hInit : snpRestingRadius P ≤ 2 * snpMaxDist P)
    (hR : snpRestingRadius P ≤ 1) (I : InputInstance P) : Trajectory P where
  pos := snpPos P I
  lipschitz := snpPos_lipschitz P hD_pos h3D hInit I
  in_cone := fun t _ ↦ snpPos_inCone P hR I t

private theorem snpSectorCount_causal (P : ProblemInstance) {I₁ I₂ : InputInstance P} {t : ℝ}
    (hpre : prefixBefore I₁ t = prefixBefore I₂ t) (l : Fin (snpNumSectors P)) {m : ℕ}
    (hm : (m : ℝ) * snpMaxDist P ≤ t) :
    snpSectorCount P I₁ l m = snpSectorCount P I₂ l m := by
  classical
  unfold snpSectorCount
  have hsub : ∀ I : InputInstance P,
      I.filter (fun u ↦ decide (inSnpSet P l m u)) =
      (prefixBefore I t).filter (fun u ↦ decide (inSnpSet P l m u)) := fun I ↦
    filter_eq_filter_prefixBefore I _ fun u hu ↦
      lt_of_lt_of_le (of_decide_eq_true hu).2.2.2 hm
  rw [hsub I₁, hsub I₂, hpre]

private theorem snpInitSector_causal (P : ProblemInstance) {I₁ I₂ : InputInstance P} {t : ℝ}
    (hpre : prefixBefore I₁ t = prefixBefore I₂ t) (ht : snpMaxDist P ≤ t) :
    snpInitSector P I₁ = snpInitSector P I₂ := by
  classical
  have h1 : ∀ l, snpSectorCount P I₁ l 1 = snpSectorCount P I₂ l 1 := fun l ↦
    snpSectorCount_causal P hpre l (by simpa using ht)
  unfold snpInitSector
  simp only [h1]

private theorem snpState_causal (P : ProblemInstance) (hD_pos : 0 < snpMaxDist P)
    (h3D : 3 * snpMaxDist P ≤ P.travelTime) {I₁ I₂ : InputInstance P} {t : ℝ}
    (hpre : prefixBefore I₁ t = prefixBefore I₂ t) :
    ∀ m : ℕ, snpSlotStart P m < t → snpState P I₁ m = snpState P I₂ m := by
  have hΔ : 0 ≤ snpDelay P := sub_nonneg.mpr h3D
  intro m
  induction m with
  | zero =>
    intro ht
    have hD_le : snpMaxDist P ≤ t := by
      unfold snpSlotStart at ht; push_cast at ht; linarith
    simp only [snpState, snpInitSector_causal P hpre hD_le]
  | succ k ih =>
    intro ht
    have hprev : snpState P I₁ k = snpState P I₂ k := ih (by
      unfold snpSlotStart at ht ⊢; push_cast at ht ⊢; linarith)
    have hcnt : ∀ (l : Fin (snpNumSectors P)) (r : ℕ), r ≤ k + 4 →
        snpSectorCount P I₁ l r = snpSectorCount P I₂ l r := by
      intro l r hr
      apply snpSectorCount_causal P hpre l
      have hr_cast : (r : ℝ) ≤ ((k + 4 : ℕ) : ℝ) := by exact_mod_cast hr
      unfold snpSlotStart at ht
      push_cast at ht hr_cast
      nlinarith
    have heta : ∀ i l, snpEta P I₁ (k + 1) i l = snpEta P I₂ (k + 1) i l := by
      intro i l
      unfold snpEta
      split_ifs
      · rw [hcnt i (k + 2) (by omega), hcnt i (k + 3) (by omega), hcnt i (k + 4) (by omega)]
      · rw [hcnt l (k + 3) (by omega), hcnt l (k + 4) (by omega)]
    have hc1 : ∀ i, snpChooseC1 P I₁ (k + 1) i = snpChooseC1 P I₂ (k + 1) i := by
      intro i
      classical
      unfold snpChooseC1
      simp only [heta, hcnt _ (k + 3) (by omega)]
    have hsw : ∀ i, snpShouldSwitch P I₁ (k + 1) i = snpShouldSwitch P I₂ (k + 1) i := by
      intro i
      unfold snpShouldSwitch
      simp only [hc1, hcnt _ (k + 2) (by omega), hcnt _ (k + 3) (by omega)]
    simp only [snpState, hprev]
    cases snpState P I₂ k with
    | move _ o => rfl
    | stay i =>
      dsimp only
      rw [hsw i, hc1 i]

/-- Causal Stay Near Perimeter (SNP) online algorithm (`algo:SNP`, `main.tex:479-506`). -/
noncomputable def snpAlg (P : ProblemInstance) (hD_pos : 0 < snpMaxDist P)
    (h3D : 3 * snpMaxDist P ≤ P.travelTime) (hInit : snpRestingRadius P ≤ 2 * snpMaxDist P)
    (hR : snpRestingRadius P ≤ 1) : OnlineAlgorithm P where
  run := snpTrajectory P hD_pos h3D hInit hR
  causal := fun I₁ I₂ t _ hpre ↦ by
    change snpPos P I₁ t = snpPos P I₂ t
    by_cases h1 : t ≤ snpMaxDist P
    · simp only [snpPos, h1, ↓reduceIte]
    · push Not at h1
      have hinit : snpInitSector P I₁ = snpInitSector P I₂ :=
        snpInitSector_causal P hpre (le_of_lt h1)
      by_cases h3 : t ≤ 3 * snpMaxDist P
      · simp only [snpPos, not_le.mpr h1, h3, ↓reduceIte, hinit]
      · by_cases hS : t ≤ snpSlotStart P 0
        · simp only [snpPos, not_le.mpr h1, h3, hS, ↓reduceIte, hinit]
        · push Not at hS
          set q : ℝ := (t - snpSlotStart P 0) / snpMaxDist P
          set m : ℕ := Int.toNat ⌊q⌋
          have hq0 : 0 ≤ q := div_nonneg (by linarith) (le_of_lt hD_pos)
          have hm_cast : (m : ℝ) = (⌊q⌋ : ℝ) := by
            exact_mod_cast Int.toNat_of_nonneg (Int.floor_nonneg.mpr hq0)
          have hml : snpSlotStart P m ≤ t := by
            have hslot_m : snpSlotStart P m = snpSlotStart P 0 + (m : ℝ) * snpMaxDist P := by
              unfold snpSlotStart; push_cast; ring
            rw [hslot_m, hm_cast]
            have := (le_div_iff₀ hD_pos).mp (Int.floor_le q)
            linarith
          have hmu : t ≤ snpSlotStart P (m + 1) := by
            have hslot_m1 : snpSlotStart P (m + 1) =
                snpSlotStart P 0 + ((m : ℝ) + 1) * snpMaxDist P := by
              unfold snpSlotStart; push_cast; ring
            rw [hslot_m1, hm_cast]
            have := (div_lt_iff₀ hD_pos).mp (Int.lt_floor_add_one q)
            linarith
          rcases eq_or_lt_of_le hml with hEq | hLt
          · rw [snpPos_eq_slot P hD_pos h3D I₁ m hml hmu,
              snpPos_eq_slot P hD_pos h3D I₂ m hml hmu]
            rcases Nat.eq_zero_or_pos m with hm0 | hmpos
            · rw [hm0]; simp only [snpState, hinit]
            · set k : ℕ := m - 1
              have hkm : k + 1 = m := Nat.sub_add_cancel hmpos
              have hprev : snpState P I₁ k = snpState P I₂ k :=
                snpState_causal P hD_pos h3D hpre k (by
                  rw [← hkm] at hEq
                  unfold snpSlotStart at hEq ⊢
                  push_cast at hEq ⊢
                  linarith)
              have hlt_s : snpSlotStart P m < snpSlotStart P (m + 1) := by
                unfold snpSlotStart; push_cast; linarith
              have heval : ∀ I : InputInstance P,
                  (match snpState P I m with
                    | .stay i => snpRestingPt P i
                    | .move i o => snpMovePos P i o (snpSlotStart P m)
                        (snpSlotStart P (m + 1)) t) =
                  snpRestingPt P (snpActionStart (snpState P I m)) := by
                intro I
                rw [← hEq]
                cases snpState P I m with
                | stay i => rfl
                | move i o => exact snpMovePos_left P i o hlt_s
              rw [heval I₁, heval I₂, ← hkm, snpActionStart_succ, snpActionStart_succ, hprev]
          · rw [snpPos_eq_slot P hD_pos h3D I₁ m hml hmu,
              snpPos_eq_slot P hD_pos h3D I₂ m hml hmu,
              snpState_causal P hD_pos h3D hpre m hLt]

/-! ### Lemma `lem:1captureset` (`main.tex:562-569`) -/

/-- Staying at resting point `i` during slot `m` captures every intruder in `S_i^{m + 1}`. -/
theorem snp_stay_captures_set (P : ProblemInstance) (hD_pos : 0 < snpMaxDist P)
    (h3D : 3 * snpMaxDist P ≤ P.travelTime) (hInit : snpRestingRadius P ≤ 2 * snpMaxDist P)
    (hR : snpRestingRadius P ≤ 1) (I : InputInstance P) (m : ℕ) (i : Fin (snpNumSectors P))
    (hstay : snpState P I m = .stay i) (u : Intruder P) (hu : inSnpSet P i (m + 1) u) :
    capturedBy P (snpTrajectory P hD_pos h3D hInit hR I) u := by
  rw [capturedBy_iff]
  refine ⟨u.arrivalTime + P.travelTime, by linarith [P.travelTime_pos], le_rfl, ?_⟩
  change dist (snpPos P I (u.arrivalTime + P.travelTime))
    (intruderPos P u (u.arrivalTime + P.travelTime)) ≤ P.r
  have htl : snpSlotStart P m ≤ u.arrivalTime + P.travelTime := by
    have hlo : (m : ℝ) * snpMaxDist P ≤ u.arrivalTime := by simpa using hu.2.2.1
    unfold snpSlotStart snpDelay
    push_cast
    linarith
  have htu : u.arrivalTime + P.travelTime ≤ snpSlotStart P (m + 1) := by
    have hhi : u.arrivalTime < ((m + 1 : ℕ) : ℝ) * snpMaxDist P := hu.2.2.2
    unfold snpSlotStart snpDelay
    push_cast at hhi ⊢
    linarith
  rw [snpPos_eq_slot P hD_pos h3D I m htl htu, hstay, intruderPos_eq, intruderRadius_perim]
  exact dist_snpRestingPt_perim_le P i (abs_sub_snpRestingAngle_of_inSnpSector P hu.1)

/-- Lemma `lem:1captureset` (`main.tex:562-569`): if SNP is at resting point `N_i` at iteration
`j ≥ 1` (i.e. `snpState P I (j - 1) = .stay i`), then SNP captures either every intruder in
`S_i^{j + 1}` or every intruder in `S_o^{j + 2}`, where `N_o = snpChooseC1 P I j i`. -/
theorem snp_one_capture_set (P : ProblemInstance) (hD_pos : 0 < snpMaxDist P)
    (h3D : 3 * snpMaxDist P ≤ P.travelTime) (hInit : snpRestingRadius P ≤ 2 * snpMaxDist P)
    (hR : snpRestingRadius P ≤ 1) (I : InputInstance P) {j : ℕ} (hj : 1 ≤ j)
    (i : Fin (snpNumSectors P)) (hAt : snpState P I (j - 1) = .stay i) :
    (∀ u, inSnpSet P i (j + 1) u → capturedBy P (snpTrajectory P hD_pos h3D hInit hR I) u) ∨
    (∀ u, inSnpSet P (snpChooseC1 P I j i) (j + 2) u →
      capturedBy P (snpTrajectory P hD_pos h3D hInit hR I) u) := by
  have hj_eq : j - 1 + 1 = j := Nat.sub_add_cancel hj
  by_cases hsw : snpShouldSwitch P I j i = true
  · right
    have hmove : snpState P I j = .move i (snpChooseC1 P I j i) := by
      rw [← hj_eq]
      simp only [snpState, hAt, hj_eq, hsw, ↓reduceIte]
    have hstay_o : snpState P I (j + 1) = .stay (snpChooseC1 P I j i) := by
      simp only [snpState, hmove]
    intro u hu
    exact snp_stay_captures_set P hD_pos h3D hInit hR I (j + 1) _ hstay_o u hu
  · left
    have hstay_i : snpState P I j = .stay i := by
      rw [← hj_eq]
      simp only [snpState, hAt, hj_eq, hsw, Bool.false_eq_true, ↓reduceIte]
    intro u hu
    exact snp_stay_captures_set P hD_pos h3D hInit hR I j i hstay_i u hu

/-! ### Semantic API lemmas for downstream reasoning -/

theorem snpThetaS_eq (P : ProblemInstance) : snpThetaS P = Real.arctan (P.r / P.rho) := by
  rfl

theorem snpNumSectors_eq (P : ProblemInstance) :
    snpNumSectors P = Nat.ceil (P.theta / snpThetaS P) := by
  rfl

theorem snpRestingRadius_eq (P : ProblemInstance) :
    snpRestingRadius P = P.rho / Real.cos (snpThetaS P) := by
  rfl

theorem snpRestingAngle_eq (P : ProblemInstance) (l : Fin (snpNumSectors P)) :
    snpRestingAngle P l =
      (((l.val + 1 : ℕ) : ℝ) - ((snpNumSectors P : ℝ) + 1) / 2) * (2 * snpThetaS P) := by
  rfl

theorem snpRestingPt_eq (P : ProblemInstance) (l : Fin (snpNumSectors P)) :
    snpRestingPt P l = polarPt (snpRestingRadius P) (snpRestingAngle P l) := by
  rfl

theorem snpMaxDist_eq (P : ProblemInstance) :
    snpMaxDist P =
      if ((snpNumSectors P : ℝ) - 1) * snpThetaS P < Real.pi / 2 then
        2 * snpRestingRadius P * Real.sin (((snpNumSectors P : ℝ) - 1) * snpThetaS P)
      else
        2 * snpRestingRadius P := by
  rfl

theorem inSnpInterval_iff (P : ProblemInstance) (m : ℕ) (t : ℝ) :
    inSnpInterval P m t ↔
      1 ≤ m ∧ ((m - 1 : ℕ) : ℝ) * snpMaxDist P ≤ t ∧ t < (m : ℝ) * snpMaxDist P := by
  rfl

theorem inSnpSet_iff (P : ProblemInstance) (l : Fin (snpNumSectors P)) (m : ℕ) (u : Intruder P) :
    inSnpSet P l m u ↔ inSnpSector P l u.angle ∧ inSnpInterval P m u.arrivalTime := by
  rfl

theorem snpSectorCount_eq (P : ProblemInstance) (I : InputInstance P)
    (l : Fin (snpNumSectors P)) (m : ℕ) [DecidablePred (inSnpSet P l m)] :
    snpSectorCount P I l m = (I.filter fun u ↦ decide (inSnpSet P l m u)).length := by
  classical
  unfold snpSectorCount
  congr 1
  refine List.filter_congr fun u _ ↦ ?_
  simp

theorem snpEta_eq (P : ProblemInstance) (I : InputInstance P) (j : ℕ)
    (i l : Fin (snpNumSectors P)) :
    snpEta P I j i l =
      if l = i then
        snpSectorCount P I i (j + 1) + snpSectorCount P I i (j + 2) + snpSectorCount P I i (j + 3)
      else
        snpSectorCount P I l (j + 2) + snpSectorCount P I l (j + 3) := by
  rfl

theorem snpInitSector_eq_of_unique_pos (P : ProblemInstance) (I : InputInstance P)
    (l₀ : Fin (snpNumSectors P)) (hcnt : ∀ l, snpSectorCount P I l 1 = if l = l₀ then 1 else 0) :
    snpInitSector P I = l₀ := by
  classical
  unfold snpInitSector
  have hsup : Finset.univ.sup (fun l ↦ snpSectorCount P I l 1) = 1 := by
    apply le_antisymm
    · refine Finset.sup_le fun l _ ↦ ?_
      rw [hcnt l]; split_ifs <;> omega
    · exact le_trans (by rw [hcnt l₀]; simp)
        (Finset.le_sup (f := fun l ↦ snpSectorCount P I l 1) (Finset.mem_univ l₀))
  have hfilt : Finset.univ.filter (fun l ↦ snpSectorCount P I l 1 = 1) = {l₀} := by
    ext l
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, hcnt l]
    split_ifs with h <;> simp [h]
  simp only [hsup, hfilt, Finset.singleton_nonempty, ↓reduceDIte, Finset.min'_singleton]

theorem snpChooseC1_eq_self_of_max (P : ProblemInstance) (I : InputInstance P) (j : ℕ)
    (i : Fin (snpNumSectors P)) (hmax : ∀ l, snpEta P I j i l ≤ snpEta P I j i i) :
    snpChooseC1 P I j i = i := by
  classical
  unfold snpChooseC1
  have hsup : Finset.univ.sup (fun l ↦ snpEta P I j i l) = snpEta P I j i i :=
    le_antisymm (Finset.sup_le fun l _ ↦ hmax l)
      (Finset.le_sup (f := fun l ↦ snpEta P I j i l) (Finset.mem_univ i))
  simp [hsup]

theorem snpShouldSwitch_false_of_choose_eq (P : ProblemInstance) (I : InputInstance P) (j : ℕ)
    (i : Fin (snpNumSectors P)) (h : snpChooseC1 P I j i = i) :
    snpShouldSwitch P I j i = false := by
  simp [snpShouldSwitch, h]

theorem snpState_zero (P : ProblemInstance) (I : InputInstance P) :
    snpState P I 0 = .stay (snpInitSector P I) := by
  rfl

theorem snpState_succ_stay (P : ProblemInstance) (I : InputInstance P) (m : ℕ)
    (i : Fin (snpNumSectors P)) (hstay : snpState P I m = .stay i)
    (hnosw : snpShouldSwitch P I (m + 1) i = false) :
    snpState P I (m + 1) = .stay i := by
  simp [snpState, hstay, hnosw]

theorem snpTrajectory_pos_eq (P : ProblemInstance) (hD_pos : 0 < snpMaxDist P)
    (h3D : 3 * snpMaxDist P ≤ P.travelTime) (hInit : snpRestingRadius P ≤ 2 * snpMaxDist P)
    (hR : snpRestingRadius P ≤ 1) (I : InputInstance P) (t : ℝ) :
    (snpTrajectory P hD_pos h3D hInit hR I).pos t = snpPos P I t := by
  rfl

theorem snpAlg_run_eq (P : ProblemInstance) (hD_pos : 0 < snpMaxDist P)
    (h3D : 3 * snpMaxDist P ≤ P.travelTime) (hInit : snpRestingRadius P ≤ 2 * snpMaxDist P)
    (hR : snpRestingRadius P ≤ 1) (I : InputInstance P) :
    (snpAlg P hD_pos h3D hInit hR).run I = snpTrajectory P hD_pos h3D hInit hR I := by
  rfl

/-- If SNP stays at its initial sector `i₀` for every slot `m : ℕ`, then at every time `t` its
position lies on the segment `[0, snpRestingPt P i₀]`. -/
theorem snpPos_on_ray_of_stay_all (P : ProblemInstance) (I : InputInstance P)
    (hstay : ∀ m : ℕ, snpState P I m = .stay (snpInitSector P I)) (t : ℝ) :
    ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ snpPos P I t = s • snpRestingPt P (snpInitSector P I) := by
  unfold snpPos
  split_ifs
  · exact ⟨0, le_rfl, zero_le_one, by simp⟩
  · obtain ⟨s, hs0, hs1, hEq⟩ := linearMove_eq_convex_combo 0
      (snpRestingPt P (snpInitSector P I)) (snpMaxDist P) (3 * snpMaxDist P) t
    refine ⟨s, hs0, hs1, ?_⟩
    simpa [smul_zero, zero_add] using hEq
  · exact ⟨1, zero_le_one, le_rfl, by simp⟩
  · dsimp only
    rw [hstay]
    exact ⟨1, zero_le_one, le_rfl, by simp⟩

end Papers.arxiv_2110_04667
