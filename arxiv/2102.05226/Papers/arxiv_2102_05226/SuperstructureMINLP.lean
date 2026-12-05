module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jose Adrian Chavez Velasco, Radhakrishna
   Tumbalam Gooty, Mohit Tawarmalani, Rakesh Agrawal, "Optimal Design of Membrane Cascades for
   Gaseous and Liquid Mixtures via MINLP", arXiv:2102.05226 (v1),
   https://arxiv.org/abs/2102.05226. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2102_05226.ConcavityBounds
public import «Papers».arxiv_2102_05226.CompressorCuts
public import «Papers».arxiv_2102_05226.Objective
public import «Papers».arxiv_2102_05226.PermeatorDAE
public import «Papers».arxiv_2102_05226.SuperstructureBalance

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Cascade MINLP Variable Bounds, Valid Linear Cuts, and Joint Non-Vacuity

Formalization under standard Lean axioms of the product-mixer composition sandwiches, derivation of
all six valid linear cut families directly from `IsCascadeFeasible` and `IsStageMonotone`, the
canonical hyperrectangle variable bounds `standardCascadeBounds` (mole-fraction bounds, driving
bounds, and concave composition-gap bounds) together with their strict positivity and soundness,
and a genuine two-stage crossflow membrane cascade witness simultaneously inhabiting every core
predicate in Jose Adrian Chavez Velasco, Radhakrishna Tumbalam Gooty, Mohit Tawarmalani, and
Rakesh Agrawal, *Optimal Design of Membrane Cascades for Gaseous and Liquid Mixtures via MINLP*
(`arXiv:2102.05226v1`).

## Main declarations

- **Product-mixer sandwiches and valid linear cuts**:
  - `Papers.«arxiv-2102.05226».permeate_product_sandwich`,
    `Papers.«arxiv-2102.05226».retentate_product_sandwich`,
    `Papers.«arxiv-2102.05226».IsCascadeFeasible.driving_eq_drivingParamK`,
    `Papers.«arxiv-2102.05226».IsCascadeFeasible.meetsLinearCuts`,
    `Papers.«arxiv-2102.05226».IsCascadeFeasible.meetsLinearCuts_of_meetsMinSelectivity`.
- **Canonical hyperrectangle variable bounds**:
  - `Papers.«arxiv-2102.05226».standardCascadeBounds`,
    `Papers.«arxiv-2102.05226».standardCascadeBounds_zLo_pos`,
    `Papers.«arxiv-2102.05226».isBoxBounded_standardCascadeBounds`.
- **Joint intended-domain non-vacuity and full-cascade index-one witness**:
  - `Papers.«arxiv-2102.05226».twoStage_cascadeFeasible_witness`.

## Source correspondence

Source file: `main.tex` (`arXiv:2102.05226v1`):
- Variable-bound construction for flows, driving parameters, stage cuts, mole fractions, and
  auxiliary gap variables (lines 748–816): `standardCascadeBounds`,
  `standardCascadeBounds_zLo_pos`, `isBoxBounded_standardCascadeBounds`.
- Valid linear cuts derived from Properties P1–P5 and product-mixer balances (lines 925–939):
  `permeate_product_sandwich`, `retentate_product_sandwich`,
  `IsCascadeFeasible.meetsLinearCuts`,
  `IsCascadeFeasible.meetsLinearCuts_of_meetsMinSelectivity`.
- Joint consistency of the complete MINLP `(W)` with `standardCascadeBounds`, `MeetsLinearCuts`,
  and `IsBypassPermeateSplit` (lines 636–816, 925–939, and 1041–1069):
  `twoStage_cascadeFeasible_witness`.

## Formalization notes

See `Papers/arxiv-2102.05226/README.md` (`## Formalization Notes`) and
`twoStage_cascadeFeasible_witness` for the full-cascade manifestation of the lower summation limit
$j = 1$ versus $j = 2$ in the linearized compressor constraint (line 1047).
-/

@[expose] public section

namespace Papers.arxiv_2102_05226

/-! ### 1. Product-mixer sandwiches and valid linear cuts from `IsCascadeFeasible` -/

section ValidLinearCuts

/-- Product-mixer sandwich for the permeate product stream: from nonnegative bypass flows
$f_1, f_2 \ge 0$ with $f_1 + f_2 = F^{\mathrm{per}} > 0$, $f_1 y_1 + f_2 y_2 = F^{\mathrm{per}}
Y^{\mathrm{per}}$, and $y_2 \le y_1$, the permeate product composition satisfies
$y_2 \le Y^{\mathrm{per}} \le y_1$. -/
theorem permeate_product_sandwich {f1 f2 y1 y2 FPer YPer : ℝ}
    (hf1 : 0 ≤ f1) (hf2 : 0 ≤ f2) (hFPer : 0 < FPer)
    (homb : f1 + f2 = FPer) (hcmb : f1 * y1 + f2 * y2 = FPer * YPer)
    (hmono : y2 ≤ y1) :
    y2 ≤ YPer ∧ YPer ≤ y1 := by
  have hlo : FPer * y2 ≤ FPer * YPer := by
    calc FPer * y2 = f1 * y2 + f2 * y2 := by rw [← homb]; ring
      _ ≤ f1 * y1 + f2 * y2 := by linarith [mul_le_mul_of_nonneg_left hmono hf1]
      _ = FPer * YPer := hcmb
  have hhi : FPer * YPer ≤ FPer * y1 := by
    calc FPer * YPer = f1 * y1 + f2 * y2 := hcmb.symm
      _ ≤ f1 * y1 + f2 * y1 := by linarith [mul_le_mul_of_nonneg_left hmono hf2]
      _ = FPer * y1 := by rw [← homb]; ring
  exact ⟨le_of_mul_le_mul_left hlo hFPer, le_of_mul_le_mul_left hhi hFPer⟩

/-- Product-mixer sandwich for the retentate product stream: from nonnegative bypass flows
$f_{N-1}, f_N \ge 0$ with $f_{N-1} + f_N = F^{\mathrm{out}} > 0$, $f_{N-1} x_{N-1} + f_N x_N =
F^{\mathrm{out}} X^{\mathrm{out}}$, and $x_N \le x_{N-1}$, the retentate product composition
satisfies $x_N \le X^{\mathrm{out}} \le x_{N-1}$. -/
theorem retentate_product_sandwich {fPrev fLast xPrev xLast FOut XOut : ℝ}
    (hfPrev : 0 ≤ fPrev) (hfLast : 0 ≤ fLast) (hFOut : 0 < FOut)
    (homb : fPrev + fLast = FOut) (hcmb : fPrev * xPrev + fLast * xLast = FOut * XOut)
    (hmono : xLast ≤ xPrev) :
    xLast ≤ XOut ∧ XOut ≤ xPrev :=
  permeate_product_sandwich hfPrev hfLast hFOut homb hcmb hmono

/-- Any feasible cascade `IsCascadeFeasible` with $S \neq 1$ satisfies
$k = \mathrm{drivingParamK}(S, C_A, C_B, u)$. -/
theorem IsCascadeFeasible.driving_eq_drivingParamK {N : ℕ} {hN : 2 ≤ N}
    {S CA CB F XF FPer YPer FOut XOut u k : ℝ}
    {fl : CascadeFlows N} {comp : CascadeCompositions N} {rt : CascadeRouting N}
    {θ zIn zOut : Fin N → ℝ} {bnd : CascadeBounds N}
    (hfeas : IsCascadeFeasible hN S CA CB F XF FPer YPer FOut XOut u k fl comp rt θ zIn zOut bnd)
    (hS : S ≠ 1) :
    k = drivingParamK S CA CB u := by
  have hS2 : (S - 1) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hS)
  rw [drivingParamK_apply, ← hfeas.driving_eq, mul_comm, mul_div_cancel_right₀ _ hS2]

/-- Direct derivation of all six valid linear cut families (`MeetsLinearCuts`) from
`IsCascadeFeasible` and `IsStageMonotone` on an active $N$-stage cascade ($S > 1$, $0 < k$,
$k (S - 1)^2 < S$, $F^{\mathrm{per}}, F^{\mathrm{out}} > 0$, $f_j^{\mathrm{in}} > 0$,
$\theta_j \in (0, 1)$, and $y_j^{\mathrm{in}}, y_j^{\mathrm{out}} \in (0, 1)$). -/
theorem IsCascadeFeasible.meetsLinearCuts {N : ℕ} {hN : 2 ≤ N}
    {S CA CB F XF FPer YPer FOut XOut u k : ℝ}
    {fl : CascadeFlows N} {comp : CascadeCompositions N} {rt : CascadeRouting N}
    {θ zIn zOut : Fin N → ℝ} {bnd : CascadeBounds N}
    (hfeas : IsCascadeFeasible hN S CA CB F XF FPer YPer FOut XOut u k fl comp rt θ zIn zOut bnd)
    (hmono : IsStageMonotone comp)
    (hS : 1 < S) (hk : 0 < k) (hkS : k * (S - 1) ^ 2 < S)
    (hFPer : 0 < FPer) (hFOut : 0 < FOut)
    (hfIn : ∀ j : Fin N, 0 < fl.fIn j)
    (hθ : ∀ j : Fin N, θ j ∈ Set.Ioo (0 : ℝ) 1)
    (hyIn : ∀ j : Fin N, comp.yIn j ∈ Set.Ioo (0 : ℝ) 1)
    (hyOut : ∀ j : Fin N, comp.yOut j ∈ Set.Ioo (0 : ℝ) 1) :
    MeetsLinearCuts hN YPer XOut comp := by
  have hp3 := (permeateOfRetentate_strictMono_x hS hk.le hkS).monotoneOn
  have heq : ∀ j : Fin N,
      comp.xIn j ∈ Set.Icc (0 : ℝ) 1 ∧ comp.xOut j ∈ Set.Icc (0 : ℝ) 1 ∧
        comp.yIn j = permeateOfRetentate S k (comp.xIn j) ∧
        comp.yOut j = permeateOfRetentate S k (comp.xOut j) := fun j ↦
    (hfeas.permeator j).permeate_eq_permeateOfRetentate hS hk.le hkS
      ⟨(hyIn j).1.le, (hyIn j).2.le⟩ ⟨(hyOut j).1.le, (hyOut j).2.le⟩
  have hfp0 : 0 ≤ fl.fPerBypass ⟨0, by omega⟩ :=
    (hfeas.routing.perBypass_bounds ⟨0, by omega⟩ (by dsimp; omega)).1
  have hfp1 : 0 ≤ fl.fPerBypass ⟨1, by omega⟩ :=
    (hfeas.routing.perBypass_bounds ⟨1, by omega⟩ (by dsimp; omega)).1
  have hfoPrev : 0 ≤ fl.fOutBypass ⟨N - 2, by omega⟩ := hfeas.routing.outBypassPrev_bounds.1
  have hfoLast : 0 ≤ fl.fOutBypass ⟨N - 1, by omega⟩ := hfeas.routing.outBypassLast_bounds.1
  have hperm_sand : comp.yPer ⟨1, by omega⟩ ≤ YPer ∧ YPer ≤ comp.yPer ⟨0, by omega⟩ :=
    permeate_product_sandwich hfp0 hfp1 hFPer hfeas.balance.perm_prod_omb
      hfeas.balance.perm_prod_cmb (hmono ⟨1, by omega⟩ (by dsimp; omega)).2.2
  have hret_sand : comp.xOut ⟨N - 1, by omega⟩ ≤ XOut ∧ XOut ≤ comp.xOut ⟨N - 2, by omega⟩ := by
    have hstep := (hmono ⟨N - 1, by omega⟩ (by dsimp; omega)).2.1
    have hidx : (⟨(⟨N - 1, by omega⟩ : Fin N).val - 1, by omega⟩ : Fin N) =
        ⟨N - 2, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hidx] at hstep
    exact retentate_product_sandwich hfoPrev hfoLast hFOut hfeas.balance.ret_prod_omb
      hfeas.balance.ret_prod_cmb hstep
  refine ⟨?_, ?_, hmono, ?_, hperm_sand.2, hret_sand.1⟩
  · intro j
    exact ⟨(hfeas.permeator j).xOut_le_xIn hS hk hkS (hyIn j) (hyOut j) ⟨(hθ j).1.le, (hθ j).2⟩,
      (hfeas.permeator j).xIn_le_yPer (hfeas.isPermeatorOverallBalance j)
        hS hk hkS (hyIn j) (hyOut j) (hfIn j) (hθ j)⟩
  · intro j
    exact (hfeas.permeator j).yPer_mem_Icc (hfeas.isPermeatorOverallBalance j)
      hS hk hkS (hyIn j) (hyOut j) (hfIn j) (hθ j)
  · intro j hj
    have hm := hmono j hj
    obtain ⟨hxIn_j, hxOut_j, hyIn_j, hyOut_j⟩ := heq j
    obtain ⟨hxIn_p, hxOut_p, hyIn_p, hyOut_p⟩ := heq ⟨j.val - 1, by omega⟩
    rw [hyIn_j, hyIn_p, hyOut_j, hyOut_p]
    exact ⟨hp3 hxIn_j hxIn_p hm.1, hp3 hxOut_j hxOut_p hm.2.1⟩

/-- Under `MeetsMinSelectivity S CA CB bnd.uLo bnd.uUp` with $C_A > 0$, $C_B \ge 0$, and
$u^{\mathrm{lo}} > 0$, every active cascade satisfying `IsCascadeFeasible` and `IsStageMonotone`
automatically satisfies `MeetsLinearCuts` without separate hypotheses on $k$. -/
theorem IsCascadeFeasible.meetsLinearCuts_of_meetsMinSelectivity {N : ℕ} {hN : 2 ≤ N}
    {S CA CB F XF FPer YPer FOut XOut u k : ℝ}
    {fl : CascadeFlows N} {comp : CascadeCompositions N} {rt : CascadeRouting N}
    {θ zIn zOut : Fin N → ℝ} {bnd : CascadeBounds N}
    (hfeas : IsCascadeFeasible hN S CA CB F XF FPer YPer FOut XOut u k fl comp rt θ zIn zOut bnd)
    (hmin : MeetsMinSelectivity S CA CB bnd.uLo bnd.uUp)
    (hmono : IsStageMonotone comp)
    (hCA : 0 < CA) (hCB : 0 ≤ CB) (huLo : 0 < bnd.uLo)
    (hFPer : 0 < FPer) (hFOut : 0 < FOut)
    (hfIn : ∀ j : Fin N, 0 < fl.fIn j)
    (hθ : ∀ j : Fin N, θ j ∈ Set.Ioo (0 : ℝ) 1)
    (hyIn : ∀ j : Fin N, comp.yIn j ∈ Set.Ioo (0 : ℝ) 1)
    (hyOut : ∀ j : Fin N, comp.yOut j ∈ Set.Ioo (0 : ℝ) 1) :
    MeetsLinearCuts hN YPer XOut comp := by
  have hS : 1 < S := hmin.1
  have hu_mem : u ∈ Set.Icc bnd.uLo bnd.uUp := hfeas.box_bounds.u_mem
  have hu_pos : 0 < u := lt_of_lt_of_le huLo hu_mem.1
  have hk_eq : k = drivingParamK S CA CB u := hfeas.driving_eq_drivingParamK hS.ne'
  have hk : 0 < k := by
    rw [hk_eq, drivingParamK_pos_iff hS hCA hu_pos]
    exact lt_of_le_of_lt (le_max_left _ _) (hmin.2 u hu_mem)
  have hkS : k * (S - 1) ^ 2 < S := by
    rw [hk_eq]
    exact drivingParamK_mul_sq_lt_selectivity hS hCB hu_pos.le
  exact hfeas.meetsLinearCuts hmono hS hk hkS hFPer hFOut hfIn hθ hyIn hyOut

end ValidLinearCuts

/-! ### 2. Canonical hyperrectangle variable bounds (`standardCascadeBounds`) -/

section StandardCascadeBounds

/-- Canonical hyperrectangle variable bounds for an $N$-stage membrane cascade MINLP `(W)`,
assembling the natural feed and product bypass flow bounds $(F, F^{\mathrm{per}},
F^{\mathrm{out}})$, internal flow bound $M_{\mathrm{flow}}$, operating window $[u^{\mathrm{lo}},
u^{\mathrm{up}}]$, induced driving-parameter window $[k(u^{\mathrm{lo}}), k(u^{\mathrm{up}})]$,
stage-cut window $[0, 1 - \epsilon_\theta]$, tight equilibrium mole-fraction bounds, and exact
concave composition-gap bounds (`zLowerBound`, `zUpperBound`). -/
noncomputable def standardCascadeBounds (N : ℕ)
    (S CA CB F FPer FOut XOut YPer uLo uUp εθ εx Mflow : ℝ) : CascadeBounds N :=
  let kLo := drivingParamK S CA CB uLo
  let kUp := drivingParamK S CA CB uUp
  let yInLo := permeateOfRetentate S kLo XOut
  let yInUp := permeateOfRetentate S kUp YPer
  let xOutLo : Fin N → ℝ := fun j ↦ if j.val + 1 < N then XOut else εx
  let yOutLo : Fin N → ℝ := fun j ↦ permeateOfRetentate S kLo (xOutLo j)
  let yOutUp : Fin N → ℝ := fun j ↦ if j.val = 0 then yInUp else YPer
  { fFeedUp := fun _ ↦ F
    fRecy1Up := fun _ ↦ Mflow
    fRecy2Up := fun _ ↦ Mflow
    fPerBypassUp := fun _ ↦ FPer
    fOutBypassUp := fun _ ↦ FOut
    fOut1Up := Mflow
    fInUp := fun _ ↦ Mflow
    fOutUp := fun _ ↦ Mflow
    fPerUp := fun _ ↦ Mflow
    uLo := uLo
    uUp := uUp
    kLo := kLo
    kUp := kUp
    θLo := fun _ ↦ 0
    θUp := fun _ ↦ 1 - εθ
    xInLo := fun _ ↦ XOut
    xInUp := fun _ ↦ YPer
    xOutLo := xOutLo
    xOutUp := fun j ↦ retentateOfPermeate S kLo (yOutUp j)
    yPerLo := yOutLo
    yPerUp := yOutUp
    yInLo := fun _ ↦ yInLo
    yInUp := fun _ ↦ yInUp
    yOutLo := yOutLo
    yOutUp := yOutUp
    zInLo := fun _ ↦ zLowerBound S kLo yInLo yInUp
    zInUp := fun _ ↦ zUpperBound S kUp yInLo yInUp
    zOutLo := fun j ↦ zLowerBound S kLo (yOutLo j) (yOutUp j)
    zOutUp := fun j ↦ zUpperBound S kUp (yOutLo j) (yOutUp j) }

private lemma antitone_of_step {N : ℕ} {g : Fin N → ℝ}
    (hstep : ∀ j : Fin N, (hj : 1 ≤ j.val) → g j ≤ g ⟨j.val - 1, by omega⟩)
    {i j : Fin N} (hij : i.val ≤ j.val) : g j ≤ g i := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hij
  induction d generalizing j with
  | zero =>
    have heq : j = i := Fin.ext (by omega)
    rw [heq]
  | succ d ih =>
    have hj1 : 1 ≤ j.val := by omega
    have hprev : g j ≤ g ⟨j.val - 1, by omega⟩ := hstep j hj1
    have hprev_le : g ⟨j.val - 1, by omega⟩ ≤ g i := ih (by dsimp; omega) (by dsimp; omega)
    exact hprev.trans hprev_le

/-- Strict positivity of the auxiliary composition-gap lower bounds `(zInLo j, zOutLo j)` in
`standardCascadeBounds` whenever `MeetsMinSelectivity S CA CB uLo uUp` holds on $0 < u^{\mathrm{lo}}
\le u^{\mathrm{up}}$ ($C_A > 0$, $C_B \ge 0$) and $X^{\mathrm{out}}, Y^{\mathrm{per}}, \epsilon_x
\in (0, 1)$, guaranteeing well-definedness of $\ln z_j^{\mathrm{in}}$ and
$\ln z_j^{\mathrm{out}}$. -/
theorem standardCascadeBounds_zLo_pos {N : ℕ}
    {S CA CB F FPer FOut XOut YPer uLo uUp εθ εx Mflow : ℝ}
    (hmin : MeetsMinSelectivity S CA CB uLo uUp)
    (hCA : 0 < CA) (hCB : 0 ≤ CB) (huLo : 0 < uLo) (huLoUp : uLo ≤ uUp)
    (hXOut : XOut ∈ Set.Ioo (0 : ℝ) 1) (hYPer : YPer ∈ Set.Ioo (0 : ℝ) 1)
    (hεx : εx ∈ Set.Ioo (0 : ℝ) 1) (j : Fin N) :
    let bnd := standardCascadeBounds N S CA CB F FPer FOut XOut YPer uLo uUp εθ εx Mflow
    0 < bnd.zInLo j ∧ 0 < bnd.zOutLo j := by
  dsimp only [standardCascadeBounds]
  have hS : 1 < S := hmin.1
  set kLo := drivingParamK S CA CB uLo
  set kUp := drivingParamK S CA CB uUp
  have hkLo_pos : 0 < kLo := by
    rw [drivingParamK_pos_iff hS hCA huLo]
    exact lt_of_le_of_lt (le_max_left _ _) (hmin.2 uLo ⟨le_rfl, huLoUp⟩)
  have hkUp_pos : 0 < kUp := by
    rw [drivingParamK_pos_iff hS hCA (lt_of_lt_of_le huLo huLoUp)]
    exact lt_of_le_of_lt (le_max_left _ _) (hmin.2 uUp ⟨huLoUp, le_rfl⟩)
  have hkLoS : kLo * (S - 1) ^ 2 < S := drivingParamK_mul_sq_lt_selectivity hS hCB huLo.le
  have hkUpS : kUp * (S - 1) ^ 2 < S :=
    drivingParamK_mul_sq_lt_selectivity hS hCB (lt_of_lt_of_le huLo huLoUp).le
  have hyInLo : permeateOfRetentate S kLo XOut ∈ Set.Ioo (0 : ℝ) 1 :=
    permeateOfRetentate_mem_Ioo hS hkLo_pos.le hkLoS hXOut
  have hyInUp : permeateOfRetentate S kUp YPer ∈ Set.Ioo (0 : ℝ) 1 :=
    permeateOfRetentate_mem_Ioo hS hkUp_pos.le hkUpS hYPer
  have hxOutLo_oo : (if j.val + 1 < N then XOut else εx) ∈ Set.Ioo (0 : ℝ) 1 := by
    split_ifs <;> assumption
  have hyOutLo : permeateOfRetentate S kLo (if j.val + 1 < N then XOut else εx) ∈
      Set.Ioo (0 : ℝ) 1 :=
    permeateOfRetentate_mem_Ioo hS hkLo_pos.le hkLoS hxOutLo_oo
  have hyOutUp : (if j.val = 0 then permeateOfRetentate S kUp YPer else YPer) ∈
      Set.Ioo (0 : ℝ) 1 := by
    split_ifs <;> assumption
  exact ⟨zLowerBound_pos hS hkLo_pos hyInLo hyInUp,
    zLowerBound_pos hS hkLo_pos hyOutLo hyOutUp⟩

/-- Soundness of `standardCascadeBounds`: any active $N$-stage cascade satisfying
`IsSuperstructureBalance`, `IsSingleArcRouting`, the driving-parameter equation, the stage-cut
equations, `IsAnalyticalPermeator` on every stage, `IsStageMonotone`, and `MeetsMinSelectivity`
with $u \in [u^{\mathrm{lo}}, u^{\mathrm{up}}]$, $\theta_j \in (0, 1 - \epsilon_\theta]$,
$x_j^{\mathrm{in}} \in [X^{\mathrm{out}}, Y^{\mathrm{per}}]$, $\epsilon_x \le x_N^{\mathrm{out}}$,
and $f_j^{\mathrm{in}} \in (0, M_{\mathrm{flow}}]$ satisfies `IsBoxBounded` with respect to
`standardCascadeBounds`. -/
theorem isBoxBounded_standardCascadeBounds {N : ℕ} {hN : 2 ≤ N}
    {S CA CB F XF FPer YPer FOut XOut u k uLo uUp εθ εx Mflow : ℝ}
    {fl : CascadeFlows N} {comp : CascadeCompositions N} {rt : CascadeRouting N}
    {θ zIn zOut : Fin N → ℝ}
    (hbal : IsSuperstructureBalance hN F XF FPer YPer FOut XOut fl comp)
    (hrt : IsSingleArcRouting hN fl rt (fun _ ↦ F) (fun _ ↦ Mflow) (fun _ ↦ Mflow)
      (fun _ ↦ FPer) (fun _ ↦ FOut) Mflow)
    (hdriv : (S - 1) ^ 2 * k = (S - 1) - (S * Real.exp (-(CA * u)) - Real.exp (-(CB * u))))
    (hcut : ∀ j : Fin N, fl.fPer j = θ j * fl.fIn j)
    (hperm : ∀ j : Fin N,
      IsAnalyticalPermeator S k (comp.xIn j) (comp.xOut j) (comp.yIn j) (comp.yOut j)
        (zIn j) (zOut j) (θ j))
    (hmin : MeetsMinSelectivity S CA CB uLo uUp)
    (hmono : IsStageMonotone comp)
    (hCA : 0 < CA) (hCB : 0 ≤ CB) (huLo : 0 < uLo)
    (hu : u ∈ Set.Icc uLo uUp)
    (hFPer : 0 < FPer) (hFOut : 0 < FOut)
    (hXOut : XOut ∈ Set.Icc (0 : ℝ) 1) (hYPer : YPer ∈ Set.Icc (0 : ℝ) 1)
    (hεx : εx ∈ Set.Icc (0 : ℝ) 1) (hεθ : 0 < εθ)
    (hfIn : ∀ j : Fin N, 0 < fl.fIn j ∧ fl.fIn j ≤ Mflow)
    (hθ : ∀ j : Fin N, 0 < θ j ∧ θ j ≤ 1 - εθ)
    (hxIn_bnd : ∀ j : Fin N, comp.xIn j ∈ Set.Icc XOut YPer)
    (hxOut_last : εx ≤ comp.xOut ⟨N - 1, by omega⟩)
    (hyIn : ∀ j : Fin N, comp.yIn j ∈ Set.Ioo (0 : ℝ) 1)
    (hyOut : ∀ j : Fin N, comp.yOut j ∈ Set.Ioo (0 : ℝ) 1) :
    IsBoxBounded u k fl comp θ zIn zOut
      (standardCascadeBounds N S CA CB F FPer FOut XOut YPer uLo uUp εθ εx Mflow) := by
  have hS : 1 < S := hmin.1
  have huLoUp : uLo ≤ uUp := hu.1.trans hu.2
  set kLo := drivingParamK S CA CB uLo
  set kUp := drivingParamK S CA CB uUp
  have hk_eq : k = drivingParamK S CA CB u := by
    have hS2 : (S - 1) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hS.ne')
    rw [drivingParamK_apply, ← hdriv, mul_comm, mul_div_cancel_right₀ _ hS2]
  have hk_mem : k ∈ Set.Icc kLo kUp := by
    rw [hk_eq]
    exact drivingParamK_mem_Icc_of_meetsMinSelectivity hCA hmin hu
  have hkLo_pos : 0 < kLo := by
    rw [drivingParamK_pos_iff hS hCA huLo]
    exact lt_of_le_of_lt (le_max_left _ _) (hmin.2 uLo ⟨le_rfl, huLoUp⟩)
  have hk0 : 0 < k := lt_of_lt_of_le hkLo_pos hk_mem.1
  have hkUp0 : 0 ≤ kUp := (hkLo_pos.trans_le (hk_mem.1.trans hk_mem.2)).le
  have hkLoS : kLo * (S - 1) ^ 2 < S := drivingParamK_mul_sq_lt_selectivity hS hCB huLo.le
  have hkS : k * (S - 1) ^ 2 < S := by
    rw [hk_eq]; exact drivingParamK_mul_sq_lt_selectivity hS hCB (lt_of_lt_of_le huLo hu.1).le
  have hkUpS : kUp * (S - 1) ^ 2 < S :=
    drivingParamK_mul_sq_lt_selectivity hS hCB (lt_of_lt_of_le huLo huLoUp).le
  have hθ_oo : ∀ j : Fin N, θ j ∈ Set.Ioo (0 : ℝ) 1 := fun j ↦
    ⟨(hθ j).1, by linarith [(hθ j).2]⟩
  have hpbal : ∀ j : Fin N, IsPermeatorOverallBalance (fl.fIn j) (fl.fOut j) (fl.fPer j) (θ j)
      (comp.xIn j) (comp.xOut j) (comp.yPer j) := fun j ↦
    ⟨by rw [hcut j, mul_comm], by linarith [hbal.stage_omb j], by linarith [hbal.stage_cmb j]⟩
  have hP4 : ∀ j : Fin N, comp.yOut j ≤ comp.yPer j ∧ comp.yPer j ≤ comp.yIn j := fun j ↦
    (hperm j).yPer_mem_Icc (hpbal j) hS hk0 hkS (hyIn j) (hyOut j) (hfIn j).1 (hθ_oo j)
  have heq : ∀ j : Fin N,
      comp.xIn j ∈ Set.Icc (0 : ℝ) 1 ∧ comp.xOut j ∈ Set.Icc (0 : ℝ) 1 ∧
        comp.yIn j = permeateOfRetentate S k (comp.xIn j) ∧
        comp.yOut j = permeateOfRetentate S k (comp.xOut j) := fun j ↦
    (hperm j).permeate_eq_permeateOfRetentate hS hk0.le hkS
      ⟨(hyIn j).1.le, (hyIn j).2.le⟩ ⟨(hyOut j).1.le, (hyOut j).2.le⟩
  have hy2_le : comp.yPer ⟨1, by omega⟩ ≤ YPer :=
    (permeate_product_sandwich (hrt.perBypass_bounds ⟨0, by omega⟩ (by dsimp; omega)).1
      (hrt.perBypass_bounds ⟨1, by omega⟩ (by dsimp; omega)).1 hFPer
      hbal.perm_prod_omb hbal.perm_prod_cmb (hmono ⟨1, by omega⟩ (by dsimp; omega)).2.2).1
  have hXOut_le : XOut ≤ comp.xOut ⟨N - 2, by omega⟩ := by
    have hstep := (hmono ⟨N - 1, by omega⟩ (by dsimp; omega)).2.1
    have hidx : (⟨(⟨N - 1, by omega⟩ : Fin N).val - 1, by omega⟩ : Fin N) =
        ⟨N - 2, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hidx] at hstep
    exact (retentate_product_sandwich hrt.outBypassPrev_bounds.1 hrt.outBypassLast_bounds.1 hFOut
      hbal.ret_prod_omb hbal.ret_prod_cmb hstep).2
  have hP3lo := (permeateOfRetentate_strictMono_x hS hkLo_pos.le hkLoS).monotoneOn
  have hP3up := (permeateOfRetentate_strictMono_x hS hkUp0 hkUpS).monotoneOn
  have hyIn_mem : ∀ j : Fin N,
      comp.yIn j ∈ Set.Icc (permeateOfRetentate S kLo XOut) (permeateOfRetentate S kUp YPer) := by
    intro j
    obtain ⟨hxIn_u, -, hyIn_eq, -⟩ := heq j
    rw [hyIn_eq]
    exact ⟨(hP3lo hXOut hxIn_u (hxIn_bnd j).1).trans
        (permeateOfRetentate_mono_k hS hkLo_pos.le hk_mem.1 hkS hxIn_u),
      (permeateOfRetentate_mono_k hS hk0.le hk_mem.2 hkUpS hxIn_u).trans
        (hP3up hxIn_u hYPer (hxIn_bnd j).2)⟩
  have hxOut_lb : ∀ j : Fin N, (if j.val + 1 < N then XOut else εx) ≤ comp.xOut j := by
    intro j
    split_ifs with hlt
    · have hle : j.val ≤ (⟨N - 2, by omega⟩ : Fin N).val := by dsimp; omega
      exact hXOut_le.trans (antitone_of_step (fun i hi ↦ (hmono i hi).2.1) hle)
    · have hj_eq : j = ⟨N - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rwa [hj_eq]
  have hyOut_lb : ∀ j : Fin N,
      permeateOfRetentate S kLo (if j.val + 1 < N then XOut else εx) ≤ comp.yOut j := by
    intro j
    have hlb_u : (if j.val + 1 < N then XOut else εx) ∈ Set.Icc (0 : ℝ) 1 := by
      split_ifs <;> assumption
    obtain ⟨-, hxOut_u, -, hyOut_eq⟩ := heq j
    rw [hyOut_eq]
    exact (hP3lo hlb_u hxOut_u (hxOut_lb j)).trans
      (permeateOfRetentate_mono_k hS hkLo_pos.le hk_mem.1 hkS hxOut_u)
  have hyPer_ub : ∀ j : Fin N,
      comp.yPer j ≤ (if j.val = 0 then permeateOfRetentate S kUp YPer else YPer) := by
    intro j
    split_ifs with h0
    · exact (hP4 j).2.trans (hyIn_mem j).2
    · have hge : (⟨1, by omega⟩ : Fin N).val ≤ j.val := by dsimp; omega
      exact (antitone_of_step (fun i hi ↦ (hmono i hi).2.2) hge).trans hy2_le
  have hyOut_mem : ∀ j : Fin N,
      comp.yOut j ∈ Set.Icc
        (permeateOfRetentate S kLo (if j.val + 1 < N then XOut else εx))
        (if j.val = 0 then permeateOfRetentate S kUp YPer else YPer) := fun j ↦
    ⟨hyOut_lb j, (hP4 j).1.trans (hyPer_ub j)⟩
  refine
    { fIn_mem := fun j ↦ ⟨(hfIn j).1.le, (hfIn j).2⟩
      fOut_mem := fun j ↦ ?_
      fPer_mem := fun j ↦ ?_
      u_mem := hu
      k_mem := hk_mem
      θ_mem := fun j ↦ ⟨(hθ j).1.le, (hθ j).2⟩
      xIn_mem := hxIn_bnd
      xOut_mem := fun j ↦ ⟨hxOut_lb j, ?_⟩
      yPer_mem := fun j ↦ ⟨(hyOut_lb j).trans (hP4 j).1, hyPer_ub j⟩
      yIn_mem := hyIn_mem
      yOut_mem := hyOut_mem
      zIn_mem := fun j ↦ ?_
      zOut_mem := fun j ↦ ?_ }
  · dsimp only [standardCascadeBounds]
    have homb := hbal.stage_omb j
    have hc := hcut j
    have hθj := hθ_oo j
    have hfj := hfIn j
    have hfOut_eq : fl.fOut j = (1 - θ j) * fl.fIn j := by linarith
    rw [hfOut_eq]
    exact ⟨mul_nonneg (sub_nonneg.mpr hθj.2.le) hfj.1.le,
      by nlinarith [hθj.1, hθj.2, hfj.1, hfj.2]⟩
  · dsimp only [standardCascadeBounds]
    rw [hcut j]
    have hθj := hθ_oo j
    have hfj := hfIn j
    exact ⟨mul_nonneg hθj.1.le hfj.1.le, by nlinarith [hθj.1, hθj.2, hfj.1, hfj.2]⟩
  · dsimp only [standardCascadeBounds]
    obtain ⟨-, hxOut_u, -, hyOut_eq⟩ := heq j
    have hyOut_spec := permeateOfRetentate_spec hS hk0.le hkS hxOut_u
    have hub_u : (if j.val = 0 then permeateOfRetentate S kUp YPer else YPer) ∈
        Set.Icc (0 : ℝ) 1 := by
      split_ifs
      · exact (permeateOfRetentate_spec hS hkUp0 hkUpS hYPer).1
      · exact hYPer
    have hx_le_lo : comp.xOut j ≤ retentateOfPermeate S kLo (comp.yOut j) := by
      rw [← hyOut_spec.2, ← hyOut_eq, retentateOfPermeate_apply, retentateOfPermeate_apply,
        fluxGap_apply, fluxGap_apply]
      have hfnn : 0 ≤ fluxGapFactor S (comp.yOut j) :=
        fluxGapFactor_nonneg hS ⟨(hyOut j).1.le, (hyOut j).2.le⟩
      nlinarith [hk_mem.1]
    exact hx_le_lo.trans
      ((strictMonoOn_retentateOfPermeate hS hkLo_pos.le hkLoS).monotoneOn
        ⟨(hyOut j).1.le, (hyOut j).2.le⟩ hub_u (hyOut_mem j).2)
  · dsimp only [standardCascadeBounds]
    obtain ⟨-, -, -, hgapIn, -⟩ := (isAnalyticalPermeator_iff _ _ _ _ _ _ _ _ _).mp (hperm j)
    have hyLo0 : 0 ≤ permeateOfRetentate S kLo XOut :=
      (permeateOfRetentate_spec hS hkLo_pos.le hkLoS hXOut).1.1
    have hyUp1 : permeateOfRetentate S kUp YPer ≤ 1 :=
      (permeateOfRetentate_spec hS hkUp0 hkUpS hYPer).1.2
    rw [hgapIn]
    exact ⟨zLowerBound_le_fluxGap hS hkLo_pos.le hk_mem.1 hyLo0 hyUp1 (hyIn_mem j),
      fluxGap_le_zUpperBound hS hkUp0 hk_mem.2 hyLo0 hyUp1 (hyIn_mem j)⟩
  · dsimp only [standardCascadeBounds]
    obtain ⟨-, -, -, -, hgapOut⟩ := (isAnalyticalPermeator_iff _ _ _ _ _ _ _ _ _).mp (hperm j)
    have hlb_u : (if j.val + 1 < N then XOut else εx) ∈ Set.Icc (0 : ℝ) 1 := by
      split_ifs <;> assumption
    have hyLo0 : 0 ≤ permeateOfRetentate S kLo (if j.val + 1 < N then XOut else εx) :=
      (permeateOfRetentate_spec hS hkLo_pos.le hkLoS hlb_u).1.1
    have hyUp1 : (if j.val = 0 then permeateOfRetentate S kUp YPer else YPer) ≤ 1 := by
      split_ifs
      · exact (permeateOfRetentate_spec hS hkUp0 hkUpS hYPer).1.2
      · exact hYPer.2
    rw [hgapOut]
    exact ⟨zLowerBound_le_fluxGap hS hkLo_pos.le hk_mem.1 hyLo0 hyUp1 (hyOut_mem j),
      fluxGap_le_zUpperBound hS hkUp0 hk_mem.2 hyLo0 hyUp1 (hyOut_mem j)⟩

end StandardCascadeBounds

/-! ### 3. Joint intended-domain non-vacuity witness -/

section NonVacuityWitness

/-- Joint intended-domain non-vacuity witness on a genuine two-stage gaseous stripping cascade
($N = 2$, $S = 2$, $C_A = C_B = 1$, pressure ratio $r = 2 \in [3/2, 3]$, feed $F = 10$ at
$X^F = 1/2$, stage cuts $\theta_1 = \theta_2 = 1/2$): simultaneously inhabits
`MeetsMinSelectivity`, `IsOverallBalance`, `IsCascadeFeasible` (with `standardCascadeBounds` and
strictly positive `zLowerBound`), `IsStageMonotone`, `MeetsLinearCuts`, and
`IsBypassPermeateSplit`, while also exhibiting on a full `IsCascadeFeasible` solution the gap
between `bilinearCompressorCount = 0` and the $j = 1$ sum equal to $1$ whenever
$\omega_1^{\mathrm{recy},1} = 1$. -/
theorem twoStage_cascadeFeasible_witness :
    let uLo := Real.log (3 / 2)
    let uUp := Real.log 3
    let u := Real.log 2
    let k : ℝ := 1 / 2
    ∃ (YPer XOut εx : ℝ)
      (fl : CascadeFlows 2) (comp : CascadeCompositions 2) (rt : CascadeRouting 2)
      (θ zIn zOut : Fin 2 → ℝ),
      let bnd := standardCascadeBounds 2 2 1 1 10 (15 / 2) (5 / 2) XOut YPer
        uLo uUp (1 / 10) εx 20
      MeetsMinSelectivity 2 1 1 uLo uUp ∧
      IsOverallBalance 10 (15 / 2) (5 / 2) (1 / 2) YPer XOut ((15 / 2) * YPer / 5) ∧
      IsCascadeFeasible le_rfl 2 1 1 10 (1 / 2) (15 / 2) YPer (5 / 2) XOut
        u k fl comp rt θ zIn zOut bnd ∧
      (∀ j : Fin 2, 0 < bnd.zInLo j ∧ 0 < bnd.zOutLo j) ∧
      IsStageMonotone comp ∧
      MeetsLinearCuts le_rfl YPer XOut comp ∧
      IsBypassPermeateSplit rt.ωRecy1 rt.ωRecy2 rt.ωPerBypass ![1, 1] θ ∧
      bilinearCompressorCount rt.ωRecy1 rt.ωRecy2 = 0 ∧
      ∀ h : Fin 2 → ℝ, IsCompressorLinearized rt.ωRecy1 rt.ωRecy2 h →
        (∑ j : Fin 2, rt.ωRecy1 j) +
          (∑ j : Fin 2 with 2 ≤ j.val, rt.ωRecy2 j) -
          (∑ j : Fin 2 with 2 ≤ j.val, h ⟨j.val - 1, by omega⟩) = 1 := by
  dsimp only
  have hS : (1 : ℝ) < 2 := by norm_num
  have hk : (0 : ℝ) < 1 / 2 := by norm_num
  have hkS : (1 / 2 : ℝ) * (2 - 1) ^ 2 < 2 := by norm_num
  have huLo_pos : 0 < Real.log (3 / 2) := Real.log_pos (by norm_num)
  have huLo_le_u : Real.log (3 / 2) ≤ Real.log 2 := Real.log_le_log (by norm_num) (by norm_num)
  have hu_le_uUp : Real.log 2 ≤ Real.log 3 := Real.log_le_log (by norm_num) (by norm_num)
  have huLoUp : Real.log (3 / 2) ≤ Real.log 3 := huLo_le_u.trans hu_le_uUp
  have hmin : MeetsMinSelectivity 2 1 1 (Real.log (3 / 2)) (Real.log 3) :=
    (meetsMinSelectivity_gas huLo_pos).mpr hS
  obtain ⟨⟨xOut0, yIn0, yOut0, zIn0, zOut0⟩, ⟨hxOut0_ioc, hyIn0_oo, hyOut0_oo, hanal0⟩, -⟩ :=
    existsUnique_analyticalPermeator_exit hS hk hkS
      (show (1 / 2 : ℝ) ∈ Set.Ioo 0 1 by norm_num)
      (show (1 / 2 : ℝ) ∈ Set.Ico 0 1 by norm_num)
  have hxOut0_lt : xOut0 < 1 / 2 :=
    hanal0.xOut_lt_xIn hS hk hkS hyIn0_oo hyOut0_oo (by norm_num)
  have hxOut0_oo : xOut0 ∈ Set.Ioo (0 : ℝ) 1 := ⟨hxOut0_ioc.1, by linarith⟩
  obtain ⟨⟨xOut1, yIn1, yOut1, zIn1, zOut1⟩, ⟨hxOut1_ioc, hyIn1_oo, hyOut1_oo, hanal1⟩, -⟩ :=
    existsUnique_analyticalPermeator_exit hS hk hkS hxOut0_oo
      (show (1 / 2 : ℝ) ∈ Set.Ico 0 1 by norm_num)
  have hxOut1_lt : xOut1 < xOut0 :=
    hanal1.xOut_lt_xIn hS hk hkS hyIn1_oo hyOut1_oo (by norm_num)
  let yPer0 : ℝ := 1 - xOut0
  let yPer1 : ℝ := 2 * xOut0 - xOut1
  let YPer : ℝ := (5 * yPer0 + (5 / 2) * yPer1) / (15 / 2)
  let XOut : ℝ := xOut1
  let εx : ℝ := xOut1 / 2
  have hpbal0 : IsPermeatorOverallBalance 10 5 5 (1 / 2) (1 / 2) xOut0 yPer0 :=
    ⟨by norm_num, by norm_num, by dsimp [yPer0]; ring⟩
  have hpbal1 : IsPermeatorOverallBalance 5 (5 / 2) (5 / 2) (1 / 2) xOut0 xOut1 yPer1 :=
    ⟨by norm_num, by norm_num, by dsimp [yPer1]; ring⟩
  have hyPer0_icc : yPer0 ∈ Set.Icc yOut0 yIn0 :=
    hanal0.yPer_mem_Icc hpbal0 hS hk hkS hyIn0_oo hyOut0_oo (by norm_num) (by norm_num)
  have hyPer1_icc : yPer1 ∈ Set.Icc yOut1 yIn1 :=
    hanal1.yPer_mem_Icc hpbal1 hS hk hkS hyIn1_oo hyOut1_oo (by norm_num) (by norm_num)
  have hyIn1_eq_yOut0 : yIn1 = yOut0 := by
    have h0 := (hanal0.permeate_eq_permeateOfRetentate hS hk.le hkS
      ⟨hyIn0_oo.1.le, hyIn0_oo.2.le⟩ ⟨hyOut0_oo.1.le, hyOut0_oo.2.le⟩).2.2.2
    have h1 := (hanal1.permeate_eq_permeateOfRetentate hS hk.le hkS
      ⟨hyIn1_oo.1.le, hyIn1_oo.2.le⟩ ⟨hyOut1_oo.1.le, hyOut1_oo.2.le⟩).2.2.1
    exact h1.trans h0.symm
  have hyPer1_le_yPer0 : yPer1 ≤ yPer0 := by linarith [hyPer1_icc.2, hyPer0_icc.1]
  have hYPer_gt_half : 1 / 2 < YPer := by
    dsimp [YPer, yPer0, yPer1]
    linarith [hxOut0_lt, hxOut1_lt]
  have hYPer_lt_one : YPer < 1 := by
    have hyPer0_lt : yPer0 < 1 := lt_of_le_of_lt hyPer0_icc.2 hyIn0_oo.2
    have hyPer1_lt : yPer1 < 1 := lt_of_le_of_lt hyPer1_le_yPer0 hyPer0_lt
    dsimp [YPer]
    linarith
  have hYPer_oo : YPer ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, hYPer_lt_one⟩
  have hXOut_oo : XOut ∈ Set.Ioo (0 : ℝ) 1 := ⟨hxOut1_ioc.1, by dsimp [XOut]; linarith⟩
  have hεx_oo : εx ∈ Set.Ioo (0 : ℝ) 1 := ⟨by dsimp [εx]; linarith [hxOut1_ioc.1],
    by dsimp [εx]; linarith [hXOut_oo.2]⟩
  let fl : CascadeFlows 2 :=
    { fFeed := ![10, 0]
      fIn := ![10, 5]
      fOut := ![5, 5 / 2]
      fPer := ![5, 5 / 2]
      fOut1 := 5
      fOutBypass := ![0, 5 / 2]
      fRecy1 := ![0, 0]
      fRecy2 := ![0, 0]
      fPerBypass := ![5, 5 / 2] }
  let comp : CascadeCompositions 2 :=
    { xIn := ![1 / 2, xOut0]
      xOut := ![xOut0, xOut1]
      yPer := ![yPer0, yPer1]
      yIn := ![yIn0, yIn1]
      yOut := ![yOut0, yOut1] }
  let rt : CascadeRouting 2 :=
    { ωFeed := ![1, 0]
      ωRecy1 := ![1, 0]
      ωRecy2 := ![0, 0]
      ωPerBypass := ![1, 1]
      ωOut1 := 1
      ωOutBypassPrev := 0
      ωOutBypassLast := 1 }
  let θ : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  let zIn : Fin 2 → ℝ := ![zIn0, zIn1]
  let zOut : Fin 2 → ℝ := ![zOut0, zOut1]
  have hbal : IsSuperstructureBalance le_rfl
      10 (1 / 2) (15 / 2) YPer (5 / 2) XOut fl comp := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [fl, Fin.sum_univ_two]
    · intro j; fin_cases j <;> simp [fl]
    · intro j; fin_cases j <;> simp [fl, comp]
    · simp [fl]
    · simp [fl]
    · intro j; fin_cases j <;> simp [fl]
    · (intro j; fin_cases j <;> simp [fl]); norm_num
    · intro j; fin_cases j <;> simp [fl, comp, yPer0, yPer1] <;> ring
    · simp [fl]
    · simp [fl, comp, XOut]
    · simp [fl]; norm_num
    · simp [fl, comp, YPer]; ring
  have hrt : IsSingleArcRouting le_rfl fl rt
      (fun _ ↦ 10) (fun _ ↦ 20) (fun _ ↦ 20) (fun _ ↦ 15 / 2) (fun _ ↦ 5 / 2) 20 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro j; fin_cases j <;> simp [rt]
    · intro j hj; fin_cases j <;> simp [rt] at hj ⊢
    · intro j hj; fin_cases j <;> simp at hj
    · intro j _; fin_cases j <;> simp [rt]
    · simp [rt]
    · simp [rt]
    · simp [rt, Fin.sum_univ_two]
    · intro j; fin_cases j <;> simp [rt]
    · simp [rt]
    · simp [rt]
    · intro j; fin_cases j <;> simp [fl, rt]
    · intro j hj; fin_cases j <;> simp [fl, rt] at hj ⊢
    · intro j hj; fin_cases j <;> simp at hj
    · intro j _; fin_cases j <;> simp [fl, rt] <;> norm_num
    · simp [fl, rt]
    · simp [fl, rt]; norm_num
    · simp [fl, rt]; norm_num
  have hdriv : (2 - 1 : ℝ) ^ 2 * (1 / 2) =
      (2 - 1) - (2 * Real.exp (-(1 * Real.log 2)) - Real.exp (-(1 * Real.log 2))) := by
    rw [one_mul, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    norm_num
  have hcut : ∀ j : Fin 2, fl.fPer j = θ j * fl.fIn j := by
    intro j; fin_cases j <;> simp [fl, θ] <;> norm_num
  have hperm : ∀ j : Fin 2,
      IsAnalyticalPermeator 2 (1 / 2) (comp.xIn j) (comp.xOut j) (comp.yIn j) (comp.yOut j)
        (zIn j) (zOut j) (θ j) := by
    intro j; fin_cases j <;> [exact hanal0; exact hanal1]
  have hmono : IsStageMonotone comp := by
    intro j hj
    fin_cases j
    · simp at hj
    · simp only [Fin.mk_one, Fin.isValue, tsub_self, Fin.zero_eta]
      dsimp [comp]
      exact ⟨by linarith, hxOut1_lt.le, hyPer1_le_yPer0⟩
  have hfIn_bnd : ∀ j : Fin 2, 0 < fl.fIn j ∧ fl.fIn j ≤ 20 := by
    intro j; fin_cases j <;> simp [fl] <;> norm_num
  have hθ_bnd : ∀ j : Fin 2, 0 < θ j ∧ θ j ≤ 1 - 1 / 10 := by
    intro j; fin_cases j <;> simp [θ] <;> norm_num
  have hxIn_bnd : ∀ j : Fin 2, comp.xIn j ∈ Set.Icc XOut YPer := by
    intro j
    fin_cases j
    · simp only [Fin.zero_eta, Fin.isValue, Set.mem_Icc]
      dsimp [comp, XOut]
      exact ⟨by linarith, by linarith⟩
    · simp only [Fin.mk_one, Fin.isValue, Set.mem_Icc]
      dsimp [comp, XOut]
      exact ⟨by linarith, by linarith⟩
  have hyIn_all : ∀ j : Fin 2, comp.yIn j ∈ Set.Ioo (0 : ℝ) 1 := by
    intro j; fin_cases j <;> [exact hyIn0_oo; exact hyIn1_oo]
  have hyOut_all : ∀ j : Fin 2, comp.yOut j ∈ Set.Ioo (0 : ℝ) 1 := by
    intro j; fin_cases j <;> [exact hyOut0_oo; exact hyOut1_oo]
  have hbox := isBoxBounded_standardCascadeBounds hbal hrt hdriv hcut hperm hmin hmono
    zero_lt_one zero_le_one huLo_pos ⟨huLo_le_u, hu_le_uUp⟩ (by norm_num) (by norm_num)
    ⟨hXOut_oo.1.le, hXOut_oo.2.le⟩ ⟨hYPer_oo.1.le, hYPer_oo.2.le⟩
    ⟨hεx_oo.1.le, hεx_oo.2.le⟩ (by norm_num) hfIn_bnd hθ_bnd hxIn_bnd
    (by dsimp [comp, εx]; linarith [hxOut1_ioc.1]) hyIn_all hyOut_all
  let bnd := standardCascadeBounds 2 2 1 1 10 (15 / 2) (5 / 2) XOut YPer
    (Real.log (3 / 2)) (Real.log 3) (1 / 10) εx 20
  have hfeas : IsCascadeFeasible le_rfl 2 1 1 10 (1 / 2) (15 / 2) YPer (5 / 2) XOut
      (Real.log 2) (1 / 2) fl comp rt θ zIn zOut bnd :=
    ⟨hbal, hdriv, hcut, hperm, hrt, hbox⟩
  have hcuts : MeetsLinearCuts le_rfl YPer XOut comp :=
    hfeas.meetsLinearCuts_of_meetsMinSelectivity hmin hmono zero_lt_one zero_le_one huLo_pos
      (by norm_num) (by norm_num) (fun j ↦ (hfIn_bnd j).1)
      (fun j ↦ ⟨(hθ_bnd j).1, by linarith [(hθ_bnd j).2]⟩) hyIn_all hyOut_all
  have hoverall : IsOverallBalance 10 (15 / 2) (5 / 2) (1 / 2) YPer XOut
      ((15 / 2) * YPer / 5) :=
    ⟨by ring, by norm_num, hbal.global_compA_balance⟩
  have hbypass : IsBypassPermeateSplit rt.ωRecy1 rt.ωRecy2 rt.ωPerBypass ![1, 1] θ := by
    intro j; fin_cases j <;> simp [rt, θ] <;> norm_num
  have hbilin : bilinearCompressorCount rt.ωRecy1 rt.ωRecy2 = 0 := by
    rw [bilinearCompressorCount_apply, Finset.sum_filter, Finset.sum_filter, Finset.sum_filter,
      Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [rt]
  refine ⟨YPer, XOut, εx, fl, comp, rt, θ, zIn, zOut,
    hmin, hoverall, hfeas, fun j ↦ standardCascadeBounds_zLo_pos hmin zero_lt_one zero_le_one
      huLo_pos huLoUp hXOut_oo hYPer_oo hεx_oo j,
    hmono, hcuts, hbypass, hbilin, ?_⟩
  intro h hlin
  rw [const_comp1_index_one_eq_add (by decide : 0 < 2) rt.ωRecy1 rt.ωRecy2 h,
    linearCompressorCount_eq_bilinear hrt.ωRecy1_bin hrt.ωRecy2_bin hlin, hbilin]
  simp [rt]

end NonVacuityWitness

end Papers.arxiv_2102_05226
