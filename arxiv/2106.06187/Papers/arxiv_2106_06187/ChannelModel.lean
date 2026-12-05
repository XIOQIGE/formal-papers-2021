module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: T. Uday, Abhinav Kumar, L. Natarajan,
   "Non-orthogonal Multiple Access for Multi-cell Indoor VLC", arXiv:2106.06187 (v1),
   https://arxiv.org/abs/2106.06187. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Multi-Cell Indoor VLC System Geometry and Lambertian DC Channel Gain

This module formalizes the two-cell three-user indoor visible light communication (VLC) system
geometry and line-of-sight Lambertian direct current (DC) optical channel gain from Section II
and Fig. 1 of Uday, Kumar, and Natarajan (`arXiv:2106.06187v1`).

## Main declarations

- `Papers.arxiv_2106_06187.lambertianOrder`: Lambertian radiation pattern order
  $\zeta(\Phi_{1/2}) = -1 / \log_2(\cos \Phi_{1/2})$.
- `Papers.arxiv_2106_06187.LambertianLink`: optical link parameters between an LED transmitter
  and a photodiode receiver.
- `Papers.arxiv_2106_06187.LambertianLink.dcChannelGain`: line-of-sight DC channel gain $h_{wi}$
  with field-of-view cutoff at $\psi_{\mathrm{fov}}$.
- `Papers.arxiv_2106_06187.RoomVlcGeometry`: indoor room height $L$, receiver height $L_w$, and
  horizontal distance $r_{wi}$, with slant distance $d_{wi}$ and incidence cosine.
- `Papers.arxiv_2106_06187.TwoCellVlcChannel` and `Papers.arxiv_2106_06187.IsOrderedChannel`:
  two-cell channel gains $(h_{11}, h_{21}, h_{22}, h_{32})$ and the cell-center vs. cell-edge
  ordering $0 < h_{21} < h_{11}$ and $0 < h_{22} < h_{32}$.

## Source correspondence

- `bare_jrnl_comsoc.tex` (Section II, lines 97–107; Fig. 1; Table I; Section IV, line 363).
-/

@[expose] public section

noncomputable section

open Real

namespace Papers.arxiv_2106_06187

/-! ### Lambertian radiation order and optical DC channel gain -/

/-- Order of the Lambertian radiation pattern $\zeta = -1 / \log_2(\cos \Phi_{1/2}) =
-\log 2 / \log(\cos \Phi_{1/2})$ for an LED with half-power semi-angle $\Phi_{1/2}$. -/
def lambertianOrder (halfPowerAngle : ℝ) : ℝ :=
  -Real.log 2 / Real.log (Real.cos halfPowerAngle)

/-- Definitional unfolding of `lambertianOrder`. -/
theorem lambertianOrder_def (halfPowerAngle : ℝ) :
    lambertianOrder halfPowerAngle = -Real.log 2 / Real.log (Real.cos halfPowerAngle) := rfl

/-- Equivalent expression of `lambertianOrder` using base-2 logarithm
$\zeta = -1 / \log_2(\cos \Phi_{1/2})$. -/
theorem lambertianOrder_eq_neg_inv_logb (halfPowerAngle : ℝ) :
    lambertianOrder halfPowerAngle = -1 / Real.logb 2 (Real.cos halfPowerAngle) := by
  rw [lambertianOrder_def, Real.logb, neg_div, neg_div, one_div, inv_div]

/-- For $0 < \Phi_{1/2} < \pi / 2$, the Lambertian radiation order $\zeta(\Phi_{1/2})$ is
strictly positive. -/
theorem lambertianOrder_pos {halfPowerAngle : ℝ} (h0 : 0 < halfPowerAngle)
    (hpi : halfPowerAngle < Real.pi / 2) : 0 < lambertianOrder halfPowerAngle := by
  have hcos_pos : 0 < Real.cos halfPowerAngle := Real.cos_pos_of_mem_Ioo
    ⟨by linarith, hpi⟩
  have hcos_lt_one : Real.cos halfPowerAngle < 1 := by
    rw [← Real.cos_zero]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith) h0
  have hlog_neg : Real.log (Real.cos halfPowerAngle) < 0 :=
    Real.log_neg hcos_pos hcos_lt_one
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [lambertianOrder_def]
  exact div_pos_of_neg_of_neg (neg_lt_zero.mpr hlog2_pos) hlog_neg

/-- Half-power definition of the Lambertian order: $(\cos \Phi_{1/2})^{\zeta(\Phi_{1/2})} = 1 / 2$
for $0 < \Phi_{1/2} < \pi / 2$. -/
theorem cos_rpow_lambertianOrder {halfPowerAngle : ℝ} (h0 : 0 < halfPowerAngle)
    (hpi : halfPowerAngle < Real.pi / 2) :
    (Real.cos halfPowerAngle) ^ lambertianOrder halfPowerAngle = 1 / 2 := by
  have hcos_pos : 0 < Real.cos halfPowerAngle := Real.cos_pos_of_mem_Ioo ⟨by linarith, hpi⟩
  have hcos_lt_one : Real.cos halfPowerAngle < 1 := by
    rw [← Real.cos_zero]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith) h0
  have hlog_ne : Real.log (Real.cos halfPowerAngle) ≠ 0 :=
    (Real.log_neg hcos_pos hcos_lt_one).ne
  rw [lambertianOrder_def, Real.rpow_def_of_pos hcos_pos,
    mul_div_cancel₀ _ hlog_ne, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  norm_num

/-- Physical and geometric parameters of a line-of-sight indoor VLC link between an LED
transmitter and a photodiode receiver. -/
@[ext]
structure LambertianLink where
  /-- LED angle at half power $\Phi_{1/2}$ (radians). -/
  halfPowerAngle : ℝ
  /-- Photodiode physical detection area $A_D$. -/
  detectionArea : ℝ
  /-- Photodiode responsivity $R_p$. -/
  responsivity : ℝ
  /-- Optical filter gain $T(\psi_{wi})$. -/
  filterGain : ℝ
  /-- Optical concentrator gain $g(\psi_{wi})$. -/
  concentratorGain : ℝ
  /-- Photodiode field-of-view semi-angle $\psi_{\mathrm{fov}}$ (radians). -/
  fov : ℝ
  /-- Angle of emission $\phi_{wi}$ at the LED transmitter (radians). -/
  emissionAngle : ℝ
  /-- Angle of incidence $\psi_{wi}$ at the photodiode receiver (radians). -/
  incidenceAngle : ℝ
  /-- Euclidean distance $d_{wi}$ between transmitter and receiver. -/
  distance : ℝ

/-- Line-of-sight Lambertian DC channel gain $h_{wi}$ from Section II of the paper, equal to
$\frac{(\zeta+1) A_D R_p \cos^\zeta(\phi_{wi}) T(\psi_{wi}) g(\psi_{wi}) \cos(\psi_{wi})}
{2\pi d_{wi}^2}$
for $\psi_{wi} \in [0, \psi_{\mathrm{fov}}]$ and $0$ for $\psi_{wi} > \psi_{\mathrm{fov}}$. -/
def LambertianLink.dcChannelGain (link : LambertianLink) : ℝ :=
  if 0 ≤ link.incidenceAngle ∧ link.incidenceAngle ≤ link.fov then
    ((lambertianOrder link.halfPowerAngle + 1) * link.detectionArea * link.responsivity *
      (Real.cos link.emissionAngle) ^ lambertianOrder link.halfPowerAngle *
      link.filterGain * link.concentratorGain * Real.cos link.incidenceAngle) /
      (2 * Real.pi * link.distance ^ 2)
  else
    0

/-- Unfolding of `LambertianLink.dcChannelGain` inside the photodiode field of view. -/
theorem LambertianLink.dcChannelGain_of_mem_Icc (link : LambertianLink)
    (hpsi : 0 ≤ link.incidenceAngle ∧ link.incidenceAngle ≤ link.fov) :
    link.dcChannelGain =
      ((lambertianOrder link.halfPowerAngle + 1) * link.detectionArea * link.responsivity *
        (Real.cos link.emissionAngle) ^ lambertianOrder link.halfPowerAngle *
        link.filterGain * link.concentratorGain * Real.cos link.incidenceAngle) /
        (2 * Real.pi * link.distance ^ 2) := by
  simp [LambertianLink.dcChannelGain, hpsi]

/-- Outside the photodiode field of view ($\psi_{wi} > \psi_{\mathrm{fov}}$), the DC channel gain
vanishes. -/
@[simp]
theorem LambertianLink.dcChannelGain_of_fov_lt (link : LambertianLink)
    (hfov : link.fov < link.incidenceAngle) : link.dcChannelGain = 0 := by
  simp [LambertianLink.dcChannelGain, not_le.mpr hfov]

/-- Nonnegativity of the DC channel gain under physical nonnegativity assumptions. -/
theorem LambertianLink.dcChannelGain_nonneg (link : LambertianLink)
    (hhalf0 : 0 < link.halfPowerAngle) (hhalfpi : link.halfPowerAngle < Real.pi / 2)
    (hAD : 0 ≤ link.detectionArea) (hRp : 0 ≤ link.responsivity)
    (hT : 0 ≤ link.filterGain) (hg : 0 ≤ link.concentratorGain)
    (hphi : 0 ≤ link.emissionAngle ∧ link.emissionAngle ≤ Real.pi / 2)
    (hfovpi : link.fov ≤ Real.pi / 2) :
    0 ≤ link.dcChannelGain := by
  by_cases hpsi : 0 ≤ link.incidenceAngle ∧ link.incidenceAngle ≤ link.fov
  · rw [link.dcChannelGain_of_mem_Icc hpsi]
    have hzeta : 0 < lambertianOrder link.halfPowerAngle + 1 := by
      linarith [lambertianOrder_pos hhalf0 hhalfpi]
    have hcos_phi : 0 ≤ Real.cos link.emissionAngle :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [hphi.1], hphi.2⟩
    have hcos_psi : 0 ≤ Real.cos link.incidenceAngle :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [hpsi.1], hpsi.2.trans hfovpi⟩
    have hnum : 0 ≤ (lambertianOrder link.halfPowerAngle + 1) * link.detectionArea *
        link.responsivity * (Real.cos link.emissionAngle) ^ lambertianOrder link.halfPowerAngle *
        link.filterGain * link.concentratorGain * Real.cos link.incidenceAngle := by
      positivity
    have hden : 0 ≤ 2 * Real.pi * link.distance ^ 2 := by positivity
    exact div_nonneg hnum hden
  · simp [LambertianLink.dcChannelGain, hpsi]

/-- Strict positivity of the DC channel gain when the receiver lies inside the field of view and
all optical and geometric parameters are strictly positive. -/
theorem LambertianLink.dcChannelGain_pos (link : LambertianLink)
    (hhalf0 : 0 < link.halfPowerAngle) (hhalfpi : link.halfPowerAngle < Real.pi / 2)
    (hAD : 0 < link.detectionArea) (hRp : 0 < link.responsivity)
    (hT : 0 < link.filterGain) (hg : 0 < link.concentratorGain)
    (hphi : 0 ≤ link.emissionAngle ∧ link.emissionAngle < Real.pi / 2)
    (hpsi : 0 ≤ link.incidenceAngle ∧ link.incidenceAngle ≤ link.fov)
    (hfovpi : link.fov < Real.pi / 2) (hd : 0 < link.distance) :
    0 < link.dcChannelGain := by
  rw [link.dcChannelGain_of_mem_Icc hpsi]
  have hzeta : 0 < lambertianOrder link.halfPowerAngle + 1 := by
    linarith [lambertianOrder_pos hhalf0 hhalfpi]
  have hcos_phi : 0 < Real.cos link.emissionAngle :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hphi.1], hphi.2⟩
  have hcos_psi : 0 < Real.cos link.incidenceAngle :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hpsi.1], lt_of_le_of_lt hpsi.2 hfovpi⟩
  have hnum : 0 < (lambertianOrder link.halfPowerAngle + 1) * link.detectionArea *
      link.responsivity * (Real.cos link.emissionAngle) ^ lambertianOrder link.halfPowerAngle *
      link.filterGain * link.concentratorGain * Real.cos link.incidenceAngle := by
    positivity
  have hden : 0 < 2 * Real.pi * link.distance ^ 2 := by positivity
  exact div_pos hnum hden

/-! ### Room geometry from Fig. 1(b) and horizontal distance monotonicity -/

/-- Indoor room geometry for a ceiling-mounted LED transmitter at height $L$ and a user photodiode
at height $L_w$ with top-view horizontal separation $r_{wi}$ (Fig. 1(b)). -/
@[ext]
structure RoomVlcGeometry where
  /-- Height of the room $L$. -/
  roomHeight : ℝ
  /-- Height of the user's photodiode with respect to the floor $L_w$. -/
  pdHeight : ℝ
  /-- Top-view horizontal distance $r_{wi}$ between the transmitter and photodiode. -/
  horizontalDistance : ℝ

/-- Euclidean slant distance $d_{wi} = \sqrt{r_{wi}^2 + (L - L_w)^2}$ from Fig. 1(b). -/
def RoomVlcGeometry.slantDistance (g : RoomVlcGeometry) : ℝ :=
  Real.sqrt (g.horizontalDistance ^ 2 + (g.roomHeight - g.pdHeight) ^ 2)

/-- Definitional unfolding of `RoomVlcGeometry.slantDistance`. -/
theorem RoomVlcGeometry.slantDistance_def (g : RoomVlcGeometry) :
    g.slantDistance = Real.sqrt (g.horizontalDistance ^ 2 + (g.roomHeight - g.pdHeight) ^ 2) := rfl

/-- Cosine of the vertical emission/incidence angle $\cos \phi_{wi} = \cos \psi_{wi} =
(L - L_w) / d_{wi}$ in the vertically aligned ceiling-to-floor geometry of Fig. 1(b). -/
def RoomVlcGeometry.cosVerticalAngle (g : RoomVlcGeometry) : ℝ :=
  (g.roomHeight - g.pdHeight) / g.slantDistance

/-- Definitional unfolding of `RoomVlcGeometry.cosVerticalAngle`. -/
theorem RoomVlcGeometry.cosVerticalAngle_def (g : RoomVlcGeometry) :
    g.cosVerticalAngle = (g.roomHeight - g.pdHeight) / g.slantDistance := rfl

/-- The slant distance $d_{wi}$ is strictly positive whenever $L_w < L$. -/
theorem RoomVlcGeometry.slantDistance_pos (g : RoomVlcGeometry)
    (hL : g.pdHeight < g.roomHeight) : 0 < g.slantDistance := by
  rw [g.slantDistance_def]
  exact Real.sqrt_pos.mpr (by positivity)

/-- Larger horizontal distance at fixed room and receiver heights strictly increases the slant
distance $d_{wi}$. -/
theorem RoomVlcGeometry.slantDistance_lt_of_horizontalDistance_lt
    {g₁ g₂ : RoomVlcGeometry} (hL : g₁.roomHeight = g₂.roomHeight)
    (hLw : g₁.pdHeight = g₂.pdHeight) (hr0 : 0 ≤ g₁.horizontalDistance)
    (hr : g₁.horizontalDistance < g₂.horizontalDistance) :
    g₁.slantDistance < g₂.slantDistance := by
  rw [g₁.slantDistance_def, g₂.slantDistance_def, hL, hLw]
  apply Real.sqrt_lt_sqrt (by positivity)
  nlinarith

/-- For vertically aligned LEDs and photodiodes within the field of view, the DC channel gain
expressed directly in terms of $r_{wi}$ and $L - L_w$ is
$\frac{(\zeta+1) A_D R_p (L - L_w)^{\zeta + 1} T g}{2\pi d_{wi}^{\zeta + 3}}$. -/
def RoomVlcGeometry.alignedDcChannelGain (g : RoomVlcGeometry)
    (halfPowerAngle detectionArea responsivity filterGain concentratorGain : ℝ) : ℝ :=
  ((lambertianOrder halfPowerAngle + 1) * detectionArea * responsivity *
    (g.roomHeight - g.pdHeight) ^ (lambertianOrder halfPowerAngle + 1) *
    filterGain * concentratorGain) /
    (2 * Real.pi * g.slantDistance ^ (lambertianOrder halfPowerAngle + 3))

/-- Equivalence of `RoomVlcGeometry.alignedDcChannelGain` with `LambertianLink.dcChannelGain`
when $\phi_{wi} = \psi_{wi} \in [0, \psi_{\mathrm{fov}}]$ and
$\cos \phi_{wi} = \cos \psi_{wi} = (L - L_w) / d_{wi}$. -/
theorem RoomVlcGeometry.alignedDcChannelGain_eq_dcChannelGain (g : RoomVlcGeometry)
    (link : LambertianLink) (hL : g.pdHeight < g.roomHeight)
    (hpsi : 0 ≤ link.incidenceAngle ∧ link.incidenceAngle ≤ link.fov)
    (hd : link.distance = g.slantDistance)
    (hcosphi : Real.cos link.emissionAngle = g.cosVerticalAngle)
    (hcospsi : Real.cos link.incidenceAngle = g.cosVerticalAngle) :
    link.dcChannelGain =
      g.alignedDcChannelGain link.halfPowerAngle link.detectionArea link.responsivity
        link.filterGain link.concentratorGain := by
  rw [link.dcChannelGain_of_mem_Icc hpsi, RoomVlcGeometry.alignedDcChannelGain,
    hcosphi, hcospsi, RoomVlcGeometry.cosVerticalAngle_def, hd]
  set ζ := lambertianOrder link.halfPowerAngle
  set ΔL := g.roomHeight - g.pdHeight
  set d := g.slantDistance
  have hΔL : 0 < ΔL := sub_pos.mpr hL
  have hds : 0 < d := g.slantDistance_pos hL
  rw [Real.div_rpow hΔL.le hds.le]
  have h1 : ΔL ^ (ζ + 1) = ΔL ^ ζ * ΔL := Real.rpow_add_one hΔL.ne' ζ
  have h2 : d ^ (ζ + 3) = d ^ ζ * d * d ^ 2 := by
    calc d ^ (ζ + 3) = d ^ ((ζ + 1) + 2) := by ring_nf
      _ = d ^ (ζ + 1) * d ^ 2 := by
        rw [Real.rpow_add hds, Real.rpow_two]
      _ = d ^ ζ * d * d ^ 2 := by rw [Real.rpow_add_one hds.ne' ζ]
  rw [h1, h2]
  field_simp [hds.ne', Real.pi_ne_zero]

/-- At equal photodiode height ($L_1 = L_2 < L$), the cell-center user closer to the transmitter
($r_{11} < r_{21}$) experiences a strictly larger DC channel gain ($h_{11} > h_{21}$). -/
theorem RoomVlcGeometry.alignedDcChannelGain_strictAnti_horizontal
    {g₁ g₂ : RoomVlcGeometry} (hL_eq : g₁.roomHeight = g₂.roomHeight)
    (hLw_eq : g₁.pdHeight = g₂.pdHeight) (hL : g₁.pdHeight < g₁.roomHeight)
    (hr0 : 0 ≤ g₁.horizontalDistance) (hr : g₁.horizontalDistance < g₂.horizontalDistance)
    {halfPowerAngle detectionArea responsivity filterGain concentratorGain : ℝ}
    (hhalf0 : 0 < halfPowerAngle) (hhalfpi : halfPowerAngle < Real.pi / 2)
    (hAD : 0 < detectionArea) (hRp : 0 < responsivity)
    (hT : 0 < filterGain) (hg : 0 < concentratorGain) :
    g₂.alignedDcChannelGain halfPowerAngle detectionArea responsivity filterGain
        concentratorGain <
      g₁.alignedDcChannelGain halfPowerAngle detectionArea responsivity filterGain
        concentratorGain := by
  unfold RoomVlcGeometry.alignedDcChannelGain
  rw [hL_eq, hLw_eq]
  have hL₂ : g₂.pdHeight < g₂.roomHeight := by rwa [← hL_eq, ← hLw_eq]
  have hzeta_pos : 0 < lambertianOrder halfPowerAngle := lambertianOrder_pos hhalf0 hhalfpi
  have hnum_pos : 0 < (lambertianOrder halfPowerAngle + 1) * detectionArea * responsivity *
      (g₂.roomHeight - g₂.pdHeight) ^ (lambertianOrder halfPowerAngle + 1) *
      filterGain * concentratorGain := by
    have hΔ : 0 < g₂.roomHeight - g₂.pdHeight := sub_pos.mpr hL₂
    positivity
  have hd₁ : 0 < g₁.slantDistance := g₁.slantDistance_pos hL
  have hdlt : g₁.slantDistance < g₂.slantDistance :=
    RoomVlcGeometry.slantDistance_lt_of_horizontalDistance_lt hL_eq hLw_eq hr0 hr
  have hexp : 0 < lambertianOrder halfPowerAngle + 3 := by linarith
  have hden_lt : 2 * Real.pi * g₁.slantDistance ^ (lambertianOrder halfPowerAngle + 3) <
      2 * Real.pi * g₂.slantDistance ^ (lambertianOrder halfPowerAngle + 3) := by
    gcongr
  have hden₁_pos : 0 < 2 * Real.pi * g₁.slantDistance ^ (lambertianOrder halfPowerAngle + 3) := by
    positivity
  exact div_lt_div_of_pos_left hnum_pos hden₁_pos hden_lt

/-! ### Two-cell three-user VLC channel gains -/

/-- DC channel gains $(h_{11}, h_{21}, h_{22}, h_{32})$ for the two-cell three-user indoor VLC
network of Section II, where $U_1$ is in Cell 1, $U_3$ is in Cell 2, and $U_2$ is the cell-edge
user jointly served by Cell 1 and Cell 2. -/
@[ext]
structure TwoCellVlcChannel where
  /-- DC channel gain $h_{11}$ from Tx1 to $U_1$. -/
  h11 : ℝ
  /-- DC channel gain $h_{21}$ from Tx1 to $U_2$. -/
  h21 : ℝ
  /-- DC channel gain $h_{22}$ from Tx2 to $U_2$. -/
  h22 : ℝ
  /-- DC channel gain $h_{32}$ from Tx2 to $U_3$. -/
  h32 : ℝ

/-- Standing channel gain ordering from Section III.1 ($h_{11} > h_{21} > 0$ in Cell 1 and
$h_{32} > h_{22} > 0$ in Cell 2). -/
def IsOrderedChannel (ch : TwoCellVlcChannel) : Prop :=
  0 < ch.h21 ∧ ch.h21 < ch.h11 ∧ 0 < ch.h22 ∧ ch.h22 < ch.h32

/-- Unfolding of `IsOrderedChannel`. -/
theorem isOrderedChannel_def (ch : TwoCellVlcChannel) :
    IsOrderedChannel ch ↔ 0 < ch.h21 ∧ ch.h21 < ch.h11 ∧ 0 < ch.h22 ∧ ch.h22 < ch.h32 := Iff.rfl

/-- Concrete two-cell channel gains computed in Section IV from the Table I simulation
parameters: $h_{11} = 2.5892 \times 10^{-6}$, $h_{21} = 7.8573 \times 10^{-7}$,
$h_{22} = 6.8573 \times 10^{-7}$, and $h_{32} = 3.5892 \times 10^{-6}$. -/
def table1Channel : TwoCellVlcChannel where
  h11 := 2.5892e-6
  h21 := 7.8573e-7
  h22 := 6.8573e-7
  h32 := 3.5892e-6

/-- The Table I simulation channel gains satisfy `IsOrderedChannel`. -/
theorem table1Channel_isOrdered : IsOrderedChannel table1Channel := by
  rw [isOrderedChannel_def]
  dsimp [table1Channel]
  norm_num

end Papers.arxiv_2106_06187

end
