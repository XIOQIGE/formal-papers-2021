module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mojtaba Ghermezcheshmeh, Vahid Jamali,
   Haris Gacanin, Nikola Zlatanov, "Parametric Channel Estimation for LoS Dominated Holographic
   Massive MIMO Systems", arXiv:2112.02874 (v2), https://arxiv.org/abs/2112.02874. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_02874.FarField

/-!
# Near-Field Tile Partition and Superposition Channel Model

Formalizes Section 3.2 (Equations (23)–(28), Remark 1) of arXiv:2112.02874v2.

## Main declarations

* `Papers.«arxiv-2112.02874».TileGrid`: partition of an odd-sized BS aperture into
  `(2 q_x + 1) × (2 q_y + 1)` tiles, each of `(2 p_x + 1) × (2 p_y + 1)` elements, instantiated on
  a concrete multi-tile configuration `sampleTileGrid`.
* `Papers.«arxiv-2112.02874».arrayChannel_eq_sum_tiles`,
  `Papers.«arxiv-2112.02874».elementDist_tile_decompose`: exact decomposition of `arrayChannel`
  and element distances over `(n_x, n_y)` and `(m_x, m_y)`.
* `Papers.«arxiv-2112.02874».tile_fraunhofer_condition_iff`: tile far-field condition
  `d₀ ≥ 2 D_T^2 / λ` (Equations (24)–(25)).
* `Papers.«arxiv-2112.02874».tileLinearPhase`, `Papers.«arxiv-2112.02874».tileLinearPhaseLiteral`,
  `Papers.«arxiv-2112.02874».tileLinearPhaseLiteral_mismatch`: spacing-consistent vs. literal
  Equation (26) phase shifts and mismatch counterexample.
* `Papers.«arxiv-2112.02874».tileSincChannel`, `Papers.«arxiv-2112.02874».nearFieldSincChannel`,
  `Papers.«arxiv-2112.02874».norm_nearFieldSincChannel_le_coherent`, and
  `Papers.«arxiv-2112.02874».norm_nearFieldSincChannel_eq_coherent_iff`: tile-superposition
  channel `G^{(nf)}` and necessary/sufficient coherent phase alignment optimality (`main.tex:514`).

## Source correspondence

* `main.tex:461-485` (Eq. (23)–(25)): `TileGrid`, `tileCenterPos`, `tile_fraunhofer_condition_iff`
* `main.tex:492-516` (Eq. (26)–(28)): `tileLinearPhase`, `tileLinearPhaseLiteral`,
  `tileSincChannel`, `nearFieldSincChannel`, `norm_nearFieldSincChannel_le_coherent`,
  `norm_nearFieldSincChannel_eq_coherent_iff`

## Formalization notes

Equation (26) (`main.tex:494`) omits the element spacing factor `d_r` inside the linear phase
expression `k_0 (m_x β_1 + m_y β_2) + β_0`, which is required to obtain Equation (27)
(`sinc(k_0 L_x^{(T)} (α_1 - β_1) / 2)`). Both the spacing-consistent definition `tileLinearPhase`
and the `d_r`-omitted discrepancy (`tileLinearPhaseLiteral_mismatch`) are formalized.
-/

public section

namespace Papers.arxiv_2112_02874

open scoped NNReal

/-- Partition of a rectangular LISBT surface into `(2 q_x + 1) × (2 q_y + 1)` tiles, each
containing `(2 p_x + 1) × (2 p_y + 1)` phase-shifting elements at spacing `dr > 0` and carrier
wavelength `lam > 0`. -/
@[ext]
structure TileGrid where
  /-- Half the number of off-center tiles along the `x`-axis (`N_x = 2 q_x + 1`). -/
  qx : ℕ
  /-- Half the number of off-center tiles along the `y`-axis (`N_y = 2 q_y + 1`). -/
  qy : ℕ
  /-- Half the number of off-center elements per tile along `x` (`M_x^{(T)} = 2 p_x + 1`). -/
  px : ℕ
  /-- Half the number of off-center elements per tile along `y` (`M_y^{(T)} = 2 p_y + 1`). -/
  py : ℕ
  /-- Spacing `d_r > 0` between neighboring phase-shifting elements. -/
  dr : ℝ
  /-- Carrier wavelength `λ > 0`. -/
  lam : ℝ
  /-- Positivity of element spacing. -/
  hdr : 0 < dr
  /-- Positivity of carrier wavelength. -/
  hlam : 0 < lam

namespace TileGrid

/-- Number of tiles `N_x = 2 q_x + 1` along the `x`-axis. -/
def nx (t : TileGrid) : ℕ := 2 * t.qx + 1

/-- Number of tiles `N_y = 2 q_y + 1` along the `y`-axis. -/
def ny (t : TileGrid) : ℕ := 2 * t.qy + 1

/-- Number of elements `M_x^{(T)} = 2 p_x + 1` per tile along the `x`-axis. -/
def mxT (t : TileGrid) : ℕ := 2 * t.px + 1

/-- Number of elements `M_y^{(T)} = 2 p_y + 1` per tile along the `y`-axis. -/
def myT (t : TileGrid) : ℕ := 2 * t.py + 1

/-- Tile width `L_x^{(T)} = M_x^{(T)} d_r`. -/
def lxT (t : TileGrid) : ℝ := (t.mxT : ℝ) * t.dr

/-- Tile length `L_y^{(T)} = M_y^{(T)} d_r`. -/
def lyT (t : TileGrid) : ℝ := (t.myT : ℝ) * t.dr

/-- Squared diagonal `D_T^2 = (L_x^{(T)})^2 + (L_y^{(T)})^2` of a single tile. -/
def tileDiagSq (t : TileGrid) : ℝ := t.lxT ^ 2 + t.lyT ^ 2

/-- Tile diagonal `D_T = √(tileDiagSq)`. -/
noncomputable def tileDiag (t : TileGrid) : ℝ := √t.tileDiagSq

/-- Full LISBT array formed by the `N_x × N_y` tiles. -/
def toLisbtArray (t : TileGrid) : LisbtArray where
  hx := 2 * t.qx * t.px + t.qx + t.px
  hy := 2 * t.qy * t.py + t.qy + t.py
  dr := t.dr
  lam := t.lam
  hdr := t.hdr
  hlam := t.hlam

/-- Single-tile LISBT array centered at the tile origin. -/
def tileArray (t : TileGrid) : LisbtArray where
  hx := t.px
  hy := t.py
  dr := t.dr
  lam := t.lam
  hdr := t.hdr
  hlam := t.hlam

/-- Tile index set `[-qx, qx]` along `x`. -/
def txIndices (t : TileGrid) : Finset ℤ := Finset.Icc (-(t.qx : ℤ)) t.qx

/-- Tile index set `[-qy, qy]` along `y`. -/
def tyIndices (t : TileGrid) : Finset ℤ := Finset.Icc (-(t.qy : ℤ)) t.qy

theorem nx_def (t : TileGrid) : t.nx = 2 * t.qx + 1 := by rfl
theorem ny_def (t : TileGrid) : t.ny = 2 * t.qy + 1 := by rfl
theorem mxT_def (t : TileGrid) : t.mxT = 2 * t.px + 1 := by rfl
theorem myT_def (t : TileGrid) : t.myT = 2 * t.py + 1 := by rfl
theorem lxT_def (t : TileGrid) : t.lxT = (t.mxT : ℝ) * t.dr := by rfl
theorem lyT_def (t : TileGrid) : t.lyT = (t.myT : ℝ) * t.dr := by rfl
theorem tileDiagSq_def (t : TileGrid) : t.tileDiagSq = t.lxT ^ 2 + t.lyT ^ 2 := by rfl
theorem tileDiag_def (t : TileGrid) : t.tileDiag = √t.tileDiagSq := by rfl
theorem toLisbtArray_hx (t : TileGrid) :
    t.toLisbtArray.hx = 2 * t.qx * t.px + t.qx + t.px := by rfl
theorem toLisbtArray_hy (t : TileGrid) :
    t.toLisbtArray.hy = 2 * t.qy * t.py + t.qy + t.py := by rfl
theorem toLisbtArray_dr (t : TileGrid) : t.toLisbtArray.dr = t.dr := by rfl
theorem toLisbtArray_lam (t : TileGrid) : t.toLisbtArray.lam = t.lam := by rfl
theorem tileArray_hx (t : TileGrid) : t.tileArray.hx = t.px := by rfl
theorem tileArray_hy (t : TileGrid) : t.tileArray.hy = t.py := by rfl
theorem tileArray_dr (t : TileGrid) : t.tileArray.dr = t.dr := by rfl
theorem tileArray_lam (t : TileGrid) : t.tileArray.lam = t.lam := by rfl
theorem txIndices_def (t : TileGrid) : t.txIndices = Finset.Icc (-(t.qx : ℤ)) t.qx := by rfl
theorem tyIndices_def (t : TileGrid) : t.tyIndices = Finset.Icc (-(t.qy : ℤ)) t.qy := by rfl

lemma nx_pos (t : TileGrid) : 0 < t.nx := by rw [nx_def]; omega
lemma ny_pos (t : TileGrid) : 0 < t.ny := by rw [ny_def]; omega
lemma mxT_pos (t : TileGrid) : 0 < t.mxT := by rw [mxT_def]; omega
lemma myT_pos (t : TileGrid) : 0 < t.myT := by rw [myT_def]; omega

lemma lxT_pos (t : TileGrid) : 0 < t.lxT :=
  mul_pos (Nat.cast_pos.mpr t.mxT_pos) t.hdr

lemma lyT_pos (t : TileGrid) : 0 < t.lyT :=
  mul_pos (Nat.cast_pos.mpr t.myT_pos) t.hdr

lemma toLisbtArray_mx (t : TileGrid) : t.toLisbtArray.mx = t.nx * t.mxT := by
  rw [LisbtArray.mx_def, toLisbtArray_hx, nx_def, mxT_def]
  ring

lemma toLisbtArray_my (t : TileGrid) : t.toLisbtArray.my = t.ny * t.myT := by
  rw [LisbtArray.my_def, toLisbtArray_hy, ny_def, myT_def]
  ring

lemma tileArray_lx (t : TileGrid) : t.tileArray.lx = t.lxT := by
  rw [LisbtArray.lx_def, LisbtArray.mx_def, tileArray_hx, tileArray_dr, lxT_def, mxT_def]

lemma tileArray_ly (t : TileGrid) : t.tileArray.ly = t.lyT := by
  rw [LisbtArray.ly_def, LisbtArray.my_def, tileArray_hy, tileArray_dr, lyT_def, myT_def]

/-- Section 4.2 (`main.tex:469`): tile width `L_x^{(T)} = L_x / N_x`. -/
lemma lxT_eq_div (t : TileGrid) : t.lxT = t.toLisbtArray.lx / t.nx := by
  rw [LisbtArray.lx_def, toLisbtArray_mx, toLisbtArray_dr, lxT_def]
  push_cast
  have hnx : (t.nx : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr t.nx_pos.ne'
  field_simp [hnx]

/-- Section 4.2 (`main.tex:469`): tile length `L_y^{(T)} = L_y / N_y`. -/
lemma lyT_eq_div (t : TileGrid) : t.lyT = t.toLisbtArray.ly / t.ny := by
  rw [LisbtArray.ly_def, toLisbtArray_my, toLisbtArray_dr, lyT_def]
  push_cast
  have hny : (t.ny : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr t.ny_pos.ne'
  field_simp [hny]

/-- Section 4.2 (`main.tex:470`): horizontal element count per tile `M_x^{(T)} = L_x^{(T)} / d_r`.
-/
lemma mxT_eq_div (t : TileGrid) : (t.mxT : ℝ) = t.lxT / t.dr := by
  rw [lxT_def]
  have hdr : t.dr ≠ 0 := t.hdr.ne'
  field_simp [hdr]

/-- Section 4.2 (`main.tex:470`): vertical element count per tile `M_y^{(T)} = L_y^{(T)} / d_r`.
-/
lemma myT_eq_div (t : TileGrid) : (t.myT : ℝ) = t.lyT / t.dr := by
  rw [lyT_def]
  have hdr : t.dr ≠ 0 := t.hdr.ne'
  field_simp [hdr]

lemma tileDiagSq_pos (t : TileGrid) : 0 < t.tileDiagSq :=
  add_pos (sq_pos_of_pos t.lxT_pos) (sq_pos_of_pos t.lyT_pos)

lemma tileDiag_pos (t : TileGrid) : 0 < t.tileDiag :=
  Real.sqrt_pos.mpr t.tileDiagSq_pos

lemma tileArray_diagSq (t : TileGrid) : t.tileArray.diagSq = t.tileDiagSq := by
  rw [LisbtArray.diagSq_def, tileArray_lx, tileArray_ly, tileDiagSq_def]

lemma tileArray_diag (t : TileGrid) : t.tileArray.diag = t.tileDiag := by
  rw [LisbtArray.diag_def, tileArray_diagSq, tileDiag_def]

lemma tileArray_k0 (t : TileGrid) : t.tileArray.k0 = t.toLisbtArray.k0 := by
  rw [LisbtArray.k0_def, LisbtArray.k0_def, tileArray_lam, toLisbtArray_lam]

/-- Squared tile diagonal written in terms of array dimensions and tile counts (Equation (25)). -/
lemma tileDiagSq_eq_div (t : TileGrid) :
    t.tileDiagSq = (t.toLisbtArray.lx / t.nx) ^ 2 + (t.toLisbtArray.ly / t.ny) ^ 2 := by
  rw [tileDiagSq_def, lxT_eq_div, lyT_eq_div]

end TileGrid

/-- Non-degenerate `3 × 3` tile partition (`N_x = N_y = 3`) of `85 × 85` elements per tile
(`255 × 255` total elements) at `λ = 0.01 m`, `d_r = λ / 4`. -/
noncomputable def sampleTileGrid : TileGrid where
  qx := 1
  qy := 1
  px := 42
  py := 42
  dr := 0.01 / 4
  lam := 0.01
  hdr := by norm_num
  hlam := by norm_num

/-- 3D center position `(n_x L_x^{(T)}, n_y L_y^{(T)}, 0)` of the `(n_x, n_y)`-th tile. -/
noncomputable def tileCenterPos (t : TileGrid) (nx ny : ℤ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[(nx : ℝ) * t.lxT, (ny : ℝ) * t.lyT, 0]

theorem tileCenterPos_def (t : TileGrid) (nx ny : ℤ) :
    tileCenterPos t nx ny = !₂[(nx : ℝ) * t.lxT, (ny : ℝ) * t.lyT, 0] := by rfl

@[simp]
lemma tileCenterPos_apply (t : TileGrid) (nx ny : ℤ) (i : Fin 3) :
    tileCenterPos t nx ny i = ![(nx : ℝ) * t.lxT, (ny : ℝ) * t.lyT, 0] i := by
  rw [tileCenterPos_def]

/-- Decomposes the position of the `(m_x, m_y)`-th element inside the `(n_x, n_y)`-th tile
into tile center plus local offset. -/
theorem elementPos_tile_decompose (t : TileGrid) (nx ny mx my : ℤ) :
    elementPos t.toLisbtArray (nx * (t.mxT : ℤ) + mx) (ny * (t.myT : ℤ) + my) =
      tileCenterPos t nx ny + elementPos t.tileArray mx my := by
  ext i
  fin_cases i <;>
    simp [elementPos_apply, tileCenterPos_apply, TileGrid.toLisbtArray_dr,
      TileGrid.tileArray_dr, TileGrid.lxT_def, TileGrid.lyT_def] <;> ring

/-- Euclidean distance from the user to an element inside tile `(n_x, n_y)` equals the distance
from the tile-centered user offset to the local tile element position. -/
theorem elementDist_tile_decompose (t : TileGrid) (d0 theta phi : ℝ) (nx ny mx my : ℤ) :
    elementDist t.toLisbtArray d0 theta phi (nx * (t.mxT : ℤ) + mx) (ny * (t.myT : ℤ) + my) =
      dist (userPos d0 theta phi - tileCenterPos t nx ny) (elementPos t.tileArray mx my) := by
  rw [elementDist_def, elementPos_tile_decompose, dist_eq_norm, dist_eq_norm, sub_add_eq_sub_sub]

private lemma sum_Icc_tile_decompose (q p : ℕ) (f : ℤ → ℂ) :
    ∑ m ∈ Finset.Icc (-(2 * q * p + q + p : ℕ) : ℤ) (2 * q * p + q + p : ℕ), f m =
      ∑ n ∈ Finset.Icc (-(q : ℤ)) q,
        ∑ l ∈ Finset.Icc (-(p : ℤ)) p, f (n * ((2 * p + 1 : ℕ) : ℤ) + l) := by
  rw [← Finset.sum_product']
  refine Finset.sum_bij (fun m _ ↦ (
    if 0 ≤ m + (p : ℤ) then (m + (p : ℤ)) / ((2 * p + 1 : ℕ) : ℤ)
    else -((-m + (p : ℤ)) / ((2 * p + 1 : ℕ) : ℤ)),
    m - (if 0 ≤ m + (p : ℤ) then (m + (p : ℤ)) / ((2 * p + 1 : ℕ) : ℤ)
      else -((-m + (p : ℤ)) / ((2 * p + 1 : ℕ) : ℤ))) * ((2 * p + 1 : ℕ) : ℤ))) ?_ ?_ ?_ ?_
  · intro m hm
    rw [Finset.mem_Icc] at hm
    rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
    have hM : (0 : ℤ) < ((2 * p + 1 : ℕ) : ℤ) := by omega
    have hqM : (q : ℤ) * ((2 * p + 1 : ℕ) : ℤ) = ((2 * q * p + q : ℕ) : ℤ) := by
      push_cast; ring
    by_cases hnonneg : 0 ≤ m + (p : ℤ)
    · simp only [hnonneg, ↓reduceIte]
      have hdiv : (m + (p : ℤ)) / ((2 * p + 1 : ℕ) : ℤ) ≤ (q : ℤ) := by
        rw [Int.ediv_le_iff_le_mul hM]
        omega
      have hdiv0 : 0 ≤ (m + (p : ℤ)) / ((2 * p + 1 : ℕ) : ℤ) := Int.ediv_nonneg hnonneg hM.le
      have hrem : (m + (p : ℤ)) % ((2 * p + 1 : ℕ) : ℤ) < ((2 * p + 1 : ℕ) : ℤ) :=
        Int.emod_lt_of_pos _ hM
      have hrem0 : 0 ≤ (m + (p : ℤ)) % ((2 * p + 1 : ℕ) : ℤ) := Int.emod_nonneg _ hM.ne'
      have hed : ((m + (p : ℤ)) / ((2 * p + 1 : ℕ) : ℤ)) * ((2 * p + 1 : ℕ) : ℤ) +
          (m + (p : ℤ)) % ((2 * p + 1 : ℕ) : ℤ) = m + (p : ℤ) := by
        rw [mul_comm]
        exact Int.mul_ediv_add_emod _ _
      constructor <;> constructor <;> omega
    · simp only [hnonneg, ↓reduceIte]
      have hpos : 0 ≤ -m + (p : ℤ) := by omega
      have hdiv : (-m + (p : ℤ)) / ((2 * p + 1 : ℕ) : ℤ) ≤ (q : ℤ) := by
        rw [Int.ediv_le_iff_le_mul hM]
        omega
      have hdiv0 : 0 ≤ (-m + (p : ℤ)) / ((2 * p + 1 : ℕ) : ℤ) := Int.ediv_nonneg hpos hM.le
      have hrem : (-m + (p : ℤ)) % ((2 * p + 1 : ℕ) : ℤ) < ((2 * p + 1 : ℕ) : ℤ) :=
        Int.emod_lt_of_pos _ hM
      have hrem0 : 0 ≤ (-m + (p : ℤ)) % ((2 * p + 1 : ℕ) : ℤ) := Int.emod_nonneg _ hM.ne'
      have hed : ((-m + (p : ℤ)) / ((2 * p + 1 : ℕ) : ℤ)) * ((2 * p + 1 : ℕ) : ℤ) +
          (-m + (p : ℤ)) % ((2 * p + 1 : ℕ) : ℤ) = -m + (p : ℤ) := by
        rw [mul_comm]
        exact Int.mul_ediv_add_emod _ _
      have hneg' : -((-m + (p : ℤ)) / ((2 * p + 1 : ℕ) : ℤ)) * ((2 * p + 1 : ℕ) : ℤ) =
          -(((-m + (p : ℤ)) / ((2 * p + 1 : ℕ) : ℤ)) * ((2 * p + 1 : ℕ) : ℤ)) := by ring
      constructor <;> constructor <;> omega
  · intro m₁ _ m₂ _ heq
    have h1 := congrArg Prod.fst heq
    have h2 := congrArg Prod.snd heq
    dsimp only at h1 h2
    rw [h1] at h2
    omega
  · intro ⟨n, l⟩ hnl
    rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hnl
    refine ⟨n * ((2 * p + 1 : ℕ) : ℤ) + l, ?_, ?_⟩
    · rw [Finset.mem_Icc]
      have hM0 : (0 : ℤ) ≤ ((2 * p + 1 : ℕ) : ℤ) := by omega
      have hlo : (-(q : ℤ)) * ((2 * p + 1 : ℕ) : ℤ) ≤ n * ((2 * p + 1 : ℕ) : ℤ) :=
        mul_le_mul_of_nonneg_right hnl.1.1 hM0
      have hhi : n * ((2 * p + 1 : ℕ) : ℤ) ≤ (q : ℤ) * ((2 * p + 1 : ℕ) : ℤ) :=
        mul_le_mul_of_nonneg_right hnl.1.2 hM0
      have hprod_lo : (-(q : ℤ)) * ((2 * p + 1 : ℕ) : ℤ) = -((2 * q * p + q : ℕ) : ℤ) := by
        push_cast; ring
      have hprod_hi : (q : ℤ) * ((2 * p + 1 : ℕ) : ℤ) = ((2 * q * p + q : ℕ) : ℤ) := by
        push_cast; ring
      omega
    · have hM : (0 : ℤ) < ((2 * p + 1 : ℕ) : ℤ) := by omega
      by_cases hn : 0 ≤ n
      · have hmul_nn : 0 ≤ n * ((2 * p + 1 : ℕ) : ℤ) := mul_nonneg hn hM.le
        have hnonneg : 0 ≤ n * ((2 * p + 1 : ℕ) : ℤ) + l + (p : ℤ) := by omega
        have hdiv : (n * ((2 * p + 1 : ℕ) : ℤ) + (l + (p : ℤ))) / ((2 * p + 1 : ℕ) : ℤ) = n := by
          rw [Int.mul_add_ediv_right _ _ hM.ne', Int.ediv_eq_zero_of_lt (by omega) (by omega),
            add_zero]
        have hdiv' : (n * ((2 * p + 1 : ℕ) : ℤ) + l + (p : ℤ)) / ((2 * p + 1 : ℕ) : ℤ) = n := by
          simpa [add_assoc] using hdiv
        simp only [hnonneg, ↓reduceIte, hdiv']
        ring_nf
      · have hmul_le : n * ((2 * p + 1 : ℕ) : ℤ) ≤ (-1) * ((2 * p + 1 : ℕ) : ℤ) :=
          mul_le_mul_of_nonneg_right (by omega) hM.le
        have hneg : ¬ 0 ≤ n * ((2 * p + 1 : ℕ) : ℤ) + l + (p : ℤ) := by omega
        have hdiv : (-(n * ((2 * p + 1 : ℕ) : ℤ) + l) + (p : ℤ)) / ((2 * p + 1 : ℕ) : ℤ) = -n := by
          have heq' : -(n * ((2 * p + 1 : ℕ) : ℤ) + l) + (p : ℤ) =
              (-n) * ((2 * p + 1 : ℕ) : ℤ) + ((p : ℤ) - l) := by ring
          rw [heq', Int.mul_add_ediv_right _ _ hM.ne',
            Int.ediv_eq_zero_of_lt (by omega) (by omega), add_zero]
        simp only [hneg, ↓reduceIte, hdiv, neg_neg]
        ring_nf
  · intro m _
    dsimp only
    ring_nf

/-- Element-channel invariance between the full array and the single-tile array. -/
lemma elementChannel_toLisbtArray_eq_tileArray (t : TileGrid) (F : ℝ≥0) (d : ℝ) :
    elementChannel t.toLisbtArray F d = elementChannel t.tileArray F d := by
  rw [elementChannel_def, elementChannel_def, TileGrid.toLisbtArray_lam,
    TileGrid.tileArray_lam, LisbtArray.k0_def, LisbtArray.k0_def,
    TileGrid.toLisbtArray_lam, TileGrid.tileArray_lam]

/-- Exact decomposition of the full LISBT array channel `arrayChannel` into the superposition over
all `(N_x × N_y)` tiles and `(M_x^{(T)} × M_y^{(T)})` elements per tile. -/
theorem arrayChannel_eq_sum_tiles (t : TileGrid) (F : ℤ → ℤ → ℝ≥0) (d β : ℤ → ℤ → ℝ) :
    arrayChannel t.toLisbtArray F d β =
      ∑ nx ∈ t.txIndices, ∑ ny ∈ t.tyIndices,
        ∑ mx ∈ t.tileArray.xIndices, ∑ my ∈ t.tileArray.yIndices,
          Complex.exp (((β (nx * t.mxT + mx) (ny * t.myT + my) : ℝ) : ℂ) * Complex.I) *
            elementChannel t.toLisbtArray
              (F (nx * t.mxT + mx) (ny * t.myT + my))
              (d (nx * t.mxT + mx) (ny * t.myT + my)) := by
  rw [arrayChannel_def, LisbtArray.xIndices_def, TileGrid.toLisbtArray_hx]
  rw [sum_Icc_tile_decompose t.qx t.px]
  simp only [TileGrid.txIndices_def, TileGrid.tyIndices_def,
    LisbtArray.xIndices_def, LisbtArray.yIndices_def,
    TileGrid.tileArray_hx, TileGrid.tileArray_hy]
  refine Finset.sum_congr rfl fun nx _ ↦ ?_
  have hinner : ∀ mx : ℤ,
      ∑ my ∈ Finset.Icc (-(t.toLisbtArray.hy : ℤ)) t.toLisbtArray.hy,
        Complex.exp (((β (nx * ((2 * t.px + 1 : ℕ) : ℤ) + mx) my : ℝ) : ℂ) * Complex.I) *
          elementChannel t.toLisbtArray
            (F (nx * ((2 * t.px + 1 : ℕ) : ℤ) + mx) my)
            (d (nx * ((2 * t.px + 1 : ℕ) : ℤ) + mx) my) =
      ∑ ny ∈ Finset.Icc (-(t.qy : ℤ)) t.qy,
        ∑ my ∈ Finset.Icc (-(t.py : ℤ)) t.py,
          Complex.exp (((β (nx * t.mxT + mx) (ny * t.myT + my) : ℝ) : ℂ) * Complex.I) *
            elementChannel t.toLisbtArray
              (F (nx * t.mxT + mx) (ny * t.myT + my))
              (d (nx * t.mxT + mx) (ny * t.myT + my)) := by
    intro mx
    rw [TileGrid.toLisbtArray_hy]
    rw [sum_Icc_tile_decompose t.qy t.py]
    simp only [TileGrid.mxT_def, TileGrid.myT_def]
  simp_rw [hinner]
  exact Finset.sum_comm

/-- Equations (24)–(25) of the paper: the single-tile far-field Fraunhofer condition
`d₀ ≥ 2 D_T^2 / λ`, equivalently `d₀ ≥ 2 ((L_x / N_x)^2 + (L_y / N_y)^2) / λ`, is equivalent to
the tile's quadratic phase error bound `π/8`. -/
theorem tile_fraunhofer_condition_iff (t : TileGrid) {d0 : ℝ} (hd0 : 0 < d0) :
    (t.tileArray.k0 * t.tileDiagSq / (8 * d0) ≤ Real.pi / 8 ↔ 2 * t.tileDiagSq / t.lam ≤ d0) ∧
      (2 * t.tileDiagSq / t.lam ≤ d0 ↔
        2 * ((t.toLisbtArray.lx / t.nx) ^ 2 + (t.toLisbtArray.ly / t.ny) ^ 2) / t.lam ≤ d0) := by
  constructor
  · have h := fraunhofer_condition_iff t.tileArray hd0
    rw [TileGrid.tileArray_diagSq, TileGrid.tileArray_lam] at h
    exact h
  · rw [TileGrid.tileDiagSq_eq_div]

/-- Spacing-consistent Equation (26) tile linear phase shift with offset `β₀`:
`-mod(k₀ d_r (m_x β₁ + m_y β₂) + β₀, 2π)`. -/
noncomputable def tileLinearPhase (t : TileGrid) (b0 b1 b2 : ℝ) (mx my : ℤ) : ℝ :=
  -modTwoPi (t.tileArray.k0 * t.dr * ((mx : ℝ) * b1 + (my : ℝ) * b2) + b0)

theorem tileLinearPhase_def (t : TileGrid) (b0 b1 b2 : ℝ) (mx my : ℤ) :
    tileLinearPhase t b0 b1 b2 mx my =
      -modTwoPi (t.tileArray.k0 * t.dr * ((mx : ℝ) * b1 + (my : ℝ) * b2) + b0) := by rfl

/-- Literal printed Equation (26) (`main.tex:494`) omitting the spacing factor `d_r`:
`-mod(k₀ (m_x β₁ + m_y β₂) + β₀, 2π)`. -/
noncomputable def tileLinearPhaseLiteral (t : TileGrid) (b0 b1 b2 : ℝ) (mx my : ℤ) : ℝ :=
  -modTwoPi (t.tileArray.k0 * ((mx : ℝ) * b1 + (my : ℝ) * b2) + b0)

theorem tileLinearPhaseLiteral_def (t : TileGrid) (b0 b1 b2 : ℝ) (mx my : ℤ) :
    tileLinearPhaseLiteral t b0 b1 b2 mx my =
      -modTwoPi (t.tileArray.k0 * ((mx : ℝ) * b1 + (my : ℝ) * b2) + b0) := by rfl

/-- Omitting `d_r` in literal Equation (26) rescales the steering arguments `(β₁, β₂)` by
`1 / d_r` relative to `tileLinearPhase`. -/
theorem tileLinearPhaseLiteral_eq_scaled (t : TileGrid) (b0 b1 b2 : ℝ) (mx my : ℤ) :
    tileLinearPhaseLiteral t b0 b1 b2 mx my =
      tileLinearPhase t b0 (b1 / t.dr) (b2 / t.dr) mx my := by
  rw [tileLinearPhaseLiteral_def, tileLinearPhase_def]
  have hdr : t.dr ≠ 0 := t.hdr.ne'
  congr 2
  field_simp [hdr]

/-- Under `tileLinearPhase t b0 b1 b2`, a single tile's far-field channel acquires the constant
phase factor `exp (-j β₀)` multiplying the zero-offset linear-phase tile channel. -/
theorem tileFarFieldChannel_eq_exp_mul (t : TileGrid) (F : ℝ≥0) (dT a1 a2 b0 b1 b2 : ℝ) :
    farFieldChannel t.tileArray F dT a1 a2 (tileLinearPhase t b0 b1 b2) =
      Complex.exp (-((b0 : ℝ) : ℂ) * Complex.I) *
        farFieldChannel t.tileArray F dT a1 a2 (linearPhase t.tileArray b1 b2) := by
  rw [farFieldChannel_def, farFieldChannel_def, mul_left_comm]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun mx _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun my _ ↦ ?_
  rw [tileLinearPhase_def, linearPhase_def, TileGrid.tileArray_dr]
  push_cast
  rw [add_mul, Complex.exp_add,
    show (-((modTwoPi (t.tileArray.k0 * t.dr * ((mx : ℝ) * b1 + (my : ℝ) * b2) + b0) : ℝ) :
        ℂ)) * Complex.I =
      -((modTwoPi (t.tileArray.k0 * t.dr * ((mx : ℝ) * b1 + (my : ℝ) * b2) + b0) : ℂ) *
        Complex.I) by ring,
    cexp_neg_modTwoPi_mul_I, add_mul, Complex.exp_add,
    show (-((modTwoPi (t.tileArray.k0 * t.dr * ((mx : ℝ) * b1 + (my : ℝ) * b2)) : ℝ) : ℂ)) *
        Complex.I =
      -((modTwoPi (t.tileArray.k0 * t.dr * ((mx : ℝ) * b1 + (my : ℝ) * b2)) : ℂ) *
        Complex.I) by ring,
    cexp_neg_modTwoPi_mul_I, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Closed-form Dirichlet-quotient evaluation for a single tile under `tileLinearPhase`. -/
theorem tileFarFieldChannel_linearPhase_eq (t : TileGrid) (F : ℝ≥0) (dT a1 a2 b0 b1 b2 : ℝ)
    (hx : Real.sin (t.tileArray.k0 * t.dr / 2 * (a1 - b1)) ≠ 0)
    (hy : Real.sin (t.tileArray.k0 * t.dr / 2 * (a2 - b2)) ≠ 0) :
    farFieldChannel t.tileArray F dT a1 a2 (tileLinearPhase t b0 b1 b2) =
      ((√(F : ℝ) * t.lam / (4 * Real.pi * dT) : ℝ) : ℂ) *
        Complex.exp (-((t.tileArray.k0 * dT : ℝ) : ℂ) * Complex.I) *
        ((Real.sin (t.tileArray.k0 * t.lxT / 2 * (a1 - b1)) /
          Real.sin (t.tileArray.k0 * t.dr / 2 * (a1 - b1)) : ℝ) : ℂ) *
        ((Real.sin (t.tileArray.k0 * t.lyT / 2 * (a2 - b2)) /
          Real.sin (t.tileArray.k0 * t.dr / 2 * (a2 - b2)) : ℝ) : ℂ) *
        Complex.exp (-((b0 : ℝ) : ℂ) * Complex.I) := by
  have hx' : Real.sin (t.tileArray.k0 * t.tileArray.dr / 2 * (a1 - b1)) ≠ 0 := by
    simpa [TileGrid.tileArray_dr] using hx
  have hy' : Real.sin (t.tileArray.k0 * t.tileArray.dr / 2 * (a2 - b2)) ≠ 0 := by
    simpa [TileGrid.tileArray_dr] using hy
  rw [tileFarFieldChannel_eq_exp_mul, farFieldChannel_linearPhase_eq t.tileArray F dT a1 a2 b1 b2
    hx' hy', TileGrid.tileArray_lx, TileGrid.tileArray_ly, TileGrid.tileArray_dr,
    TileGrid.tileArray_lam]
  ring

/-- Discrepancy counterexample for Equation (26) (`main.tex:494`): at `d_T = 25 m` (inside the
tile far-field and full-array near-field regime `18.0625 ≤ 25 ≤ 162.5625`), omitting `d_r` inside
`tileLinearPhaseLiteral` fails to coherently align `sampleTileGrid` at `(α₁, α₂) = (1, 0)` when
`(β₀, β₁, β₂) = (0, 1, 0)`, yielding `1/85` of the aligned channel gain. -/
theorem tileLinearPhaseLiteral_mismatch :
    let dT : ℝ := 25
    2 * sampleTileGrid.tileDiagSq / sampleTileGrid.lam ≤ dT ∧
      dT ≤ 2 * sampleTileGrid.toLisbtArray.diagSq / sampleTileGrid.lam ∧
      ‖farFieldChannel sampleTileGrid.tileArray 1 dT 1 0
          (tileLinearPhaseLiteral sampleTileGrid 0 1 0)‖ <
        ‖farFieldChannel sampleTileGrid.tileArray 1 dT 1 0
          (tileLinearPhase sampleTileGrid 0 1 0)‖ ∧
      ‖farFieldChannel sampleTileGrid.tileArray 1 dT 1 0
          (tileLinearPhaseLiteral sampleTileGrid 0 1 0)‖ =
        ‖farFieldChannel sampleTileGrid.tileArray 1 dT 1 0
          (tileLinearPhase sampleTileGrid 0 1 0)‖ / 85 := by
  have htile_ff : 2 * sampleTileGrid.tileDiagSq / sampleTileGrid.lam ≤ 25 := by
    rw [TileGrid.tileDiagSq_def, TileGrid.lxT_def, TileGrid.lyT_def, TileGrid.mxT_def,
      TileGrid.myT_def]
    norm_num [sampleTileGrid]
  have harray_nf : 25 ≤ 2 * sampleTileGrid.toLisbtArray.diagSq / sampleTileGrid.lam := by
    rw [LisbtArray.diagSq_def, LisbtArray.lx_def, LisbtArray.ly_def, LisbtArray.mx_def,
      LisbtArray.my_def, TileGrid.toLisbtArray_hx, TileGrid.toLisbtArray_hy,
      TileGrid.toLisbtArray_dr]
    norm_num [sampleTileGrid]
  have h1 : tileLinearPhase sampleTileGrid 0 1 0 = linearPhase sampleTileGrid.tileArray 1 0 := by
    funext mx my
    rw [tileLinearPhase_def, linearPhase_def, TileGrid.tileArray_dr, add_zero]
  have h2 : tileLinearPhaseLiteral sampleTileGrid 0 1 0 =
      tileLinearPhase sampleTileGrid 0 (1 / sampleTileGrid.dr) 0 := by
    funext mx my
    rw [tileLinearPhaseLiteral_eq_scaled, zero_div]
  have hright : ‖farFieldChannel sampleTileGrid.tileArray 1 25 1 0
      (tileLinearPhase sampleTileGrid 0 1 0)‖ =
      (√(1 : ℝ) * sampleTileGrid.lam / (4 * Real.pi * 25)) * (85 * 85 : ℝ) := by
    have hopt : linearPhase sampleTileGrid.tileArray 1 0 =
        optimalFarPhase sampleTileGrid.tileArray 1 0 := by
      funext mx my
      rw [linearPhase_def, optimalFarPhase_def]
    rw [h1, hopt, norm_farFieldChannel_optimal sampleTileGrid.tileArray 1 (by norm_num) 1 0,
      TileGrid.tileArray_lam, LisbtArray.mx_def, LisbtArray.my_def,
      TileGrid.tileArray_hx, TileGrid.tileArray_hy]
    norm_num [sampleTileGrid]
  have hkx : sampleTileGrid.tileArray.k0 = 200 * Real.pi := by
    rw [LisbtArray.k0_def, TileGrid.tileArray_lam]
    norm_num [sampleTileGrid]
    ring
  have hdr : sampleTileGrid.dr = 1 / 400 := by
    norm_num [sampleTileGrid]
  have hlx : sampleTileGrid.lxT = 85 / 400 := by
    rw [TileGrid.lxT_def, TileGrid.mxT_def]
    norm_num [sampleTileGrid]
  have harg_x : sampleTileGrid.tileArray.k0 * sampleTileGrid.dr / 2 *
      (1 - 1 / sampleTileGrid.dr) = -(100 * Real.pi) + Real.pi / 4 := by
    rw [hkx, hdr]
    ring
  have harg_num : sampleTileGrid.tileArray.k0 * sampleTileGrid.lxT / 2 *
      (1 - 1 / sampleTileGrid.dr) = -(8478 * Real.pi) - Real.pi + Real.pi / 4 := by
    rw [hkx, hdr, hlx]
    ring
  have hsin_den : Real.sin (sampleTileGrid.tileArray.k0 * sampleTileGrid.dr / 2 *
      (1 - 1 / sampleTileGrid.dr)) = Real.sin (Real.pi / 4) := by
    rw [harg_x, show -(100 * Real.pi) + Real.pi / 4 = Real.pi / 4 + (-50 : ℤ) * (2 * Real.pi) by
      push_cast; ring, Real.sin_add_int_mul_two_pi]
  have hsin_num : Real.sin (sampleTileGrid.tileArray.k0 * sampleTileGrid.lxT / 2 *
      (1 - 1 / sampleTileGrid.dr)) = -Real.sin (Real.pi / 4) := by
    rw [harg_num, show -(8478 * Real.pi) - Real.pi + Real.pi / 4 =
      (Real.pi / 4 - Real.pi) + (-4239 : ℤ) * (2 * Real.pi) by push_cast; ring,
      Real.sin_add_int_mul_two_pi, Real.sin_sub_pi]
  have hsin_pos : 0 < Real.sin (Real.pi / 4) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have hx_ne : Real.sin (sampleTileGrid.tileArray.k0 * sampleTileGrid.dr / 2 *
      (1 - 1 / sampleTileGrid.dr)) ≠ 0 := by
    rw [hsin_den]
    exact hsin_pos.ne'
  have hfactor : farFieldChannel sampleTileGrid.tileArray 1 25 1 0
      (tileLinearPhase sampleTileGrid 0 (1 / sampleTileGrid.dr) 0) =
      ((√(1 : ℝ) * sampleTileGrid.lam / (4 * Real.pi * 25) : ℝ) : ℂ) *
        Complex.exp (-((sampleTileGrid.tileArray.k0 * 25 : ℝ) : ℂ) * Complex.I) *
        (-1 : ℂ) * (85 : ℂ) := by
    rw [tileFarFieldChannel_eq_exp_mul, show ((-((0 : ℝ) : ℂ)) * Complex.I) = 0 by simp,
      Complex.exp_zero, one_mul, farFieldChannel_linearPhase_factor,
      TileGrid.tileArray_lam]
    have hsumx : ∑ mx ∈ sampleTileGrid.tileArray.xIndices,
        Complex.exp (((mx : ℤ) : ℝ) *
          ((sampleTileGrid.tileArray.k0 * sampleTileGrid.tileArray.dr *
            (1 - 1 / sampleTileGrid.dr) : ℝ) : ℂ) * Complex.I) = (-1 : ℂ) := by
      have hx' : Real.sin ((sampleTileGrid.tileArray.k0 * sampleTileGrid.tileArray.dr *
          (1 - 1 / sampleTileGrid.dr)) / 2) ≠ 0 := by
        simpa [TileGrid.tileArray_dr, mul_div_assoc, mul_comm, mul_assoc] using hx_ne
      have hpx : sampleTileGrid.tileArray.hx = 42 := by rfl
      rw [LisbtArray.xIndices_def, hpx, sum_Icc_exp_mul_I_eq_div 42 hx']
      have ha1 : ((2 * 42 + 1 : ℕ) : ℝ) *
          (sampleTileGrid.tileArray.k0 * sampleTileGrid.tileArray.dr *
            (1 - 1 / sampleTileGrid.dr)) / 2 =
          sampleTileGrid.tileArray.k0 * sampleTileGrid.lxT / 2 *
            (1 - 1 / sampleTileGrid.dr) := by
        rw [TileGrid.tileArray_dr, hlx, hdr]
        push_cast
        ring
      have ha2 : (sampleTileGrid.tileArray.k0 * sampleTileGrid.tileArray.dr *
          (1 - 1 / sampleTileGrid.dr)) / 2 =
          sampleTileGrid.tileArray.k0 * sampleTileGrid.dr / 2 *
            (1 - 1 / sampleTileGrid.dr) := by
        rw [TileGrid.tileArray_dr]
        ring
      rw [ha1, ha2, hsin_num, hsin_den, neg_div, div_self hsin_pos.ne']
      norm_num
    have hsumy : ∑ my ∈ sampleTileGrid.tileArray.yIndices,
        Complex.exp (((my : ℤ) : ℝ) *
          ((sampleTileGrid.tileArray.k0 * sampleTileGrid.tileArray.dr *
            ((0 : ℝ) - 0) : ℝ) : ℂ) * Complex.I) = (85 : ℂ) := by
      have hpy : sampleTileGrid.tileArray.hy = 42 := by rfl
      rw [LisbtArray.yIndices_def, hpy]
      simp [Int.card_Icc]
    rw [hsumx, hsumy]
    simp
  have hleft : ‖farFieldChannel sampleTileGrid.tileArray 1 25 1 0
      (tileLinearPhaseLiteral sampleTileGrid 0 1 0)‖ =
      (√(1 : ℝ) * sampleTileGrid.lam / (4 * Real.pi * 25)) * 85 := by
    rw [h2, hfactor, Complex.norm_mul, Complex.norm_mul, Complex.norm_mul]
    have hpre_nn : 0 ≤ √(1 : ℝ) * sampleTileGrid.lam / (4 * Real.pi * 25) := by
      have := sampleTileGrid.hlam
      positivity
    have harg : -((sampleTileGrid.tileArray.k0 * 25 : ℝ) : ℂ) * Complex.I =
        ((-(sampleTileGrid.tileArray.k0 * 25) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_of_nonneg hpre_nn,
      norm_neg, norm_one, mul_one]
    norm_num
  have hpre_pos : 0 < √(1 : ℝ) * sampleTileGrid.lam / (4 * Real.pi * 25) := by
    have := sampleTileGrid.hlam
    positivity
  refine ⟨htile_ff, harray_nf, ?_, ?_⟩
  · rw [hleft, hright]
    linarith
  · rw [hleft, hright]
    ring

/-- Equation (27) of the paper: continuous-aperture far-field sinc channel for a single tile,
with uniform tile phase offset `β₀`. -/
noncomputable def tileSincChannel (t : TileGrid) (F : ℝ≥0) (dT a1 a2 b0 b1 b2 : ℝ) : ℂ :=
  farFieldSincChannel t.tileArray F dT a1 a2 b1 b2 * Complex.exp (-((b0 : ℝ) : ℂ) * Complex.I)

theorem tileSincChannel_def (t : TileGrid) (F : ℝ≥0) (dT a1 a2 b0 b1 b2 : ℝ) :
    tileSincChannel t F dT a1 a2 b0 b1 b2 =
      farFieldSincChannel t.tileArray F dT a1 a2 b1 b2 *
        Complex.exp (-((b0 : ℝ) : ℂ) * Complex.I) := by rfl

/-- Expanded Equation (27) formula for `tileSincChannel` in terms of tile parameters
`M_x^{(T)}, M_y^{(T)}, L_x^{(T)}, L_y^{(T)}`. -/
theorem tileSincChannel_eq (t : TileGrid) (F : ℝ≥0) (dT a1 a2 b0 b1 b2 : ℝ) :
    tileSincChannel t F dT a1 a2 b0 b1 b2 =
      ((√(F : ℝ) * t.lam / (4 * Real.pi * dT) : ℝ) : ℂ) *
        Complex.exp (-((t.tileArray.k0 * dT : ℝ) : ℂ) * Complex.I) *
        (((t.mxT : ℝ) * (t.myT : ℝ) *
          Real.sinc (t.tileArray.k0 * t.lxT / 2 * (a1 - b1)) *
          Real.sinc (t.tileArray.k0 * t.lyT / 2 * (a2 - b2)) : ℝ) : ℂ) *
        Complex.exp (-((b0 : ℝ) : ℂ) * Complex.I) := by
  rw [tileSincChannel_def, farFieldSincChannel_def, TileGrid.tileArray_lam,
    LisbtArray.mx_def, LisbtArray.my_def, TileGrid.tileArray_hx, TileGrid.tileArray_hy,
    TileGrid.mxT_def, TileGrid.myT_def, TileGrid.tileArray_lx, TileGrid.tileArray_ly]

lemma norm_tileSincChannel_eq (t : TileGrid) (F : ℝ≥0) {dT : ℝ} (hdT : 0 < dT)
    (a1 a2 b0 b1 b2 : ℝ) :
    ‖tileSincChannel t F dT a1 a2 b0 b1 b2‖ =
      (√(F : ℝ) * t.lam / (4 * Real.pi * dT)) * (t.mxT : ℝ) * (t.myT : ℝ) *
        |Real.sinc (t.tileArray.k0 * t.lxT / 2 * (a1 - b1))| *
        |Real.sinc (t.tileArray.k0 * t.lyT / 2 * (a2 - b2))| := by
  have harg : -((b0 : ℝ) : ℂ) * Complex.I = ((-b0 : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [tileSincChannel_def, Complex.norm_mul, harg, Complex.norm_exp_ofReal_mul_I, mul_one,
    norm_farFieldSincChannel_eq t.tileArray F hdT, TileGrid.tileArray_lam,
    LisbtArray.mx_def, LisbtArray.my_def, TileGrid.tileArray_hx, TileGrid.tileArray_hy,
    TileGrid.mxT_def, TileGrid.myT_def, TileGrid.tileArray_lx, TileGrid.tileArray_ly]

/-- Single-tile gain `‖G_{n_x, n_y}‖` is maximized at `(β₁, β₂) = (α₁, α₂)`. -/
theorem norm_tileSincChannel_le (t : TileGrid) (F : ℝ≥0) {dT : ℝ} (hdT : 0 < dT)
    (a1 a2 b0 b1 b2 : ℝ) :
    ‖tileSincChannel t F dT a1 a2 b0 b1 b2‖ ≤
      ‖tileSincChannel t F dT a1 a2 b0 a1 a2‖ := by
  have harg : -((b0 : ℝ) : ℂ) * Complex.I = ((-b0 : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [tileSincChannel_def, tileSincChannel_def, Complex.norm_mul, Complex.norm_mul, harg,
    Complex.norm_exp_ofReal_mul_I, mul_one, mul_one]
  exact norm_farFieldSincChannel_le t.tileArray F hdT a1 a2 b1 b2

/-- Strict unique maximality for `‖tileSincChannel‖` at `(β₁, β₂) = (α₁, α₂)`. -/
theorem norm_tileSincChannel_eq_max_iff (t : TileGrid) {F : ℝ≥0} (hF : 0 < F)
    {dT : ℝ} (hdT : 0 < dT) (a1 a2 b0 b1 b2 : ℝ) :
    ‖tileSincChannel t F dT a1 a2 b0 b1 b2‖ =
      ‖tileSincChannel t F dT a1 a2 b0 a1 a2‖ ↔ b1 = a1 ∧ b2 = a2 := by
  have harg : -((b0 : ℝ) : ℂ) * Complex.I = ((-b0 : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [tileSincChannel_def, tileSincChannel_def, Complex.norm_mul, Complex.norm_mul, harg,
    Complex.norm_exp_ofReal_mul_I, mul_one, mul_one]
  exact norm_farFieldSincChannel_eq_max_iff t.tileArray hF hdT a1 a2 b1 b2

/-- Equation (28) of the paper: near-field BS-user channel `G^{(nf)}(β₀, β₁, β₂)` as the
superposition over all `N_x × N_y` tiles. -/
noncomputable def nearFieldSincChannel (t : TileGrid) (F : ℤ → ℤ → ℝ≥0)
    (dT a1 a2 b0 b1 b2 : ℤ → ℤ → ℝ) : ℂ :=
  ∑ nx ∈ t.txIndices, ∑ ny ∈ t.tyIndices,
    tileSincChannel t (F nx ny) (dT nx ny) (a1 nx ny) (a2 nx ny) (b0 nx ny) (b1 nx ny) (b2 nx ny)

theorem nearFieldSincChannel_def (t : TileGrid) (F : ℤ → ℤ → ℝ≥0)
    (dT a1 a2 b0 b1 b2 : ℤ → ℤ → ℝ) :
    nearFieldSincChannel t F dT a1 a2 b0 b1 b2 =
      ∑ nx ∈ t.txIndices, ∑ ny ∈ t.tyIndices,
        tileSincChannel t (F nx ny) (dT nx ny)
          (a1 nx ny) (a2 nx ny) (b0 nx ny) (b1 nx ny) (b2 nx ny) := by rfl

/-- Coherent tile phase alignment `β_{0, n_x, n_y} = mod(-k₀ d_{n_x, n_y}^{(T)}, 2π)` aligning
all tile contributions to zero common phase (`main.tex:514`). -/
noncomputable def coherentTilePhase (t : TileGrid) (dT : ℤ → ℤ → ℝ) (nx ny : ℤ) : ℝ :=
  modTwoPi (-(t.tileArray.k0 * dT nx ny))

theorem coherentTilePhase_def (t : TileGrid) (dT : ℤ → ℤ → ℝ) (nx ny : ℤ) :
    coherentTilePhase t dT nx ny = modTwoPi (-(t.tileArray.k0 * dT nx ny)) := by rfl

/-- Exact maximum near-field channel gain achieved by setting `β₁ = α₁`, `β₂ = α₂`, and
`β₀ = coherentTilePhase t dT`. -/
theorem nearFieldSincChannel_optimal_eq (t : TileGrid) (F : ℤ → ℤ → ℝ≥0)
    (dT a1 a2 : ℤ → ℤ → ℝ) :
    nearFieldSincChannel t F dT a1 a2 (coherentTilePhase t dT) a1 a2 =
      ((∑ nx ∈ t.txIndices, ∑ ny ∈ t.tyIndices,
        (√((F nx ny : ℝ)) * t.lam / (4 * Real.pi * dT nx ny)) *
          (t.mxT : ℝ) * (t.myT : ℝ) : ℝ) : ℂ) := by
  rw [nearFieldSincChannel_def, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun nx _ ↦ ?_
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun ny _ ↦ ?_
  rw [tileSincChannel_eq]
  simp only [sub_self, mul_zero, Real.sinc_zero, mul_one]
  rw [coherentTilePhase_def]
  have hexp : Complex.exp (-((t.tileArray.k0 * dT nx ny : ℝ) : ℂ) * Complex.I) *
      Complex.exp (-((modTwoPi (-(t.tileArray.k0 * dT nx ny)) : ℝ) : ℂ) * Complex.I) = 1 := by
    rw [show -((modTwoPi (-(t.tileArray.k0 * dT nx ny)) : ℝ) : ℂ) * Complex.I =
      -((modTwoPi (-(t.tileArray.k0 * dT nx ny)) : ℂ) * Complex.I) by ring,
      cexp_neg_modTwoPi_mul_I, ← Complex.exp_add]
    simp
  calc
    ((√((F nx ny : ℝ)) * t.lam / (4 * Real.pi * dT nx ny) : ℝ) : ℂ) *
        Complex.exp (-((t.tileArray.k0 * dT nx ny : ℝ) : ℂ) * Complex.I) *
        (((t.mxT : ℝ) * (t.myT : ℝ) : ℝ) : ℂ) *
        Complex.exp (-((modTwoPi (-(t.tileArray.k0 * dT nx ny)) : ℝ) : ℂ) * Complex.I)
        = (((√((F nx ny : ℝ)) * t.lam / (4 * Real.pi * dT nx ny)) *
            (t.mxT : ℝ) * (t.myT : ℝ) : ℝ) : ℂ) *
            (Complex.exp (-((t.tileArray.k0 * dT nx ny : ℝ) : ℂ) * Complex.I) *
              Complex.exp (-((modTwoPi (-(t.tileArray.k0 * dT nx ny)) : ℝ) : ℂ) * Complex.I)) := by
          push_cast; ring
    _ = (((√((F nx ny : ℝ)) * t.lam / (4 * Real.pi * dT nx ny)) *
          (t.mxT : ℝ) * (t.myT : ℝ) : ℝ) : ℂ) := by rw [hexp, mul_one]

/-- Coherent near-field optimality (`main.tex:514`): `nearFieldSincChannel` has magnitude bounded by
the coherent tile configuration `(coherentTilePhase t dT, α₁, α₂)`. -/
theorem norm_nearFieldSincChannel_le_coherent (t : TileGrid) (F : ℤ → ℤ → ℝ≥0)
    (dT : ℤ → ℤ → ℝ) (hdT : ∀ nx ny, nx ∈ t.txIndices → ny ∈ t.tyIndices → 0 < dT nx ny)
    (a1 a2 b0 b1 b2 : ℤ → ℤ → ℝ) :
    ‖nearFieldSincChannel t F dT a1 a2 b0 b1 b2‖ ≤
      ‖nearFieldSincChannel t F dT a1 a2 (coherentTilePhase t dT) a1 a2‖ := by
  rw [nearFieldSincChannel_optimal_eq]
  have hnonneg : 0 ≤ ∑ nx ∈ t.txIndices, ∑ ny ∈ t.tyIndices,
      (√((F nx ny : ℝ)) * t.lam / (4 * Real.pi * dT nx ny)) * (t.mxT : ℝ) * (t.myT : ℝ) := by
    refine Finset.sum_nonneg fun nx hnx ↦ Finset.sum_nonneg fun ny hny ↦ ?_
    have hd := hdT nx ny hnx hny
    have hlam := t.hlam
    positivity
  rw [Complex.norm_of_nonneg hnonneg, nearFieldSincChannel_def]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun nx hnx ↦ ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ny hny ↦ ?_)
  have hd := hdT nx ny hnx hny
  have htile := norm_tileSincChannel_le t (F nx ny) hd (a1 nx ny) (a2 nx ny) (b0 nx ny)
    (b1 nx ny) (b2 nx ny)
  conv_rhs at htile =>
    rw [norm_tileSincChannel_eq t (F nx ny) hd]
    simp only [sub_self, mul_zero, Real.sinc_zero, abs_one, mul_one]
  exact htile

private lemma eq_of_norm_one_re_one {z : ℂ} (hnorm : ‖z‖ = 1) (hre : z.re = 1) : z = 1 := by
  have hsq : z.re * z.re + z.im * z.im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hnorm, one_pow]
  rw [hre, one_mul] at hsq
  have him : z.im = 0 := by nlinarith
  exact Complex.ext hre him

/-- Exact characterization of equality in `norm_nearFieldSincChannel_le_coherent` (`main.tex:514`):
all tiles must steer `(β₁, β₂) = (α₁, α₂)` and align their effective tile phases with tile
`(0, 0)`. -/
theorem norm_nearFieldSincChannel_eq_coherent_iff (t : TileGrid) (F : ℤ → ℤ → ℝ≥0)
    (hF : ∀ nx ny, nx ∈ t.txIndices → ny ∈ t.tyIndices → 0 < F nx ny)
    (dT : ℤ → ℤ → ℝ) (hdT : ∀ nx ny, nx ∈ t.txIndices → ny ∈ t.tyIndices → 0 < dT nx ny)
    (a1 a2 b0 b1 b2 : ℤ → ℤ → ℝ) :
    ‖nearFieldSincChannel t F dT a1 a2 b0 b1 b2‖ =
        ‖nearFieldSincChannel t F dT a1 a2 (coherentTilePhase t dT) a1 a2‖ ↔
      ∀ nx ∈ t.txIndices, ∀ ny ∈ t.tyIndices,
        b1 nx ny = a1 nx ny ∧ b2 nx ny = a2 nx ny ∧
          Complex.exp (-((t.tileArray.k0 * dT nx ny + b0 nx ny : ℝ) : ℂ) * Complex.I) =
            Complex.exp (-((t.tileArray.k0 * dT 0 0 + b0 0 0 : ℝ) : ℂ) * Complex.I) := by
  let M : ℤ → ℤ → ℝ := fun nx ny ↦
    (√((F nx ny : ℝ)) * t.lam / (4 * Real.pi * dT nx ny)) * (t.mxT : ℝ) * (t.myT : ℝ)
  have hM_pos : ∀ nx ∈ t.txIndices, ∀ ny ∈ t.tyIndices, 0 < M nx ny := by
    intro nx hnx ny hny
    have hd := hdT nx ny hnx hny
    have hF' : 0 < (F nx ny : ℝ) := hF nx ny hnx hny
    have hlam := t.hlam
    have hmx : (0 : ℝ) < t.mxT := Nat.cast_pos.mpr t.mxT_pos
    have hmy : (0 : ℝ) < t.myT := Nat.cast_pos.mpr t.myT_pos
    dsimp only [M]
    positivity
  have hx0 : (0 : ℤ) ∈ t.txIndices := by rw [TileGrid.txIndices_def, Finset.mem_Icc]; omega
  have hy0 : (0 : ℤ) ∈ t.tyIndices := by rw [TileGrid.tyIndices_def, Finset.mem_Icc]; omega
  have hS_pos : 0 < ∑ nx ∈ t.txIndices, ∑ ny ∈ t.tyIndices, M nx ny := by
    refine Finset.sum_pos (fun nx hnx ↦ Finset.sum_pos (fun ny hny ↦ hM_pos nx hnx ny hny)
      ⟨0, hy0⟩) ⟨0, hx0⟩
  rw [nearFieldSincChannel_optimal_eq]
  have hRHS : ‖((∑ nx ∈ t.txIndices, ∑ ny ∈ t.tyIndices, M nx ny : ℝ) : ℂ)‖ =
      ∑ nx ∈ t.txIndices, ∑ ny ∈ t.tyIndices, M nx ny :=
    Complex.norm_of_nonneg hS_pos.le
  rw [hRHS]
  constructor
  · intro heq
    have hterm_le : ∀ nx ∈ t.txIndices, ∀ ny ∈ t.tyIndices,
        ‖tileSincChannel t (F nx ny) (dT nx ny) (a1 nx ny) (a2 nx ny)
            (b0 nx ny) (b1 nx ny) (b2 nx ny)‖ ≤ M nx ny := by
      intro nx hnx ny hny
      have hd := hdT nx ny hnx hny
      have htile := norm_tileSincChannel_le t (F nx ny) hd (a1 nx ny) (a2 nx ny) (b0 nx ny)
        (b1 nx ny) (b2 nx ny)
      conv_rhs at htile =>
        rw [norm_tileSincChannel_eq t (F nx ny) hd]
        simp only [sub_self, mul_zero, Real.sinc_zero, abs_one, mul_one]
      exact htile
    have hsum_norm_le : ∑ nx ∈ t.txIndices, ∑ ny ∈ t.tyIndices,
        ‖tileSincChannel t (F nx ny) (dT nx ny) (a1 nx ny) (a2 nx ny)
            (b0 nx ny) (b1 nx ny) (b2 nx ny)‖ ≤
        ∑ nx ∈ t.txIndices, ∑ ny ∈ t.tyIndices, M nx ny :=
      Finset.sum_le_sum fun nx hnx ↦ Finset.sum_le_sum fun ny hny ↦ hterm_le nx hnx ny hny
    have htri : ‖nearFieldSincChannel t F dT a1 a2 b0 b1 b2‖ ≤
        ∑ nx ∈ t.txIndices, ∑ ny ∈ t.tyIndices,
          ‖tileSincChannel t (F nx ny) (dT nx ny) (a1 nx ny) (a2 nx ny)
              (b0 nx ny) (b1 nx ny) (b2 nx ny)‖ := by
      rw [nearFieldSincChannel_def]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun nx _ ↦ norm_sum_le _ _)
    have hsum_eq : ∑ nx ∈ t.txIndices, ∑ ny ∈ t.tyIndices,
        ‖tileSincChannel t (F nx ny) (dT nx ny) (a1 nx ny) (a2 nx ny)
            (b0 nx ny) (b1 nx ny) (b2 nx ny)‖ =
        ∑ nx ∈ t.txIndices, ∑ ny ∈ t.tyIndices, M nx ny := by linarith
    have hnorm_each : ∀ nx ∈ t.txIndices, ∀ ny ∈ t.tyIndices,
        ‖tileSincChannel t (F nx ny) (dT nx ny) (a1 nx ny) (a2 nx ny)
            (b0 nx ny) (b1 nx ny) (b2 nx ny)‖ = M nx ny := by
      intro nx hnx ny hny
      by_contra hne
      have hlt : ‖tileSincChannel t (F nx ny) (dT nx ny) (a1 nx ny) (a2 nx ny)
            (b0 nx ny) (b1 nx ny) (b2 nx ny)‖ < M nx ny :=
        lt_of_le_of_ne (hterm_le nx hnx ny hny) hne
      have hstrict : ∑ nx' ∈ t.txIndices, ∑ ny' ∈ t.tyIndices,
          ‖tileSincChannel t (F nx' ny') (dT nx' ny') (a1 nx' ny') (a2 nx' ny')
              (b0 nx' ny') (b1 nx' ny') (b2 nx' ny')‖ <
          ∑ nx' ∈ t.txIndices, ∑ ny' ∈ t.tyIndices, M nx' ny' := by
        refine Finset.sum_lt_sum (fun nx' hnx' ↦
          Finset.sum_le_sum fun ny' hny' ↦ hterm_le nx' hnx' ny' hny') ?_
        exact ⟨nx, hnx, Finset.sum_lt_sum (fun ny' hny' ↦ hterm_le nx hnx ny' hny')
          ⟨ny, hny, hlt⟩⟩
      exact hstrict.ne hsum_eq
    have hangles : ∀ nx ∈ t.txIndices, ∀ ny ∈ t.tyIndices,
        b1 nx ny = a1 nx ny ∧ b2 nx ny = a2 nx ny := by
      intro nx hnx ny hny
      rw [← norm_tileSincChannel_eq_max_iff t (hF nx ny hnx hny) (hdT nx ny hnx hny)
        (a1 nx ny) (a2 nx ny) (b0 nx ny) (b1 nx ny) (b2 nx ny)]
      rw [hnorm_each nx hnx ny hny, norm_tileSincChannel_eq t (F nx ny) (hdT nx ny hnx hny)]
      simp [M]
    let S : ℂ := nearFieldSincChannel t F dT a1 a2 b0 b1 b2
    let w : ℂ := S / ((‖S‖ : ℝ) : ℂ)
    have hS_norm : ‖S‖ = ∑ nx ∈ t.txIndices, ∑ ny ∈ t.tyIndices, M nx ny := heq
    have hS_ne : (‖S‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
    have hw_norm : ‖w‖ = 1 := by
      dsimp only [w]
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg S), div_self (by linarith)]
    have hS_form : S = ∑ nx ∈ t.txIndices, ∑ ny ∈ t.tyIndices,
        ((M nx ny : ℝ) : ℂ) *
          Complex.exp (-((t.tileArray.k0 * dT nx ny + b0 nx ny : ℝ) : ℂ) * Complex.I) := by
      dsimp only [S]
      rw [nearFieldSincChannel_def]
      refine Finset.sum_congr rfl fun nx hnx ↦ Finset.sum_congr rfl fun ny hny ↦ ?_
      rcases hangles nx hnx ny hny with ⟨hb1, hb2⟩
      rw [tileSincChannel_eq, hb1, hb2]
      simp only [sub_self, mul_zero, Real.sinc_zero, mul_one]
      rw [show ((√((F nx ny : ℝ)) * t.lam / (4 * Real.pi * dT nx ny) : ℝ) : ℂ) *
            Complex.exp (-((t.tileArray.k0 * dT nx ny : ℝ) : ℂ) * Complex.I) *
            (((t.mxT : ℝ) * (t.myT : ℝ) : ℝ) : ℂ) *
            Complex.exp (-((b0 nx ny : ℝ) : ℂ) * Complex.I) =
          ((M nx ny : ℝ) : ℂ) *
            (Complex.exp (-((t.tileArray.k0 * dT nx ny : ℝ) : ℂ) * Complex.I) *
              Complex.exp (-((b0 nx ny : ℝ) : ℂ) * Complex.I)) by
          dsimp only [M]; push_cast; ring, ← Complex.exp_add]
      congr 2
      push_cast
      ring
    have hS_re : (S * star w).re = ∑ nx ∈ t.txIndices, ∑ ny ∈ t.tyIndices, M nx ny := by
      have hmul : S * star w = ((‖S‖ : ℝ) : ℂ) := by
        dsimp only [w]
        rw [Complex.star_def, map_div₀, Complex.conj_ofReal, mul_div_assoc', Complex.mul_conj,
          Complex.normSq_eq_norm_sq, Complex.ofReal_pow, sq,
          mul_div_cancel_right₀ _ hS_ne]
      rw [hmul, Complex.ofReal_re, hS_norm]
    have hphase_eq : ∀ nx ∈ t.txIndices, ∀ ny ∈ t.tyIndices,
        Complex.exp (-((t.tileArray.k0 * dT nx ny + b0 nx ny : ℝ) : ℂ) * Complex.I) = w := by
      let u : ℤ → ℤ → ℂ := fun nx ny ↦
        Complex.exp (-((t.tileArray.k0 * dT nx ny + b0 nx ny : ℝ) : ℂ) * Complex.I)
      have hu_norm : ∀ nx ny, ‖u nx ny‖ = 1 := fun nx ny ↦ by
        dsimp only [u]
        rw [show -((t.tileArray.k0 * dT nx ny + b0 nx ny : ℝ) : ℂ) * Complex.I =
          ((-(t.tileArray.k0 * dT nx ny + b0 nx ny) : ℝ) : ℂ) * Complex.I by push_cast; ring]
        exact Complex.norm_exp_ofReal_mul_I _
      have hre_le : ∀ nx ny, (u nx ny * star w).re ≤ 1 := fun nx ny ↦ by
        calc
          (u nx ny * star w).re ≤ ‖u nx ny * star w‖ := Complex.re_le_norm _
          _ = ‖u nx ny‖ * ‖star w‖ := Complex.norm_mul _ _
          _ = 1 := by rw [hu_norm, norm_star, hw_norm, mul_one]
      have hre_sum : ∑ nx ∈ t.txIndices, ∑ ny ∈ t.tyIndices,
          M nx ny * (u nx ny * star w).re = ∑ nx ∈ t.txIndices, ∑ ny ∈ t.tyIndices, M nx ny := by
        calc
          ∑ nx ∈ t.txIndices, ∑ ny ∈ t.tyIndices, M nx ny * (u nx ny * star w).re
              = (∑ nx ∈ t.txIndices, ∑ ny ∈ t.tyIndices,
                  ((M nx ny : ℝ) : ℂ) * (u nx ny * star w)).re := by
                simp only [Complex.re_sum, Complex.re_ofReal_mul]
          _ = (S * star w).re := by
                congr 1
                rw [hS_form, Finset.sum_mul]
                refine Finset.sum_congr rfl fun nx _ ↦ ?_
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun ny _ ↦ ?_
                dsimp only [u]
                ring
          _ = ∑ nx ∈ t.txIndices, ∑ ny ∈ t.tyIndices, M nx ny := hS_re
      intro nx hnx ny hny
      have hre_one : (u nx ny * star w).re = 1 := by
        by_contra hne
        have hlt_re : (u nx ny * star w).re < 1 := lt_of_le_of_ne (hre_le nx ny) hne
        have hterm_le_M : ∀ nx' ny', nx' ∈ t.txIndices → ny' ∈ t.tyIndices →
            M nx' ny' * (u nx' ny' * star w).re ≤ M nx' ny' := fun nx' ny' hnx' hny' ↦ by
          simpa using mul_le_mul_of_nonneg_left (hre_le nx' ny') (hM_pos nx' hnx' ny' hny').le
        have hstrict : ∑ nx' ∈ t.txIndices, ∑ ny' ∈ t.tyIndices,
            M nx' ny' * (u nx' ny' * star w).re <
            ∑ nx' ∈ t.txIndices, ∑ ny' ∈ t.tyIndices, M nx' ny' := by
          refine Finset.sum_lt_sum (fun nx' hnx' ↦
            Finset.sum_le_sum fun ny' hny' ↦ hterm_le_M nx' ny' hnx' hny') ?_
          refine ⟨nx, hnx, Finset.sum_lt_sum (fun ny' hny' ↦ hterm_le_M nx ny' hnx hny') ?_⟩
          refine ⟨ny, hny, ?_⟩
          simpa using mul_lt_mul_of_pos_left hlt_re (hM_pos nx hnx ny hny)
        exact hstrict.ne hre_sum
      have huw : u nx ny * star w = 1 :=
        eq_of_norm_one_re_one (by rw [Complex.norm_mul, hu_norm, norm_star, hw_norm, mul_one])
          hre_one
      have hww : star w * w = 1 := by
        rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hw_norm]
        norm_num
      calc
        u nx ny = u nx ny * (star w * w) := by rw [hww, mul_one]
        _ = (u nx ny * star w) * w := by ring
        _ = 1 * w := by rw [huw]
        _ = w := one_mul w
    intro nx hnx ny hny
    exact ⟨(hangles nx hnx ny hny).1, (hangles nx hnx ny hny).2,
      (hphase_eq nx hnx ny hny).trans (hphase_eq 0 hx0 0 hy0).symm⟩
  · intro hall
    let u0 : ℂ := Complex.exp (-((t.tileArray.k0 * dT 0 0 + b0 0 0 : ℝ) : ℂ) * Complex.I)
    have hu0_norm : ‖u0‖ = 1 := by
      dsimp only [u0]
      rw [show -((t.tileArray.k0 * dT 0 0 + b0 0 0 : ℝ) : ℂ) * Complex.I =
        ((-(t.tileArray.k0 * dT 0 0 + b0 0 0) : ℝ) : ℂ) * Complex.I by push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    have hS_eq : nearFieldSincChannel t F dT a1 a2 b0 b1 b2 =
        ((∑ nx ∈ t.txIndices, ∑ ny ∈ t.tyIndices, M nx ny : ℝ) : ℂ) * u0 := by
      rw [nearFieldSincChannel_def, Complex.ofReal_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun nx hnx ↦ ?_
      rw [Complex.ofReal_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun ny hny ↦ ?_
      rcases hall nx hnx ny hny with ⟨hb1, hb2, hph⟩
      rw [tileSincChannel_eq, hb1, hb2]
      simp only [sub_self, mul_zero, Real.sinc_zero, mul_one]
      have hexp : Complex.exp (-((t.tileArray.k0 * dT nx ny : ℝ) : ℂ) * Complex.I) *
          Complex.exp (-((b0 nx ny : ℝ) : ℂ) * Complex.I) = u0 := by
        rw [← Complex.exp_add, show -((t.tileArray.k0 * dT nx ny : ℝ) : ℂ) * Complex.I +
          -((b0 nx ny : ℝ) : ℂ) * Complex.I =
          -((t.tileArray.k0 * dT nx ny + b0 nx ny : ℝ) : ℂ) * Complex.I by push_cast; ring]
        exact hph
      calc
        ((√((F nx ny : ℝ)) * t.lam / (4 * Real.pi * dT nx ny) : ℝ) : ℂ) *
            Complex.exp (-((t.tileArray.k0 * dT nx ny : ℝ) : ℂ) * Complex.I) *
            (((t.mxT : ℝ) * (t.myT : ℝ) : ℝ) : ℂ) *
            Complex.exp (-((b0 nx ny : ℝ) : ℂ) * Complex.I)
            = ((M nx ny : ℝ) : ℂ) *
                (Complex.exp (-((t.tileArray.k0 * dT nx ny : ℝ) : ℂ) * Complex.I) *
                  Complex.exp (-((b0 nx ny : ℝ) : ℂ) * Complex.I)) := by
              dsimp only [M]
              push_cast
              ring
        _ = ((M nx ny : ℝ) : ℂ) * u0 := by rw [hexp]
    rw [hS_eq, Complex.norm_mul, hu0_norm, mul_one, Complex.norm_of_nonneg hS_pos.le]

end Papers.arxiv_2112_02874

end

