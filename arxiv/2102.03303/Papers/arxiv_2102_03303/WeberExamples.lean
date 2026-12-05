module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexei Yu. Uteshev and Elizaveta A. Semenova,
   "Length of a Full Steiner Tree as a Function of Terminal Coordinates", arXiv:2102.03303 (v1),
   https://arxiv.org/abs/2102.03303 (2021). Original paper copyright (c) 2021 Alexei Yu. Uteshev
   and Elizaveta A. Semenova, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2102_03303.WeberGeometry
public import Papers.arxiv_2102_03303.WeberEquilibrium

/-!
# Worked Weber Network Examples and Source Discrepancies (`arXiv:2102.03303v1`)

Formalizes the three worked Weber network examples in Section 5 of Uteshev and Semenova
(`arXiv:2102.03303v1`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`),
together with counterexamples witnessing all printed source discrepancies in those examples:
1. **Example `Exft0` (lines 444–525)**: `(2,6),(1,1),(5,1)` with weights `(2,3,4)`; Pick
   circumcircle intersection `W*`, global minimality, cost `4 * dist P₃ Q₁`, and angles `π - αᵢ`.
2. **Example `ExWeber4` (lines 541–655) & line 626 erratum**: `(1,5),(2,1),(7,2),(6,7)` with
   weights `(3,2,3,4,4)`; exact `exWeber4W1` and corrected `exWeber4W2` (`7187445√33`), Pick
   optimality & equilibrium, `\label{CostEx}` / `(649)` / `(652)`, and line 626 `√11` erratum.
3. **Example `Ex5t3f` (lines 703–801) & lines 773–774, 779 errata**: 5-terminal trifacility
   Pick phantom bound, `\label{Cost4-9}`, line 789 & lines 796–799 evaluation, 5-terminal
   3-facility `IsEquilibriumWeberNetwork`, and lines 773–774, 779 errata.
-/

public section

namespace Papers.arxiv_2102_03303

open scoped EuclideanGeometry RealInnerProductSpace
open EuclideanGeometry

/-! ### Reusable Launhardt Circumcircle and Interval Arithmetic Helpers -/

/-- Circumcenter of the Launhardt similarity triangle `(P₁, P₂, Q₁)`. -/
noncomputable def launhardtCircumcenter (m₁ m₂ m₃ : ℝ)
    (P₁ P₂ : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  planarToComplex.symm ((planarToComplex P₁ + planarToComplex P₂) / 2 + Complex.I *
    (((m₁ ^ 2 + m₂ ^ 2 - m₃ ^ 2) / (2 * Real.sqrt (weightHeronK m₁ m₂ m₃)) : ℝ) : ℂ) *
    (planarToComplex P₁ - planarToComplex P₂))
theorem launhardtCircumcenter_def (m₁ m₂ m₃ : ℝ) (P₁ P₂ : EuclideanSpace ℝ (Fin 2)) :
    launhardtCircumcenter m₁ m₂ m₃ P₁ P₂ = planarToComplex.symm
      ((planarToComplex P₁ + planarToComplex P₂) / 2 + Complex.I *
        (((m₁ ^ 2 + m₂ ^ 2 - m₃ ^ 2) / (2 * Real.sqrt (weightHeronK m₁ m₂ m₃)) : ℝ) : ℂ) *
        (planarToComplex P₁ - planarToComplex P₂)) := by rfl
/-- Line parameter `t` for the second intersection of `Q₁ → B` with circle `P₁P₂Q₁`. -/
noncomputable def launhardtCircleParam (m₁ m₂ m₃ : ℝ)
    (P₁ P₂ B : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  2 * ⟪launhardtCircumcenter m₁ m₂ m₃ P₁ P₂ - launhardtAuxPoint m₁ m₂ m₃ P₁ P₂,
    B - launhardtAuxPoint m₁ m₂ m₃ P₁ P₂⟫ / ‖B - launhardtAuxPoint m₁ m₂ m₃ P₁ P₂‖ ^ 2
theorem launhardtCircleParam_def (m₁ m₂ m₃ : ℝ) (P₁ P₂ B : EuclideanSpace ℝ (Fin 2)) :
    launhardtCircleParam m₁ m₂ m₃ P₁ P₂ B = 2 *
      ⟪launhardtCircumcenter m₁ m₂ m₃ P₁ P₂ - launhardtAuxPoint m₁ m₂ m₃ P₁ P₂,
        B - launhardtAuxPoint m₁ m₂ m₃ P₁ P₂⟫ /
      ‖B - launhardtAuxPoint m₁ m₂ m₃ P₁ P₂‖ ^ 2 := by rfl
/-- Second intersection of line `Q₁ B` with the circumcircle of `(P₁, P₂, Q₁)`. -/
noncomputable def launhardtCircleInter (m₁ m₂ m₃ : ℝ)
    (P₁ P₂ B : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  AffineMap.lineMap (launhardtAuxPoint m₁ m₂ m₃ P₁ P₂) B (launhardtCircleParam m₁ m₂ m₃ P₁ P₂ B)
theorem launhardtCircleInter_def (m₁ m₂ m₃ : ℝ) (P₁ P₂ B : EuclideanSpace ℝ (Fin 2)) :
    launhardtCircleInter m₁ m₂ m₃ P₁ P₂ B = AffineMap.lineMap
      (launhardtAuxPoint m₁ m₂ m₃ P₁ P₂) B (launhardtCircleParam m₁ m₂ m₃ P₁ P₂ B) := by rfl

private abbrev Ivl (lo x hi : ℝ) : Prop := lo < x ∧ x < hi
private lemma sqrt_mul_sq (c n : ℝ) (hc : 0 ≤ c) : Real.sqrt (c ^ 2 * n) = c * Real.sqrt n := by
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hc]
private lemma sqrt_rat_bounds {n : ℕ} {a b : ℝ} (ha : 0 ≤ a := by norm_num)
    (hb : 0 ≤ b := by norm_num) (hla : a ^ 2 < n := by norm_num)
    (hhi : (n : ℝ) < b ^ 2 := by norm_num) : Ivl a (Real.sqrt n) b :=
  ⟨(Real.sqrt_sq ha).symm ▸ Real.sqrt_lt_sqrt (sq_nonneg a) hla,
   (Real.sqrt_sq hb).symm ▸ Real.sqrt_lt_sqrt (Nat.cast_nonneg n) hhi⟩
private lemma mul_pos_box {x y a₁ a₂ b₁ b₂ : ℝ} (hx : Ivl a₁ x a₂) (hy : Ivl b₁ y b₂)
    (ha : 0 ≤ a₁ := by norm_num) (hb : 0 ≤ b₁ := by norm_num) : Ivl (a₁*b₁) (x*y) (a₂*b₂) :=
  ⟨mul_lt_mul'' hx.1 hy.1 ha hb,
   mul_lt_mul'' hx.2 hy.2 (ha.trans_lt hx.1).le (hb.trans_lt hy.1).le⟩
private lemma mul_neg_box {x y a₁ a₂ b₁ b₂ : ℝ} (hx : Ivl a₁ x a₂) (hy : Ivl b₁ y b₂)
    (ha : a₂ ≤ 0 := by norm_num) (hb : b₂ ≤ 0 := by norm_num) : Ivl (a₂*b₂) (x*y) (a₁*b₁) := by
  simpa only [neg_mul, mul_neg, neg_neg] using mul_pos_box ⟨neg_lt_neg hx.2, neg_lt_neg hx.1⟩
    ⟨neg_lt_neg hy.2, neg_lt_neg hy.1⟩ (neg_nonneg.mpr ha) (neg_nonneg.mpr hb)
private lemma div_sqrt_box {a b s : ℝ} (lo hi : ℝ) (h1 : lo * b * s < a) (h2 : a < hi * b * s)
    (hb : 0 < b := by norm_num) (hs : 0 < s := by positivity) : Ivl lo (a / (b * s)) hi :=
  ⟨(lt_div_iff₀ (mul_pos hb hs)).mpr (by linarith),
   (div_lt_iff₀ (mul_pos hb hs)).mpr (by linarith)⟩
private lemma add_box {x y a₁ a₂ b₁ b₂ : ℝ} (hx : Ivl a₁ x a₂) (hy : Ivl b₁ y b₂) :
    Ivl (a₁ + b₁) (x + y) (a₂ + b₂) := ⟨add_lt_add hx.1 hy.1, add_lt_add hx.2 hy.2⟩
private lemma sub_pos_box {x y a₁ a₂ b₁ b₂ : ℝ} (hx : Ivl a₁ x a₂) (hy : Ivl b₁ y b₂) :
    Ivl (a₁ - b₂) (x - y) (a₂ - b₁) := ⟨sub_lt_sub hx.1 hy.2, sub_lt_sub hx.2 hy.1⟩
private lemma csub_pos_box {y b₁ b₂ : ℝ} (c : ℝ) (hy : Ivl b₁ y b₂) :
    Ivl (c - b₂) (c - y) (c - b₁) := ⟨sub_lt_sub_left hy.2 c, sub_lt_sub_left hy.1 c⟩
private lemma sq_pos_box {x a₁ a₂ : ℝ} (hx : Ivl a₁ x a₂) (ha : 0 ≤ a₁ := by norm_num) :
    Ivl (a₁ ^ 2) (x ^ 2) (a₂ ^ 2) := by simpa [sq] using mul_pos_box hx hx ha ha
private lemma sq_neg_box {x a₁ a₂ : ℝ} (hx : Ivl a₁ x a₂) (ha : a₂ ≤ 0 := by norm_num) :
    Ivl (a₂ ^ 2) (x ^ 2) (a₁ ^ 2) := by simpa [sq] using mul_neg_box hx hx ha ha
private lemma linBox_pos {q t d a₁ a₂ t₁ t₂ d₁ d₂ : ℝ} (lo hi : ℝ) (hq : Ivl a₁ q a₂)
    (ht : Ivl t₁ t t₂) (hd : Ivl d₁ d d₂) (ht0 : 0 ≤ t₁ := by norm_num)
    (hd0 : 0 ≤ d₁ := by norm_num) (hlo : lo ≤ a₁ + t₁ * d₁ := by norm_num)
    (hhi : a₂ + t₂ * d₂ ≤ hi := by norm_num) : Ivl lo (q + t * d) hi :=
  have hm := mul_pos_box ht hd ht0 hd0; ⟨by linarith [hq.1, hm.1], by linarith [hq.2, hm.2]⟩
private lemma linBox_neg {q t d a₁ a₂ t₁ t₂ d₁ d₂ : ℝ} (lo hi : ℝ) (hq : Ivl a₁ q a₂)
    (ht : Ivl t₁ t t₂) (hd : Ivl d₁ d d₂) (ht0 : 0 ≤ t₁ := by norm_num)
    (hd0 : d₂ ≤ 0 := by norm_num) (hlo : lo ≤ a₁ + t₂ * d₁ := by norm_num)
    (hhi : a₂ + t₁ * d₂ ≤ hi := by norm_num) : Ivl lo (q + t * d) hi :=
  have hm := mul_pos_box ht ⟨neg_lt_neg hd.2, neg_lt_neg hd.1⟩ ht0 (neg_nonneg.mpr hd0)
  ⟨by linarith [hq.1, hm.2], by linarith [hq.2, hm.1]⟩
private lemma hne_coord {a b : EuclideanSpace ℝ (Fin 2)} (i : Fin 2) (h : a i ≠ b i) : a ≠ b :=
  fun he ↦ h (congr_arg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p i) he)
private lemma circleInter_coord (m₁ m₂ m₃ : ℝ) (P₁ P₂ B : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    launhardtCircleInter m₁ m₂ m₃ P₁ P₂ B i = launhardtAuxPoint m₁ m₂ m₃ P₁ P₂ i +
      launhardtCircleParam m₁ m₂ m₃ P₁ P₂ B * (B i - launhardtAuxPoint m₁ m₂ m₃ P₁ P₂ i) := by
  rw [launhardtCircleInter_def, AffineMap.lineMap_apply_module]; simp [smul_eq_mul]; ring
private lemma conj_planarCoord_im (W P₁ P₂ : EuclideanSpace ℝ (Fin 2)) :
    (planarToComplex (W - P₂) * starRingEnd ℂ (planarToComplex (P₁ - P₂))).im =
      (W 1 - P₂ 1) * (P₁ 0 - P₂ 0) - (W 0 - P₂ 0) * (P₁ 1 - P₂ 1) := by simp; ring

private lemma dist_launhardtCircumcenter_eq {m₁ m₂ m₃ : ℝ} (h : IsWeightTriangle m₁ m₂ m₃)
    (P₁ P₂ : EuclideanSpace ℝ (Fin 2)) :
    let O := launhardtCircumcenter m₁ m₂ m₃ P₁ P₂
    let R := (m₁ * m₂ / Real.sqrt (weightHeronK m₁ m₂ m₃)) * dist P₁ P₂
    dist P₁ O = R ∧ dist P₂ O = R ∧ dist (launhardtAuxPoint m₁ m₂ m₃ P₁ P₂) O = R := by
  intro O R; have hwt := (isWeightTriangle_iff m₁ m₂ m₃).mp h; set k := weightHeronK m₁ m₂ m₃
  have hk_pos := weightHeronK_pos h; have hk_ne := hk_pos.ne'; have hm3 := hwt.2.2.1.ne'
  have hsq_k : √k ^ 2 = k := Real.sq_sqrt hk_pos.le
  have hk_id : k + (m₁ ^ 2 + m₂ ^ 2 - m₃ ^ 2) ^ 2 = 4 * m₁ ^ 2 * m₂ ^ 2 := by
    have hk := weightHeronK_eq_sub_sq m₃ m₁ m₂; rw [weightHeronK_cyc m₃ m₁ m₂] at hk; nlinarith
  set a := (m₁ ^ 2 + m₂ ^ 2 - m₃ ^ 2) / (2 * √k)
  set z₁ := planarToComplex P₁; set z₂ := planarToComplex P₂
  have hO : planarToComplex O = (z₁ + z₂) / 2 + Complex.I * (a : ℂ) * (z₁ - z₂) := by
    dsimp [O]; rw [launhardtCircumcenter_def, planarToComplex.apply_symm_apply]
  have hR : R = ‖((m₁ * m₂ / √k : ℝ) : ℂ)‖ * ‖z₁ - z₂‖ := by
    dsimp [R]; rw [← dist_planarToComplex, dist_eq_norm, Complex.norm_of_nonneg
      (div_nonneg (mul_nonneg hwt.1.le hwt.2.1.le) (Real.sqrt_nonneg _))]
  have hsq1 : (1 / 2) ^ 2 + (-a) ^ 2 = (m₁ * m₂ / √k) ^ 2 := by
    dsimp [a]; simp only [neg_sq, div_pow, mul_pow, hsq_k]
    rw [div_add_div _ _ (by positivity) (by positivity), div_eq_div_iff (by positivity) hk_ne]
    linear_combination 4 * k * hk_id
  have hsq2 : ((m₁ ^ 2 - m₂ ^ 2) / (2 * m₃ ^ 2)) ^ 2 + (√k / (2 * m₃ ^ 2) - a) ^ 2 =
      (m₁ * m₂ / √k) ^ 2 := by
    rw [show √k / (2 * m₃ ^ 2) - a = (k - m₃ ^ 2 * (m₁ ^ 2 + m₂ ^ 2 - m₃ ^ 2)) /
        (2 * m₃ ^ 2 * √k) by dsimp [a]; rw [div_sub_div _ _ (by positivity) (by positivity),
        mul_left_comm (√k) 2 (√k), Real.mul_self_sqrt hk_pos.le]; ring]
    simp only [div_pow, mul_pow, hsq_k]; rw [div_add_div _ _ (by positivity) (by positivity),
      div_eq_div_iff (by positivity) hk_ne]
    linear_combination 4 * m₃ ^ 4 * k * (k + m₃ ^ 4) * hk_id
  have hpt (P : EuclideanSpace ℝ (Fin 2)) (x y : ℝ)
      (he : planarToComplex P - ((z₁ + z₂) / 2 + Complex.I * (a : ℂ) * (z₁ - z₂)) =
        ((x : ℂ) + Complex.I * (y : ℂ)) * (z₁ - z₂))
      (hsq : x ^ 2 + y ^ 2 = (m₁ * m₂ / √k) ^ 2) : dist P O = R := by
    rw [← dist_planarToComplex _ O, dist_eq_norm, hO, hR, he, norm_mul]; congr 1
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
      Complex.normSq_apply, Complex.normSq_apply]; simp; linarith
  refine ⟨hpt P₁ (1 / 2) (-a) (by push_cast; ring) hsq1, hpt P₂ (-1 / 2) (-a)
    (by push_cast; ring) (by linarith [hsq1]), hpt _ ((m₁^2 - m₂^2) / (2 * m₃^2))
    (√k / (2 * m₃^2) - a) (by rw [planarToComplex_launhardtAuxPoint hm3,
    launhardtAuxComplex_def]; push_cast; field_simp [Complex.ofReal_ne_zero.mpr hm3]; ring) hsq2⟩

private lemma sbtw_lineMap_local {a b : EuclideanSpace ℝ (Fin 2)} {t : ℝ} (hab : a ≠ b)
    (ht0 : 0 < t) (ht1 : t < 1) : Sbtw ℝ a (AffineMap.lineMap a b t) b :=
  have kill {c : ℝ} (hc : c ≠ 0) (he : c • (b - a) = 0) : False :=
    hab (sub_eq_zero.mp ((smul_eq_zero.mp he).resolve_left hc)).symm
  ⟨⟨t, ⟨ht0.le, ht1.le⟩, rfl⟩, fun h ↦ kill ht0.ne' (by rw [show t • (b - a) =
    AffineMap.lineMap a b t - a by rw [AffineMap.lineMap_apply_module]; module, h, sub_self]),
   fun h ↦ kill (sub_pos.mpr ht1).ne' (by rw [show (1 - t) • (b - a) =
    b - AffineMap.lineMap a b t by rw [AffineMap.lineMap_apply_module]; module, h, sub_self])⟩

private lemma launhardtCircleInter_spec {m₁ m₂ m₃ : ℝ} (h : IsWeightTriangle m₁ m₂ m₃)
    {P₁ P₂ B : EuclideanSpace ℝ (Fin 2)} (hP : P₁ ≠ P₂)
    (hB : launhardtAuxPoint m₁ m₂ m₃ P₁ P₂ ≠ B) (ht0 : 0 < launhardtCircleParam m₁ m₂ m₃ P₁ P₂ B)
    (ht1 : launhardtCircleParam m₁ m₂ m₃ P₁ P₂ B < 1)
    (him : (planarToComplex (launhardtCircleInter m₁ m₂ m₃ P₁ P₂ B - P₂) *
      starRingEnd ℂ (planarToComplex (P₁ - P₂))).im < 0) :
    let Q₁ := launhardtAuxPoint m₁ m₂ m₃ P₁ P₂; let W := launhardtCircleInter m₁ m₂ m₃ P₁ P₂ B
    Sbtw ℝ Q₁ W B ∧ Cospherical ({P₁, P₂, Q₁, W} : Set (EuclideanSpace ℝ (Fin 2))) ∧
      ∃ p, Sbtw ℝ Q₁ p W ∧ Sbtw ℝ P₁ p P₂ := by
  intro Q₁ W; have hwt := (isWeightTriangle_iff m₁ m₂ m₃).mp h
  set O := launhardtCircumcenter m₁ m₂ m₃ P₁ P₂; set t := launhardtCircleParam m₁ m₂ m₃ P₁ P₂ B
  set R := (m₁ * m₂ / Real.sqrt (weightHeronK m₁ m₂ m₃)) * dist P₁ P₂
  obtain ⟨_, hO2, hOQ⟩ := dist_launhardtCircumcenter_eq h P₁ P₂
  have hOW : dist W O = R := by
    have hWO : W - O = (Q₁ - O) + t • (B - Q₁) := by
      dsimp [W]; rw [launhardtCircleInter_def, AffineMap.lineMap_apply_module]; module
    have htp : t * ‖B - Q₁‖ ^ 2 = 2 * ⟪O - Q₁, B - Q₁⟫ := by
      dsimp [t, O, Q₁]; rw [launhardtCircleParam_def]; field_simp [sub_ne_zero.mpr hB.symm]
    rw [dist_eq_norm, ← sq_eq_sq₀ (norm_nonneg _) (by dsimp [R]; rw [← hOQ]; exact dist_nonneg),
      hWO, norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, ← dist_eq_norm, hOQ,
      real_inner_smul_right, show Q₁ - O = -(O - Q₁) by abel, inner_neg_left,
      show t ^ 2 * ‖B - Q₁‖ ^ 2 = t * (t * ‖B - Q₁‖ ^ 2) by ring, htp]; ring
  have hsbtw := sbtw_lineMap_local hB ht0 ht1
  set d := planarToComplex (P₁ - P₂); set D := ‖P₁ - P₂‖ ^ 2
  have hD_pos : 0 < D := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hP))
  set uQ := planarToComplex (Q₁ - P₂) * starRingEnd ℂ d
  set uW := planarToComplex (W - P₂) * starRingEnd ℂ d
  have hd_conj : d * starRingEnd ℂ d = (D : ℂ) := by
    rw [Complex.mul_conj']; dsimp [d, D]; rw [norm_planarToComplex]; push_cast; rfl
  have huQ_im : 0 < uQ.im := by
    have hk := weightHeronK_pos h; have hm3 := hwt.2.2.1.ne'
    rw [show uQ.im = √(weightHeronK m₁ m₂ m₃) / (2 * m₃ ^ 2) * D by
      dsimp [uQ, d, D]; rw [conj_planarCoord_im, EuclideanSpace.norm_sq_eq]
      simp only [Fin.sum_univ_two, PiLp.sub_apply, Real.norm_eq_abs, sq_abs, Q₁,
        launhardtAuxPoint_def, planarCoord_zero, planarCoord_one]; field_simp; ring]; positivity
  set a := (m₁ ^ 2 + m₂ ^ 2 - m₃ ^ 2) / (2 * √(weightHeronK m₁ m₂ m₃))
  have hcirc_id (X : EuclideanSpace ℝ (Fin 2)) (hXO : dist X O = R) :
      let u := planarToComplex (X - P₂) * starRingEnd ℂ d
      u.re ^ 2 + u.im ^ 2 - D * u.re - 2 * D * a * u.im = 0 := by
    intro u; set c : ℂ := (((1 / 2 : ℝ) : ℂ) + Complex.I * (a : ℂ)) * (D : ℂ)
    have hO : planarToComplex (O - P₂) * starRingEnd ℂ d = c := by
      rw [map_sub, show planarToComplex O - planarToComplex P₂ = (((1/2 : ℝ) : ℂ) +
          Complex.I * (a : ℂ)) * d by dsimp [O, d, a]; rw [launhardtCircumcenter_def,
          planarToComplex.apply_symm_apply, map_sub]; push_cast; ring, mul_assoc, hd_conj]
    have h1 : ‖u - c‖ ^ 2 = ‖-c‖ ^ 2 := by
      rw [show u - c = planarToComplex (X - O) * starRingEnd ℂ d by
            rw [← hO, ← sub_mul, ← map_sub]; congr 2; abel,
          show -c = planarToComplex (P₂ - O) * starRingEnd ℂ d by
            rw [← hO, ← neg_mul, ← map_neg]; congr 2; abel, norm_mul, norm_mul, mul_pow,
          mul_pow, norm_planarToComplex, norm_planarToComplex, ← dist_eq_norm, ← dist_eq_norm,
          hXO, hO2]
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply] at h1
    simp [c] at h1; linarith
  have hrel : uQ.im * (uW.re ^ 2 + uW.im ^ 2 - D * uW.re) -
      uW.im * (uQ.re ^ 2 + uQ.im ^ 2 - D * uQ.re) = 0 := by
    linear_combination uQ.im * hcirc_id W hOW - uW.im * hcirc_id Q₁ hOQ
  have huW_im : uW.im < 0 := him; have huW_ne : uW.im ≠ 0 := huW_im.ne
  have hpos (c r : ℝ) (hr : D * r = uQ.im * ((c - uW.re) ^ 2 + uW.im ^ 2) +
      (-uW.im) * ((c - uQ.re) ^ 2 + uQ.im ^ 2)) : 0 < r := pos_of_mul_pos_right
    (hr.symm ▸ add_pos (mul_pos huQ_im (by positivity))
      (mul_pos (neg_pos.mpr huW_im) (by positivity))) hD_pos.le
  have hnum_pos : 0 < uQ.im * uW.re - uW.im * uQ.re := hpos 0 _ (by linear_combination -hrel)
  have hnum_lt : uQ.im * uW.re - uW.im * uQ.re < D * (uQ.im - uW.im) :=
    sub_pos.mp (hpos D _ (by linear_combination -hrel))
  set s := uQ.im / (uQ.im - uW.im)
  set r := (uQ.im * uW.re - uW.im * uQ.re) / (D * (uQ.im - uW.im))
  have hp_line : AffineMap.lineMap Q₁ W s = AffineMap.lineMap P₂ P₁ r := by
    apply planarToComplex.injective; rw [← sub_eq_zero, ← map_sub]
    apply mul_right_cancel₀ (star_ne_zero.mpr
      (planarToComplex.map_ne_zero_iff.mpr (sub_ne_zero.mpr hP) : d ≠ 0))
    have hu : ((1 - s : ℝ) : ℂ) * uQ + (s : ℂ) * uW - (r : ℂ) * (D : ℂ) = 0 := by
      apply Complex.ext <;> simp only [Complex.sub_re, Complex.sub_im, Complex.add_re,
        Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.zero_re, Complex.zero_im] <;> (dsimp [s, r]; field_simp [hD_pos.ne',
        (show uQ.im - uW.im ≠ 0 by linarith)]; ring)
    rw [zero_mul, ← hu, show AffineMap.lineMap Q₁ W s - AffineMap.lineMap P₂ P₁ r =
        ((1 - s) • (Q₁ - P₂) + s • (W - P₂)) - r • (P₁ - P₂) by
      simp only [AffineMap.lineMap_apply_module]; module]
    dsimp [uQ, uW]; rw [← hd_conj]; dsimp [d]; simp only [map_sub, map_add, map_smul,
      Complex.real_smul]; ring
  have hden : 0 < D * (uQ.im - uW.im) := mul_pos hD_pos (by linarith)
  exact ⟨hsbtw, ⟨O, R, fun x hx ↦ by rcases hx with rfl | rfl | rfl | rfl <;> assumption⟩,
    AffineMap.lineMap Q₁ W s, sbtw_lineMap_local hsbtw.left_ne (div_pos huQ_im (by linarith))
      ((div_lt_one (by linarith)).mpr (by linarith)), hp_line ▸ (sbtw_lineMap_local hP.symm
      (div_pos hnum_pos hden) ((div_lt_one hden).mpr hnum_lt)).symm⟩

private lemma sbtw_lineMap_lt {a b : EuclideanSpace ℝ (Fin 2)} {t₁ t₂ : ℝ} (hab : a ≠ b)
    (ht1 : 0 < t₁) (ht12 : t₁ < t₂) (ht2 : t₂ < 1) :
    Sbtw ℝ a (AffineMap.lineMap a b t₁) (AffineMap.lineMap a b t₂) ∧
      Sbtw ℝ (AffineMap.lineMap a b t₁) (AffineMap.lineMap a b t₂) b :=
  have ht2p := ht1.trans ht12; have h1t : 0 < 1 - t₁ := by linarith
  ⟨(by ext i; simp [AffineMap.lineMap_apply_module]; field_simp [ht2p.ne']; ring :
      AffineMap.lineMap a (AffineMap.lineMap a b t₂) (t₁ / t₂) = AffineMap.lineMap a b t₁) ▸
    sbtw_lineMap_local (sbtw_lineMap_local hab ht2p ht2).left_ne (div_pos ht1 ht2p)
      ((div_lt_one ht2p).mpr ht12),
   (by ext i; simp [AffineMap.lineMap_apply_module]; field_simp [h1t.ne']; ring :
      AffineMap.lineMap (AffineMap.lineMap a b t₁) b ((t₂ - t₁) / (1 - t₁)) =
        AffineMap.lineMap a b t₂) ▸ sbtw_lineMap_local (sbtw_lineMap_local hab ht1
      (ht12.trans ht2)).ne_right (div_pos (sub_pos.mpr ht12) h1t)
      ((div_lt_one h1t).mpr (by linarith))⟩

private lemma launhardtCircumcenter_coord (m₁ m₂ m₃ : ℝ) (P₁ P₂ : EuclideanSpace ℝ (Fin 2)) :
    let a := (m₁ ^ 2 + m₂ ^ 2 - m₃ ^ 2) / (2 * Real.sqrt (weightHeronK m₁ m₂ m₃))
    (launhardtCircumcenter m₁ m₂ m₃ P₁ P₂) 0 = (P₁ 0 + P₂ 0) / 2 - a * (P₁ 1 - P₂ 1) ∧
    (launhardtCircumcenter m₁ m₂ m₃ P₁ P₂) 1 = (P₁ 1 + P₂ 1) / 2 + a * (P₁ 0 - P₂ 0) := by
  intro a; rw [launhardtCircumcenter_def]; constructor <;> (
    simp only [planarToComplex_apply, planarToComplex_symm_apply_zero,
      planarToComplex_symm_apply_one, Complex.add_re, Complex.add_im, Complex.sub_re,
      Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.div_ofNat_re,
      Complex.div_ofNat_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    dsimp [a]; ring)

private lemma launhardtCircleParam_coord (m₁ m₂ m₃ : ℝ) (P₁ P₂ B : EuclideanSpace ℝ (Fin 2)) :
    let Q := launhardtAuxPoint m₁ m₂ m₃ P₁ P₂; let O := launhardtCircumcenter m₁ m₂ m₃ P₁ P₂
    launhardtCircleParam m₁ m₂ m₃ P₁ P₂ B = 2 * ((O 0 - Q 0) * (B 0 - Q 0) +
      (O 1 - Q 1) * (B 1 - Q 1)) / ((B 0 - Q 0) ^ 2 + (B 1 - Q 1) ^ 2) := by
  intro Q O; change 2 * ⟪O - Q, B - Q⟫ / ‖B - Q‖ ^ 2 = _
  rw [EuclideanSpace.inner_eq_star_dotProduct, ← dist_eq_norm]
  conv_lhs => rw [← planarCoord_eta B, ← planarCoord_eta Q]
  rw [dist_planarCoord, Real.sq_sqrt (by positivity)]; simp [dotProduct]; ring

private lemma circleParam_box {m₁ m₂ m₃ : ℝ} {P₁ P₂ B Q O : EuclideanSpace ℝ (Fin 2)}
    (hQ : Q = launhardtAuxPoint m₁ m₂ m₃ P₁ P₂) (hO : O = launhardtCircumcenter m₁ m₂ m₃ P₁ P₂)
    {nx₁ nx₂ ny₁ ny₂ d₁ d₂ : ℝ} (lo hi : ℝ)
    (hx : Ivl nx₁ ((O 0 - Q 0) * (B 0 - Q 0)) nx₂) (hy : Ivl ny₁ ((O 1 - Q 1) * (B 1 - Q 1)) ny₂)
    (hd : Ivl d₁ ((B 0 - Q 0) ^ 2 + (B 1 - Q 1) ^ 2) d₂) (hd0 : 0 < d₁ := by norm_num)
    (hn : 0 ≤ nx₁ + ny₁ := by norm_num) (hlo : lo ≤ 2 * (nx₁ + ny₁) / d₂ := by norm_num)
    (hhi : 2 * (nx₂ + ny₂) / d₁ ≤ hi := by norm_num) :
    Ivl lo (launhardtCircleParam m₁ m₂ m₃ P₁ P₂ B) hi := by
  subst hQ hO; rw [launhardtCircleParam_coord]
  have hnum := add_box hx hy; have hD := hd0.trans hd.1
  exact ⟨hlo.trans_lt ((div_lt_div_iff₀ (hD.trans hd.2) hD).mpr (by nlinarith [hnum.1, hd.2, hD,
    hn])), ((div_lt_div_iff₀ hD hd0).mpr (by nlinarith [hnum.1, hnum.2, hd.1, hd0,
    hn])).trans_le hhi⟩

/-! ### Example `\label{Exft0}`: 3-Terminal Unifacility Weber Problem -/

/-- Terminal `P₁ = (2, 6)` of Example `Exft0`. -/
noncomputable def exft0P1 : EuclideanSpace ℝ (Fin 2) := planarCoord 2 6
/-- Terminal `P₂ = (1, 1)` of Example `Exft0`. -/
noncomputable def exft0P2 : EuclideanSpace ℝ (Fin 2) := planarCoord 1 1
/-- Terminal `P₃ = (5, 1)` of Example `Exft0`. -/
noncomputable def exft0P3 : EuclideanSpace ℝ (Fin 2) := planarCoord 5 1
/-- Launhardt auxiliary point `Q₁` of Example `Exft0`. -/
noncomputable def exft0Q1 : EuclideanSpace ℝ (Fin 2) := launhardtAuxPoint 2 3 4 exft0P1 exft0P2
/-- Optimal facility `W*` of Example `Exft0` on segment `Q₁ P₃` and circumcircle `P₁ P₂ Q₁`. -/
noncomputable def exft0W : EuclideanSpace ℝ (Fin 2) :=
  launhardtCircleInter 2 3 4 exft0P1 exft0P2 exft0P3
theorem exft0P1_def : exft0P1 = planarCoord 2 6 := by rfl
theorem exft0P2_def : exft0P2 = planarCoord 1 1 := by rfl
theorem exft0P3_def : exft0P3 = planarCoord 5 1 := by rfl
theorem exft0Q1_def : exft0Q1 = launhardtAuxPoint 2 3 4 exft0P1 exft0P2 := by rfl
theorem exft0W_def : exft0W = launhardtCircleInter 2 3 4 exft0P1 exft0P2 exft0P3 := by rfl
theorem exft0_isWeightTriangle : IsWeightTriangle 2 3 4 := by rw [isWeightTriangle_iff]; norm_num
theorem exft0_weightHeronK : weightHeronK 2 3 4 = 135 := by rw [weightHeronK_def]; norm_num
private lemma exft0_sqrt15_bounds :
    Ivl (38729833 / 10000000) (Real.sqrt 15) (38729834 / 10000000) := sqrt_rat_bounds
private lemma exft0_hk : Real.sqrt (weightHeronK 2 3 4) = 3 * Real.sqrt 15 := by
  rw [exft0_weightHeronK, show (135 : ℝ) = 3^2 * 15 by norm_num, sqrt_mul_sq _ _ (by norm_num)]

/-- Exact Cartesian coordinates of `Q₁` in Example `Exft0`. -/
theorem exft0Q1_eq_coord : exft0Q1 =
    planarCoord (43 / 32 - 15 * Real.sqrt 15 / 32) (87 / 32 + 3 * Real.sqrt 15 / 32) := by
  rw [exft0Q1_def, launhardtAuxPoint_def, exft0P1_def, exft0P2_def, exft0_hk]
  simp only [planarCoord_zero, planarCoord_one]; congr 1 <;> ring

private lemma exft0_circleParam_eq : launhardtCircleParam 2 3 4 exft0P1 exft0P2 exft0P3 =
    -1063 / 1433 + 1712 * Real.sqrt 15 / 4299 := by
  have h15_sq : √15 ^ 2 = 15 := Real.sq_sqrt (by norm_num)
  have hOc := launhardtCircumcenter_coord 2 3 4 exft0P1 exft0P2; dsimp only at hOc
  rw [exft0_hk, show ((2:ℝ)^2 + 3^2 - 4^2) / (2 * (3 * √15)) = -√15 / 30 by
    rw [div_eq_iff (by positivity)]; linear_combination h15_sq / 5] at hOc
  have hp := launhardtCircleParam_coord 2 3 4 exft0P1 exft0P2 exft0P3; dsimp only at hp
  rw [← exft0Q1_def, exft0Q1_eq_coord, hOc.1, hOc.2] at hp
  conv_rhs at hp => simp [exft0P1_def, exft0P2_def, exft0P3_def]
  rw [hp, show (5 - (43 / 32 - 15 * √15 / 32)) ^ 2 + (1 - (87 / 32 + 3 * √15 / 32)) ^ 2 =
    (79 + 15 * √15) / 4 by nlinarith [h15_sq], div_eq_iff (by positivity)]; nlinarith [h15_sq]

/-- Exact Cartesian coordinates of `W*` in Example `Exft0`. -/
theorem exft0W_eq_coord : exft0W = planarCoord (4103 / 2866 + 1833 * Real.sqrt 15 / 2866)
    (9841 / 2866 - 4481 * Real.sqrt 15 / 8598) := by
  rw [exft0W_def, launhardtCircleInter_def, AffineMap.lineMap_apply_module, ← exft0Q1_def,
    exft0_circleParam_eq, exft0Q1_eq_coord, exft0P3_def]
  ext i; fin_cases i <;> simp [smul_eq_mul] <;>
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 15)]

/-- Pick geometry for Example `Exft0`: `Sbtw ℝ Q₁ W* P₃`, concyclicity of `{P₁, P₂, Q₁, W*}`,
    and strictly intersecting diagonals `Q₁ W*` and `P₁ P₂`. -/
theorem exft0_pick_geometry : Sbtw ℝ exft0Q1 exft0W exft0P3 ∧
    Cospherical ({exft0P1, exft0P2, exft0Q1, exft0W} : Set (EuclideanSpace ℝ (Fin 2))) ∧
    ∃ p, Sbtw ℝ exft0Q1 p exft0W ∧ Sbtw ℝ exft0P1 p exft0P2 :=
  have h15 := exft0_sqrt15_bounds
  launhardtCircleInter_spec exft0_isWeightTriangle
    (hne_coord 0 (by rw [exft0P1_def, exft0P2_def]; simp))
    (hne_coord 0 (by rw [← exft0Q1_def, exft0Q1_eq_coord, exft0P3_def]; simp; linarith [h15.1]))
    (by rw [exft0_circleParam_eq]; linarith [h15.1])
    (by rw [exft0_circleParam_eq]; linarith [h15.2])
    (by rw [conj_planarCoord_im, ← exft0W_def, exft0W_eq_coord, exft0P1_def, exft0P2_def]
        simp; linarith [h15.1])

/-- Global optimality and minimal cost identities for Example `Exft0`. -/
theorem exft0_global_min_and_cost :
    unifacilityWeberCost ![2, 3, 4] ![exft0P1, exft0P2, exft0P3] exft0W =
        4 * dist exft0P3 exft0Q1 ∧
      unifacilityWeberCost ![2, 3, 4] ![exft0P1, exft0P2, exft0P3] exft0W =
        2 * Real.sqrt (79 + 15 * Real.sqrt 15) ∧
      unifacilityWeberCost ![2, 3, 4] ![exft0P1, exft0P2, exft0P3] exft0W =
        ‖(4 : ℂ) * planarToComplex exft0P3 + (3 : ℂ) * planarToComplex exft0P2 *
            (Real.cos (Real.pi - (weightAngles 2 3 4).1) +
              Complex.I * Real.sin (Real.pi - (weightAngles 2 3 4).1)) +
          (2 : ℂ) * planarToComplex exft0P1 *
            (Real.cos (2 * Real.pi - (weightAngles 2 3 4).1 - (weightAngles 2 3 4).2.2) +
              Complex.I *
                Real.sin (2 * Real.pi - (weightAngles 2 3 4).1 - (weightAngles 2 3 4).2.2))‖ ∧
      ∀ W' : EuclideanSpace ℝ (Fin 2),
        unifacilityWeberCost ![2, 3, 4] ![exft0P1, exft0P2, exft0P3] exft0W ≤
          unifacilityWeberCost ![2, 3, 4] ![exft0P1, exft0P2, exft0P3] W' := by
  obtain ⟨hsbtw, hcosph, p, hQW, hPP⟩ := exft0_pick_geometry
  obtain ⟨hcost, hmin⟩ := unifacilityWeberCost_three_min_of_cospherical exft0_isWeightTriangle
    hsbtw.wbtw hcosph hQW hPP
  refine ⟨hcost, hcost.trans ?_, hcost ▸ launhardt_three_cost_eq_norm_trig
    exft0_isWeightTriangle _ _ _, hmin⟩
  rw [exft0P3_def, ← exft0Q1_def, exft0Q1_eq_coord, dist_planarCoord,
    show (5 - (43 / 32 - 15 * √15 / 32)) ^ 2 + (1 - (87 / 32 + 3 * √15 / 32)) ^ 2 =
      (79 + 15 * √15) / 2 ^ 2 by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 15)],
    Real.sqrt_div (by positivity), Real.sqrt_sq (by norm_num)]; ring

/-- Equilibrium terminal angles `π - αᵢ` and complex force/cost identities for Example `Exft0`. -/
theorem exft0_equilibrium_angles :
    let α := weightAngles 2 3 4
    (∠ exft0P1 exft0W exft0P2 = Real.pi - α.2.2 ∧
      ∠ exft0P1 exft0W exft0P3 = Real.pi - α.2.1 ∧
      ∠ exft0P2 exft0W exft0P3 = Real.pi - α.1) ∧
    (let pos := Sum.elim ![exft0P1, exft0P2, exft0P3] (fun _ : Unit ↦ exft0W)
     let U : Fin 3 → ℂ := fun j ↦ ((clockwiseAngle (planarCoord 1 0)
       (weberUnitDir pos (Sum.inr ()) (Sum.inl j))).toCircle : ℂ)
     (∑ j : Fin 3, ((![2, 3, 4] : Fin 3 → ℝ) j : ℂ) * U j = 0) ∧
     unifacilityWeberCost ![2, 3, 4] ![exft0P1, exft0P2, exft0P3] exft0W =
       ‖∑ j : Fin 3, ((![2, 3, 4] : Fin 3 → ℝ) j : ℂ) *
         planarToComplex (![exft0P1, exft0P2, exft0P3] j) * U j‖) := by
  classical
  have h15 := exft0_sqrt15_bounds
  have hWj : ∀ j : Fin 3, exft0W ≠ ![exft0P1, exft0P2, exft0P3] j := fun j ↦ hne_coord 0 (by
    fin_cases j <;> simp [exft0W_eq_coord, exft0P1_def, exft0P2_def, exft0P3_def] <;>
      linarith [h15.1, h15.2])
  have hloc : IsLocalMin _ exft0W := Filter.Eventually.of_forall exft0_global_min_and_cost.2.2.2
  have hm : ∀ j : Fin 3, 0 < (![2, 3, 4] : Fin 3 → ℝ) j := fun j ↦ by fin_cases j <;> norm_num
  obtain ⟨heq, _⟩ := unifacility_isEquilibriumWeberNetwork_of_isLocalMin _ _ _ hm hWj hloc
  obtain ⟨hsum0, hc1, _⟩ := unifacility_cost_eq_norm_sum (ref := planarCoord 1 0) _ _ _ hm hWj
    hloc (by rw [norm_planarCoord]; norm_num)
  have hbal := ((isEquilibriumWeberNetwork_iff_degree _ _ _).mp heq).2.2.2 ()
  rw [show (unifacilityStarGraph 3).neighborFinset (Sum.inr ()) = {Sum.inl 0, Sum.inl 1,
      Sum.inl 2} by ext v; rcases v with j | ⟨⟩ <;> [fin_cases j <;> simp; simp]] at hbal
  exact ⟨pick_cherry_angles_of_equilibrium exft0_isWeightTriangle (hWj 0) (hWj 1) (hWj 2)
    (by simpa [weberUnitDir_def, add_assoc, Fin.reduceEq] using hbal), hsum0, hc1⟩

/-! ### Graph Tree Helpers and Example `\label{ExWeber4}` -/

private def weberTreeGraph {V : Type*} (E : Finset (Sym2 V)) : SimpleGraph V where
  Adj u v := u ≠ v ∧ s(u, v) ∈ E
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, Sym2.eq_swap ▸ h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

private lemma networkCost_weberTreeGraph {V : Type*} [Fintype V]
    (E : Finset (Sym2 V)) (hnd : ∀ u, s(u, u) ∉ E)
    (w : Sym2 V → ℝ) (pos : V → EuclideanSpace ℝ (Fin 2)) :
    networkCost (weberTreeGraph E) w pos = ∑ e ∈ E,
      w e * Sym2.lift ⟨fun u v ↦ dist (pos u) (pos v), fun _ _ ↦ dist_comm _ _⟩ e := by
  classical
  rw [networkCost_def, show (weberTreeGraph E).edgeFinset = E by ext e; induction e using Sym2.ind
    with | _ u v => rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]; exact ⟨And.right,
      fun h ↦ ⟨fun he ↦ hnd v (he ▸ h), h⟩⟩]

private lemma weberTreeGraph_isEquilibriumWeberNetwork {n ℓ : ℕ}
    (E : Finset (Sym2 (Fin n ⊕ Fin ℓ))) (w : Sym2 (Fin n ⊕ Fin ℓ) → ℝ)
    (P : Fin n → EuclideanSpace ℝ (Fin 2)) (W : Fin ℓ → EuclideanSpace ℝ (Fin 2))
    (nbr : Fin n → Fin ℓ) (hnbr : ∀ j v, s(Sum.inl j, v) ∈ E ↔ v = Sum.inr (nbr j))
    (hw : ∀ e ∈ E, 0 < w e) (hne : ∀ e ∈ E,
      Sym2.lift ⟨fun u v ↦ Sum.elim P W u ≠ Sum.elim P W v, fun _ _ ↦ propext ne_comm⟩ e)
    (hmin : ∀ W' : Fin ℓ → EuclideanSpace ℝ (Fin 2), networkCost (weberTreeGraph E) w
      (Sum.elim P W) ≤ networkCost (weberTreeGraph E) w (Sum.elim P W')) :
    IsEquilibriumWeberNetwork (weberTreeGraph E) w (Sum.elim P W) := by
  classical
  refine (isEquilibriumWeberNetwork_iff_degree (weberTreeGraph E) w _).mpr ⟨fun j ↦ ?_,
    fun _ _ huv ↦ hw _ huv.2, fun u v huv ↦ by simpa using hne s(u, v) huv.2, fun s ↦
    facility_equilibrium_of_isLocalMin _ _ _ s (Filter.Eventually.of_forall fun x ↦ by
      dsimp only; rw [Function.update_eq_self, show Function.update (Sum.elim P W) (Sum.inr s) x =
        Sum.elim P (Function.update W s x) by ext u; rcases u with k | r <;> simp]
      exact hmin _) fun v hv ↦ by
      simpa using hne s(Sum.inr s, v) (((weberTreeGraph E).mem_neighborFinset _ _).mp hv).2⟩
  have hnf : (weberTreeGraph E).neighborFinset (Sum.inl j) = {Sum.inr (nbr j)} := by
    ext v; rw [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
    exact ⟨fun h ↦ (hnbr j v).mp h.2, fun h ↦ ⟨h ▸ Sum.inl_ne_inr, (hnbr j v).mpr h⟩⟩
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hnf, Finset.card_singleton]

private def bifacilityEdges : Finset (Sym2 (Fin 4 ⊕ Fin 2)) :=
  {s(Sum.inl 0, Sum.inr 0), s(Sum.inl 1, Sum.inr 0), s(Sum.inl 2, Sum.inr 1),
    s(Sum.inl 3, Sum.inr 1), s(Sum.inr 0, Sum.inr 1)}

/-- Tree graph on `Fin 4 ⊕ Fin 2` for the 4-terminal bifacility topology (`\label{F_Weber}`). -/
def bifacilityGraph : SimpleGraph (Fin 4 ⊕ Fin 2) := weberTreeGraph bifacilityEdges

/-- Symmetric edge-weight assignment `(m₁, m₂, m₃, m₄, m)` on `bifacilityGraph`. -/
def bifacilityEdgeWeight (m₁ m₂ m₃ m₄ m : ℝ) (e : Sym2 (Fin 4 ⊕ Fin 2)) : ℝ :=
  if e = s(Sum.inl 0, Sum.inr 0) then m₁ else if e = s(Sum.inl 1, Sum.inr 0) then m₂
  else if e = s(Sum.inl 2, Sum.inr 1) then m₃ else if e = s(Sum.inl 3, Sum.inr 1) then m₄
  else if e = s(Sum.inr 0, Sum.inr 1) then m else 0

theorem networkCost_bifacilityGraph (m₁ m₂ m₃ m₄ m : ℝ)
    (P₁ P₂ P₃ P₄ W₁ W₂ : EuclideanSpace ℝ (Fin 2)) :
    networkCost bifacilityGraph (bifacilityEdgeWeight m₁ m₂ m₃ m₄ m)
      (Sum.elim ![P₁, P₂, P₃, P₄] ![W₁, W₂]) =
      bifacilityWeberCost m₁ m₂ m₃ m₄ m P₁ P₂ P₃ P₄ W₁ W₂ := by
  classical
  rw [bifacilityGraph, networkCost_weberTreeGraph bifacilityEdges (fun u h ↦ by
      rcases u with j | s <;> [skip; fin_cases s] <;> simp [bifacilityEdges] at h),
    bifacilityWeberCost_def]; simp [bifacilityEdges, bifacilityEdgeWeight, dist_comm P₁ W₁,
    dist_comm P₂ W₁, dist_comm P₃ W₂, dist_comm P₄ W₂]; ring

/-- Terminal `P₁ = (1, 5)` of Example `ExWeber4`. -/
noncomputable def exWeber4P1 : EuclideanSpace ℝ (Fin 2) := planarCoord 1 5
/-- Terminal `P₂ = (2, 1)` of Example `ExWeber4`. -/
noncomputable def exWeber4P2 : EuclideanSpace ℝ (Fin 2) := planarCoord 2 1
/-- Terminal `P₃ = (7, 2)` of Example `ExWeber4`. -/
noncomputable def exWeber4P3 : EuclideanSpace ℝ (Fin 2) := planarCoord 7 2
/-- Terminal `P₄ = (6, 7)` of Example `ExWeber4`. -/
noncomputable def exWeber4P4 : EuclideanSpace ℝ (Fin 2) := planarCoord 6 7
/-- First Launhardt auxiliary point `Q₁` of Example `ExWeber4`. -/
noncomputable def exWeber4Q1 : EuclideanSpace ℝ (Fin 2) :=
  launhardtAuxPoint 3 2 4 exWeber4P1 exWeber4P2
/-- Second Launhardt auxiliary point `Q₂` of Example `ExWeber4`. -/
noncomputable def exWeber4Q2 : EuclideanSpace ℝ (Fin 2) :=
  launhardtAuxPoint 3 4 4 exWeber4P3 exWeber4P4
/-- Common radical denominator `22049 + 2085√15 + 945√33 + 2559√55` in Example `ExWeber4`. -/
noncomputable def exWeber4Denom : ℝ :=
  22049 + 2085 * Real.sqrt 15 + 945 * Real.sqrt 33 + 2559 * Real.sqrt 55
/-- Optimal first facility `W₁` of Example `ExWeber4` (lines 620–623). -/
noncomputable def exWeber4W1 : EuclideanSpace ℝ (Fin 2) := planarCoord
  ((2266800 + 772027 * Real.sqrt 15 + 453552 * Real.sqrt 33 + 246177 * Real.sqrt 55) /
    (48 * exWeber4Denom))
  ((1379951 + 201984 * Real.sqrt 15 + 97279 * Real.sqrt 33 + 154368 * Real.sqrt 55) /
    (16 * exWeber4Denom))
/-- Optimal second facility `W₂` of Example `ExWeber4` (corrected `7187445√33`, lines 625–628). -/
noncomputable def exWeber4W2 : EuclideanSpace ℝ (Fin 2) := planarCoord
  ((188467345 + 18613485 * Real.sqrt 15 + 7149825 * Real.sqrt 33 + 20949207 * Real.sqrt 55) /
    (1760 * exWeber4Denom))
  ((188346565 + 19265895 * Real.sqrt 15 + 20525157 * Real.sqrt 55 + 7187445 * Real.sqrt 33) /
    (1760 * exWeber4Denom))
/-- Printed `W₂` on line 626 of `arXiv:2102.03303v1` (`7187445√11` for `7187445√33`). -/
noncomputable def exWeber4PrintedW2 : EuclideanSpace ℝ (Fin 2) := planarCoord
  ((188467345 + 18613485 * Real.sqrt 15 + 7149825 * Real.sqrt 33 + 20949207 * Real.sqrt 55) /
    (1760 * exWeber4Denom))
  ((188346565 + 19265895 * Real.sqrt 15 + 20525157 * Real.sqrt 55 + 7187445 * Real.sqrt 11) /
    (1760 * exWeber4Denom))
theorem exWeber4P1_def : exWeber4P1 = planarCoord 1 5 := by rfl
theorem exWeber4P2_def : exWeber4P2 = planarCoord 2 1 := by rfl
theorem exWeber4P3_def : exWeber4P3 = planarCoord 7 2 := by rfl
theorem exWeber4P4_def : exWeber4P4 = planarCoord 6 7 := by rfl
theorem exWeber4Q1_def : exWeber4Q1 = launhardtAuxPoint 3 2 4 exWeber4P1 exWeber4P2 := by rfl
theorem exWeber4Q2_def : exWeber4Q2 = launhardtAuxPoint 3 4 4 exWeber4P3 exWeber4P4 := by rfl
theorem exWeber4Denom_def : exWeber4Denom = 22049 + 2085 * √15 + 945 * √33 + 2559 * √55 := by rfl
theorem exWeber4W1_def : exWeber4W1 = planarCoord
    ((2266800 + 772027 * √15 + 453552 * √33 + 246177 * √55) / (48 * exWeber4Denom))
    ((1379951 + 201984 * √15 + 97279 * √33 + 154368 * √55) / (16 * exWeber4Denom)) := by rfl
theorem exWeber4W2_def : exWeber4W2 = planarCoord
    ((188467345 + 18613485*√15 + 7149825*√33 + 20949207*√55) / (1760 * exWeber4Denom))
    ((188346565 + 19265895*√15 + 20525157*√55 + 7187445*√33) / (1760*exWeber4Denom)) := by rfl
theorem exWeber4PrintedW2_def : exWeber4PrintedW2 = planarCoord
    ((188467345 + 18613485*√15 + 7149825*√33 + 20949207*√55) / (1760 * exWeber4Denom))
    ((188346565 + 19265895*√15 + 20525157*√55 + 7187445*√11) / (1760*exWeber4Denom)) := by rfl
theorem exWeber4_isWeightTriangle_left : IsWeightTriangle 3 2 4 := by
  rw [isWeightTriangle_iff]; norm_num
theorem exWeber4_isWeightTriangle_right : IsWeightTriangle 3 4 4 := by
  rw [isWeightTriangle_iff]; norm_num
theorem exWeber4_weightHeronK : weightHeronK 3 2 4 = 135 ∧ weightHeronK 3 4 4 = 495 := by
  rw [weightHeronK_def, weightHeronK_def]; norm_num
private lemma exWeber4_sqrt_identities : √15^2 = 15 ∧ √33^2 = 33 ∧ √55^2 = 55 ∧
    √15 * √55 = 5 * √33 ∧ √15 * √33 = 3 * √55 ∧ √55 * √33 = 11 * √15 :=
  have sm {a b c d : ℝ} (ha : 0 ≤ a := by norm_num) (hc : 0 ≤ c := by norm_num)
      (h : a * b = c ^ 2 * d) : √a * √b = c * √d :=
    (Real.sqrt_mul ha b).symm ▸ h ▸ sqrt_mul_sq c d hc
  ⟨Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num),
    sm (h := by norm_num), sm (h := by norm_num), sm (h := by norm_num)⟩
private lemma exWeber4_sqrt_bounds :
    Ivl (38729833 / 10000000) (Real.sqrt 15) (38729834 / 10000000) ∧
    Ivl (57445626 / 10000000) (Real.sqrt 33) (57445627 / 10000000) ∧
    Ivl (74161984 / 10000000) (Real.sqrt 55) (74161985 / 10000000) ∧
    Ivl (33166247 / 10000000) (Real.sqrt 11) (33166248 / 10000000) :=
  ⟨exft0_sqrt15_bounds, sqrt_rat_bounds, sqrt_rat_bounds, sqrt_rat_bounds⟩
private lemma exWeber4_hk : Real.sqrt (weightHeronK 3 2 4) = 3 * Real.sqrt 15 ∧
    Real.sqrt (weightHeronK 3 4 4) = 3 * Real.sqrt 55 :=
  have f {x c n : ℝ} (hc : 0 ≤ c := by norm_num) (hx : x = c^2 * n := by norm_num) :
      √x = c * √n := hx ▸ sqrt_mul_sq c n hc
  ⟨exWeber4_weightHeronK.1 ▸ f, exWeber4_weightHeronK.2 ▸ f⟩

/-- Exact Cartesian coordinates of `Q₁` and `Q₂` in Example `ExWeber4`. -/
theorem exWeber4Q_eq_coord :
    exWeber4Q1 = planarCoord (43 / 32 - 3 * Real.sqrt 15 / 8) (29 / 8 - 3 * Real.sqrt 15 / 32) ∧
    exWeber4Q2 = planarCoord (201 / 32 + 15 * Real.sqrt 55 / 32)
      (179 / 32 + 3 * Real.sqrt 55 / 32) := by
  constructor <;> [rw [exWeber4Q1_def, launhardtAuxPoint_def, exWeber4P1_def, exWeber4P2_def,
      exWeber4_hk.1]; rw [exWeber4Q2_def, launhardtAuxPoint_def, exWeber4P3_def, exWeber4P4_def,
      exWeber4_hk.2]] <;> simp only [planarCoord_zero, planarCoord_one] <;> congr 1 <;> ring

private lemma exWeber4_params_and_inter :
    launhardtCircleParam 3 2 4 exWeber4P1 exWeber4P2 exWeber4Q2 =
      (2641 + 8479 * √15 / 3 + 1281 * √33 + 15 * √55) / exWeber4Denom ∧
    launhardtCircleParam 3 4 4 exWeber4P3 exWeber4P4 exWeber4Q1 =
      (10225 + 21 * √15 + 7371 * √33 / 11 + 99801 * √55 / 55) / exWeber4Denom ∧
    exWeber4W1 = launhardtCircleInter 3 2 4 exWeber4P1 exWeber4P2 exWeber4Q2 ∧
    exWeber4W2 = launhardtCircleInter 3 4 4 exWeber4P3 exWeber4P4 exWeber4Q1 := by
  obtain ⟨hs15, _, hs55, hm15_55, hm15_33, hm55_33⟩ := exWeber4_sqrt_identities
  have hden_pos : 0 < exWeber4Denom := by rw [exWeber4Denom_def]; positivity
  have ⟨hQ1c, hQ2c⟩ := exWeber4Q_eq_coord
  have hO1c := launhardtCircumcenter_coord 3 2 4 exWeber4P1 exWeber4P2
  have hO2c := launhardtCircumcenter_coord 3 4 4 exWeber4P3 exWeber4P4; dsimp only at hO1c hO2c
  rw [exWeber4_hk.1, show ((3:ℝ)^2 + 2^2 - 4^2) / (2 * (3 * √15)) = -√15 / 30 by
    rw [div_eq_iff (by positivity)]; linear_combination hs15 / 5] at hO1c
  rw [exWeber4_hk.2, show ((3:ℝ)^2 + 4^2 - 4^2) / (2 * (3 * √55)) = 3 * √55 / 110 by
    rw [div_eq_iff (by positivity)]; linear_combination -9 / 55 * hs55] at hO2c
  have hnsq : (exWeber4Q2 0 - exWeber4Q1 0) ^ 2 + (exWeber4Q2 1 - exWeber4Q1 1) ^ 2 =
      exWeber4Denom / 512 := by
    simp [hQ1c, hQ2c, exWeber4Denom_def]; nlinarith [hs15, hs55, hm15_55]
  have ht1 : launhardtCircleParam 3 2 4 exWeber4P1 exWeber4P2 exWeber4Q2 =
      (2641 + 8479 * √15 / 3 + 1281 * √33 + 15 * √55) / exWeber4Denom := by
    have hp := launhardtCircleParam_coord 3 2 4 exWeber4P1 exWeber4P2 exWeber4Q2; dsimp only at hp
    rw [← exWeber4Q1_def, hO1c.1, hO1c.2, hnsq] at hp
    conv_rhs at hp => simp [hQ1c, hQ2c, exWeber4P1_def, exWeber4P2_def]
    rw [eq_div_iff (by positivity)] at hp; rw [eq_div_iff hden_pos.ne']
    linear_combination 512 * hp + (1037 / 5) * hs15 + (1281 / 5) * hm15_55
  have ht2 : launhardtCircleParam 3 4 4 exWeber4P3 exWeber4P4 exWeber4Q1 =
      (10225 + 21 * √15 + 7371 * √33 / 11 + 99801 * √55 / 55) / exWeber4Denom := by
    have hp := launhardtCircleParam_coord 3 4 4 exWeber4P3 exWeber4P4 exWeber4Q1; dsimp only at hp
    rw [← exWeber4Q2_def, hO2c.1, hO2c.2, show (exWeber4Q1 0 - exWeber4Q2 0)^2 +
      (exWeber4Q1 1 - exWeber4Q2 1)^2 = exWeber4Denom / 512 by linear_combination hnsq] at hp
    conv_rhs at hp => simp [hQ1c, hQ2c, exWeber4P3_def, exWeber4P4_def]
    rw [eq_div_iff (by positivity)] at hp; rw [eq_div_iff hden_pos.ne']
    linear_combination 512 * hp + (9126 / 55) * hs55 + (7371 / 55) * hm15_55
  have hclear {w c t q b : ℝ} (hc : c ≠ 0) (heq : w / c = (exWeber4Denom - t) * q + t * b) :
      w / (c * exWeber4Denom) = (1 - t / exWeber4Denom) * q + (t / exWeber4Denom) * b := by
    rw [← div_div, heq, one_sub_div hden_pos.ne', div_mul_eq_mul_div, div_mul_eq_mul_div, add_div]
  refine ⟨ht1, ht2, ?_, ?_⟩ <;> [rw [launhardtCircleInter_def, AffineMap.lineMap_apply_module,
      ← exWeber4Q1_def, ht1, exWeber4W1_def, hQ1c, hQ2c]; rw [launhardtCircleInter_def,
      AffineMap.lineMap_apply_module, ← exWeber4Q2_def, ht2, exWeber4W2_def, hQ1c, hQ2c]] <;>
    ext i <;> fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul, planarCoord_zero, planarCoord_one] <;>
    (apply hclear (by norm_num); rw [exWeber4Denom_def])
  · linear_combination -278*hs15 - 225/32*hs55 - 11867/32*hm15_55 - 126*hm15_33 -
      19215/32*hm55_33
  · linear_combination -139/2*hs15 - 45/32*hs55 - 847/32*hm15_55 - 63/2*hm15_33 - 3843/32*hm55_33
  · linear_combination 63/8*hs15 - 7677/22*hs55 - 126297/440*hm15_55 + 22113/88*hm15_33 -
      2835/22*hm55_33
  · linear_combination 63/32*hs15 - 7677/110*hs55 - 41157/1760*hm15_55 + 22113/352*hm15_33 -
      567/22*hm55_33

private lemma exWeber4_pick_geom :
    ∃ p₁ p₂ : EuclideanSpace ℝ (Fin 2),
      Sbtw ℝ exWeber4Q1 exWeber4W1 exWeber4W2 ∧ Sbtw ℝ exWeber4Q1 exWeber4W2 exWeber4Q2 ∧
      Cospherical ({exWeber4P1, exWeber4P2, exWeber4Q1, exWeber4W1} :
        Set (EuclideanSpace ℝ (Fin 2))) ∧
      Sbtw ℝ exWeber4Q1 p₁ exWeber4W1 ∧ Sbtw ℝ exWeber4P1 p₁ exWeber4P2 ∧
      Cospherical ({exWeber4P3, exWeber4P4, exWeber4Q2, exWeber4W2} :
        Set (EuclideanSpace ℝ (Fin 2))) ∧
      Sbtw ℝ exWeber4Q2 p₂ exWeber4W2 ∧ Sbtw ℝ exWeber4P3 p₂ exWeber4P4 ∧
      (2 < exWeber4W1 0 ∧ 1 < exWeber4W1 1 ∧ exWeber4W2 0 < 6 ∧ exWeber4W2 1 < 7) := by
  obtain ⟨h15, h33, h55, _⟩ := exWeber4_sqrt_bounds
  obtain ⟨ht1, ht2, hW1_eq, hW2_eq⟩ := exWeber4_params_and_inter
  have hden_pos : 0 < exWeber4Denom := by rw [exWeber4Denom_def]; linarith [h15.1, h33.1, h55.1]
  have hQ12 : exWeber4Q1 ≠ exWeber4Q2 := hne_coord 0 (by
    rw [exWeber4Q_eq_coord.1, exWeber4Q_eq_coord.2]; simp; linarith [h15.1, h55.1])
  set t₁ := launhardtCircleParam 3 2 4 exWeber4P1 exWeber4P2 exWeber4Q2
  set t₂ := launhardtCircleParam 3 4 4 exWeber4P3 exWeber4P4 exWeber4Q1
  have ht1_pos : 0 < t₁ := ht1.symm ▸ div_pos (by linarith [h15.1, h33.1, h55.1]) hden_pos
  have ht2_pos : 0 < t₂ := ht2.symm ▸ div_pos (by linarith [h15.1, h33.1, h55.1]) hden_pos
  have ht_sum : t₁ + t₂ < 1 := by
    rw [ht1, ht2, ← add_div, div_lt_one hden_pos, exWeber4Denom_def]
    linarith [h15.1, h15.2, h33.1, h33.2, h55.1, h55.2]
  have hbnd : 2 < exWeber4W1 0 ∧ 1 < exWeber4W1 1 ∧ exWeber4W2 0 < 6 ∧ exWeber4W2 1 < 7 := by
    rw [exWeber4W1_def, exWeber4W2_def]; simp only [planarCoord_zero, planarCoord_one]
    refine ⟨(lt_div_iff₀ (by positivity)).mpr ?_, (lt_div_iff₀ (by positivity)).mpr ?_,
      (div_lt_iff₀ (by positivity)).mpr ?_, (div_lt_iff₀ (by positivity)).mpr ?_⟩ <;>
      (rw [exWeber4Denom_def]; linarith [h15.1, h15.2, h33.1, h33.2, h55.1, h55.2])
  obtain ⟨_, hcosph1, p₁, hQW1, hPP1⟩ := launhardtCircleInter_spec exWeber4_isWeightTriangle_left
    (hne_coord 0 (by rw [exWeber4P1_def, exWeber4P2_def]; simp)) hQ12 ht1_pos (by linarith) (by
      rw [← hW1_eq, conj_planarCoord_im, exWeber4P1_def, exWeber4P2_def]
      simp only [planarCoord_zero, planarCoord_one]; linarith [hbnd])
  obtain ⟨_, hcosph2, p₂, hQW2, hPP2⟩ := launhardtCircleInter_spec exWeber4_isWeightTriangle_right
    (hne_coord 0 (by rw [exWeber4P3_def, exWeber4P4_def]; simp)) hQ12.symm ht2_pos (by linarith)
    (by rw [← hW2_eq, conj_planarCoord_im, exWeber4P3_def, exWeber4P4_def]
        simp only [planarCoord_zero, planarCoord_one]; linarith [hbnd])
  rw [← exWeber4Q1_def, ← hW1_eq] at hcosph1 hQW1; rw [← exWeber4Q2_def, ← hW2_eq] at hcosph2 hQW2
  have hW1l := hW1_eq.trans (congrArg (fun q ↦ AffineMap.lineMap q exWeber4Q2 t₁) exWeber4Q1_def)
  have hW2l : exWeber4W2 = AffineMap.lineMap exWeber4Q1 exWeber4Q2 (1 - t₂) := by
    rw [hW2_eq, launhardtCircleInter_def, exWeber4Q2_def]
    simp only [AffineMap.lineMap_apply_module]; module
  have hsbtw1 := hW1l ▸ hW2l ▸ (sbtw_lineMap_lt hQ12 ht1_pos (by linarith) (by linarith)).1
  have hsbtw2 := hW2l ▸ sbtw_lineMap_local hQ12 (by linarith) (by linarith)
  exact ⟨p₁, p₂, hsbtw1, hsbtw2, hcosph1, hQW1, hPP1, hcosph2, hQW2, hPP2, hbnd⟩

/-- Pick optimality, global minimality, 4-terminal 2-facility `IsEquilibriumWeberNetwork`,
    and `ThWeberC` norm identity for Example `ExWeber4`. -/
theorem exWeber4_pick_optimality_and_equilibrium :
    let pos := Sum.elim ![exWeber4P1, exWeber4P2, exWeber4P3, exWeber4P4]
      ![exWeber4W1, exWeber4W2]
    Sbtw ℝ exWeber4Q1 exWeber4W1 exWeber4W2 ∧ Sbtw ℝ exWeber4Q1 exWeber4W2 exWeber4Q2 ∧
      Cospherical ({exWeber4P1, exWeber4P2, exWeber4Q1, exWeber4W1} :
        Set (EuclideanSpace ℝ (Fin 2))) ∧
      Cospherical ({exWeber4P3, exWeber4P4, exWeber4Q2, exWeber4W2} :
        Set (EuclideanSpace ℝ (Fin 2))) ∧
      bifacilityWeberCost 3 2 3 4 4 exWeber4P1 exWeber4P2 exWeber4P3 exWeber4P4
          exWeber4W1 exWeber4W2 = 4 * dist exWeber4Q1 exWeber4Q2 ∧
      (∀ W₁' W₂', bifacilityWeberCost 3 2 3 4 4 exWeber4P1 exWeber4P2 exWeber4P3 exWeber4P4
          exWeber4W1 exWeber4W2 ≤
        bifacilityWeberCost 3 2 3 4 4 exWeber4P1 exWeber4P2 exWeber4P3 exWeber4P4 W₁' W₂') ∧
      IsEquilibriumWeberNetwork bifacilityGraph (bifacilityEdgeWeight 3 2 3 4 4) pos ∧
      networkCost bifacilityGraph (bifacilityEdgeWeight 3 2 3 4 4) pos =
        ‖∑ j : Fin 4,
          (terminalWeight bifacilityGraph (bifacilityEdgeWeight 3 2 3 4 4) j : ℂ) *
            planarToComplex (pos (Sum.inl j)) *
            ((clockwiseAngle (planarCoord 1 0)
              (weberTermDir bifacilityGraph pos j)).toCircle : ℂ)‖ := by
  intro pos
  obtain ⟨_, _, hsbtw1, hsbtw2, hcosph1, hQW1, hPP1, hcosph2, hQW2, hPP2, hbnd⟩ :=
    exWeber4_pick_geom
  obtain ⟨hcost, hmin⟩ := bifacilityWeberCost_min_of_cospherical exWeber4_isWeightTriangle_left
    exWeber4_isWeightTriangle_right hsbtw1.wbtw hsbtw2.wbtw hcosph1 hQW1 hPP1 hcosph2 hQW2 hPP2
  have hne : exWeber4P1 ≠ exWeber4W1 ∧ exWeber4P2 ≠ exWeber4W1 ∧ exWeber4P3 ≠ exWeber4W2 ∧
      exWeber4P4 ≠ exWeber4W2 := by
    rw [exWeber4P1_def, exWeber4P2_def, exWeber4P3_def, exWeber4P4_def]
    refine ⟨hne_coord 0 ?_, hne_coord 0 ?_, hne_coord 0 ?_, hne_coord 0 ?_⟩ <;>
      (simp only [planarCoord_zero]; linarith [hbnd])
  have heq := weberTreeGraph_isEquilibriumWeberNetwork bifacilityEdges
    (bifacilityEdgeWeight 3 2 3 4 4) ![exWeber4P1, exWeber4P2, exWeber4P3, exWeber4P4]
    ![exWeber4W1, exWeber4W2] (fun j ↦ if j.val < 2 then 0 else 1)
    (fun j v ↦ by rcases v with k | r <;> [skip; fin_cases j <;> fin_cases r] <;>
      simp [bifacilityEdges]) (by simp [bifacilityEdges, bifacilityEdgeWeight])
    (by simp [bifacilityEdges, hne, hsbtw1.ne_right]) fun W' ↦ by
    change networkCost bifacilityGraph _ _ ≤ networkCost bifacilityGraph _ _
    rw [show W' = ![W' 0, W' 1] by ext i; fin_cases i <;> rfl,
      networkCost_bifacilityGraph, networkCost_bifacilityGraph]; exact hmin _ _
  exact ⟨hsbtw1, hsbtw2, hcosph1, hcosph2, hcost, hmin, heq,
    heq.cost_eq_norm_sum (by rw [norm_planarCoord]; norm_num)⟩

/-- Remark (lines 613–614) for `ExWeber4`: the optimal bifacility cost is strictly less than
every four-terminal unifacility cost. -/
theorem exWeber4_bifacility_lt_unifacility (W : EuclideanSpace ℝ (Fin 2)) :
    bifacilityWeberCost 3 2 3 4 4 exWeber4P1 exWeber4P2 exWeber4P3 exWeber4P4
        exWeber4W1 exWeber4W2 <
      unifacilityWeberCost ![3, 2, 3, 4]
        ![exWeber4P1, exWeber4P2, exWeber4P3, exWeber4P4] W := by
  obtain ⟨_, _, hsbtw1, hsbtw2, hcosph1, hQW1, hPP1, hcosph2, hQW2, hPP2, _⟩ := exWeber4_pick_geom
  exact bifacilityWeberCost_lt_unifacility_of_pick exWeber4_isWeightTriangle_left
    exWeber4_isWeightTriangle_right hsbtw1.wbtw hsbtw2.wbtw hsbtw1.ne_right
    hcosph1 hQW1 hPP1 hcosph2 hQW2 hPP2 W

/-- Exact minimal cost formulas `\label{CostEx}`, `(649)`, and `(652)` of Example `ExWeber4`,
    together with the numerical enclosure `(41.280607, 41.280609)`. -/
theorem exWeber4_cost_formulas :
    let c := bifacilityWeberCost 3 2 3 4 4 exWeber4P1 exWeber4P2 exWeber4P3 exWeber4P4
      exWeber4W1 exWeber4W2
    let α := weightAngles 3 2 4; let β := weightAngles 3 4 4
    c = (1 / 8) * Real.sqrt (44098 + 4170 * Real.sqrt 15 + 5118 * Real.sqrt 55 +
      1890 * Real.sqrt 33) ∧
    c = ‖(3 : ℂ) * planarToComplex exWeber4P1 * (Real.cos α.2.1 + Complex.I * Real.sin α.2.1) +
        (2 : ℂ) * planarToComplex exWeber4P2 * (Real.cos α.1 - Complex.I * Real.sin α.1) -
        (3 : ℂ) * planarToComplex exWeber4P3 * (Real.cos β.2.1 + Complex.I * Real.sin β.2.1) -
        (4 : ℂ) * planarToComplex exWeber4P4 * (Real.cos β.1 - Complex.I * Real.sin β.1)‖ ∧
    c = ‖((-79 / 4 - (1 / 2) * Real.sqrt 135 - (5 / 8) * Real.sqrt 495 : ℝ) : ℂ) -
      Complex.I * ((63 / 8 + (1 / 8) * Real.sqrt 135 + (1 / 8) * Real.sqrt 495 : ℝ) : ℂ)‖ ∧
    (41280607 / 1000000 : ℝ) < c ∧ c < (41280609 / 1000000 : ℝ) := by
  intro c α β; obtain ⟨hs15, _, hs55, hm15_55, _, _⟩ := exWeber4_sqrt_identities
  obtain ⟨h15, h33, h55, _⟩ := exWeber4_sqrt_bounds
  have hc_dist := exWeber4_pick_optimality_and_equilibrium.2.2.2.2.1
  set rad := 44098 + 4170 * √15 + 5118 * √55 + 1890 * √33
  have h1 : c = (1 / 8) * √rad := by
    dsimp [c]; rw [hc_dist, exWeber4Q_eq_coord.1, exWeber4Q_eq_coord.2, dist_planarCoord,
      show (43 / 32 - 3 * √15 / 8 - (201 / 32 + 15 * √55 / 32)) ^ 2 + (29 / 8 - 3 * √15 / 32 -
        (179 / 32 + 3 * √55 / 32)) ^ 2 = rad / 32 ^ 2 by dsimp [rad]; nlinarith [hs15, hs55,
        hm15_55], Real.sqrt_div (by positivity), Real.sqrt_sq (by norm_num)]; ring
  have hc_sq : c ^ 2 = rad / 64 := by rw [h1, mul_pow, Real.sq_sqrt (by positivity)]; ring
  refine ⟨h1, (by
    dsimp [c]; rw [hc_dist, exWeber4Q1_def, exWeber4Q2_def]
    exact launhardt_four_cost_eq_norm_trig exWeber4_isWeightTriangle_left
      exWeber4_isWeightTriangle_right _ _ _ _), (by
    rw [← sq_eq_sq₀ (by rw [h1]; positivity) (norm_nonneg _), hc_sq, Complex.sq_norm,
      Complex.normSq_apply, show √135 = 3 * √15 by rw [← exWeber4_hk.1, exWeber4_weightHeronK.1],
      show √495 = 3 * √55 by rw [← exWeber4_hk.2, exWeber4_weightHeronK.2]]
    simp; dsimp [rad]; nlinarith [hs15, hs55, hm15_55]),
    lt_of_pow_lt_pow_left₀ 2 (by rw [h1]; positivity)
      (by rw [hc_sq]; dsimp [rad]; linarith [h15.1, h33.1, h55.1]),
    lt_of_pow_lt_pow_left₀ 2 (by norm_num)
      (by rw [hc_sq]; dsimp [rad]; linarith [h15.2, h33.2, h55.2])⟩

/-- **Erratum counterexample (line 626 of `arXiv:2102.03303v1`)**: replacing `7187445√33` by the
    printed `7187445√11` in `exWeber4PrintedW2` yields strictly larger objective value (`> 41.3`)
    than `exWeber4W2` and violates force equilibrium on `bifacilityGraph`. -/
theorem exWeber4_erratum_printedW2_not_optimal :
    (413 / 10 : ℝ) < bifacilityWeberCost 3 2 3 4 4 exWeber4P1 exWeber4P2 exWeber4P3 exWeber4P4
        exWeber4W1 exWeber4PrintedW2 ∧
    bifacilityWeberCost 3 2 3 4 4 exWeber4P1 exWeber4P2 exWeber4P3 exWeber4P4
        exWeber4W1 exWeber4W2 <
      bifacilityWeberCost 3 2 3 4 4 exWeber4P1 exWeber4P2 exWeber4P3 exWeber4P4
        exWeber4W1 exWeber4PrintedW2 ∧
    ¬ IsEquilibriumWeberNetwork bifacilityGraph (bifacilityEdgeWeight 3 2 3 4 4)
        (Sum.elim ![exWeber4P1, exWeber4P2, exWeber4P3, exWeber4P4]
          ![exWeber4W1, exWeber4PrintedW2]) := by
  obtain ⟨h15, h33, h55, h11⟩ := exWeber4_sqrt_bounds
  have hden : Ivl (5453083 / 100) exWeber4Denom (5453084 / 100) := exWeber4Denom_def.symm ▸
    ⟨by linarith [h15.1, h33.1, h55.1], by linarith [h15.2, h33.2, h55.2]⟩
  have wd {n c : ℝ} (lo hi : ℝ) (hc : 0 < c := by norm_num) (hlo : 0 < lo := by norm_num)
      (hhi : 0 < hi := by norm_num)
      (h1 : lo * c * (5453084 / 100) ≤ n := by linarith [h15.1, h33.1, h55.1])
      (h2 : n ≤ hi * c * (5453083 / 100) := by linarith [h15.2, h33.2, h55.2]) := div_sqrt_box
    lo hi ((mul_lt_mul_of_pos_left hden.2 (mul_pos hlo hc)).trans_le h1)
    (h2.trans_lt (mul_lt_mul_of_pos_left hden.1 (mul_pos hhi hc))) hc (by linarith [hden.1])
  obtain ⟨hx1, hy1, hx2, hy2⟩ : Ivl (3701 / 1000) (exWeber4W1 0) (3702 / 1000) ∧
      Ivl (4430 / 1000) (exWeber4W1 1) (4431 / 1000) ∧ Ivl (4761 / 1000) (exWeber4PrintedW2 0)
      (4762 / 1000) ∧ Ivl (4574 / 1000) (exWeber4PrintedW2 1) (4575 / 1000) := by
    rw [exWeber4W1_def, exWeber4PrintedW2_def]; simp only [planarCoord_zero, planarCoord_one]
    exact ⟨wd _ _, wd _ _, wd _ _,
      wd _ _ (h1 := by linarith [h15.1, h55.1, h11.1]) (h2 := by linarith [h15.2, h55.2, h11.2])⟩
  have ⟨hp1x, hp1y, hp2x, hp2y, hp3x, hp3y, hp4x, hp4y⟩ : exWeber4P1 0 = 1 ∧ exWeber4P1 1 = 5 ∧
      exWeber4P2 0 = 2 ∧ exWeber4P2 1 = 1 ∧ exWeber4P3 0 = 7 ∧ exWeber4P3 1 = 2 ∧
      exWeber4P4 0 = 6 ∧ exWeber4P4 1 = 7 := by
    simp [exWeber4P1_def, exWeber4P2_def, exWeber4P3_def, exWeber4P4_def]
  have hd_lb (p q : EuclideanSpace ℝ (Fin 2)) (r : ℝ)
      (hsq : r ^ 2 < (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2) (hr : 0 ≤ r := by norm_num) :
      r < dist p q := (Real.sqrt_sq hr).symm ▸ (planarCoord_eta p ▸ planarCoord_eta q ▸
    dist_planarCoord _ _ _ _ ▸ Real.sqrt_lt_sqrt (sq_nonneg r) hsq)
  have hd3 := hd_lb exWeber4PrintedW2 exWeber4P3 (341 / 100)
    (by nlinarith [hx2.2, hy2.1, hp3x, hp3y])
  have hd4 := hd_lb exWeber4PrintedW2 exWeber4P4 (272 / 100)
    (by nlinarith [hx2.2, hy2.2, hp4x, hp4y])
  have hd12 :=
    hd_lb exWeber4W1 exWeber4PrintedW2 (1068 / 1000) (by nlinarith [hx1.2, hx2.1, hy1.2, hy2.1])
  have hgt_413 : (413 / 10 : ℝ) < bifacilityWeberCost 3 2 3 4 4 exWeber4P1 exWeber4P2 exWeber4P3
      exWeber4P4 exWeber4W1 exWeber4PrintedW2 := by
    rw [bifacilityWeberCost_def]; linarith [hd3, hd4, hd12,
      hd_lb exWeber4W1 exWeber4P1 (276/100) (by nlinarith [hx1.1, hy1.2, hp1x, hp1y]),
      hd_lb exWeber4W1 exWeber4P2 (3828/1000) (by nlinarith [hx1.1, hy1.1, hp2x, hp2y])]
  refine ⟨hgt_413, lt_trans (lt_trans exWeber4_cost_formulas.2.2.2.2 (by norm_num)) hgt_413,
    fun heq ↦ ?_⟩
  classical
  have hbal := ((isEquilibriumWeberNetwork_iff_degree bifacilityGraph _ _).mp heq).2.2.2 1
  rw [show bifacilityGraph.neighborFinset (Sum.inr 1) = {Sum.inl 2, Sum.inl 3, Sum.inr 0} by
    ext v; rw [SimpleGraph.mem_neighborFinset]; rcases v with k | r <;> [fin_cases k; fin_cases r]
      <;> simp [bifacilityGraph, weberTreeGraph, bifacilityEdges]] at hbal
  have hy_eq : 3 * ((dist exWeber4PrintedW2 exWeber4P3)⁻¹ *
      (exWeber4P3 1 - exWeber4PrintedW2 1)) + (4 * ((dist exWeber4PrintedW2 exWeber4P4)⁻¹ *
      (exWeber4P4 1 - exWeber4PrintedW2 1)) + 4 * ((dist exWeber4PrintedW2 exWeber4W1)⁻¹ *
      (exWeber4W1 1 - exWeber4PrintedW2 1))) = 0 := by
    simpa [weberUnitDir_def, bifacilityEdgeWeight, ← dist_eq_norm, dist_comm exWeber4P3,
      dist_comm exWeber4P4, dist_comm exWeber4W1] using congr_arg (· 1) hbal
  have hd4_ub : dist exWeber4PrintedW2 exWeber4P4 < (273 / 100 : ℝ) := lt_of_pow_lt_pow_left₀ 2
    (by norm_num) (by rw [← planarCoord_eta exWeber4PrintedW2, exWeber4P4_def, dist_planarCoord,
      Real.sq_sqrt (by positivity)]; nlinarith [hx2.1, hx2.2, hy2.1, hy2.2])
  have iv (q : EuclideanSpace ℝ (Fin 2)) (lo : ℝ) (hd : 0 < dist exWeber4PrintedW2 q)
      (h : lo * dist exWeber4PrintedW2 q < q 1 - exWeber4PrintedW2 1) :
      lo < (dist exWeber4PrintedW2 q)⁻¹ * (q 1 - exWeber4PrintedW2 1) := by
    rw [inv_mul_eq_div, lt_div_iff₀ hd]; exact h
  have hd12' := dist_comm exWeber4W1 exWeber4PrintedW2 ▸ hd12
  linarith [hy_eq,
    iv exWeber4P3 (-2575 / 3410) (by linarith [hd3]) (by nlinarith [hd3, hy2.2, hp3y]),
    iv exWeber4W1 (-145 / 1068) (by linarith [hd12']) (by nlinarith [hd12', hy1.1, hy2.2]),
    iv exWeber4P4 (2425 / 2730) (by linarith [hd4]) (by nlinarith [hd4_ub, hy2.2, hp4y])]

/-! ### Example `\label{Ex5t3f}`: 5-Terminal Trifacility Weber Network and Errata -/

private def trifacilityEdges : Finset (Sym2 (Fin 5 ⊕ Fin 3)) :=
  {s(Sum.inl 0, Sum.inr 0), s(Sum.inl 1, Sum.inr 0), s(Sum.inl 2, Sum.inr 1),
    s(Sum.inl 3, Sum.inr 1), s(Sum.inl 4, Sum.inr 2), s(Sum.inr 0, Sum.inr 2),
    s(Sum.inr 1, Sum.inr 2)}

/-- Tree graph on `Fin 5 ⊕ Fin 3` for the 5-terminal 3-facility topology (`\label{cost5-3}`). -/
def trifacilityGraph : SimpleGraph (Fin 5 ⊕ Fin 3) := weberTreeGraph trifacilityEdges

/-- Symmetric edge-weight assignment `(m₁, m₂, m₃, m₄, m₅, m̃₁₃, m̃₂₃)` on `trifacilityGraph`. -/
def trifacilityEdgeWeight (m₁ m₂ m₃ m₄ m₅ m₁₃ m₂₃ : ℝ) (e : Sym2 (Fin 5 ⊕ Fin 3)) : ℝ :=
  if e = s(Sum.inl 0, Sum.inr 0) then m₁ else if e = s(Sum.inl 1, Sum.inr 0) then m₂
  else if e = s(Sum.inl 2, Sum.inr 1) then m₃ else if e = s(Sum.inl 3, Sum.inr 1) then m₄
  else if e = s(Sum.inl 4, Sum.inr 2) then m₅ else if e = s(Sum.inr 0, Sum.inr 2) then m₁₃
  else if e = s(Sum.inr 1, Sum.inr 2) then m₂₃ else 0

/-- Terminal `P₁ = (1, 6)` of Example `Ex5t3f`. -/
noncomputable def ex5t3fP1 : EuclideanSpace ℝ (Fin 2) := planarCoord 1 6
/-- Terminal `P₂ = (5, 1)` of Example `Ex5t3f`. -/
noncomputable def ex5t3fP2 : EuclideanSpace ℝ (Fin 2) := planarCoord 5 1
/-- Terminal `P₃ = (11, 1)` of Example `Ex5t3f`. -/
noncomputable def ex5t3fP3 : EuclideanSpace ℝ (Fin 2) := planarCoord 11 1
/-- Terminal `P₄ = (15, 3)` of Example `Ex5t3f`. -/
noncomputable def ex5t3fP4 : EuclideanSpace ℝ (Fin 2) := planarCoord 15 3
/-- Terminal `P₅ = (7, 11)` of Example `Ex5t3f`. -/
noncomputable def ex5t3fP5 : EuclideanSpace ℝ (Fin 2) := planarCoord 7 11
/-- Trifacility objective `\label{cost5-3}` of Example `Ex5t3f`. -/
noncomputable def ex5t3fCost (W₁ W₂ W₃ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  10 * dist ex5t3fP1 W₁ + 9 * dist ex5t3fP2 W₁ + 8 * dist ex5t3fP3 W₂ + 7 * dist ex5t3fP4 W₂ +
    13 * dist ex5t3fP5 W₃ + 10 * dist W₁ W₃ + 12 * dist W₂ W₃
/-- First phantom terminal `Q₁` of Example `Ex5t3f`. -/
noncomputable def ex5t3fQ1 : EuclideanSpace ℝ (Fin 2) :=
  launhardtAuxPoint 10 9 10 ex5t3fP1 ex5t3fP2
/-- Second phantom terminal `Q₂` of Example `Ex5t3f`. -/
noncomputable def ex5t3fQ2 : EuclideanSpace ℝ (Fin 2) :=
  launhardtAuxPoint 8 7 12 ex5t3fP3 ex5t3fP4
/-- Top-level phantom terminal `Q_top` combining `P₅` and `Q₁` in Example `Ex5t3f`. -/
noncomputable def ex5t3fQTop : EuclideanSpace ℝ (Fin 2) :=
  launhardtAuxPoint 13 10 12 ex5t3fP5 ex5t3fQ1
/-- Optimal facility `W₃` of Example `Ex5t3f`. -/
noncomputable def ex5t3fW3 : EuclideanSpace ℝ (Fin 2) :=
  launhardtCircleInter 13 10 12 ex5t3fP5 ex5t3fQ1 ex5t3fQ2
/-- Optimal facility `W₂` of Example `Ex5t3f`. -/
noncomputable def ex5t3fW2 : EuclideanSpace ℝ (Fin 2) :=
  launhardtCircleInter 8 7 12 ex5t3fP3 ex5t3fP4 ex5t3fQTop
/-- Optimal facility `W₁` of Example `Ex5t3f`. -/
noncomputable def ex5t3fW1 : EuclideanSpace ℝ (Fin 2) :=
  launhardtCircleInter 10 9 10 ex5t3fP1 ex5t3fP2 ex5t3fW3
theorem ex5t3fP1_def : ex5t3fP1 = planarCoord 1 6 := by rfl
theorem ex5t3fP2_def : ex5t3fP2 = planarCoord 5 1 := by rfl
theorem ex5t3fP3_def : ex5t3fP3 = planarCoord 11 1 := by rfl
theorem ex5t3fP4_def : ex5t3fP4 = planarCoord 15 3 := by rfl
theorem ex5t3fP5_def : ex5t3fP5 = planarCoord 7 11 := by rfl
theorem ex5t3fCost_def (W₁ W₂ W₃ : EuclideanSpace ℝ (Fin 2)) : ex5t3fCost W₁ W₂ W₃ =
    10 * dist ex5t3fP1 W₁ + 9 * dist ex5t3fP2 W₁ + 8 * dist ex5t3fP3 W₂ + 7 * dist ex5t3fP4 W₂ +
      13 * dist ex5t3fP5 W₃ + 10 * dist W₁ W₃ + 12 * dist W₂ W₃ := by rfl
theorem ex5t3fQ1_def : ex5t3fQ1 = launhardtAuxPoint 10 9 10 ex5t3fP1 ex5t3fP2 := by rfl
theorem ex5t3fQ2_def : ex5t3fQ2 = launhardtAuxPoint 8 7 12 ex5t3fP3 ex5t3fP4 := by rfl
theorem ex5t3fQTop_def : ex5t3fQTop = launhardtAuxPoint 13 10 12 ex5t3fP5 ex5t3fQ1 := by rfl
theorem ex5t3fW3_def :
    ex5t3fW3 = launhardtCircleInter 13 10 12 ex5t3fP5 ex5t3fQ1 ex5t3fQ2 := by rfl
theorem ex5t3fW2_def :
    ex5t3fW2 = launhardtCircleInter 8 7 12 ex5t3fP3 ex5t3fP4 ex5t3fQTop := by rfl
theorem ex5t3fW1_def :
    ex5t3fW1 = launhardtCircleInter 10 9 10 ex5t3fP1 ex5t3fP2 ex5t3fW3 := by rfl

theorem networkCost_trifacilityGraph_ex5t3f (W₁ W₂ W₃ : EuclideanSpace ℝ (Fin 2)) :
    networkCost trifacilityGraph (trifacilityEdgeWeight 10 9 8 7 13 10 12)
      (Sum.elim ![ex5t3fP1, ex5t3fP2, ex5t3fP3, ex5t3fP4, ex5t3fP5] ![W₁, W₂, W₃]) =
      ex5t3fCost W₁ W₂ W₃ := by
  classical
  rw [trifacilityGraph, networkCost_weberTreeGraph trifacilityEdges (fun u h ↦ by
    rcases u with j | s <;> [skip; fin_cases s] <;> simp [trifacilityEdges] at h),
    ex5t3fCost_def]; simp [trifacilityEdges, trifacilityEdgeWeight]; ring

theorem ex5t3f_weightTriangles_and_heron :
    IsWeightTriangle 10 9 10 ∧ IsWeightTriangle 8 7 12 ∧
    IsWeightTriangle 10 13 12 ∧ IsWeightTriangle 13 10 12 ∧
    weightHeronK 10 9 10 = 81 * 319 ∧ weightHeronK 8 7 12 = 81 * 143 ∧
    weightHeronK 10 13 12 = 225 * 231 ∧ weightHeronK 13 10 12 = 225 * 231 := by
  simp only [isWeightTriangle_iff, weightHeronK_def]; norm_num
private lemma ex5t3f_sqrt_bounds :
    Ivl (119582607 / 10000000) (Real.sqrt 143) (119582608 / 10000000) ∧
    Ivl (151986841 / 10000000) (Real.sqrt 231) (151986842 / 10000000) ∧
    Ivl (178605710 / 10000000) (Real.sqrt 319) (178605711 / 10000000) :=
  ⟨sqrt_rat_bounds, sqrt_rat_bounds, sqrt_rat_bounds⟩
private lemma ex5t3f_hk : Real.sqrt (weightHeronK 10 9 10) = 9 * Real.sqrt 319 ∧
    Real.sqrt (weightHeronK 8 7 12) = 9 * Real.sqrt 143 ∧
    Real.sqrt (weightHeronK 13 10 12) = 15 * Real.sqrt 231 :=
  have h := ex5t3f_weightTriangles_and_heron
  have f {x c n : ℝ} (hc : 0 ≤ c := by norm_num) (hx : x = c^2*n := by norm_num) : √x = c*√n :=
    hx ▸ sqrt_mul_sq c n hc
  ⟨h.2.2.2.2.1 ▸ f, h.2.2.2.2.2.1 ▸ f, h.2.2.2.2.2.2.2 ▸ f⟩

/-- Exact Cartesian coordinates of `Q₁` and `Q₂` in Example `Ex5t3f`. -/
theorem ex5t3fQ_eq_coord :
    ex5t3fQ1 = planarCoord (131 / 50 - 9 * Real.sqrt 319 / 40)
      (159 / 40 - 9 * Real.sqrt 319 / 50) ∧
    ex5t3fQ2 = planarCoord (307 / 24 + Real.sqrt 143 / 16) (91 / 48 - Real.sqrt 143 / 8) := by
  constructor <;> [rw [ex5t3fQ1_def, launhardtAuxPoint_def, ex5t3fP1_def, ex5t3fP2_def,
      ex5t3f_hk.1]; rw [ex5t3fQ2_def, launhardtAuxPoint_def, ex5t3fP3_def, ex5t3fP4_def,
      ex5t3f_hk.2.1]] <;> simp only [planarCoord_zero, planarCoord_one] <;> congr 1 <;> ring

/-- Pick phantom reduction lower bound for Example `Ex5t3f`: replacing `(P₁, P₂)` by `Q₁` reduces
    to the 4-terminal bifacility bound `12 * dist Q₂ Q_top ≤ ex5t3fCost W₁ W₂ W₃`. -/
theorem ex5t3f_phantom_lower_bound (W₁ W₂ W₃ : EuclideanSpace ℝ (Fin 2)) :
    12 * dist ex5t3fQ2 ex5t3fQTop ≤
      bifacilityWeberCost 13 10 8 7 12 ex5t3fP5 ex5t3fQ1 ex5t3fP3 ex5t3fP4 W₃ W₂ ∧
    bifacilityWeberCost 13 10 8 7 12 ex5t3fP5 ex5t3fQ1 ex5t3fP3 ex5t3fP4 W₃ W₂ ≤
      ex5t3fCost W₁ W₂ W₃ ∧ 12 * dist ex5t3fQ2 ex5t3fQTop ≤ ex5t3fCost W₁ W₂ W₃ := by
  obtain ⟨hw1, hw2, _, hw3, _, _, _, _⟩ := ex5t3f_weightTriangles_and_heron
  have hbi := dist_comm ex5t3fQ2 ex5t3fQTop ▸ ex5t3fQTop_def ▸ ex5t3fQ2_def ▸
    bifacilityWeberCost_ge hw3 hw2 ex5t3fP5 ex5t3fQ1 ex5t3fP3 ex5t3fP4 W₃ W₂
  have hptol := weighted_ptolemy_ineq hw1 ex5t3fP1 ex5t3fP2 W₁; rw [← ex5t3fQ1_def] at hptol
  refine ⟨hbi, ?_, hbi.trans ?_⟩ <;> (
    rw [bifacilityWeberCost_def, ex5t3fCost_def, dist_comm W₃ ex5t3fP5, dist_comm W₂ ex5t3fP3,
      dist_comm W₂ ex5t3fP4, dist_comm W₃ W₂, dist_comm W₃ ex5t3fQ1]
    linarith [hptol, dist_triangle ex5t3fQ1 W₁ W₃])

/-- Exact trigonometric formula `\label{Cost4-9}`, 5-terminal expansion (line 789), complex
    radical evaluation (lines 796–799), and enclosure `(267.229643, 267.229646)`. -/
theorem ex5t3f_cost_trig_and_radicals :
    let γ := weightAngles 13 10 12; let δ := weightAngles 8 7 12
    let α := weightAngles 10 9 10; let c := 12 * dist ex5t3fQ2 ex5t3fQTop
    c = ‖(10 : ℂ) * planarToComplex ex5t3fQ1 *
          (Real.cos (2 * Real.pi - γ.1) + Complex.I * Real.sin (2 * Real.pi - γ.1)) +
        (13 : ℂ) * planarToComplex ex5t3fP5 * (Real.cos γ.2.1 + Complex.I * Real.sin γ.2.1) +
        (7 : ℂ) * planarToComplex ex5t3fP4 *
          (Real.cos (Real.pi - δ.1) + Complex.I * Real.sin (Real.pi - δ.1)) +
        (8 : ℂ) * planarToComplex ex5t3fP3 *
          (Real.cos (Real.pi + δ.2.1) + Complex.I * Real.sin (Real.pi + δ.2.1))‖ ∧
    planarToComplex ex5t3fQ1 = (1 / (10 : ℂ)) *
      ((10 : ℂ) * planarToComplex ex5t3fP1 * (Real.cos α.2.1 + Complex.I * Real.sin α.2.1) +
       (9 : ℂ) * planarToComplex ex5t3fP2 *
         (Real.cos (2 * Real.pi - α.1) + Complex.I * Real.sin (2 * Real.pi - α.1))) ∧
    c = ‖(10 : ℂ) * planarToComplex ex5t3fP1 *
          (Real.cos (α.2.1 - γ.1) + Complex.I * Real.sin (α.2.1 - γ.1)) +
        (9 : ℂ) * planarToComplex ex5t3fP2 *
          (Real.cos (2 * Real.pi - α.1 - γ.1) + Complex.I * Real.sin (2 * Real.pi - α.1 - γ.1)) +
        (13 : ℂ) * planarToComplex ex5t3fP5 * (Real.cos γ.2.1 + Complex.I * Real.sin γ.2.1) +
        (7 : ℂ) * planarToComplex ex5t3fP4 *
          (Real.cos (Real.pi - δ.1) + Complex.I * Real.sin (Real.pi - δ.1)) +
        (8 : ℂ) * planarToComplex ex5t3fP3 *
          (Real.cos (Real.pi + δ.2.1) + Complex.I * Real.sin (Real.pi + δ.2.1))‖ ∧
    c = ‖((-1331 / 16 - (281 / 64) * Real.sqrt 231 - (45 / 64) * Real.sqrt 319 -
          (3 / 4) * Real.sqrt 143 - (9 / 80) * Real.sqrt 319 * Real.sqrt 231 : ℝ) : ℂ) +
        Complex.I * ((5587 / 64 + (219 / 80) * Real.sqrt 231 - (9 / 16) * Real.sqrt 319 +
          (3 / 2) * Real.sqrt 143 + (9 / 64) * Real.sqrt 319 * Real.sqrt 231 : ℝ) : ℂ)‖ ∧
    (267229643 / 1000000 : ℝ) < c ∧ c < (267229646 / 1000000 : ℝ) := by
  intro γ δ α c; obtain ⟨hw1, hw2, _, hw3, _, _, _, _⟩ := ex5t3f_weightTriangles_and_heron
  obtain ⟨h143, h231, h319⟩ := ex5t3f_sqrt_bounds; have hm := mul_pos_box h319 h231
  set rx := -1331/16 - (281/64)*√231 - (45/64)*√319 - (3/4)*√143 - (9/80)*√319*√231
  set ry := 5587/64 + (219/80)*√231 - (9/16)*√319 + (3/2)*√143 + (9/64)*√319*√231
  have hz_nsq : ‖(rx : ℂ) + Complex.I * (ry : ℂ)‖ ^ 2 = rx ^ 2 + ry ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
  have hxy : (ex5t3fQTop 0 - ex5t3fQ2 0) * 12 = rx ∧ (ex5t3fQTop 1 - ex5t3fQ2 1) * 12 = ry := by
    rw [ex5t3fQTop_def, launhardtAuxPoint_def, ex5t3f_hk.2.2, ex5t3fP5_def, ex5t3fQ_eq_coord.1,
      ex5t3fQ_eq_coord.2]; simp only [planarCoord_zero, planarCoord_one]
    exact ⟨by dsimp [rx]; ring, by dsimp [ry]; ring⟩
  have hrad : c = ‖(rx : ℂ) + Complex.I * (ry : ℂ)‖ := by
    rw [show c = √(rx ^ 2 + ry ^ 2) by dsimp [c]; rw [dist_comm, ← planarCoord_eta ex5t3fQTop,
        ← planarCoord_eta ex5t3fQ2, dist_planarCoord, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 12),
        ← Real.sqrt_mul (by positivity)]; congr 1; rw [← hxy.1, ← hxy.2]; ring,
      ← hz_nsq, Real.sqrt_sq (norm_nonneg _)]
  have h49 := launhardt_four_cost_eq_norm_uniform_trig hw3 hw2 ex5t3fP5 ex5t3fQ1 ex5t3fP3 ex5t3fP4
  rw [← ex5t3fQTop_def, ← ex5t3fQ2_def, dist_comm] at h49; simp only [Complex.ofReal_ofNat] at h49
  have hq1 := launhardtAuxComplex_eq_trig hw1
    (planarToComplex ex5t3fP1) (planarToComplex ex5t3fP2)
  rw [← planarToComplex_launhardtAuxPoint (by norm_num), ← ex5t3fQ1_def] at hq1; dsimp only at hq1
  rw [← Real.cos_two_pi_sub (weightAngles 10 9 10).1, show Real.sin (weightAngles 10 9 10).1 =
    -Real.sin (2 * Real.pi - (weightAngles 10 9 10).1) by simp] at hq1
  simp only [Complex.ofReal_neg, mul_neg, sub_neg_eq_add, Complex.ofReal_ofNat] at hq1
  have hrx : Ivl (-2019850655 / 10000000) rx (-201985064 / 1000000) := by
    dsimp [rx]; refine ⟨?_, ?_⟩ <;>
      linarith only [h143.1, h143.2, h231.1, h231.2, h319.1, h319.2, hm.1, hm.2]
  have hry : Ivl (1749677575 / 10000000) ry (174967759 / 1000000) := by
    dsimp [ry]; refine ⟨?_, ?_⟩ <;>
      linarith only [h143.1, h143.2, h231.1, h231.2, h319.1, h319.2, hm.1, hm.2]
  have emul_sub (a b : ℝ) : ((Real.cos a : ℂ) + Complex.I * Real.sin a) *
      (Real.cos (2 * Real.pi - b) + Complex.I * Real.sin (2 * Real.pi - b)) =
      Real.cos (a - b) + Complex.I * Real.sin (a - b) := by
    rw [Real.cos_two_pi_sub, Real.sin_two_pi_sub, Complex.ofReal_neg]
    apply Complex.ext <;> simp [Real.cos_sub, Real.sin_sub]; ring
  refine ⟨by dsimp [c, γ, δ]; rw [h49]; congr 1; ring, by dsimp [α]; rw [hq1]; ring, ?_, hrad,
    lt_of_pow_lt_pow_left₀ 2 (by rw [hrad]; positivity)
      (by rw [hrad, hz_nsq]; linarith only [(sq_neg_box hrx).1, (sq_pos_box hry).1]),
    lt_of_pow_lt_pow_left₀ 2 (by norm_num)
      (by rw [hrad, hz_nsq]; linarith only [(sq_neg_box hrx).2, (sq_pos_box hry).2])⟩
  dsimp [c, γ, δ, α]; rw [h49, hq1]; congr 1
  rw [show ∀ e₁ e₂ d z₁ z₂ : ℂ, (10 : ℂ) * (1 / 10 * (10 * e₁ * z₁ + 9 * e₂ * z₂)) * d =
      10 * z₁ * (e₁ * d) + 9 * z₂ * (e₂ * d) from fun _ _ _ _ _ ↦ by ring,
    emul_sub, emul_sub]; ring

private lemma ex5t3f_boxes :
    Ivl (-140/100) (ex5t3fQ1 0) (-139/100) ∧ Ivl (1353/100) (ex5t3fQ2 0) (1354/100) ∧
    Ivl (-332/100) (ex5t3fQTop 0) (-327/100) ∧
    Ivl (61/100) (launhardtCircleParam 13 10 12 ex5t3fP5 ex5t3fQ1 ex5t3fQ2) (64/100) ∧
    Ivl (18/100) (launhardtCircleParam 8 7 12 ex5t3fP3 ex5t3fP4 ex5t3fQTop) (19/100) ∧
    Ivl (61/100) (launhardtCircleParam 10 9 10 ex5t3fP1 ex5t3fP2 ex5t3fW3) (83/100) ∧
    Ivl (69/10) (ex5t3fW3 0) (76/10) ∧ Ivl (56/10) (ex5t3fW3 1) (62/10) ∧
    Ivl (103/10) (ex5t3fW2 0) (106/10) ∧ Ivl (30/10) (ex5t3fW2 1) (33/10) ∧
    Ivl (36/10) (ex5t3fW1 0) (62/10) ∧ Ivl (37/10) (ex5t3fW1 1) (54/10) ∧
    (ex5t3fW3 1 - ex5t3fQ1 1) * (7 - ex5t3fQ1 0) -
      (ex5t3fW3 0 - ex5t3fQ1 0) * (11 - ex5t3fQ1 1) < 0 := by
  obtain ⟨h143, h231, h319⟩ := ex5t3f_sqrt_bounds; obtain ⟨hsk1, hsk2, hsk3⟩ := ex5t3f_hk
  have ⟨hq1x, hq1y, hq2x, hq2y⟩ : Ivl (-140/100) (ex5t3fQ1 0) (-139/100) ∧
      Ivl (76/100) (ex5t3fQ1 1) (77/100) ∧ Ivl (1353/100) (ex5t3fQ2 0) (1354/100) ∧
      Ivl (40/100) (ex5t3fQ2 1) (41/100) := by
    rw [ex5t3fQ_eq_coord.1, ex5t3fQ_eq_coord.2]; simp only [planarCoord_zero, planarCoord_one]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
      linarith [h319.1, h319.2, h143.1, h143.2]
  have hqt : Ivl (-332/100) (ex5t3fQTop 0) (-327/100) ∧
      Ivl (1496/100) (ex5t3fQTop 1) (1500/100) := by
    rw [ex5t3fQTop_def, launhardtAuxPoint_def, hsk3, ex5t3fP5_def]
    simp only [planarCoord_zero, planarCoord_one]
    have mx := mul_pos_box h231 (csub_pos_box 11 hq1y)
    have my := mul_pos_box h231 (csub_pos_box 7 hq1x); refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
      linarith only [hq1x.1, hq1x.2, hq1y.1, hq1y.2, mx.1, mx.2, my.1, my.2]
  have ha1 := div_sqrt_box (251/1000) (253/1000) (a := 9) (b := 2) (s := √319)
    (by linarith only [h319.2]) (by linarith only [h319.1])
  have ha2 := div_sqrt_box (-145/1000) (-143/1000) (a := -31) (b := 18) (s := √143)
    (by linarith only [h143.1]) (by linarith only [h143.2])
  have ha3 := div_sqrt_box (274/1000) (275/1000) (a := 25) (b := 6) (s := √231)
    (by linarith only [h231.2]) (by linarith only [h231.1])
  set O1 := launhardtCircumcenter 10 9 10 ex5t3fP1 ex5t3fP2
  set O2 := launhardtCircumcenter 8 7 12 ex5t3fP3 ex5t3fP4
  set O3 := launhardtCircumcenter 13 10 12 ex5t3fP5 ex5t3fQ1
  have ho1 := launhardtCircumcenter_coord 10 9 10 ex5t3fP1 ex5t3fP2
  have ho2 := launhardtCircumcenter_coord 8 7 12 ex5t3fP3 ex5t3fP4
  have ho3 := launhardtCircumcenter_coord 13 10 12 ex5t3fP5 ex5t3fQ1; dsimp only at ho1 ho2 ho3
  rw [hsk1, show (10^2 + 9^2 - 10^2 : ℝ) / (2 * (9 * √319)) = 9 / (2 * √319) by ring,
    ex5t3fP1_def, ex5t3fP2_def] at ho1
  rw [hsk2, show (8^2 + 7^2 - 12^2 : ℝ) / (2 * (9 * √143)) = -31 / (18 * √143) by ring,
    ex5t3fP3_def, ex5t3fP4_def] at ho2
  rw [hsk3, show (13^2 + 10^2 - 12^2 : ℝ) / (2 * (15 * √231)) = 25 / (6 * √231) by ring,
    ex5t3fP5_def] at ho3
  simp only [planarCoord_zero, planarCoord_one] at ho1 ho2 ho3
  rw [← ex5t3fP1_def, ← ex5t3fP2_def] at ho1; rw [← ex5t3fP3_def, ← ex5t3fP4_def] at ho2
  rw [← ex5t3fP5_def] at ho3
  have hdx := sub_pos_box hq2x hqt.1; have hdy := sub_pos_box hq2y hqt.2
  have ho3b : Ivl (-2/100) (O3 0) (1/100) ∧ Ivl (817/100) (O3 1) (820/100) := by
    dsimp only [O3]; have mx := mul_pos_box ha3 (csub_pos_box 11 hq1y)
    have my := mul_pos_box ha3 (csub_pos_box 7 hq1x); refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
      linarith only [ho3.1, ho3.2, hq1x.1, hq1x.2, hq1y.1, hq1y.2, mx.1, mx.2, my.1, my.2]
  have ht3 := circleParam_box ex5t3fQTop_def rfl (61/100) (64/100)
    (mul_pos_box (sub_pos_box ho3b.1 hqt.1) hdx) (mul_neg_box (sub_pos_box ho3b.2 hqt.2) hdy)
    (add_box (sq_pos_box hdx) (sq_neg_box hdy))
  have hdx' := sub_pos_box hqt.1 hq2x; have hdy' := sub_pos_box hqt.2 hq2y
  have ho2b : Ivl (1271/100) (O2 0) (1272/100) ∧ Ivl (257/100) (O2 1) (258/100) := by
    dsimp only [O2]; refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith only [ho2.1, ho2.2, ha2.1, ha2.2]
  have ht2 := circleParam_box ex5t3fQ2_def rfl (18/100) (19/100)
    (mul_neg_box (sub_pos_box ho2b.1 hq2x) hdx') (mul_pos_box (sub_pos_box ho2b.2 hq2y) hdy')
    (add_box (sq_neg_box hdx') (sq_pos_box hdy'))
  have lw {m₁ m₂ m₃ : ℝ} {P₁ P₂ B Q W : EuclideanSpace ℝ (Fin 2)}
      (hQ : Q = launhardtAuxPoint m₁ m₂ m₃ P₁ P₂) (hW : W = launhardtCircleInter m₁ m₂ m₃ P₁ P₂ B)
      (i : Fin 2) := hW ▸ hQ ▸ circleInter_coord m₁ m₂ m₃ P₁ P₂ B i
  have hw3x := (lw ex5t3fQTop_def ex5t3fW3_def 0).symm ▸ linBox_pos (69/10) (76/10) hqt.1 ht3 hdx
  have hw3y := (lw ex5t3fQTop_def ex5t3fW3_def 1).symm ▸ linBox_neg (56/10) (62/10) hqt.2 ht3 hdy
  have hdw_x := sub_pos_box hw3x hq1x; have hdw_y := sub_pos_box hw3y hq1y
  have ho1b : Ivl (173/100) (O1 0) (175/100) ∧ Ivl (248/100) (O1 1) (250/100) := by
    dsimp only [O1]; refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith only [ho1.1, ho1.2, ha1.1, ha1.2]
  have ht1 := circleParam_box ex5t3fQ1_def rfl (61/100) (83/100)
    (mul_pos_box (sub_pos_box ho1b.1 hq1x) hdw_x) (mul_pos_box (sub_pos_box ho1b.2 hq1y) hdw_y)
    (add_box (sq_pos_box hdw_x) (sq_pos_box hdw_y))
  exact ⟨hq1x, hq2x, hqt.1, ht3, ht2, ht1, hw3x, hw3y,
    (lw ex5t3fQ2_def ex5t3fW2_def 0).symm ▸ linBox_neg (103/10) (106/10) hq2x ht2 hdx',
    (lw ex5t3fQ2_def ex5t3fW2_def 1).symm ▸ linBox_pos (30/10) (33/10) hq2y ht2 hdy',
    (lw ex5t3fQ1_def ex5t3fW1_def 0).symm ▸ linBox_pos (36/10) (62/10) hq1x ht1 hdw_x,
    (lw ex5t3fQ1_def ex5t3fW1_def 1).symm ▸ linBox_pos (37/10) (54/10) hq1y ht1 hdw_y,
    by linarith only [(mul_pos_box hdw_y (csub_pos_box 7 hq1x)).2,
      (mul_pos_box hdw_x (csub_pos_box 11 hq1y)).1]⟩

/-- Global optimality and force equilibrium of `(ex5t3fW1, ex5t3fW2, ex5t3fW3)` for Example
    `Ex5t3f`, establishing a 5-terminal 3-facility `IsEquilibriumWeberNetwork` attaining minimal
    cost `12 * dist ex5t3fQ2 ex5t3fQTop` and matching `ThWeberC`. -/
theorem ex5t3f_global_min_and_equilibrium :
    let pos := Sum.elim ![ex5t3fP1, ex5t3fP2, ex5t3fP3, ex5t3fP4, ex5t3fP5]
      ![ex5t3fW1, ex5t3fW2, ex5t3fW3]
    ex5t3fCost ex5t3fW1 ex5t3fW2 ex5t3fW3 = 12 * dist ex5t3fQ2 ex5t3fQTop ∧
    (∀ W₁' W₂' W₃', ex5t3fCost ex5t3fW1 ex5t3fW2 ex5t3fW3 ≤ ex5t3fCost W₁' W₂' W₃') ∧
    IsEquilibriumWeberNetwork trifacilityGraph (trifacilityEdgeWeight 10 9 8 7 13 10 12) pos ∧
    networkCost trifacilityGraph (trifacilityEdgeWeight 10 9 8 7 13 10 12) pos =
      ‖∑ j : Fin 5,
        (terminalWeight trifacilityGraph (trifacilityEdgeWeight 10 9 8 7 13 10 12) j : ℂ) *
          planarToComplex (pos (Sum.inl j)) *
          ((clockwiseAngle (planarCoord 1 0)
            (weberTermDir trifacilityGraph pos j)).toCircle : ℂ)‖ := by
  intro pos; obtain ⟨hw1, hw2, _, hw3, _, _, _, _⟩ := ex5t3f_weightTriangles_and_heron
  obtain ⟨hQ1x, hQ2x, hQtx, ht3, ht2, ht1, hW3x, hW3y, hW2x, hW2y, hW1x, hW1y, him3⟩ :=
    ex5t3f_boxes
  have ⟨hp1, hp2, hp3, hp4, hp5x, hp5y⟩ : ex5t3fP1 0 = 1 ∧ ex5t3fP2 1 = 1 ∧ ex5t3fP3 0 = 11 ∧
      ex5t3fP4 0 = 15 ∧ ex5t3fP5 0 = 7 ∧ ex5t3fP5 1 = 11 := by
    simp [ex5t3fP1_def, ex5t3fP2_def, ex5t3fP3_def, ex5t3fP4_def, ex5t3fP5_def]
  have hQtQ2 : ex5t3fQTop ≠ ex5t3fQ2 := hne_coord 0 (by linarith [hQtx.2, hQ2x.1])
  obtain ⟨_, hcosph3, _, hQW3, hPP3⟩ := launhardtCircleInter_spec (P₁ := ex5t3fP5)
    (P₂ := ex5t3fQ1) (B := ex5t3fQ2) hw3 (hne_coord 0 (by linarith [hp5x, hQ1x.2])) hQtQ2
    (by linarith [ht3.1]) (by linarith [ht3.2])
    (by rw [← ex5t3fW3_def, conj_planarCoord_im, hp5x, hp5y]; exact him3)
  obtain ⟨_, hcosph2, _, hQW2, hPP2⟩ := launhardtCircleInter_spec (P₁ := ex5t3fP3)
    (P₂ := ex5t3fP4) (B := ex5t3fQTop) hw2 (hne_coord 0 (by linarith [hp3, hp4])) hQtQ2.symm
    (by linarith [ht2.1]) (by linarith [ht2.2]) (by
      rw [← ex5t3fW2_def, conj_planarCoord_im, ex5t3fP3_def, ex5t3fP4_def]
      simp only [planarCoord_zero, planarCoord_one]; linarith [hW2x.2, hW2y.1])
  obtain ⟨hsbtw_Q1W1W3, hcosph1, _, hQW1, hPP1⟩ := launhardtCircleInter_spec (P₁ := ex5t3fP1)
    (P₂ := ex5t3fP2) (B := ex5t3fW3) hw1 (hne_coord 0 (by rw [ex5t3fP1_def, ex5t3fP2_def]; simp))
    (hne_coord 0 (by rw [← ex5t3fQ1_def]; linarith [hQ1x.2, hW3x.1])) (by linarith [ht1.1])
    (by linarith [ht1.2]) (by
      rw [← ex5t3fW1_def, conj_planarCoord_im, ex5t3fP1_def, ex5t3fP2_def]
      simp only [planarCoord_zero, planarCoord_one]; linarith [hW1x.1, hW1y.1])
  rw [← ex5t3fQTop_def, ← ex5t3fW3_def] at hcosph3 hQW3
  rw [← ex5t3fQ2_def, ← ex5t3fW2_def] at hcosph2 hQW2
  rw [← ex5t3fQ1_def, ← ex5t3fW1_def] at hsbtw_Q1W1W3 hcosph1 hQW1
  set t₃ := launhardtCircleParam 13 10 12 ex5t3fP5 ex5t3fQ1 ex5t3fQ2
  set t₂ := launhardtCircleParam 8 7 12 ex5t3fP3 ex5t3fP4 ex5t3fQTop
  have hW3l := ex5t3fW3_def.trans (congrArg (fun q ↦ AffineMap.lineMap q ex5t3fQ2 t₃)
    ex5t3fQTop_def)
  have hW2l : ex5t3fW2 = AffineMap.lineMap ex5t3fQTop ex5t3fQ2 (1 - t₂) := by
    rw [ex5t3fW2_def, launhardtCircleInter_def, ex5t3fQ2_def]
    simp only [AffineMap.lineMap_apply_module]; module
  have hsbtw_QtW3W2 : Sbtw ℝ ex5t3fQTop ex5t3fW3 ex5t3fW2 := hW3l ▸ hW2l ▸ (sbtw_lineMap_lt hQtQ2
    (by linarith [ht3.1]) (by linarith [ht3.2, ht2.2]) (by linarith [ht2.1])).1
  have hsbtw_QtW2Q2 : Sbtw ℝ ex5t3fQTop ex5t3fW2 ex5t3fQ2 :=
    hW2l ▸ sbtw_lineMap_local hQtQ2 (by linarith [ht2.2]) (by linarith [ht2.1])
  obtain ⟨hbi_eq, _⟩ := bifacilityWeberCost_min_of_cospherical hw3 hw2 hsbtw_QtW3W2.wbtw
    hsbtw_QtW2Q2.wbtw hcosph3 hQW3 hPP3 hcosph2 hQW2 hPP2
  rw [← ex5t3fQTop_def, ← ex5t3fQ2_def, dist_comm ex5t3fQTop ex5t3fQ2] at hbi_eq
  have hptol1 := weighted_ptolemy_eq_of_cospherical_of_sbtw hw1 hcosph1 hQW1 hPP1
  rw [← ex5t3fQ1_def] at hptol1
  have hcost_eq : ex5t3fCost ex5t3fW1 ex5t3fW2 ex5t3fW3 = 12 * dist ex5t3fQ2 ex5t3fQTop := by
    rw [← hbi_eq, bifacilityWeberCost_def, ex5t3fCost_def, dist_comm ex5t3fW3 ex5t3fP5,
      dist_comm ex5t3fW2 ex5t3fP3, dist_comm ex5t3fW2 ex5t3fP4, dist_comm ex5t3fW3 ex5t3fW2,
      dist_comm ex5t3fW3 ex5t3fQ1]
    linarith [hptol1, congr_arg ((10 : ℝ) * ·) (dist_add_dist_eq_iff.mpr hsbtw_Q1W1W3.wbtw)]
  have hmin : ∀ W₁' W₂' W₃', ex5t3fCost ex5t3fW1 ex5t3fW2 ex5t3fW3 ≤ ex5t3fCost W₁' W₂' W₃' :=
    fun W₁' W₂' W₃' ↦ hcost_eq ▸ (ex5t3f_phantom_lower_bound W₁' W₂' W₃').2.2
  have hne : ex5t3fP1 ≠ ex5t3fW1 ∧ ex5t3fP2 ≠ ex5t3fW1 ∧ ex5t3fP3 ≠ ex5t3fW2 ∧
      ex5t3fP4 ≠ ex5t3fW2 ∧ ex5t3fP5 ≠ ex5t3fW3 ∧ ex5t3fW1 ≠ ex5t3fW3 ∧ ex5t3fW2 ≠ ex5t3fW3 :=
    ⟨hne_coord 0 (by linarith [hp1, hW1x.1]), hne_coord 1 (by linarith [hp2, hW1y.1]),
     hne_coord 0 (by linarith [hp3, hW2x.2]), hne_coord 0 (by linarith [hp4, hW2x.2]),
     hne_coord 1 (by linarith [hp5y, hW3y.2]), hne_coord 0 (by linarith [hW1x.2, hW3x.1]),
     hne_coord 0 (by linarith [hW2x.1, hW3x.2])⟩
  have heq := weberTreeGraph_isEquilibriumWeberNetwork trifacilityEdges
    (trifacilityEdgeWeight 10 9 8 7 13 10 12)
    ![ex5t3fP1, ex5t3fP2, ex5t3fP3, ex5t3fP4, ex5t3fP5] ![ex5t3fW1, ex5t3fW2, ex5t3fW3]
    (fun j ↦ if j.val < 2 then 0 else if j.val < 4 then 1 else 2)
    (fun j v ↦ by rcases v with k | r <;> [skip; fin_cases j <;> fin_cases r] <;>
      simp [trifacilityEdges])
    (by simp [trifacilityEdges, trifacilityEdgeWeight]) (by simp [trifacilityEdges, hne])
    fun W' ↦ by
      change networkCost trifacilityGraph _ _ ≤ networkCost trifacilityGraph _ _
      rw [show W' = ![W' 0, W' 1, W' 2] by ext i; fin_cases i <;> rfl,
        networkCost_trifacilityGraph_ex5t3f, networkCost_trifacilityGraph_ex5t3f]
      exact hmin _ _ _
  exact ⟨hcost_eq, hmin, heq, heq.cost_eq_norm_sum (by rw [norm_planarCoord]; norm_num)⟩

/-- **Erratum counterexamples and corrected law-of-cosines values (lines 771–781 of
    `arXiv:2102.03303v1`)**:
    1. All six true law-of-cosines values for `γ₁, γ₂, γ₃, γ₄, α₁, α₂` equal `5/16`, `71/104`,
       `43/56`, `53/64`, `9/20`, `119/200`.
    2. On lines 773–774, the printed numerators `m₄² + m̃₂₃² - m₄²` and `m₃² + m̃₂₃² - m₃²`
       evaluate to `6 / 7` and `3 / 4`, strictly disagreeing with
       `weightAngleCos 8 12 7 = 43 / 56` and `weightAngleCos 7 12 8 = 53 / 64`.
    3. On line 779, omitting the terminal factors `z₁, z₂` in `q₁` collapses the printed
       expression to `1`, strictly disagreeing with `planarToComplex ex5t3fQ1`. -/
theorem ex5t3f_errata_counterexamples :
    weightAngleCos 13 10 12 = 5 / 16 ∧ weightAngleCos 10 12 13 = 71 / 104 ∧
    weightAngleCos 8 12 7 = 43 / 56 ∧ weightAngleCos 7 12 8 = 53 / 64 ∧
    weightAngleCos 10 9 10 = 9 / 20 ∧ weightAngleCos 9 10 10 = 119 / 200 ∧
    ((7 : ℝ) ^ 2 + 12 ^ 2 - 7 ^ 2) / (2 * 12 * 7) ≠ weightAngleCos 8 12 7 ∧
    ((8 : ℝ) ^ 2 + 12 ^ 2 - 8 ^ 2) / (2 * 12 * 8) ≠ weightAngleCos 7 12 8 ∧
    (let α := weightAngles 10 9 10
     (1 / (10 : ℂ)) * ((10 : ℂ) * (Real.cos α.2.1 + Complex.I * Real.sin α.2.1) +
        (9 : ℂ) * (Real.cos (2 * Real.pi - α.1) + Complex.I * Real.sin (2 * Real.pi - α.1))) = 1 ∧
     planarToComplex ex5t3fQ1 ≠ 1) := by
  have hc : weightAngleCos 13 10 12 = 5 / 16 ∧ weightAngleCos 10 12 13 = 71 / 104 ∧
      weightAngleCos 8 12 7 = 43 / 56 ∧ weightAngleCos 7 12 8 = 53 / 64 ∧
      weightAngleCos 10 9 10 = 9 / 20 ∧ weightAngleCos 9 10 10 = 119 / 200 := by
    simp only [weightAngleCos_def]; norm_num
  refine ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2,
    (by rw [hc.2.2.1]; norm_num), (by rw [hc.2.2.2.1]; norm_num), ?_, fun hq ↦ ?_⟩
  · have h1 := launhardtAuxComplex_eq_trig ex5t3f_weightTriangles_and_heron.1 1 1; dsimp at h1
    rw [show launhardtAuxComplex 10 9 10 1 1 = 1 by rw [launhardtAuxComplex_def]; push_cast; ring]
      at h1
    rw [Real.cos_two_pi_sub, Real.sin_two_pi_sub, Complex.ofReal_neg]; linear_combination -h1
  · have hre := congr_arg Complex.re hq
    rw [ex5t3fQ_eq_coord.1, planarToComplex_planarCoord] at hre
    simp at hre; linarith [ex5t3f_sqrt_bounds.2.2.1, hre]

/-- Source discrepancy witness (`Steiner_length_US2021.tex:736`): omitting the inter-facility
term `12 * dist W₂ W₃` from the reduced 4-terminal 2-facility objective allows `(W₂, W₃) =
(P₃, P₅)` to achieve cost strictly below the optimal trifacility cost `ex5t3fCost`. -/
theorem ex5t3f_erratum_printed_reduced_cost :
    10 * dist ex5t3fQ1 ex5t3fP5 + 8 * dist ex5t3fP3 ex5t3fP3 +
        7 * dist ex5t3fP4 ex5t3fP3 + 13 * dist ex5t3fP5 ex5t3fP5 <
      ex5t3fCost ex5t3fW1 ex5t3fW2 ex5t3fW3 := by
  have h319 := ex5t3f_sqrt_bounds.2.2
  have hq1_0 : (-14 / 10 : ℝ) < ex5t3fQ1 0 ∧ ex5t3fQ1 0 < -13 / 10 := by
    rw [ex5t3fQ_eq_coord.1, planarCoord_zero]; constructor <;> linarith [h319.1, h319.2]
  have hq1_1 : (7 / 10 : ℝ) < ex5t3fQ1 1 ∧ ex5t3fQ1 1 < 8 / 10 := by
    rw [ex5t3fQ_eq_coord.1, planarCoord_one]; constructor <;> linarith [h319.1, h319.2]
  have hd1 : dist ex5t3fQ1 ex5t3fP5 < 14 := lt_of_pow_lt_pow_left₀ 2 (by norm_num) (by
    rw [← planarCoord_eta ex5t3fQ1, ex5t3fP5_def, dist_planarCoord, Real.sq_sqrt (by positivity)]
    nlinarith [hq1_0.1, hq1_0.2, hq1_1.1, hq1_1.2])
  have hd2 : dist ex5t3fP4 ex5t3fP3 < 5 := lt_of_pow_lt_pow_left₀ 2 (by norm_num) (by
    rw [ex5t3fP4_def, ex5t3fP3_def, dist_planarCoord, Real.sq_sqrt (by positivity)]; norm_num)
  have hcost : (267229643 / 1000000 : ℝ) < ex5t3fCost ex5t3fW1 ex5t3fW2 ex5t3fW3 :=
    ex5t3f_global_min_and_equilibrium.1.symm ▸ ex5t3f_cost_trig_and_radicals.2.2.2.2.1
  rw [dist_self, dist_self]; linarith

end Papers.arxiv_2102_03303
