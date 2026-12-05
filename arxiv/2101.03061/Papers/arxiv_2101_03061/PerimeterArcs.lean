module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Csenge Lili Ködmön, Zsolt Lángi, "Extremal convex polygons inscribed in a given convex polygon",
arXiv:2101.03061, https://arxiv.org/abs/2101.03061. Original paper copyright (c) 2021 the authors,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2101_03061.PerimeterStructure

/-!
# Admissible Boundary Polygonal Curves and Shortest Arc Lengths

Foundational definitions and algebraic/geometric properties of admissible boundary polygonal curves
$\Gamma_{i, i+k}$ and shortest arc lengths $\Pi_{i, i+k}$ for the dynamic-programming algorithm in
Section 3.1 (lines 314–333) of Ködmön and Lángi (`arXiv:2101.03061`).

## Main declarations

* `chainLength`, `dist_endpoints_le_chainLength`, `chainLength_subchain_le`
* `IsBoundaryArc`, `isBoundaryArc_boundary_polyline`, `minArcLength`,
  `minArcLength_one`, `minArcLength_two`
* `intermediateUsedVertices`, `intermediateUsedVertices_one`,
  `intermediateUsedVertices_two_eq_empty_of_optimal`
* `isBoundaryArc_split`, `isBoundaryArc_concat`
* `boundaryParam_add_nat_add_eq_edgePath`, `boundaryParam_add_nat_eq_apply`,
  `shifted_param_eq_of_apply_eq`, `shifted_param_mem_Icc_of_mem_edgeSet`,
  `global_min_dist_add_of_Icc_min`

## Source correspondence

* `arxiv_re_revised.tex` (``,
  lines 314–333): `IsBoundaryArc`, `minArcLength`, `minArcLength_one`, `minArcLength_two`,
  `isBoundaryArc_split`, `isBoundaryArc_concat`.
-/

public section

open Module Set Polygon
open scoped Real RealInnerProductSpace EuclideanGeometry

namespace Papers.arxiv_2101_03061

/-! ### Section 1: Shifted Boundary Parameters and Convexity of Distance Sums -/

section ShiftedBoundary

private lemma finRotate_val_eq_pa {n : ℕ} [NeZero n] (x : Fin n) :
    (finRotate n x).val = (x.val + 1) % n := by
  by_cases h : x.val + 1 < n
  · rw [Fin.coe_finRotate_of_add_one_lt h, Nat.mod_eq_of_lt h]
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
    rw [show x = Fin.last m from Fin.ext (by have := x.isLt; simp; omega), finRotate_last]; simp

private lemma val_iterate_finRotate_pa {n : ℕ} [NeZero n] (t : ℕ) (i : Fin n) :
    ((finRotate n)^[t] i).val = (i.val + t) % n := by
  induction t with
  | zero => simp [Nat.mod_eq_of_lt i.isLt]
  | succ t ih =>
      rw [Function.iterate_succ_apply', finRotate_val_eq_pa, ih, Nat.mod_add_mod, add_assoc]

private lemma iterate_finRotate_n_pa {n : ℕ} [NeZero n] (i : Fin n) :
    (finRotate n)^[n] i = i :=
  Fin.ext (by rw [val_iterate_finRotate_pa, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt])

/-- Shifted boundary parametrization along edge `(finRotate n)^[r] i`. -/
theorem boundaryParam_add_nat_add_eq_edgePath {E : Type*} [NormedAddCommGroup E] [Module ℝ E]
    {n : ℕ} [NeZero n] (C : Polygon E n) (i : Fin n) (r : ℕ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    C.boundaryParam ((i.val : ℝ) + ((r : ℝ) + s)) =
      C.edgePath ℝ ((finRotate n)^[r] i) s := by
  set j := (finRotate n)^[r] i
  have hj : j.val = (i.val + r) % n := val_iterate_finRotate_pa r i
  have hdiv : i.val + r = n * ((i.val + r) / n) + j.val := by
    rw [hj]; exact (Nat.div_add_mod (i.val + r) n).symm
  have hcast : (i.val : ℝ) + ((r : ℝ) + s) =
      ((j.val : ℝ) + s) + ((i.val + r) / n : ℕ) * (n : ℝ) := by
    have h1 : ((i.val + r : ℕ) : ℝ) = (n : ℝ) * ((i.val + r) / n : ℕ) + (j.val : ℝ) := by
      exact_mod_cast hdiv
    push_cast at h1; linarith
  rw [hcast, C.periodic_boundaryParam.nat_mul ((i.val + r) / n) ((j.val : ℝ) + s),
    C.boundaryParam_natCast_add j hs]

/-- Shifted integer boundary parametrization evaluates to the rotated polygon vertex. -/
theorem boundaryParam_add_nat_eq_apply {E : Type*} [NormedAddCommGroup E] [Module ℝ E]
    {n : ℕ} [NeZero n] (C : Polygon E n) (i : Fin n) (r : ℕ) :
    C.boundaryParam ((i.val : ℝ) + (r : ℝ)) = C ((finRotate n)^[r] i) := by
  have h := boundaryParam_add_nat_add_eq_edgePath C i r (s := 0) ⟨le_rfl, zero_le_one⟩
  simpa [edgePath] using h

private lemma boundaryParam_eq_of_abs_sub_lt {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Fact (finrank ℝ E = 2)] {o : Orientation ℝ E (Fin 2)}
    {n : ℕ} [NeZero n] {C : Polygon E n} (hC : C.IsStrictlyPosConvex o) {a b : ℝ}
    (habs : |a - b| < (n : ℝ)) (heq : C.boundaryParam a = C.boundaryParam b) : a = b := by
  have hadd := (hC.isSimple.boundaryParam_eq_boundaryParam_iff).mp heq
  rw [QuotientAddGroup.eq_iff_sub_mem, AddSubgroup.mem_zmultiples_iff] at hadd
  obtain ⟨m, hm⟩ := hadd
  rw [zsmul_eq_mul] at hm
  have hsub : a - b = (m : ℝ) * (n : ℝ) := hm.symm
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hmn : |(m : ℝ)| * (n : ℝ) < (n : ℝ) := by
    calc |(m : ℝ)| * (n : ℝ) = |(m : ℝ) * (n : ℝ)| := by rw [abs_mul, abs_of_pos hn_pos]
      _ = |a - b| := by rw [← hsub]
      _ < (n : ℝ) := habs
  have hm_lt1 : |(m : ℝ)| < 1 := by nlinarith
  have hm0 : m = 0 := by
    have : ((|m| : ℤ) : ℝ) < (1 : ℤ) := by simpa using hm_lt1
    have hlt : |m| < 1 := by exact_mod_cast this
    rcases abs_cases m with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
  rw [hm0] at hsub; simp at hsub; linarith

/-- On `[0, k]` (`k ≤ n`), hitting an intermediate vertex `C ((finRotate n)^[u] i)` (`1 ≤ u < k`)
uniquely forces the shifted boundary parameter `t = u`. -/
theorem shifted_param_eq_of_apply_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fact (finrank ℝ E = 2)] {o : Orientation ℝ E (Fin 2)} {n : ℕ} [NeZero n] {C : Polygon E n}
    (hC : C.IsStrictlyPosConvex o) {i : Fin n} {k u : ℕ} (hk : k ≤ n) (hu1 : 1 ≤ u) (huk : u < k)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (k : ℝ))
    (heq : C.boundaryParam ((i.val : ℝ) + t) = C ((finRotate n)^[u] i)) : t = (u : ℝ) := by
  rw [← boundaryParam_add_nat_eq_apply C i u] at heq
  have h1 : (1 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu1
  have h2 : (u : ℝ) ≤ (n : ℝ) - 1 := by
    have : (u : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (by omega : u + 1 ≤ n)
    linarith
  have h3 : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk
  have habs : |((i.val : ℝ) + t) - ((i.val : ℝ) + (u : ℝ))| < (n : ℝ) := by
    rw [show ((i.val : ℝ) + t) - ((i.val : ℝ) + (u : ℝ)) = t - (u : ℝ) by ring, abs_lt]
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have h := boundaryParam_eq_of_abs_sub_lt hC habs heq
  linarith

/-- On `[0, k]` (`k ≤ n`), lying on an intermediate side `(finRotate n)^[r] i` (`1 ≤ r ≤ k - 2`)
forces the shifted boundary parameter `t ∈ [r, r + 1]`. -/
theorem shifted_param_mem_Icc_of_mem_edgeSet {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Fact (finrank ℝ E = 2)] {o : Orientation ℝ E (Fin 2)}
    {n : ℕ} [NeZero n] {C : Polygon E n} (hC : C.IsStrictlyPosConvex o) {i : Fin n} {k r : ℕ}
    (hk : k ≤ n) (hr1 : 1 ≤ r) (hrk : r + 2 ≤ k) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (k : ℝ))
    (hmem : C.boundaryParam ((i.val : ℝ) + t) ∈ C.edgeSet ℝ ((finRotate n)^[r] i)) :
    t ∈ Icc (r : ℝ) ((r : ℝ) + 1) := by
  rw [edgeSet_eq_image_edgePath] at hmem
  obtain ⟨s, hs, hse⟩ := hmem
  rw [← boundaryParam_add_nat_add_eq_edgePath C i r hs] at hse
  have h1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
  have h2 : (r : ℝ) + 1 ≤ (n : ℝ) - 1 := by
    have : (r : ℝ) + 2 ≤ (n : ℝ) := by exact_mod_cast (by omega : r + 2 ≤ n)
    linarith
  have h3 : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk
  have habs : |((i.val : ℝ) + t) - ((i.val : ℝ) + ((r : ℝ) + s))| < (n : ℝ) := by
    rw [show ((i.val : ℝ) + t) - ((i.val : ℝ) + ((r : ℝ) + s)) = t - ((r : ℝ) + s) by ring,
      abs_lt]
    exact ⟨by linarith [ht.1, hs.2], by linarith [ht.2, hs.1]⟩
  have heq := boundaryParam_eq_of_abs_sub_lt hC habs hse.symm
  have ht_eq : t = (r : ℝ) + s := by linarith
  rw [ht_eq]; exact ⟨by linarith [hs.1], by linarith [hs.2]⟩

/-- Any interior minimizer `t₀ ∈ (0, 1)` of `t ↦ dist q₁ (lineMap a b t) + dist (lineMap a b t) q₂`
on `[0, 1]` is automatically a global minimizer on the full affine line `affineSpan ℝ {a, b}`,
by convexity of the Euclidean distance sum. -/
theorem global_min_dist_add_of_Icc_min {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b q₁ q₂ : E} {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo (0 : ℝ) 1)
    (hmin : ∀ t ∈ Icc (0 : ℝ) 1,
      dist q₁ (AffineMap.lineMap a b t₀) + dist (AffineMap.lineMap a b t₀) q₂ ≤
      dist q₁ (AffineMap.lineMap a b t) + dist (AffineMap.lineMap a b t) q₂)
    (x : E) (hx : x ∈ affineSpan ℝ ({a, b} : Set E)) :
    dist q₁ (AffineMap.lineMap a b t₀) + dist (AffineMap.lineMap a b t₀) q₂ ≤
      dist q₁ x + dist x q₂ := by
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq] at hx
  obtain ⟨t, rfl⟩ := hx
  by_cases ht : t = t₀
  · rw [ht]
  · set δ := min t₀ (1 - t₀)
    have hδ : 0 < δ := lt_min ht₀.1 (sub_pos.mpr ht₀.2)
    have htd : 0 < |t - t₀| := abs_pos.mpr (sub_ne_zero.mpr ht)
    set θ := min ((1 : ℝ) / 2) (δ / |t - t₀|)
    have hθ0 : 0 < θ := lt_min (by norm_num) (div_pos hδ htd)
    have hθ1 : θ ≤ 1 := (min_le_left _ _).trans (by norm_num)
    have hθd : θ * |t - t₀| ≤ δ := by
      calc θ * |t - t₀| ≤ (δ / |t - t₀|) * |t - t₀| :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) htd.le
        _ = δ := div_mul_cancel₀ δ htd.ne'
    set s := (1 - θ) * t₀ + θ * t
    have hs_mem : s ∈ Icc (0 : ℝ) 1 := by
      have hdiff : |s - t₀| ≤ δ := by
        rw [show s - t₀ = θ * (t - t₀) by ring, abs_mul, abs_of_pos hθ0]; exact hθd
      rw [abs_le] at hdiff
      exact ⟨by linarith [min_le_left t₀ (1 - t₀), hdiff.1],
        by linarith [min_le_right t₀ (1 - t₀), hdiff.2]⟩
    have hline : AffineMap.lineMap a b s =
        (1 - θ) • AffineMap.lineMap a b t₀ + θ • AffineMap.lineMap a b t := by
      simp only [AffineMap.lineMap_apply_module, s]; module
    have hdist1 : dist q₁ (AffineMap.lineMap a b s) ≤
        (1 - θ) * dist q₁ (AffineMap.lineMap a b t₀) + θ * dist q₁ (AffineMap.lineMap a b t) := by
      rw [dist_eq_norm, dist_eq_norm, dist_eq_norm, hline,
        show q₁ - ((1 - θ) • AffineMap.lineMap a b t₀ + θ • AffineMap.lineMap a b t) =
          (1 - θ) • (q₁ - AffineMap.lineMap a b t₀) + θ • (q₁ - AffineMap.lineMap a b t) by module]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.mpr hθ1), abs_of_pos hθ0]
    have hdist2 : dist (AffineMap.lineMap a b s) q₂ ≤
        (1 - θ) * dist (AffineMap.lineMap a b t₀) q₂ + θ * dist (AffineMap.lineMap a b t) q₂ := by
      rw [dist_eq_norm, dist_eq_norm, dist_eq_norm, hline,
        show ((1 - θ) • AffineMap.lineMap a b t₀ + θ • AffineMap.lineMap a b t) - q₂ =
          (1 - θ) • (AffineMap.lineMap a b t₀ - q₂) + θ • (AffineMap.lineMap a b t - q₂) by module]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.mpr hθ1), abs_of_pos hθ0]
    have hle := hmin s hs_mem
    nlinarith

end ShiftedBoundary

/-! ### Section 2: Polygonal Chains and Admissible Boundary Arcs -/

section ChainLength

variable {E : Type*} [PseudoMetricSpace E]

/-- Length of a polygonal chain `pts : Fin (m + 1) → E`. -/
noncomputable def chainLength {m : ℕ} (pts : Fin (m + 1) → E) : ℝ :=
  ∑ t : Fin m, dist (pts t.castSucc) (pts t.succ)

theorem chainLength_def {m : ℕ} (pts : Fin (m + 1) → E) :
    chainLength pts = ∑ t : Fin m, dist (pts t.castSucc) (pts t.succ) := by rfl

theorem chainLength_nonneg {m : ℕ} (pts : Fin (m + 1) → E) : 0 ≤ chainLength pts :=
  Finset.sum_nonneg fun _ _ ↦ dist_nonneg

private noncomputable def chainStep {m : ℕ} (pts : Fin (m + 1) → E) (t : ℕ) : ℝ :=
  if h : t < m then dist (pts ⟨t, by omega⟩) (pts ⟨t + 1, by omega⟩) else 0

private lemma chainLength_eq_sum_chainStep {m : ℕ} (pts : Fin (m + 1) → E) :
    chainLength pts = ∑ t ∈ Finset.range m, chainStep pts t := by
  rw [chainLength_def, ← Fin.sum_univ_eq_sum_range (chainStep pts)]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  simp only [chainStep, t.isLt, ↓reduceDIte]; rfl

private lemma dist_le_sum_Ico_chainStep {m : ℕ} (pts : Fin (m + 1) → E) :
    ∀ {a b : ℕ} (hab : a ≤ b) (hb : b ≤ m),
      dist (pts ⟨a, by omega⟩) (pts ⟨b, by omega⟩) ≤
        ∑ t ∈ Finset.Ico a b, chainStep pts t := by
  intro a b hab hb
  induction b with
  | zero =>
      have ha : a = 0 := by omega
      subst ha; simp
  | succ b ih =>
      rcases eq_or_lt_of_le hab with rfl | hlt
      · simp
      · have hab' : a ≤ b := by omega
        rw [Finset.sum_Ico_succ_top hab']
        have hbm : b < m := by omega
        have hstep : chainStep pts b = dist (pts ⟨b, by omega⟩) (pts ⟨b + 1, by omega⟩) := by
          simp [chainStep, hbm]
        rw [hstep]
        linarith [dist_triangle (pts ⟨a, by omega⟩) (pts ⟨b, by omega⟩) (pts ⟨b + 1, by omega⟩),
          ih hab' (by omega)]

/-- Straight-line distance between the endpoints of a polygonal chain is at most its length. -/
theorem dist_endpoints_le_chainLength {m : ℕ} (pts : Fin (m + 1) → E) :
    dist (pts 0) (pts (Fin.last m)) ≤ chainLength pts := by
  have h := dist_le_sum_Ico_chainStep pts (Nat.zero_le m) le_rfl
  rw [Nat.Ico_zero_eq_range, ← chainLength_eq_sum_chainStep] at h
  simpa [Fin.last] using h

/-- Passing to any monotone subchain preserving endpoints does not increase `chainLength`. -/
theorem chainLength_subchain_le {m r : ℕ} (pts : Fin (m + 1) → E) (idx : Fin (r + 1) → Fin (m + 1))
    (hmono : Monotone idx) (h0 : idx 0 = 0) (hlast : idx (Fin.last r) = Fin.last m) :
    chainLength (pts ∘ idx) ≤ chainLength pts := by
  have hstep : ∀ s : Fin r,
      dist (pts (idx s.castSucc)) (pts (idx s.succ)) ≤
        ∑ t ∈ Finset.Ico (idx s.castSucc).val (idx s.succ).val, chainStep pts t := fun s ↦ by
    have hle : (idx s.castSucc).val ≤ (idx s.succ).val :=
      Fin.le_def.mp (hmono (Fin.le_def.mpr (Nat.le_succ s.val)))
    exact dist_le_sum_Ico_chainStep pts hle (Nat.le_of_lt_succ (idx s.succ).isLt)
  have htele : ∀ k : ℕ, (hk : k ≤ r) →
      ∑ s ∈ Finset.range k,
        (if hs : s < r then
          ∑ t ∈ Finset.Ico (idx ⟨s, by omega⟩).val (idx ⟨s + 1, by omega⟩).val, chainStep pts t
        else 0) =
      ∑ t ∈ Finset.Ico (idx 0).val (idx ⟨k, by omega⟩).val, chainStep pts t := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
        rw [Finset.sum_range_succ, ih (by omega), dite_eq_left (by omega)]
        have h0k : (idx 0).val ≤ (idx ⟨k, by omega⟩).val := Fin.le_def.mp (hmono (Fin.zero_le _))
        have hkk1 : (idx ⟨k, by omega⟩).val ≤ (idx ⟨k + 1, by omega⟩).val :=
          Fin.le_def.mp (hmono (Fin.le_def.mpr (Nat.le_succ k)))
        exact Finset.sum_Ico_consecutive _ h0k hkk1
  calc chainLength (pts ∘ idx)
      = ∑ s : Fin r, dist (pts (idx s.castSucc)) (pts (idx s.succ)) := rfl
    _ ≤ ∑ s : Fin r, ∑ t ∈ Finset.Ico (idx s.castSucc).val (idx s.succ).val, chainStep pts t :=
        Finset.sum_le_sum fun s _ ↦ hstep s
    _ = ∑ s ∈ Finset.range r,
          (if hs : s < r then
            ∑ t ∈ Finset.Ico (idx ⟨s, by omega⟩).val (idx ⟨s + 1, by omega⟩).val, chainStep pts t
          else 0) := by
        rw [← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        simp only [s.isLt, ↓reduceDIte]; rfl
    _ = ∑ t ∈ Finset.Ico (idx 0).val (idx (Fin.last r)).val, chainStep pts t := htele r le_rfl
    _ = chainLength pts := by
        rw [h0, hlast, Fin.val_zero, Fin.val_last, Nat.Ico_zero_eq_range,
          chainLength_eq_sum_chainStep]

end ChainLength

section BoundaryArcDefs

variable {E : Type*} [NormedAddCommGroup E] [Module ℝ E]

/-- An admissible boundary polygonal curve $\Gamma_{i, i+k}$ (lines 314–319):
`pts : Fin (m + 1) → E` starts at `C i`, ends at `C ((finRotate n)^[k] i)`, moves monotonically
along `C.boundary ℝ` in counterclockwise order with shifted boundary parameters
`0 = τ 0 ≤ … ≤ τ m = k`, and visits every side `(finRotate n)^[r] i` for `r < k`. -/
structure IsBoundaryArc {n : ℕ} [NeZero n] (C : Polygon E n) (i : Fin n) (k : ℕ) {m : ℕ}
    (pts : Fin (m + 1) → E) : Prop where
  /-- Monotone boundary parametrization from `0` to `k` shifted by `i`. -/
  exists_param : ∃ τ : Fin (m + 1) → ℝ,
    τ 0 = 0 ∧ τ (Fin.last m) = (k : ℝ) ∧ Monotone τ ∧
    ∀ t : Fin (m + 1), pts t = C.boundaryParam ((i.val : ℝ) + τ t)
  /-- Every side `p_{i+r} p_{i+r+1}` for `r < k` contains at least one vertex of `pts`. -/
  covers_side : ∀ r : ℕ, r < k → ∃ t : Fin (m + 1), pts t ∈ C.edgeSet ℝ ((finRotate n)^[r] i)

theorem isBoundaryArc_iff {n : ℕ} [NeZero n] {C : Polygon E n} {i : Fin n} {k m : ℕ}
    {pts : Fin (m + 1) → E} :
    IsBoundaryArc C i k pts ↔
      (∃ τ : Fin (m + 1) → ℝ, τ 0 = 0 ∧ τ (Fin.last m) = (k : ℝ) ∧ Monotone τ ∧
        ∀ t : Fin (m + 1), pts t = C.boundaryParam ((i.val : ℝ) + τ t)) ∧
      (∀ r : ℕ, r < k → ∃ t : Fin (m + 1), pts t ∈ C.edgeSet ℝ ((finRotate n)^[r] i)) :=
  ⟨fun h ↦ ⟨h.1, h.2⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂⟩⟩

theorem IsBoundaryArc.start_eq {n : ℕ} [NeZero n] {C : Polygon E n} {i : Fin n} {k m : ℕ}
    {pts : Fin (m + 1) → E} (h : IsBoundaryArc C i k pts) : pts 0 = C i := by
  obtain ⟨τ, h0, -, -, hpt⟩ := h.exists_param
  rw [hpt 0, h0, add_zero, C.boundaryParam_natCast i]

theorem IsBoundaryArc.end_eq {n : ℕ} [NeZero n] {C : Polygon E n} {i : Fin n} {k m : ℕ}
    {pts : Fin (m + 1) → E} (h : IsBoundaryArc C i k pts) :
    pts (Fin.last m) = C ((finRotate n)^[k] i) := by
  obtain ⟨τ, -, hk, -, hpt⟩ := h.exists_param
  rw [hpt (Fin.last m), hk, boundaryParam_add_nat_eq_apply]

theorem IsBoundaryArc.mem_boundary {n : ℕ} [NeZero n] {C : Polygon E n} {i : Fin n} {k m : ℕ}
    {pts : Fin (m + 1) → E} (h : IsBoundaryArc C i k pts) (t : Fin (m + 1)) :
    pts t ∈ C.boundary ℝ := by
  obtain ⟨τ, -, -, -, hpt⟩ := h.exists_param
  rw [hpt t]; exact C.boundaryParam_mem_boundary _

/-- The boundary polyline `p_i, p_{i+1}, …, p_{i+k}` is an admissible boundary arc for any `k`. -/
theorem isBoundaryArc_boundary_polyline {n : ℕ} [NeZero n] (C : Polygon E n) (i : Fin n) (k : ℕ) :
    IsBoundaryArc C i k (fun t : Fin (k + 1) ↦ C ((finRotate n)^[t.val] i)) := by
  refine ⟨⟨fun t ↦ (t.val : ℝ), by simp, by simp,
    fun a b hab ↦ Nat.cast_le.mpr (Fin.le_def.mp hab),
    fun t ↦ (boundaryParam_add_nat_eq_apply C i t.val).symm⟩, fun r hr ↦ ?_⟩
  exact ⟨⟨r, by omega⟩, C.apply_mem_edgeSet_self ℝ ((finRotate n)^[r] i)⟩

/-- Shortest admissible boundary arc length $\Pi_{i, i+k}$ (line 320). -/
noncomputable def minArcLength {n : ℕ} [NeZero n] (C : Polygon E n) (i : Fin n) (k : ℕ) : ℝ :=
  sInf {L : ℝ | ∃ (m : ℕ) (pts : Fin (m + 1) → E), IsBoundaryArc C i k pts ∧ chainLength pts = L}

theorem minArcLength_def {n : ℕ} [NeZero n] (C : Polygon E n) (i : Fin n) (k : ℕ) :
    minArcLength C i k =
      sInf {L : ℝ | ∃ (m : ℕ) (pts : Fin (m + 1) → E),
        IsBoundaryArc C i k pts ∧ chainLength pts = L} := by rfl

theorem minArcLength_nonneg {n : ℕ} [NeZero n] (C : Polygon E n) (i : Fin n) (k : ℕ) :
    0 ≤ minArcLength C i k :=
  Real.sInf_nonneg fun _ ⟨_, pts, _, hL⟩ ↦ hL ▸ chainLength_nonneg pts

theorem minArcLength_le {n : ℕ} [NeZero n] {C : Polygon E n} {i : Fin n} {k m : ℕ}
    {pts : Fin (m + 1) → E} (h : IsBoundaryArc C i k pts) :
    minArcLength C i k ≤ chainLength pts :=
  csInf_le ⟨0, fun _ ⟨_, p, _, hL⟩ ↦ hL ▸ chainLength_nonneg p⟩ ⟨m, pts, h, rfl⟩

/-- Base case `k = 1` (line 322): $\Pi_{i, i+1} = |p_i p_{i+1}|$. -/
theorem minArcLength_one {n : ℕ} [NeZero n] (C : Polygon E n) (i : Fin n) :
    minArcLength C i 1 = dist (C i) (C (finRotate n i)) := by
  refine le_antisymm ?_ ?_
  · have h := minArcLength_le (isBoundaryArc_boundary_polyline C i 1)
    simpa [chainLength_def] using h
  · refine le_csInf ⟨_, ⟨1, _, isBoundaryArc_boundary_polyline C i 1, rfl⟩⟩ ?_
    rintro _ ⟨m, pts, hpts, rfl⟩
    have hle := dist_endpoints_le_chainLength pts
    rwa [hpts.start_eq, hpts.end_eq, Function.iterate_one] at hle

/-- The two-point chord `p_i p_{i+2}` is an admissible boundary arc of span `2`. -/
theorem isBoundaryArc_two {n : ℕ} [NeZero n] (C : Polygon E n) (i : Fin n) :
    IsBoundaryArc C i 2 (fun t : Fin 2 ↦ if t.val = 0 then C i else C ((finRotate n)^[2] i)) := by
  refine ⟨⟨fun t ↦ if t.val = 0 then 0 else ((2 : ℕ) : ℝ), by simp, by simp [Fin.last],
    fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp at hab ⊢,
    fun t ↦ ?_⟩, fun r hr ↦ ?_⟩
  · fin_cases t
    · simp [C.boundaryParam_natCast i]
    · simp only [one_ne_zero, ↓reduceIte]
      exact (boundaryParam_add_nat_eq_apply C i 2).symm
  · have : r = 0 ∨ r = 1 := by omega
    rcases this with rfl | rfl
    · exact ⟨0, by simpa using C.apply_mem_edgeSet_self ℝ i⟩
    · refine ⟨1, ?_⟩
      simpa [Function.iterate_succ_apply'] using C.apply_finRotate_mem_edgeSet ℝ (finRotate n i)

/-- Base case `k = 2` (line 322): $\Pi_{i, i+2} = |p_i p_{i+2}|$. -/
theorem minArcLength_two {n : ℕ} [NeZero n] (C : Polygon E n) (i : Fin n) :
    minArcLength C i 2 = dist (C i) (C ((finRotate n)^[2] i)) := by
  refine le_antisymm ?_ ?_
  · have h := minArcLength_le (isBoundaryArc_two C i)
    simpa [chainLength_def] using h
  · refine le_csInf ⟨_, ⟨1, _, isBoundaryArc_two C i, rfl⟩⟩ ?_
    rintro _ ⟨m, pts, hpts, rfl⟩
    have hle := dist_endpoints_le_chainLength pts
    rwa [hpts.start_eq, hpts.end_eq] at hle

end BoundaryArcDefs

section IntermediateAndSplit

/-- The set of strictly intermediate vertices `p_{i+u}` (`1 ≤ u < k`) of `C` visited by `pts`. -/
noncomputable def intermediateUsedVertices {P : Type*} {n : ℕ} (C : Polygon P n)
    (i : Fin n) (k : ℕ) {m : ℕ} (pts : Fin (m + 1) → P) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun v : Fin n ↦
    (∃ u : ℕ, 1 ≤ u ∧ u < k ∧ v = (finRotate n)^[u] i) ∧ C v ∈ Set.range pts

theorem mem_intermediateUsedVertices_iff {P : Type*} {n : ℕ} {C : Polygon P n}
    {i : Fin n} {k m : ℕ} {pts : Fin (m + 1) → P} {v : Fin n} :
    v ∈ intermediateUsedVertices C i k pts ↔
      (∃ u : ℕ, 1 ≤ u ∧ u < k ∧ v = (finRotate n)^[u] i) ∧ C v ∈ Set.range pts := by
  classical simp [intermediateUsedVertices]

/-- For `k = 1`, `intermediateUsedVertices` is always empty. -/
theorem intermediateUsedVertices_one {P : Type*} {n : ℕ} (C : Polygon P n) (i : Fin n)
    {m : ℕ} (pts : Fin (m + 1) → P) : intermediateUsedVertices C i 1 pts = ∅ := by
  ext v; simp only [mem_intermediateUsedVertices_iff, Finset.notMem_empty, iff_false]
  rintro ⟨⟨u, hu1, hu2, -⟩, -⟩; omega

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fact (finrank ℝ E = 2)]
variable {o : Orientation ℝ E (Fin 2)}

/-- For `k = 2` on a strictly positively convex polygon `C`, any shortest boundary arc has empty
`intermediateUsedVertices` (strict triangle inequality rules out visiting `p_{i+1}`). -/
theorem intermediateUsedVertices_two_eq_empty_of_optimal {n : ℕ} [NeZero n] {C : Polygon E n}
    (hC : C.IsStrictlyPosConvex o) (i : Fin n) {m : ℕ} {pts : Fin (m + 1) → E}
    (hpts : IsBoundaryArc C i 2 pts)
    (hopt : chainLength pts = dist (C i) (C ((finRotate n)^[2] i))) :
    intermediateUsedVertices C i 2 pts = ∅ := by
  ext v; simp only [mem_intermediateUsedVertices_iff, Finset.notMem_empty, iff_false]
  rintro ⟨⟨u, hu1, hu2, rfl⟩, ⟨t₀, ht₀⟩⟩
  have hu : u = 1 := by omega
  subst hu
  rw [Function.iterate_one] at ht₀
  have hlen1 := dist_le_sum_Ico_chainStep pts (Nat.zero_le t₀.val) (Nat.le_of_lt_succ t₀.isLt)
  have hlen2 := dist_le_sum_Ico_chainStep pts (Nat.le_of_lt_succ t₀.isLt) le_rfl
  have hsplit : dist (C i) (C (finRotate n i)) + dist (C (finRotate n i)) (C ((finRotate n)^[2] i))
      ≤ chainLength pts := by
    have h0 : pts ⟨0, by omega⟩ = C i := hpts.start_eq
    have hm : pts ⟨m, by omega⟩ = C ((finRotate n)^[2] i) := hpts.end_eq
    have ht0' : pts ⟨t₀.val, by omega⟩ = C (finRotate n i) := ht₀
    rw [h0, ht0'] at hlen1; rw [ht0', hm] at hlen2
    have hcon := Finset.sum_Ico_consecutive (chainStep pts) (Nat.zero_le t₀.val)
      (Nat.le_of_lt_succ t₀.isLt)
    rw [Nat.Ico_zero_eq_range, Nat.Ico_zero_eq_range, ← chainLength_eq_sum_chainStep] at hcon
    rw [Nat.Ico_zero_eq_range] at hlen1
    linarith
  have hstrict : dist (C i) (C ((finRotate n)^[2] i)) <
      dist (C i) (C (finRotate n i)) + dist (C (finRotate n i)) (C ((finRotate n)^[2] i)) := by
    set a := C (finRotate n i) - C i
    set b := C ((finRotate n)^[2] i) - C (finRotate n i)
    have hpos : 0 < o.areaForm a b := by
      simpa [a, b, edgeVec_def, vsub_eq_sub, Function.iterate_succ_apply'] using
        hC.areaForm_edgeVec_pos i
    have hpyth := o.inner_sq_add_areaForm_sq a b
    have hab_lt : ⟪a, b⟫ < ‖a‖ * ‖b‖ := by
      have hsq : ⟪a, b⟫ ^ 2 < (‖a‖ * ‖b‖) ^ 2 := by nlinarith
      nlinarith [mul_nonneg (norm_nonneg a) (norm_nonneg b)]
    have hnorm : ‖a + b‖ ^ 2 < (‖a‖ + ‖b‖) ^ 2 := by
      rw [norm_add_sq_real]; nlinarith
    have hlt : ‖a + b‖ < ‖a‖ + ‖b‖ := by
      nlinarith [norm_nonneg (a + b), norm_nonneg a, norm_nonneg b]
    rw [dist_eq_norm, dist_eq_norm, dist_eq_norm,
      norm_sub_rev (C i) (C ((finRotate n)^[2] i)),
      norm_sub_rev (C i) (C (finRotate n i)),
      norm_sub_rev (C (finRotate n i)) (C ((finRotate n)^[2] i))]
    rwa [show C ((finRotate n)^[2] i) - C i = a + b by dsimp only [a, b]; abel]
  linarith

/-- Splitting an admissible boundary arc at an intermediate polygon vertex `C ((finRotate n)^[u] i)`
(`1 ≤ u < k ≤ n`) yields two admissible boundary arcs whose lengths sum to `chainLength pts` and
whose intermediate used vertices partition the remainder of `intermediateUsedVertices`. -/
theorem isBoundaryArc_split {n : ℕ} [NeZero n] {C : Polygon E n} (hC : C.IsStrictlyPosConvex o)
    {i : Fin n} {k u m : ℕ} (hk : k ≤ n) (hu1 : 1 ≤ u) (huk : u < k)
    {pts : Fin (m + 1) → E} (hpts : IsBoundaryArc C i k pts)
    {t₀ : Fin (m + 1)} (ht₀ : pts t₀ = C ((finRotate n)^[u] i)) :
    ∃ (m₁ m₂ : ℕ) (pts₁ : Fin (m₁ + 1) → E) (pts₂ : Fin (m₂ + 1) → E),
      IsBoundaryArc C i u pts₁ ∧
      IsBoundaryArc C ((finRotate n)^[u] i) (k - u) pts₂ ∧
      chainLength pts = chainLength pts₁ + chainLength pts₂ ∧
      intermediateUsedVertices C i k pts =
        insert ((finRotate n)^[u] i)
          (intermediateUsedVertices C i u pts₁ ∪
            intermediateUsedVertices C ((finRotate n)^[u] i) (k - u) pts₂) := by
  obtain ⟨τ, hτ0, hτk, hτm, hτpt⟩ := hpts.exists_param
  have ht₀_mem : τ t₀ ∈ Icc (0 : ℝ) (k : ℝ) :=
    ⟨hτ0 ▸ hτm (Fin.zero_le t₀), hτk ▸ hτm (Fin.le_last t₀)⟩
  have hτt₀ : τ t₀ = (u : ℝ) :=
    shifted_param_eq_of_apply_eq hC hk hu1 huk ht₀_mem ((hτpt t₀).symm.trans ht₀)
  let pts₁ : Fin (t₀.val + 1) → E := fun s ↦ pts ⟨s.val, by omega⟩
  let pts₂ : Fin ((m - t₀.val) + 1) → E := fun s ↦ pts ⟨t₀.val + s.val, by omega⟩
  have hpts₁ : IsBoundaryArc C i u pts₁ := by
    refine ⟨⟨fun s ↦ τ ⟨s.val, by omega⟩, by simpa using hτ0,
      by simp [Fin.last, hτt₀], fun a b hab ↦ hτm (Fin.le_def.mpr hab),
      fun s ↦ hτpt ⟨s.val, by omega⟩⟩, fun r hr ↦ ?_⟩
    by_cases hr0 : r = 0
    · subst hr0; refine ⟨0, ?_⟩
      change pts 0 ∈ C.edgeSet ℝ i; rw [hpts.start_eq]; exact C.apply_mem_edgeSet_self ℝ i
    · by_cases hrl : r + 1 = u
      · refine ⟨Fin.last t₀.val, ?_⟩
        change pts t₀ ∈ C.edgeSet ℝ ((finRotate n)^[r] i)
        rw [ht₀, ← hrl, Function.iterate_succ_apply']
        exact C.apply_finRotate_mem_edgeSet ℝ ((finRotate n)^[r] i)
      · obtain ⟨t, ht⟩ := hpts.covers_side r (by omega)
        have ht_rng : τ t ∈ Icc (0 : ℝ) (k : ℝ) :=
          ⟨hτ0 ▸ hτm (Fin.zero_le t), hτk ▸ hτm (Fin.le_last t)⟩
        have htr := shifted_param_mem_Icc_of_mem_edgeSet hC hk (by omega) (by omega) ht_rng
          ((hτpt t).symm ▸ ht)
        have hlt : τ t < τ t₀ := by
          have : (r : ℝ) + 1 < (u : ℝ) := by exact_mod_cast (by omega : r + 1 < u)
          linarith [htr.2]
        have ht_le : t.val ≤ t₀.val := by
          by_contra hgt; push Not at hgt
          exact not_lt_of_ge (hτm (Fin.le_def.mpr hgt.le)) hlt
        exact ⟨⟨t.val, by omega⟩, by simpa [pts₁] using ht⟩
  have hpts₂ : IsBoundaryArc C ((finRotate n)^[u] i) (k - u) pts₂ := by
    refine ⟨⟨fun s ↦ τ ⟨t₀.val + s.val, by omega⟩ - (u : ℝ), by simp [hτt₀],
      by
        have hlast : (⟨t₀.val + (m - t₀.val), by omega⟩ : Fin (m + 1)) = Fin.last m :=
          Fin.ext (by simp [Fin.last]; omega)
        simp only [Fin.val_last, hlast, hτk]
        rw [Nat.cast_sub huk.le],
      fun a b hab ↦ sub_le_sub_right (hτm (Fin.le_def.mpr (by dsimp; omega))) _,
      fun s ↦ ?_⟩, fun r hr ↦ ?_⟩
    · dsimp only [pts₂]; rw [hτpt ⟨t₀.val + s.val, by omega⟩]
      set j := (finRotate n)^[u] i
      have hj : j.val = (i.val + u) % n := val_iterate_finRotate_pa u i
      have hdiv : i.val + u = n * ((i.val + u) / n) + j.val := by
        rw [hj]; exact (Nat.div_add_mod (i.val + u) n).symm
      have hcast : (i.val : ℝ) + τ ⟨t₀.val + s.val, by omega⟩ =
          ((j.val : ℝ) + (τ ⟨t₀.val + s.val, by omega⟩ - (u : ℝ))) +
            ((i.val + u) / n : ℕ) * (n : ℝ) := by
        have h1 : ((i.val + u : ℕ) : ℝ) = (n : ℝ) * ((i.val + u) / n : ℕ) + (j.val : ℝ) := by
          exact_mod_cast hdiv
        push_cast at h1; linarith
      rw [hcast, C.periodic_boundaryParam.nat_mul]
    · rw [← Function.iterate_add_apply, add_comm r u]
      by_cases hr0 : r = 0
      · subst hr0; refine ⟨0, ?_⟩
        change pts t₀ ∈ C.edgeSet ℝ ((finRotate n)^[u] i)
        rw [ht₀]; exact C.apply_mem_edgeSet_self ℝ _
      · by_cases hrl : r + 1 = k - u
        · refine ⟨Fin.last (m - t₀.val), ?_⟩
          have hlast : (⟨t₀.val + (m - t₀.val), by omega⟩ : Fin (m + 1)) = Fin.last m :=
            Fin.ext (by simp [Fin.last]; omega)
          change pts ⟨t₀.val + (m - t₀.val), by omega⟩ ∈ C.edgeSet ℝ ((finRotate n)^[u + r] i)
          rw [hlast, hpts.end_eq, show k = (u + r) + 1 by omega, Function.iterate_succ_apply']
          exact C.apply_finRotate_mem_edgeSet ℝ _
        · obtain ⟨t, ht⟩ := hpts.covers_side (u + r) (by omega)
          have ht_rng : τ t ∈ Icc (0 : ℝ) (k : ℝ) :=
            ⟨hτ0 ▸ hτm (Fin.zero_le t), hτk ▸ hτm (Fin.le_last t)⟩
          have htr := shifted_param_mem_Icc_of_mem_edgeSet hC hk (by omega) (by omega) ht_rng
            ((hτpt t).symm ▸ ht)
          have hgt : τ t₀ < τ t := by
            have : (u : ℝ) < ((u + r : ℕ) : ℝ) := by exact_mod_cast (by omega : u < u + r)
            linarith [htr.1]
          have ht_ge : t₀.val ≤ t.val := by
            by_contra hlt; push Not at hlt
            exact not_lt_of_ge (hτm (Fin.le_def.mpr hlt.le)) hgt
          refine ⟨⟨t.val - t₀.val, by omega⟩, ?_⟩
          dsimp only [pts₂]
          convert ht using 2; exact Fin.ext (by dsimp; omega)
  have hlen : chainLength pts = chainLength pts₁ + chainLength pts₂ := by
    have hcon := Finset.sum_Ico_consecutive (chainStep pts) (Nat.zero_le t₀.val)
      (Nat.le_of_lt_succ t₀.isLt)
    rw [Nat.Ico_zero_eq_range, Nat.Ico_zero_eq_range, ← chainLength_eq_sum_chainStep] at hcon
    rw [← hcon, chainLength_eq_sum_chainStep pts₁, chainLength_eq_sum_chainStep pts₂]
    congr 1
    · refine Finset.sum_congr rfl fun t ht ↦ ?_
      have h1 : t < t₀.val := Finset.mem_range.mp ht
      have h2 : t < m := lt_of_lt_of_le h1 (Nat.le_of_lt_succ t₀.isLt)
      simp [chainStep, h1, h2, pts₁]
    · rw [← Nat.Ico_zero_eq_range]
      refine Finset.sum_nbij (fun t ↦ t - t₀.val) ?_ ?_ ?_ ?_
      · intro t ht; rw [Finset.mem_Ico] at ht; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      · intro a ha b hb hab
        simp only [Finset.mem_coe, Finset.mem_Ico] at ha hb; dsimp only at hab; omega
      · intro s hs; simp only [Finset.mem_coe, Finset.mem_Ico] at hs
        exact ⟨t₀.val + s, Finset.mem_coe.mpr (Finset.mem_Ico.mpr ⟨by omega, by omega⟩),
          Nat.add_sub_cancel_left t₀.val s⟩
      · intro t ht; rw [Finset.mem_Ico] at ht
        have h1 : t < m := ht.2
        have h2 : t - t₀.val < m - t₀.val := by omega
        simp only [chainStep, h1, h2, ↓reduceDIte, pts₂]
        congr 2 <;> exact Fin.ext (by dsimp; omega)
  have hver : intermediateUsedVertices C i k pts =
      insert ((finRotate n)^[u] i)
        (intermediateUsedVertices C i u pts₁ ∪
          intermediateUsedVertices C ((finRotate n)^[u] i) (k - u) pts₂) := by
    ext v
    simp only [mem_intermediateUsedVertices_iff, Finset.mem_insert, Finset.mem_union]
    constructor
    · rintro ⟨⟨r, hr1, hrk, rfl⟩, ⟨t, ht⟩⟩
      rcases lt_trichotomy r u with hlt | rfl | hgt
      · right; left; refine ⟨⟨r, hr1, hlt, rfl⟩, ?_⟩
        have hτt := shifted_param_eq_of_apply_eq hC hk hr1 hrk
          ⟨hτ0 ▸ hτm (Fin.zero_le t), hτk ▸ hτm (Fin.le_last t)⟩ ((hτpt t).symm.trans ht)
        have htl : t.val ≤ t₀.val := by
          by_contra hc; push Not at hc
          have : (u : ℝ) ≤ (r : ℝ) := by
            have := hτm (Fin.le_def.mpr hc.le); linarith
          have : u ≤ r := by exact_mod_cast this
          omega
        exact ⟨⟨t.val, by omega⟩, by simpa [pts₁] using ht⟩
      · left; rfl
      · right; right; refine ⟨⟨r - u, by omega, by omega, ?_⟩, ?_⟩
        · rw [← Function.iterate_add_apply, Nat.sub_add_cancel hgt.le]
        · have hτt := shifted_param_eq_of_apply_eq hC hk hr1 hrk
            ⟨hτ0 ▸ hτm (Fin.zero_le t), hτk ▸ hτm (Fin.le_last t)⟩ ((hτpt t).symm.trans ht)
          have htg : t₀.val ≤ t.val := by
            by_contra hc; push Not at hc
            have : (r : ℝ) ≤ (u : ℝ) := by
              have := hτm (Fin.le_def.mpr hc.le); linarith
            have : r ≤ u := by exact_mod_cast this
            omega
          refine ⟨⟨t.val - t₀.val, by omega⟩, ?_⟩
          dsimp only [pts₂]; convert ht using 2; exact Fin.ext (by dsimp; omega)
    · rintro (rfl | (⟨⟨r, hr1, hru, rfl⟩, ⟨s, hs⟩⟩ | ⟨⟨r, hr1, hrku, rfl⟩, ⟨s, hs⟩⟩))
      · exact ⟨⟨u, hu1, huk, rfl⟩, ⟨t₀, ht₀⟩⟩
      · exact ⟨⟨r, hr1, by omega, rfl⟩, ⟨⟨s.val, by omega⟩, hs⟩⟩
      · refine ⟨⟨u + r, by omega, by omega, ?_⟩, ⟨⟨t₀.val + s.val, by omega⟩, hs⟩⟩
        rw [← Function.iterate_add_apply, add_comm r u]
  exact ⟨t₀.val, m - t₀.val, pts₁, pts₂, hpts₁, hpts₂, hlen, hver⟩

/-- Concatenating two admissible boundary arcs for `(i, u)` and `((finRotate n)^[u] i, v)`
(`1 ≤ u`, `1 ≤ v`, `u + v ≤ n`) produces an admissible boundary arc for `(i, u + v)` whose length
is the sum of their lengths and whose intermediate used vertices equal
`insert ((finRotate n)^[u] i) (S₁ ∪ S₂)`. -/
theorem isBoundaryArc_concat {n : ℕ} [NeZero n] {C : Polygon E n} (hC : C.IsStrictlyPosConvex o)
    {i : Fin n} {u v m₁ m₂ : ℕ} (hu : 1 ≤ u) (hv : 1 ≤ v) (huv : u + v ≤ n)
    {pts₁ : Fin (m₁ + 1) → E} {pts₂ : Fin (m₂ + 1) → E}
    (h₁ : IsBoundaryArc C i u pts₁) (h₂ : IsBoundaryArc C ((finRotate n)^[u] i) v pts₂) :
    ∃ pts : Fin ((m₁ + m₂) + 1) → E,
      IsBoundaryArc C i (u + v) pts ∧
      chainLength pts = chainLength pts₁ + chainLength pts₂ ∧
      intermediateUsedVertices C i (u + v) pts =
        insert ((finRotate n)^[u] i)
          (intermediateUsedVertices C i u pts₁ ∪
            intermediateUsedVertices C ((finRotate n)^[u] i) v pts₂) := by
  obtain ⟨τ₁, hτ₁0, hτ₁u, hτ₁m, hτ₁pt⟩ := h₁.exists_param
  obtain ⟨τ₂, hτ₂0, hτ₂v, hτ₂m, hτ₂pt⟩ := h₂.exists_param
  let pts : Fin ((m₁ + m₂) + 1) → E := fun t ↦
    if h : t.val ≤ m₁ then pts₁ ⟨t.val, by omega⟩ else pts₂ ⟨t.val - m₁, by omega⟩
  let τ : Fin ((m₁ + m₂) + 1) → ℝ := fun t ↦
    if h : t.val ≤ m₁ then τ₁ ⟨t.val, by omega⟩ else (u : ℝ) + τ₂ ⟨t.val - m₁, by omega⟩
  have hshift : ∀ s : Fin (m₂ + 1),
      pts₂ s = C.boundaryParam ((i.val : ℝ) + ((u : ℝ) + τ₂ s)) := fun s ↦ by
    rw [hτ₂pt s]
    set j := (finRotate n)^[u] i
    have hj : j.val = (i.val + u) % n := val_iterate_finRotate_pa u i
    have hdiv : i.val + u = n * ((i.val + u) / n) + j.val := by
      rw [hj]; exact (Nat.div_add_mod (i.val + u) n).symm
    have hcast : (i.val : ℝ) + ((u : ℝ) + τ₂ s) =
        ((j.val : ℝ) + τ₂ s) + ((i.val + u) / n : ℕ) * (n : ℝ) := by
      have h1 : ((i.val + u : ℕ) : ℝ) = (n : ℝ) * ((i.val + u) / n : ℕ) + (j.val : ℝ) := by
        exact_mod_cast hdiv
      push_cast at h1; linarith
    rw [hcast, C.periodic_boundaryParam.nat_mul]
  have hpts_m₁ : pts ⟨m₁, by omega⟩ = pts₂ 0 := by
    simp only [pts, le_rfl, ↓reduceDIte]
    have : (⟨m₁, by omega⟩ : Fin (m₁ + 1)) = Fin.last m₁ := Fin.ext rfl
    rw [this, h₁.end_eq, h₂.start_eq]
  have hpts_arc : IsBoundaryArc C i (u + v) pts := by
    refine ⟨⟨τ, by simp [τ, hτ₁0], ?_, ?_, ?_⟩, fun r hr ↦ ?_⟩
    · dsimp only [τ]
      by_cases hm₂ : m₂ = 0
      · subst hm₂
        have : τ₂ (Fin.last 0) = τ₂ 0 := rfl
        rw [hτ₂v, hτ₂0] at this
        have : v = 0 := by exact_mod_cast this
        omega
      · have hnot : ¬ (Fin.last (m₁ + m₂)).val ≤ m₁ := by simp [Fin.last]; omega
        simp only [hnot, ↓reduceDIte]
        have hlast2 : (⟨(Fin.last (m₁ + m₂)).val - m₁, by omega⟩ : Fin (m₂ + 1)) = Fin.last m₂ :=
          Fin.ext (by simp [Fin.last])
        rw [hlast2, hτ₂v, Nat.cast_add]
    · intro a b hab
      dsimp only [τ]; split_ifs with ha hb hb
      · exact hτ₁m (Fin.le_def.mpr hab)
      · have h1 : τ₁ ⟨a.val, by omega⟩ ≤ (u : ℝ) := by
          rw [← hτ₁u]; exact hτ₁m (Fin.le_last _)
        have h2 : 0 ≤ τ₂ ⟨b.val - m₁, by omega⟩ := by
          rw [← hτ₂0]; exact hτ₂m (Fin.zero_le _)
        linarith
      · exfalso; have : a.val ≤ b.val := hab; omega
      · have hle : (⟨a.val - m₁, by omega⟩ : Fin (m₂ + 1)) ≤ ⟨b.val - m₁, by omega⟩ :=
          Fin.le_def.mpr (by have : a.val ≤ b.val := hab; dsimp; omega)
        linarith [hτ₂m hle]
    · intro t; dsimp only [pts, τ]; split_ifs with ht
      · exact hτ₁pt ⟨t.val, by omega⟩
      · exact hshift ⟨t.val - m₁, by omega⟩
    · by_cases hru : r < u
      · obtain ⟨t, ht⟩ := h₁.covers_side r hru
        refine ⟨⟨t.val, by omega⟩, ?_⟩
        simp only [pts, Nat.le_of_lt_succ t.isLt, ↓reduceDIte]; exact ht
      · obtain ⟨t, ht⟩ := h₂.covers_side (r - u) (by omega)
        rw [← Function.iterate_add_apply, Nat.sub_add_cancel (by omega : u ≤ r)] at ht
        by_cases ht0 : t.val = 0
        · refine ⟨⟨m₁, by omega⟩, ?_⟩
          rw [hpts_m₁]; rwa [show t = 0 from Fin.ext ht0] at ht
        · refine ⟨⟨m₁ + t.val, by omega⟩, ?_⟩
          have hnot : ¬ m₁ + t.val ≤ m₁ := by omega
          simp only [pts, hnot, ↓reduceDIte]
          convert ht using 2; exact Fin.ext (by simp)
  have hlen : chainLength pts = chainLength pts₁ + chainLength pts₂ := by
    have hcon := Finset.sum_Ico_consecutive (chainStep pts) (Nat.zero_le m₁)
      (Nat.le_add_right m₁ m₂)
    rw [Nat.Ico_zero_eq_range, Nat.Ico_zero_eq_range, ← chainLength_eq_sum_chainStep] at hcon
    rw [← hcon, chainLength_eq_sum_chainStep pts₁, chainLength_eq_sum_chainStep pts₂]
    congr 1
    · refine Finset.sum_congr rfl fun t ht ↦ ?_
      have h1 : t < m₁ := Finset.mem_range.mp ht
      have h2 : t < m₁ + m₂ := by omega
      simp only [chainStep, h1, h2, ↓reduceDIte, pts, show t ≤ m₁ by omega,
        show t + 1 ≤ m₁ by omega]
    · rw [← Nat.Ico_zero_eq_range]
      refine Finset.sum_nbij (fun t ↦ t - m₁) ?_ ?_ ?_ ?_
      · intro t ht; rw [Finset.mem_Ico] at ht; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      · intro a ha b hb hab
        simp only [Finset.mem_coe, Finset.mem_Ico] at ha hb; dsimp only at hab; omega
      · intro s hs; simp only [Finset.mem_coe, Finset.mem_Ico] at hs
        exact ⟨m₁ + s, Finset.mem_coe.mpr (Finset.mem_Ico.mpr ⟨by omega, by omega⟩),
          Nat.add_sub_cancel_left m₁ s⟩
      · intro t ht; rw [Finset.mem_Ico] at ht
        have h1 : t < m₁ + m₂ := ht.2
        have h2 : t - m₁ < m₂ := by omega
        simp only [chainStep, h1, h2, ↓reduceDIte]
        have hright : pts ⟨t + 1, by omega⟩ = pts₂ ⟨t - m₁ + 1, by omega⟩ := by
          have hnot : ¬ t + 1 ≤ m₁ := by omega
          simp only [pts, hnot, ↓reduceDIte]
          congr 1; exact Fin.ext (show t + 1 - m₁ = t - m₁ + 1 by omega)
        have hleft : pts ⟨t, by omega⟩ = pts₂ ⟨t - m₁, by omega⟩ := by
          by_cases htm : t = m₁
          · subst htm; simpa using hpts_m₁
          · have hnot : ¬ t ≤ m₁ := by omega
            simp only [pts, hnot, ↓reduceDIte]
        rw [hleft, hright]
  have hver : intermediateUsedVertices C i (u + v) pts =
      insert ((finRotate n)^[u] i)
        (intermediateUsedVertices C i u pts₁ ∪
          intermediateUsedVertices C ((finRotate n)^[u] i) v pts₂) := by
    ext w
    simp only [mem_intermediateUsedVertices_iff, Finset.mem_insert, Finset.mem_union]
    have hrng : Set.range pts = Set.range pts₁ ∪ Set.range pts₂ := by
      ext x; simp only [Set.mem_range, Set.mem_union]
      constructor
      · rintro ⟨t, rfl⟩; dsimp only [pts]; split_ifs
        · exact Or.inl ⟨_, rfl⟩
        · exact Or.inr ⟨_, rfl⟩
      · rintro (⟨s, rfl⟩ | ⟨s, rfl⟩)
        · exact ⟨⟨s.val, by omega⟩, by simp [pts, Nat.le_of_lt_succ s.isLt]⟩
        · by_cases hs0 : s.val = 0
          · exact ⟨⟨m₁, by omega⟩, by rw [hpts_m₁, show s = 0 from Fin.ext hs0]⟩
          · refine ⟨⟨m₁ + s.val, by omega⟩, ?_⟩
            have hnot : ¬ m₁ + s.val ≤ m₁ := by omega
            simp only [pts, hnot, ↓reduceDIte]
            congr 1; exact Fin.ext (by simp)
    rw [hrng, Set.mem_union]
    constructor
    · rintro ⟨⟨r, hr1, hruv, rfl⟩, (⟨s, hs⟩ | ⟨s, hs⟩)⟩
      · have hτ1 : τ₁ s = (r : ℝ) := shifted_param_eq_of_apply_eq hC huv hr1 hruv
          ⟨hτ₁0 ▸ hτ₁m (Fin.zero_le s), by linarith [hτ₁u ▸ hτ₁m (Fin.le_last s),
            show (u : ℝ) ≤ ((u + v : ℕ) : ℝ) by exact_mod_cast (by omega : u ≤ u + v)]⟩
          ((hτ₁pt s).symm.trans hs)
        have hru : r ≤ u := by
          have : (r : ℝ) ≤ (u : ℝ) := by linarith [hτ₁u ▸ hτ₁m (Fin.le_last s)]
          exact_mod_cast this
        rcases eq_or_lt_of_le hru with rfl | hlt
        · left; rfl
        · right; left; exact ⟨⟨r, hr1, hlt, rfl⟩, ⟨s, hs⟩⟩
      · have hτ2 : (u : ℝ) + τ₂ s = (r : ℝ) := shifted_param_eq_of_apply_eq hC huv hr1 hruv
          ⟨by linarith [hτ₂0 ▸ hτ₂m (Fin.zero_le s)], by
            have h1 := hτ₂v ▸ hτ₂m (Fin.le_last s)
            push_cast; linarith⟩
          ((hshift s).symm.trans hs)
        have hur : u ≤ r := by
          have : (u : ℝ) ≤ (r : ℝ) := by linarith [hτ₂0 ▸ hτ₂m (Fin.zero_le s)]
          exact_mod_cast this
        rcases eq_or_lt_of_le hur with rfl | hgt
        · left; rfl
        · right; right
          refine ⟨⟨r - u, by omega, by omega, ?_⟩, ⟨s, hs⟩⟩
          rw [← Function.iterate_add_apply, Nat.sub_add_cancel hgt.le]
    · rintro (rfl | (⟨⟨r, hr1, hru, rfl⟩, hmem⟩ | ⟨⟨r, hr1, hrv, rfl⟩, hmem⟩))
      · exact ⟨⟨u, hu, by omega, rfl⟩, Or.inr ⟨0, h₂.start_eq⟩⟩
      · exact ⟨⟨r, hr1, by omega, rfl⟩, Or.inl hmem⟩
      · refine ⟨⟨u + r, by omega, by omega, ?_⟩, Or.inr hmem⟩
        rw [← Function.iterate_add_apply, add_comm r u]
  exact ⟨pts, hpts_arc, hlen, hver⟩

end IntermediateAndSplit

end Papers.arxiv_2101_03061
