module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Filip D. Jevtić, Rade T. Živaljević, "Bier
   spheres of extremal volume and generalized permutohedra", arXiv:2108.00618,
   https://arxiv.org/abs/2108.00618. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_00618.Defs
public import PaperLib.Geometry.Convex.Polar
public import PaperLib.Geometry.Convex.Polytope.SimplicialDuality
public import PaperLib.Combinatorics.Matroid.BasePolytopeEhrhart
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs

import TauCeti.Analysis.Convex.Gauge.Basic

/-!
# Van Kampen–Flores Polyhedra, Polar Duality, and Median Hypersimplices

Section 3 (`bier_fans-3.tex:410-558`) of `arXiv:2108.00618v1`:
Propositions 8–10 (`vkfPolytope` facial structure, gauge–support polarity `μ_K = h_{K°}`, and
Minkowski gauges), Corollary 11 (`mem_oneSidedPolar_vkfPolytope_iff`), Definition 12
(`paperHypersimplex_eq_matroid_hypersimplex`, `paperHypersimplex_eq_newton_esymm`), and
Theorem 13 (`even_oneSidedPolar_vkfPolytope_affineEquiv_hypersimplex`,
`odd_oneSidedPolar_vkfPolytope_affineEquiv_oddMedianPolytope`). Proposition 9
(`gauge_vkfPolytope_eq_innerSupportFun_polar`) and Theorem 13 hold for arbitrary `IsCircuit u`;
the Section 3 polar identities (`Δ° = ∇`, `∇° = Δ`, `Ω_n° = Δ ∩ ∇`), Proposition 10 (`μ_{Ω_n°}`),
and Corollary 11 require polar-normalized `IsEquiangularCircuit u` (`README.md#formalization-notes`:
Prop. 8 `l. 433, 443`, §3 polarity `l. 488-510`, and Cor. 11 `l. 539`).
-/

public section
namespace Papers.arxiv_2108_00618
open Finset Function Set
open scoped BigOperators Pointwise RealInnerProductSpace

section Helpers

private lemma sum_eq_zero_of_isCircuit {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}
    {u : Fin n → E} (hu : IsCircuit u) : ∑ i : Fin n, u i = 0 := by
  simpa [LinearMap.mem_ker, circuitCombination_apply] using show (fun _ : Fin n ↦ (1 : ℝ)) ∈
    LinearMap.ker (circuitCombination u) from (isCircuit_iff.mp hu).2.2 ▸
      Submodule.subset_span (Set.mem_singleton _)

private lemma isCircuit_neg {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}
    {u : Fin n → E} (hu : IsCircuit u) : IsCircuit (-u) := by
  obtain ⟨hn, hsurj, hker⟩ := isCircuit_iff.mp hu
  have hneg (lam) : circuitCombination (-u) lam = -circuitCombination u lam := by
    simp [circuitCombination_apply, Finset.sum_neg_distrib]
  refine isCircuit_iff.mpr ⟨hn, fun x ↦ ?_, SetLike.ext fun lam ↦ ?_⟩
  · obtain ⟨c, hc⟩ := hsurj (-x); exact ⟨c, by rw [hneg, hc, neg_neg]⟩
  · rw [LinearMap.mem_ker, hneg, neg_eq_zero, ← LinearMap.mem_ker, hker]

private lemma exists_const_sub_of_circuitCombination_eq {E : Type*} [AddCommGroup E] [Module ℝ E]
    {n : ℕ} {u : Fin n → E} (hu : IsCircuit u) {a b : Fin n → ℝ}
    (hab : ∑ i, a i • u i = ∑ i, b i • u i) : ∃ c : ℝ, ∀ i, a i - b i = c := by
  have hker : a - b ∈ LinearMap.ker (circuitCombination u) := by
    simp [LinearMap.mem_ker, circuitCombination_apply, sub_smul, Finset.sum_sub_distrib, hab]
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp ((isCircuit_iff.mp hu).2.2 ▸ hker)
  exact ⟨c, fun i ↦ by simpa using (congrFun hc i).symm⟩

private lemma existsUnique_zeroSum_coords_of_isCircuit {E : Type*} [AddCommGroup E] [Module ℝ E]
    {n : ℕ} {u : Fin n → E} (hu : IsCircuit u) (x : E) :
    ∃! lam : Fin n → ℝ, (∑ i, lam i = 0) ∧ x = ∑ i, lam i • u i := by
  obtain ⟨_, hsurj, _⟩ := isCircuit_iff.mp hu; have hn0 : (n : ℝ) ≠ 0 := by positivity
  obtain ⟨c, hc⟩ := hsurj x; let avg : ℝ := (n : ℝ)⁻¹ * ∑ i, c i
  have hsum : ∑ i : Fin n, (c i - avg) = 0 := by
    simp [avg, Finset.sum_sub_distrib]; field_simp [hn0]; ring
  have hrep : x = ∑ i, (c i - avg) • u i := by
    simp [← hc, sub_smul, Finset.sum_sub_distrib, ← Finset.smul_sum, sum_eq_zero_of_isCircuit hu]
  refine ⟨fun i ↦ c i - avg, ⟨hsum, hrep⟩, fun lam' ⟨hsum', hx'⟩ ↦ ?_⟩
  obtain ⟨k, hk⟩ := exists_const_sub_of_circuitCombination_eq hu (hx'.symm.trans hrep)
  have h0 : ∑ i : Fin n, (lam' i - (c i - avg)) = (n : ℝ) * k := by simp [hk]
  rw [Finset.sum_sub_distrib, hsum', hsum, sub_zero] at h0
  ext i; exact sub_eq_zero.mp ((hk i).trans ((mul_eq_zero.mp h0.symm).resolve_left hn0))

private noncomputable def circuitCoord {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}
    {u : Fin n → E} (hu : IsCircuit u) : E →ₗ[ℝ] (Fin n → ℝ) where
  toFun x := Classical.choose (existsUnique_zeroSum_coords_of_isCircuit hu x)
  map_add' x y := by
    have hx := (Classical.choose_spec (existsUnique_zeroSum_coords_of_isCircuit hu x)).1
    have hy := (Classical.choose_spec (existsUnique_zeroSum_coords_of_isCircuit hu y)).1
    refine ((Classical.choose_spec (existsUnique_zeroSum_coords_of_isCircuit hu (x + y))).2 _
      ⟨by simp only [Pi.add_apply]; rw [Finset.sum_add_distrib, hx.1, hy.1, add_zero],
       by simp only [Pi.add_apply, add_smul]; rw [Finset.sum_add_distrib, ← hx.2, ← hy.2]⟩).symm
  map_smul' r x := by
    have hx := (Classical.choose_spec (existsUnique_zeroSum_coords_of_isCircuit hu x)).1
    refine ((Classical.choose_spec (existsUnique_zeroSum_coords_of_isCircuit hu (r • x))).2 _
      ⟨by simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul]
          rw [← Finset.mul_sum, hx.1, mul_zero],
       by simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, mul_smul]
          rw [← Finset.smul_sum, ← hx.2]⟩).symm

private lemma sum_circuitCoord {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}
    {u : Fin n → E} (hu : IsCircuit u) (x : E) : ∑ i, circuitCoord hu x i = 0 :=
  (Classical.choose_spec (existsUnique_zeroSum_coords_of_isCircuit hu x)).1.1

private lemma sum_circuitCoord_smul {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}
    {u : Fin n → E} (hu : IsCircuit u) (x : E) : ∑ i, circuitCoord hu x i • u i = x :=
  (Classical.choose_spec (existsUnique_zeroSum_coords_of_isCircuit hu x)).1.2.symm

private lemma circuitCoord_eq_of_sum_zero {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}
    {u : Fin n → E} (hu : IsCircuit u) {lam : Fin n → ℝ} (hlam : ∑ i, lam i = 0)
    {x : E} (hx : x = ∑ i, lam i • u i) : circuitCoord hu x = lam :=
  ((Classical.choose_spec (existsUnique_zeroSum_coords_of_isCircuit hu x)).2 lam ⟨hlam, hx⟩).symm

private lemma mem_convexHull_range_iff {ι E : Type*} [Fintype ι] [AddCommGroup E] [Module ℝ E]
    (v : ι → E) {x : E} : x ∈ convexHull ℝ (Set.range v) ↔
      ∃ w : ι → ℝ, (∀ k, 0 ≤ w k) ∧ (∑ k, w k = 1) ∧ x = ∑ k, w k • v k := by
  classical
  have hR : Convex ℝ {y : E | ∃ w : ι → ℝ, (∀ k, 0 ≤ w k) ∧ ∑ k, w k = 1 ∧
      y = ∑ k, w k • v k} := fun _ ⟨w₁, h1, s1, e1⟩ _ ⟨w₂, h2, s2, e2⟩ a b ha hb hab ↦
    ⟨fun k ↦ a * w₁ k + b * w₂ k,
      fun k ↦ add_nonneg (mul_nonneg ha (h1 k)) (mul_nonneg hb (h2 k)),
      by simp [Finset.sum_add_distrib, ← Finset.mul_sum, s1, s2, hab],
      by simp [e1, e2, add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum]⟩
  exact ⟨fun hx ↦ convexHull_min (by rintro _ ⟨k, rfl⟩; exact ⟨Pi.single k 1,
    fun j ↦ by by_cases hj : j = k <;> simp [hj], by simp, by simp⟩) hR hx,
    fun ⟨w, hw0, hw1, hwx⟩ ↦ hwx ▸ (convex_convexHull ℝ _).sum_mem (fun k _ ↦ hw0 k) hw1
      fun k _ ↦ subset_convexHull ℝ _ ⟨k, rfl⟩⟩

private lemma mul_max_zero_le_iff {a b r : ℝ} (ha : 0 < a) (hr : 0 ≤ r) :
    a * max b 0 ≤ r ↔ b ≤ r / a := by
  rw [← le_div_iff₀' ha, max_le_iff, and_iff_left (div_nonneg hr ha.le)]

private lemma mem_smul_convexHull_circuit_iff {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}
    {u : Fin n → E} (hu : IsCircuit u) {lam : Fin n → ℝ} (hlam : ∑ i, lam i = 0) {x : E}
    (hx : x = ∑ i, lam i • u i) {r : ℝ} (hr : 0 < r) :
    x ∈ r • convexHull ℝ (Set.range u) ↔ ∀ i : Fin n, (n : ℝ) * max (-lam i) 0 ≤ r := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (isCircuit_iff.mp hu).1
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ hr.ne', mem_convexHull_range_iff]; constructor
  · rintro ⟨w, hw0, hw1, hwx⟩ i
    obtain ⟨c, hc⟩ := exists_const_sub_of_circuitCombination_eq hu
      (hwx.symm.trans (by simp [hx, Finset.smul_sum, smul_smul] :
        r⁻¹ • x = ∑ j : Fin n, (r⁻¹ * lam j) • u j))
    have hs : ∑ j : Fin n, (w j - r⁻¹ * lam j) = (n : ℝ) * c := by simp [hc]
    rw [Finset.sum_sub_distrib, hw1, ← Finset.mul_sum, hlam, mul_zero, sub_zero] at hs
    refine (mul_max_zero_le_iff hn_pos hr.le).mpr ?_
    simpa [div_eq_mul_inv, hr.ne'] using mul_le_mul_of_nonneg_left
      (by linarith [hw0 i, hc i, eq_inv_of_mul_eq_one_right hs.symm] :
        -(r⁻¹ * lam i) ≤ (n : ℝ)⁻¹) hr.le
  · intro hmax; refine ⟨fun i ↦ r⁻¹ * lam i + (n : ℝ)⁻¹, fun i ↦ ?_,
      by simp [Finset.sum_add_distrib, ← Finset.mul_sum, hlam, mul_inv_cancel₀ hn_pos.ne'], ?_⟩
    · have hle := (mul_max_zero_le_iff hn_pos hr.le).mp (hmax i); rw [div_eq_mul_inv] at hle
      have hmul := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hr.le)
      rw [← mul_assoc, inv_mul_cancel₀ hr.ne', one_mul] at hmul; linarith
    · rw [Finset.sum_congr rfl fun i _ ↦ add_smul _ _ _, Finset.sum_add_distrib,
        ← Finset.smul_sum, sum_eq_zero_of_isCircuit hu, smul_zero, add_zero, hx, Finset.smul_sum]
      simp [smul_smul]

private lemma exists_inner_eq_of_sum_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {n : ℕ} {u : Fin n → E} (hu : IsCircuit u)
    {a : Fin n → ℝ} (ha : ∑ i : Fin n, a i = 0) : ∃ z : E, ∀ i : Fin n, ⟪z, u i⟫ = a i := by
  classical
  let f : (Fin n → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun lam ↦ ∑ i, a i * lam i
      map_add' := fun x y ↦ by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c x ↦ by simp [mul_left_comm, Finset.mul_sum] }
  have hle : LinearMap.ker (circuitCombination u) ≤ LinearMap.ker f := fun lam hl ↦ by
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp ((isCircuit_iff.mp hu).2.2 ▸ hl)
    simp [f, ha]
  let φ₀ : E →ₗ[ℝ] ℝ := ((circuitCombination u).ker.liftQ f hle).comp
    ((circuitCombination u).quotKerEquivOfSurjective (isCircuit_iff.mp hu).2.1).symm.toLinearMap
  refine ⟨(InnerProductSpace.toDual ℝ E).symm ⟨φ₀, φ₀.continuous_of_finiteDimensional⟩, ?_⟩
  intro i; have hmk : ((circuitCombination u).quotKerEquivOfSurjective
      (isCircuit_iff.mp hu).2.1).symm (u i) = Submodule.Quotient.mk (Pi.single i 1) := by
    rw [LinearEquiv.symm_apply_eq, LinearMap.quotKerEquivOfSurjective_apply_mk]
    simp [circuitCombination_apply]
  rw [InnerProductSpace.toDual_symm_apply]; change φ₀ (u i) = a i
  simp [φ₀, hmk, f, Pi.single_apply]

end Helpers

section Proposition8

private lemma vkfPolytope_neg {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ} (u : Fin n → E) :
    vkfPolytope (-u) = vkfPolytope u := by
  rw [vkfPolytope_def, vkfPolytope_def, neg_neg, Set.union_comm]

private lemma mem_vkf_inl {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ} (u : Fin n → E)
    (k : Fin n) : u k ∈ vkfPolytope u :=
  vkfPolytope_def u ▸ subset_convexHull ℝ _ (Or.inl ⟨k, rfl⟩)

private lemma mem_vkf_inr {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ} (u : Fin n → E)
    (k : Fin n) : -u k ∈ vkfPolytope u :=
  vkfPolytope_def u ▸ subset_convexHull ℝ _ (Or.inr ⟨k, rfl⟩)

/-- The Van Kampen–Flores polytope `vkfPolytope u` is a convex polytope. -/
theorem vkfPolytope_isPolytope {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}
    (u : Fin n → E) : Convex.IsPolytope (vkfPolytope u) := by
  classical
  refine ⟨Finset.univ.image u ∪ Finset.univ.image (-u), ?_⟩
  rw [vkfPolytope_def, Finset.coe_union, Finset.coe_image, Finset.coe_image, Finset.coe_univ,
    Set.image_univ, Set.image_univ]

/-- For `1 ≤ n` and any circuit `u : Fin n → E`, `0` lies in the interior of `Conv(range u)`. -/
theorem zero_mem_interior_convexHull_circuit {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {n : ℕ} {u : Fin n → E} (hu : IsCircuit u) :
    (0 : E) ∈ interior (convexHull ℝ (Set.range u)) := by
  have : FiniteDimensional ℝ E := FiniteDimensional.of_surjective _ (isCircuit_iff.mp hu).2.1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (isCircuit_iff.mp hu).1
  let f : E →L[ℝ] (Fin n → ℝ) :=
    ⟨circuitCoord hu, (circuitCoord hu).continuous_of_finiteDimensional⟩
  refine mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset
    (f.continuous.continuousAt.preimage_mem_nhds
      (by simpa [f] using Metric.closedBall_mem_nhds (0 : Fin n → ℝ) (inv_pos.mpr hn_pos)))
    fun x hx ↦ ?_)
  rw [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right,
    pi_norm_le_iff_of_nonneg (inv_pos.mpr hn_pos).le] at hx
  simpa using (mem_smul_convexHull_circuit_iff hu (sum_circuitCoord hu x)
    (sum_circuitCoord_smul hu x).symm zero_lt_one).mpr fun i ↦
    (mul_max_zero_le_iff hn_pos zero_le_one).mpr
      (by simpa [one_div, Real.norm_eq_abs, f] using (neg_le_abs _).trans (hx i))

/-- For any circuit `u : Fin n → E`, `0` lies in the interior of `vkfPolytope u`. -/
theorem zero_mem_interior_vkfPolytope {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} {u : Fin n → E} (hu : IsCircuit u) : (0 : E) ∈ interior (vkfPolytope u) :=
  interior_mono (vkfPolytope_def u ▸ convexHull_mono Set.subset_union_left)
    (zero_mem_interior_convexHull_circuit hu)

/-- Any circuit `u : Fin n → E` is injective. -/
theorem injective_of_isCircuit {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}
    {u : Fin n → E} (hu : IsCircuit u) : Function.Injective u := by
  intro i j hij; by_contra hne
  have hker : (Pi.single i (1 : ℝ) - Pi.single j (1 : ℝ) : Fin n → ℝ) ∈
      LinearMap.ker (circuitCombination u) := by
    simp [LinearMap.mem_ker, circuitCombination_apply, sub_smul, Finset.sum_sub_distrib, hij]
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp ((isCircuit_iff.mp hu).2.2 ▸ hker)
  have hi := congrFun hc i; have hj := congrFun hc j; simp [hne, Ne.symm hne] at hi hj; linarith

/-- For a circuit `u : Fin n → E` with `3 ≤ n`, `u i ≠ -u j` for all `i, j : Fin n`. -/
theorem circuit_ne_neg_of_three_le {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ} (hn : 3 ≤ n)
    {u : Fin n → E} (hu : IsCircuit u) (i j : Fin n) : u i ≠ -u j := by
  intro hij
  have hker : (Pi.single i (1 : ℝ) + Pi.single j (1 : ℝ) : Fin n → ℝ) ∈
      LinearMap.ker (circuitCombination u) := by
    simp [LinearMap.mem_ker, circuitCombination_apply, add_smul, Finset.sum_add_distrib, hij]
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp ((isCircuit_iff.mp hu).2.2 ▸ hker)
  obtain ⟨k, hk⟩ : ({i, j}ᶜ : Finset (Fin n)).Nonempty := Finset.card_pos.mp (by
    rw [Finset.card_compl, Fintype.card_fin]; have := Finset.card_le_two (a := i) (b := j); omega)
  simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at hk
  have hk0 : c = 0 := by simpa [hk.1, hk.2] using congrFun hc k
  have hi0 := congrFun hc i
  simp only [Pi.smul_apply, smul_eq_mul, mul_one, Pi.add_apply, Pi.single_eq_same, hk0] at hi0
  have hnn : (0 : ℝ) ≤ (Pi.single j (1 : ℝ) : Fin n → ℝ) i := by by_cases h : i = j <;> simp [h]
  linarith

private lemma face_sum_zero_card_bound {n : ℕ} {a : Fin n → ℝ} (ha_sum : ∑ k, a k = 0)
    (ha_bnd : ∀ k, -1 ≤ a k ∧ a k ≤ 1) {S : Finset (Fin n)} (hS : ∀ k ∈ S, a k = 1) :
    2 * S.card ≤ n ∧ (2 * S.card = n → ∀ k ∈ Sᶜ, a k = -1) := by
  have hs0 : (0 : ℝ) = S.card + ∑ k ∈ Sᶜ, a k := by
    rw [← ha_sum, ← Finset.sum_add_sum_compl S a, Finset.sum_congr rfl hS]; simp
  have hge : -(Sᶜ.card : ℝ) ≤ ∑ k ∈ Sᶜ, a k := by
    simpa using Finset.sum_le_sum (s := Sᶜ) fun k _ ↦ (ha_bnd k).1
  have hcard_c : (Sᶜ.card : ℝ) = n - S.card := by
    rw [Finset.card_compl, Fintype.card_fin,
      Nat.cast_sub ((Finset.card_le_univ S).trans_eq (Fintype.card_fin n))]
  refine ⟨by exact_mod_cast (by linarith : (2 * S.card : ℝ) ≤ n), fun heq k hk ↦ ?_⟩
  have hnat : (2 * S.card : ℝ) = n := by exact_mod_cast heq
  have hsum_eq : ∑ _ ∈ Sᶜ, (-1 : ℝ) = ∑ m ∈ Sᶜ, a m := by simp; linarith
  exact ((Finset.sum_eq_sum_iff_of_le fun j _ ↦ (ha_bnd j).1).mp hsum_eq k hk).symm

private lemma exists_face_weights {n : ℕ} {I J : Finset (Fin n)} (hdisj : Disjoint I J)
    (hcard : (2 * I.card < n ∧ 2 * J.card < n) ∨ (2 * I.card = n ∧ J = Iᶜ)) :
    ∃ a : Fin n → ℝ, ∑ k, a k = 0 ∧ (∀ k, -1 ≤ a k ∧ a k ≤ 1) ∧
      (∀ k, a k = 1 ↔ k ∈ I) ∧ (∀ k, a k = -1 ↔ k ∈ J) := by
  rcases hcard with ⟨hI, hJ⟩ | ⟨hI, rfl⟩
  · have hIc : (2 * I.card : ℝ) < n := by exact_mod_cast hI
    have hJc : (2 * J.card : ℝ) < n := by exact_mod_cast hJ
    let r : ℝ := n - I.card - J.card; let c : ℝ := ((J.card : ℝ) - I.card) / r
    have hr : 0 < r := by dsimp [r]; linarith
    have hc1 : c < 1 := (div_lt_one hr).mpr (by dsimp [r]; linarith)
    have hc_1 : -1 < c := (lt_div_iff₀ hr).mpr (by dsimp [r]; linarith)
    let a : Fin n → ℝ := fun k ↦ if k ∈ I then 1 else if k ∈ J then -1 else c
    refine ⟨a, ?_, fun k ↦ by dsimp [a]; split_ifs <;> exact ⟨by linarith, by linarith⟩,
      fun k ↦ by dsimp [a]; split_ifs with h1 <;> simp [h1, hc1.ne]; norm_num, fun k ↦ ?_⟩
    · have ha (k) : a k = c + (if k ∈ I then 1 - c else 0) + if k ∈ J then -1 - c else 0 := by
        dsimp [a]; split_ifs with hkI hkJ
        · exact False.elim (Finset.disjoint_left.mp hdisj hkI hkJ)
        all_goals ring
      simp_rw [ha, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
      have : (n : ℝ) * c + I.card * (1 - c) + J.card * (-1 - c) = r * c - (J.card - I.card) := by
        dsimp [r]; ring
      dsimp [c] at this ⊢; rw [this, mul_div_cancel₀ _ hr.ne', sub_self]
    · dsimp [a]; split_ifs with h1 h2
      · exact ⟨by norm_num, fun h ↦ absurd h1 (Finset.disjoint_right.mp hdisj h)⟩
      all_goals simp [h2, hc_1.ne']
  · refine ⟨fun k ↦ if k ∈ I then 1 else -1, ?_, fun k ↦ by dsimp; split_ifs <;> norm_num,
      fun k ↦ by dsimp; split_ifs with h <;> simp [h]; norm_num,
      fun k ↦ by dsimp; split_ifs with h <;> simp [h]; norm_num⟩
    have h2 : (2 : ℝ) * I.card = n := by exact_mod_cast hI
    have ha (k : Fin n) : (if k ∈ I then (1 : ℝ) else -1) = -1 + if k ∈ I then 2 else 0 := by
      split_ifs <;> ring
    simp [ha, Finset.sum_add_distrib, Finset.sum_ite_mem]; linarith

private lemma mem_extremePoints_vkfPolytope_left {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {n : ℕ} (hn : 3 ≤ n) {u : Fin n → E}
    (hu : IsCircuit u) (k : Fin n) : u k ∈ (vkfPolytope u).extremePoints ℝ := by
  refine exposedPoints_subset_extremePoints (mem_exposedPoints_iff_exposed_singleton.mpr ?_)
  obtain ⟨a, ha_sum, ha_bnd, ha_I, ha_J⟩ := exists_face_weights (Finset.disjoint_empty_right {k})
    (Or.inl ⟨by simp; omega, by simp; omega⟩)
  obtain ⟨z, hz⟩ := exists_inner_eq_of_sum_zero hu ha_sum
  have hH_conv : Convex ℝ {y : E | ⟪z, y⟫ ≤ 1 ∧ (⟪z, y⟫ = 1 → y = u k)} := by
    rintro y₁ ⟨h₁, e₁⟩ y₂ ⟨h₂, e₂⟩ c₁ c₂ hc₁ hc₂ hsum
    refine ⟨by simp only [inner_add_right, real_inner_smul_right]; nlinarith, fun heq ↦ ?_⟩
    simp only [inner_add_right, real_inner_smul_right] at heq
    rcases hc₁.eq_or_lt with rfl | _
    · obtain rfl : c₂ = 1 := by linarith
      simp [e₂ (by linarith)]
    · rcases hc₂.eq_or_lt with rfl | _
      · obtain rfl : c₁ = 1 := by linarith
        simp [e₁ (by linarith)]
      · rw [e₁ (by nlinarith), e₂ (by nlinarith), ← add_smul, hsum, one_smul]
  have hH_sub : ∀ y ∈ vkfPolytope u, ⟪z, y⟫ ≤ 1 ∧ (⟪z, y⟫ = 1 → y = u k) := fun y hy ↦
    convexHull_min (by
      rintro _ (⟨m, rfl⟩ | ⟨m, rfl⟩)
      · rcases eq_or_ne m k with rfl | hm
        · simp [hz m, (ha_I m).mpr (Finset.mem_singleton_self m)]
        · have hlt : ⟪z, u m⟫ < 1 := (hz m).symm ▸ lt_of_le_of_ne (ha_bnd m).2
            (fun h ↦ hm (Finset.mem_singleton.mp ((ha_I m).mp h)))
          exact ⟨hlt.le, fun h ↦ absurd h hlt.ne⟩
      · have hlt : ⟪z, -u m⟫ < 1 := by
          rw [inner_neg_right, hz m]; exact lt_of_le_of_ne (by linarith [(ha_bnd m).1])
            (fun h ↦ Finset.notMem_empty m ((ha_J m).mp (by linarith)))
        exact ⟨hlt.le, fun h ↦ absurd h hlt.ne⟩) hH_conv (vkfPolytope_def u ▸ hy)
  have hzk : ⟪z, u k⟫ = 1 := (hz k).trans ((ha_I k).mpr (Finset.mem_singleton_self k))
  intro _; refine ⟨innerSL ℝ z, Set.ext fun y ↦ ?_⟩
  simp only [Set.mem_singleton_iff, Set.mem_ofPred_eq, innerSL_apply_apply]
  exact ⟨fun hy ↦ ⟨hy ▸ mem_vkf_inl u k, fun w hw ↦ by rw [hy, hzk]; exact (hH_sub w hw).1⟩,
    fun ⟨hyP, hmax⟩ ↦ (hH_sub y hyP).2
      (le_antisymm (hH_sub y hyP).1 (hzk ▸ hmax (u k) (mem_vkf_inl u k)))⟩

/-- Extreme points of `vkfPolytope u` (`3 ≤ n`) are `range u ∪ range (-u)`. -/
theorem extremePoints_vkfPolytope {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {n : ℕ} (hn : 3 ≤ n) {u : Fin n → E} (hu : IsCircuit u) :
    (vkfPolytope u).extremePoints ℝ = Set.range u ∪ Set.range (-u) := by
  refine Subset.antisymm (vkfPolytope_def u ▸ extremePoints_convexHull_subset) ?_
  rintro _ (⟨k, rfl⟩ | ⟨k, rfl⟩)
  · exact mem_extremePoints_vkfPolytope_left hn hu k
  · exact vkfPolytope_neg u ▸ mem_extremePoints_vkfPolytope_left hn (isCircuit_neg hu) k

private lemma face_pair_exists_form {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {n : ℕ} (hn : 3 ≤ n) {u : Fin n → E} (hu : IsCircuit u)
    {I J : Finset (Fin n)} (hdisj : I ∩ J = ∅)
    (hcard : (2 * I.card < n ∧ 2 * J.card < n) ∨ (2 * I.card = n ∧ J = Iᶜ))
    (hne : I.Nonempty ∨ J.Nonempty) :
    ∃ z : E, Convex.IsFace (vkfPolytope u)
        (convexHull ℝ ((u '' (I : Set (Fin n))) ∪ ((-u) '' (J : Set (Fin n))))) ∧
      {x ∈ vkfPolytope u | ⟪z, x⟫ = 1} =
        convexHull ℝ ((u '' (I : Set (Fin n))) ∪ ((-u) '' (J : Set (Fin n)))) := by
  obtain ⟨a, ha_sum, ha_bnd, ha_I, ha_J⟩ :=
    exists_face_weights (Finset.disjoint_iff_inter_eq_empty.mpr hdisj) hcard
  obtain ⟨z, hz⟩ := exists_inner_eq_of_sum_zero hu ha_sum
  have hle_vkf : ∀ x ∈ vkfPolytope u, ⟪z, x⟫ ≤ 1 := fun x hx ↦ convexHull_min (by
    rintro _ (⟨k, rfl⟩ | ⟨k, rfl⟩)
    · exact show ⟪z, u k⟫ ≤ 1 by rw [hz k]; exact (ha_bnd k).2
    · exact show ⟪z, -u k⟫ ≤ 1 by rw [inner_neg_right, hz k]; linarith [(ha_bnd k).1])
    ((convex_Iic 1).linear_preimage (innerSL ℝ z).toLinearMap) (vkfPolytope_def u ▸ hx)
  let H : Set E := {x ∈ vkfPolytope u | ⟪z, x⟫ = 1}
  have hH_face : Convex.IsFace (vkfPolytope u) H := by
    obtain ⟨x₀, hx₀P, hx₀eq⟩ : ∃ x₀ ∈ vkfPolytope u, ⟪z, x₀⟫ = 1 := by
      rcases hne with ⟨i, hi⟩ | ⟨j, hj⟩
      · exact ⟨u i, mem_vkf_inl u i, (hz i).trans ((ha_I i).mpr hi)⟩
      · exact ⟨-u j, mem_vkf_inr u j, by rw [inner_neg_right, hz j, (ha_J j).mpr hj, neg_neg]⟩
    suffices H = Convex.supportFaceSet (vkfPolytope u) z from
      this ▸ Convex.isFace_supportFaceSet (vkfPolytope u) z
    ext x; simp only [H, Convex.mem_supportFaceSet_iff]; refine and_congr_right fun hxP ↦ ?_
    simp_rw [real_inner_comm z _]; exact ⟨fun hx y hy ↦ hx.symm ▸ hle_vkf y hy,
      fun hmax ↦ le_antisymm (hle_vkf x hxP) (hx₀eq ▸ hmax x₀ hx₀P)⟩
  have h_ext : (vkfPolytope u).extremePoints ℝ ∩ H =
      (u '' (I : Set (Fin n))) ∪ ((-u) '' (J : Set (Fin n))) := by
    ext x; rw [extremePoints_vkfPolytope hn hu]
    simp only [H, Set.mem_inter_iff, Set.mem_union, Set.mem_image, Finset.mem_coe,
      Set.mem_ofPred_eq, Set.mem_range]; constructor
    · rintro ⟨⟨k, rfl⟩ | ⟨k, rfl⟩, _, hzx⟩
      · exact Or.inl ⟨k, (ha_I k).mp ((hz k).symm.trans hzx), rfl⟩
      · exact Or.inr ⟨k, (ha_J k).mp (by
          rw [Pi.neg_apply, inner_neg_right, hz k] at hzx; linarith), rfl⟩
    · rintro (⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩)
      · exact ⟨Or.inl ⟨k, rfl⟩, mem_vkf_inl u k, (hz k).trans ((ha_I k).mpr hk)⟩
      · exact ⟨Or.inr ⟨k, rfl⟩, mem_vkf_inr u k, by
          rw [Pi.neg_apply, inner_neg_right, hz k, (ha_J k).mpr hk, neg_neg]⟩
  have hHeq := (Convex.IsFace.eq_convexHull_extremePoints (vkfPolytope_isPolytope u)
    hH_face).trans (congrArg (convexHull ℝ) h_ext)
  exact ⟨z, hHeq ▸ hH_face, hHeq⟩

private lemma mem_face_pair_left {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {n : ℕ} (hn : 3 ≤ n) {u : Fin n → E} (hu : IsCircuit u)
    {I J : Finset (Fin n)} {F : Set E}
    (hFdef : F = convexHull ℝ ((u '' (I : Set (Fin n))) ∪ ((-u) '' (J : Set (Fin n)))))
    (hF : Convex.IsFace (vkfPolytope u) F) {l : StrongDual ℝ E} {c : ℝ} (hc : 0 < c)
    (hFeq : F = vkfPolytope u ∩ {x | l x = c}) (k : Fin n) : l (u k) / c = 1 ↔ k ∈ I := by
  have hk : l (u k) / c = 1 ↔ u k ∈ F := by
    rw [hFeq]; simp [mem_vkf_inl u k, div_eq_one_iff_eq hc.ne']
  refine hk.trans ⟨fun hkF ↦ ?_, fun hkI ↦ hFdef ▸ subset_convexHull ℝ _ (Or.inl ⟨k, hkI, rfl⟩)⟩
  have hkx : u k ∈ F.extremePoints ℝ :=
    hF.extremePoints_eq ▸ ⟨mem_extremePoints_vkfPolytope_left hn hu k, hkF⟩
  rw [hFdef] at hkx
  rcases extremePoints_convexHull_subset hkx with ⟨i, hi, hiu⟩ | ⟨j, _, hju⟩
  · exact injective_of_isCircuit hu hiu ▸ hi
  · exact absurd hju.symm (circuit_ne_neg_of_three_le hn hu k j)

/-- Proper faces of `vkfPolytope u` (`3 ≤ n`) are characterized by `I ∩ J = ∅` and
`(2 * |I| < n ∧ 2 * |J| < n) ∨ (2 * |I| = n ∧ J = Iᶜ)`. -/
theorem isFace_vkfPolytope_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {n : ℕ} (hn : 3 ≤ n) {u : Fin n → E} (hu : IsCircuit u)
    (I J : Finset (Fin n)) :
    (Convex.IsFace (vkfPolytope u)
        (convexHull ℝ ((u '' (I : Set (Fin n))) ∪ ((-u) '' (J : Set (Fin n))))) ∧
      convexHull ℝ ((u '' (I : Set (Fin n))) ∪ ((-u) '' (J : Set (Fin n)))) ≠ vkfPolytope u) ↔
      I ∩ J = ∅ ∧ ((2 * I.card < n ∧ 2 * J.card < n) ∨ (2 * I.card = n ∧ J = Iᶜ)) := by
  set F := convexHull ℝ ((u '' (I : Set (Fin n))) ∪ ((-u) '' (J : Set (Fin n))))
  constructor
  · rintro ⟨hF, hFne⟩; rcases F.eq_empty_or_nonempty with hFemp | hF_ne
    · obtain rfl : I = ∅ := eq_empty_iff_forall_notMem.mpr fun i hi ↦
        hFemp.subset (subset_convexHull ℝ _ (Or.inl ⟨i, hi, rfl⟩))
      obtain rfl : J = ∅ := eq_empty_iff_forall_notMem.mpr fun j hj ↦
        hFemp.subset (subset_convexHull ℝ _ (Or.inr ⟨j, hj, rfl⟩))
      exact ⟨by simp, Or.inl ⟨by simp; omega, by simp; omega⟩⟩
    · have hcp := Convex.isCompactPolyhedron_iff_nonempty_and_isPolytope.mpr
        ⟨⟨0, interior_subset (zero_mem_interior_vkfPolytope hu)⟩, vkfPolytope_isPolytope u⟩
      rcases ((hcp.isFace_tfae hF_ne).out 1 3).mp hF with heq | ⟨l, c, hl_ne, hsub, hFeq⟩
      · exact absurd heq hFne
      · rw [ContinuousLinearMap.frontier_supportingHalfspace hl_ne] at hFeq
        have hsub' (x) (hx : x ∈ vkfPolytope u) : l x ≤ c :=
          ContinuousLinearMap.mem_supportingHalfspace_iff.mp (hsub hx)
        have hc_pos : 0 < c := lt_of_le_of_ne
          (by simpa using hsub' 0 (interior_subset (zero_mem_interior_vkfPolytope hu)))
          fun hc_eq ↦ hl_ne (ContinuousLinearMap.ext fun x ↦ by
            have h0 (k) : l (u k) = 0 := le_antisymm
              (by simpa [hc_eq] using hsub' (u k) (mem_vkf_inl u k))
              (by have := hsub' (-u k) (mem_vkf_inr u k); rw [map_neg, ← hc_eq] at this
                  linarith)
            rw [← sum_circuitCoord_smul hu x, map_sum]; simp [h0])
        let a : Fin n → ℝ := fun k ↦ l (u k) / c
        have ha_sum : ∑ k : Fin n, a k = 0 := by
          simp [a, ← Finset.sum_div, ← map_sum, sum_eq_zero_of_isCircuit hu]
        have ha_bnd (k : Fin n) : -1 ≤ a k ∧ a k ≤ 1 := by
          have h1 := hsub' (u k) (mem_vkf_inl u k); have h2 := hsub' (-u k) (mem_vkf_inr u k)
          rw [map_neg] at h2
          exact ⟨(le_div_iff₀ hc_pos).mpr (by linarith), (div_le_one hc_pos).mpr h1⟩
        have h_mem_I (k : Fin n) : a k = 1 ↔ k ∈ I :=
          mem_face_pair_left hn hu rfl hF hc_pos hFeq k
        have h_mem_J (k : Fin n) : a k = -1 ↔ k ∈ J := by
          have h := mem_face_pair_left hn (isCircuit_neg hu)
            (by rw [neg_neg, Set.union_comm] : F = _) (vkfPolytope_neg u ▸ hF) hc_pos
            (vkfPolytope_neg u ▸ hFeq) k
          rw [Pi.neg_apply, map_neg, neg_div, neg_eq_iff_eq_neg] at h; exact h
        have hdisj : I ∩ J = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun k hk ↦ by
          rw [Finset.mem_inter] at hk; linarith [(h_mem_I k).mpr hk.1, (h_mem_J k).mpr hk.2]
        obtain ⟨hI_le, hI_sat⟩ :=
          face_sum_zero_card_bound ha_sum ha_bnd fun k hk ↦ (h_mem_I k).mpr hk
        obtain ⟨hJ_le, hJ_sat⟩ := face_sum_zero_card_bound
          (by simp [Finset.sum_neg_distrib, ha_sum] : ∑ k, (-a k) = 0)
          (fun k ↦ ⟨by linarith [(ha_bnd k).2], by linarith [(ha_bnd k).1]⟩)
          (fun k hk ↦ by linarith [(h_mem_J k).mpr hk])
        refine ⟨hdisj, ?_⟩; by_cases hIeq : 2 * I.card = n
        · exact Or.inr ⟨hIeq, Finset.ext fun k ↦ ⟨fun hkJ ↦ Finset.mem_compl.mpr fun hkI ↦
            Finset.notMem_empty k (hdisj ▸ Finset.mem_inter.mpr ⟨hkI, hkJ⟩),
            fun hkC ↦ (h_mem_J k).mp (hI_sat hIeq k hkC)⟩⟩
        · by_cases hJeq : 2 * J.card = n
          · have hI_eq : I = Jᶜ := Finset.ext fun m ↦ ⟨fun hmI ↦ Finset.mem_compl.mpr fun hmJ ↦
              Finset.notMem_empty m (hdisj ▸ Finset.mem_inter.mpr ⟨hmI, hmJ⟩),
              fun hmC ↦ (h_mem_I m).mp (by linarith [hJ_sat hJeq m hmC])⟩
            exact absurd (by rw [hI_eq, Finset.card_compl, Fintype.card_fin]; omega) hIeq
          · exact Or.inl ⟨lt_of_le_of_ne hI_le hIeq, lt_of_le_of_ne hJ_le hJeq⟩
  · rintro ⟨hdisj, hcard⟩; by_cases hne : I.Nonempty ∨ J.Nonempty
    · obtain ⟨z, hF_face, hFeq⟩ := face_pair_exists_form hn hu hdisj hcard hne
      refine ⟨hF_face, fun heq ↦ ?_⟩
      have hboth (k : Fin n) (h1 : u k ∈ F) (h2 : (-u) k ∈ F) : False := by
        dsimp [F] at h1 h2; rw [← hFeq] at h1 h2
        have a1 := h1.2; have a2 := h2.2; rw [inner_neg_right] at a2; linarith
      rcases hne with ⟨i, hi⟩ | ⟨j, hj⟩
      · exact hboth i (subset_convexHull ℝ _ (Or.inl ⟨i, hi, rfl⟩)) (heq.symm ▸ mem_vkf_inr u i)
      · exact hboth j (heq.symm ▸ mem_vkf_inl u j) (subset_convexHull ℝ _ (Or.inr ⟨j, hj, rfl⟩))
    · rw [not_or, Finset.not_nonempty_iff_eq_empty, Finset.not_nonempty_iff_eq_empty] at hne
      rcases hne with ⟨rfl, rfl⟩; have hF0 : F = ∅ := by simp [F]
      rw [hF0]; exact ⟨Convex.isFace_empty _, fun h ↦
        (h ▸ interior_subset (zero_mem_interior_vkfPolytope hu) : (0 : E) ∈ (∅ : Set E))⟩

/-- Every proper face of `vkfPolytope u` (`3 ≤ n`) is `Conv({uᵢ | i ∈ I} ∪ {-uⱼ | j ∈ J})`. -/
theorem exists_pair_eq_of_isFace_vkfPolytope {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {n : ℕ} (hn : 3 ≤ n) {u : Fin n → E}
    (hu : IsCircuit u) {F : Set E} (hF : Convex.IsFace (vkfPolytope u) F)
    (hFne : F ≠ vkfPolytope u) :
    ∃ I J : Finset (Fin n),
      F = convexHull ℝ ((u '' (I : Set (Fin n))) ∪ ((-u) '' (J : Set (Fin n)))) ∧
        I ∩ J = ∅ ∧ ((2 * I.card < n ∧ 2 * J.card < n) ∨ (2 * I.card = n ∧ J = Iᶜ)) := by
  classical
  let I := Finset.univ.filter (fun i ↦ u i ∈ F); let J := Finset.univ.filter (fun j ↦ -u j ∈ F)
  have hF_eq : F = convexHull ℝ ((u '' (I : Set (Fin n))) ∪ ((-u) '' (J : Set (Fin n)))) := by
    rw [Convex.IsFace.eq_convexHull_extremePoints (vkfPolytope_isPolytope u) hF,
      extremePoints_vkfPolytope hn hu]; congr 1; ext x
    simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_range, Set.mem_image, Finset.mem_coe,
      Finset.mem_filter, Finset.mem_univ, true_and, I, J]
    exact ⟨fun ⟨h, hx⟩ ↦ h.elim (fun ⟨i, hi⟩ ↦ Or.inl ⟨i, by rw [hi]; exact hx, hi⟩)
      (fun ⟨j, hj⟩ ↦ Or.inr ⟨j, by change (-u) j ∈ F; rw [hj]; exact hx, hj⟩),
      fun h ↦ h.elim (fun ⟨i, hi, hx⟩ ↦ ⟨Or.inl ⟨i, hx⟩, hx ▸ hi⟩)
        (fun ⟨j, hj, hx⟩ ↦ ⟨Or.inr ⟨j, hx⟩, hx ▸ hj⟩)⟩
  have hcond := (isFace_vkfPolytope_iff hn hu I J).mp ⟨hF_eq ▸ hF, hF_eq ▸ hFne⟩
  exact ⟨I, J, hF_eq, hcond.1, hcond.2⟩

end Proposition8

section Proposition9

/-- For convex sets `K, L` containing `0` in their interior, `gauge (K ∩ L)` equals
`max (gauge K) (gauge L)`. -/
theorem gauge_inter_eq_max {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [ContinuousSMul ℝ E] {K L : Set E} (hKc : Convex ℝ K) (hLc : Convex ℝ L)
    (hK0 : (0 : E) ∈ interior K) (hL0 : (0 : E) ∈ interior L) (x : E) :
    gauge (K ∩ L) x = max (gauge K x) (gauge L x) := by
  have hKL0 : (0 : E) ∈ interior (K ∩ L) := (interior_inter (s := K) (t := L)).symm ▸ ⟨hK0, hL0⟩
  have hKL_abs : Absorbent ℝ (K ∩ L) := absorbent_nhds_zero (mem_interior_iff_mem_nhds.mp hKL0)
  refine le_antisymm ?_ (max_le (gauge_mono hKL_abs Set.inter_subset_left x)
    (gauge_mono hKL_abs Set.inter_subset_right x))
  set M := max (gauge K x) (gauge L x)
  have hM0 : 0 ≤ M := (gauge_nonneg x).trans (le_max_left _ _)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_; have hr : 0 < M + ε := by linarith
  have hm {S : Set E} (hSc : Convex ℝ S) (hS0 : (0 : E) ∈ interior S)
      (hlt : gauge S x < M + ε) : (M + ε)⁻¹ • x ∈ S := by
    obtain ⟨b, hb0, hbr, y, hy, rfl⟩ :=
      exists_lt_of_gauge_lt (absorbent_nhds_zero (mem_interior_iff_mem_nhds.mp hS0)) hlt
    have hsm : ((M + ε)⁻¹ * b) • y ∈ S := by
      rw [mul_comm, ← div_eq_mul_inv]; exact hSc.smul_mem_of_zero_mem (interior_subset hS0) hy
        ⟨div_nonneg hb0.le hr.le, div_le_one_of_le₀ hbr.le hr.le⟩
    dsimp only; rwa [← smul_smul] at hsm
  exact gauge_le_of_mem hr.le ((Set.mem_smul_set_iff_inv_smul_mem₀ hr.ne' (K ∩ L) x).mpr
    ⟨hm hKc hK0 ((le_max_left _ _).trans_lt (by linarith)),
     hm hLc hL0 ((le_max_right _ _).trans_lt (by linarith))⟩)

/-- Gauge of `vkfPolytope u` equals the support function of `oneSidedPolar (vkfPolytope u)`. -/
theorem gauge_vkfPolytope_eq_innerSupportFun_polar {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {n : ℕ} {u : Fin n → E} (hu : IsCircuit u) (x : E) :
    gauge (vkfPolytope u) x =
      sSup ((fun y : E ↦ ⟪y, x⟫) '' InnerProductSpace.oneSidedPolar (vkfPolytope u)) := by
  let K : ConvexBody E := ⟨vkfPolytope u, (vkfPolytope_isPolytope u).convex,
    (vkfPolytope_isPolytope u).isCompact, ⟨0, interior_subset (zero_mem_interior_vkfPolytope hu)⟩⟩
  exact (K.gauge_eq_innerSupportFun_polarBody (zero_mem_interior_vkfPolytope hu) x).trans
    (by rw [ConvexBody.innerSupportFun_def, ConvexBody.coe_polarBody]; rfl)

/-- For an equiangular circuit `u`, `oneSidedPolar (Conv(range u)) = Conv(range (-u))`. -/
theorem oneSidedPolar_simplex_eq_neg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} {u : Fin n → E} (hu : IsEquiangularCircuit u) :
    InnerProductSpace.oneSidedPolar (convexHull ℝ (Set.range u)) =
      convexHull ℝ (Set.range (-u)) := by
  obtain ⟨hcir, hgram⟩ := isEquiangularCircuit_iff.mp hu
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (isCircuit_iff.mp hcir).1
  refine Subset.antisymm (fun y hy ↦ ?_) (convexHull_min (by
    rintro _ ⟨j, rfl⟩; rw [InnerProductSpace.oneSidedPolar_convexHull,
      InnerProductSpace.mem_oneSidedPolar]; rintro _ ⟨i, rfl⟩
    rw [Pi.neg_apply, inner_neg_right, hgram i j]; split_ifs <;> linarith)
    (InnerProductSpace.convex_oneSidedPolar _))
  rw [InnerProductSpace.oneSidedPolar_convexHull, InnerProductSpace.mem_oneSidedPolar] at hy
  let lam := circuitCoord hcir y; have hlam : ∑ i, lam i = 0 := sum_circuitCoord hcir y
  have hy_eq : y = ∑ i, lam i • u i := (sum_circuitCoord_smul hcir y).symm
  have hinner (i : Fin n) : ⟪u i, y⟫ = (n : ℝ) * lam i := by
    rw [hy_eq, inner_sum]; simp [real_inner_smul_right, hgram i, sub_mul, Finset.sum_sub_distrib,
      Finset.sum_ite_eq, hlam, mul_comm]
  rw [mem_convexHull_range_iff]; refine ⟨fun i ↦ (n : ℝ)⁻¹ - lam i, fun i ↦ ?_,
    by simp [Finset.sum_sub_distrib, hlam, mul_inv_cancel₀ hn_pos.ne'], ?_⟩
  · have hle := (le_div_iff₀' hn_pos).mpr (hinner i ▸ hy (u i) ⟨i, rfl⟩)
    rw [one_div] at hle; linarith
  · simp [hy_eq, sub_smul, Finset.sum_sub_distrib, ← Finset.smul_sum,
      sum_eq_zero_of_isCircuit hcir]

/-- For an equiangular circuit `u`, `oneSidedPolar (Conv(range (-u))) = Conv(range u)`. -/
theorem oneSidedPolar_neg_simplex_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} {u : Fin n → E} (hu : IsEquiangularCircuit u) :
    InnerProductSpace.oneSidedPolar (convexHull ℝ (Set.range (-u))) =
      convexHull ℝ (Set.range u) := by
  simpa [neg_neg] using oneSidedPolar_simplex_eq_neg (isEquiangularCircuit_iff.mpr
    ⟨isCircuit_neg (isEquiangularCircuit_iff.mp hu).1,
      fun i j ↦ by simp [(isEquiangularCircuit_iff.mp hu).2 i j]⟩)

/-- For an equiangular circuit `u`, `oneSidedPolar (vkfPolytope u) = Δ ∩ ∇`. -/
theorem oneSidedPolar_vkfPolytope_eq_inter {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {n : ℕ} {u : Fin n → E} (hu : IsEquiangularCircuit u) :
    InnerProductSpace.oneSidedPolar (vkfPolytope u) =
      convexHull ℝ (Set.range u) ∩ convexHull ℝ (Set.range (-u)) := by
  rw [vkfPolytope_def, InnerProductSpace.oneSidedPolar_convexHull,
    InnerProductSpace.oneSidedPolar_union,
    ← InnerProductSpace.oneSidedPolar_convexHull (Set.range u),
    ← InnerProductSpace.oneSidedPolar_convexHull (Set.range (-u)),
    oneSidedPolar_simplex_eq_neg hu, oneSidedPolar_neg_simplex_eq hu, Set.inter_comm]

end Proposition9

section Proposition10AndCorollary11

private lemma gauge_eq_of_mem_smul_iff {E : Type*} [AddCommGroup E] [Module ℝ E]
    {S : Set E} {x : E} {M : ℝ} (hM0 : 0 ≤ M)
    (hiff : ∀ {r : ℝ}, 0 < r → (x ∈ r • S ↔ M ≤ r)) : gauge S x = M := by
  rw [gauge, show {r : ℝ | 0 < r ∧ x ∈ r • S} = {r : ℝ | 0 < r ∧ M ≤ r} from
    Set.ext fun _ ↦ and_congr_right fun hr ↦ hiff hr]
  rcases hM0.eq_or_lt with rfl | hM
  · rw [show {r : ℝ | 0 < r ∧ 0 ≤ r} = Set.Ioi 0 from Set.ext fun _ ↦ ⟨(·.1), fun h ↦ ⟨h, h.le⟩⟩,
      csInf_Ioi]
  · rw [show {r : ℝ | 0 < r ∧ M ≤ r} = Set.Ici M from Set.ext fun _ ↦
      ⟨(·.2), fun h ↦ ⟨hM.trans_le h, h⟩⟩, csInf_Ici]

/-- Minkowski gauge of `Δ = Conv(range u)` in circuit coordinates. -/
theorem gauge_convexHull_circuit {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}
    {u : Fin n → E} (hu : IsCircuit u) {lam : Fin n → ℝ} (hlam : ∑ i, lam i = 0)
    {x : E} (hx : x = ∑ i, lam i • u i) :
    gauge (convexHull ℝ (Set.range u)) x =
      (n : ℝ) * Finset.univ.sup' ⟨⟨0, (isCircuit_iff.mp hu).1⟩, Finset.mem_univ _⟩
        (fun i ↦ max (-lam i) 0) := by
  let i₀ : Fin n := ⟨0, (isCircuit_iff.mp hu).1⟩
  have H : (Finset.univ : Finset (Fin n)).Nonempty := ⟨i₀, Finset.mem_univ _⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (isCircuit_iff.mp hu).1
  refine gauge_eq_of_mem_smul_iff (mul_nonneg hn_pos.le
    ((le_max_right _ 0).trans (Finset.le_sup' (fun i ↦ max (-lam i) 0) (mem_univ i₀))))
    fun {r} hr ↦ ?_
  rw [mem_smul_convexHull_circuit_iff hu hlam hx hr]
  exact ⟨fun h ↦ (le_div_iff₀' hn_pos).mp ((Finset.sup'_le_iff H _).mpr fun i _ ↦
      (le_div_iff₀' hn_pos).mpr (h i)), fun h i ↦ (mul_le_mul_of_nonneg_left
      (Finset.le_sup' (fun i ↦ max (-lam i) 0) (Finset.mem_univ i)) hn_pos.le).trans h⟩

/-- Minkowski gauge of `∇ = Conv(range (-u))` in circuit coordinates. -/
theorem gauge_convexHull_neg_circuit {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}
    {u : Fin n → E} (hu : IsCircuit u) {lam : Fin n → ℝ} (hlam : ∑ i, lam i = 0)
    {x : E} (hx : x = ∑ i, lam i • u i) :
    gauge (convexHull ℝ (Set.range (-u))) x =
      (n : ℝ) * Finset.univ.sup' ⟨⟨0, (isCircuit_iff.mp hu).1⟩, Finset.mem_univ _⟩
        (fun i ↦ max (lam i) 0) := by
  simpa only [neg_neg] using gauge_convexHull_circuit (isCircuit_neg hu) (by simp [hlam])
    (hx.trans (Finset.sum_congr rfl fun i _ ↦ (neg_smul_neg (lam i) (u i)).symm))

/-- Minkowski gauge of `Δ ∩ ∇` in circuit coordinates. -/
theorem gauge_inter_convexHull_circuit {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}
    {u : Fin n → E} (hu : IsCircuit u) {lam : Fin n → ℝ} (hlam : ∑ i, lam i = 0)
    {x : E} (hx : x = ∑ i, lam i • u i) :
    gauge (convexHull ℝ (Set.range u) ∩ convexHull ℝ (Set.range (-u))) x =
      (n : ℝ) * Finset.univ.sup' ⟨⟨0, (isCircuit_iff.mp hu).1⟩, Finset.mem_univ _⟩
        (fun i ↦ |lam i|) := by
  let i₀ : Fin n := ⟨0, (isCircuit_iff.mp hu).1⟩
  have H : (Finset.univ : Finset (Fin n)).Nonempty := ⟨i₀, Finset.mem_univ _⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (isCircuit_iff.mp hu).1
  refine gauge_eq_of_mem_smul_iff (mul_nonneg hn_pos.le
    ((abs_nonneg _).trans (Finset.le_sup' (fun i ↦ |lam i|) (Finset.mem_univ i₀))))
    fun {r} hr ↦ ?_
  rw [Set.smul_set_inter₀ hr.ne', Set.mem_inter_iff,
    mem_smul_convexHull_circuit_iff hu hlam hx hr,
    mem_smul_convexHull_circuit_iff (isCircuit_neg hu) (by simp [hlam])
      (hx.trans (Finset.sum_congr rfl fun i _ ↦ (neg_smul_neg (lam i) (u i)).symm)) hr]
  simp_rw [neg_neg, mul_max_zero_le_iff hn_pos hr.le]
  rw [← le_div_iff₀' hn_pos, Finset.sup'_le_iff H _]
  simp_rw [abs_le, neg_le, Finset.mem_univ, true_implies]; exact forall_and.symm

/-- Minkowski gauge of `oneSidedPolar (vkfPolytope u)` under `IsEquiangularCircuit u`. -/
theorem gauge_oneSidedPolar_vkfPolytope {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} {u : Fin n → E} (hu : IsEquiangularCircuit u) {lam : Fin n → ℝ}
    (hlam : ∑ i, lam i = 0) {x : E} (hx : x = ∑ i, lam i • u i) :
    gauge (InnerProductSpace.oneSidedPolar (vkfPolytope u)) x =
      (n : ℝ) * Finset.univ.sup'
        ⟨⟨0, (isCircuit_iff.mp (isEquiangularCircuit_iff.mp hu).1).1⟩, Finset.mem_univ _⟩
        (fun i ↦ |lam i|) := by
  rw [oneSidedPolar_vkfPolytope_eq_inter hu]
  exact gauge_inter_convexHull_circuit (isEquiangularCircuit_iff.mp hu).1 hlam hx

/-- `x ∈ Δ ∩ ∇` iff `x = ∑ λᵢ uᵢ` with `∑ λᵢ = 0` and `|λᵢ| ≤ 1 / n`. -/
theorem mem_inter_convexHull_circuit_iff {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}
    {u : Fin n → E} (hu : IsCircuit u) (x : E) :
    x ∈ convexHull ℝ (Set.range u) ∩ convexHull ℝ (Set.range (-u)) ↔
      ∃ lam : Fin n → ℝ,
        (∑ i, lam i = 0) ∧ (∀ i, |lam i| ≤ (n : ℝ)⁻¹) ∧ x = ∑ i, lam i • u i := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (isCircuit_iff.mp hu).1
  have h1_iff {lam : Fin n → ℝ} (hlam : ∑ i, lam i = 0) (hx : x = ∑ i, lam i • u i) :
      x ∈ convexHull ℝ (Set.range u) ∩ convexHull ℝ (Set.range (-u)) ↔
        ∀ i, |lam i| ≤ (n : ℝ)⁻¹ := by
    have h1 := mem_smul_convexHull_circuit_iff hu hlam hx zero_lt_one
    have h2 := mem_smul_convexHull_circuit_iff (isCircuit_neg hu) (by simp [hlam])
      (hx.trans (Finset.sum_congr rfl fun j _ ↦ (neg_smul_neg _ _).symm)) zero_lt_one
    simp only [one_smul, neg_neg, mul_max_zero_le_iff hn_pos zero_le_one, one_div] at h1 h2
    simp only [Set.mem_inter_iff, h1, h2, abs_le, neg_le]
    exact ⟨fun ⟨a, b⟩ i ↦ ⟨a i, b i⟩, fun h ↦ ⟨fun i ↦ (h i).1, fun i ↦ (h i).2⟩⟩
  exact ⟨fun hx ↦ ⟨circuitCoord hu x, sum_circuitCoord hu x,
      (h1_iff (sum_circuitCoord hu x) (sum_circuitCoord_smul hu x).symm).mp hx,
      (sum_circuitCoord_smul hu x).symm⟩,
    fun ⟨lam, hlam, hbd, hx⟩ ↦ (h1_iff hlam hx).mpr hbd⟩

/-- Under `IsEquiangularCircuit u`, `x ∈ (vkfPolytope u)°` iff `x = ∑ λᵢ uᵢ` with `∑ λᵢ = 0`
and `|λᵢ| ≤ 1 / n`. -/
theorem mem_oneSidedPolar_vkfPolytope_iff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {n : ℕ} {u : Fin n → E} (hu : IsEquiangularCircuit u) (x : E) :
    x ∈ InnerProductSpace.oneSidedPolar (vkfPolytope u) ↔
      ∃ lam : Fin n → ℝ,
        (∑ i, lam i = 0) ∧ (∀ i, |lam i| ≤ (n : ℝ)⁻¹) ∧ x = ∑ i, lam i • u i := by
  rw [oneSidedPolar_vkfPolytope_eq_inter hu]
  exact mem_inter_convexHull_circuit_iff (isEquiangularCircuit_iff.mp hu).1 x

end Proposition10AndCorollary11

section Definition12AndTheorem13

private noncomputable def fracSet {n : ℕ} (y : Fin n → ℝ) : Finset (Fin n) :=
  @Finset.filter (Fin n) (fun i ↦ 0 < y i ∧ y i < 1) (Classical.decPred _) Finset.univ

private lemma mem_fracSet_iff {n : ℕ} {y : Fin n → ℝ} {i : Fin n} :
    i ∈ fracSet y ↔ 0 < y i ∧ y i < 1 := by simp [fracSet]

private lemma mem_fracSet_of_ne_zero_one {n : ℕ} {y : Fin n → ℝ} {i : Fin n}
    (h0 : 0 ≤ y i) (h1 : y i ≤ 1) (hne : ¬(y i = 0 ∨ y i = 1)) : i ∈ fracSet y :=
  mem_fracSet_iff.mpr ⟨lt_of_le_of_ne h0 (fun h ↦ hne (Or.inl h.symm)),
    lt_of_le_of_ne h1 (fun h ↦ hne (Or.inr h))⟩

private lemma convex_box_slice {n : ℕ} (s : ℝ) :
    Convex ℝ {y : Fin n → ℝ | (∀ i, 0 ≤ y i ∧ y i ≤ 1) ∧ ∑ i, y i = s} := by
  rintro x ⟨hx01, hxs⟩ y ⟨hy01, hys⟩ a b ha hb hab
  refine ⟨fun i ↦ ⟨by dsimp; nlinarith [(hx01 i).1, (hy01 i).1],
      by dsimp; nlinarith [(hx01 i).2, (hy01 i).2, ha, hb, hab]⟩, ?_⟩
  change ∑ i, (a * x i + b * y i) = s
  simp [Finset.sum_add_distrib, ← Finset.mul_sum, hxs, hys, ← add_mul, hab]

private def boxMove {n : ℕ} (y : Fin n → ℝ) (i j : Fin n) (k : Fin n) : ℝ :=
  if k = i then y i + min (1 - y i) (y j)
  else if k = j then y j - min (1 - y i) (y j) else y k

private lemma perturb_box_slice {n : ℕ} {s : ℝ} {y : Fin n → ℝ} (hy : ∀ i, 0 ≤ y i ∧ y i ≤ 1)
    (hsum : ∑ i, y i = s) {i j : Fin n} (hij : i ≠ j) (hi : i ∈ fracSet y)
    (hj : j ∈ fracSet y) :
    0 < min (1 - y i) (y j) ∧ (∀ k, 0 ≤ boxMove y i j k ∧ boxMove y i j k ≤ 1) ∧
      ∑ k, boxMove y i j k = s ∧ fracSet (boxMove y i j) ⊂ fracSet y := by
  rw [mem_fracSet_iff] at hi hj
  have hδ : 0 < min (1 - y i) (y j) := lt_min (sub_pos.mpr hi.2) hj.1
  refine ⟨hδ, fun k ↦ ?_, ?_, Finset.ssubset_iff_subset_ne.mpr ⟨fun k hk ↦ ?_, fun heq ↦ ?_⟩⟩
  · dsimp [boxMove]; split_ifs
    · exact ⟨by linarith [hi.1, hδ], by linarith [min_le_left (1 - y i) (y j)]⟩
    · exact ⟨by linarith [min_le_right (1 - y i) (y j)], by linarith [hj.2, hδ]⟩
    · exact hy k
  · rw [← hsum, ← sub_eq_zero, ← Finset.sum_sub_distrib, Finset.sum_congr rfl fun k _ ↦
      show boxMove y i j k - y k = (if k = i then min (1 - y i) (y j) else 0) +
        if k = j then -min (1 - y i) (y j) else 0 by
          by_cases hki : k = i <;> by_cases hkj : k = j <;>
            simp [boxMove, hki, hkj, hij, hij.symm], Finset.sum_add_distrib]; simp
  · rw [mem_fracSet_iff] at hk ⊢; by_cases hki : k = i
    · exact hki ▸ hi
    · by_cases hkj : k = j <;> [exact hkj ▸ hj; simpa [boxMove, hki, hkj] using hk]
  · rcases le_total (1 - y i) (y j) with hmin | hmin
    · have := mem_fracSet_iff.mp (heq ▸ mem_fracSet_iff.mpr hi)
      have : boxMove y i j i = 1 := by simp [boxMove, min_eq_left hmin]
      linarith
    · have := mem_fracSet_iff.mp (heq ▸ mem_fracSet_iff.mpr hj)
      have : boxMove y i j j = 0 := by simp [boxMove, hij.symm, min_eq_right hmin]
      linarith

private lemma mem_convexHull_fracSet_card_le_one (n : ℕ) (s : ℝ) :
    ∀ m : ℕ, ∀ y : Fin n → ℝ, (∀ i, 0 ≤ y i ∧ y i ≤ 1) → ∑ i, y i = s →
      (fracSet y).card ≤ m → y ∈ convexHull ℝ {z : Fin n → ℝ |
        (∀ i, 0 ≤ z i ∧ z i ≤ 1) ∧ ∑ i, z i = s ∧ (fracSet z).card ≤ 1} := by
  intro m; induction m with
  | zero => intro y hy hsum _; exact subset_convexHull ℝ _ ⟨hy, hsum, by omega⟩
  | succ m ih =>
    intro y hy hsum hcard; by_cases h1 : (fracSet y).card ≤ 1
    · exact subset_convexHull ℝ _ ⟨hy, hsum, h1⟩
    · obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp (by omega : 1 < (fracSet y).card)
      obtain ⟨hδ₁, b1, s1, sub1⟩ := perturb_box_slice hy hsum hij hi hj
      obtain ⟨hδ₂, b2, s2, sub2⟩ := perturb_box_slice hy hsum hij.symm hj hi
      let δ₁ := min (1 - y i) (y j); let δ₂ := min (1 - y j) (y i)
      have hden : 0 < δ₁ + δ₂ := add_pos hδ₁ hδ₂
      have hy_eq : y = (δ₂ / (δ₁ + δ₂)) • boxMove y i j + (δ₁ / (δ₁ + δ₂)) • boxMove y j i := by
        ext k; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, boxMove]
        by_cases hki : k = i <;> by_cases hkj : k = j <;>
          simp [hki, hkj, hij, hij.symm] <;> field_simp [hden.ne'] <;> ring
      rw [hy_eq]; exact (convex_convexHull ℝ _)
        (ih _ b1 s1 (Nat.le_of_lt_succ ((Finset.card_lt_card sub1).trans_le hcard)))
        (ih _ b2 s2 (Nat.le_of_lt_succ ((Finset.card_lt_card sub2).trans_le hcard)))
        (div_nonneg hδ₂.le hden.le) (div_nonneg hδ₁.le hden.le)
        (by rw [← add_div, add_comm δ₂ δ₁, div_self hden.ne'])

private lemma fracSet_card_le_one_cases {n : ℕ} {z : Fin n → ℝ}
    (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1) (hcard : (fracSet z).card ≤ 1) :
    (∃ S : Finset (Fin n), (∀ i, z i = 0 ∨ z i = 1) ∧ ∑ i, z i = (S.card : ℝ)) ∨
      ∃ (i₀ : Fin n) (S : Finset (Fin n)), i₀ ∈ fracSet z ∧ (∀ j ≠ i₀, z j = 0 ∨ z j = 1) ∧
        S = Finset.univ.filter (fun j ↦ z j = 1) ∧ ∑ i, z i = z i₀ + (S.card : ℝ) := by
  classical
  rcases (fracSet z).eq_empty_or_nonempty with hemp | ⟨i₀, hi₀⟩
  · have h01 (i) : z i = 0 ∨ z i = 1 := by_contra fun hnot ↦
      Finset.notMem_empty i (hemp ▸ mem_fracSet_of_ne_zero_one (hz i).1 (hz i).2 hnot)
    let S := Finset.univ.filter (fun i ↦ z i = 1)
    have h1 (i) : z i = if i ∈ S then (1 : ℝ) else 0 := by
      by_cases hi : z i = 1 <;> simp [S, hi, (h01 i).resolve_right]
    exact Or.inl ⟨S, h01, by simp [h1]⟩
  · have hall (j) (hji : j ≠ i₀) : z j = 0 ∨ z j = 1 := by_contra fun hnot ↦ by
      have := Finset.one_lt_card.mpr
        ⟨j, mem_fracSet_of_ne_zero_one (hz j).1 (hz j).2 hnot, i₀, hi₀, hji⟩; omega
    let S := Finset.univ.filter (fun j ↦ z j = 1)
    have hS_sub : S ⊆ Finset.univ.erase i₀ := fun j hj ↦ Finset.mem_erase.mpr
      ⟨fun h ↦ (mem_fracSet_iff.mp hi₀).2.ne (h ▸ (Finset.mem_filter.mp hj).2), Finset.mem_univ j⟩
    have h1 (j) (hj : j ∈ Finset.univ.erase i₀) : z j = if j ∈ S then (1 : ℝ) else 0 := by
      rcases hall j (Finset.mem_erase.mp hj).1 with h | h <;> simp [S, h]
    refine Or.inr ⟨i₀, S, hi₀, hall, rfl, ?_⟩
    rw [← Finset.add_sum_erase Finset.univ z (Finset.mem_univ i₀), Finset.sum_congr rfl h1,
      Finset.sum_ite_mem, Finset.inter_eq_right.mpr hS_sub]; simp

/-- `paperHypersimplex n r` coincides with `Matroid.hypersimplex (Fin n) r`. -/
theorem paperHypersimplex_eq_matroid_hypersimplex (n r : ℕ) :
    paperHypersimplex n r = Matroid.hypersimplex (Fin n) r := by
  rw [paperHypersimplex_def, Matroid.hypersimplex_def]
  refine Subset.antisymm (convexHull_min (fun x ⟨hx, hs⟩ ↦
    ⟨fun i ↦ by rcases hx i with h | h <;> linarith,
     fun i ↦ by rcases hx i with h | h <;> linarith, hs⟩) ?_) ?_
  · intro x ⟨hx0, hx1, hxs⟩ y ⟨hy0, hy1, hys⟩ a b ha hb hab
    have h := convex_box_slice (n := n) (r : ℝ)
      (x := x) ⟨fun i ↦ ⟨hx0 i, hx1 i⟩, hxs⟩ (y := y) ⟨fun i ↦ ⟨hy0 i, hy1 i⟩, hys⟩ ha hb hab
    exact ⟨fun i ↦ (h.1 i).1, fun i ↦ (h.1 i).2, h.2⟩
  · intro y ⟨hy0, hy1, hsum⟩
    refine convexHull_mono ?_ (mem_convexHull_fracSet_card_le_one n r (fracSet y).card y
      (fun i ↦ ⟨hy0 i, hy1 i⟩) hsum le_rfl)
    rintro z ⟨hz_bnd, hz_sum, hz_card⟩
    rcases fracSet_card_le_one_cases hz_bnd hz_card with ⟨_, h01, _⟩ | ⟨i₀, S, hi₀, _, _, hsz⟩
    · exact ⟨h01, hz_sum⟩
    · rw [mem_fracSet_iff] at hi₀
      have : S.card < r := by exact_mod_cast (by linarith [hi₀.1] : (S.card : ℝ) < r)
      have : r < S.card + 1 := by exact_mod_cast (by linarith [hi₀.2] : (r : ℝ) < S.card + 1)
      omega

/-- For `r ≤ n`, `paperHypersimplex n r` equals the base polytope of `Matroid.unif r n`. -/
theorem paperHypersimplex_eq_basePolytope_unif {n r : ℕ} (hr : r ≤ n) :
    paperHypersimplex n r = (Matroid.unif r n).basePolytope :=
  (paperHypersimplex_eq_matroid_hypersimplex n r).trans
    (Matroid.basePolytope_unif_eq_hypersimplex hr).symm

/-- `paperHypersimplex n r` equals the Newton polytope of `MvPolynomial.esymm (Fin n) ℝ r`. -/
theorem paperHypersimplex_eq_newton_esymm (n r : ℕ) :
    paperHypersimplex n r = convexHull ℝ
      ((fun (e : Fin n →₀ ℕ) (i : Fin n) ↦ (e i : ℝ)) ''
        ((MvPolynomial.esymm (Fin n) ℝ r).support : Set (Fin n →₀ ℕ))) := by
  classical
  rw [paperHypersimplex_def]; congr 1; ext x
  simp only [Set.mem_ofPred_eq, Set.mem_image, Finset.mem_coe, MvPolynomial.support_esymm,
    Finset.mem_image, Finset.mem_powersetCard, Finset.subset_univ, true_and]; constructor
  · rintro ⟨hx01, hxsum⟩; let t := Finset.univ.filter (fun i ↦ x i = 1)
    have hxt (i : Fin n) : x i = if i ∈ t then (1 : ℝ) else 0 := by
      by_cases hi : x i = 1 <;> simp [t, hi, (hx01 i).resolve_right]
    refine ⟨∑ j ∈ t, Finsupp.single j 1, ⟨t, Nat.cast_injective
      ((by simp [hxt] : ∑ i : Fin n, x i = (t.card : ℝ)).symm.trans hxsum), rfl⟩,
      funext fun i ↦ by rw [hxt i]; simp [Finsupp.single_apply, eq_comm]⟩
  · rintro ⟨_, ⟨t, hcard, rfl⟩, rfl⟩
    have hv (i : Fin n) : (∑ j ∈ t, Finsupp.single j 1) i = if i ∈ t then 1 else 0 := by
      simp [Finsupp.single_apply, eq_comm]
    exact ⟨fun i ↦ by dsimp only; rw [hv i]; split_ifs <;> simp, by simp [hv, hcard]⟩

/-- Characterization of `oddMedianPolytope k` as `[0, 1]^{2k+1} ∩ {∑ y = (2k+1)/2}`. -/
theorem oddMedianPolytope_eq_box_inter_sum (k : ℕ) :
    oddMedianPolytope k =
      {y : Fin (2 * k + 1) → ℝ | (∀ i, 0 ≤ y i ∧ y i ≤ 1) ∧ ∑ i, y i = (2 * k + 1 : ℝ) / 2} := by
  rw [oddMedianPolytope_def]
  refine Subset.antisymm (convexHull_min ?_ (convex_box_slice _)) ?_
  · rintro y ⟨hy01, hy0, hy1⟩
    refine ⟨fun i ↦ by rcases hy01 i with h | h | h <;> rw [h] <;> norm_num, ?_⟩
    let S0 := Finset.univ.filter (fun j ↦ y j = 0); let S1 := Finset.univ.filter (fun j ↦ y j = 1)
    have hy_d (j) : y j = (2 : ℝ)⁻¹ + (if j ∈ S1 then (2 : ℝ)⁻¹ else 0) -
        if j ∈ S0 then (2 : ℝ)⁻¹ else 0 := by
      rcases hy01 j with h | h | h <;> simp [S0, S1, h]; norm_num
    simp_rw [hy_d, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_mem,
      Finset.univ_inter, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      show S0.card = k from hy0, show S1.card = k from hy1]; push_cast; ring
  · rintro y ⟨hy01, hys⟩
    refine convexHull_mono ?_ (mem_convexHull_fracSet_card_le_one (2 * k + 1)
      ((2 * k + 1 : ℝ) / 2) (fracSet y).card y hy01 hys le_rfl)
    rintro z ⟨hz_bnd, hz_sum, hz_card⟩
    rcases fracSet_card_le_one_cases hz_bnd hz_card with
        ⟨S, _, hsz⟩ | ⟨i₀, S1, hi₀, hall, hS1_def, hsz⟩
    · have : 2 * S.card = 2 * k + 1 := by
        exact_mod_cast (by linarith : (2 * S.card : ℝ) = 2 * k + 1)
      omega
    · rw [mem_fracSet_iff] at hi₀
      have hS1_eq : S1.card = k := by
        have : S1.card < k + 1 := by exact_mod_cast (by linarith [hi₀.1] : (S1.card : ℝ) < k + 1)
        have : k < S1.card + 1 := by exact_mod_cast (by linarith [hi₀.2] : (k : ℝ) < S1.card + 1)
        omega
      have hzi₀ : z i₀ = (2 : ℝ)⁻¹ := by rw [hS1_eq] at hsz; linarith
      refine ⟨fun i ↦ ?_, ?_, hS1_def ▸ hS1_eq⟩
      · by_cases hi : i = i₀
        · exact Or.inr (Or.inl (hi ▸ hzi₀))
        · rcases hall i hi with h0 | h1 <;> [exact Or.inl h0; exact Or.inr (Or.inr h1)]
      · have hpart (j : Fin (2 * k + 1)) : (if z j = 0 then (1 : ℕ) else 0) +
            (if z j = 1 then 1 else 0) + (if j = i₀ then 1 else 0) = 1 := by
          by_cases hj : j = i₀
          · simp [hj, hzi₀]
          · rcases hall j hj with h | h <;> simp [h, hj]
        have hsum1 := Finset.sum_congr rfl fun j (_ : j ∈ Finset.univ) ↦ hpart j
        simp only [Finset.sum_add_distrib, ← Finset.card_filter, Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          smul_eq_mul, mul_one] at hsum1
        rw [← hS1_def, hS1_eq] at hsum1; omega

private noncomputable def circuitHalfShiftMap {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}
    {u : Fin n → E} (hu : IsCircuit u) : E →ᵃ[ℝ] (Fin n → ℝ) where
  toFun x i := ((n : ℝ) * circuitCoord hu x i + 1) / 2
  linear := ((n : ℝ) / 2) • circuitCoord hu
  map_vadd' p v := by ext i; simp [vadd_eq_add]; ring

private lemma circuitHalfShiftMap_props {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}
    {u : Fin n → E} (hu : IsCircuit u) :
    Function.Injective (circuitHalfShiftMap hu) ∧
      Set.range (circuitHalfShiftMap hu) = {y : Fin n → ℝ | ∑ i, y i = (n : ℝ) / 2} ∧
      circuitHalfShiftMap hu '' (convexHull ℝ (Set.range u) ∩ convexHull ℝ (Set.range (-u))) =
        {y : Fin n → ℝ | (∀ i, 0 ≤ y i ∧ y i ≤ 1) ∧ ∑ i, y i = (n : ℝ) / 2} := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (isCircuit_iff.mp hu).1
  have hinj : Function.Injective (circuitHalfShiftMap hu) := fun x₁ x₂ h ↦ by
    have hcoord : circuitCoord hu x₁ = circuitCoord hu x₂ := funext fun i ↦ mul_left_cancel₀
      hn_pos.ne' (by
        have hi := congrFun h i
        simp only [circuitHalfShiftMap, AffineMap.coe_mk] at hi; linarith)
    rw [← sum_circuitCoord_smul hu x₁, ← sum_circuitCoord_smul hu x₂, hcoord]
  have hrange : Set.range (circuitHalfShiftMap hu) =
      {y : Fin n → ℝ | ∑ i, y i = (n : ℝ) / 2} := by
    ext y; simp only [Set.mem_range, Set.mem_ofPred_eq]; constructor
    · rintro ⟨x, rfl⟩
      simp [circuitHalfShiftMap, ← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum,
        sum_circuitCoord hu x]
    · intro hsum; let lam : Fin n → ℝ := fun i ↦ (2 * y i - 1) / (n : ℝ)
      have hlam : ∑ i, lam i = 0 := by
        simp only [lam, ← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
        field_simp [hn_pos.ne']; ring
      refine ⟨∑ i, lam i • u i, funext fun i ↦ ?_⟩
      simp only [circuitHalfShiftMap, AffineMap.coe_mk, circuitCoord_eq_of_sum_zero hu hlam rfl]
      dsimp [lam]; field_simp [hn_pos.ne']; ring
  have hbox (t : ℝ) :
      (0 ≤ ((n : ℝ) * t + 1) / 2 ∧ ((n : ℝ) * t + 1) / 2 ≤ 1) ↔ |t| ≤ (n : ℝ)⁻¹ := by
    rw [abs_le]; constructor <;> intro ⟨h1, h2⟩ <;> constructor <;>
      nlinarith [hn_pos, inv_pos.mpr hn_pos, mul_inv_cancel₀ hn_pos.ne']
  refine ⟨hinj, hrange, ?_⟩; ext y; simp only [Set.mem_image, Set.mem_ofPred_eq]; constructor
  · rintro ⟨x, hx, rfl⟩; refine ⟨fun i ↦ ?_, hrange.subset (Set.mem_range_self x)⟩
    obtain ⟨lam, hlam, hbd, hxeq⟩ := (mem_inter_convexHull_circuit_iff hu x).mp hx
    simpa [circuitHalfShiftMap, circuitCoord_eq_of_sum_zero hu hlam hxeq] using
      (hbox (lam i)).mpr (hbd i)
  · rintro ⟨hy01, hsum⟩
    obtain ⟨x, rfl⟩ := hrange.symm ▸ (Set.mem_ofPred_eq.mp hsum :
      y ∈ {y : Fin n → ℝ | ∑ i, y i = (n : ℝ) / 2})
    exact ⟨x, (mem_inter_convexHull_circuit_iff hu x).mpr
      ⟨circuitCoord hu x, sum_circuitCoord hu x, fun i ↦ (hbox _).mp (hy01 i),
        (sum_circuitCoord_smul hu x).symm⟩, rfl⟩

/-- For any circuit `u : Fin (2 * k) → E`, `Δ ∩ ∇` is affine-isomorphic to
`paperHypersimplex (2 * k) k`. -/
theorem even_inter_affineEquiv_hypersimplex {E : Type*} [AddCommGroup E] [Module ℝ E]
    {k : ℕ} {u : Fin (2 * k) → E} (hu : IsCircuit u) :
    ∃ A : E →ᵃ[ℝ] (Fin (2 * k) → ℝ), Function.Injective A ∧
      Set.range A = {y : Fin (2 * k) → ℝ | ∑ i, y i = (k : ℝ)} ∧
      A '' (convexHull ℝ (Set.range u) ∩ convexHull ℝ (Set.range (-u))) =
        paperHypersimplex (2 * k) k := by
  obtain ⟨hinj, hrange, himg⟩ := circuitHalfShiftMap_props hu
  have hcast : ((2 * k : ℕ) : ℝ) / 2 = (k : ℝ) := by push_cast; ring
  refine ⟨circuitHalfShiftMap hu, hinj, by simpa [hcast] using hrange, ?_⟩
  rw [himg, paperHypersimplex_eq_matroid_hypersimplex, Matroid.hypersimplex_def]
  ext y; simp only [Set.mem_ofPred_eq, hcast]
  exact ⟨fun ⟨h, hs⟩ ↦ ⟨fun i ↦ (h i).1, fun i ↦ (h i).2, hs⟩,
    fun ⟨h1, h2, hs⟩ ↦ ⟨fun i ↦ ⟨h1 i, h2 i⟩, hs⟩⟩

private noncomputable def polarHalfShiftMap {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {n : ℕ} (u : Fin n → E) : E →ᵃ[ℝ] (Fin n → ℝ) where
  toFun y i := (⟪u i, y⟫ + 1) / 2
  linear :=
    { toFun := fun y i ↦ ⟪u i, y⟫ / 2
      map_add' := fun x y ↦ by ext i; simp [inner_add_right, add_div]
      map_smul' := fun c x ↦ by ext i; simp [real_inner_smul_right, mul_div_assoc] }
  map_vadd' p v := by ext i; simp [vadd_eq_add, inner_add_right]; ring

private lemma polarHalfShiftMap_props {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} {u : Fin n → E} (hu : IsCircuit u) :
    Function.Injective (polarHalfShiftMap u) ∧
      Set.range (polarHalfShiftMap u) = {z : Fin n → ℝ | ∑ i, z i = (n : ℝ) / 2} ∧
      polarHalfShiftMap u '' InnerProductSpace.oneSidedPolar (vkfPolytope u) =
        {z : Fin n → ℝ | (∀ i, 0 ≤ z i ∧ z i ≤ 1) ∧ ∑ i, z i = (n : ℝ) / 2} := by
  have : FiniteDimensional ℝ E := FiniteDimensional.of_surjective _ (isCircuit_iff.mp hu).2.1
  have hinj : Function.Injective (polarHalfShiftMap u) := fun y₁ y₂ h ↦ by
    have hdiff : ∀ i : Fin n, ⟪u i, y₁ - y₂⟫ = 0 := fun i ↦ by
      have hi := congrFun h i
      change (⟪u i, y₁⟫ + 1) / 2 = (⟪u i, y₂⟫ + 1) / 2 at hi
      rw [inner_sub_right]; linarith
    obtain ⟨lam, hlam⟩ := (isCircuit_iff.mp hu).2.1 (y₁ - y₂)
    have hnorm : ⟪y₁ - y₂, y₁ - y₂⟫ = 0 := by
      nth_rw 1 [← hlam]; rw [circuitCombination_apply, sum_inner]
      exact Finset.sum_eq_zero fun i _ ↦ by
        rw [real_inner_smul_left, hdiff i, mul_zero]
    exact sub_eq_zero.mp (inner_self_eq_zero.mp hnorm)
  have hrange : Set.range (polarHalfShiftMap u) =
      {z : Fin n → ℝ | ∑ i, z i = (n : ℝ) / 2} := by
    ext z; simp only [Set.mem_range, Set.mem_ofPred_eq]; constructor
    · rintro ⟨y, rfl⟩
      have h0 : ∑ i : Fin n, ⟪u i, y⟫ = 0 := by
        rw [← sum_inner, sum_eq_zero_of_isCircuit hu, inner_zero_left]
      change ∑ i : Fin n, (⟪u i, y⟫ + 1) / 2 = (n : ℝ) / 2
      rw [← Finset.sum_div, Finset.sum_add_distrib, h0, zero_add, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    · intro hsum
      have ha : ∑ i : Fin n, (2 * z i - 1) = 0 := by
        simp [Finset.sum_sub_distrib, ← Finset.mul_sum, hsum]; ring
      obtain ⟨y, hy⟩ := exists_inner_eq_of_sum_zero hu ha
      refine ⟨y, funext fun i ↦ ?_⟩
      change (⟪u i, y⟫ + 1) / 2 = z i
      rw [real_inner_comm, hy i]; ring
  have hmem (y : E) : y ∈ InnerProductSpace.oneSidedPolar (vkfPolytope u) ↔
      ∀ i : Fin n, 0 ≤ polarHalfShiftMap u y i ∧ polarHalfShiftMap u y i ≤ 1 := by
    rw [vkfPolytope_def, InnerProductSpace.oneSidedPolar_convexHull,
      InnerProductSpace.mem_oneSidedPolar]
    constructor
    · intro h i
      have h1 : ⟪u i, y⟫ ≤ 1 := h (u i) (Or.inl ⟨i, rfl⟩)
      have h2 : ⟪-u i, y⟫ ≤ 1 := h (-u i) (Or.inr ⟨i, rfl⟩)
      rw [inner_neg_left] at h2
      change 0 ≤ (⟪u i, y⟫ + 1) / 2 ∧ (⟪u i, y⟫ + 1) / 2 ≤ 1
      constructor <;> linarith
    · rintro h _ (⟨i, rfl⟩ | ⟨i, rfl⟩) <;> obtain ⟨h0, h1⟩ := h i <;>
        change 0 ≤ (⟪u i, y⟫ + 1) / 2 at h0 <;> change (⟪u i, y⟫ + 1) / 2 ≤ 1 at h1
      · linarith
      · rw [Pi.neg_apply, inner_neg_left]; linarith
  refine ⟨hinj, hrange, ?_⟩
  ext z; simp only [Set.mem_image, Set.mem_ofPred_eq]; constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨(hmem y).mp hy, hrange.subset (Set.mem_range_self y)⟩
  · rintro ⟨hz01, hsum⟩
    obtain ⟨y, rfl⟩ := hrange.symm ▸ (Set.mem_ofPred_eq.mp hsum :
      z ∈ {z : Fin n → ℝ | ∑ i, z i = (n : ℝ) / 2})
    exact ⟨y, (hmem y).mpr hz01, rfl⟩

/-- For any circuit `u : Fin (2 * k) → E`, `oneSidedPolar (vkfPolytope u)` is affine-isomorphic to
`paperHypersimplex (2 * k) k`. -/
theorem even_oneSidedPolar_vkfPolytope_affineEquiv_hypersimplex {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {k : ℕ} {u : Fin (2 * k) → E}
    (hu : IsCircuit u) :
    ∃ A : E →ᵃ[ℝ] (Fin (2 * k) → ℝ), Function.Injective A ∧
      Set.range A = {y : Fin (2 * k) → ℝ | ∑ i, y i = (k : ℝ)} ∧
      A '' InnerProductSpace.oneSidedPolar (vkfPolytope u) = paperHypersimplex (2 * k) k := by
  obtain ⟨hinj, hrange, himg⟩ := polarHalfShiftMap_props hu
  have hcast : ((2 * k : ℕ) : ℝ) / 2 = (k : ℝ) := by push_cast; ring
  refine ⟨polarHalfShiftMap u, hinj, by simpa [hcast] using hrange, ?_⟩
  rw [himg, paperHypersimplex_eq_matroid_hypersimplex, Matroid.hypersimplex_def]
  ext y; simp only [Set.mem_ofPred_eq, hcast]
  exact ⟨fun ⟨h, hs⟩ ↦ ⟨fun i ↦ (h i).1, fun i ↦ (h i).2, hs⟩,
    fun ⟨h1, h2, hs⟩ ↦ ⟨fun i ↦ ⟨h1 i, h2 i⟩, hs⟩⟩

/-- For any circuit `u : Fin (2 * k + 1) → E`, `Δ ∩ ∇` is affine-isomorphic to
`oddMedianPolytope k`. -/
theorem odd_inter_affineEquiv_oddMedianPolytope {E : Type*} [AddCommGroup E] [Module ℝ E]
    {k : ℕ} {u : Fin (2 * k + 1) → E} (hu : IsCircuit u) :
    ∃ A : E →ᵃ[ℝ] (Fin (2 * k + 1) → ℝ), Function.Injective A ∧
      Set.range A = {y : Fin (2 * k + 1) → ℝ | ∑ i, y i = (2 * k + 1 : ℝ) / 2} ∧
      A '' (convexHull ℝ (Set.range u) ∩ convexHull ℝ (Set.range (-u))) =
        oddMedianPolytope k := by
  obtain ⟨hinj, hrange, himg⟩ := circuitHalfShiftMap_props hu
  have hcast : ((2 * k + 1 : ℕ) : ℝ) / 2 = (2 * k + 1 : ℝ) / 2 := by push_cast; rfl
  refine ⟨circuitHalfShiftMap hu, hinj, by simpa [hcast] using hrange, ?_⟩
  rw [himg, oddMedianPolytope_eq_box_inter_sum, hcast]

/-- For any circuit `u : Fin (2 * k + 1) → E`, `oneSidedPolar (vkfPolytope u)` is affine-isomorphic
to `oddMedianPolytope k`. -/
theorem odd_oneSidedPolar_vkfPolytope_affineEquiv_oddMedianPolytope {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {k : ℕ} {u : Fin (2 * k + 1) → E}
    (hu : IsCircuit u) :
    ∃ A : E →ᵃ[ℝ] (Fin (2 * k + 1) → ℝ), Function.Injective A ∧
      Set.range A = {y : Fin (2 * k + 1) → ℝ | ∑ i, y i = (2 * k + 1 : ℝ) / 2} ∧
      A '' InnerProductSpace.oneSidedPolar (vkfPolytope u) = oddMedianPolytope k := by
  obtain ⟨hinj, hrange, himg⟩ := polarHalfShiftMap_props hu
  have hcast : ((2 * k + 1 : ℕ) : ℝ) / 2 = (2 * k + 1 : ℝ) / 2 := by push_cast; rfl
  refine ⟨polarHalfShiftMap u, hinj, by simpa [hcast] using hrange, ?_⟩
  rw [himg, oddMedianPolytope_eq_box_inter_sum, hcast]

end Definition12AndTheorem13

end Papers.arxiv_2108_00618
