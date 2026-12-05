module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhao Wang, Yaping Mao, Kinkar Chandra Das,
   Yilun Shang, "Nordhaus-Guddum type results for the Steiner Gutman index of graphs",
   arXiv:2107.05742, https://arxiv.org/abs/2107.05742. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_05742.Defs
public import Papers.arxiv_2107_05742.PolyaSzego

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pólya–Szegő Product Nordhaus–Gaddum Upper Bound and Equality Criterion

Formalization of the upper bound and equality characterization in Theorem 3.2 (``)
of `arXiv:2107.05742` (`main.tex`), under standard Lean axioms
inside `Papers.arxiv_2107_05742`:

1. `steinerGutmanIndex_mul_compl_le_polya_szego`: Pólya–Szegő upper bound on
   $\mathrm{SGut}_k(G) \cdot \mathrm{SGut}_k(\overline{G})$.
2. `steinerGutmanIndex_mul_compl_eq_polya_szego_iff`: equality holds if and only if $G$ is
   $((n - 1) / 2)$-regular with $k = n$ and odd $n$.

## Main declarations

- `steinerGutmanIndex_mul_compl_le_polya_szego`
- `steinerGutmanIndex_mul_compl_eq_polya_szego_iff`

## Source correspondence

Corresponds to `main.tex`, Section 3 Theorem 3.2 (``,
`lines 748–750, 790–809`).

## Formalization Notes

None.
-/

public section

open scoped Finset

namespace Papers.arxiv_2107_05742

open SimpleGraph

section ProductUpperBounds

variable {V : Type*}

private lemma eq_of_prod_eq_of_le_real {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 < f i) (hle : ∀ i ∈ s, f i ≤ g i)
    (heq : ∏ i ∈ s, f i = ∏ i ∈ s, g i) {i : ι} (hi : i ∈ s) : f i = g i := by
  classical
  by_contra hne
  have hp_pos : 0 < ∏ j ∈ s.erase i, f j :=
    Finset.prod_pos fun j hj ↦ hf j (Finset.mem_of_mem_erase hj)
  have hp_le : ∏ j ∈ s.erase i, f j ≤ ∏ j ∈ s.erase i, g j :=
    prod_le_prod_nonneg_real (s.erase i) (fun j hj ↦ (hf j (Finset.mem_of_mem_erase hj)).le)
      fun j hj ↦ hle j (Finset.mem_of_mem_erase hj)
  have h1 : f i * ∏ j ∈ s.erase i, f j < g i * ∏ j ∈ s.erase i, g j :=
    (mul_lt_mul_of_pos_right (lt_of_le_of_ne (hle i hi) hne) hp_pos).trans_le
      (mul_le_mul_of_nonneg_left hp_le ((hf i hi).le.trans (hle i hi)))
  rw [Finset.mul_prod_erase s f hi, Finset.mul_prod_erase s g hi, heq] at h1
  exact lt_irrefl _ h1

private lemma sqrt_add_inv_le_sq_add_inv_sq {t : ℝ} (ht : 0 < t) :
    t + t⁻¹ ≤ t ^ 2 + (t⁻¹) ^ 2 := by
  have hdiff : t ^ 2 + (t⁻¹) ^ 2 - (t + t⁻¹) = (t + t⁻¹ - 2) * (t + t⁻¹ + 1) := by
    field_simp [ht.ne']
    ring
  have hu2 : 0 ≤ t + t⁻¹ - 2 := by
    rw [show t + t⁻¹ - 2 = (t - 1) ^ 2 / t by field_simp [ht.ne']; ring]
    exact div_nonneg (sq_nonneg _) ht.le
  linarith [mul_nonneg hu2 (by positivity : 0 ≤ t + t⁻¹ + 1)]

private lemma deg_mul_compl_quad_le [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) (hGc : Gᶜ.Connected) {k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ Fintype.card V)
    (v : V) :
    0 ≤ (G.degree v : ℝ) * ((Fintype.card V - 1 : ℝ) - (G.degree v : ℝ)) ∧
      (G.degree v : ℝ) * ((Fintype.card V - 1 : ℝ) - (G.degree v : ℝ)) ≤
        ((Fintype.card V - 1 : ℝ) / 2) ^ 2 := by
  have ⟨hn4, _, _, _, _, _⟩ := card_verts_and_degrees_pos hG hGc hk2 hkn
  have hv1 : (G.degree v : ℝ) ≤ (Fintype.card V - 1 : ℝ) := by
    have h' := Nat.cast_le (α := ℝ).mpr (Nat.le_sub_one_of_lt (G.degree_lt_card_verts v))
    rwa [cast_sub_one_nat _ (by omega)] at h'
  exact ⟨mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hv1),
    by linarith [sq_nonneg ((Fintype.card V - 1 : ℝ) - 2 * (G.degree v : ℝ))]⟩

private lemma prod_deg_mul_compl_le_half_pow [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) (hGc : Gᶜ.Connected) {k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ Fintype.card V)
    {S : Finset V} (hScard : S.card = k) :
    ∏ v ∈ S, ((G.degree v : ℝ) * ((Fintype.card V - 1 : ℝ) - (G.degree v : ℝ))) ≤
      (((Fintype.card V - 1 : ℝ) / 2) ^ k) ^ 2 := by
  calc ∏ v ∈ S, ((G.degree v : ℝ) * ((Fintype.card V - 1 : ℝ) - (G.degree v : ℝ)))
      ≤ ∏ _v ∈ S, ((Fintype.card V - 1 : ℝ) / 2) ^ 2 :=
        prod_le_prod_nonneg_real S (fun v _ ↦ (deg_mul_compl_quad_le hG hGc hk2 hkn v).1)
          fun v _ ↦ (deg_mul_compl_quad_le hG hGc hk2 hkn v).2
    _ = (((Fintype.card V - 1 : ℝ) / 2) ^ 2) ^ k := by rw [Finset.prod_const, hScard]
    _ = (((Fintype.card V - 1 : ℝ) / 2) ^ k) ^ 2 := by rw [← pow_mul, mul_comm 2 k, pow_mul]

private lemma polya_szego_prod_sum_le [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel Gᶜ.Adj] (hG : G.Connected) (hGc : Gᶜ.Connected) {k : ℕ}
    (hk2 : 2 ≤ k) (hkn : k ≤ Fintype.card V) :
    (Fintype.card V - 1 : ℝ) ^ 2 *
        ((∑ S ∈ (Finset.univ : Finset V).powersetCard k, ∏ v ∈ S, (G.degree v : ℝ)) *
          (∑ S ∈ (Finset.univ : Finset V).powersetCard k, ∏ v ∈ S, (Gᶜ.degree v : ℝ))) ≤
      (Fintype.card V - 1 : ℝ) ^ (2 * k + 2) / (2 : ℝ) ^ (2 * k + 2) *
        ((Fintype.card V).choose k : ℝ) ^ 2 *
        (((G.maxDegree : ℝ) * (Fintype.card V - G.minDegree - 1 : ℝ) /
            ((G.minDegree : ℝ) * (Fintype.card V - G.maxDegree - 1 : ℝ))) ^ k +
          ((G.minDegree : ℝ) * (Fintype.card V - G.maxDegree - 1 : ℝ) /
            ((G.maxDegree : ℝ) * (Fintype.card V - G.minDegree - 1 : ℝ))) ^ k + 2) := by
  have ⟨hn4, hmin_pos, hmm, hΔ, _, _⟩ := card_verts_and_degrees_pos hG hGc hk2 hkn
  let P := (Finset.univ : Finset V).powersetCard k
  have hPne : P.Nonempty := by
    rw [← Finset.card_pos, Finset.card_powersetCard, Finset.card_univ]
    exact Nat.choose_pos hkn
  let δ : ℝ := (G.minDegree : ℝ)
  let Δ : ℝ := (G.maxDegree : ℝ)
  let δbar : ℝ := (Fintype.card V - G.maxDegree - 1 : ℝ)
  let Δbar : ℝ := (Fintype.card V - G.minDegree - 1 : ℝ)
  have hδpos : 0 < δ := by positivity
  have hΔpos : 0 < Δ := Nat.cast_pos.mpr (by omega)
  have hδbar_eq : δbar = ((Fintype.card V - 1 - G.maxDegree : ℕ) : ℝ) :=
    cast_sub_sub_one (Fintype.card V) G.maxDegree (by omega)
  have hΔbar_eq : Δbar = ((Fintype.card V - 1 - G.minDegree : ℕ) : ℝ) :=
    cast_sub_sub_one (Fintype.card V) G.minDegree (by omega)
  have hδbar_pos : 0 < δbar := by
    rw [hδbar_eq]; exact_mod_cast (by omega : 0 < Fintype.card V - 1 - G.maxDegree)
  have hΔbar_pos : 0 < Δbar := by
    rw [hΔbar_eq]; exact_mod_cast (by omega : 0 < Fintype.card V - 1 - G.minDegree)
  let m₁ : ℝ := Real.sqrt (δ ^ k)
  let M₁ : ℝ := Real.sqrt (Δ ^ k)
  let m₂ : ℝ := Real.sqrt (δbar ^ k)
  let M₂ : ℝ := Real.sqrt (Δbar ^ k)
  have hm₁ : 0 < m₁ := Real.sqrt_pos.mpr (pow_pos hδpos k)
  have hm₂ : 0 < m₂ := Real.sqrt_pos.mpr (pow_pos hδbar_pos k)
  have ha_bnd : ∀ S ∈ P, m₁ ≤ sqrtProdDeg G S ∧ sqrtProdDeg G S ≤ M₁ := fun S hS ↦ by
    have hScard : S.card = k := (Finset.mem_powersetCard.mp hS).2
    rw [sqrtProdDeg_def]
    refine ⟨Real.sqrt_le_sqrt ?_, Real.sqrt_le_sqrt ?_⟩
    · rw [← hScard, ← Finset.prod_const]
      exact prod_le_prod_nonneg_real S (fun _ _ ↦ hδpos.le) fun v _ ↦
        Nat.cast_le.mpr (G.minDegree_le_degree v)
    · rw [← hScard, ← Finset.prod_const]
      exact prod_le_prod_nonneg_real S (fun _ _ ↦ Nat.cast_nonneg _) fun v _ ↦
        Nat.cast_le.mpr (G.degree_le_maxDegree v)
  have hb_bnd : ∀ S ∈ P, m₂ ≤ sqrtProdDeg Gᶜ S ∧ sqrtProdDeg Gᶜ S ≤ M₂ := fun S hS ↦ by
    have hScard : S.card = k := (Finset.mem_powersetCard.mp hS).2
    rw [sqrtProdDeg_def]
    refine ⟨Real.sqrt_le_sqrt ?_, Real.sqrt_le_sqrt ?_⟩
    · rw [← hScard, ← Finset.prod_const, hδbar_eq]
      refine prod_le_prod_nonneg_real S (fun _ _ ↦ Nat.cast_nonneg _) fun v _ ↦ ?_
      rw [G.degree_compl v]
      exact Nat.cast_le.mpr (Nat.sub_le_sub_left (G.degree_le_maxDegree v) _)
    · rw [← hScard, ← Finset.prod_const, hΔbar_eq]
      refine prod_le_prod_nonneg_real S (fun _ _ ↦ Nat.cast_nonneg _) fun v _ ↦ ?_
      rw [G.degree_compl v]
      exact Nat.cast_le.mpr (Nat.sub_le_sub_left (G.minDegree_le_degree v) _)
  have hps := polya_szego_inequality_finset hPne hm₁ hm₂ ha_bnd hb_bnd
  have hC_nonneg : 0 ≤ ∑ S ∈ P, sqrtProdDeg G S * sqrtProdDeg Gᶜ S :=
    Finset.sum_nonneg fun _ _ ↦ mul_nonneg (by rw [sqrtProdDeg_def]; exact Real.sqrt_nonneg _)
      (by rw [sqrtProdDeg_def]; exact Real.sqrt_nonneg _)
  have hC_pos : 0 < ∑ S ∈ P, sqrtProdDeg G S * sqrtProdDeg Gᶜ S := by
    obtain ⟨S₀, hS₀⟩ := hPne
    exact lt_of_lt_of_le
      (mul_pos (lt_of_lt_of_le hm₁ (ha_bnd S₀ hS₀).1) (lt_of_lt_of_le hm₂ (hb_bnd S₀ hS₀).1))
      (Finset.single_le_sum (f := fun S ↦ sqrtProdDeg G S * sqrtProdDeg Gᶜ S)
        (fun _ _ ↦ mul_nonneg (by rw [sqrtProdDeg_def]; exact Real.sqrt_nonneg _)
          (by rw [sqrtProdDeg_def]; exact Real.sqrt_nonneg _)) hS₀)
  have hps_mul := (div_le_iff₀ (pow_pos hC_pos 2)).mp hps
  let r : ℝ := (Δ * Δbar) / (δ * δbar)
  have hr_pos : 0 < r := by positivity
  have hratio : (M₁ * M₂) / (m₁ * m₂) = Real.sqrt (r ^ k) := by
    have h1 : M₁ * M₂ = Real.sqrt ((Δ * Δbar) ^ k) := by
      dsimp [M₁, M₂]
      rw [← Real.sqrt_mul (pow_nonneg hΔpos.le k), mul_pow]
    have h2 : m₁ * m₂ = Real.sqrt ((δ * δbar) ^ k) := by
      dsimp [m₁, m₂]
      rw [← Real.sqrt_mul (pow_nonneg hδpos.le k), mul_pow]
    rw [h1, h2, ← Real.sqrt_div (pow_nonneg (mul_nonneg hΔpos.le hΔbar_pos.le) k), div_pow]
  let t : ℝ := Real.sqrt (r ^ k)
  have ht_pos : 0 < t := Real.sqrt_pos.mpr (pow_pos hr_pos k)
  have hfactor_le :
      (1 / 4 : ℝ) * (Real.sqrt ((M₁ * M₂) / (m₁ * m₂)) + Real.sqrt ((m₁ * m₂) / (M₁ * M₂))) ^ 2 ≤
        (1 / 4 : ℝ) * (r ^ k + (r⁻¹) ^ k + 2) := by
    have hinv : (m₁ * m₂) / (M₁ * M₂) = t⁻¹ := by dsimp [t]; rw [← hratio, inv_div]
    have hsq_t : (Real.sqrt ((M₁ * M₂) / (m₁ * m₂)) + Real.sqrt ((m₁ * m₂) / (M₁ * M₂))) ^ 2 =
        t + t⁻¹ + 2 := by
      rw [hratio, hinv, add_sq, Real.sq_sqrt ht_pos.le, Real.sq_sqrt (inv_nonneg.mpr ht_pos.le),
        mul_assoc, ← Real.sqrt_mul ht_pos.le, mul_inv_cancel₀ ht_pos.ne', Real.sqrt_one, mul_one]
      ring
    have ht_sq : t ^ 2 + (t⁻¹) ^ 2 = r ^ k + (r⁻¹) ^ k := by
      have h1 : t ^ 2 = r ^ k := Real.sq_sqrt (pow_nonneg hr_pos.le k)
      rw [inv_pow, h1, inv_pow]
    rw [hsq_t, ← ht_sq]
    linarith [sqrt_add_inv_le_sq_add_inv_sq ht_pos]
  have hU2 := hps_mul.trans (mul_le_mul_of_nonneg_right hfactor_le (sq_nonneg _))
  have hn1_nn : 0 ≤ (Fintype.card V - 1 : ℝ) := by
    rw [← cast_sub_one_nat _ (by omega)]
    exact Nat.cast_nonneg _
  have hP_card : (#P : ℝ) = ((Fintype.card V).choose k : ℝ) := by
    simp [P, Finset.card_powersetCard, Finset.card_univ]
  have hC_le : ∑ S ∈ P, sqrtProdDeg G S * sqrtProdDeg Gᶜ S ≤
      ((Fintype.card V).choose k : ℝ) * ((Fintype.card V - 1 : ℝ) / 2) ^ k := by
    calc ∑ S ∈ P, sqrtProdDeg G S * sqrtProdDeg Gᶜ S
        ≤ ∑ _S ∈ P, ((Fintype.card V - 1 : ℝ) / 2) ^ k := Finset.sum_le_sum fun S hS ↦ by
          rw [sqrtProdDeg_mul_compl]
          have hsub_prod :
              ∏ v ∈ S, ((G.degree v : ℝ) * ((Fintype.card V - 1 - G.degree v : ℕ) : ℝ)) =
                ∏ v ∈ S, ((G.degree v : ℝ) * ((Fintype.card V - 1 : ℝ) - (G.degree v : ℝ))) :=
            Finset.prod_congr rfl fun v _ ↦ by
              rw [Nat.cast_sub (Nat.le_sub_one_of_lt (G.degree_lt_card_verts v)),
                cast_sub_one_nat _ (by omega)]
          rw [hsub_prod]
          exact (Real.sqrt_le_sqrt (prod_deg_mul_compl_le_half_pow hG hGc hk2 hkn
            (Finset.mem_powersetCard.mp hS).2)).trans_eq
            (Real.sqrt_sq (pow_nonneg (div_nonneg hn1_nn (by norm_num)) k))
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, hP_card]
  have hC_sq_le : (∑ S ∈ P, sqrtProdDeg G S * sqrtProdDeg Gᶜ S) ^ 2 ≤
      ((Fintype.card V).choose k : ℝ) ^ 2 * ((Fintype.card V - 1 : ℝ) / 2) ^ (2 * k) := by
    calc (∑ S ∈ P, sqrtProdDeg G S * sqrtProdDeg Gᶜ S) ^ 2
        ≤ (((Fintype.card V).choose k : ℝ) * ((Fintype.card V - 1 : ℝ) / 2) ^ k) ^ 2 :=
          pow_le_pow_left₀ hC_nonneg hC_le 2
      _ = _ := by rw [mul_pow, ← pow_mul, mul_comm k 2]
  have hU3 := hU2.trans (mul_le_mul_of_nonneg_left hC_sq_le (by positivity))
  have hAB_eq : (∑ S ∈ P, ∏ v ∈ S, (G.degree v : ℝ)) * (∑ S ∈ P, ∏ v ∈ S, (Gᶜ.degree v : ℝ)) =
      (∑ S ∈ P, sqrtProdDeg G S ^ 2) * (∑ S ∈ P, sqrtProdDeg Gᶜ S ^ 2) := by
    simp_rw [sqrtProdDeg_sq]
  have hr_inv : r⁻¹ = (δ * δbar) / (Δ * Δbar) := inv_div _ _
  calc (Fintype.card V - 1 : ℝ) ^ 2 *
          ((∑ S ∈ P, ∏ v ∈ S, (G.degree v : ℝ)) * (∑ S ∈ P, ∏ v ∈ S, (Gᶜ.degree v : ℝ)))
      = (Fintype.card V - 1 : ℝ) ^ 2 *
          ((∑ S ∈ P, sqrtProdDeg G S ^ 2) * (∑ S ∈ P, sqrtProdDeg Gᶜ S ^ 2)) := by rw [hAB_eq]
    _ ≤ (Fintype.card V - 1 : ℝ) ^ 2 * ((1 / 4 : ℝ) * (r ^ k + (r⁻¹) ^ k + 2) *
            (((Fintype.card V).choose k : ℝ) ^ 2 * ((Fintype.card V - 1 : ℝ) / 2) ^ (2 * k))) :=
        mul_le_mul_of_nonneg_left hU3 (sq_nonneg _)
    _ = (Fintype.card V - 1 : ℝ) ^ (2 * k + 2) / (2 : ℝ) ^ (2 * k + 2) *
          ((Fintype.card V).choose k : ℝ) ^ 2 * (r ^ k + (r⁻¹) ^ k + 2) := by
        simp only [div_pow, pow_add]
        norm_num
        ring
    _ = _ := by rw [hr_inv]

/-- Pólya–Szegő product Nordhaus–Gaddum upper bound on
`(steinerGutmanIndex G k : ℝ) * (steinerGutmanIndex Gᶜ k : ℝ)`. -/
theorem steinerGutmanIndex_mul_compl_le_polya_szego [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) (hGc : Gᶜ.Connected) {k : ℕ}
    (hk2 : 2 ≤ k) (hkn : k ≤ Fintype.card V) :
    (steinerGutmanIndex G k : ℝ) * (steinerGutmanIndex Gᶜ k : ℝ) ≤
      (Fintype.card V - 1 : ℝ) ^ (2 * k + 2) / (2 : ℝ) ^ (2 * k + 2) *
        ((Fintype.card V).choose k : ℝ) ^ 2 *
        (((G.maxDegree : ℝ) * (Fintype.card V - G.minDegree - 1 : ℝ) /
            ((G.minDegree : ℝ) * (Fintype.card V - G.maxDegree - 1 : ℝ))) ^ k +
          ((G.minDegree : ℝ) * (Fintype.card V - G.maxDegree - 1 : ℝ) /
            ((G.maxDegree : ℝ) * (Fintype.card V - G.minDegree - 1 : ℝ))) ^ k + 2) := by
  classical
  have ⟨hn4, _, _, _, _, _⟩ := card_verts_and_degrees_pos hG hGc hk2 hkn
  let P := (Finset.univ : Finset V).powersetCard k
  have hsub1 := cast_sub_one_nat (Fintype.card V) (by omega)
  have h1_le : (steinerGutmanIndex G k : ℝ) ≤
      (Fintype.card V - 1 : ℝ) * ∑ S ∈ P, ∏ v ∈ S, (G.degree v : ℝ) := by
    have hc := Nat.cast_le (α := ℝ).mpr
      (steinerGutmanIndex_le_card_verts_sub_one_mul_sum_prod_degree hG k)
    push_cast at hc
    rwa [hsub1] at hc
  have h2_le : (steinerGutmanIndex Gᶜ k : ℝ) ≤
      (Fintype.card V - 1 : ℝ) * ∑ S ∈ P, ∏ v ∈ S, (Gᶜ.degree v : ℝ) := by
    have hc := Nat.cast_le (α := ℝ).mpr
      (steinerGutmanIndex_le_card_verts_sub_one_mul_sum_prod_degree hGc k)
    push_cast at hc
    rwa [hsub1] at hc
  have hU1 : (steinerGutmanIndex G k : ℝ) * (steinerGutmanIndex Gᶜ k : ℝ) ≤
      (Fintype.card V - 1 : ℝ) ^ 2 *
        ((∑ S ∈ P, ∏ v ∈ S, (G.degree v : ℝ)) * (∑ S ∈ P, ∏ v ∈ S, (Gᶜ.degree v : ℝ))) := by
    calc (steinerGutmanIndex G k : ℝ) * (steinerGutmanIndex Gᶜ k : ℝ)
        ≤ ((Fintype.card V - 1 : ℝ) * ∑ S ∈ P, ∏ v ∈ S, (G.degree v : ℝ)) *
            ((Fintype.card V - 1 : ℝ) * ∑ S ∈ P, ∏ v ∈ S, (Gᶜ.degree v : ℝ)) :=
          mul_le_mul h1_le h2_le (Nat.cast_nonneg _)
            (mul_nonneg (by rw [← hsub1]; exact Nat.cast_nonneg _)
              (Finset.sum_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _))
      _ = _ := by ring
  exact hU1.trans (polya_szego_prod_sum_le hG hGc hk2 hkn)

/-- Equality characterization in the Pólya–Szegő product Nordhaus–Gaddum upper bound. -/
theorem steinerGutmanIndex_mul_compl_eq_polya_szego_iff [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) (hGc : Gᶜ.Connected) {k : ℕ}
    (hk2 : 2 ≤ k) (hkn : k ≤ Fintype.card V) :
    (steinerGutmanIndex G k : ℝ) * (steinerGutmanIndex Gᶜ k : ℝ) =
        (Fintype.card V - 1 : ℝ) ^ (2 * k + 2) / (2 : ℝ) ^ (2 * k + 2) *
          ((Fintype.card V).choose k : ℝ) ^ 2 *
          (((G.maxDegree : ℝ) * (Fintype.card V - G.minDegree - 1 : ℝ) /
              ((G.minDegree : ℝ) * (Fintype.card V - G.maxDegree - 1 : ℝ))) ^ k +
            ((G.minDegree : ℝ) * (Fintype.card V - G.maxDegree - 1 : ℝ) /
              ((G.maxDegree : ℝ) * (Fintype.card V - G.minDegree - 1 : ℝ))) ^ k + 2) ↔
      G.IsRegularOfDegree ((Fintype.card V - 1) / 2) ∧
        k = Fintype.card V ∧ Odd (Fintype.card V) := by
  classical
  have ⟨hn4, hmin_pos, hmm, hΔ, hdeg_pos, hcdeg_pos⟩ := card_verts_and_degrees_pos hG hGc hk2 hkn
  let P := (Finset.univ : Finset V).powersetCard k
  have hPne : P.Nonempty := by
    rw [← Finset.card_pos, Finset.card_powersetCard, Finset.card_univ]
    exact Nat.choose_pos hkn
  have hsub1 := cast_sub_one_nat (Fintype.card V) (by omega)
  constructor
  · intro heq
    have hSGc_pos : 0 < steinerGutmanIndex Gᶜ k := by
      have hge := card_sub_one_mul_sum_prod_degree_le_steinerGutmanIndex hGc k
      have hsum : 0 < ∑ S ∈ P, ∏ v ∈ S, Gᶜ.degree v :=
        Finset.sum_pos (fun S _ ↦ Finset.prod_pos fun v _ ↦ by
          convert hcdeg_pos v
          rw [G.degree_compl v]) hPne
      have hk1 : 0 < k - 1 := by omega
      exact lt_of_lt_of_le (mul_pos hk1 hsum) hge
    have hlt_card : ¬ k < Fintype.card V := fun hlt ↦ by
      have hnot : steinerGutmanIndex G k ≠ (Fintype.card V - 1) * ∑ S ∈ P, ∏ v ∈ S, G.degree v := by
        dsimp [P]
        rw [steinerGutmanIndex_eq_card_verts_sub_one_mul_sum_prod_degree_iff hG hk2 hkn]
        exact hlt.ne
      have h1_lt : (steinerGutmanIndex G k : ℝ) <
          (Fintype.card V - 1 : ℝ) * ∑ S ∈ P, ∏ v ∈ S, (G.degree v : ℝ) := by
        have hc := Nat.cast_lt (α := ℝ).mpr (lt_of_le_of_ne
          (steinerGutmanIndex_le_card_verts_sub_one_mul_sum_prod_degree hG k) hnot)
        push_cast at hc
        rwa [hsub1] at hc
      have h2_le_r : (steinerGutmanIndex Gᶜ k : ℝ) ≤
          (Fintype.card V - 1 : ℝ) * ∑ S ∈ P, ∏ v ∈ S, (Gᶜ.degree v : ℝ) := by
        have hc := Nat.cast_le (α := ℝ).mpr
          (steinerGutmanIndex_le_card_verts_sub_one_mul_sum_prod_degree hGc k)
        push_cast at hc
        rwa [hsub1] at hc
      have hpos1 : (0 : ℝ) ≤ (Fintype.card V - 1 : ℝ) * ∑ S ∈ P, ∏ v ∈ S, (G.degree v : ℝ) :=
        mul_nonneg (by rw [← hsub1]; exact Nat.cast_nonneg _)
          (Finset.sum_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _)
      have hmul_lt : (steinerGutmanIndex G k : ℝ) * (steinerGutmanIndex Gᶜ k : ℝ) <
          (Fintype.card V - 1 : ℝ) ^ 2 *
            ((∑ S ∈ P, ∏ v ∈ S, (G.degree v : ℝ)) * (∑ S ∈ P, ∏ v ∈ S, (Gᶜ.degree v : ℝ))) := by
        calc (steinerGutmanIndex G k : ℝ) * (steinerGutmanIndex Gᶜ k : ℝ)
            < ((Fintype.card V - 1 : ℝ) * ∑ S ∈ P, ∏ v ∈ S, (G.degree v : ℝ)) *
                (steinerGutmanIndex Gᶜ k : ℝ) :=
              mul_lt_mul_of_pos_right h1_lt (Nat.cast_pos.mpr hSGc_pos)
          _ ≤ ((Fintype.card V - 1 : ℝ) * ∑ S ∈ P, ∏ v ∈ S, (G.degree v : ℝ)) *
                ((Fintype.card V - 1 : ℝ) * ∑ S ∈ P, ∏ v ∈ S, (Gᶜ.degree v : ℝ)) :=
              mul_le_mul_of_nonneg_left h2_le_r hpos1
          _ = _ := by ring
      linarith [polya_szego_prod_sum_le hG hGc hk2 hkn]
    have hk_eq : k = Fintype.card V := le_antisymm hkn (not_lt.mp hlt_card)
    subst hk_eq
    rw [steinerGutmanIndex_card_of_connected hG, steinerGutmanIndex_card_of_connected hGc] at heq
    let δ : ℝ := (G.minDegree : ℝ)
    let Δ : ℝ := (G.maxDegree : ℝ)
    let δbar : ℝ := (Fintype.card V - G.maxDegree - 1 : ℝ)
    let Δbar : ℝ := (Fintype.card V - G.minDegree - 1 : ℝ)
    have hδpos : 0 < δ := by positivity
    have hΔpos : 0 < Δ := Nat.cast_pos.mpr (by omega)
    have hδbar_pos : 0 < δbar := by
      rw [show δbar = ((Fintype.card V - 1 - G.maxDegree : ℕ) : ℝ) from
        cast_sub_sub_one (Fintype.card V) G.maxDegree (by omega)]
      exact_mod_cast (by omega : 0 < Fintype.card V - 1 - G.maxDegree)
    have hΔbar_pos : 0 < Δbar := by
      rw [show Δbar = ((Fintype.card V - 1 - G.minDegree : ℕ) : ℝ) from
        cast_sub_sub_one (Fintype.card V) G.minDegree (by omega)]
      exact_mod_cast (by omega : 0 < Fintype.card V - 1 - G.minDegree)
    let x : ℝ := (Δ * Δbar) / (δ * δbar)
    have hx_pos : 0 < x := by positivity
    have hprod_le :
        ∏ v : V, ((G.degree v : ℝ) * ((Fintype.card V - 1 : ℝ) - (G.degree v : ℝ))) ≤
          ((Fintype.card V - 1 : ℝ) / 2) ^ (2 * Fintype.card V) := by
      have h := prod_deg_mul_compl_le_half_pow hG hGc hk2 hkn (S := Finset.univ) Finset.card_univ
      rwa [← pow_mul, mul_comm (Fintype.card V) 2] at h
    have h4_le : (4 : ℝ) ≤ x ^ Fintype.card V + (x⁻¹) ^ Fintype.card V + 2 := by
      have hx : 0 < x ^ Fintype.card V := pow_pos hx_pos _
      rw [inv_pow]
      have hsq : 0 ≤ (x ^ Fintype.card V - 1) ^ 2 / x ^ Fintype.card V :=
        div_nonneg (sq_nonneg _) hx.le
      linarith [show x ^ Fintype.card V + (x ^ Fintype.card V)⁻¹ - 2 =
        (x ^ Fintype.card V - 1) ^ 2 / x ^ Fintype.card V by field_simp [hx.ne']; ring]
    have hLHS_eq :
        (((∏ v : V, G.degree v) * (Fintype.card V - 1) : ℕ) : ℝ) *
            (((∏ v : V, Gᶜ.degree v) * (Fintype.card V - 1) : ℕ) : ℝ) =
          (Fintype.card V - 1 : ℝ) ^ 2 *
            ∏ v : V, ((G.degree v : ℝ) * ((Fintype.card V - 1 : ℝ) - (G.degree v : ℝ))) := by
      push_cast
      calc (∏ x : V, (G.degree x : ℝ)) * (Fintype.card V - 1 : ℕ) *
              ((∏ x : V, (Gᶜ.degree x : ℝ)) * (Fintype.card V - 1 : ℕ))
          = (Fintype.card V - 1 : ℝ) ^ 2 *
              ((∏ x : V, (G.degree x : ℝ)) * (∏ x : V, (Gᶜ.degree x : ℝ))) := by rw [hsub1]; ring
        _ = _ := by
            rw [← Finset.prod_mul_distrib]
            exact congrArg _ (Finset.prod_congr rfl fun v _ ↦ by
              rw [G.degree_compl v, Nat.cast_sub (Nat.le_sub_one_of_lt (G.degree_lt_card_verts v)),
                hsub1])
    have hRHS_eq :
        (Fintype.card V - 1 : ℝ) ^ (2 * Fintype.card V + 2) / (2 : ℝ) ^ (2 * Fintype.card V + 2) *
            ((Fintype.card V).choose (Fintype.card V) : ℝ) ^ 2 *
            (x ^ Fintype.card V + (x⁻¹) ^ Fintype.card V + 2) =
          (Fintype.card V - 1 : ℝ) ^ 2 * ((Fintype.card V - 1 : ℝ) / 2) ^ (2 * Fintype.card V) *
            ((1 / 4 : ℝ) * (x ^ Fintype.card V + (x⁻¹) ^ Fintype.card V + 2)) := by
      rw [Nat.choose_self]
      simp only [div_pow, pow_add]
      norm_num
      ring
    rw [show (δ * δbar) / (Δ * Δbar) = x⁻¹ from (inv_div _ _).symm, hLHS_eq, hRHS_eq] at heq
    have h1n : (1 : ℝ) ≤ (Fintype.card V - 1 : ℝ) := by
      rw [← hsub1]; exact_mod_cast (by omega : 1 ≤ Fintype.card V - 1)
    have h_n1_pos : (0 : ℝ) < (Fintype.card V - 1 : ℝ) ^ 2 := by positivity
    have h_half_pos : (0 : ℝ) < ((Fintype.card V - 1 : ℝ) / 2) ^ (2 * Fintype.card V) := by
      positivity
    have h1 : (Fintype.card V - 1 : ℝ) ^ 2 *
          ∏ v : V, ((G.degree v : ℝ) * ((Fintype.card V - 1 : ℝ) - (G.degree v : ℝ))) ≤
        (Fintype.card V - 1 : ℝ) ^ 2 * ((Fintype.card V - 1 : ℝ) / 2) ^ (2 * Fintype.card V) :=
      mul_le_mul_of_nonneg_left hprod_le h_n1_pos.le
    have h2 : (Fintype.card V - 1 : ℝ) ^ 2 * ((Fintype.card V - 1 : ℝ) / 2) ^ (2 * Fintype.card V) ≤
        (Fintype.card V - 1 : ℝ) ^ 2 *
          ∏ v : V, ((G.degree v : ℝ) * ((Fintype.card V - 1 : ℝ) - (G.degree v : ℝ))) :=
      (le_mul_of_one_le_right (mul_nonneg h_n1_pos.le h_half_pos.le)
        (by linarith :
          (1 : ℝ) ≤ (1 / 4 : ℝ) * (x ^ Fintype.card V + (x⁻¹) ^ Fintype.card V + 2))).trans
        heq.symm.le
    have h_mid_eq : ∏ v : V, ((G.degree v : ℝ) * ((Fintype.card V - 1 : ℝ) - (G.degree v : ℝ))) =
        ((Fintype.card V - 1 : ℝ) / 2) ^ (2 * Fintype.card V) :=
      le_antisymm hprod_le (le_of_mul_le_mul_left h2 h_n1_pos)
    have hprod_eq : ∏ v : V, ((G.degree v : ℝ) * ((Fintype.card V - 1 : ℝ) - (G.degree v : ℝ))) =
        ∏ _v : V, ((Fintype.card V - 1 : ℝ) / 2) ^ 2 := by
      rw [h_mid_eq, Finset.prod_const, Finset.card_univ, ← pow_mul, mul_comm 2 (Fintype.card V)]
    have hpos_v : ∀ v ∈ (Finset.univ : Finset V),
        0 < (G.degree v : ℝ) * ((Fintype.card V - 1 : ℝ) - (G.degree v : ℝ)) := fun v _ ↦ by
      have hc :=
        Nat.cast_lt (α := ℝ).mpr (by have := hcdeg_pos v; omega : G.degree v < Fintype.card V - 1)
      rw [hsub1] at hc
      exact mul_pos (Nat.cast_pos.mpr (hdeg_pos v)) (by linarith)
    have h2deg : ∀ v : V, 2 * G.degree v = Fintype.card V - 1 := fun v ↦ by
      have hv := eq_of_prod_eq_of_le_real Finset.univ hpos_v
        (fun w _ ↦ (deg_mul_compl_quad_le hG hGc hk2 hkn w).2) hprod_eq (Finset.mem_univ v)
      have hsq : ((Fintype.card V - 1 : ℝ) - 2 * (G.degree v : ℝ)) ^ 2 = 0 := by linarith
      have hzero : (Fintype.card V - 1 : ℝ) = 2 * (G.degree v : ℝ) := by
        linarith [sq_eq_zero_iff.mp hsq]
      rw [← hsub1] at hzero
      exact (by exact_mod_cast hzero : Fintype.card V - 1 = 2 * G.degree v).symm
    obtain ⟨v₀⟩ := hG.nonempty
    exact ⟨fun v ↦ by have := h2deg v; omega, rfl, ⟨G.degree v₀, by have := h2deg v₀; omega⟩⟩
  · rintro ⟨hreg, rfl, hodd⟩
    obtain ⟨m, hm⟩ := hodd
    have hdeg_half : ∀ v : V, G.degree v = m := fun v ↦ by have := hreg v; omega
    have : Nonempty V := hG.nonempty
    obtain ⟨v₀⟩ := hG.nonempty
    have hmin_eq : G.minDegree = m := le_antisymm
      ((G.minDegree_le_degree v₀).trans_eq (hdeg_half v₀))
      (G.le_minDegree_of_forall_le_degree m fun v ↦ (hdeg_half v).ge)
    have hmax_eq : G.maxDegree = m := le_antisymm
      (G.maxDegree_le_of_forall_degree_le m fun v ↦ (hdeg_half v).le)
      ((hdeg_half v₀).symm.le.trans (G.degree_le_maxDegree v₀))
    have hc_reg : Gᶜ.IsRegularOfDegree ((Fintype.card V - 1) / 2) :=
      fun v ↦ by rw [G.degree_compl v, hreg v]; omega
    rw [steinerGutmanIndex_card_of_isRegularOfDegree hG hreg,
      steinerGutmanIndex_card_of_isRegularOfDegree hGc hc_reg,
      Nat.choose_self, hmin_eq, hmax_eq]
    have hsub_m' : (Fintype.card V - m - 1 : ℝ) = (m : ℝ) := by
      rw [cast_sub_sub_one (Fintype.card V) m (by omega)]
      exact_mod_cast (by omega : Fintype.card V - 1 - m = m)
    have hhalf_cast : (((Fintype.card V - 1) / 2 : ℕ) : ℝ) = (Fintype.card V - 1 : ℝ) / 2 := by
      rw [show (Fintype.card V - 1) / 2 = m by omega]
      have : (Fintype.card V : ℝ) = 2 * (m : ℝ) + 1 := by exact_mod_cast hm
      linarith
    push_cast
    rw [hsub1, hhalf_cast, hsub_m']
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [show ((m : ℝ) * (m : ℝ) / ((m : ℝ) * (m : ℝ))) = 1 by field_simp [hm_ne],
      one_pow, div_pow, pow_add, pow_add]
    norm_num
    ring

end ProductUpperBounds

end Papers.arxiv_2107_05742

end
