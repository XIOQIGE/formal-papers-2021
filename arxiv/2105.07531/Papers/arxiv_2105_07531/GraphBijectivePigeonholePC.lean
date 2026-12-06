module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fedor Part, Neil Thapen, Iddo Tzameret,
   "First-Order Reasoning and Efficient Semi-Algebraic Proofs", arXiv:2105.07531,
   https://arxiv.org/abs/2105.07531, DOI: https://doi.org/10.1016/j.apal.2024.103496. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_07531.GraphPigeonholeDefs

/-!
# Direct Radical-Free $\mathsf{PC}_{\mathcal{R}, d}$ Derivation Helpers for $\mathrm{bPHP}_G(n)$

This module proves the constant-degree radical-free $\mathsf{PC}_{\mathcal{R}}$ derivation
helpers (`graph_bPHP_pcr_diff_const` and `graph_bPHP_pcr_d0_one_mem`) underlying the literal
radical-free $\mathsf{PC}_{\mathcal{R}, d}$ form of Corollary 25
(`BA-SoS-full-version.tex:1618-1623`)
in `GraphBijectivePigeonhole.lean`. All results are proved under standard Lean axioms.

## Main results

* `Papers.arxiv_2105_07531.pcrDerivable_smul`: scalar scaling preserves `PCRDerivable` degree.
* `Papers.arxiv_2105_07531.graph_bPHP_pcr_diff_const`: for `0 < d`, derives
  `C ((G.numPigeons n : R) - (n : R))` from $\langle \mathrm{bPHP}_G(n) \rangle$ in
  $\mathsf{PC}_{\mathcal{R}}$ within degree `max 2 (d + 1)`.
* `Papers.arxiv_2105_07531.graph_bPHP_pcr_d0_one_mem`: when `d = 0` and
  `IsUnit ((G.numPigeons n : R) - (n : R))`, derives `1 ∈ transFormula ...`.
-/

public section

namespace Papers.arxiv_2105_07531

private theorem totalDegree_X_le_one {σ R : Type*} [CommSemiring R] (v : σ) :
    (MvPolynomial.X v : MvPolynomial σ R).totalDegree ≤ 1 :=
  (MvPolynomial.totalDegree_monomial_le _ _).trans (by simp)

theorem pcrDerivable_smul {σ R : Type*} [CommRing R] {S : Set (MvPolynomial σ R)}
    {p : MvPolynomial σ R} {d : ℕ} (c : R) (hp : PCRDerivable S p d) :
    PCRDerivable S (MvPolynomial.C c * p) d := by
  obtain ⟨ls, hls, hmem, hdeg⟩ := hp
  refine ⟨(MvPolynomial.C c * p + MvPolynomial.C (0 : R) * p) :: ls,
    .add c 0 hls hmem hmem, ?_, ?_⟩
  · simp
  · rw [proofDegree_cons]
    refine max_le ?_ hdeg
    rw [map_zero, zero_mul, add_zero]
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    exact proofDegree_le_iff.mp hdeg p hmem

private theorem pcrDerivable_sum {σ R ι : Type*} [CommRing R] {S : Set (MvPolynomial σ R)}
    {s : Finset ι} {f : ι → MvPolynomial σ R} {d : ℕ}
    (hf : ∀ i ∈ s, PCRDerivable S (f i) d) :
    PCRDerivable S (∑ i ∈ s, f i) d := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨[0], .zero .nil, List.mem_cons_self, by simp⟩
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    simpa only [max_self] using pcrDerivable_add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem pcrDerivable_zero {σ R : Type*} [CommRing R] (S : Set (MvPolynomial σ R))
    (d : ℕ) : PCRDerivable S 0 d :=
  ⟨[0], .zero .nil, List.mem_cons_self, by simp⟩

private theorem one_sub_one_sub_pow_factor {σ R : Type*} [CommRing R] (x : MvPolynomial σ R)
    (hx : x.totalDegree ≤ 1) :
    ∀ m : ℕ, ∃ q : MvPolynomial σ R, q.totalDegree ≤ m - 1 ∧ 1 - (1 - x) ^ m = x * q
  | 0 => ⟨0, by simp, by simp⟩
  | m + 1 => by
    obtain ⟨q, hq_deg, hq_eq⟩ := one_sub_one_sub_pow_factor x hx m
    refine ⟨q + (1 - x) ^ m, ?_, ?_⟩
    · refine (MvPolynomial.totalDegree_add _ _).trans
        (max_le (hq_deg.trans (Nat.sub_le m 1)) ?_)
      refine (MvPolynomial.totalDegree_pow _ _).trans ?_
      have h1x : (1 - x).totalDegree ≤ 1 :=
        (MvPolynomial.totalDegree_sub _ _).trans (max_le (by simp) hx)
      calc
        m * (1 - x).totalDegree ≤ m * 1 := Nat.mul_le_mul_left m h1x
        _ = m := mul_one m
    · rw [pow_succ]
      calc
        1 - (1 - x) ^ m * (1 - x)
            = (1 - (1 - x) ^ m) + x * (1 - x) ^ m := by ring
        _ = x * q + x * (1 - x) ^ m := by rw [hq_eq]
        _ = x * (q + (1 - x) ^ m) := by ring

private theorem totalDegree_one_sub_X_pow_le {R : Type*} [CommRing R] (v : ℕ) (k : ℕ) :
    ((1 - MvPolynomial.X v : MvPolynomial ℕ R) ^ k).totalDegree ≤ k := by
  refine (MvPolynomial.totalDegree_pow _ _).trans ?_
  have h1x : (1 - MvPolynomial.X v : MvPolynomial ℕ R).totalDegree ≤ 1 :=
    (MvPolynomial.totalDegree_sub _ _).trans (max_le (by simp) (totalDegree_X_le_one v))
  calc
    k * (1 - MvPolynomial.X v : MvPolynomial ℕ R).totalDegree ≤ k * 1 := Nat.mul_le_mul_left k h1x
    _ = k := mul_one k

private theorem totalDegree_prod_one_sub_X_pow_le {R : Type*} [CommRing R] (v : ℕ → ℕ)
    (a : ℕ → ℕ) (U : Finset ℕ) :
    (∏ u ∈ U, (1 - MvPolynomial.X (v u) : MvPolynomial ℕ R) ^ a u).totalDegree ≤
      ∑ u ∈ U, a u := by
  classical
  induction U using Finset.induction_on with
  | empty => simp
  | @insert u U hu ih =>
    rw [Finset.prod_insert hu, Finset.sum_insert hu]
    exact (MvPolynomial.totalDegree_mul _ _).trans
      (Nat.add_le_add (totalDegree_one_sub_X_pow_le _ _) ih)

private theorem pcrDerivable_annihilate_fiber {R : Type*} [CommRing R]
    {S : Set (MvPolynomial ℕ R)} {v : ℕ → ℕ} {a : ℕ → ℕ} {d : ℕ}
    (T : Finset ℕ) (ha_pos : ∀ j ∈ T, 1 ≤ a j) (ha_sum : ∑ j ∈ T, a j ≤ d)
    (hprod : PCRDerivable S (∏ j ∈ T, (1 - MvPolynomial.X (v j)) ^ a j) d)
    (hpair : ∀ j₁ ∈ T, ∀ j₂ ∈ T, j₁ ≠ j₂ →
      PCRDerivable S (MvPolynomial.X (v j₁) * MvPolynomial.X (v j₂)) 2) :
    ∀ j ∈ T, PCRDerivable S (MvPolynomial.X (v j) * (1 - MvPolynomial.X (v j)) ^ a j)
      (max 2 (d + 1)) := by
  classical
  intro j hjT
  have hstep : ∀ U : Finset ℕ, U ⊆ T.erase j →
      PCRDerivable S (MvPolynomial.X (v j) * (1 - MvPolynomial.X (v j)) ^ a j *
        ∏ u ∈ U, (1 - MvPolynomial.X (v u)) ^ a u) (max 2 (d + 1)) →
      PCRDerivable S (MvPolynomial.X (v j) * (1 - MvPolynomial.X (v j)) ^ a j)
        (max 2 (d + 1)) := by
    intro U
    induction U using Finset.induction_on with
    | empty =>
      intro _ hP
      simpa using hP
    | @insert u U' hu ih =>
      intro hsub hP
      have huT : u ∈ T := Finset.mem_of_mem_erase (hsub (Finset.mem_insert_self u U'))
      have hju : j ≠ u := (Finset.ne_of_mem_erase (hsub (Finset.mem_insert_self u U'))).symm
      obtain ⟨q, hq_deg, hq_eq⟩ :=
        one_sub_one_sub_pow_factor (MvPolynomial.X (v u) : MvPolynomial ℕ R)
          (totalDegree_X_le_one (v u)) (a u)
      have hsub_u : (1 - MvPolynomial.X (v u) : MvPolynomial ℕ R) ^ a u =
          1 - MvPolynomial.X (v u) * q := by
        linear_combination -hq_eq
      let P_U' : MvPolynomial ℕ R :=
        MvPolynomial.X (v j) * (1 - MvPolynomial.X (v j)) ^ a j *
          ∏ x ∈ U', (1 - MvPolynomial.X (v x)) ^ a x
      let rest : MvPolynomial ℕ R :=
        (1 - MvPolynomial.X (v j)) ^ a j * (∏ x ∈ U', (1 - MvPolynomial.X (v x)) ^ a x) * q
      have hdecomp : P_U' =
          (MvPolynomial.X (v j) * (1 - MvPolynomial.X (v j)) ^ a j *
            ∏ x ∈ insert u U', (1 - MvPolynomial.X (v x)) ^ a x) +
          rest * (MvPolynomial.X (v j) * MvPolynomial.X (v u)) := by
        dsimp only [P_U', rest]
        rw [Finset.prod_insert hu, hsub_u]
        ring
      have hU'_sub : U' ⊆ T.erase j :=
        fun x hx ↦ hsub (Finset.mem_insert_of_mem hx)
      have hsum_U' : a j + ∑ x ∈ U', a x + a u ≤ d := by
        have hdisj_ju : insert u U' ⊆ T.erase j := hsub
        have hle1 : ∑ x ∈ insert u U', a x ≤ ∑ x ∈ T.erase j, a x :=
          Finset.sum_le_sum_of_subset hdisj_ju
        rw [Finset.sum_insert hu] at hle1
        have hadd := Finset.add_sum_erase T a hjT
        omega
      have hau_pos : 1 ≤ a u := ha_pos u huT
      have hrest_deg : rest.totalDegree ≤ a j + ∑ x ∈ U', a x + (a u - 1) :=
        (MvPolynomial.totalDegree_mul _ _).trans
          (Nat.add_le_add
            ((MvPolynomial.totalDegree_mul _ _).trans
              (Nat.add_le_add (totalDegree_one_sub_X_pow_le _ _)
                (totalDegree_prod_one_sub_X_pow_le v a U')))
            hq_deg)
      have hpair_deg :
          (MvPolynomial.X (v j) * MvPolynomial.X (v u) : MvPolynomial ℕ R).totalDegree ≤ 2 :=
        (MvPolynomial.totalDegree_mul _ _).trans
          (Nat.add_le_add (totalDegree_X_le_one _) (totalDegree_X_le_one _))
      have hmul_pair :
          PCRDerivable S (rest * (MvPolynomial.X (v j) * MvPolynomial.X (v u)))
            (max 2 (d + 1)) := by
        have h0 := pcrDerivable_mul_left (hpair j hjT u huT hju) rest
        refine ⟨h0.choose, h0.choose_spec.1, h0.choose_spec.2.1,
          h0.choose_spec.2.2.trans (max_le (le_max_left _ _) ?_)⟩
        refine (Nat.add_le_add hrest_deg hpair_deg).trans ?_
        have hle_d1 : a j + ∑ x ∈ U', a x + (a u - 1) + 2 ≤ d + 1 := by omega
        exact hle_d1.trans (le_max_right _ _)
      have hP_U' : PCRDerivable S P_U' (max 2 (d + 1)) := by
        rw [hdecomp]
        simpa [max_self] using pcrDerivable_add hP hmul_pair
      exact ih hU'_sub hP_U'
  have hprod_mul := pcrDerivable_mul_left hprod (MvPolynomial.X (v j))
  have hdeg_le : max d ((MvPolynomial.X (v j) : MvPolynomial ℕ R).totalDegree +
      (∏ x ∈ T, (1 - MvPolynomial.X (v x) : MvPolynomial ℕ R) ^ a x).totalDegree) ≤
      max 2 (d + 1) := by
    refine max_le (le_trans (Nat.le_succ d) (le_max_right _ _)) ?_
    refine (Nat.add_le_add (totalDegree_X_le_one _)
      ((totalDegree_prod_one_sub_X_pow_le v a T).trans ha_sum)).trans ?_
    exact (by omega : 1 + d ≤ d + 1).trans (le_max_right _ _)
  have hP_full : PCRDerivable S (MvPolynomial.X (v j) * (1 - MvPolynomial.X (v j)) ^ a j *
      ∏ x ∈ T.erase j, (1 - MvPolynomial.X (v x)) ^ a x) (max 2 (d + 1)) := by
    have heq : (MvPolynomial.X (v j) : MvPolynomial ℕ R) * (1 - MvPolynomial.X (v j)) ^ a j *
        ∏ x ∈ T.erase j, (1 - MvPolynomial.X (v x) : MvPolynomial ℕ R) ^ a x =
        MvPolynomial.X (v j) * ∏ x ∈ T, (1 - MvPolynomial.X (v x) : MvPolynomial ℕ R) ^ a x := by
      rw [mul_assoc,
        Finset.mul_prod_erase T (fun x ↦ (1 - MvPolynomial.X (v x) : MvPolynomial ℕ R) ^ a x) hjT]
    rw [heq]
    obtain ⟨ls, hls, hm, hd_ls⟩ := hprod_mul
    exact ⟨ls, hls, hm, hd_ls.trans hdeg_le⟩
  exact hstep (T.erase j) Finset.Subset.rfl hP_full

private theorem pcrDerivable_prod_sub_linear {R : Type*} [CommRing R]
    {S : Set (MvPolynomial ℕ R)} {v : ℕ → ℕ} {a : ℕ → ℕ} (U : Finset ℕ)
    (hpair : ∀ j₁ ∈ U, ∀ j₂ ∈ U, j₁ ≠ j₂ →
      PCRDerivable S (MvPolynomial.X (v j₁) * MvPolynomial.X (v j₂)) 2) :
    PCRDerivable S ((∏ u ∈ U, (1 - MvPolynomial.X (v u)) ^ a u) -
      (1 - ∑ u ∈ U, (1 - (1 - MvPolynomial.X (v u)) ^ a u))) (max 2 (∑ u ∈ U, a u)) := by
  classical
  induction U using Finset.induction_on with
  | empty =>
    simpa using pcrDerivable_zero S 2
  | @insert j U' hj ih =>
    have hpair' : ∀ j₁ ∈ U', ∀ j₂ ∈ U', j₁ ≠ j₂ →
        PCRDerivable S (MvPolynomial.X (v j₁) * MvPolynomial.X (v j₂)) 2 :=
      fun j₁ hj₁ j₂ hj₂ hne ↦ hpair j₁ (Finset.mem_insert_of_mem hj₁) j₂
        (Finset.mem_insert_of_mem hj₂) hne
    have ih' := ih hpair'
    let g : ℕ → MvPolynomial ℕ R := fun u ↦ 1 - (1 - MvPolynomial.X (v u)) ^ a u
    let remU' : MvPolynomial ℕ R :=
      (∏ u ∈ U', (1 - MvPolynomial.X (v u)) ^ a u) - (1 - ∑ u ∈ U', g u)
    have hrem_eq :
        ((∏ u ∈ insert j U', (1 - MvPolynomial.X (v u)) ^ a u) -
          (1 - ∑ u ∈ insert j U', g u)) =
        (1 - MvPolynomial.X (v j)) ^ a j * remU' + ∑ u ∈ U', g j * g u := by
      rw [Finset.prod_insert hj, Finset.sum_insert hj]
      have hg_sub : (1 - MvPolynomial.X (v j) : MvPolynomial ℕ R) ^ a j = 1 - g j := by
        dsimp only [g]; ring
      dsimp only [remU']
      rw [← Finset.mul_sum, hg_sub]
      ring
    have hdeg_le : max 2 (∑ u ∈ U', a u) ≤ max 2 (∑ u ∈ insert j U', a u) := by
      rw [Finset.sum_insert hj]
      exact max_le (le_max_left _ _) (le_trans (Nat.le_add_left _ _) (le_max_right _ _))
    have hrem_deg : remU'.totalDegree ≤ ∑ u ∈ U', a u := by
      refine (MvPolynomial.totalDegree_sub _ _).trans
        (max_le (totalDegree_prod_one_sub_X_pow_le v a U') ?_)
      refine (MvPolynomial.totalDegree_sub _ _).trans (max_le (by simp) ?_)
      refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun u hu ↦ ?_)
      exact (MvPolynomial.totalDegree_sub _ _).trans
        (max_le (by simp)
          ((totalDegree_one_sub_X_pow_le _ _).trans
            (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hu)))
    have hpart1 : PCRDerivable S ((1 - MvPolynomial.X (v j)) ^ a j * remU')
        (max 2 (∑ u ∈ insert j U', a u)) := by
      obtain ⟨ls, hls, hm, hd⟩ := pcrDerivable_mul_left ih' ((1 - MvPolynomial.X (v j)) ^ a j)
      refine ⟨ls, hls, hm, hd.trans (max_le hdeg_le ?_)⟩
      rw [Finset.sum_insert hj]
      exact le_trans (Nat.add_le_add (totalDegree_one_sub_X_pow_le _ _) hrem_deg)
        (le_max_right _ _)
    have hpart2 : PCRDerivable S (∑ u ∈ U', g j * g u) (max 2 (∑ u ∈ insert j U', a u)) := by
      refine pcrDerivable_sum fun u hu ↦ ?_
      by_cases haj : a j = 0
      · have hgj0 : g j = 0 := by simp [g, haj]
        rw [hgj0, zero_mul]
        exact pcrDerivable_zero S _
      · by_cases hau : a u = 0
        · have hgu0 : g u = 0 := by simp [g, hau]
          rw [hgu0, mul_zero]
          exact pcrDerivable_zero S _
        · have hne : j ≠ u := fun heq ↦ hj (heq ▸ hu)
          obtain ⟨qj, hqj_deg, hqj_eq⟩ :=
            one_sub_one_sub_pow_factor (MvPolynomial.X (v j) : MvPolynomial ℕ R)
              (totalDegree_X_le_one (v j)) (a j)
          obtain ⟨qu, hqu_deg, hqu_eq⟩ :=
            one_sub_one_sub_pow_factor (MvPolynomial.X (v u) : MvPolynomial ℕ R)
              (totalDegree_X_le_one (v u)) (a u)
          have hmul_eq :
              g j * g u = (qj * qu) * (MvPolynomial.X (v j) * MvPolynomial.X (v u)) := by
            dsimp only [g]
            rw [hqj_eq, hqu_eq]
            ring
          rw [hmul_eq]
          obtain ⟨ls, hls, hm, hd⟩ :=
            pcrDerivable_mul_left (hpair j (Finset.mem_insert_self j U') u
              (Finset.mem_insert_of_mem hu) hne) (qj * qu)
          refine ⟨ls, hls, hm, hd.trans (max_le (le_max_left _ _) ?_)⟩
          have hdeg_q : (qj * qu).totalDegree ≤ (a j - 1) + (a u - 1) :=
            (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add hqj_deg hqu_deg)
          have hdeg_x : (MvPolynomial.X (v j) * MvPolynomial.X (v u) :
              MvPolynomial ℕ R).totalDegree ≤ 2 :=
            (MvPolynomial.totalDegree_mul _ _).trans
              (Nat.add_le_add (totalDegree_X_le_one _) (totalDegree_X_le_one _))
          have hsum_le : a j + a u ≤ ∑ x ∈ insert j U', a x := by
            rw [Finset.sum_insert hj]
            exact Nat.add_le_add_left (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hu) (a j)
          have h1 : (qj * qu).totalDegree +
              (MvPolynomial.X (v j) * MvPolynomial.X (v u) : MvPolynomial ℕ R).totalDegree ≤
              a j + a u := by
            have := Nat.add_le_add hdeg_q hdeg_x
            omega
          exact h1.trans (hsum_le.trans (le_max_right _ _))
    rw [hrem_eq]
    simpa [max_self] using pcrDerivable_add hpart1 hpart2

private theorem pcrDerivable_uniform_sum {R : Type*} [CommRing R]
    {S : Set (MvPolynomial ℕ R)} {v : ℕ → ℕ} {a : ℕ → ℕ} {d : ℕ}
    (T : Finset ℕ) (ha_pos : ∀ j ∈ T, 1 ≤ a j) (ha_sum : ∑ j ∈ T, a j ≤ d)
    (hprod : PCRDerivable S (∏ j ∈ T, (1 - MvPolynomial.X (v j)) ^ a j) d)
    (hpair : ∀ j₁ ∈ T, ∀ j₂ ∈ T, j₁ ≠ j₂ →
      PCRDerivable S (MvPolynomial.X (v j₁) * MvPolynomial.X (v j₂)) 2) :
    PCRDerivable S (1 - ∑ j ∈ T, (1 - (1 - MvPolynomial.X (v j)) ^ d)) (max 2 (d + 1)) := by
  have hann := pcrDerivable_annihilate_fiber T ha_pos ha_sum hprod hpair
  have hlin := pcrDerivable_prod_sub_linear (a := a) T hpair
  have hdeg_le : max 2 (∑ u ∈ T, a u) ≤ max 2 (d + 1) :=
    max_le (le_max_left _ _) (le_trans (ha_sum.trans (Nat.le_succ d)) (le_max_right _ _))
  have hlin' : PCRDerivable S ((∏ j ∈ T, (1 - MvPolynomial.X (v j)) ^ a j) -
      (1 - ∑ j ∈ T, (1 - (1 - MvPolynomial.X (v j)) ^ a j))) (max 2 (d + 1)) :=
    ⟨hlin.choose, hlin.choose_spec.1, hlin.choose_spec.2.1, hlin.choose_spec.2.2.trans hdeg_le⟩
  have hprod' : PCRDerivable S (∏ j ∈ T, (1 - MvPolynomial.X (v j)) ^ a j) (max 2 (d + 1)) :=
    ⟨hprod.choose, hprod.choose_spec.1, hprod.choose_spec.2.1,
      hprod.choose_spec.2.2.trans (le_trans (Nat.le_succ d) (le_max_right _ _))⟩
  have hsum_a : PCRDerivable S
      (1 - ∑ j ∈ T, (1 - (1 - MvPolynomial.X (v j) : MvPolynomial ℕ R) ^ a j))
      (max 2 (d + 1)) := by
    have heq : (1 - ∑ j ∈ T, (1 - (1 - MvPolynomial.X (v j) : MvPolynomial ℕ R) ^ a j)) =
        (∏ j ∈ T, (1 - MvPolynomial.X (v j)) ^ a j) -
          ((∏ j ∈ T, (1 - MvPolynomial.X (v j)) ^ a j) -
            (1 - ∑ j ∈ T, (1 - (1 - MvPolynomial.X (v j) : MvPolynomial ℕ R) ^ a j))) := by
      ring
    rw [heq]
    simpa [max_self] using pcrDerivable_sub hprod' hlin'
  have hdiff_sum : PCRDerivable S
      (∑ j ∈ T, ((1 - (1 - MvPolynomial.X (v j) : MvPolynomial ℕ R) ^ a j) -
        (1 - (1 - MvPolynomial.X (v j)) ^ d))) (max 2 (d + 1)) := by
    refine pcrDerivable_sum fun j hjT ↦ ?_
    have haj_le : a j ≤ d :=
      (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hjT).trans ha_sum
    by_cases heq_d : a j = d
    · rw [heq_d, sub_self]; exact pcrDerivable_zero S _
    · have hk_pos : 1 ≤ d - a j := by omega
      obtain ⟨q, hq_deg, hq_eq⟩ :=
        one_sub_one_sub_pow_factor (MvPolynomial.X (v j) : MvPolynomial ℕ R)
          (totalDegree_X_le_one (v j)) (d - a j)
      have hfactor : (1 - (1 - MvPolynomial.X (v j) : MvPolynomial ℕ R) ^ a j) -
          (1 - (1 - MvPolynomial.X (v j) : MvPolynomial ℕ R) ^ d) =
          (-q) * (MvPolynomial.X (v j) * (1 - MvPolynomial.X (v j)) ^ a j) := by
        have hpow : (1 - MvPolynomial.X (v j) : MvPolynomial ℕ R) ^ d =
            (1 - MvPolynomial.X (v j)) ^ a j * (1 - MvPolynomial.X (v j)) ^ (d - a j) := by
          rw [← pow_add, Nat.add_sub_of_le haj_le]
        have hid : (1 - (1 - MvPolynomial.X (v j) : MvPolynomial ℕ R) ^ a j) -
            (1 - (1 - MvPolynomial.X (v j) : MvPolynomial ℕ R) ^ d) =
            -(1 - MvPolynomial.X (v j)) ^ a j *
              (1 - (1 - MvPolynomial.X (v j)) ^ (d - a j)) := by
          rw [hpow]; ring
        rw [hid, hq_eq]
        ring
      rw [hfactor]
      obtain ⟨ls, hls, hm, hd⟩ := pcrDerivable_mul_left (hann j hjT) (-q)
      refine ⟨ls, hls, hm, hd.trans (max_le le_rfl ?_)⟩
      have hx_deg : (MvPolynomial.X (v j) * (1 - MvPolynomial.X (v j)) ^ a j :
          MvPolynomial ℕ R).totalDegree ≤ 1 + a j :=
        (MvPolynomial.totalDegree_mul _ _).trans
          (Nat.add_le_add (totalDegree_X_le_one _) (totalDegree_one_sub_X_pow_le _ _))
      have hneg_deg : (-q).totalDegree ≤ d - a j - 1 := by
        simpa [MvPolynomial.totalDegree_neg] using hq_deg
      have htot : (-q).totalDegree +
          (MvPolynomial.X (v j) * (1 - MvPolynomial.X (v j)) ^ a j :
            MvPolynomial ℕ R).totalDegree ≤ d + 1 := by
        have := Nat.add_le_add hneg_deg hx_deg
        omega
      exact htot.trans (le_max_right _ _)
  have hfinal_eq : (1 - ∑ j ∈ T, (1 - (1 - MvPolynomial.X (v j) : MvPolynomial ℕ R) ^ d)) =
      (1 - ∑ j ∈ T, (1 - (1 - MvPolynomial.X (v j) : MvPolynomial ℕ R) ^ a j)) +
        ∑ j ∈ T, ((1 - (1 - MvPolynomial.X (v j) : MvPolynomial ℕ R) ^ a j) -
          (1 - (1 - MvPolynomial.X (v j)) ^ d)) := by
    have hsplit : ∑ j ∈ T, ((1 - (1 - MvPolynomial.X (v j) : MvPolynomial ℕ R) ^ a j) -
        (1 - (1 - MvPolynomial.X (v j)) ^ d)) =
        (∑ j ∈ T, (1 - (1 - MvPolynomial.X (v j) : MvPolynomial ℕ R) ^ a j)) -
          (∑ j ∈ T, (1 - (1 - MvPolynomial.X (v j) : MvPolynomial ℕ R) ^ d)) := by
      rw [← Finset.sum_sub_distrib]
    rw [hsplit]
    ring
  rw [hfinal_eq]
  simpa [max_self] using pcrDerivable_add hsum_a hdiff_sum

private theorem mem_transFormula_conjList {R : Type*} [CommRing R] (α : Assignment R)
    (L : List (Formula R)) (hnp : ∀ φ ∈ L, ¬ φ.isPureIndex = true) :
    ∀ φ ∈ L, transFormula α φ ⊆ transFormula α (conjList R L) := by
  induction L with
  | nil => intro φ hφ; simp at hφ
  | cons φ fs ih =>
    intro ψ hψ
    have hnp_conj : ¬ (Formula.and φ (conjList R fs)).isPureIndex = true := by
      simp [Formula.isPureIndex_and, hnp φ List.mem_cons_self]
    rw [conjList_cons, transFormula_and_of_not_isPureIndex α hnp_conj]
    rcases List.mem_cons.mp hψ with rfl | hψ'
    · exact Set.subset_union_left
    · exact Set.Subset.trans (ih (fun χ hχ ↦ hnp χ (List.mem_cons_of_mem _ hχ)) ψ hψ')
        Set.subset_union_right

private theorem mem_transFormula_forallInd_lt {R : Type*} [CommRing R] (α : Assignment R)
    (body : Formula R) (hnp : ¬ (Formula.forallInd 0 body).isPureIndex = true)
    (i : ℕ) {i' : ℕ} (hi' : i' ∉ body.freeIndVars) :
    transFormula (α.updateInd i' i) (body.openInd 0 (.fvar i')) ⊆
      transFormula α (.forallInd 0 body) := by
  rw [transFormula_forallInd α 0 hi' hnp]
  exact Set.subset_iUnion (fun n ↦ transFormula (α.updateInd i' n) (body.openInd 0 (.fvar i'))) i

private theorem bPHPGraphItem3_eq_forallInd (R : Type*) [Zero R] [One R] {d : ℕ}
    (G : BoundedBipartiteGraphFamily d) (s_n : IndTerm) :
    bPHPGraphItem3 R G s_n =
      .forallInd 0 ((Formula.ltInd (.bvar 0) s_n).imp
        (disjList R ((List.finRange d).map fun k ↦
          (Formula.eqRing (graphEdgeTerm R G s_n (pigeonNbrTerm G k s_n (.bvar 0)) (.bvar 0))
            (.one R)).and
          (.eqRing (.oracle (pairIndTerm (pigeonNbrTerm G k s_n (.bvar 0)) (.bvar 0)))
            (.one R))))) := rfl

private theorem bPHPGraph_eq (R : Type*) [Zero R] [One R] {d : ℕ}
    (G : BoundedBipartiteGraphFamily d) (s_n : IndTerm) :
    bPHPGraph R G s_n =
      (((bPHPGraphItem1 R G s_n).and (bPHPGraphItem2 R G s_n)).and
        (bPHPGraphItem3 R G s_n)).and (bPHPGraphItem4 R G s_n) := rfl

private theorem formula_falsum_eq (R : Type*) :
    Formula.falsum R = (Formula.verum R).not := rfl

private theorem not_isPureIndex_bPHPGraphItem1 {R : Type*} [Zero R] [One R] {d : ℕ} (hd : 0 < d)
    (G : BoundedBipartiteGraphFamily d) (s_n : IndTerm) :
    ¬ (bPHPGraphItem1 R G s_n).isPureIndex = true := by
  have h0 : (⟨0, hd⟩ : Fin d) ∈ List.finRange d := List.mem_finRange _
  simp only [bPHPGraphItem1_eq_forallInd, Formula.isPureIndex_forallInd, Formula.imp_eq_not_or,
    Formula.isPureIndex_or, Formula.isPureIndex_not, Bool.and_eq_true]
  intro ⟨_, hdisj⟩
  have haux : ∀ L : List (Formula R), (disjList R L).isPureIndex = true →
      ∀ φ ∈ L, φ.isPureIndex = true := fun L hL φ hφ ↦ by
    induction L with
    | nil => simp at hφ
    | cons a l ihl =>
      rw [disjList_cons, Formula.isPureIndex_or, Bool.and_eq_true] at hL
      rcases List.mem_cons.mp hφ with rfl | hφ'
      · exact hL.1
      · exact ihl hL.2 hφ'
  have h0_pure := haux _ hdisj _ (List.mem_map.mpr ⟨⟨0, hd⟩, h0, rfl⟩)
  simp [Formula.isPureIndex_and, Formula.isPureIndex_eqRing, RingTerm.isPureIndex_oracle] at h0_pure

private theorem not_isPureIndex_bPHPGraphItem2 {R : Type*} [Zero R] {d : ℕ} (hd : 0 < d)
    (G : BoundedBipartiteGraphFamily d) (s_n : IndTerm) :
    ¬ (bPHPGraphItem2 R G s_n).isPureIndex = true := by
  have h0 : (⟨0, hd⟩ : Fin d) ∈ List.finRange d := List.mem_finRange _
  simp only [bPHPGraphItem2_eq_forallInd, Formula.isPureIndex_forallInd, Formula.imp_eq_not_or,
    Formula.isPureIndex_or, Formula.isPureIndex_not, Bool.and_eq_true]
  intro ⟨_, hconj⟩
  have haux : ∀ L : List (Formula R), (conjList R L).isPureIndex = true →
      ∀ φ ∈ L, φ.isPureIndex = true := fun L hL φ hφ ↦ by
    induction L with
    | nil => simp at hφ
    | cons a l ihl =>
      rw [conjList_cons, Formula.isPureIndex_and, Bool.and_eq_true] at hL
      rcases List.mem_cons.mp hφ with rfl | hφ'
      · exact hL.1
      · exact ihl hL.2 hφ'
  have h0_pure := haux _ hconj _
    (List.mem_flatMap.mpr ⟨⟨0, hd⟩, h0, List.mem_map.mpr ⟨⟨0, hd⟩, h0, rfl⟩⟩)
  simp [Formula.isPureIndex_or, Formula.isPureIndex_eqRing, RingTerm.isPureIndex_oracle] at h0_pure

private theorem not_isPureIndex_bPHPGraphItem3 {R : Type*} [Zero R] [One R] {d : ℕ} (hd : 0 < d)
    (G : BoundedBipartiteGraphFamily d) (s_n : IndTerm) :
    ¬ (bPHPGraphItem3 R G s_n).isPureIndex = true := by
  have h0 : (⟨0, hd⟩ : Fin d) ∈ List.finRange d := List.mem_finRange _
  rw [bPHPGraphItem3_eq_forallInd]
  simp only [Formula.isPureIndex_forallInd, Formula.imp_eq_not_or,
    Formula.isPureIndex_or, Formula.isPureIndex_not, Bool.and_eq_true]
  intro ⟨_, hdisj⟩
  have haux : ∀ L : List (Formula R), (disjList R L).isPureIndex = true →
      ∀ φ ∈ L, φ.isPureIndex = true := fun L hL φ hφ ↦ by
    induction L with
    | nil => simp at hφ
    | cons a l ihl =>
      rw [disjList_cons, Formula.isPureIndex_or, Bool.and_eq_true] at hL
      rcases List.mem_cons.mp hφ with rfl | hφ'
      · exact hL.1
      · exact ihl hL.2 hφ'
  have h0_pure := haux _ hdisj _ (List.mem_map.mpr ⟨⟨0, hd⟩, h0, rfl⟩)
  simp [Formula.isPureIndex_and, Formula.isPureIndex_eqRing, RingTerm.isPureIndex_oracle] at h0_pure

private theorem not_isPureIndex_bPHPGraphItem4 {R : Type*} [Zero R] {d : ℕ} (hd : 0 < d)
    (G : BoundedBipartiteGraphFamily d) (s_n : IndTerm) :
    ¬ (bPHPGraphItem4 R G s_n).isPureIndex = true := by
  have h0 : (⟨0, hd⟩ : Fin d) ∈ List.finRange d := List.mem_finRange _
  simp only [bPHPGraphItem4_eq_forallInd, Formula.isPureIndex_forallInd, Formula.imp_eq_not_or,
    Formula.isPureIndex_or, Formula.isPureIndex_not, Bool.and_eq_true]
  intro ⟨_, hconj⟩
  have haux : ∀ L : List (Formula R), (conjList R L).isPureIndex = true →
      ∀ φ ∈ L, φ.isPureIndex = true := fun L hL φ hφ ↦ by
    induction L with
    | nil => simp at hφ
    | cons a l ihl =>
      rw [conjList_cons, Formula.isPureIndex_and, Bool.and_eq_true] at hL
      rcases List.mem_cons.mp hφ with rfl | hφ'
      · exact hL.1
      · exact ihl hL.2 hφ'
  have h0_pure := haux _ hconj _
    (List.mem_flatMap.mpr ⟨⟨0, hd⟩, h0, List.mem_map.mpr ⟨⟨0, hd⟩, h0, rfl⟩⟩)
  simp [Formula.isPureIndex_or, Formula.isPureIndex_eqRing, RingTerm.isPureIndex_oracle] at h0_pure

theorem graph_bPHP_pcr_diff_const {R : Type*} [CommRing R] {d : ℕ}
    (G : BoundedBipartiteGraphFamily d) (α : Assignment R) (n : ℕ) (hd : 0 < d) :
    PCRDerivable (transFormula (α.updateInd 0 n) (bPHPGraph R G (.fvar 0)))
      (MvPolynomial.C ((G.numPigeons n : R) - (n : R))) (max 2 (d + 1)) := by
  classical
  let α' := α.updateInd 0 n
  let S := transFormula α' (bPHPGraph R G (.fvar 0))
  by_cases h10 : (1 : R) = 0
  · have hs : Subsingleton R := subsingleton_of_zero_eq_one h10.symm
    have h0_eq : (MvPolynomial.C ((G.numPigeons n : R) - (n : R)) : MvPolynomial ℕ R) = 0 := by
      rw [@Subsingleton.elim R hs ((G.numPigeons n : R) - (n : R)) 0, map_zero]
    rw [h0_eq]
    exact ⟨[0], .zero .nil, List.mem_cons_self, by simp⟩
  · have hnp1 := not_isPureIndex_bPHPGraphItem1 (R := R) hd G (.fvar 0)
    have hnp2 := not_isPureIndex_bPHPGraphItem2 (R := R) hd G (.fvar 0)
    have hnp3 := not_isPureIndex_bPHPGraphItem3 (R := R) hd G (.fvar 0)
    have hnp4 := not_isPureIndex_bPHPGraphItem4 (R := R) hd G (.fvar 0)
    have hnp12 : ¬ ((bPHPGraphItem1 R G (.fvar 0)).and
        (bPHPGraphItem2 R G (.fvar 0))).isPureIndex = true := by
      simp [Formula.isPureIndex_and, hnp1]
    have hnp123 : ¬ (((bPHPGraphItem1 R G (.fvar 0)).and
        (bPHPGraphItem2 R G (.fvar 0))).and
        (bPHPGraphItem3 R G (.fvar 0))).isPureIndex = true := by
      simp [Formula.isPureIndex_and, hnp12]
    have hnp1234 : ¬ (bPHPGraph R G (.fvar 0)).isPureIndex = true := by
      rw [bPHPGraph_eq]
      simp [Formula.isPureIndex_and, hnp123]
    have hS1 : transFormula α' (bPHPGraphItem1 R G (.fvar 0)) ⊆ S := by
      dsimp only [S]
      rw [bPHPGraph_eq, transFormula_and_of_not_isPureIndex α' hnp1234,
        transFormula_and_of_not_isPureIndex α' hnp123,
        transFormula_and_of_not_isPureIndex α' hnp12]
      exact Set.Subset.trans Set.subset_union_left
        (Set.Subset.trans Set.subset_union_left Set.subset_union_left)
    have hS2 : transFormula α' (bPHPGraphItem2 R G (.fvar 0)) ⊆ S := by
      dsimp only [S]
      rw [bPHPGraph_eq, transFormula_and_of_not_isPureIndex α' hnp1234,
        transFormula_and_of_not_isPureIndex α' hnp123,
        transFormula_and_of_not_isPureIndex α' hnp12]
      exact Set.Subset.trans Set.subset_union_right
        (Set.Subset.trans Set.subset_union_left Set.subset_union_left)
    have hS3 : transFormula α' (bPHPGraphItem3 R G (.fvar 0)) ⊆ S := by
      dsimp only [S]
      rw [bPHPGraph_eq, transFormula_and_of_not_isPureIndex α' hnp1234,
        transFormula_and_of_not_isPureIndex α' hnp123]
      exact Set.Subset.trans Set.subset_union_right Set.subset_union_left
    have hS4 : transFormula α' (bPHPGraphItem4 R G (.fvar 0)) ⊆ S := by
      dsimp only [S]
      rw [bPHPGraph_eq, transFormula_and_of_not_isPureIndex α' hnp1234]
      exact Set.subset_union_right
    let m := G.numPigeons n
    have hpigeon_row : ∀ i ∈ Finset.range m,
        PCRDerivable S (1 - ∑ j ∈ Finset.range n,
          if G.adj n i j then (1 - (1 - MvPolynomial.X (Nat.pair i j)) ^ d) else 0)
          (max 2 (d + 1)) := by
      intro i hi_mem
      have hi : i < m := Finset.mem_range.mp hi_mem
      let body1 : Formula R := (Formula.ltInd (.bvar 0) (mIndTerm G (.fvar 0))).imp
        (disjList R ((List.finRange d).map fun k ↦
          (Formula.eqRing (graphEdgeTerm R G (.fvar 0) (.bvar 0)
            (holeNbrTerm G k (.fvar 0) (.bvar 0))) (.one R)).and
          (.eqRing (.oracle (pairIndTerm (.bvar 0) (holeNbrTerm G k (.fvar 0) (.bvar 0))))
            (.one R))))
      have h0_body1 : 0 ∈ body1.freeIndVars := by
        simp only [body1, Formula.imp_eq_not_or, Formula.freeIndVars_or, Formula.freeIndVars_not,
          freeIndVars_ltInd, mIndTerm_eq_app, IndTerm.freeIndVars_bvar, IndTerm.freeIndVars_app,
          IndTerm.freeIndVars_fvar, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ,
          Finset.mem_singleton, true_and]
        exact Or.inl (Or.inr ⟨0, trivial⟩)
      let i₁ := body1.freshIndVar
      have hi₁_not : i₁ ∉ body1.freeIndVars := body1.freshIndVar_notMem
      have hi₁_ne0 : i₁ ≠ 0 := fun heq ↦ hi₁_not (heq ▸ h0_body1)
      let β₁ := α'.updateInd i₁ i
      have hβ₁_0 : β₁.ind 0 = n := by
        dsimp only [β₁, α']
        rw [Assignment.updateInd_ind_of_ne _ _ hi₁_ne0.symm, Assignment.updateInd_ind_self]
      have hβ₁_i₁ : β₁.ind i₁ = i := Assignment.updateInd_ind_self α' i₁ i
      have hopen1 : body1.openInd 0 (.fvar i₁) =
          (Formula.ltInd (.fvar i₁) (mIndTerm G (.fvar 0))).imp
            (disjList R ((List.finRange d).map fun k ↦
              (Formula.eqRing (graphEdgeTerm R G (.fvar 0) (.fvar i₁)
                (holeNbrTerm G k (.fvar 0) (.fvar i₁))) (.one R)).and
              (.eqRing (.oracle (pairIndTerm (.fvar i₁)
                (holeNbrTerm G k (.fvar 0) (.fvar i₁)))) (.one R)))) := by
        dsimp only [body1]
        rw [Formula.imp_eq_not_or, Formula.openInd_or, Formula.openInd_not,
          openInd_ltInd_at 0 (mIndTerm_isLCAt G (s_n := .fvar 0) trivial),
          openInd_disjList, List.map_map]
        simp only [Function.comp_def, Formula.openInd_and, Formula.openInd_eqRing,
          openInd_graphEdge_left G (s_n := .fvar 0) trivial,
          openInd_holeNbrTerm G _ (s_n := .fvar 0) trivial,
          RingTerm.openInd_oracle, openInd_pair_left,
          RingTerm.openInd_of_isLCAt (RingTerm.one_isLC R) le_rfl (.fvar i₁)]
        rfl
      have hlt_pure : (Formula.ltInd (R := R) (.fvar i₁) (mIndTerm G (.fvar 0))).isPureIndex =
          true := by
        simp [Formula.ltInd_eq_eqInd, Formula.isPureIndex_eqInd]
      have hlt_sat : SatisfiesStd (fun _ ↦ 0) β₁
          (Formula.ltInd (R := R) (.fvar i₁) (mIndTerm G (.fvar 0))) := by
        simp [Formula.ltInd_eq_eqInd, IndTerm.ltChar_eq_binApp, IndTerm.binApp_eq_app,
          IndTerm.one_eq_const, IndTerm.const_eq_app, mIndTerm_eq_app,
          satisfiesStd_eq_satisfiesAlg, satisfiesAlg_eq_at_nil, satisfiesAlgAt_eqInd,
          evalIndTermAt_fvar, evalIndTermAt_app, hβ₁_0, hβ₁_i₁, m, hi]
      let disj1 := disjList R ((List.finRange d).map fun k ↦
        (Formula.eqRing (graphEdgeTerm R G (.fvar 0) (.fvar i₁)
          (holeNbrTerm G k (.fvar 0) (.fvar i₁))) (.one R)).and
        (.eqRing (.oracle (pairIndTerm (.fvar i₁)
          (holeNbrTerm G k (.fvar 0) (.fvar i₁)))) (.one R)))
      have hdisj1_sub : transFormula β₁ disj1 ⊆ S := by
        intro q hq
        apply hS1
        apply mem_transFormula_forallInd_lt α' body1 hnp1 i hi₁_not
        rw [hopen1, Formula.imp_eq_not_or, transFormula_or, transFormula_of_isPureIndex_unsat β₁
          (by simp [Formula.isPureIndex_not, hlt_pure])
          (by simpa [satisfiesStd_eq_satisfiesAlg, satisfiesAlg_eq_at_nil, satisfiesAlgAt_not]
            using hlt_sat)]
        exact ⟨1, rfl, q, hq, (one_mul q).symm⟩
      have hmem_k : ∀ k : Fin d,
          (if G.adj n i (G.holeNbr k n i) then
            MvPolynomial.X (Nat.pair i (G.holeNbr k n i)) - 1 else 1) ∈
            transFormula β₁
              ((Formula.eqRing (graphEdgeTerm R G (.fvar 0) (.fvar i₁)
                (holeNbrTerm G k (.fvar 0) (.fvar i₁))) (.one R)).and
              (.eqRing (.oracle (pairIndTerm (.fvar i₁)
                (holeNbrTerm G k (.fvar 0) (.fvar i₁)))) (.one R))) := by
        intro k
        have hnp_k : ¬ ((Formula.eqRing (graphEdgeTerm R G (.fvar 0) (.fvar i₁)
            (holeNbrTerm G k (.fvar 0) (.fvar i₁))) (.one R)).and
            (.eqRing (.oracle (pairIndTerm (.fvar i₁)
              (holeNbrTerm G k (.fvar 0) (.fvar i₁)))) (.one R))).isPureIndex = true := by
          simp [Formula.isPureIndex_and, Formula.isPureIndex_eqRing, RingTerm.isPureIndex_oracle]
        rw [transFormula_and_of_not_isPureIndex β₁ hnp_k]
        by_cases hadj : G.adj n i (G.holeNbr k n i) = true
        · simp only [hadj, ↓reduceIte]
          right
          have hnp_r : ¬ (Formula.eqRing (.oracle (pairIndTerm (.fvar i₁)
              (holeNbrTerm G k (.fvar 0) (.fvar i₁)))) (.one R)).isPureIndex = true := by
            simp [Formula.isPureIndex_eqRing, RingTerm.isPureIndex_oracle]
          rw [transFormula_eqRing_of_not_isPureIndex β₁ hnp_r, Set.mem_singleton_iff]
          simp [transRingTerm_eq_evalAlgRing, evalAlgRing_eq_at_nil, evalAlgRingAt_oracle,
            Assignment.toMvPoly_eq_mk, RingTerm.one_eq_const, RingTerm.const_eq_app,
            evalAlgRingAt_app, pairIndTerm_eq_binApp, holeNbrTerm_eq_binApp,
            IndTerm.binApp_eq_app, evalIndTermAt_fvar, evalIndTermAt_app, hβ₁_0, hβ₁_i₁]
        · simp only [hadj, Bool.false_eq_true, ↓reduceIte]
          left
          have hpure_e : (Formula.eqRing (graphEdgeTerm R G (.fvar 0) (.fvar i₁)
              (holeNbrTerm G k (.fvar 0) (.fvar i₁))) (.one R)).isPureIndex = true := by
            simp [Formula.isPureIndex_eqRing, graphEdgeTerm_eq_app, RingTerm.isPureIndex_app,
              RingTerm.one_eq_const, RingTerm.const_eq_app]
          have hunsat_e : ¬ SatisfiesStd (fun _ ↦ 0) β₁
              (Formula.eqRing (graphEdgeTerm R G (.fvar 0) (.fvar i₁)
                (holeNbrTerm G k (.fvar 0) (.fvar i₁))) (.one R)) := by
            simp [satisfiesStd_eq_satisfiesAlg, satisfiesAlg_eq_at_nil, satisfiesAlgAt_eqRing,
              graphEdgeTerm_eq_app, evalAlgRingAt_app, RingTerm.one_eq_const,
              RingTerm.const_eq_app, holeNbrTerm_eq_binApp, IndTerm.binApp_eq_app,
              evalIndTermAt_fvar, evalIndTermAt_app, hβ₁_0, hβ₁_i₁, hadj, Ne.symm h10]
          rw [transFormula_of_isPureIndex_unsat β₁ hpure_e hunsat_e, Set.mem_singleton_iff]
      have hprod_fin :
          (∏ k : Fin d, if G.adj n i (G.holeNbr k n i) then
            MvPolynomial.X (Nat.pair i (G.holeNbr k n i)) - 1 else 1) ∈ S := by
        apply hdisj1_sub
        let fTerm : Fin d → Formula R := fun k ↦
          (Formula.eqRing (graphEdgeTerm R G (.fvar 0) (.fvar i₁)
            (holeNbrTerm G k (.fvar 0) (.fvar i₁))) (.one R)).and
          (.eqRing (.oracle (pairIndTerm (.fvar i₁)
            (holeNbrTerm G k (.fvar 0) (.fvar i₁)))) (.one R))
        have hlist : ∀ l : List (Fin d),
            (l.map fun k ↦ if G.adj n i (G.holeNbr k n i) then
              MvPolynomial.X (Nat.pair i (G.holeNbr k n i)) - 1 else 1).prod ∈
              transFormula β₁ (disjList R (l.map fTerm)) := by
          intro l
          induction l with
          | nil =>
            rw [List.map_nil, disjList_nil, formula_falsum_eq, Formula.verum_eq_eqInd]
            rw [transFormula_of_isPureIndex_unsat]
            · simp
            · simp [Formula.isPureIndex_not, Formula.isPureIndex_eqInd]
            · simp [satisfiesStd_eq_satisfiesAlg, satisfiesAlg_eq_at_nil, satisfiesAlgAt_not,
                satisfiesAlgAt_eqInd]
          | cons k l' ihl =>
            rw [List.map_cons, disjList_cons, transFormula_or, List.map_cons, List.prod_cons]
            exact ⟨_, hmem_k k, _, ihl, rfl⟩
        rw [Fin.prod_univ_def]
        exact hlist (List.finRange d)
      let K_i : Finset (Fin d) :=
        Finset.univ.filter fun k ↦ G.adj n i (G.holeNbr k n i) = true
      let H_i : Finset ℕ := K_i.image fun k ↦ G.holeNbr k n i
      let a_i : ℕ → ℕ := fun j ↦ (K_i.filter fun k ↦ G.holeNbr k n i = j).card
      have hprod_K :
          (∏ k ∈ K_i, (1 - MvPolynomial.X (Nat.pair i (G.holeNbr k n i)) : MvPolynomial ℕ R)) =
          MvPolynomial.C ((-1 : R) ^ K_i.card) *
            ∏ k : Fin d, if G.adj n i (G.holeNbr k n i) then
              MvPolynomial.X (Nat.pair i (G.holeNbr k n i)) - 1 else 1 := by
        rw [← Finset.prod_filter (p := fun k : Fin d ↦ G.adj n i (G.holeNbr k n i) = true)]
        change (∏ k ∈ K_i, (1 - MvPolynomial.X (Nat.pair i (G.holeNbr k n i)))) =
          MvPolynomial.C ((-1 : R) ^ K_i.card) *
            ∏ k ∈ K_i, (MvPolynomial.X (Nat.pair i (G.holeNbr k n i)) - 1)
        rw [map_pow, ← Finset.prod_const (s := K_i) (MvPolynomial.C (-1 : R)),
          ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun k _ ↦ ?_
        rw [map_neg, map_one]
        ring
      have hprod_der :
          PCRDerivable S (∏ j ∈ H_i, (1 - MvPolynomial.X (Nat.pair i j)) ^ a_i j) d := by
        have hfib : (∏ k ∈ K_i, (1 - MvPolynomial.X (Nat.pair i (G.holeNbr k n i)) :
              MvPolynomial ℕ R)) =
            ∏ j ∈ H_i, (1 - MvPolynomial.X (Nat.pair i j)) ^ a_i j := by
          rw [← Finset.prod_fiberwise_of_maps_to (s := K_i) (t := H_i)
            (g := fun k ↦ G.holeNbr k n i) (fun k hk ↦ Finset.mem_image_of_mem _ hk)]
          refine Finset.prod_congr rfl fun j _ ↦ ?_
          rw [Finset.prod_congr rfl (fun k hk ↦ by rw [(Finset.mem_filter.mp hk).2]),
            Finset.prod_const]
        rw [← hfib, hprod_K]
        refine pcrDerivable_smul _ ⟨[ _ ], .ax .nil hprod_fin, List.mem_cons_self, ?_⟩
        simp only [proofDegree_cons, proofDegree_nil, Nat.max_zero]
        have h1 : ∀ k : Fin d,
            (if G.adj n i (G.holeNbr k n i) then
              (MvPolynomial.X (Nat.pair i (G.holeNbr k n i)) - 1 : MvPolynomial ℕ R)
              else 1).totalDegree ≤ 1 := fun k ↦ by
          split_ifs
          · exact (MvPolynomial.totalDegree_sub _ _).trans
              (max_le (totalDegree_X_le_one _) (by simp))
          · simp
        exact (MvPolynomial.totalDegree_finsetProd _ _).trans
          ((Finset.sum_le_card_nsmul Finset.univ _ 1 fun k _ ↦ h1 k).trans (by simp))
      have ha_pos : ∀ j ∈ H_i, 1 ≤ a_i j := fun j hj ↦ by
        obtain ⟨k, hk, hkj⟩ := Finset.mem_image.mp hj
        exact Finset.card_pos.mpr ⟨k, Finset.mem_filter.mpr ⟨hk, hkj⟩⟩
      have ha_sum : ∑ j ∈ H_i, a_i j ≤ d := by
        have hcard := Finset.card_eq_sum_card_fiberwise (s := K_i) (t := H_i)
          (f := fun k ↦ G.holeNbr k n i) (fun k hk ↦ Finset.mem_image_of_mem _ hk)
        rw [← hcard]
        exact (Finset.card_filter_le _ _).trans (by simp)
      let body2 : Formula R := (Formula.ltInd (.bvar 0) (mIndTerm G (.fvar 0))).imp
        (conjList R ((List.finRange d).flatMap fun k ↦ (List.finRange d).map fun k' ↦
          ((Formula.eqInd (holeNbrTerm G k (.fvar 0) (.bvar 0))
            (holeNbrTerm G k' (.fvar 0) (.bvar 0))).or
            (.eqRing (.oracle (pairIndTerm (.bvar 0) (holeNbrTerm G k (.fvar 0) (.bvar 0))))
              (.zero R))).or
          (.eqRing (.oracle (pairIndTerm (.bvar 0) (holeNbrTerm G k' (.fvar 0) (.bvar 0))))
            (.zero R))))
      have h0_body2 : 0 ∈ body2.freeIndVars := by
        simp only [body2, Formula.imp_eq_not_or, Formula.freeIndVars_or, Formula.freeIndVars_not,
          freeIndVars_ltInd, mIndTerm_eq_app, IndTerm.freeIndVars_bvar, IndTerm.freeIndVars_app,
          IndTerm.freeIndVars_fvar, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ,
          Finset.mem_singleton, true_and]
        exact Or.inl (Or.inr ⟨0, trivial⟩)
      let i₂ := body2.freshIndVar
      have hi₂_not : i₂ ∉ body2.freeIndVars := body2.freshIndVar_notMem
      have hi₂_ne0 : i₂ ≠ 0 := fun heq ↦ hi₂_not (heq ▸ h0_body2)
      let β₂ := α'.updateInd i₂ i
      have hβ₂_0 : β₂.ind 0 = n := by
        dsimp only [β₂, α']
        rw [Assignment.updateInd_ind_of_ne _ _ hi₂_ne0.symm, Assignment.updateInd_ind_self]
      have hβ₂_i₂ : β₂.ind i₂ = i := Assignment.updateInd_ind_self α' i₂ i
      have hopen2 : body2.openInd 0 (.fvar i₂) =
          (Formula.ltInd (.fvar i₂) (mIndTerm G (.fvar 0))).imp
            (conjList R ((List.finRange d).flatMap fun k ↦ (List.finRange d).map fun k' ↦
              ((Formula.eqInd (holeNbrTerm G k (.fvar 0) (.fvar i₂))
                (holeNbrTerm G k' (.fvar 0) (.fvar i₂))).or
                (.eqRing (.oracle (pairIndTerm (.fvar i₂)
                  (holeNbrTerm G k (.fvar 0) (.fvar i₂)))) (.zero R))).or
              (.eqRing (.oracle (pairIndTerm (.fvar i₂)
                (holeNbrTerm G k' (.fvar 0) (.fvar i₂)))) (.zero R)))) := by
        dsimp only [body2]
        rw [Formula.imp_eq_not_or, Formula.openInd_or, Formula.openInd_not,
          openInd_ltInd_at 0 (mIndTerm_isLCAt G (s_n := .fvar 0) trivial),
          openInd_conjList, List.map_flatMap]
        simp only [Function.comp_def, List.map_map, Formula.openInd_or, Formula.openInd_eqInd,
          Formula.openInd_eqRing, openInd_holeNbrTerm G _ (s_n := .fvar 0) trivial,
          RingTerm.openInd_oracle, openInd_pair_left,
          RingTerm.openInd_of_isLCAt (RingTerm.zero_isLC R) le_rfl (.fvar i₂)]
        rfl
      have hlt2_sat : SatisfiesStd (fun _ ↦ 0) β₂
          (Formula.ltInd (R := R) (.fvar i₂) (mIndTerm G (.fvar 0))) := by
        simp [Formula.ltInd_eq_eqInd, IndTerm.ltChar_eq_binApp, IndTerm.binApp_eq_app,
          IndTerm.one_eq_const, IndTerm.const_eq_app, mIndTerm_eq_app,
          satisfiesStd_eq_satisfiesAlg, satisfiesAlg_eq_at_nil, satisfiesAlgAt_eqInd,
          evalIndTermAt_fvar, evalIndTermAt_app, hβ₂_0, hβ₂_i₂, m, hi]
      have hpair_H : ∀ j₁ ∈ H_i, ∀ j₂ ∈ H_i, j₁ ≠ j₂ →
          PCRDerivable S (MvPolynomial.X (Nat.pair i j₁) * MvPolynomial.X (Nat.pair i j₂)) 2 := by
        intro j₁ hj₁ j₂ hj₂ hne
        obtain ⟨k₁, _, rfl⟩ := Finset.mem_image.mp hj₁
        obtain ⟨k₂, _, rfl⟩ := Finset.mem_image.mp hj₂
        let L2 := (List.finRange d).flatMap fun k ↦ (List.finRange d).map fun k' ↦
          ((Formula.eqInd (holeNbrTerm G k (.fvar 0) (.fvar i₂))
            (holeNbrTerm G k' (.fvar 0) (.fvar i₂))).or
            (.eqRing (.oracle (pairIndTerm (.fvar i₂)
              (holeNbrTerm G k (.fvar 0) (.fvar i₂)))) (.zero R))).or
          (.eqRing (.oracle (pairIndTerm (.fvar i₂)
            (holeNbrTerm G k' (.fvar 0) (.fvar i₂)))) (.zero R))
        have hnp_L2 : ∀ φ ∈ L2, ¬ φ.isPureIndex = true := fun φ hφ ↦ by
          obtain ⟨k, _, hφ'⟩ := List.mem_flatMap.mp hφ
          obtain ⟨k', _, rfl⟩ := List.mem_map.mp hφ'
          simp [Formula.isPureIndex_or, Formula.isPureIndex_eqRing, RingTerm.isPureIndex_oracle]
        let ψ12 : Formula R :=
          ((Formula.eqInd (holeNbrTerm G k₁ (.fvar 0) (.fvar i₂))
            (holeNbrTerm G k₂ (.fvar 0) (.fvar i₂))).or
            (.eqRing (.oracle (pairIndTerm (.fvar i₂)
              (holeNbrTerm G k₁ (.fvar 0) (.fvar i₂)))) (.zero R))).or
          (.eqRing (.oracle (pairIndTerm (.fvar i₂)
            (holeNbrTerm G k₂ (.fvar 0) (.fvar i₂)))) (.zero R))
        have hψ12_mem : ψ12 ∈ L2 := List.mem_flatMap.mpr
          ⟨k₁, List.mem_finRange k₁, List.mem_map.mpr ⟨k₂, List.mem_finRange k₂, rfl⟩⟩
        have hmem_S : MvPolynomial.X (Nat.pair i (G.holeNbr k₁ n i)) *
            MvPolynomial.X (Nat.pair i (G.holeNbr k₂ n i)) ∈ S := by
          apply hS2
          apply mem_transFormula_forallInd_lt α' body2 hnp2 i hi₂_not
          rw [hopen2, Formula.imp_eq_not_or, transFormula_or, transFormula_of_isPureIndex_unsat β₂
            (by simp [Formula.isPureIndex_not, Formula.ltInd_eq_eqInd, Formula.isPureIndex_eqInd])
            (by simpa [satisfiesStd_eq_satisfiesAlg, satisfiesAlg_eq_at_nil, satisfiesAlgAt_not]
              using hlt2_sat)]
          refine ⟨1, rfl, _, mem_transFormula_conjList β₂ L2 hnp_L2 ψ12 hψ12_mem ?_,
            (one_mul _).symm⟩
          dsimp only [ψ12]
          rw [transFormula_or, transFormula_or]
          have heq_unsat : transFormula β₂ (.eqInd (holeNbrTerm G k₁ (.fvar 0) (.fvar i₂))
              (holeNbrTerm G k₂ (.fvar 0) (.fvar i₂))) = {1} := by
            rw [transFormula_of_isPureIndex_unsat β₂ (by simp [Formula.isPureIndex_eqInd])]
            simp [satisfiesStd_eq_satisfiesAlg, satisfiesAlg_eq_at_nil, satisfiesAlgAt_eqInd,
              holeNbrTerm_eq_binApp, IndTerm.binApp_eq_app, evalIndTermAt_fvar,
              evalIndTermAt_app, hβ₂_0, hβ₂_i₂, hne]
          have hx1 : MvPolynomial.X (Nat.pair i (G.holeNbr k₁ n i)) ∈ transFormula β₂
              (.eqRing (.oracle (pairIndTerm (.fvar i₂)
                (holeNbrTerm G k₁ (.fvar 0) (.fvar i₂)))) (.zero R)) := by
            rw [transFormula_eqRing_of_not_isPureIndex β₂
              (by simp [Formula.isPureIndex_eqRing, RingTerm.isPureIndex_oracle]),
              Set.mem_singleton_iff]
            simp [transRingTerm_eq_evalAlgRing, evalAlgRing_eq_at_nil, evalAlgRingAt_oracle,
              Assignment.toMvPoly_eq_mk, RingTerm.zero_eq_const, RingTerm.const_eq_app,
              evalAlgRingAt_app, pairIndTerm_eq_binApp, holeNbrTerm_eq_binApp,
              IndTerm.binApp_eq_app, evalIndTermAt_fvar, evalIndTermAt_app, hβ₂_0, hβ₂_i₂]
          have hx2 : MvPolynomial.X (Nat.pair i (G.holeNbr k₂ n i)) ∈ transFormula β₂
              (.eqRing (.oracle (pairIndTerm (.fvar i₂)
                (holeNbrTerm G k₂ (.fvar 0) (.fvar i₂)))) (.zero R)) := by
            rw [transFormula_eqRing_of_not_isPureIndex β₂
              (by simp [Formula.isPureIndex_eqRing, RingTerm.isPureIndex_oracle]),
              Set.mem_singleton_iff]
            simp [transRingTerm_eq_evalAlgRing, evalAlgRing_eq_at_nil, evalAlgRingAt_oracle,
              Assignment.toMvPoly_eq_mk, RingTerm.zero_eq_const, RingTerm.const_eq_app,
              evalAlgRingAt_app, pairIndTerm_eq_binApp, holeNbrTerm_eq_binApp,
              IndTerm.binApp_eq_app, evalIndTermAt_fvar, evalIndTermAt_app, hβ₂_0, hβ₂_i₂]
          rw [heq_unsat]
          exact ⟨1 * MvPolynomial.X (Nat.pair i (G.holeNbr k₁ n i)),
            ⟨1, rfl, _, hx1, rfl⟩, _, hx2, by ring⟩
        refine ⟨[MvPolynomial.X (Nat.pair i (G.holeNbr k₁ n i)) *
            MvPolynomial.X (Nat.pair i (G.holeNbr k₂ n i))],
          .ax .nil hmem_S, List.mem_cons_self, ?_⟩
        simp only [proofDegree_cons, proofDegree_nil, Nat.max_zero]
        exact (MvPolynomial.totalDegree_mul _ _).trans
          (Nat.add_le_add (totalDegree_X_le_one _) (totalDegree_X_le_one _))
      have hunif := pcrDerivable_uniform_sum (v := fun j ↦ Nat.pair i j) H_i ha_pos ha_sum
        hprod_der hpair_H
      have hH_eq : H_i = (Finset.range n).filter fun j ↦ G.adj n i j = true := by
        ext j
        simp only [H_i, K_i, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_range]
        constructor
        · rintro ⟨k, hadj, rfl⟩
          exact ⟨(G.adj_bounds n i (G.holeNbr k n i) hadj).2, hadj⟩
        · rintro ⟨_, hadj⟩
          obtain ⟨k, hk⟩ := G.mem_holeNbr_of_adj n i j hadj
          exact ⟨k, hk ▸ hadj, hk⟩
      rw [hH_eq, Finset.sum_filter] at hunif
      exact hunif
    have hhole_row : ∀ j ∈ Finset.range n,
        PCRDerivable S (1 - ∑ i ∈ Finset.range m,
          if G.adj n i j then (1 - (1 - MvPolynomial.X (Nat.pair i j)) ^ d) else 0)
          (max 2 (d + 1)) := by
      intro j hj_mem
      have hj : j < n := Finset.mem_range.mp hj_mem
      let body3 : Formula R := (Formula.ltInd (.bvar 0) (.fvar 0)).imp
        (disjList R ((List.finRange d).map fun k ↦
          (Formula.eqRing (graphEdgeTerm R G (.fvar 0)
            (pigeonNbrTerm G k (.fvar 0) (.bvar 0)) (.bvar 0)) (.one R)).and
          (.eqRing (.oracle (pairIndTerm (pigeonNbrTerm G k (.fvar 0) (.bvar 0)) (.bvar 0)))
            (.one R))))
      have h0_body3 : 0 ∈ body3.freeIndVars := by
        simp only [body3, Formula.imp_eq_not_or, Formula.freeIndVars_or, Formula.freeIndVars_not,
          freeIndVars_ltInd, IndTerm.freeIndVars_bvar, IndTerm.freeIndVars_fvar, Finset.mem_union,
          Finset.mem_singleton]
        exact Or.inl (Or.inr trivial)
      let j₃ := body3.freshIndVar
      have hj₃_not : j₃ ∉ body3.freeIndVars := body3.freshIndVar_notMem
      have hj₃_ne0 : j₃ ≠ 0 := fun heq ↦ hj₃_not (heq ▸ h0_body3)
      let β₃ := α'.updateInd j₃ j
      have hβ₃_0 : β₃.ind 0 = n := by
        dsimp only [β₃, α']
        rw [Assignment.updateInd_ind_of_ne _ _ hj₃_ne0.symm, Assignment.updateInd_ind_self]
      have hβ₃_j₃ : β₃.ind j₃ = j := Assignment.updateInd_ind_self α' j₃ j
      have hopen3 : body3.openInd 0 (.fvar j₃) =
          (Formula.ltInd (.fvar j₃) (.fvar 0)).imp
            (disjList R ((List.finRange d).map fun k ↦
              (Formula.eqRing (graphEdgeTerm R G (.fvar 0)
                (pigeonNbrTerm G k (.fvar 0) (.fvar j₃)) (.fvar j₃)) (.one R)).and
              (.eqRing (.oracle (pairIndTerm
                (pigeonNbrTerm G k (.fvar 0) (.fvar j₃)) (.fvar j₃))) (.one R)))) := by
        dsimp only [body3]
        rw [Formula.imp_eq_not_or, Formula.openInd_or, Formula.openInd_not,
          openInd_ltInd_at 0 (n := .fvar 0) trivial, openInd_disjList, List.map_map]
        simp only [Function.comp_def, Formula.openInd_and, Formula.openInd_eqRing,
          openInd_graphEdge_right G (s_n := .fvar 0) trivial,
          openInd_pigeonNbrTerm G _ (s_n := .fvar 0) trivial,
          RingTerm.openInd_oracle, openInd_pair_right,
          RingTerm.openInd_of_isLCAt (RingTerm.one_isLC R) le_rfl (.fvar j₃)]
        rfl
      have hlt3_pure : (Formula.ltInd (R := R) (.fvar j₃) (.fvar 0)).isPureIndex = true := by
        simp [Formula.ltInd_eq_eqInd, Formula.isPureIndex_eqInd]
      have hlt3_sat : SatisfiesStd (fun _ ↦ 0) β₃
          (Formula.ltInd (R := R) (.fvar j₃) (.fvar 0)) := by
        simp [Formula.ltInd_eq_eqInd, IndTerm.ltChar_eq_binApp, IndTerm.binApp_eq_app,
          IndTerm.one_eq_const, IndTerm.const_eq_app, satisfiesStd_eq_satisfiesAlg,
          satisfiesAlg_eq_at_nil, satisfiesAlgAt_eqInd, evalIndTermAt_fvar, evalIndTermAt_app,
          hβ₃_0, hβ₃_j₃, hj]
      let disj3 := disjList R ((List.finRange d).map fun k ↦
        (Formula.eqRing (graphEdgeTerm R G (.fvar 0)
          (pigeonNbrTerm G k (.fvar 0) (.fvar j₃)) (.fvar j₃)) (.one R)).and
        (.eqRing (.oracle (pairIndTerm
          (pigeonNbrTerm G k (.fvar 0) (.fvar j₃)) (.fvar j₃))) (.one R)))
      have hdisj3_sub : transFormula β₃ disj3 ⊆ S := by
        intro q hq
        apply hS3
        apply mem_transFormula_forallInd_lt α' body3 hnp3 j hj₃_not
        rw [hopen3, Formula.imp_eq_not_or, transFormula_or, transFormula_of_isPureIndex_unsat β₃
          (by simp [Formula.isPureIndex_not, hlt3_pure])
          (by simpa [satisfiesStd_eq_satisfiesAlg, satisfiesAlg_eq_at_nil, satisfiesAlgAt_not]
            using hlt3_sat)]
        exact ⟨1, rfl, q, hq, (one_mul q).symm⟩
      have hmem_k : ∀ k : Fin d,
          (if G.adj n (G.pigeonNbr k n j) j then
            MvPolynomial.X (Nat.pair (G.pigeonNbr k n j) j) - 1 else 1) ∈
            transFormula β₃
              ((Formula.eqRing (graphEdgeTerm R G (.fvar 0)
                (pigeonNbrTerm G k (.fvar 0) (.fvar j₃)) (.fvar j₃)) (.one R)).and
              (.eqRing (.oracle (pairIndTerm
                (pigeonNbrTerm G k (.fvar 0) (.fvar j₃)) (.fvar j₃))) (.one R))) := by
        intro k
        have hnp_k : ¬ ((Formula.eqRing (graphEdgeTerm R G (.fvar 0)
            (pigeonNbrTerm G k (.fvar 0) (.fvar j₃)) (.fvar j₃)) (.one R)).and
            (.eqRing (.oracle (pairIndTerm
              (pigeonNbrTerm G k (.fvar 0) (.fvar j₃)) (.fvar j₃))) (.one R))).isPureIndex =
            true := by
          simp [Formula.isPureIndex_and, Formula.isPureIndex_eqRing, RingTerm.isPureIndex_oracle]
        rw [transFormula_and_of_not_isPureIndex β₃ hnp_k]
        by_cases hadj : G.adj n (G.pigeonNbr k n j) j = true
        · simp only [hadj, ↓reduceIte]
          right
          have hnp_r : ¬ (Formula.eqRing (.oracle (pairIndTerm
              (pigeonNbrTerm G k (.fvar 0) (.fvar j₃)) (.fvar j₃))) (.one R)).isPureIndex =
              true := by
            simp [Formula.isPureIndex_eqRing, RingTerm.isPureIndex_oracle]
          rw [transFormula_eqRing_of_not_isPureIndex β₃ hnp_r, Set.mem_singleton_iff]
          simp [transRingTerm_eq_evalAlgRing, evalAlgRing_eq_at_nil, evalAlgRingAt_oracle,
            Assignment.toMvPoly_eq_mk, RingTerm.one_eq_const, RingTerm.const_eq_app,
            evalAlgRingAt_app, pairIndTerm_eq_binApp, pigeonNbrTerm_eq_binApp,
            IndTerm.binApp_eq_app, evalIndTermAt_fvar, evalIndTermAt_app, hβ₃_0, hβ₃_j₃]
        · simp only [hadj, Bool.false_eq_true, ↓reduceIte]
          left
          have hpure_e : (Formula.eqRing (graphEdgeTerm R G (.fvar 0)
              (pigeonNbrTerm G k (.fvar 0) (.fvar j₃)) (.fvar j₃)) (.one R)).isPureIndex =
              true := by
            simp [Formula.isPureIndex_eqRing, graphEdgeTerm_eq_app, RingTerm.isPureIndex_app,
              RingTerm.one_eq_const, RingTerm.const_eq_app]
          have hunsat_e : ¬ SatisfiesStd (fun _ ↦ 0) β₃
              (Formula.eqRing (graphEdgeTerm R G (.fvar 0)
                (pigeonNbrTerm G k (.fvar 0) (.fvar j₃)) (.fvar j₃)) (.one R)) := by
            simp [satisfiesStd_eq_satisfiesAlg, satisfiesAlg_eq_at_nil, satisfiesAlgAt_eqRing,
              graphEdgeTerm_eq_app, evalAlgRingAt_app, RingTerm.one_eq_const,
              RingTerm.const_eq_app, pigeonNbrTerm_eq_binApp, IndTerm.binApp_eq_app,
              evalIndTermAt_fvar, evalIndTermAt_app, hβ₃_0, hβ₃_j₃, hadj, Ne.symm h10]
          rw [transFormula_of_isPureIndex_unsat β₃ hpure_e hunsat_e, Set.mem_singleton_iff]
      have hprod_fin :
          (∏ k : Fin d, if G.adj n (G.pigeonNbr k n j) j then
            MvPolynomial.X (Nat.pair (G.pigeonNbr k n j) j) - 1 else 1) ∈ S := by
        apply hdisj3_sub
        let fTerm : Fin d → Formula R := fun k ↦
          (Formula.eqRing (graphEdgeTerm R G (.fvar 0)
            (pigeonNbrTerm G k (.fvar 0) (.fvar j₃)) (.fvar j₃)) (.one R)).and
          (.eqRing (.oracle (pairIndTerm
            (pigeonNbrTerm G k (.fvar 0) (.fvar j₃)) (.fvar j₃))) (.one R))
        have hlist : ∀ l : List (Fin d),
            (l.map fun k ↦ if G.adj n (G.pigeonNbr k n j) j then
              MvPolynomial.X (Nat.pair (G.pigeonNbr k n j) j) - 1 else 1).prod ∈
              transFormula β₃ (disjList R (l.map fTerm)) := by
          intro l
          induction l with
          | nil =>
            rw [List.map_nil, disjList_nil, formula_falsum_eq, Formula.verum_eq_eqInd]
            rw [transFormula_of_isPureIndex_unsat]
            · simp
            · simp [Formula.isPureIndex_not, Formula.isPureIndex_eqInd]
            · simp [satisfiesStd_eq_satisfiesAlg, satisfiesAlg_eq_at_nil, satisfiesAlgAt_not,
                satisfiesAlgAt_eqInd]
          | cons k l' ihl =>
            rw [List.map_cons, disjList_cons, transFormula_or, List.map_cons, List.prod_cons]
            exact ⟨_, hmem_k k, _, ihl, rfl⟩
        rw [Fin.prod_univ_def]
        exact hlist (List.finRange d)
      let K_j : Finset (Fin d) :=
        Finset.univ.filter fun k ↦ G.adj n (G.pigeonNbr k n j) j = true
      let P_j : Finset ℕ := K_j.image fun k ↦ G.pigeonNbr k n j
      let b_j : ℕ → ℕ := fun i ↦ (K_j.filter fun k ↦ G.pigeonNbr k n j = i).card
      have hprod_K :
          (∏ k ∈ K_j, (1 - MvPolynomial.X (Nat.pair (G.pigeonNbr k n j) j) :
              MvPolynomial ℕ R)) =
          MvPolynomial.C ((-1 : R) ^ K_j.card) *
            ∏ k : Fin d, if G.adj n (G.pigeonNbr k n j) j then
              MvPolynomial.X (Nat.pair (G.pigeonNbr k n j) j) - 1 else 1 := by
        rw [← Finset.prod_filter (p := fun k : Fin d ↦ G.adj n (G.pigeonNbr k n j) j = true)]
        change (∏ k ∈ K_j, (1 - MvPolynomial.X (Nat.pair (G.pigeonNbr k n j) j))) =
          MvPolynomial.C ((-1 : R) ^ K_j.card) *
            ∏ k ∈ K_j, (MvPolynomial.X (Nat.pair (G.pigeonNbr k n j) j) - 1)
        rw [map_pow, ← Finset.prod_const (s := K_j) (MvPolynomial.C (-1 : R)),
          ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun k _ ↦ ?_
        rw [map_neg, map_one]
        ring
      have hprod_der :
          PCRDerivable S (∏ i ∈ P_j, (1 - MvPolynomial.X (Nat.pair i j)) ^ b_j i) d := by
        have hfib : (∏ k ∈ K_j, (1 - MvPolynomial.X (Nat.pair (G.pigeonNbr k n j) j) :
              MvPolynomial ℕ R)) =
            ∏ i ∈ P_j, (1 - MvPolynomial.X (Nat.pair i j)) ^ b_j i := by
          rw [← Finset.prod_fiberwise_of_maps_to (s := K_j) (t := P_j)
            (g := fun k ↦ G.pigeonNbr k n j) (fun k hk ↦ Finset.mem_image_of_mem _ hk)]
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          rw [Finset.prod_congr rfl (fun k hk ↦ by rw [(Finset.mem_filter.mp hk).2]),
            Finset.prod_const]
        rw [← hfib, hprod_K]
        refine pcrDerivable_smul _ ⟨[ _ ], .ax .nil hprod_fin, List.mem_cons_self, ?_⟩
        simp only [proofDegree_cons, proofDegree_nil, Nat.max_zero]
        have h1 : ∀ k : Fin d,
            (if G.adj n (G.pigeonNbr k n j) j then
              (MvPolynomial.X (Nat.pair (G.pigeonNbr k n j) j) - 1 : MvPolynomial ℕ R) else
              1).totalDegree ≤ 1 := fun k ↦ by
          split_ifs
          · exact (MvPolynomial.totalDegree_sub _ _).trans
              (max_le (totalDegree_X_le_one _) (by simp))
          · simp
        exact (MvPolynomial.totalDegree_finsetProd _ _).trans
          ((Finset.sum_le_card_nsmul Finset.univ _ 1 fun k _ ↦ h1 k).trans (by simp))
      have hb_pos : ∀ i ∈ P_j, 1 ≤ b_j i := fun i hi ↦ by
        obtain ⟨k, hk, hki⟩ := Finset.mem_image.mp hi
        exact Finset.card_pos.mpr ⟨k, Finset.mem_filter.mpr ⟨hk, hki⟩⟩
      have hb_sum : ∑ i ∈ P_j, b_j i ≤ d := by
        have hcard := Finset.card_eq_sum_card_fiberwise (s := K_j) (t := P_j)
          (f := fun k ↦ G.pigeonNbr k n j) (fun k hk ↦ Finset.mem_image_of_mem _ hk)
        rw [← hcard]
        exact (Finset.card_filter_le _ _).trans (by simp)
      let body4 : Formula R := (Formula.ltInd (.bvar 0) (.fvar 0)).imp
        (conjList R ((List.finRange d).flatMap fun k ↦ (List.finRange d).map fun k' ↦
          ((Formula.eqInd (pigeonNbrTerm G k (.fvar 0) (.bvar 0))
            (pigeonNbrTerm G k' (.fvar 0) (.bvar 0))).or
            (.eqRing (.oracle (pairIndTerm (pigeonNbrTerm G k (.fvar 0) (.bvar 0)) (.bvar 0)))
              (.zero R))).or
          (.eqRing (.oracle (pairIndTerm (pigeonNbrTerm G k' (.fvar 0) (.bvar 0)) (.bvar 0)))
            (.zero R))))
      have h0_body4 : 0 ∈ body4.freeIndVars := by
        simp only [body4, Formula.imp_eq_not_or, Formula.freeIndVars_or, Formula.freeIndVars_not,
          freeIndVars_ltInd, IndTerm.freeIndVars_bvar, IndTerm.freeIndVars_fvar, Finset.mem_union,
          Finset.mem_singleton]
        exact Or.inl (Or.inr trivial)
      let j₄ := body4.freshIndVar
      have hj₄_not : j₄ ∉ body4.freeIndVars := body4.freshIndVar_notMem
      have hj₄_ne0 : j₄ ≠ 0 := fun heq ↦ hj₄_not (heq ▸ h0_body4)
      let β₄ := α'.updateInd j₄ j
      have hβ₄_0 : β₄.ind 0 = n := by
        dsimp only [β₄, α']
        rw [Assignment.updateInd_ind_of_ne _ _ hj₄_ne0.symm, Assignment.updateInd_ind_self]
      have hβ₄_j₄ : β₄.ind j₄ = j := Assignment.updateInd_ind_self α' j₄ j
      have hopen4 : body4.openInd 0 (.fvar j₄) =
          (Formula.ltInd (.fvar j₄) (.fvar 0)).imp
            (conjList R ((List.finRange d).flatMap fun k ↦ (List.finRange d).map fun k' ↦
              ((Formula.eqInd (pigeonNbrTerm G k (.fvar 0) (.fvar j₄))
                (pigeonNbrTerm G k' (.fvar 0) (.fvar j₄))).or
                (.eqRing (.oracle (pairIndTerm
                  (pigeonNbrTerm G k (.fvar 0) (.fvar j₄)) (.fvar j₄))) (.zero R))).or
              (.eqRing (.oracle (pairIndTerm
                (pigeonNbrTerm G k' (.fvar 0) (.fvar j₄)) (.fvar j₄))) (.zero R)))) := by
        dsimp only [body4]
        rw [Formula.imp_eq_not_or, Formula.openInd_or, Formula.openInd_not,
          openInd_ltInd_at 0 (n := .fvar 0) trivial,
          openInd_conjList, List.map_flatMap]
        simp only [Function.comp_def, List.map_map, Formula.openInd_or, Formula.openInd_eqInd,
          Formula.openInd_eqRing, openInd_pigeonNbrTerm G _ (s_n := .fvar 0) trivial,
          RingTerm.openInd_oracle, openInd_pair_right,
          RingTerm.openInd_of_isLCAt (RingTerm.zero_isLC R) le_rfl (.fvar j₄)]
        rfl
      have hlt4_sat : SatisfiesStd (fun _ ↦ 0) β₄
          (Formula.ltInd (R := R) (.fvar j₄) (.fvar 0)) := by
        simp [Formula.ltInd_eq_eqInd, IndTerm.ltChar_eq_binApp, IndTerm.binApp_eq_app,
          IndTerm.one_eq_const, IndTerm.const_eq_app, satisfiesStd_eq_satisfiesAlg,
          satisfiesAlg_eq_at_nil, satisfiesAlgAt_eqInd, evalIndTermAt_fvar, evalIndTermAt_app,
          hβ₄_0, hβ₄_j₄, hj]
      have hpair_P : ∀ i₁ ∈ P_j, ∀ i₂ ∈ P_j, i₁ ≠ i₂ →
          PCRDerivable S (MvPolynomial.X (Nat.pair i₁ j) * MvPolynomial.X (Nat.pair i₂ j)) 2 := by
        intro i₁ hi₁ i₂ hi₂ hne
        obtain ⟨k₁, _, rfl⟩ := Finset.mem_image.mp hi₁
        obtain ⟨k₂, _, rfl⟩ := Finset.mem_image.mp hi₂
        let L4 := (List.finRange d).flatMap fun k ↦ (List.finRange d).map fun k' ↦
          ((Formula.eqInd (pigeonNbrTerm G k (.fvar 0) (.fvar j₄))
            (pigeonNbrTerm G k' (.fvar 0) (.fvar j₄))).or
            (.eqRing (.oracle (pairIndTerm
              (pigeonNbrTerm G k (.fvar 0) (.fvar j₄)) (.fvar j₄))) (.zero R))).or
          (.eqRing (.oracle (pairIndTerm
            (pigeonNbrTerm G k' (.fvar 0) (.fvar j₄)) (.fvar j₄))) (.zero R))
        have hnp_L4 : ∀ φ ∈ L4, ¬ φ.isPureIndex = true := fun φ hφ ↦ by
          obtain ⟨k, _, hφ'⟩ := List.mem_flatMap.mp hφ
          obtain ⟨k', _, rfl⟩ := List.mem_map.mp hφ'
          simp [Formula.isPureIndex_or, Formula.isPureIndex_eqRing, RingTerm.isPureIndex_oracle]
        let ψ12 : Formula R :=
          ((Formula.eqInd (pigeonNbrTerm G k₁ (.fvar 0) (.fvar j₄))
            (pigeonNbrTerm G k₂ (.fvar 0) (.fvar j₄))).or
            (.eqRing (.oracle (pairIndTerm
              (pigeonNbrTerm G k₁ (.fvar 0) (.fvar j₄)) (.fvar j₄))) (.zero R))).or
          (.eqRing (.oracle (pairIndTerm
            (pigeonNbrTerm G k₂ (.fvar 0) (.fvar j₄)) (.fvar j₄))) (.zero R))
        have hψ12_mem : ψ12 ∈ L4 := List.mem_flatMap.mpr
          ⟨k₁, List.mem_finRange k₁, List.mem_map.mpr ⟨k₂, List.mem_finRange k₂, rfl⟩⟩
        have hmem_S : MvPolynomial.X (Nat.pair (G.pigeonNbr k₁ n j) j) *
            MvPolynomial.X (Nat.pair (G.pigeonNbr k₂ n j) j) ∈ S := by
          apply hS4
          apply mem_transFormula_forallInd_lt α' body4 hnp4 j hj₄_not
          rw [hopen4, Formula.imp_eq_not_or, transFormula_or, transFormula_of_isPureIndex_unsat β₄
            (by simp [Formula.isPureIndex_not, Formula.ltInd_eq_eqInd, Formula.isPureIndex_eqInd])
            (by simpa [satisfiesStd_eq_satisfiesAlg, satisfiesAlg_eq_at_nil, satisfiesAlgAt_not]
              using hlt4_sat)]
          refine ⟨1, rfl, _, mem_transFormula_conjList β₄ L4 hnp_L4 ψ12 hψ12_mem ?_,
            (one_mul _).symm⟩
          dsimp only [ψ12]
          rw [transFormula_or, transFormula_or]
          have heq_unsat : transFormula β₄ (.eqInd (pigeonNbrTerm G k₁ (.fvar 0) (.fvar j₄))
              (pigeonNbrTerm G k₂ (.fvar 0) (.fvar j₄))) = {1} := by
            rw [transFormula_of_isPureIndex_unsat β₄ (by simp [Formula.isPureIndex_eqInd])]
            simp [satisfiesStd_eq_satisfiesAlg, satisfiesAlg_eq_at_nil, satisfiesAlgAt_eqInd,
              pigeonNbrTerm_eq_binApp, IndTerm.binApp_eq_app, evalIndTermAt_fvar,
              evalIndTermAt_app, hβ₄_0, hβ₄_j₄, hne]
          have hx1 : MvPolynomial.X (Nat.pair (G.pigeonNbr k₁ n j) j) ∈ transFormula β₄
              (.eqRing (.oracle (pairIndTerm
                (pigeonNbrTerm G k₁ (.fvar 0) (.fvar j₄)) (.fvar j₄))) (.zero R)) := by
            rw [transFormula_eqRing_of_not_isPureIndex β₄
              (by simp [Formula.isPureIndex_eqRing, RingTerm.isPureIndex_oracle]),
              Set.mem_singleton_iff]
            simp [transRingTerm_eq_evalAlgRing, evalAlgRing_eq_at_nil, evalAlgRingAt_oracle,
              Assignment.toMvPoly_eq_mk, RingTerm.zero_eq_const, RingTerm.const_eq_app,
              evalAlgRingAt_app, pairIndTerm_eq_binApp, pigeonNbrTerm_eq_binApp,
              IndTerm.binApp_eq_app, evalIndTermAt_fvar, evalIndTermAt_app, hβ₄_0, hβ₄_j₄]
          have hx2 : MvPolynomial.X (Nat.pair (G.pigeonNbr k₂ n j) j) ∈ transFormula β₄
              (.eqRing (.oracle (pairIndTerm
                (pigeonNbrTerm G k₂ (.fvar 0) (.fvar j₄)) (.fvar j₄))) (.zero R)) := by
            rw [transFormula_eqRing_of_not_isPureIndex β₄
              (by simp [Formula.isPureIndex_eqRing, RingTerm.isPureIndex_oracle]),
              Set.mem_singleton_iff]
            simp [transRingTerm_eq_evalAlgRing, evalAlgRing_eq_at_nil, evalAlgRingAt_oracle,
              Assignment.toMvPoly_eq_mk, RingTerm.zero_eq_const, RingTerm.const_eq_app,
              evalAlgRingAt_app, pairIndTerm_eq_binApp, pigeonNbrTerm_eq_binApp,
              IndTerm.binApp_eq_app, evalIndTermAt_fvar, evalIndTermAt_app, hβ₄_0, hβ₄_j₄]
          rw [heq_unsat]
          exact ⟨1 * MvPolynomial.X (Nat.pair (G.pigeonNbr k₁ n j) j),
            ⟨1, rfl, _, hx1, rfl⟩, _, hx2, by ring⟩
        refine ⟨[MvPolynomial.X (Nat.pair (G.pigeonNbr k₁ n j) j) *
            MvPolynomial.X (Nat.pair (G.pigeonNbr k₂ n j) j)],
          .ax .nil hmem_S, List.mem_cons_self, ?_⟩
        simp only [proofDegree_cons, proofDegree_nil, Nat.max_zero]
        exact (MvPolynomial.totalDegree_mul _ _).trans
          (Nat.add_le_add (totalDegree_X_le_one _) (totalDegree_X_le_one _))
      have hunif := pcrDerivable_uniform_sum (v := fun i ↦ Nat.pair i j) P_j hb_pos hb_sum
        hprod_der hpair_P
      have hP_eq : P_j = (Finset.range m).filter fun i ↦ G.adj n i j = true := by
        ext i
        simp only [P_j, K_j, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_range]
        constructor
        · rintro ⟨k, hadj, rfl⟩
          exact ⟨(G.adj_bounds n (G.pigeonNbr k n j) j hadj).1, hadj⟩
        · rintro ⟨_, hadj⟩
          obtain ⟨k, hk⟩ := G.mem_pigeonNbr_of_adj n i j hadj
          exact ⟨k, hk ▸ hadj, hk⟩
      rw [hP_eq, Finset.sum_filter] at hunif
      exact hunif
    have hp_sum := pcrDerivable_sum hpigeon_row
    have hh_sum := pcrDerivable_sum hhole_row
    have hdiff := pcrDerivable_sub hp_sum hh_sum
    have hcomm :
        (∑ i ∈ Finset.range m, (1 - ∑ j ∈ Finset.range n,
          if G.adj n i j then (1 - (1 - MvPolynomial.X (Nat.pair i j)) ^ d) else 0)) -
        (∑ j ∈ Finset.range n, (1 - ∑ i ∈ Finset.range m,
          if G.adj n i j then (1 - (1 - MvPolynomial.X (Nat.pair i j)) ^ d) else 0)) =
        MvPolynomial.C ((m : R) - (n : R)) := by
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
        Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, nsmul_eq_mul, mul_one,
        Finset.sum_comm]
      simp only [map_sub, map_natCast]
      ring
    rw [hcomm, max_self] at hdiff
    exact hdiff

theorem graph_bPHP_pcr_d0_one_mem {R : Type*} [CommRing R]
    (G : BoundedBipartiteGraphFamily 0) (α : Assignment R) (n : ℕ)
    (hunit : IsUnit ((G.numPigeons n : R) - (n : R))) (h10 : (1 : R) ≠ 0) :
    (1 : MvPolynomial ℕ R) ∈
      transFormula (α.updateInd 0 n) (bPHPGraph R G (.fvar 0)) := by
  have hpure : (bPHPGraph R G (.fvar 0)).isPureIndex = true := by
    rw [bPHPGraph_eq, bPHPGraphItem3_eq_forallInd]
    simp [bPHPGraphItem1_eq_forallInd, bPHPGraphItem2_eq_forallInd,
      bPHPGraphItem4_eq_forallInd, disjList_nil, conjList_nil, formula_falsum_eq,
      Formula.isPureIndex_and, Formula.isPureIndex_forallInd, Formula.imp_eq_not_or,
      Formula.isPureIndex_or, Formula.isPureIndex_not, Formula.ltInd_eq_eqInd,
      Formula.isPureIndex_eqInd, Formula.verum_eq_eqInd]
  have hunsat : ¬ SatisfiesStd (fun _ ↦ 0) (α.updateInd 0 n) (bPHPGraph R G (.fvar 0)) := by
    intro hsat
    by_cases hm0 : 0 < G.numPigeons n
    · have hsat1 := hsat.1.1.1 0
      simp only [Formula.imp_eq_not_or, Formula.ltInd_eq_eqInd,
        IndTerm.ltChar_eq_binApp, IndTerm.binApp_eq_app, IndTerm.one_eq_const,
        IndTerm.const_eq_app, mIndTerm_eq_app, List.finRange_zero, List.map_nil, disjList_nil,
        formula_falsum_eq, Formula.verum_eq_eqInd,
        satisfiesAlgAt_or, satisfiesAlgAt_not, satisfiesAlgAt_eqInd] at hsat1
      rcases hsat1 with hlt | hf
      · exact hlt (by simp [evalIndTermAt_bvar, evalIndTermAt_app, evalIndTermAt_fvar,
          Assignment.updateInd_ind_self, hm0])
      · exact hf (by simp)
    · have hm_eq0 : G.numPigeons n = 0 := Nat.eq_zero_of_not_pos hm0
      have hn0 : 0 < n := by
        by_contra hn_not
        have hn_eq0 : n = 0 := Nat.eq_zero_of_not_pos hn_not
        rw [hm_eq0, hn_eq0, Nat.cast_zero, sub_zero] at hunit
        obtain ⟨u, hu_eq⟩ := hunit
        apply h10
        calc
          (1 : R) = ↑u⁻¹ * (u : R) := u.inv_mul.symm
          _ = ↑u⁻¹ * (0 : R) := by rw [hu_eq]
          _ = 0 := mul_zero _
      have hsat3 := hsat.1.2 0
      simp only [Formula.imp_eq_not_or, Formula.ltInd_eq_eqInd, IndTerm.ltChar_eq_binApp,
        IndTerm.binApp_eq_app, IndTerm.one_eq_const, IndTerm.const_eq_app,
        List.finRange_zero, List.map_nil, disjList_nil, formula_falsum_eq, Formula.verum_eq_eqInd,
        satisfiesAlgAt_or, satisfiesAlgAt_not, satisfiesAlgAt_eqInd] at hsat3
      rcases hsat3 with hlt | hf
      · exact hlt (by simp [evalIndTermAt_bvar, evalIndTermAt_app, evalIndTermAt_fvar,
          Assignment.updateInd_ind_self, hn0])
      · exact hf (by simp)
  rw [transFormula_of_isPureIndex_unsat _ hpure hunsat, Set.mem_singleton_iff]

end Papers.arxiv_2105_07531
