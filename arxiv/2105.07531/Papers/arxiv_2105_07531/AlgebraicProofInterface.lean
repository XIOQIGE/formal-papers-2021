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

public import Papers.arxiv_2105_07531.SubformulaCalculus

import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-!
# Dynamic Radical Proof Interface (`PCRad` and `PCPlus + Bool`, §§6.2 & 8 of `arXiv:2105.07531`)

This module provides a unified proposition-valued algebraic proof interface `IsAlgProofSys`
instantiated by both $\mathsf{PC}^{\mathrm{rad}}_{\mathcal{R}}$ (`isAlgProofSys_pcrad`, over any
integral domain `R`) and $\mathsf{PC}^{+} + \mathsf{Bool}$ (`isAlgProofSys_pcPlusBool`), with
non-accumulating polynomial-scaling degree bounds (`scale_set`, `trans_set`, `rad_two_pow`) across
arbitrary chains of radical and sum-of-squares inferences.

All results are proved under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2105_07531.IsAlgProofSys`: unified dynamic radical derivation interface.

## Main results

* `Papers.arxiv_2105_07531.isAlgProofSys_pcrad`,
  `Papers.arxiv_2105_07531.isAlgProofSys_pcPlusBool`: instances for `PCRad` and `PCPlus + Bool`.
-/

public section

namespace Papers.arxiv_2105_07531

open MvPolynomial

/-! ### 1. Unified Dynamic Radical Proof Interface (`PCRad` and `PCPlus + Bool`) -/

/-- Proposition-valued interface for degree-bounded dynamic polynomial derivations supporting linear
combinations, variable multiplications, radical extraction, assumption splicing, and uniform-degree
scaling by a polynomial `q`. -/
structure IsAlgProofSys {σ R : Type*} [CommRing R]
    (Derivable : Set (MvPolynomial σ R) → MvPolynomial σ R → ℕ → Prop) : Prop where
  zero : ∀ S d, Derivable S 0 d
  ax : ∀ {S p d}, p ∈ S → p.totalDegree ≤ d → Derivable S p d
  mono : ∀ {S T p d₁ d₂}, S ⊆ T → d₁ ≤ d₂ → Derivable S p d₁ → Derivable T p d₂
  add : ∀ {S p r d} (a b : R),
    Derivable S p d → Derivable S r d →
    (C a * p + C b * r).totalDegree ≤ d →
    Derivable S (C a * p + C b * r) d
  mulVar : ∀ {S p d} (v : σ),
    Derivable S p d → (X v * p).totalDegree ≤ d → Derivable S (X v * p) d
  rad : ∀ {S p d}, Derivable S (p ^ 2) d → p.totalDegree ≤ d → Derivable S p d
  trans_set : ∀ {S T p d₁ d₂},
    Derivable (S ∪ T) p d₁ → (∀ t ∈ T, Derivable S t d₂) → Derivable S p (max d₁ d₂)
  scale_set : ∀ {S p q d dq},
    Derivable S p d → q.totalDegree ≤ dq →
    Derivable (eqSetMul {q} S) (q * p) (2 * dq + 2 * d)

private theorem totalDegree_monomial_le_degree {σ R : Type*} [CommRing R]
    (m : σ →₀ ℕ) (c : R) : (monomial m c).totalDegree ≤ m.degree :=
  (totalDegree_monomial_le m c).trans (by rw [Finsupp.degree, Finsupp.sum]; rfl)

theorem IsAlgProofSys.mul_monomial {σ R : Type*} [CommRing R]
    {Der : Set (MvPolynomial σ R) → MvPolynomial σ R → ℕ → Prop} (Sys : IsAlgProofSys Der)
    {S : Set (MvPolynomial σ R)} {p : MvPolynomial σ R} {dp d : ℕ}
    (hp : Der S p d) (hdp : p.totalDegree ≤ dp) (m : σ →₀ ℕ) (c : R)
    (hm : m.degree + dp ≤ d) :
    Der S (monomial m c * p) d := by
  classical
  induction m using Finsupp.induction generalizing c with
  | zero =>
    simp only [map_zero, zero_add] at hm
    have heq : monomial (0 : σ →₀ ℕ) c * p = C c * p + C 0 * p := by
      rw [monomial_zero', C_0, zero_mul, add_zero]
    rw [heq]
    refine Sys.add c 0 hp hp ?_
    rw [← heq, monomial_zero']
    exact (totalDegree_mul _ _).trans (by simpa using hdp.trans hm)
  | @single_add v k m₀ _ hk ih =>
    induction k with
    | zero => exact False.elim (hk rfl)
    | succ k ihk =>
      by_cases hk0 : k = 0
      · subst hk0
        have hm_deg : (Finsupp.single v (0 + 1) + m₀).degree = 1 + m₀.degree := by
          rw [Nat.zero_add, map_add, Finsupp.degree_single]
        have ih₀ := ih c (by omega)
        have heq' : monomial (Finsupp.single v 1 + m₀) c * p = X v * (monomial m₀ c * p) := by
          rw [X, ← mul_assoc, monomial_mul_monomial, one_mul]
        rw [heq']
        refine Sys.mulVar v ih₀ ?_
        rw [← heq']
        have h1 : (Finsupp.single v 1 + m₀).degree = 1 + m₀.degree := by
          rw [map_add, Finsupp.degree_single]
        exact (totalDegree_mul _ _).trans
          ((Nat.add_le_add (totalDegree_monomial_le_degree _ _) hdp).trans (by omega))
      · have hm_split : Finsupp.single v (k + 1) + m₀ =
            Finsupp.single v 1 + (Finsupp.single v k + m₀) := by
          ext w
          by_cases hw : v = w <;>
            simp only [Finsupp.add_apply, Finsupp.single_apply, hw, ↓reduceIte] <;> omega
        have hdeg_step : (Finsupp.single v k + m₀).degree + 1 =
            (Finsupp.single v (k + 1) + m₀).degree := by
          rw [map_add, map_add, Finsupp.degree_single, Finsupp.degree_single]
          omega
        have hprev := ihk hk0 (by omega)
        have heq' : monomial (Finsupp.single v (k + 1) + m₀) c * p =
            X v * (monomial (Finsupp.single v k + m₀) c * p) := by
          rw [hm_split, X, ← mul_assoc, monomial_mul_monomial, one_mul]
        rw [heq']
        refine Sys.mulVar v hprev ?_
        rw [← heq']
        exact (totalDegree_mul _ _).trans
          ((Nat.add_le_add (totalDegree_monomial_le_degree _ _) hdp).trans (by omega))

theorem IsAlgProofSys.mul_left {σ R : Type*} [CommRing R]
    {Der : Set (MvPolynomial σ R) → MvPolynomial σ R → ℕ → Prop} (Sys : IsAlgProofSys Der)
    {S : Set (MvPolynomial σ R)} {p : MvPolynomial σ R} {dp dq d : ℕ}
    (hp : Der S p d) (hdp : p.totalDegree ≤ dp)
    (q : MvPolynomial σ R) (hdq : q.totalDegree ≤ dq) (hd : dq + dp ≤ d) :
    Der S (q * p) d := by
  classical
  have hsum_eq : q * p = ∑ m ∈ q.support, monomial m (q.coeff m) * p := by
    conv_lhs => rw [← q.support_sum_monomial_coeff]
    rw [Finset.sum_mul]
  rw [hsum_eq]
  have hmem : ∀ s : Finset (σ →₀ ℕ), s ⊆ q.support →
      (∑ m ∈ s, monomial m (q.coeff m) * p).totalDegree ≤ dq + dp ∧
        Der S (∑ m ∈ s, monomial m (q.coeff m) * p) d := by
    intro s
    induction s using Finset.induction with
    | empty =>
      intro _
      exact ⟨by simp, Sys.zero S d⟩
    | insert m s hms ih =>
      intro hsub
      have hm_q : m ∈ q.support := hsub (Finset.mem_insert_self m s)
      have hm_deg : m.degree ≤ dq := (le_totalDegree hm_q).trans hdq
      obtain ⟨hs_deg, hs_der⟩ := ih ((Finset.subset_insert m s).trans hsub)
      have hm_der : Der S (monomial m (q.coeff m) * p) d :=
        Sys.mul_monomial hp hdp m (q.coeff m) (by omega)
      have hm_tot : (monomial m (q.coeff m) * p).totalDegree ≤ dq + dp :=
        (totalDegree_mul _ _).trans
          ((Nat.add_le_add (totalDegree_monomial_le_degree _ _) hdp).trans (by omega))
      rw [Finset.sum_insert hms]
      have htot : (monomial m (q.coeff m) * p + ∑ x ∈ s, monomial x (q.coeff x) * p).totalDegree ≤
          dq + dp :=
        (totalDegree_add _ _).trans (max_le hm_tot hs_deg)
      refine ⟨htot, ?_⟩
      have h1 := Sys.add 1 1 hm_der hs_der (by simpa using htot.trans hd)
      simpa using h1
  exact (hmem q.support fun _ h ↦ h).2

theorem IsAlgProofSys.sum_finset {σ R ι : Type*} [CommRing R]
    {Der : Set (MvPolynomial σ R) → MvPolynomial σ R → ℕ → Prop} (Sys : IsAlgProofSys Der)
    {S : Set (MvPolynomial σ R)} {d : ℕ} (s : Finset ι) (f : ι → MvPolynomial σ R)
    (hdeg : ∀ i ∈ s, (f i).totalDegree ≤ d)
    (hder : ∀ i ∈ s, Der S (f i) d) :
    (∑ i ∈ s, f i).totalDegree ≤ d ∧ Der S (∑ i ∈ s, f i) d := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨by simp, Sys.zero S d⟩
  | insert a s has ih =>
    obtain ⟨hs_deg, hs_der⟩ := ih (fun i hi ↦ hdeg i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ hder i (Finset.mem_insert_of_mem hi))
    have ha_deg := hdeg a (Finset.mem_insert_self a s)
    have ha_der := hder a (Finset.mem_insert_self a s)
    rw [Finset.sum_insert has]
    have htot : (f a + ∑ i ∈ s, f i).totalDegree ≤ d :=
      (totalDegree_add _ _).trans (max_le ha_deg hs_deg)
    refine ⟨htot, ?_⟩
    simpa using Sys.add 1 1 ha_der hs_der (by simpa using htot)

theorem IsAlgProofSys.rad_two_pow {σ R : Type*} [CommRing R]
    {Der : Set (MvPolynomial σ R) → MvPolynomial σ R → ℕ → Prop} (Sys : IsAlgProofSys Der)
    {S : Set (MvPolynomial σ R)} {q : MvPolynomial σ R} {dq d : ℕ}
    (hq_deg : q.totalDegree ≤ dq) :
    ∀ e : ℕ, 2 ^ e * dq ≤ d → Der S (q ^ (2 ^ e)) d → Der S q d := by
  intro e
  induction e with
  | zero =>
    intro _ h
    simpa using h
  | succ e ih =>
    intro hle hpow
    have hsq : q ^ (2 ^ (e + 1)) = (q ^ (2 ^ e)) ^ 2 := by
      rw [pow_succ, pow_mul]
    rw [hsq] at hpow
    have hpow_le : 2 ^ e * dq ≤ d :=
      (Nat.mul_le_mul_right dq (Nat.pow_le_pow_right (by decide) (Nat.le_succ e))).trans hle
    have hmid_deg : (q ^ (2 ^ e)).totalDegree ≤ d :=
      (totalDegree_pow q (2 ^ e)).trans ((Nat.mul_le_mul_left (2 ^ e) hq_deg).trans hpow_le)
    exact ih hpow_le (Sys.rad hpow hmid_deg)

/-! ### 2. Concrete Instances: `PCRadDerivable` and `PCPlusDerivable (· ∪ boolAxiomSet)` -/

private theorem pcradDerivable_mul_left_deg {σ R : Type*} [CommRing R]
    {S : Set (MvPolynomial σ R)} {p : MvPolynomial σ R} {dp dq d : ℕ}
    (hp : PCRadDerivable S p d) (hdp : p.totalDegree ≤ dp)
    (q : MvPolynomial σ R) (hdq : q.totalDegree ≤ dq) (hd : dq + dp ≤ d) :
    PCRadDerivable S (q * p) d := by
  obtain ⟨ls₀, hls₀, hm₀, hd₀⟩ := hp
  have h1 : PCRDerivable {p} p dp :=
    ⟨[p], .ax .nil (Set.mem_singleton p), List.mem_cons_self, by simpa using hdp⟩
  obtain ⟨ls₁, hls₁, hm₁, hd₁⟩ := pcrDerivable_mul_left h1 q
  have hdeg₁ : proofDegree ls₁ ≤ d := by
    refine hd₁.trans (max_le (by omega) ?_)
    have := Nat.add_le_add hdq hdp
    omega
  have hrad₁ : PCRadDerivable {p} (q * p) d := ⟨ls₁, hls₁.toPCRad, hm₁, hdeg₁⟩
  have htrans := pcradDerivable_trans (F := S) (G := {p}) (d₁ := d) (d₂ := d)
    (fun r hr ↦ by rw [Set.mem_singleton_iff.mp hr]; exact ⟨ls₀, hls₀, hm₀, hd₀⟩) hrad₁
  simpa using htrans

private theorem pcPlusDerivable_mul_left_deg {σ R : Type*} [CommRing R]
    {S : Set (MvPolynomial σ R)} {p : MvPolynomial σ R} {dp dq d : ℕ}
    (hp : PCPlusDerivable S p d) (hdp : p.totalDegree ≤ dp)
    (q : MvPolynomial σ R) (hdq : q.totalDegree ≤ dq) (hd : dq + dp ≤ d) :
    PCPlusDerivable S (q * p) d := by
  obtain ⟨ls₀, hls₀, hm₀, hd₀⟩ := hp
  have h1 : PCRDerivable {p} p dp :=
    ⟨[p], .ax .nil (Set.mem_singleton p), List.mem_cons_self, by simpa using hdp⟩
  obtain ⟨ls₁, hls₁, hm₁, hd₁⟩ := pcrDerivable_mul_left h1 q
  have hdeg₁ : proofDegree ls₁ ≤ d := by
    refine hd₁.trans (max_le (by omega) ?_)
    have := Nat.add_le_add hdq hdp
    omega
  have hpcp₁ : PCPlusDerivable {p} (q * p) d := ⟨ls₁, hls₁.toPCRad.toPCPlus, hm₁, hdeg₁⟩
  have htrans := pcPlusDerivable_trans (F := S) (G := {p}) (d₁ := d) (d₂ := d)
    (fun r hr ↦ by rw [Set.mem_singleton_iff.mp hr]; exact ⟨ls₀, hls₀, hm₀, hd₀⟩) hpcp₁
  simpa using htrans

/-- `PCRadDerivable` over any commutative ring `R` forms an `IsAlgProofSys`. -/
theorem isAlgProofSys_pcrad {σ R : Type*} [CommRing R] :
    IsAlgProofSys (PCRadDerivable (σ := σ) (R := R)) where
  zero _ _ := ⟨[0], .zero .nil, List.mem_cons_self, by simp⟩
  ax hp hdeg := ⟨[_], .ax .nil hp, List.mem_cons_self, by simpa using hdeg⟩
  mono hST hd := fun ⟨ls, hls, hm, hdl⟩ ↦ ⟨ls, hls.mono hST, hm, hdl.trans hd⟩
  add a b := fun ⟨ls₁, h₁, hm₁, hd₁⟩ ⟨ls₂, h₂, hm₂, hd₂⟩ hdeg ↦
    ⟨_ :: (ls₁ ++ ls₂),
      .add a b (h₁.append h₂) (List.mem_append_left _ hm₁) (List.mem_append_right _ hm₂),
      List.mem_cons_self,
      by rw [proofDegree_cons, proofDegree_append]; exact max_le hdeg (max_le hd₁ hd₂)⟩
  mulVar v := fun ⟨ls, h, hm, hd⟩ hdeg ↦
    ⟨_ :: ls, .mulVar v h hm, List.mem_cons_self,
      by rw [proofDegree_cons]; exact max_le hdeg hd⟩
  rad := fun ⟨ls, h, hm, hd⟩ hdeg ↦
    ⟨_ :: ls, .rad h hm, List.mem_cons_self,
      by rw [proofDegree_cons]; exact max_le hdeg hd⟩
  trans_set {S T p d₁ d₂} := fun ⟨ls, hls, hp, hd₁⟩ hT ↦ by
    suffices h_ind : ∀ {l}, PCRadProof (S ∪ T) l → proofDegree l ≤ d₁ →
        ∃ l', PCRadProof S l' ∧ (∀ r ∈ l, r ∈ l') ∧ proofDegree l' ≤ max d₁ d₂ by
      obtain ⟨l', hl', hsub, hd'⟩ := h_ind hls hd₁
      exact ⟨l', hl', hsub p hp, hd'⟩
    intro l hl hdl
    induction hl with
    | nil => exact ⟨[], .nil, by simp, Nat.zero_le _⟩
    | zero _ ih =>
      rw [proofDegree_cons, max_le_iff] at hdl
      obtain ⟨l', hl', hsub, hd'⟩ := ih hdl.2
      exact ⟨0 :: l', .zero hl', List.forall_mem_cons.mpr ⟨List.mem_cons_self,
        fun r hr ↦ List.mem_cons_of_mem _ (hsub r hr)⟩, max_le (by simp) hd'⟩
    | @ax _ r _ hr ih =>
      rw [proofDegree_cons, max_le_iff] at hdl
      obtain ⟨l', hl', hsub, hd'⟩ := ih hdl.2
      rcases hr with hrS | hrT
      · exact ⟨r :: l', .ax hl' hrS, List.forall_mem_cons.mpr ⟨List.mem_cons_self,
          fun s hs ↦ List.mem_cons_of_mem _ (hsub s hs)⟩,
          max_le (hdl.1.trans (le_max_left _ _)) hd'⟩
      · obtain ⟨lt, hlt, hrt, hdt⟩ := hT r hrT
        refine ⟨lt ++ l', hlt.append hl', List.forall_mem_cons.mpr
          ⟨List.mem_append_left _ hrt, fun s hs ↦ List.mem_append_right _ (hsub s hs)⟩, ?_⟩
        rw [proofDegree_append]
        exact max_le (hdt.trans (le_max_right _ _)) hd'
    | add a b _ hp₁ hp₂ ih =>
      rw [proofDegree_cons, max_le_iff] at hdl
      obtain ⟨l', hl', hsub, hd'⟩ := ih hdl.2
      exact ⟨_ :: l', .add a b hl' (hsub _ hp₁) (hsub _ hp₂),
        List.forall_mem_cons.mpr ⟨List.mem_cons_self,
          fun s hs ↦ List.mem_cons_of_mem _ (hsub s hs)⟩,
        max_le (hdl.1.trans (le_max_left _ _)) hd'⟩
    | mulVar v _ hp₁ ih =>
      rw [proofDegree_cons, max_le_iff] at hdl
      obtain ⟨l', hl', hsub, hd'⟩ := ih hdl.2
      exact ⟨_ :: l', .mulVar v hl' (hsub _ hp₁),
        List.forall_mem_cons.mpr ⟨List.mem_cons_self,
          fun s hs ↦ List.mem_cons_of_mem _ (hsub s hs)⟩,
        max_le (hdl.1.trans (le_max_left _ _)) hd'⟩
    | rad _ hp2 ih =>
      rw [proofDegree_cons, max_le_iff] at hdl
      obtain ⟨l', hl', hsub, hd'⟩ := ih hdl.2
      exact ⟨_ :: l', .rad hl' (hsub _ hp2),
        List.forall_mem_cons.mpr ⟨List.mem_cons_self,
          fun s hs ↦ List.mem_cons_of_mem _ (hsub s hs)⟩,
        max_le (hdl.1.trans (le_max_left _ _)) hd'⟩
  scale_set {S p q d dq} := fun ⟨ls, hls, hp, hd⟩ hdq ↦ by
    let D := 2 * dq + 2 * d
    suffices h_ind : ∀ {l}, PCRadProof S l → proofDegree l ≤ d →
        ∀ r ∈ l, PCRadDerivable (eqSetMul {q} S) (q * r) D by
      exact h_ind hls hd p hp
    intro l hl hdl
    induction hl with
    | nil => simp
    | zero _ ih =>
      rw [proofDegree_cons, max_le_iff] at hdl
      refine List.forall_mem_cons.mpr ⟨?_, ih hdl.2⟩
      rw [mul_zero]
      exact ⟨[0], .zero .nil, List.mem_cons_self, by simp⟩
    | @ax _ r _ hr ih =>
      rw [proofDegree_cons, max_le_iff] at hdl
      refine List.forall_mem_cons.mpr ⟨?_, ih hdl.2⟩
      refine ⟨[q * r], .ax .nil ⟨q, rfl, r, hr, rfl⟩, List.mem_cons_self, ?_⟩
      have hqr : (q * r).totalDegree ≤ D :=
        (totalDegree_mul q r).trans (by have := Nat.add_le_add hdq hdl.1; omega)
      simpa using hqr
    | @add _ p₁ p₂ a b _ hp₁ hp₂ ih =>
      rw [proofDegree_cons, max_le_iff] at hdl
      refine List.forall_mem_cons.mpr ⟨?_, ih hdl.2⟩
      obtain ⟨l₁, hl₁, hm₁, hd₁⟩ := ih hdl.2 p₁ hp₁
      obtain ⟨l₂, hl₂, hm₂, hd₂⟩ := ih hdl.2 p₂ hp₂
      have heq : q * (C a * p₁ + C b * p₂) = C a * (q * p₁) + C b * (q * p₂) := by ring
      have hdeg : (q * (C a * p₁ + C b * p₂)).totalDegree ≤ D :=
        (totalDegree_mul _ _).trans (by have := Nat.add_le_add hdq hdl.1; omega)
      refine ⟨(q * (C a * p₁ + C b * p₂)) :: (l₁ ++ l₂),
        heq ▸ .add a b (hl₁.append hl₂) (List.mem_append_left _ hm₁)
          (List.mem_append_right _ hm₂),
        List.mem_cons_self, ?_⟩
      rw [proofDegree_cons, proofDegree_append]
      exact max_le hdeg (max_le hd₁ hd₂)
    | @mulVar _ p₁ v _ hp₁ ih =>
      rw [proofDegree_cons, max_le_iff] at hdl
      refine List.forall_mem_cons.mpr ⟨?_, ih hdl.2⟩
      by_cases hp₁0 : p₁ = 0
      · subst hp₁0
        simp only [mul_zero]
        exact ⟨[0], .zero .nil, List.mem_cons_self, by simp⟩
      · obtain ⟨l₁, hl₁, hm₁, hd₁⟩ := ih hdl.2 p₁ hp₁
        have heq : q * (X v * p₁) = X v * (q * p₁) := by ring
        have hdeg : (q * (X v * p₁)).totalDegree ≤ D :=
          (totalDegree_mul _ _).trans (by have := Nat.add_le_add hdq hdl.1; omega)
        refine ⟨(q * (X v * p₁)) :: l₁, heq ▸ .mulVar v hl₁ hm₁, List.mem_cons_self, ?_⟩
        rw [proofDegree_cons]
        exact max_le hdeg hd₁
    | @rad _ p₁ _ hp2 ih =>
      rw [proofDegree_cons, max_le_iff] at hdl
      refine List.forall_mem_cons.mpr ⟨?_, ih hdl.2⟩
      have hsq_deg : (p₁ ^ 2).totalDegree ≤ d := proofDegree_le_iff.mp hdl.2 _ hp2
      have hih := ih hdl.2 (p₁ ^ 2) hp2
      have hqp2_deg : (q * p₁ ^ 2).totalDegree ≤ dq + d :=
        (totalDegree_mul _ _).trans (Nat.add_le_add hdq hsq_deg)
      have hmul := pcradDerivable_mul_left_deg hih hqp2_deg q hdq (by omega)
      have hsq_eq : q * (q * p₁ ^ 2) = (q * p₁) ^ 2 := by ring
      rw [hsq_eq] at hmul
      obtain ⟨l', hl', hm', hd'⟩ := hmul
      have hqp₁_deg : (q * p₁).totalDegree ≤ D :=
        (totalDegree_mul _ _).trans (by have := Nat.add_le_add hdq hdl.1; omega)
      refine ⟨(q * p₁) :: l', .rad hl' hm', List.mem_cons_self, ?_⟩
      rw [proofDegree_cons]
      exact max_le hqp₁_deg hd'

/-- `PCPlusDerivable (S ∪ boolAxiomSet σ R)` over any commutative ring `R` forms an
`IsAlgProofSys`. -/
theorem isAlgProofSys_pcPlusBool {σ R : Type*} [CommRing R] :
    IsAlgProofSys (fun S p d ↦ PCPlusDerivable (S ∪ boolAxiomSet σ R) p d) where
  zero _ _ := ⟨[0], .zero .nil, List.mem_cons_self, by simp⟩
  ax hp hdeg := ⟨[_], .ax .nil (Or.inl hp), List.mem_cons_self, by simpa using hdeg⟩
  mono hST hd := fun ⟨ls, hls, hm, hdl⟩ ↦
    ⟨ls, hls.mono (Set.union_subset_union_left _ hST), hm, hdl.trans hd⟩
  add a b := fun ⟨ls₁, h₁, hm₁, hd₁⟩ ⟨ls₂, h₂, hm₂, hd₂⟩ hdeg ↦
    ⟨_ :: (ls₁ ++ ls₂),
      .add a b (h₁.append h₂) (List.mem_append_left _ hm₁) (List.mem_append_right _ hm₂),
      List.mem_cons_self,
      by rw [proofDegree_cons, proofDegree_append]; exact max_le hdeg (max_le hd₁ hd₂)⟩
  mulVar v := fun ⟨ls, h, hm, hd⟩ hdeg ↦
    ⟨_ :: ls, .mulVar v h hm, List.mem_cons_self,
      by rw [proofDegree_cons]; exact max_le hdeg hd⟩
  rad := fun ⟨ls, h, hm, hd⟩ hdeg ↦
    ⟨_ :: ls, .rad h hm, List.mem_cons_self,
      by rw [proofDegree_cons]; exact max_le hdeg hd⟩
  trans_set {S T p d₁ d₂} := fun ⟨ls, hls, hp, hd₁⟩ hT ↦ by
    suffices h_ind : ∀ {l}, PCPlusProof ((S ∪ T) ∪ boolAxiomSet σ R) l → proofDegree l ≤ d₁ →
        ∃ l', PCPlusProof (S ∪ boolAxiomSet σ R) l' ∧ (∀ r ∈ l, r ∈ l') ∧
          proofDegree l' ≤ max d₁ d₂ by
      obtain ⟨l', hl', hsub, hd'⟩ := h_ind hls hd₁
      exact ⟨l', hl', hsub p hp, hd'⟩
    intro l hl hdl
    induction hl with
    | nil => exact ⟨[], .nil, by simp, Nat.zero_le _⟩
    | zero _ ih =>
      rw [proofDegree_cons, max_le_iff] at hdl
      obtain ⟨l', hl', hsub, hd'⟩ := ih hdl.2
      exact ⟨0 :: l', .zero hl', List.forall_mem_cons.mpr ⟨List.mem_cons_self,
        fun r hr ↦ List.mem_cons_of_mem _ (hsub r hr)⟩, max_le (by simp) hd'⟩
    | @ax _ r _ hr ih =>
      rw [proofDegree_cons, max_le_iff] at hdl
      obtain ⟨l', hl', hsub, hd'⟩ := ih hdl.2
      rcases hr with (hrS | hrT) | hrB
      · exact ⟨r :: l', .ax hl' (Or.inl hrS), List.forall_mem_cons.mpr ⟨List.mem_cons_self,
          fun s hs ↦ List.mem_cons_of_mem _ (hsub s hs)⟩,
          max_le (hdl.1.trans (le_max_left _ _)) hd'⟩
      · obtain ⟨lt, hlt, hrt, hdt⟩ := hT r hrT
        refine ⟨lt ++ l', hlt.append hl', List.forall_mem_cons.mpr
          ⟨List.mem_append_left _ hrt, fun s hs ↦ List.mem_append_right _ (hsub s hs)⟩, ?_⟩
        rw [proofDegree_append]
        exact max_le (hdt.trans (le_max_right _ _)) hd'
      · exact ⟨r :: l', .ax hl' (Or.inr hrB), List.forall_mem_cons.mpr ⟨List.mem_cons_self,
          fun s hs ↦ List.mem_cons_of_mem _ (hsub s hs)⟩,
          max_le (hdl.1.trans (le_max_left _ _)) hd'⟩
    | add a b _ hp₁ hp₂ ih =>
      rw [proofDegree_cons, max_le_iff] at hdl
      obtain ⟨l', hl', hsub, hd'⟩ := ih hdl.2
      exact ⟨_ :: l', .add a b hl' (hsub _ hp₁) (hsub _ hp₂),
        List.forall_mem_cons.mpr ⟨List.mem_cons_self,
          fun s hs ↦ List.mem_cons_of_mem _ (hsub s hs)⟩,
        max_le (hdl.1.trans (le_max_left _ _)) hd'⟩
    | mulVar v _ hp₁ ih =>
      rw [proofDegree_cons, max_le_iff] at hdl
      obtain ⟨l', hl', hsub, hd'⟩ := ih hdl.2
      exact ⟨_ :: l', .mulVar v hl' (hsub _ hp₁),
        List.forall_mem_cons.mpr ⟨List.mem_cons_self,
          fun s hs ↦ List.mem_cons_of_mem _ (hsub s hs)⟩,
        max_le (hdl.1.trans (le_max_left _ _)) hd'⟩
    | rad _ hp2 ih =>
      rw [proofDegree_cons, max_le_iff] at hdl
      obtain ⟨l', hl', hsub, hd'⟩ := ih hdl.2
      exact ⟨_ :: l', .rad hl' (hsub _ hp2),
        List.forall_mem_cons.mpr ⟨List.mem_cons_self,
          fun s hs ↦ List.mem_cons_of_mem _ (hsub s hs)⟩,
        max_le (hdl.1.trans (le_max_left _ _)) hd'⟩
    | sos qs _ hsos ih =>
      rw [proofDegree_cons, max_le_iff] at hdl
      obtain ⟨l', hl', hsub, hd'⟩ := ih hdl.2
      exact ⟨_ :: l', .sos qs hl' (hsub _ hsos),
        List.forall_mem_cons.mpr ⟨List.mem_cons_self,
          fun s hs ↦ List.mem_cons_of_mem _ (hsub s hs)⟩,
        max_le (hdl.1.trans (le_max_left _ _)) hd'⟩
  scale_set {S p q d dq} := fun ⟨ls, hls, hp, hd⟩ hdq ↦ by
    let D := 2 * dq + 2 * d
    let T := eqSetMul {q} S ∪ boolAxiomSet σ R
    suffices h_ind : ∀ {l}, PCPlusProof (S ∪ boolAxiomSet σ R) l → proofDegree l ≤ d →
        ∀ r ∈ l, PCPlusDerivable T (q * r) D by
      exact h_ind hls hd p hp
    intro l hl hdl
    induction hl with
    | nil => simp
    | zero _ ih =>
      rw [proofDegree_cons, max_le_iff] at hdl
      refine List.forall_mem_cons.mpr ⟨?_, ih hdl.2⟩
      rw [mul_zero]
      exact ⟨[0], .zero .nil, List.mem_cons_self, by simp⟩
    | @ax _ r _ hr ih =>
      rw [proofDegree_cons, max_le_iff] at hdl
      refine List.forall_mem_cons.mpr ⟨?_, ih hdl.2⟩
      rcases hr with hrS | hrB
      · refine ⟨[q * r], .ax .nil (Or.inl ⟨q, rfl, r, hrS, rfl⟩), List.mem_cons_self, ?_⟩
        have hqr : (q * r).totalDegree ≤ D :=
          (totalDegree_mul q r).trans (by have := Nat.add_le_add hdq hdl.1; omega)
        simpa using hqr
      · have hr_der : PCPlusDerivable T r D :=
          ⟨[r], .ax .nil (Or.inr hrB), List.mem_cons_self, by simpa using hdl.1.trans (by omega)⟩
        exact pcPlusDerivable_mul_left_deg hr_der hdl.1 q hdq (by omega)
    | @add _ p₁ p₂ a b _ hp₁ hp₂ ih =>
      rw [proofDegree_cons, max_le_iff] at hdl
      refine List.forall_mem_cons.mpr ⟨?_, ih hdl.2⟩
      obtain ⟨l₁, hl₁, hm₁, hd₁⟩ := ih hdl.2 p₁ hp₁
      obtain ⟨l₂, hl₂, hm₂, hd₂⟩ := ih hdl.2 p₂ hp₂
      have heq : q * (C a * p₁ + C b * p₂) = C a * (q * p₁) + C b * (q * p₂) := by ring
      have hdeg : (q * (C a * p₁ + C b * p₂)).totalDegree ≤ D :=
        (totalDegree_mul _ _).trans (by have := Nat.add_le_add hdq hdl.1; omega)
      refine ⟨(q * (C a * p₁ + C b * p₂)) :: (l₁ ++ l₂),
        heq ▸ .add a b (hl₁.append hl₂) (List.mem_append_left _ hm₁)
          (List.mem_append_right _ hm₂),
        List.mem_cons_self, ?_⟩
      rw [proofDegree_cons, proofDegree_append]
      exact max_le hdeg (max_le hd₁ hd₂)
    | @mulVar _ p₁ v _ hp₁ ih =>
      rw [proofDegree_cons, max_le_iff] at hdl
      refine List.forall_mem_cons.mpr ⟨?_, ih hdl.2⟩
      by_cases hp₁0 : p₁ = 0
      · subst hp₁0
        simp only [mul_zero]
        exact ⟨[0], .zero .nil, List.mem_cons_self, by simp⟩
      · obtain ⟨l₁, hl₁, hm₁, hd₁⟩ := ih hdl.2 p₁ hp₁
        have heq : q * (X v * p₁) = X v * (q * p₁) := by ring
        have hdeg : (q * (X v * p₁)).totalDegree ≤ D :=
          (totalDegree_mul _ _).trans (by have := Nat.add_le_add hdq hdl.1; omega)
        refine ⟨(q * (X v * p₁)) :: l₁, heq ▸ .mulVar v hl₁ hm₁, List.mem_cons_self, ?_⟩
        rw [proofDegree_cons]
        exact max_le hdeg hd₁
    | @rad _ p₁ _ hp2 ih =>
      rw [proofDegree_cons, max_le_iff] at hdl
      refine List.forall_mem_cons.mpr ⟨?_, ih hdl.2⟩
      have hsq_deg : (p₁ ^ 2).totalDegree ≤ d := proofDegree_le_iff.mp hdl.2 _ hp2
      have hih := ih hdl.2 (p₁ ^ 2) hp2
      have hqp2_deg : (q * p₁ ^ 2).totalDegree ≤ dq + d :=
        (totalDegree_mul _ _).trans (Nat.add_le_add hdq hsq_deg)
      have hmul := pcPlusDerivable_mul_left_deg hih hqp2_deg q hdq (by omega)
      have hsq_eq : q * (q * p₁ ^ 2) = (q * p₁) ^ 2 := by ring
      rw [hsq_eq] at hmul
      obtain ⟨l', hl', hm', hd'⟩ := hmul
      have hqp₁_deg : (q * p₁).totalDegree ≤ D :=
        (totalDegree_mul _ _).trans (by have := Nat.add_le_add hdq hdl.1; omega)
      refine ⟨(q * p₁) :: l', .rad hl' hm', List.mem_cons_self, ?_⟩
      rw [proofDegree_cons]
      exact max_le hqp₁_deg hd'
    | @sos _ f qs _ hsos ih =>
      rw [proofDegree_cons, max_le_iff] at hdl
      refine List.forall_mem_cons.mpr ⟨?_, ih hdl.2⟩
      let rk := f ^ 2 + (qs.map fun g ↦ g ^ 2).sum
      have hrk_deg : rk.totalDegree ≤ d := proofDegree_le_iff.mp hdl.2 _ hsos
      have hih := ih hdl.2 rk hsos
      have hqrk_deg : (q * rk).totalDegree ≤ dq + d :=
        (totalDegree_mul _ _).trans (Nat.add_le_add hdq hrk_deg)
      have hmul := pcPlusDerivable_mul_left_deg hih hqrk_deg q hdq (by omega)
      have hlist_sq : ∀ lq : List (MvPolynomial σ R),
          q * (q * (lq.map fun g ↦ g ^ 2).sum) =
            ((lq.map fun g ↦ q * g).map fun u ↦ u ^ 2).sum := by
        intro lq
        rw [List.map_map]
        induction lq with
        | nil => simp
        | cons g lq ihq =>
          simp only [List.map_cons, List.sum_cons, Function.comp_apply]
          rw [mul_add, mul_add, ihq]
          congr 1
          ring
      have hsos_eq : q * (q * rk) =
          (q * f) ^ 2 + ((qs.map fun g ↦ q * g).map fun u ↦ u ^ 2).sum := by
        dsimp [rk]
        rw [mul_add, mul_add, hlist_sq qs]
        congr 1
        ring
      rw [hsos_eq] at hmul
      obtain ⟨l₁, hl₁, hm₁, hd₁⟩ := hmul
      have hqf_sq_deg : ((q * f) ^ 2).totalDegree ≤ 2 * dq + d := by
        have hrew : (q * f) ^ 2 = q ^ 2 * f ^ 2 := by ring
        rw [hrew]
        refine (totalDegree_mul _ _).trans (Nat.add_le_add ?_ hdl.1)
        exact (totalDegree_pow q 2).trans (Nat.mul_le_mul_left 2 hdq)
      have hstep_sos : PCPlusDerivable T ((q * f) ^ 2) D :=
        ⟨(q * f) ^ 2 :: l₁, .sos (qs.map fun g ↦ q * g) hl₁ hm₁, List.mem_cons_self,
          by rw [proofDegree_cons]; exact max_le (hqf_sq_deg.trans (by omega)) hd₁⟩
      have hmul_f2 := pcPlusDerivable_mul_left_deg hstep_sos hqf_sq_deg (f ^ 2) hdl.1 (by omega)
      have hrad_eq : f ^ 2 * (q * f) ^ 2 = (q * f ^ 2) ^ 2 := by ring
      rw [hrad_eq] at hmul_f2
      obtain ⟨l₂, hl₂, hm₂, hd₂⟩ := hmul_f2
      have hqf2_deg : (q * f ^ 2).totalDegree ≤ D :=
        (totalDegree_mul _ _).trans (by have := Nat.add_le_add hdq hdl.1; omega)
      exact ⟨(q * f ^ 2) :: l₂, .rad hl₂ hm₂, List.mem_cons_self,
        by rw [proofDegree_cons]; exact max_le hqf2_deg hd₂⟩

end Papers.arxiv_2105_07531
