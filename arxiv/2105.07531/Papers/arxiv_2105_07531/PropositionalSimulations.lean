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

public import Mathlib.Algebra.CharP.Lemmas
public import Papers.arxiv_2105_07531.PropositionalSystems

import CslibFrontier.Foundations.BooleanAnalysis.AffineDegree
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Analysis.Real.Sqrt

/-!
# Degree Simulations and Lower Bounds Among Algebraic Proof Systems (§2.4 of `arXiv:2105.07531`)

This module formalizes Section 2.4 (`sec:simulations`, lines 908--1151 of `BA-SoS-full-version.tex`)
of *First-Order Reasoning and Efficient Semi-Algebraic Proofs* (`arXiv:2105.07531`) by Fedor Part,
Neil Thapen, and Iddo Tzameret, proving the Frobenius positive-characteristic simulation, the
characteristic-$0$ radical lower bound, and the constant-degree equivalence between $\mathsf{SoS +
Bool}$ and $\mathsf{PC}^{+}$. All results are proved under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2105_07531.Simulates`, `Papers.arxiv_2105_07531.SimEquiv`: constant-degree
  simulation and equivalence between propositional refutation systems.
* `Papers.arxiv_2105_07531.radLBLinearPoly`: linear polynomial $1 + \sum_{i=1}^n x_i$ of
  Proposition `prop:radLB`.

## Main results

* `Papers.arxiv_2105_07531.pcr_bool_simEquiv_pcrad_bool_of_charP`,
  `Papers.arxiv_2105_07531.pcr_bool_simEquiv_pcrad_bool_of_ringChar_pos`: Proposition
  `pro:pcas_positive_char`.
* `Papers.arxiv_2105_07531.pcr_degree_lower_bound_of_charZero`: Proposition `prop:radLB`.
* `Papers.arxiv_2105_07531.pcPlusNoRad_refutable_of_sosRefutable`: Proposition `pro:sos_to_pcp`.
* `Papers.arxiv_2105_07531.totalDegree_le_sum_sq`: degree non-cancellation for sums of squares
  over strictly ordered commutative rings.
* `Papers.arxiv_2105_07531.sosBool_approx_simulates_pcPlus`: Lemma `lem:sos_simulates_pcp`.
* `Papers.arxiv_2105_07531.sosBool_retrieve_refutation`,
  `Papers.arxiv_2105_07531.sosBool_simulates_pcPlus`,
  `Papers.arxiv_2105_07531.sosBool_simEquiv_pcPlus_bool`: Theorem `thm:pcPSoSsim` and the
  introductory equivalence theorem (`BA-SoS-full-version.tex:350-353`).
-/

public section

namespace Papers.arxiv_2105_07531

open MvPolynomial

section Simulations

variable {σ : Type*}

/-- Constant-degree simulation $P \ge Q$ between refutation systems
(`BA-SoS-full-version.tex:911-918`). -/
@[expose] def Simulates {R : Type*} [CommRing R]
    (P Q : Set (MvPolynomial σ R) → ℕ → Prop) : Prop :=
  ∃ f : ℕ → ℕ, ∀ (d : ℕ) (S : Set (MvPolynomial σ R)), Q S d → P S (f d)

/-- Constant-degree equivalence $P \equiv Q$ (`BA-SoS-full-version.tex:919-920`). -/
@[expose] def SimEquiv {R : Type*} [CommRing R]
    (P Q : Set (MvPolynomial σ R) → ℕ → Prop) : Prop :=
  Simulates P Q ∧ Simulates Q P

/-- Trivial simulation $\mathsf{PC}_{\mathcal{R}} \le \mathsf{PC}^{\mathrm{rad}}_{\mathcal{R}}$
(`BA-SoS-full-version.tex:924-926`). -/
theorem pcrad_simulates_pcr {R : Type*} [CommRing R] :
    Simulates (PCRadRefutable (σ := σ) (R := R)) (PCRRefutable (σ := σ) (R := R)) :=
  ⟨id, fun _ _ ⟨ls, hls, h1, hd⟩ ↦ ⟨ls, hls.toPCRad, h1, hd⟩⟩

/-- Trivial simulation $\mathsf{PC}^{\mathrm{rad}}_{\mathcal{R}} \le \mathsf{PC}^{+}_{\mathcal{R}}$
(`BA-SoS-full-version.tex:926-928`). -/
theorem pcPlus_simulates_pcrad {R : Type*} [CommRing R] :
    Simulates (PCPlusRefutable (σ := σ) (R := R)) (PCRadRefutable (σ := σ) (R := R)) :=
  ⟨id, fun _ _ ⟨ls, hls, h1, hd⟩ ↦ ⟨ls, hls.toPCPlus, h1, hd⟩⟩

/-! ### Proposition `pro:pcas_positive_char` (Positive Characteristic) -/

theorem totalDegree_X_le {R : Type*} [CommSemiring R] (v : σ) :
    (X v : MvPolynomial σ R).totalDegree ≤ 1 := by
  rw [X]
  exact (totalDegree_monomial_le _ _).trans (by simp)

private theorem totalDegree_map_le {R S : Type*} [CommSemiring R] [CommSemiring S]
    (g : R →+* S) (f : MvPolynomial σ R) :
    (MvPolynomial.map g f).totalDegree ≤ f.totalDegree := by
  classical
  rw [totalDegree]
  refine Finset.sup_le fun m hm ↦ ?_
  rw [mem_support_iff, coeff_map] at hm
  exact le_totalDegree (mem_support_iff.mpr fun h0 ↦ hm (by rw [h0, map_zero]))

/-- Helper: in `PCRProof` with `boolAxiomSet`, derive `X v ^ k - X v` for `k ≥ 1` in degree
`max 2 k`. -/
private theorem pcr_pow_sub_X_bool {R : Type*} [CommRing R] (S : Set (MvPolynomial σ R))
    (v : σ) : ∀ k ≥ 1,
      PCRDerivable (S ∪ boolAxiomSet σ R) (X v ^ k - X v) (max 2 k) := by
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · simp only [Nat.zero_add, pow_one, sub_self]
      exact ⟨[0], .zero .nil, List.mem_cons_self, by simp⟩
    · obtain ⟨ls₁, hls₁, hm₁, hd₁⟩ := ih hk_pos
      have hmul : PCRDerivable (S ∪ boolAxiomSet σ R) (X v * (X v ^ k - X v))
          (max (max 2 k) (k + 1)) := by
        refine ⟨(X v * (X v ^ k - X v)) :: ls₁, .mulVar v hls₁ hm₁, List.mem_cons_self, ?_⟩
        rw [proofDegree_cons, max_le_iff]
        refine ⟨?_, hd₁.trans (le_max_left _ _)⟩
        refine (totalDegree_mul _ _).trans ?_
        have hsub_deg : (X v ^ k - X v : MvPolynomial σ R).totalDegree ≤ k := by
          refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
          · exact (totalDegree_pow _ _).trans
              ((Nat.mul_le_mul_left k (totalDegree_X_le v)).trans (by omega))
          · exact (totalDegree_X_le v).trans hk_pos
        exact (Nat.add_le_add (totalDegree_X_le v) hsub_deg).trans
          (by rw [Nat.add_comm]; exact le_max_right _ _)
      obtain ⟨ls₂, hls₂, hm₂, hd₂⟩ := hmul
      have hax : X v ^ 2 - X v ∈ S ∪ boolAxiomSet σ R := Or.inr ⟨v, rfl⟩
      have hlin_eq : X v ^ (k + 1) - X v =
          C (1 : R) * (X v * (X v ^ k - X v)) + C (1 : R) * (X v ^ 2 - X v) := by
        rw [map_one]
        ring
      let ls₃ := (X v ^ 2 - X v) :: ls₂
      have hls₃ : PCRProof (S ∪ boolAxiomSet σ R) ls₃ := .ax hls₂ hax
      refine ⟨(X v ^ (k + 1) - X v) :: ls₃,
        hlin_eq ▸ .add 1 1 hls₃ (List.mem_cons_of_mem _ hm₂) List.mem_cons_self,
        List.mem_cons_self, ?_⟩
      have hb_deg : (X v ^ 2 - X v : MvPolynomial σ R).totalDegree ≤ 2 :=
        Cslib.Logic.PL.Algebraic.totalDegree_boolAxiom_le v
      have ht_deg : (X v ^ (k + 1) - X v : MvPolynomial σ R).totalDegree ≤ max 2 (k + 1) := by
        refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
        · exact (totalDegree_pow _ _).trans
            ((Nat.mul_le_mul_left (k + 1) (totalDegree_X_le v)).trans (by omega))
        · exact (totalDegree_X_le v).trans (by omega)
      rw [proofDegree_cons, proofDegree_cons]
      refine max_le ht_deg (max_le (hb_deg.trans (le_max_left _ _)) (hd₂.trans ?_))
      omega

/-- Helper: over `[CommRing R] [CharP R p] [Fact p.Prime]`, for any polynomial `h` of total degree
`≤ d`, `h ^ p - MvPolynomial.map (frobenius R p) h` is derivable from `S ∪ boolAxiomSet σ R` in
degree `max 2 (p * d)`. -/
private theorem pcr_pow_char_sub_map_frobenius {R : Type*} [CommRing R] (p : ℕ)
    [hp : Fact p.Prime] [CharP R p] (S : Set (MvPolynomial σ R))
    (h : MvPolynomial σ R) {d : ℕ} (hd : h.totalDegree ≤ d) :
    PCRDerivable (S ∪ boolAxiomSet σ R) (h ^ p - MvPolynomial.map (frobenius R p) h)
      (max 2 (p * d)) := by
  classical
  have hp_pos : 0 < p := hp.out.pos
  have hmon : ∀ (m : σ →₀ ℕ) (c : R),
      PCRDerivable (S ∪ boolAxiomSet σ R)
        ((monomial m c) ^ p - MvPolynomial.map (frobenius R p) (monomial m c))
        (max 2 (p * m.degree)) := by
    intro m
    induction m using Finsupp.induction with
    | zero =>
      intro c
      have heq : (monomial 0 c : MvPolynomial σ R) ^ p -
          MvPolynomial.map (frobenius R p) (monomial 0 c) = 0 := by
        simp [frobenius_def, map_pow]
      rw [heq]
      exact ⟨[0], .zero .nil, List.mem_cons_self, by simp⟩
    | @single_add v e m _ he0 ih =>
      intro c
      have he_pos : 1 ≤ e := Nat.one_le_iff_ne_zero.mpr he0
      have hpe_pos : 1 ≤ p * e := Nat.mul_pos hp_pos he_pos
      have hv_red : PCRDerivable (S ∪ boolAxiomSet σ R) (X v ^ (p * e) - X v ^ e)
          (max 2 (p * e)) := by
        have h1 := pcr_pow_sub_X_bool S v (p * e) hpe_pos
        have h2 := pcr_pow_sub_X_bool S v e he_pos
        have hd_sub := pcrDerivable_sub h1 h2
        have hdiff_eq : (X v ^ (p * e) - X v : MvPolynomial σ R) - (X v ^ e - X v) =
            X v ^ (p * e) - X v ^ e := by ring
        rw [hdiff_eq] at hd_sub
        obtain ⟨ls, hls, hm, hdeg⟩ := hd_sub
        refine ⟨ls, hls, hm, hdeg.trans ?_⟩
        have hle : e ≤ p * e := Nat.le_mul_of_pos_left e hp_pos
        omega
      obtain ⟨ls_m, hls_m, hm_m, hd_m⟩ := ih c
      have hsplit : (monomial (Finsupp.single v e + m) c : MvPolynomial σ R) ^ p -
          MvPolynomial.map (frobenius R p) (monomial (Finsupp.single v e + m) c) =
          (monomial m c) ^ p * (X v ^ (p * e) - X v ^ e) +
            X v ^ e * ((monomial m c) ^ p - MvPolynomial.map (frobenius R p) (monomial m c)) := by
        have hm_fac : (monomial (Finsupp.single v e + m) c : MvPolynomial σ R) =
            X v ^ e * monomial m c := by
          have hxpow : ∀ k : ℕ, (X v : MvPolynomial σ R) ^ k = monomial (Finsupp.single v k) 1 := by
            intro k; induction k with
            | zero => simp
            | succ k ihk =>
              rw [pow_succ', ihk, X, monomial_mul_monomial, one_mul, ← Finsupp.single_add,
                Nat.add_comm]
          rw [hxpow e, monomial_mul_monomial, one_mul]
        rw [hm_fac, mul_pow, ← pow_mul, map_mul, map_pow, map_X]
        ring
      rw [hsplit]
      have hdeg_mp : ((monomial m c : MvPolynomial σ R) ^ p).totalDegree ≤ p * m.degree :=
        (totalDegree_pow _ _).trans (Nat.mul_le_mul_left p (totalDegree_monomial_le _ _))
      have hdeg_diff1 : (X v ^ (p * e) - X v ^ e : MvPolynomial σ R).totalDegree ≤ p * e := by
        refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
        · exact (totalDegree_pow _ _).trans
            ((Nat.mul_le_mul_left (p * e) (totalDegree_X_le v)).trans (by omega))
        · exact (totalDegree_pow _ _).trans
            ((Nat.mul_le_mul_left e (totalDegree_X_le v)).trans
              (by simpa using Nat.le_mul_of_pos_left e hp_pos))
      have hdeg_xve : (X v ^ e : MvPolynomial σ R).totalDegree ≤ e :=
        (totalDegree_pow _ _).trans
          ((Nat.mul_le_mul_left e (totalDegree_X_le v)).trans (by omega))
      have hdeg_diff2 : ((monomial m c : MvPolynomial σ R) ^ p -
          MvPolynomial.map (frobenius R p) (monomial m c)).totalDegree ≤ p * m.degree := by
        refine (totalDegree_sub _ _).trans (max_le hdeg_mp ?_)
        rw [map_monomial]
        exact (totalDegree_monomial_le _ _).trans (Nat.le_mul_of_pos_left _ hp_pos)
      have hterm1 := pcrDerivable_mul_left hv_red ((monomial m c) ^ p)
      have hterm2 := pcrDerivable_mul_left ⟨ls_m, hls_m, hm_m, hd_m⟩ (X v ^ e)
      obtain ⟨ls₁, hls₁, hm₁, hd₁⟩ := pcrDerivable_add hterm1 hterm2
      refine ⟨ls₁, hls₁, hm₁, hd₁.trans ?_⟩
      have htot_deg : (Finsupp.single v e + m).degree = m.degree + e := by
        rw [map_add, Finsupp.degree_single, add_comm]
      have hp_dist : p * (Finsupp.single v e + m).degree = p * m.degree + p * e := by
        rw [htot_deg, Nat.mul_add]
      have hbound1 : max (max 2 (p * e))
          (((monomial m c : MvPolynomial σ R) ^ p).totalDegree +
            (X v ^ (p * e) - X v ^ e : MvPolynomial σ R).totalDegree) ≤
          max 2 (p * (Finsupp.single v e + m).degree) := by
        rw [hp_dist]
        refine max_le (max_le (le_max_left _ _) ?_) ?_
        · exact le_trans (by omega) (le_max_right _ _)
        · have := Nat.add_le_add hdeg_mp hdeg_diff1
          exact le_trans (by omega) (le_max_right _ _)
      have hbound2 : max (max 2 (p * m.degree))
          ((X v ^ e : MvPolynomial σ R).totalDegree +
            ((monomial m c : MvPolynomial σ R) ^ p -
              MvPolynomial.map (frobenius R p) (monomial m c)).totalDegree) ≤
          max 2 (p * (Finsupp.single v e + m).degree) := by
        rw [hp_dist]
        refine max_le (max_le (le_max_left _ _) ?_) ?_
        · exact le_trans (by omega) (le_max_right _ _)
        · have := Nat.add_le_add hdeg_xve hdeg_diff2
          have hep : e ≤ p * e := Nat.le_mul_of_pos_left e hp_pos
          exact le_trans (by omega) (le_max_right _ _)
      exact max_le hbound1 hbound2
  have hsum_frob : h ^ p - MvPolynomial.map (frobenius R p) h =
      ∑ m ∈ h.support, ((monomial m (h.coeff m)) ^ p -
        MvPolynomial.map (frobenius R p) (monomial m (h.coeff m))) := by
    conv_lhs => rw [← support_sum_monomial_coeff h]
    rw [sum_pow_char, map_sum, ← Finset.sum_sub_distrib]
  rw [hsum_frob]
  have hfin : ∀ s : Finset (σ →₀ ℕ), (∀ m ∈ s, m.degree ≤ d) →
      PCRDerivable (S ∪ boolAxiomSet σ R)
        (∑ m ∈ s, ((monomial m (h.coeff m)) ^ p -
          MvPolynomial.map (frobenius R p) (monomial m (h.coeff m))))
        (max 2 (p * d)) := by
    intro s
    induction s using Finset.induction with
    | empty =>
      intro _
      exact ⟨[0], .zero .nil, List.mem_cons_self, by simp⟩
    | insert m s hms ih =>
      intro hle
      rw [Finset.sum_insert hms]
      obtain ⟨ls₁, hls₁, hm₁, hd₁⟩ := hmon m (h.coeff m)
      have hm_le : max 2 (p * m.degree) ≤ max 2 (p * d) :=
        max_le_max le_rfl (Nat.mul_le_mul_left p (hle m (Finset.mem_insert_self m s)))
      have h₂ := ih fun m' hm' ↦ hle m' (Finset.mem_insert_of_mem hm')
      simpa using pcrDerivable_add ⟨ls₁, hls₁, hm₁, hd₁.trans hm_le⟩ h₂
  exact hfin h.support fun m hm ↦ (le_totalDegree hm).trans hd

/-- Helper: derive `g ^ k` (`1 ≤ k`) in `PCRProof` from `g` within degree `max D (k * d)` when
`g.totalDegree ≤ d`. -/
private theorem pcr_pow_of_derivable {R : Type*} [CommRing R] {S : Set (MvPolynomial σ R)}
    {g : MvPolynomial σ R} {D d : ℕ} (hg : PCRDerivable S g D) (hd : g.totalDegree ≤ d) :
    ∀ k ≥ 1, PCRDerivable S (g ^ k) (max D (k * d)) := by
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · obtain ⟨ls, hls, hm, hdeg⟩ := hg
      rw [Nat.zero_add, pow_one, Nat.one_mul]
      exact ⟨ls, hls, hm, hdeg.trans (le_max_left _ _)⟩
    · have ihk := ih hk_pos
      have hmul := pcrDerivable_mul_left ihk g
      rw [← pow_succ'] at hmul
      obtain ⟨ls, hls, hm, hdeg⟩ := hmul
      refine ⟨ls, hls, hm, hdeg.trans ?_⟩
      have hgk_deg : (g ^ k).totalDegree ≤ k * d :=
        (totalDegree_pow _ _).trans (Nat.mul_le_mul_left k hd)
      have hkd : (k + 1) * d = k * d + d := by rw [Nat.add_mul, Nat.one_mul]
      rw [hkd]
      refine max_le (max_le (le_max_left _ _) ?_) ?_
      · exact le_trans (by omega) (le_max_right _ _)
      · have := Nat.add_le_add hd hgk_deg
        exact le_trans (by omega) (le_max_right _ _)

/-- **Proposition `pro:pcas_positive_char`** (`BA-SoS-full-version.tex:941-944`): over any
commutative ring (in particular any field) of prime characteristic `p`, in the presence of the
Boolean axioms, $\mathsf{PC}_{\mathcal{R}}$ simulates $\mathsf{PC}^{\mathrm{rad}}_{\mathcal{R}}$
with degree at most $\max(2, p d)$, and hence $\mathsf{PC}_{\mathcal{R}} + \mathsf{Bool} \equiv
\mathsf{PC}^{\mathrm{rad}}_{\mathcal{R}} + \mathsf{Bool}$. -/
theorem pcr_bool_simEquiv_pcrad_bool_of_charP {R : Type*} [CommRing R] (p : ℕ)
    [hp : Fact p.Prime] [CharP R p] :
    SimEquiv (fun S d ↦ PCRRefutable (S ∪ boolAxiomSet σ R) d)
      (fun S d ↦ PCRadRefutable (S ∪ boolAxiomSet σ R) d) := by
  refine ⟨⟨fun d ↦ max 2 (p * d), fun d S href ↦ ?_⟩, ?_⟩
  · obtain ⟨ls, hls, h1, hdeg⟩ := href
    let φ : MvPolynomial σ R →+* MvPolynomial σ R := MvPolynomial.map (frobenius R p)
    have hφ_deg : ∀ (t : ℕ) (f : MvPolynomial σ R), (φ^[t] f).totalDegree ≤ f.totalDegree := by
      intro t
      induction t with
      | zero => intro f; simp
      | succ t iht =>
        intro f
        rw [Function.iterate_succ_apply']
        exact (totalDegree_map_le _ _).trans (iht f)
    have hstep_frob : ∀ {f : MvPolynomial σ R},
        PCRDerivable (S ∪ boolAxiomSet σ R) f (max 2 (p * d)) → f.totalDegree ≤ d →
        PCRDerivable (S ∪ boolAxiomSet σ R) (φ f) (max 2 (p * d)) := by
      intro f hf hfd
      have hfp := pcr_pow_of_derivable hf hfd p (Nat.one_le_of_lt hp.out.one_lt)
      have hdiff := pcr_pow_char_sub_map_frobenius p S f hfd
      obtain ⟨ls', hls', hm', hd'⟩ := pcrDerivable_sub hfp hdiff
      have heq : f ^ p - (f ^ p - φ f) = φ f := by ring
      rw [heq] at hm'
      refine ⟨ls', hls', hm', hd'.trans ?_⟩
      omega
    have hiter_frob : ∀ (t : ℕ) {f : MvPolynomial σ R},
        PCRDerivable (S ∪ boolAxiomSet σ R) f (max 2 (p * d)) → f.totalDegree ≤ d →
        PCRDerivable (S ∪ boolAxiomSet σ R) (φ^[t] f) (max 2 (p * d)) := by
      intro t
      induction t with
      | zero => intro f hf _; simpa using hf
      | succ t iht =>
        intro f hf hfd
        rw [Function.iterate_succ_apply']
        exact hstep_frob (iht hf hfd) ((hφ_deg t f).trans hfd)
    have hmain : ∀ {l : List (MvPolynomial σ R)},
        PCRadProof (S ∪ boolAxiomSet σ R) l → proofDegree l ≤ d →
        ∀ q ∈ l, PCRDerivable (S ∪ boolAxiomSet σ R) (φ^[l.length] q) (max 2 (p * d)) := by
      intro l hl
      induction hl with
      | nil => simp
      | @zero l₀ _ ih =>
        intro hdl q hq
        rw [proofDegree_cons, max_le_iff] at hdl
        have hiter_hom : ∀ (k : ℕ), φ^[k] 0 = 0 := by
          intro k
          induction k with
          | zero => rfl
          | succ k ihk => rw [Function.iterate_succ_apply', ihk, map_zero]
        rcases List.mem_cons.mp hq with rfl | hq
        · rw [hiter_hom]
          exact ⟨[0], .zero .nil, List.mem_cons_self, by simp⟩
        · simp only [List.length_cons, Function.iterate_succ_apply']
          exact hstep_frob (ih hdl.2 q hq)
            ((hφ_deg l₀.length q).trans (proofDegree_le_iff.mp hdl.2 q hq))
      | @ax l₀ f _ hf ih =>
        intro hdl q hq
        rw [proofDegree_cons, max_le_iff] at hdl
        rcases List.mem_cons.mp hq with hqf | hq
        · rw [hqf]
          have hf0 : PCRDerivable (S ∪ boolAxiomSet σ R) f (max 2 (p * d)) := by
            refine ⟨[f], .ax .nil hf, List.mem_cons_self, ?_⟩
            simp only [proofDegree_cons, proofDegree_nil, Nat.max_zero]
            have hp1 : 1 * d ≤ p * d := Nat.mul_le_mul_right d hp.out.pos
            omega
          exact hiter_frob (l₀.length + 1) hf0 hdl.1
        · simp only [List.length_cons, Function.iterate_succ_apply']
          exact hstep_frob (ih hdl.2 q hq)
            ((hφ_deg l₀.length q).trans (proofDegree_le_iff.mp hdl.2 q hq))
      | @add l₀ f₁ f₂ a b _ hf₁ hf₂ ih =>
        intro hdl q hq
        rw [proofDegree_cons, max_le_iff] at hdl
        rcases List.mem_cons.mp hq with rfl | hq
        · have hmap_lin : ∀ k, φ^[k] (C a * f₁ + C b * f₂) =
              C ((frobenius R p)^[k] a) * (φ^[k] f₁) +
                C ((frobenius R p)^[k] b) * (φ^[k] f₂) := by
            intro k
            induction k with
            | zero => simp
            | succ k ihk =>
              simp only [Function.iterate_succ_apply']
              rw [ihk, map_add, map_mul, map_mul]
              dsimp only [φ]
              rw [map_C, map_C]
          simp only [List.length_cons]
          rw [hmap_lin]
          obtain ⟨ls₁, hls₁, hm₁, hd₁⟩ := hstep_frob (ih hdl.2 f₁ hf₁)
            ((hφ_deg l₀.length f₁).trans (proofDegree_le_iff.mp hdl.2 f₁ hf₁))
          obtain ⟨ls₂, hls₂, hm₂, hd₂⟩ := hstep_frob (ih hdl.2 f₂ hf₂)
            ((hφ_deg l₀.length f₂).trans (proofDegree_le_iff.mp hdl.2 f₂ hf₂))
          have hm₁' : φ^[l₀.length + 1] f₁ ∈ ls₁ := by rwa [Function.iterate_succ_apply']
          have hm₂' : φ^[l₀.length + 1] f₂ ∈ ls₂ := by rwa [Function.iterate_succ_apply']
          let ca := (frobenius R p)^[l₀.length + 1] a
          let cb := (frobenius R p)^[l₀.length + 1] b
          let target := C ca * (φ^[l₀.length + 1] f₁) + C cb * (φ^[l₀.length + 1] f₂)
          refine ⟨target :: (ls₁ ++ ls₂),
            .add ca cb (hls₁.append hls₂) (List.mem_append_left _ hm₁')
              (List.mem_append_right _ hm₂'),
            List.mem_cons_self, ?_⟩
          rw [proofDegree_cons, proofDegree_append, max_le_iff]
          refine ⟨?_, max_le hd₁ hd₂⟩
          have ht : target = φ^[l₀.length + 1] (C a * f₁ + C b * f₂) := (hmap_lin _).symm
          rw [ht]
          have htd := (hφ_deg (l₀.length + 1) (C a * f₁ + C b * f₂)).trans hdl.1
          have hp1 : d ≤ p * d := Nat.le_mul_of_pos_left d hp.out.pos
          omega
        · simp only [List.length_cons, Function.iterate_succ_apply']
          exact hstep_frob (ih hdl.2 q hq)
            ((hφ_deg l₀.length q).trans (proofDegree_le_iff.mp hdl.2 q hq))
      | @mulVar l₀ f v _ hf ih =>
        intro hdl q hq
        rw [proofDegree_cons, max_le_iff] at hdl
        rcases List.mem_cons.mp hq with rfl | hq
        · have hmap_mul : ∀ k, φ^[k] (X v * f) = X v * (φ^[k] f) := by
            intro k
            induction k with
            | zero => simp
            | succ k ihk =>
              simp only [Function.iterate_succ_apply']
              rw [ihk, map_mul]
              dsimp only [φ]
              rw [map_X]
          simp only [List.length_cons]
          rw [hmap_mul]
          obtain ⟨ls₁, hls₁, hm₁, hd₁⟩ := hstep_frob (ih hdl.2 f hf)
            ((hφ_deg l₀.length f).trans (proofDegree_le_iff.mp hdl.2 f hf))
          have hm₁' : φ^[l₀.length + 1] f ∈ ls₁ := by rwa [Function.iterate_succ_apply']
          refine ⟨(X v * φ^[l₀.length + 1] f) :: ls₁, .mulVar v hls₁ hm₁',
            List.mem_cons_self, ?_⟩
          rw [proofDegree_cons, max_le_iff]
          refine ⟨?_, hd₁⟩
          rw [← hmap_mul]
          have htd := (hφ_deg (l₀.length + 1) (X v * f)).trans hdl.1
          have hp1 : d ≤ p * d := Nat.le_mul_of_pos_left d hp.out.pos
          omega
        · simp only [List.length_cons, Function.iterate_succ_apply']
          exact hstep_frob (ih hdl.2 q hq)
            ((hφ_deg l₀.length q).trans (proofDegree_le_iff.mp hdl.2 q hq))
      | @rad l₀ f _ hf2 ih =>
        intro hdl q hq
        rw [proofDegree_cons, max_le_iff] at hdl
        rcases List.mem_cons.mp hq with hqf | hq
        · rw [hqf]
          have hmap_sq : ∀ k, φ^[k] (f ^ 2) = (φ^[k] f) ^ 2 := by
            intro k
            induction k with
            | zero => simp
            | succ k ihk =>
              simp only [Function.iterate_succ_apply']
              rw [ihk, map_pow]
          have hf2_der := ih hdl.2 (f ^ 2) hf2
          rw [hmap_sq] at hf2_der
          let g := φ^[l₀.length] f
          have hg_deg : g.totalDegree ≤ d := (hφ_deg l₀.length f).trans hdl.1
          have hg2_deg : (g ^ 2).totalDegree ≤ d := by
            have := (hφ_deg l₀.length (f ^ 2)).trans (proofDegree_le_iff.mp hdl.2 _ hf2)
            simpa [g, hmap_sq] using this
          have hp2 : 2 ≤ p := hp.out.two_le
          have hgp_der : PCRDerivable (S ∪ boolAxiomSet σ R) (g ^ p) (max 2 (p * d)) := by
            have hmul := pcrDerivable_mul_left hf2_der (g ^ (p - 2))
            have hexp : g ^ (p - 2) * g ^ 2 = g ^ p := by
              rw [← pow_add, Nat.sub_add_cancel hp2]
            rw [hexp] at hmul
            obtain ⟨ls', hls', hm', hd'⟩ := hmul
            refine ⟨ls', hls', hm', hd'.trans ?_⟩
            have hgp2_deg : (g ^ (p - 2)).totalDegree ≤ (p - 2) * d :=
              (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ hg_deg)
            refine max_le le_rfl ?_
            have hsum_le : (g ^ (p - 2)).totalDegree + (g ^ 2).totalDegree ≤ p * d := by
              have h1 : (p - 2) * d + 2 * d = p * d := by
                rw [← Nat.add_mul, Nat.sub_add_cancel hp2]
              have h2 : (g ^ 2).totalDegree ≤ 2 * d := by omega
              omega
            exact hsum_le.trans (le_max_right _ _)
          have hdiff := pcr_pow_char_sub_map_frobenius p S g hg_deg
          obtain ⟨ls'', hls'', hm'', hd''⟩ := pcrDerivable_sub hgp_der hdiff
          have heq : g ^ p - (g ^ p - φ g) = φ^[l₀.length + 1] f := by
            rw [Function.iterate_succ_apply']
            dsimp [g]
            ring
          rw [heq] at hm''
          exact ⟨ls'', hls'', hm'', hd''.trans (by simp)⟩
        · simp only [List.length_cons, Function.iterate_succ_apply']
          exact hstep_frob (ih hdl.2 q hq)
            ((hφ_deg l₀.length q).trans (proofDegree_le_iff.mp hdl.2 q hq))
    have h1_der := hmain hls hdeg 1 h1
    have hφ1 : ∀ k, φ^[k] 1 = 1 := by
      intro k
      induction k with
      | zero => rfl
      | succ k ihk => rw [Function.iterate_succ_apply', ihk, map_one]
    rwa [hφ1] at h1_der
  · exact ⟨id, fun _ _ ⟨ls, hls, h1, hd⟩ ↦ ⟨ls, hls.toPCRad, h1, hd⟩⟩

/-- Field-characteristic formulation of **Proposition `pro:pcas_positive_char`**
(`BA-SoS-full-version.tex:941-944`): for any field `R` with `0 < ringChar R`,
$\mathsf{PC}_{R} + \mathsf{Bool} \equiv \mathsf{PC}^{\mathrm{rad}}_{R} + \mathsf{Bool}$. -/
theorem pcr_bool_simEquiv_pcrad_bool_of_ringChar_pos {R : Type*} [Field R]
    (hchar : 0 < ringChar R) :
    SimEquiv (fun S d ↦ PCRRefutable (S ∪ boolAxiomSet σ R) d)
      (fun S d ↦ PCRadRefutable (S ∪ boolAxiomSet σ R) d) := by
  have : NeZero (ringChar R) := ⟨hchar.ne'⟩
  have hp : Fact (ringChar R).Prime := CharP.char_is_prime_of_pos R (ringChar R)
  exact pcr_bool_simEquiv_pcrad_bool_of_charP (ringChar R)

/-! ### Proposition `prop:radLB` (Characteristic-0 Degree Lower Bound) -/

/-- The linear polynomial $1 + \sum_{i=1}^n x_i$ of Proposition `prop:radLB`
(`BA-SoS-full-version.tex:972-980`). -/
noncomputable def radLBLinearPoly (n : ℕ) (R : Type*) [CommSemiring R] :
    MvPolynomial (Fin n) R :=
  1 + ∑ i : Fin n, X i

/-- **Proposition `prop:radLB`** (`BA-SoS-full-version.tex:972-980`): over any field `R` of
characteristic `0` and any `n ≥ 1`, every $\mathsf{PC}_{R}$ derivation of
$1 + \sum_{i=1}^n x_i = 0$ from $\{x_i^2 - x_i = 0\} \cup \{(1 + \sum_{i=1}^n x_i)^2 = 0\}$
has degree strictly greater than $(n + 1) / 2$ (hence requires degree $\Omega(n)$). -/
theorem pcr_degree_lower_bound_of_charZero {R : Type*} [Field R] [CharZero R]
    {n d : ℕ} (hn : 1 ≤ n) (hd : d ≤ (n + 1) / 2) :
    ¬ PCRDerivable ({(radLBLinearPoly n R) ^ 2} ∪ boolAxiomSet (Fin n) R)
        (radLBLinearPoly n R) d := by
  classical
  rintro ⟨ls, hls, hmem, hdeg⟩
  let cube : MvPolynomial (Fin n) R →ₐ[R] ((Fin n → Bool) → R) :=
    aeval fun i (x : Fin n → Bool) ↦ Cslib.BitString.bitVal R (x i)
  let L_neg : (Fin n → Bool) → R :=
    fun x ↦ (-1 : R) - ∑ i : Fin n, (1 : R) * Cslib.BitString.bitVal R (x i)
  let L_pos : (Fin n → Bool) → R :=
    fun x ↦ (1 : R) + ∑ i : Fin n, Cslib.BitString.bitVal R (x i)
  have hL_eq_neg : L_pos = -L_neg := by
    funext x
    simp [L_pos, L_neg]
    ring
  have hcube_L : cube (radLBLinearPoly n R) = L_pos := by
    funext x
    simp [cube, radLBLinearPoly, L_pos, Finset.sum_apply]
  have hcube_bool : ∀ i : Fin n, cube (X i ^ 2 - X i) = 0 := by
    intro i
    funext x
    simp [cube, Cslib.BitString.bitVal_pow _ two_ne_zero]
  by_cases hd1 : d ≤ 1
  · let i₀ : Fin n := ⟨0, hn⟩
    let φ : MvPolynomial (Fin n) R →+* Polynomial R :=
      eval₂Hom Polynomial.C fun j ↦ if j = i₀ then Polynomial.X else 0
    have hdeg_φ : ∀ f : MvPolynomial (Fin n) R, (φ f).natDegree ≤ f.totalDegree := by
      intro f
      rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro k hk
      have hf_sum := support_sum_monomial_coeff f
      have hsum_coeff : ∀ (s : Finset (Fin n →₀ ℕ)) (g : (Fin n →₀ ℕ) → Polynomial R),
          (∑ m ∈ s, g m).coeff k = ∑ m ∈ s, (g m).coeff k := by
        intro s g
        classical
        induction s using Finset.induction with
        | empty => simp
        | insert a s has ihs =>
          rw [Finset.sum_insert has, Finset.sum_insert has, Polynomial.coeff_add, ihs]
      rw [← hf_sum, map_sum, hsum_coeff]
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      have hm_deg : m.degree ≤ f.totalDegree := le_totalDegree hm
      have hφ_mon : φ (monomial m (f.coeff m)) =
          if ∀ j ≠ i₀, m j = 0 then Polynomial.C (f.coeff m) * Polynomial.X ^ m i₀ else 0 := by
        rw [monomial_eq, map_mul, Finsupp.prod]
        simp only [φ, eval₂Hom_C, map_prod, map_pow, eval₂Hom_X']
        split_ifs with hall
        · have hprod : (∏ x ∈ m.support,
              (if x = i₀ then Polynomial.X else (0 : Polynomial R)) ^ m x) =
              Polynomial.X ^ m i₀ := by
            by_cases hi₀ : i₀ ∈ m.support
            · rw [← Finset.mul_prod_erase m.support _ hi₀]
              simp only [↓reduceIte]
              have hrest : (∏ x ∈ m.support.erase i₀,
                  (if x = i₀ then Polynomial.X else (0 : Polynomial R)) ^ m x) = 1 := by
                refine Finset.prod_eq_one fun x hx ↦ ?_
                have hne : x ≠ i₀ := Finset.ne_of_mem_erase hx
                rw [hall x hne, pow_zero]
              rw [hrest, mul_one]
            · have hm0 : m i₀ = 0 := Finsupp.notMem_support_iff.mp hi₀
              rw [hm0, pow_zero]
              refine Finset.prod_eq_one fun x hx ↦ ?_
              have hne : x ≠ i₀ := fun h ↦ hi₀ (h ▸ hx)
              rw [hall x hne, pow_zero]
          rw [hprod]
        · push Not at hall
          obtain ⟨j, hj_ne, hj_nz⟩ := hall
          have hj_mem : j ∈ m.support := Finsupp.mem_support_iff.mpr hj_nz
          rw [← Finset.mul_prod_erase m.support _ hj_mem]
          simp only [hj_ne, ↓reduceIte, zero_pow hj_nz, zero_mul, mul_zero]
      rw [hφ_mon]
      split_ifs with hall
      · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        have hmi₀ : m i₀ ≤ m.degree := by
          by_cases h0 : m i₀ = 0
          · omega
          · exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finsupp.mem_support_iff.mpr h0)
        have hne_k : k ≠ m i₀ := by omega
        simp [hne_k]
      · simp
    have hall_zero : ∀ {l},
        PCRProof ({radLBLinearPoly n R ^ 2} ∪ boolAxiomSet (Fin n) R) l →
        proofDegree l ≤ d → ∀ p ∈ l, p = 0 := by
      intro l hl hdl
      induction hl with
      | nil => simp
      | zero _ ih =>
        rw [proofDegree_cons, max_le_iff] at hdl
        exact List.forall_mem_cons.mpr ⟨rfl, ih hdl.2⟩
      | @ax _ p _ hp _ =>
        rw [proofDegree_cons, max_le_iff] at hdl
        rcases hp with hp | ⟨v, rfl⟩
        · rw [Set.mem_singleton_iff.mp hp] at hdl
          have hφ_L : φ (radLBLinearPoly n R) = 1 + Polynomial.X := by
            simp [φ, radLBLinearPoly, Finset.sum_ite_eq']
          have h2 : 2 ≤ (φ ((radLBLinearPoly n R) ^ 2)).natDegree := by
            rw [map_pow, hφ_L]
            have hexp : (1 + Polynomial.X : Polynomial R) ^ 2 =
                Polynomial.X ^ 2 + 2 * Polynomial.X + 1 := by ring
            rw [hexp]
            have hc2 : (Polynomial.X ^ 2 + 2 * Polynomial.X + 1 : Polynomial R).coeff 2 = 1 := by
              simp [Polynomial.coeff_one, Polynomial.coeff_X_pow, Polynomial.coeff_X]
            exact Polynomial.le_natDegree_of_ne_zero (hc2 ▸ one_ne_zero)
          have := h2.trans ((hdeg_φ ((radLBLinearPoly n R) ^ 2)).trans hdl.1)
          omega
        · have hcoeff2 : (X v ^ 2 - X v : MvPolynomial (Fin n) R).coeff (Finsupp.single v 2) =
              1 := by
            simp [coeff_X_pow, coeff_X, Finsupp.single_eq_single_iff]
          have hmem_supp : Finsupp.single v 2 ∈
              (X v ^ 2 - X v : MvPolynomial (Fin n) R).support := by
            rw [mem_support_iff, hcoeff2]
            exact one_ne_zero
          have hge2 : 2 ≤ (X v ^ 2 - X v : MvPolynomial (Fin n) R).totalDegree := by
            simpa using le_totalDegree hmem_supp
          omega
      | add a b _ hp hr ih =>
        rw [proofDegree_cons, max_le_iff] at hdl
        have hall := ih hdl.2
        exact List.forall_mem_cons.mpr ⟨by simp [hall _ hp, hall _ hr], hall⟩
      | mulVar v _ hp ih =>
        rw [proofDegree_cons, max_le_iff] at hdl
        have hall := ih hdl.2
        exact List.forall_mem_cons.mpr ⟨by simp [hall _ hp], hall⟩
    have hL0 := hall_zero hls hdeg _ hmem
    have hev0 := congrArg (eval fun _ ↦ (0 : R)) hL0
    simp [radLBLinearPoly] at hev0
  · have hd2 : 2 ≤ d := by omega
    have hkn : 2 * (d - 2) + 2 < Fintype.card (Fin n) := by
      rw [Fintype.card_fin]
      omega
    have hc_ne : ∀ _ : Fin n, (1 : R) ≠ 0 := fun _ ↦ one_ne_zero
    have hchar0 : ∀ j : ℕ, 0 < j → (j : R) ≠ 0 := fun j hj ↦ Nat.cast_ne_zero.mpr hj.ne'
    have hdeg_neg : ∀ f : (Fin n → Bool) → R,
        Cslib.BitString.totalDegree (-f) = Cslib.BitString.totalDegree f := by
      intro f
      refine le_antisymm ?_ ?_
      · exact Cslib.BitString.totalDegree_le_of_mem_lowDegree
          (Submodule.neg_mem _ (Cslib.BitString.mem_lowDegree_totalDegree f))
      · have hneg_neg : f = -(-f) := (neg_neg f).symm
        conv_lhs => rw [hneg_neg]
        exact Cslib.BitString.totalDegree_le_of_mem_lowDegree
          (Submodule.neg_mem _ (Cslib.BitString.mem_lowDegree_totalDegree (-f)))
    have hL2_deg : ∀ {r : (Fin n → Bool) → R},
        r ∈ Cslib.BitString.lowDegree R (Fin n) (d - 2) → r ≠ 0 →
        Cslib.BitString.totalDegree (L_pos ^ 2 * r) = Cslib.BitString.totalDegree r + 2 := by
      intro r hr hr0
      have hr_le : Cslib.BitString.totalDegree r ≤ d - 2 :=
        Cslib.BitString.totalDegree_le_of_mem_lowDegree hr
      have h1_deg : Cslib.BitString.totalDegree (L_pos * r) =
          Cslib.BitString.totalDegree r + 1 := by
        have hmul_neg : L_pos * r = -(L_neg * r) := by rw [hL_eq_neg, neg_mul]
        rw [hmul_neg, hdeg_neg]
        exact Cslib.BitString.totalDegree_affine_mul hc_ne (-1)
          (fun j hj _ ↦ hchar0 j hj) hr0 (by omega)
      have hLr_ne : L_pos * r ≠ 0 := by
        intro h0
        rw [h0] at h1_deg
        have htd0 : Cslib.BitString.totalDegree (0 : (Fin n → Bool) → R) = 0 :=
          Nat.le_zero.mp (Cslib.BitString.totalDegree_le_of_mem_lowDegree (Submodule.zero_mem _))
        omega
      have h2_deg : Cslib.BitString.totalDegree (L_pos * (L_pos * r)) =
          Cslib.BitString.totalDegree (L_pos * r) + 1 := by
        have hmul_neg : L_pos * (L_pos * r) = -(L_neg * (L_pos * r)) := by rw [hL_eq_neg, neg_mul]
        rw [hmul_neg, hdeg_neg]
        exact Cslib.BitString.totalDegree_affine_mul hc_ne (-1)
          (fun j hj _ ↦ hchar0 j hj) hLr_ne (by omega)
      rw [sq, mul_assoc, h2_deg, h1_deg]
    let M : Submodule R (MvPolynomial (Fin n) R) :=
      (Submodule.map (LinearMap.mulLeft R (L_pos ^ 2))
        (Cslib.BitString.lowDegree R (Fin n) (d - 2))).comap cube.toLinearMap
    have hmem_M : ∀ {p : MvPolynomial (Fin n) R}, p ∈ M ↔
        ∃ r ∈ Cslib.BitString.lowDegree R (Fin n) (d - 2), L_pos ^ 2 * r = cube p := by
      intro p
      simp [M]
    have hcube_low : ∀ p : MvPolynomial (Fin n) R,
        cube p ∈ Cslib.BitString.lowDegree R (Fin n) p.totalDegree := by
      intro p
      rw [Cslib.BitString.lowDegree_eq_map_restrictTotalDegree]
      exact ⟨p, (mem_restrictTotalDegree _ _ _).mpr le_rfl, rfl⟩
    have hall_M : ∀ {l}, PCRProof ({(radLBLinearPoly n R) ^ 2} ∪ boolAxiomSet (Fin n) R) l →
        proofDegree l ≤ d → ∀ p ∈ l, p ∈ M := by
      intro l hl
      induction hl with
      | nil => simp
      | zero _ ih =>
        intro hdl
        rw [proofDegree_cons, max_le_iff] at hdl
        exact List.forall_mem_cons.mpr ⟨M.zero_mem, ih hdl.2⟩
      | @ax _ p _ hp ih =>
        intro hdl
        rw [proofDegree_cons, max_le_iff] at hdl
        refine List.forall_mem_cons.mpr ⟨?_, ih hdl.2⟩
        rcases hp with hp | ⟨v, rfl⟩
        · rw [Set.mem_singleton_iff.mp hp, hmem_M]
          exact ⟨1, Cslib.BitString.one_mem_lowDegree _,
            by rw [mul_one, map_pow, hcube_L]⟩
        · rw [hmem_M]
          exact ⟨0, Submodule.zero_mem _, by rw [mul_zero, hcube_bool v]⟩
      | add a b _ hp hr ih =>
        intro hdl
        rw [proofDegree_cons, max_le_iff] at hdl
        have hall := ih hdl.2
        refine List.forall_mem_cons.mpr ⟨?_, hall⟩
        rw [C_mul', C_mul']
        exact M.add_mem (M.smul_mem a (hall _ hp)) (M.smul_mem b (hall _ hr))
      | @mulVar _ f v _ hf ih =>
        intro hdl
        rw [proofDegree_cons, max_le_iff] at hdl
        have hall := ih hdl.2
        refine List.forall_mem_cons.mpr ⟨?_, hall⟩
        obtain ⟨r, hr, hfr⟩ := hmem_M.mp (hall _ hf)
        rw [hmem_M]
        by_cases hf0 : f = 0
        · exact ⟨0, Submodule.zero_mem _, by rw [hf0, mul_zero, mul_zero, map_zero]⟩
        · by_cases hr0 : r = 0
          · exact ⟨0, Submodule.zero_mem _, by rw [map_mul, ← hfr, hr0, mul_zero, mul_zero]⟩
          · have hf_deg : f.totalDegree ≤ d - 1 := by
              have := hdl.1
              rw [totalDegree_mul_of_isDomain (X_ne_zero v) hf0, totalDegree_X] at this
              omega
            have hL2r_le : Cslib.BitString.totalDegree (L_pos ^ 2 * r) ≤ d - 1 :=
              hfr ▸ Cslib.BitString.totalDegree_le_of_mem_lowDegree
                (Cslib.BitString.lowDegree_mono hf_deg (hcube_low f))
            have hL2r_eq := hL2_deg hr hr0
            refine ⟨(fun x ↦ Cslib.BitString.bitVal R (x v)) * r,
              Cslib.BitString.lowDegree_mono (by omega)
                (Cslib.BitString.mul_mem_lowDegree (Cslib.BitString.bitVal_mem_lowDegree v)
                  (Cslib.BitString.mem_lowDegree_totalDegree r)), ?_⟩
            rw [map_mul, ← hfr, aeval_X]
            ring
    obtain ⟨r, hr, htarget⟩ := hmem_M.mp (hall_M hls hdeg _ hmem)
    rw [hcube_L] at htarget
    have hr0 : r ≠ 0 := by
      rintro rfl
      have hval := congrFun htarget (fun _ ↦ false)
      simp [L_pos, Cslib.BitString.bitVal] at hval
    have hL2r_eq := hL2_deg hr hr0
    rw [htarget] at hL2r_eq
    have hL_deg_le : Cslib.BitString.totalDegree L_pos ≤ 1 := by
      rw [← hcube_L]
      refine Cslib.BitString.totalDegree_le_of_mem_lowDegree
        (Cslib.BitString.lowDegree_mono ?_ (hcube_low (radLBLinearPoly n R)))
      rw [radLBLinearPoly]
      refine (totalDegree_add _ _).trans (max_le (by simp) ?_)
      exact (totalDegree_finsetSum _ _).trans (Finset.sup_le fun _ _ ↦ by simp)
    omega

/-! ### Proposition `pro:sos_to_pcp`, Lemma `lem:sos_simulates_pcp`, Theorem `thm:pcPSoSsim` -/

/-- Helper: derive a polynomial product `g * p` (`p ∈ S`) in `PCRProof S` within degree
`(g * p).totalDegree` over an integral domain `R`. -/
private theorem pcrDerivable_term_of_mem {R : Type*} [CommRing R] [IsDomain R]
    {S : Set (MvPolynomial σ R)} {g p : MvPolynomial σ R} {d : ℕ}
    (hp : p ∈ S) (hdeg : (g * p).totalDegree ≤ d) :
    PCRDerivable S (g * p) d := by
  by_cases hgp : g * p = 0
  · rw [hgp]
    exact ⟨[0], .zero .nil, List.mem_cons_self, by simp⟩
  · have hg0 : g ≠ 0 := left_ne_zero_of_mul hgp
    have hp0 : p ≠ 0 := right_ne_zero_of_mul hgp
    have hp_le : p.totalDegree ≤ d := by
      rw [totalDegree_mul_of_isDomain hg0 hp0] at hdeg
      omega
    have hp_der : PCRDerivable S p p.totalDegree :=
      ⟨[p], .ax .nil hp, List.mem_cons_self, by simp⟩
    obtain ⟨ls, hls, hm, hd⟩ := pcrDerivable_mul_left hp_der g
    refine ⟨ls, hls, hm, hd.trans ?_⟩
    rw [← totalDegree_mul_of_isDomain hg0 hp0]
    exact max_le hp_le hdeg

/-- **Proposition `pro:sos_to_pcp`** (`BA-SoS-full-version.tex:1034-1037`): if `S` is refutable in
degree `d` in $\mathsf{SoS}$, then `S` is refutable in degree `d` in $\mathsf{PC}^{+}$ without
using the radical rule. -/
theorem pcPlusNoRad_refutable_of_sosRefutable {S : Set (MvPolynomial σ ℝ)} {d : ℕ}
    (h : SoSRefutable S d) :
    PCPlusNoRadRefutable S d := by
  obtain ⟨L, sq, hL, _, heq⟩ := h
  have hsum_der : ∀ L' : List (MvPolynomial σ ℝ × MvPolynomial σ ℝ),
      (∀ p ∈ L', p.2 ∈ S ∧ (p.1 * p.2).totalDegree ≤ d) →
      PCRDerivable S (-(L'.map fun p ↦ p.1 * p.2).sum) d := by
    intro L'
    induction L' with
    | nil =>
      intro _
      simp only [List.map_nil, List.sum_nil, neg_zero]
      exact ⟨[0], .zero .nil, List.mem_cons_self, by simp⟩
    | cons p L' ih =>
      intro hL'
      have hp := hL' p List.mem_cons_self
      have hterm := pcrDerivable_term_of_mem (g := -p.1) hp.1
        (by simpa [neg_mul] using hp.2)
      have hrest := ih fun q hq ↦ hL' q (List.mem_cons_of_mem _ hq)
      obtain ⟨ls, hls, hm, hd⟩ := pcrDerivable_add hterm hrest
      have hneg_cons : -(p.1 * p.2 + (L'.map fun q ↦ q.1 * q.2).sum) =
          -p.1 * p.2 + -(L'.map fun q ↦ q.1 * q.2).sum := by ring
      simp only [List.map_cons, List.sum_cons, hneg_cons]
      exact ⟨ls, hls, hm, hd.trans (by simp)⟩
  obtain ⟨ls, hls, hm, hd⟩ := hsum_der L hL
  have hid : -(L.map fun p ↦ p.1 * p.2).sum = 1 ^ 2 + (sq.map fun s ↦ s ^ 2).sum := by
    linear_combination -heq
  rw [hid] at hm
  refine ⟨(1 : MvPolynomial σ ℝ) ^ 2 :: ls,
    .sos sq hls.toPCPlusNoRad hm, ?_, ?_⟩
  · simp
  · rw [proofDegree_cons]
    exact max_le (by simp) hd

/-- Corollary of Proposition `pro:sos_to_pcp`: $\mathsf{PC}^{+}$ simulates $\mathsf{SoS}$ with
no increase in degree. -/
theorem pcPlus_simulates_sos :
    Simulates (PCPlusRefutable (σ := σ) (R := ℝ)) (SoSRefutable (σ := σ)) :=
  ⟨id, fun _ _ h ↦
    let ⟨ls, hls, h1, hd⟩ := pcPlusNoRad_refutable_of_sosRefutable h
    ⟨ls, hls.toPCPlus, h1, hd⟩⟩

/-- Key degree non-cancellation lemma for sums of squares over any strictly ordered commutative
ring: for every polynomial `f ∈ s`, `2 * f.totalDegree ≤ ((s.map (· ^ 2)).sum).totalDegree`. -/
theorem totalDegree_le_sum_sq {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    (s : List (MvPolynomial σ R)) {f : MvPolynomial σ R} (hf : f ∈ s) :
    2 * f.totalDegree ≤ ((s.map fun g ↦ g ^ 2).sum).totalDegree := by
  classical
  by_cases hf0 : f = 0
  · simp [hf0]
  · let U : Finset (σ →₀ ℕ) := s.toFinset.biUnion MvPolynomial.support
    have hf_supp : f.support.Nonempty := support_nonempty.mpr hf0
    obtain ⟨mf, hmf⟩ := hf_supp
    have hU_nonempty : U.Nonempty :=
      ⟨mf, Finset.mem_biUnion.mpr ⟨f, List.mem_toFinset.mpr hf, hmf⟩⟩
    let D : ℕ := U.sup Finsupp.degree
    have hf_le_D : f.totalDegree ≤ D := by
      rw [totalDegree]
      exact Finset.sup_mono (Finset.subset_biUnion_of_mem MvPolynomial.support
        (List.mem_toFinset.mpr hf))
    obtain ⟨m₁, hm₁U, hm₁D⟩ := Finset.exists_mem_eq_sup U hU_nonempty Finsupp.degree
    let U_top : Finset (σ →₀ ℕ) := U.filter fun m ↦ m.degree = D
    have hU_top_ne : U_top.Nonempty := ⟨m₁, Finset.mem_filter.mpr ⟨hm₁U, hm₁D.symm⟩⟩
    let wt : (σ →₀ ℕ) → ℕ := fun m ↦ ∑ v ∈ m.support, (m v) ^ 2
    obtain ⟨m₀, hm₀_top, hm₀_max⟩ := Finset.exists_max_image U_top wt hU_top_ne
    have hm₀U : m₀ ∈ U := (Finset.mem_filter.mp hm₀_top).1
    have hm₀D : m₀.degree = D := (Finset.mem_filter.mp hm₀_top).2
    have hcoeff_sq : ∀ g ∈ s, (g ^ 2).coeff (2 • m₀) = (g.coeff m₀) ^ 2 := by
      intro g hg
      rw [sq, coeff_mul]
      have hmem_diag : (m₀, m₀) ∈ Finset.antidiagonal (2 • m₀) := by
        rw [Finset.mem_antidiagonal, two_smul]
      rw [Finset.sum_eq_single (m₀, m₀)]
      · ring
      · intro ab hab hne
        by_contra hprod_ne
        have ha_ne : g.coeff ab.1 ≠ 0 := left_ne_zero_of_mul hprod_ne
        have hb_ne : g.coeff ab.2 ≠ 0 := right_ne_zero_of_mul hprod_ne
        have haU : ab.1 ∈ U := Finset.mem_biUnion.mpr
          ⟨g, List.mem_toFinset.mpr hg, mem_support_iff.mpr ha_ne⟩
        have hbU : ab.2 ∈ U := Finset.mem_biUnion.mpr
          ⟨g, List.mem_toFinset.mpr hg, mem_support_iff.mpr hb_ne⟩
        have haD_le : ab.1.degree ≤ D := Finset.le_sup haU
        have hbD_le : ab.2.degree ≤ D := Finset.le_sup hbU
        have hsum_eq : ab.1 + ab.2 = 2 • m₀ := Finset.mem_antidiagonal.mp hab
        have hsum_deg : ab.1.degree + ab.2.degree = 2 * D := by
          rw [← map_add, hsum_eq, two_smul, map_add, hm₀D, two_mul]
        have ha_top : ab.1 ∈ U_top := Finset.mem_filter.mpr ⟨haU, by omega⟩
        have hb_top : ab.2 ∈ U_top := Finset.mem_filter.mpr ⟨hbU, by omega⟩
        have hwt_a : wt ab.1 ≤ wt m₀ := hm₀_max ab.1 ha_top
        have hwt_b : wt ab.2 ≤ wt m₀ := hm₀_max ab.2 hb_top
        let V : Finset σ := ab.1.support ∪ ab.2.support ∪ m₀.support
        have hwt_V : ∀ m : σ →₀ ℕ, m.support ⊆ V →
            (wt m : ℤ) = ∑ v ∈ V, (m v : ℤ) ^ 2 := by
          intro m hsub
          dsimp [wt]
          push_cast
          exact Finset.sum_subset hsub fun v _ hnot ↦ by
            rw [Finsupp.notMem_support_iff.mp hnot]
            simp
        have hwt_aV := hwt_V ab.1 (Finset.subset_union_left.trans Finset.subset_union_left)
        have hwt_bV := hwt_V ab.2 (Finset.subset_union_right.trans Finset.subset_union_left)
        have hwt_mV := hwt_V m₀ Finset.subset_union_right
        have hpar : ∑ v ∈ V, ((ab.1 v : ℤ) - ab.2 v) ^ 2 =
            2 * ((wt ab.1 : ℤ) + wt ab.2) - 4 * (wt m₀ : ℤ) := by
          rw [hwt_aV, hwt_bV, hwt_mV, ← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum,
            ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          have hv : ab.1 v + ab.2 v = 2 * m₀ v := by
            have := congrArg (fun m : σ →₀ ℕ ↦ m v) hsum_eq
            simpa [two_smul, two_mul] using this
          have hvZ : (ab.1 v : ℤ) + ab.2 v = 2 * (m₀ v : ℤ) := by exact_mod_cast hv
          linear_combination -hvZ * ((ab.1 v : ℤ) + ab.2 v + 2 * (m₀ v : ℤ))
        have hle0 : ∑ v ∈ V, ((ab.1 v : ℤ) - ab.2 v) ^ 2 ≤ 0 := by
          rw [hpar]
          omega
        have hall_eq0 : ∀ v ∈ V, ((ab.1 v : ℤ) - ab.2 v) ^ 2 = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun v _ ↦ sq_nonneg _).mp
            (le_antisymm hle0 (Finset.sum_nonneg fun v _ ↦ sq_nonneg _))
        have ha_eq : ab.1 = m₀ := by
          ext v
          by_cases hv : v ∈ V
          · have hdiff := sq_eq_zero_iff.mp (hall_eq0 v hv)
            have hv_sum : ab.1 v + ab.2 v = 2 * m₀ v := by
              have := congrArg (fun m : σ →₀ ℕ ↦ m v) hsum_eq
              simpa [two_smul, two_mul] using this
            omega
          · have h1 : ab.1 v = 0 := Finsupp.notMem_support_iff.mp fun h ↦
              hv (Finset.mem_union_left _ (Finset.mem_union_left _ h))
            have h2 : m₀ v = 0 := Finsupp.notMem_support_iff.mp fun h ↦
              hv (Finset.mem_union_right _ h)
            omega
        have hb_eq : ab.2 = m₀ := by
          ext v
          have hv_sum : ab.1 v + ab.2 v = 2 * m₀ v := by
            have := congrArg (fun m : σ →₀ ℕ ↦ m v) hsum_eq
            simpa [two_smul, two_mul] using this
          rw [ha_eq] at hv_sum
          omega
        exact hne (Prod.ext ha_eq hb_eq)
      · intro hnot
        exact False.elim (hnot hmem_diag)
    have hsum_coeff : ((s.map fun g ↦ g ^ 2).sum).coeff (2 • m₀) =
        (s.map fun g ↦ (g.coeff m₀) ^ 2).sum := by
      have hlist_coeff : ∀ l : List (MvPolynomial σ R),
          l.sum.coeff (2 • m₀) = (l.map fun p ↦ p.coeff (2 • m₀)).sum := by
        intro l
        induction l with
        | nil => simp
        | cons p l ihl => simp [ihl]
      rw [hlist_coeff, List.map_map]
      exact congrArg List.sum (List.map_congr_left hcoeff_sq)
    obtain ⟨g₀, hg₀_mem, hm₀_supp⟩ := Finset.mem_biUnion.mp hm₀U
    have hg₀_s : g₀ ∈ s := List.mem_toFinset.mp hg₀_mem
    have hg₀_pos : 0 < (g₀.coeff m₀) ^ 2 :=
      sq_pos_of_ne_zero (mem_support_iff.mp hm₀_supp)
    have hpos_sum : 0 < (s.map fun g ↦ (g.coeff m₀) ^ 2).sum := by
      obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hg₀_s
      simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons]
      have hl₁ : 0 ≤ (l₁.map fun g ↦ (g.coeff m₀) ^ 2).sum :=
        List.sum_nonneg (List.forall_mem_map.mpr fun _ _ ↦ sq_nonneg _)
      have hl₂ : 0 ≤ (l₂.map fun g ↦ (g.coeff m₀) ^ 2).sum :=
        List.sum_nonneg (List.forall_mem_map.mpr fun _ _ ↦ sq_nonneg _)
      linarith
    have hne0 : ((s.map fun g ↦ g ^ 2).sum).coeff (2 • m₀) ≠ 0 := by
      rw [hsum_coeff]
      exact hpos_sum.ne'
    have hdeg_ge : (2 • m₀).degree ≤ ((s.map fun g ↦ g ^ 2).sum).totalDegree :=
      le_totalDegree (mem_support_iff.mpr hne0)
    have h2m₀ : (2 • m₀).degree = 2 * D := by
      rw [two_smul, map_add, hm₀D, two_mul]
    rw [h2m₀] at hdeg_ge
    exact (Nat.mul_le_mul_left 2 hf_le_D).trans hdeg_ge

/-- Helper: scale an `SoSDeriv S q d` by a nonnegative constant `c ≥ 0`. -/
private theorem SoSDeriv.smul_nonneg {S : Set (MvPolynomial σ ℝ)} {q : MvPolynomial σ ℝ}
    {d : ℕ} (hq : SoSDeriv S q d) {c : ℝ} (hc : 0 ≤ c) :
    SoSDeriv S (C c * q) d := by
  obtain ⟨L, sq, hL, hsq, heq⟩ := hq
  refine ⟨L.map fun p ↦ (C c * p.1, p.2), sq.map fun s ↦ C (Real.sqrt c) * s, ?_, ?_, ?_⟩
  · simp only [List.mem_map]
    rintro _ ⟨p, hp, rfl⟩
    refine ⟨(hL p hp).1, ?_⟩
    rw [mul_assoc]
    exact (totalDegree_mul _ _).trans (by simpa using (hL p hp).2)
  · simp only [List.mem_map]
    rintro _ ⟨s, hs, rfl⟩
    have hle : (C (Real.sqrt c) * s).totalDegree ≤ s.totalDegree :=
      (totalDegree_mul _ _).trans (by simp)
    exact (Nat.mul_le_mul_left 2 hle).trans (hsq s hs)
  · rw [← heq, mul_add, List.map_map, List.map_map]
    have hmul_sum : ∀ l : List (MvPolynomial σ ℝ),
        C c * l.sum = (l.map fun x ↦ C c * x).sum := by
      intro l
      induction l with
      | nil => simp
      | cons x l ihl => simp [mul_add, ihl]
    rw [hmul_sum, hmul_sum, List.map_map, List.map_map]
    congr 1
    · exact congrArg List.sum
        (List.map_congr_left fun p _ ↦ by simp [mul_assoc])
    · refine congrArg List.sum (List.map_congr_left fun s _ ↦ ?_)
      simp only [Function.comp_def, mul_pow, ← map_pow, Real.sq_sqrt hc]

/-- Helper: add two `SoSDeriv` derivations of the same degree bound `d`. -/
private theorem SoSDeriv.add {S : Set (MvPolynomial σ ℝ)} {q₁ q₂ : MvPolynomial σ ℝ} {d : ℕ}
    (h₁ : SoSDeriv S q₁ d) (h₂ : SoSDeriv S q₂ d) :
    SoSDeriv S (q₁ + q₂) d := by
  obtain ⟨L₁, sq₁, hL₁, hsq₁, heq₁⟩ := h₁
  obtain ⟨L₂, sq₂, hL₂, hsq₂, heq₂⟩ := h₂
  refine ⟨L₁ ++ L₂, sq₁ ++ sq₂, List.forall_mem_append.mpr ⟨hL₁, hL₂⟩,
    List.forall_mem_append.mpr ⟨hsq₁, hsq₂⟩, ?_⟩
  rw [List.map_append, List.map_append, List.sum_append, List.sum_append, ← heq₁, ← heq₂]
  ring

/-- **Lemma `lem:sos_simulates_pcp`** (`BA-SoS-full-version.tex:1068-1072`): if `r = 0` is
derivable from `S` by a $\mathsf{PC}^{+}$ derivation of degree at most `d`, then for every
`ε > 0`, there exists a degree-`2d` $\mathsf{SoS + Bool}$ derivation of `-r ^ 2 + C ε ≥ 0` from
`S`. -/
theorem sosBool_approx_simulates_pcPlus {S : Set (MvPolynomial σ ℝ)} {r : MvPolynomial σ ℝ}
    {d : ℕ} (h : PCPlusDerivable S r d) {ε : ℝ} (hε : 0 < ε) :
    SoSBoolDeriv S (-r ^ 2 + C ε) (2 * d) := by
  obtain ⟨ls, hls, hr_mem, hdeg⟩ := h
  suffices h_ind : ∀ {l}, PCPlusProof S l → proofDegree l ≤ d →
      ∀ p ∈ l, ∀ {δ : ℝ}, 0 < δ → SoSBoolDeriv S (-p ^ 2 + C δ) (2 * d) by
    exact h_ind hls hdeg r hr_mem hε
  intro l hl
  induction hl with
  | nil => simp
  | zero _ ih =>
    intro hdl p hp δ hδ
    rw [proofDegree_cons, max_le_iff] at hdl
    rcases List.mem_cons.mp hp with rfl | hp
    · refine ⟨[], [C (Real.sqrt δ)], by simp, by simp, ?_⟩
      simp [← map_pow, Real.sq_sqrt hδ.le]
    · exact ih hdl.2 p hp hδ
  | @ax _ f _ hf ih =>
    intro hdl p hp δ hδ
    rw [proofDegree_cons, max_le_iff] at hdl
    rcases List.mem_cons.mp hp with hpf | hp
    · rw [hpf]
      refine ⟨[(-f, f)], [C (Real.sqrt δ)], ?_, ?_, ?_⟩
      · simp only [List.mem_singleton, forall_eq]
        refine ⟨Or.inl hf, ?_⟩
        rw [neg_mul, totalDegree_neg]
        exact (totalDegree_mul _ _).trans (by omega)
      · simp
      · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, ← map_pow,
        Real.sq_sqrt hδ.le]
        ring
    · exact ih hdl.2 p hp hδ
  | @add _ p₁ p₂ a b _ hp₁ hp₂ ih =>
    intro hdl q hq δ hδ
    rw [proofDegree_cons, max_le_iff] at hdl
    rcases List.mem_cons.mp hq with rfl | hq
    · have hp₁_deg : p₁.totalDegree ≤ d := proofDegree_le_iff.mp hdl.2 p₁ hp₁
      have hp₂_deg : p₂.totalDegree ≤ d := proofDegree_le_iff.mp hdl.2 p₂ hp₂
      by_cases ha : a = 0
      · by_cases hb : b = 0
        · simp only [ha, hb, map_zero, zero_mul, add_zero]
          refine ⟨[], [C (Real.sqrt δ)], by simp, by simp, ?_⟩
          simp [← map_pow, Real.sq_sqrt hδ.le]
        · have hb2 : 0 < b ^ 2 := sq_pos_of_ne_zero hb
          have hπ₂ := (ih hdl.2 p₂ hp₂ (div_pos hδ hb2)).smul_nonneg hb2.le
          have heq : C (b ^ 2) * (-p₂ ^ 2 + C (δ / b ^ 2)) =
              -(C a * p₁ + C b * p₂) ^ 2 + C δ := by
            simp only [ha, map_zero, zero_mul, zero_add]
            rw [mul_add, ← map_mul, mul_div_cancel₀ δ hb2.ne']
            simp only [map_pow]
            ring
          rwa [heq] at hπ₂
      · by_cases hb : b = 0
        · have ha2 : 0 < a ^ 2 := sq_pos_of_ne_zero ha
          have hπ₁ := (ih hdl.2 p₁ hp₁ (div_pos hδ ha2)).smul_nonneg ha2.le
          have heq : C (a ^ 2) * (-p₁ ^ 2 + C (δ / a ^ 2)) =
              -(C a * p₁ + C b * p₂) ^ 2 + C δ := by
            simp only [hb, map_zero, zero_mul, add_zero]
            rw [mul_add, ← map_mul, mul_div_cancel₀ δ ha2.ne']
            simp only [map_pow]
            ring
          rwa [heq] at hπ₁
        · have ha2 : 0 < 4 * a ^ 2 := by positivity
          have hb2 : 0 < 4 * b ^ 2 := by positivity
          have hπ₁ := (ih hdl.2 p₁ hp₁ (div_pos hδ ha2)).smul_nonneg (by positivity : 0 ≤ 2 * a ^ 2)
          have hπ₂ := (ih hdl.2 p₂ hp₂ (div_pos hδ hb2)).smul_nonneg (by positivity : 0 ≤ 2 * b ^ 2)
          have hdiff_sq : SoSBoolDeriv S ((C a * p₁ - C b * p₂) ^ 2) (2 * d) := by
            refine ⟨[], [C a * p₁ - C b * p₂], by simp, ?_, by simp⟩
            simp only [List.mem_singleton, forall_eq]
            have hsub_deg : (C a * p₁ - C b * p₂).totalDegree ≤ d := by
              refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
              · exact (totalDegree_mul _ _).trans (by simpa using hp₁_deg)
              · exact (totalDegree_mul _ _).trans (by simpa using hp₂_deg)
            exact Nat.mul_le_mul_left 2 hsub_deg
          have htot := (hπ₁.add hπ₂).add hdiff_sq
          have heq : C (2 * a ^ 2) * (-p₁ ^ 2 + C (δ / (4 * a ^ 2))) +
                C (2 * b ^ 2) * (-p₂ ^ 2 + C (δ / (4 * b ^ 2))) +
                (C a * p₁ - C b * p₂) ^ 2 =
              -(C a * p₁ + C b * p₂) ^ 2 + C δ := by
            have hc1 : (2 * a ^ 2) * (δ / (4 * a ^ 2)) = δ / 2 := by
              field_simp [ha]
              ring
            have hc2 : (2 * b ^ 2) * (δ / (4 * b ^ 2)) = δ / 2 := by
              field_simp [hb]
              ring
            rw [mul_add, mul_add, ← map_mul, ← map_mul, hc1, hc2]
            have hc_sum : C (δ / 2) + C (δ / 2) = (C δ : MvPolynomial σ ℝ) := by
              rw [← map_add, add_halves]
            simp only [map_mul, map_pow, map_ofNat]
            linear_combination hc_sum
          rwa [heq] at htot
    · exact ih hdl.2 q hq hδ
  | @mulVar _ f v _ hf ih =>
    intro hdl q hq δ hδ
    rw [proofDegree_cons, max_le_iff] at hdl
    rcases List.mem_cons.mp hq with rfl | hq
    · by_cases hf0 : f = 0
      · simp only [hf0, mul_zero]
        refine ⟨[], [C (Real.sqrt δ)], by simp, by simp, ?_⟩
        simp [← map_pow, Real.sq_sqrt hδ.le]
      · have hf_deg1 : f.totalDegree ≤ d - 1 := by
          have := hdl.1
          rw [totalDegree_mul_of_isDomain (X_ne_zero v) hf0, totalDegree_X] at this
          omega
        have hd_pos : 1 ≤ d := by
          have := hdl.1
          rw [totalDegree_mul_of_isDomain (X_ne_zero v) hf0, totalDegree_X] at this
          omega
        have hπ := ih hdl.2 f hf hδ
        have hcorr : SoSBoolDeriv S
            ((f - X v * f) ^ 2 + (-C 2 * f ^ 2) * (X v ^ 2 - X v)) (2 * d) := by
          refine ⟨[(-C 2 * f ^ 2, X v ^ 2 - X v)], [f - X v * f], ?_, ?_, ?_⟩
          · simp only [List.mem_singleton, forall_eq]
            refine ⟨Or.inr ⟨v, rfl⟩, ?_⟩
            refine (totalDegree_mul _ _).trans ?_
            have h1 : (-C (2 : ℝ) * f ^ 2).totalDegree ≤ 2 * (d - 1) := by
              rw [neg_mul, totalDegree_neg]
              refine (totalDegree_mul _ _).trans ?_
              rw [totalDegree_C, zero_add]
              exact (totalDegree_pow _ _).trans (Nat.mul_le_mul_left 2 hf_deg1)
            have h2 : (X v ^ 2 - X v : MvPolynomial σ ℝ).totalDegree ≤ 2 :=
              Cslib.Logic.PL.Algebraic.totalDegree_boolAxiom_le (R := ℝ) v
            omega
          · simp only [List.mem_singleton, forall_eq]
            have hsub_le : (f - X v * f).totalDegree ≤ d := by
              refine (totalDegree_sub _ _).trans (max_le ?_ hdl.1)
              omega
            exact Nat.mul_le_mul_left 2 hsub_le
          · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
            ring
        have htot := hπ.add hcorr
        have heq : (-f ^ 2 + C δ) + ((f - X v * f) ^ 2 + (-C 2 * f ^ 2) * (X v ^ 2 - X v)) =
            -(X v * f) ^ 2 + C δ := by
          rw [map_ofNat]
          ring
        rwa [heq] at htot
    · exact ih hdl.2 q hq hδ
  | @rad _ f _ hf2 ih =>
    intro hdl q hq δ hδ
    rw [proofDegree_cons, max_le_iff] at hdl
    rcases List.mem_cons.mp hq with hqf | hq
    · rw [hqf]
      have hf2_deg : (f ^ 2).totalDegree ≤ d := proofDegree_le_iff.mp hdl.2 _ hf2
      have hπ := ih hdl.2 (f ^ 2) hf2 (sq_pos_of_pos hδ)
      have hsq_term : SoSBoolDeriv S ((C δ - f ^ 2) ^ 2) (2 * d) := by
        refine ⟨[], [C δ - f ^ 2], by simp, ?_, by simp⟩
        simp only [List.mem_singleton, forall_eq]
        have hsub_le : (C δ - f ^ 2).totalDegree ≤ d :=
          (totalDegree_sub _ _).trans (max_le (by simp) hf2_deg)
        exact Nat.mul_le_mul_left 2 hsub_le
      have hscaled := (hπ.add hsq_term).smul_nonneg (by positivity : 0 ≤ 1 / (2 * δ))
      have heq : C (1 / (2 * δ)) * (-(f ^ 2) ^ 2 + C (δ ^ 2) + (C δ - f ^ 2) ^ 2) =
          -f ^ 2 + C δ := by
        have h1 : C (1 / (2 * δ)) * (-(f ^ 2) ^ 2 + C (δ ^ 2) + (C δ - f ^ 2) ^ 2) =
            C (1 / (2 * δ)) * (C (2 * δ) * (-f ^ 2 + C δ)) := by
          simp only [map_pow, map_mul, map_ofNat]
          ring
        rw [h1, ← mul_assoc, ← map_mul, one_div_mul_cancel (by positivity : 2 * δ ≠ 0), map_one,
          one_mul]
      rwa [heq] at hscaled
    · exact ih hdl.2 q hq hδ
  | @sos _ f qs _ hsos ih =>
    intro hdl q hq δ hδ
    rw [proofDegree_cons, max_le_iff] at hdl
    rcases List.mem_cons.mp hq with rfl | hq
    · let rk := f ^ 2 + (qs.map fun g ↦ g ^ 2).sum
      have hrk_eq : ((f :: qs).map fun g ↦ g ^ 2).sum = rk := by simp [rk]
      have hf_deg2 : 2 * f.totalDegree ≤ d := by
        have := totalDegree_le_sum_sq (f :: qs) List.mem_cons_self
        rw [hrk_eq] at this
        exact this.trans (proofDegree_le_iff.mp hdl.2 rk hsos)
      have hqs_deg2 : ∀ g ∈ qs, 2 * g.totalDegree ≤ d := by
        intro g hg
        have := totalDegree_le_sum_sq (f :: qs) (List.mem_cons_of_mem _ hg)
        rw [hrk_eq] at this
        exact this.trans (proofDegree_le_iff.mp hdl.2 rk hsos)
      have hπ := ih hdl.2 rk hsos hδ
      let sq_cross : List (MvPolynomial σ ℝ) :=
        qs.map fun g ↦ C (Real.sqrt 2) * f * g
      let sq_pairs : List (MvPolynomial σ ℝ) :=
        qs.flatMap fun g₁ ↦ qs.map fun g₂ ↦ g₁ * g₂
      have hA : SoSBoolDeriv S
          (2 * f ^ 2 * (qs.map fun g ↦ g ^ 2).sum + ((qs.map fun g ↦ g ^ 2).sum) ^ 2)
          (2 * d) := by
        refine ⟨[], sq_cross ++ sq_pairs, by simp, ?_, ?_⟩
        · intro u hu
          rcases List.mem_append.mp hu with hu | hu
          · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hu
            have hg_le := hqs_deg2 g hg
            have hu_le : (C (Real.sqrt 2) * f * g).totalDegree ≤ f.totalDegree + g.totalDegree := by
              rw [mul_assoc]
              exact (totalDegree_mul _ _).trans (by simpa using totalDegree_mul f g)
            omega
          · obtain ⟨g₁, hg₁, hu'⟩ := List.mem_flatMap.mp hu
            obtain ⟨g₂, hg₂, rfl⟩ := List.mem_map.mp hu'
            have h1 := hqs_deg2 g₁ hg₁
            have h2 := hqs_deg2 g₂ hg₂
            have hu_le : (g₁ * g₂).totalDegree ≤ g₁.totalDegree + g₂.totalDegree :=
              totalDegree_mul g₁ g₂
            omega
        · simp only [List.map_nil, List.sum_nil, zero_add, List.map_append, List.sum_append]
          have hcross_sum : (sq_cross.map fun s ↦ s ^ 2).sum =
              2 * f ^ 2 * (qs.map fun g ↦ g ^ 2).sum := by
            dsimp [sq_cross]
            rw [List.map_map]
            have hmul_sum : ∀ l : List (MvPolynomial σ ℝ),
                (l.map ((fun s ↦ s ^ 2) ∘ fun g ↦ C (Real.sqrt 2) * f * g)).sum =
                  2 * f ^ 2 * (l.map fun g ↦ g ^ 2).sum := by
              intro l
              induction l with
              | nil => simp
              | cons g l ihl =>
                simp only [List.map_cons, List.sum_cons, Function.comp_apply, mul_pow, ← map_pow,
                  Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), map_ofNat]
                rw [ihl]
                ring
            exact hmul_sum qs
          have hpairs_sum : (sq_pairs.map fun s ↦ s ^ 2).sum =
              ((qs.map fun g ↦ g ^ 2).sum) ^ 2 := by
            dsimp [sq_pairs]
            have hrow : ∀ (g₁ : MvPolynomial σ ℝ) (l₂ : List (MvPolynomial σ ℝ)),
                ((l₂.map fun g₂ ↦ g₁ * g₂).map fun s ↦ s ^ 2).sum =
                  g₁ ^ 2 * (l₂.map fun g ↦ g ^ 2).sum := by
              intro g₁ l₂
              rw [List.map_map]
              induction l₂ with
              | nil => simp
              | cons g₂ l₂ ihl₂ =>
                rw [List.map_cons, List.sum_cons, Function.comp_apply, mul_pow, ihl₂,
                  List.map_cons, List.sum_cons, mul_add]
            have hprod_sum : ∀ l₁ l₂ : List (MvPolynomial σ ℝ),
                ((l₁.flatMap fun g₁ ↦ l₂.map fun g₂ ↦ g₁ * g₂).map fun s ↦ s ^ 2).sum =
                  (l₁.map fun g ↦ g ^ 2).sum * (l₂.map fun g ↦ g ^ 2).sum := by
              intro l₁ l₂
              induction l₁ with
              | nil => simp
              | cons g₁ l₁ ihl₁ =>
                simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons,
                  List.sum_cons, ihl₁, add_mul, hrow]
            rw [hprod_sum qs qs, sq]
          rw [hcross_sum, hpairs_sum]
      have htot := hπ.add hA
      have heq : (-rk ^ 2 + C δ) +
            (2 * f ^ 2 * (qs.map fun g ↦ g ^ 2).sum + ((qs.map fun g ↦ g ^ 2).sum) ^ 2) =
          -(f ^ 2) ^ 2 + C δ := by
        dsimp [rk]
        ring
      rwa [heq] at htot
    · exact ih hdl.2 q hq hδ

/-- **Theorem `thm:pcPSoSsim`** (`BA-SoS-full-version.tex:1052-1054`): $\mathsf{SoS + Bool}$
simulates $\mathsf{PC}^{+}$, and the simulation at most doubles the degree. -/
theorem sosBool_retrieve_refutation {S : Set (MvPolynomial σ ℝ)} {d : ℕ}
    (h : PCPlusRefutable S d) :
    SoSBoolRefutable S (2 * d) := by
  have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
  have hπ := (sosBool_approx_simulates_pcPlus h hhalf).smul_nonneg (by norm_num : (0 : ℝ) ≤ 2)
  have heq : C (2 : ℝ) * (-(1 : MvPolynomial σ ℝ) ^ 2 + C (1 / 2 : ℝ)) = -1 := by
    rw [one_pow, mul_add, mul_neg, mul_one, ← map_mul, show (2 : ℝ) * (1 / 2) = 1 by norm_num,
      map_one, map_ofNat]
    ring
  rwa [heq] at hπ

/-- **Theorem `thm:pcPSoSsim`** in `Simulates` form (`BA-SoS-full-version.tex:1052-1054`). -/
theorem sosBool_simulates_pcPlus :
    Simulates (SoSBoolRefutable (σ := σ)) (PCPlusRefutable (σ := σ) (R := ℝ)) :=
  ⟨fun d ↦ 2 * d, fun _ _ h ↦ sosBool_retrieve_refutation h⟩

/-- Introductory equivalence theorem (`BA-SoS-full-version.tex:350-353`): in the presence of the
Boolean axioms, $\mathsf{SoS}$ and $\mathsf{PC}^{+}$ simulate each other with respect to degree. -/
theorem sosBool_simEquiv_pcPlus_bool :
    SimEquiv (SoSBoolRefutable (σ := σ))
      (fun S d ↦ PCPlusRefutable (S ∪ boolAxiomSet σ ℝ) d) := by
  refine ⟨⟨fun d ↦ 2 * d, fun d S h ↦ ?_⟩,
    ⟨id, fun d S h ↦ ?_⟩⟩
  · have h2 := sosBool_retrieve_refutation h
    rw [sosBoolRefutable_iff_sosRefutable, Set.union_assoc, Set.union_self] at h2
    exact h2
  · obtain ⟨ls, hls, h1, hd⟩ := pcPlusNoRad_refutable_of_sosRefutable h
    exact ⟨ls, hls.toPCPlus, h1, hd⟩

-- Joint non-vacuity witness on non-degenerate 2-variable real polynomials:
example :
    let S_unsat : Set (MvPolynomial (Fin 2) ℝ) := {X 0 + X 1 - C 3}
    let S_sat : Set (MvPolynomial (Fin 2) ℝ) := {X 0 + X 1 - C 1}
    SoSBoolRefutable S_unsat 4 ∧ (∀ d, ¬ PCPlusRefutable (S_sat ∪ boolAxiomSet (Fin 2) ℝ) d) := by
  let S_unsat : Set (MvPolynomial (Fin 2) ℝ) := {X 0 + X 1 - C 3}
  let S_sat : Set (MvPolynomial (Fin 2) ℝ) := {X 0 + X 1 - C 1}
  refine ⟨?_, ?_⟩
  · have hsos : SoSBoolRefutable S_unsat 2 := by
      refine ⟨[(1, X 0 + X 1 - C 3), (-1, X 0 ^ 2 - X 0), (-1, X 1 ^ 2 - X 1)],
        [1 - X 0, 1 - X 1], ?_, ?_, ?_⟩
      · intro p hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl
        · refine ⟨Or.inl rfl, ?_⟩
          rw [one_mul]
          refine (totalDegree_sub _ _).trans (max_le ?_ (by simp))
          refine (totalDegree_add _ _).trans (max_le ?_ ?_) <;>
            exact (totalDegree_X _).le.trans (by decide)
        · refine ⟨Or.inr ⟨0, rfl⟩, ?_⟩
          rw [neg_one_mul, totalDegree_neg]
          exact Cslib.Logic.PL.Algebraic.totalDegree_boolAxiom_le 0
        · refine ⟨Or.inr ⟨1, rfl⟩, ?_⟩
          rw [neg_one_mul, totalDegree_neg]
          exact Cslib.Logic.PL.Algebraic.totalDegree_boolAxiom_le 1
      · intro s hs
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl
        · have hle : (1 - X 0 : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 1 :=
            (totalDegree_sub _ _).trans (max_le (by simp) (totalDegree_X_le 0))
          omega
        · have hle : (1 - X 1 : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 1 :=
            (totalDegree_sub _ _).trans (max_le (by simp) (totalDegree_X_le 1))
          omega
      · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
        have h3 : (C (3 : ℝ) : MvPolynomial (Fin 2) ℝ) = 3 := map_ofNat C 3
        rw [h3]
        ring
    obtain ⟨L, sq, hL, hsq, heq⟩ := hsos
    exact ⟨L, sq, fun p hp ↦ ⟨(hL p hp).1, (hL p hp).2.trans (by decide)⟩,
      fun s hs ↦ (hsq s hs).trans (by decide), heq⟩
  · intro d ⟨ls, hls, h1, _⟩
    let x : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
    have hx : SatisfiesEqSet x (S_sat ∪ boolAxiomSet (Fin 2) ℝ) := by
      rintro p (hp | ⟨v, rfl⟩)
      · rw [Set.mem_singleton_iff.mp hp]
        simp [x]
      · fin_cases v <;> simp [x]
    have h10 := hls.eval_eq_zero hx 1 h1
    simp at h10

end Simulations

end Papers.arxiv_2105_07531
