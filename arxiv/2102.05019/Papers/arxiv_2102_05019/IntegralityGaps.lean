module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noah Fleming, Mika Göös, Russell
   Impagliazzo, Toniann Pitassi, Robert Robere, Li-Yang Tan, Avi Wigderson, "On the Power and
   Limitations of Branch and Cut", arXiv:2102.05019, https://arxiv.org/abs/2102.05019. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_05019.RandomApplications
import CslibFrontier.Probability.PMF.Event
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Semantic Cutting Planes LP Relaxation Integrality Gaps for MAX-`k`-XOR and MAX-`k`-SAT

This module formalizes the unlabelled **Integrality Gap Theorem** (`Applications.tex:48-83`): for
every `k ≥ 6` and `ε > 0`, there exist `κ > 0` and linear density `m = C * n` such that with
probability tending to `1` as `n → ∞`:

1. For `F ~ XOR(m, n, k)`, the `⌊κ n⌋`-round `sCP` LP relaxation of `MAX-k-XOR` has integrality
   gap at least `2 - ε`.
2. For `F ~ F(m, n, k)`, the `⌊κ n⌋`-round `sCP` LP relaxation of `MAX-k-SAT` has integrality
   gap at least `2^k / (2^k - 1) - ε`.

## Main definitions

* `clauseLPHalfspace`: the linear constraint `E(c)(x) ≥ y_i` on `(x, y) ∈ ℝ^{n+m}`.
* `maxCNFLPHalfspaces`, `maxXORLPHalfspaces`: the LP relaxations (`Applications.tex:56-63`).
* `lpObjective`, `embedYOne`: objective `∑ y_i` and the `y = 1` slice embedding.

## Main results

* `maxCNFLP_integral_le_satCount`, `maxXORLP_integral_le_satCount`: integral feasibility bounds.
* `random_kXOR_scp_integrality_gap_whp`: **Integrality Gap Theorem, Part 1** (`≥ 2 - ε`).
* `random_kSAT_scp_integrality_gap_whp`: **Integrality Gap Theorem, Part 2**
  (`≥ 2^k / (2^k - 1) - ε`).
-/

public section

namespace Papers.arxiv_2102_05019

open Cslib Cslib.Logic.PL Cslib.Probability Finset

/-! ### MAX-`k`-XOR and MAX-`k`-SAT LP Relaxations -/

/-- The linear constraint `E(c)(x) ≥ y_i` (`Applications.tex:58`) on `(x, y) ∈ ℝ^{n+m}`, written
as `evalReal c.toIneq x - y_i ≥ (c.toIneq.bound : ℝ) - 1`. -/
@[expose] noncomputable def clauseLPHalfspace {n m : ℕ} (i : Fin m) (c : Clause (Fin n)) :
    RealHalfspace (n + m) where
  w := Fin.addCases (fun j => (c.toIneq.coeff j : ℝ)) (fun i' => if i' = i then -1 else 0)
  b := (c.toIneq.bound : ℝ) - 1

/-- The LP relaxation constraints for MAX-`k`-SAT on `m` clauses `cs : Fin m → Clause (Fin n)`
(`Applications.tex:56-61`): `0 ≤ x_j ≤ 1`, `0 ≤ y_i ≤ 1`, and `E(cs i)(x) ≥ y_i`. -/
@[expose] def maxCNFLPHalfspaces {n m : ℕ} (cs : Fin m → Clause (Fin n)) :
    Set (RealHalfspace (n + m)) :=
  {H | ∃ I ∈ unitCubeIneqs (n + m), H = RealHalfspace.ofIneq I} ∪
  {H | ∃ i : Fin m, H = clauseLPHalfspace i (cs i)}

/-- The LP relaxation constraints for MAX-`k`-XOR on `m` equations `ω : Fin m → KXOREq n k`
(`Applications.tex:63`): `0 ≤ x_j ≤ 1`, `0 ≤ y_i ≤ 1`, and `E(c)(x) ≥ y_i` for every clause `c`
in the CNF encoding of equation `i`. -/
@[expose] def maxXORLPHalfspaces {n m k : ℕ} (ω : Fin m → KXOREq n k) :
    Set (RealHalfspace (n + m)) :=
  {H | ∃ I ∈ unitCubeIneqs (n + m), H = RealHalfspace.ofIneq I} ∪
  {H | ∃ (i : Fin m), ∃ c ∈ CNF.parityOnEq (ω i).1.1 (ω i).2, H = clauseLPHalfspace i c}

/-- The LP maximization objective `∑_{i=0}^{m-1} y_i` (`Applications.tex:57`). -/
@[expose] def lpObjective {n m : ℕ} (z : Fin (n + m) → ℝ) : ℝ :=
  ∑ i : Fin m, z (Fin.natAdd n i)

/-- Embed `x ∈ ℝ^n` into `ℝ^{n+m}` by setting all indicator variables `y_i = 1`. -/
@[expose] def embedYOne {n m : ℕ} (x : Fin n → ℝ) : Fin (n + m) → ℝ :=
  Fin.addCases x (fun _ => 1)

/-- Restrict a halfspace `H` on `ℝ^{n+m}` to the slice `y_i = 1` for all `i : Fin m`. -/
private def restrictYOne {n m : ℕ} (H : RealHalfspace (n + m)) : RealHalfspace n where
  w := fun j => H.w (Fin.castAdd m j)
  b := H.b - ∑ i : Fin m, H.w (Fin.natAdd n i)

private theorem mem_embedYOne_iff {n m : ℕ} (H : RealHalfspace (n + m)) (x : Fin n → ℝ) :
    H.mem (embedYOne x) ↔ (restrictYOne H).mem x := by
  simp only [RealHalfspace.mem_iff, restrictYOne, embedYOne, Fin.sum_univ_add,
    Fin.addCases_left, Fin.addCases_right, mul_one]
  constructor <;> intro h <;> linarith

private theorem restrictYOne_clauseLPHalfspace {n m : ℕ} (i : Fin m) (c : Clause (Fin n)) :
    restrictYOne (clauseLPHalfspace i c) = RealHalfspace.ofIneq c.toIneq := by
  ext j
  · simp [restrictYOne, clauseLPHalfspace, RealHalfspace.ofIneq_w]
  · simp [restrictYOne, clauseLPHalfspace, RealHalfspace.ofIneq_b]

private theorem restrictYOne_unitCube_mem_or_univ {n m : ℕ} (F : CNF (Fin n))
    {I : Ineq (Fin (n + m))} (hI : I ∈ unitCubeIneqs (n + m)) :
    restrictYOne (RealHalfspace.ofIneq I) ∈ cnfHalfspaces F ∨
      ∀ x : Fin n → ℝ, (restrictYOne (RealHalfspace.ofIneq I)).mem x := by
  have hne : ∀ (j : Fin n) (x : Fin m), Fin.castAdd m j ≠ Fin.natAdd n x := fun j x h => by
    have hv := congrArg Fin.val h
    simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
    omega
  rcases mem_unitCubeIneqs_iff.1 hI with ⟨t, rfl | rfl⟩
  · refine Fin.addCases (fun j => Or.inl ?_) (fun i => Or.inr ?_) t
    · refine ⟨Ineq.nonneg j, List.mem_append_left _ (mem_unitCubeIneqs_iff.2 ⟨j, Or.inl rfl⟩), ?_⟩
      ext u
      · simp [restrictYOne, RealHalfspace.ofIneq_w, Ineq.nonneg, Finsupp.single_apply,
          Fin.ext_iff]
      · simp [restrictYOne, RealHalfspace.ofIneq_w, RealHalfspace.ofIneq_b, Ineq.nonneg,
          Finsupp.single_apply, hne]
    · intro x
      rw [← mem_embedYOne_iff, RealHalfspace.mem_ofIneq]
      simp [holdsReal_iff, evalReal_eq_sum, Ineq.nonneg, Finsupp.single_apply, embedYOne]
  · refine Fin.addCases (fun j => Or.inl ?_) (fun i => Or.inr ?_) t
    · refine ⟨Ineq.leOne j, List.mem_append_left _ (mem_unitCubeIneqs_iff.2 ⟨j, Or.inr rfl⟩), ?_⟩
      ext u
      · simp [restrictYOne, RealHalfspace.ofIneq_w, Ineq.leOne, Finsupp.single_apply,
          Fin.ext_iff]
      · simp [restrictYOne, RealHalfspace.ofIneq_w, RealHalfspace.ofIneq_b, Ineq.leOne,
          Finsupp.single_apply, hne]
    · intro x
      rw [← mem_embedYOne_iff, RealHalfspace.mem_ofIneq]
      simp [holdsReal_iff, evalReal_eq_sum, Ineq.leOne, Finsupp.single_apply, embedYOne]

/-- **LP-to-CNF `sCP` slice projection (`Applications.tex:78-80`)**: if every LP constraint
restricts on the `y = 1` slice either to a halfspace in `cnfHalfspaces F` or to a universally valid
halfspace, and `(1/2)^n` lies in the `r`-round `sCP` relaxation of `F`, then `((1/2)^n, 1^m)` lies
in the `r`-round `sCP` relaxation of the LP. -/
private theorem embedYOne_half_mem_scpRelaxation {n m r : ℕ} (hn : 0 < n) (F : CNF (Fin n))
    (Γ_LP : Set (RealHalfspace (n + m)))
    (hslice : ∀ H ∈ Γ_LP,
      restrictYOne H ∈ cnfHalfspaces F ∨ ∀ x : Fin n → ℝ, (restrictYOne H).mem x)
    (hhalf : (fun _ : Fin n => (1 / 2 : ℝ)) ∈ scpRelaxation (cnfHalfspaces F) r) :
    embedYOne (fun _ : Fin n => (1 / 2 : ℝ)) ∈ scpRelaxation Γ_LP r := by
  have hproj : ∀ {H : RealHalfspace (n + m)} {d : ℕ}, SCPDerivesInDepth Γ_LP H d →
      ∃ H' : RealHalfspace n, SCPDerivesInDepth (cnfHalfspaces F) H' d ∧
        (∀ σ : Fin n → Bool, H'.mem (boolVec σ) → (restrictYOne H).mem (boolVec σ)) ∧
        (H'.mem (fun _ => (1 / 2 : ℝ)) → (restrictYOne H).mem (fun _ => (1 / 2 : ℝ))) := by
    intro H d hder
    induction hder with
    | @hyp H hH =>
      rcases hslice H hH with hmem | huniv
      · exact ⟨restrictYOne H, .hyp hmem, fun _ h => h, fun h => h⟩
      · refine ⟨RealHalfspace.ofIneq (Ineq.nonneg ⟨0, hn⟩),
          .hyp ⟨Ineq.nonneg ⟨0, hn⟩,
            List.mem_append_left _ (mem_unitCubeIneqs_iff.2 ⟨⟨0, hn⟩, Or.inl rfl⟩), rfl⟩,
          fun _ _ => huniv _, fun _ => huniv _⟩
    | @deduct H₁ H₂ H d₁ d₂ _ _ hsound ih₁ ih₂ =>
      obtain ⟨H'₁, hder₁, hbool₁, -⟩ := ih₁
      obtain ⟨H'₂, hder₂, hbool₂, -⟩ := ih₂
      refine ⟨restrictYOne H, .deduct hder₁ hder₂ fun σ h1 h2 => ?_, fun _ h => h, fun h => h⟩
      have hemb : embedYOne (m := m) (boolVec σ) =
          boolVec (Fin.addCases σ (fun _ : Fin m => true)) := by
        ext t
        refine Fin.addCases (fun j => ?_) (fun i => ?_) t <;>
          simp [embedYOne, boolVec_eq_ite]
      have h1' : H₁.mem (boolVec (Fin.addCases σ (fun _ : Fin m => true))) := by
        rw [← hemb, mem_embedYOne_iff]; exact hbool₁ σ h1
      have h2' : H₂.mem (boolVec (Fin.addCases σ (fun _ : Fin m => true))) := by
        rw [← hemb, mem_embedYOne_iff]; exact hbool₂ σ h2
      have h' := hsound (Fin.addCases σ (fun _ : Fin m => true)) h1' h2'
      rwa [← hemb, mem_embedYOne_iff] at h'
  intro H d hd hder
  obtain ⟨H', hder', -, hhalf'⟩ := hproj hder
  rw [mem_embedYOne_iff]
  exact hhalf' (hhalf H' d hd hder')

/-- Helper: if `clauseLPHalfspace i c` holds at `boolVec τ` and `τ (Fin.natAdd n i) = true`, then
`c` is satisfied by the `x`-projection of `τ`. -/
private theorem clause_eval_of_clauseLPHalfspace {n m : ℕ} {i : Fin m} {c : Clause (Fin n)}
    {τ : Fin (n + m) → Bool} (hy : τ (Fin.natAdd n i) = true)
    (hcl : (clauseLPHalfspace i c).mem (boolVec τ)) :
    c.eval (fun j => τ (Fin.castAdd m j)) = true := by
  rw [← Clause.holds_toIneq_iff, ← holdsReal_boolVec_iff]
  simp only [RealHalfspace.mem_iff, clauseLPHalfspace, Fin.sum_univ_add, Fin.addCases_left,
    Fin.addCases_right, boolVec_eq_ite] at hcl
  have hsum_y : (∑ x : Fin m, (if x = i then (-1 : ℝ) else 0) *
      if τ (Fin.natAdd n x) = true then 1 else 0) = -1 := by
    rw [Finset.sum_eq_single i]
    · simp [hy]
    · intro x _ hx; simp [hx]
    · intro h; exact (h (Finset.mem_univ i)).elim
  rw [hsum_y] at hcl
  have hev : evalReal c.toIneq (boolVec fun j => τ (Fin.castAdd m j)) =
      ∑ j : Fin n, (c.toIneq.coeff j : ℝ) *
        if τ (Fin.castAdd m j) = true then 1 else 0 := rfl
  rw [holdsReal_iff, hev]
  linarith

/-- Soundness of the MAX-`k`-SAT LP on integral `{0, 1}` feasible points: every integral feasible
point `(x, y) ∈ {0, 1}^{n+m}` has objective value at most the number of clauses satisfied by `x`. -/
theorem maxCNFLP_integral_le_satCount {n m : ℕ} (cs : Fin m → Clause (Fin n))
    (τ : Fin (n + m) → Bool)
    (hfeas : ∀ H ∈ maxCNFLPHalfspaces cs, H.mem (boolVec τ)) :
    lpObjective (boolVec τ) ≤
      ((Finset.univ.filter fun i : Fin m =>
        (cs i).eval (fun j => τ (Fin.castAdd m j)) = true).card : ℝ) := by
  rw [lpObjective, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases hy : τ (Fin.natAdd n i) = true
  · have hsat := clause_eval_of_clauseLPHalfspace hy (hfeas _ (Or.inr ⟨i, rfl⟩))
    simp [hy, hsat]
  · simp [hy]
    split_ifs <;> norm_num

/-- Soundness of the MAX-`k`-XOR LP on integral `{0, 1}` feasible points: every integral feasible
point `(x, y) ∈ {0, 1}^{n+m}` has objective value at most the number of `k`-XOR equations satisfied
by `x`. -/
theorem maxXORLP_integral_le_satCount {n m k : ℕ} (ω : Fin m → KXOREq n k)
    (τ : Fin (n + m) → Bool)
    (hfeas : ∀ H ∈ maxXORLPHalfspaces ω, H.mem (boolVec τ)) :
    lpObjective (boolVec τ) ≤
      ((Finset.univ.filter fun i : Fin m =>
        parityOn (ω i).1.1 (fun j => τ (Fin.castAdd m j)) = (ω i).2).card : ℝ) := by
  rw [lpObjective, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases hy : τ (Fin.natAdd n i) = true
  · have hsat : parityOn (ω i).1.1 (fun j => τ (Fin.castAdd m j)) = (ω i).2 := by
      rw [← CNF.eval_parityOnEq_eq_true_iff, CNF.eval_eq_true_iff]
      intro c hc
      exact clause_eval_of_clauseLPHalfspace hy (hfeas _ (Or.inr ⟨i, c, hc, rfl⟩))
    simp [hy, hsat]
  · simp [hy]
    split_ifs <;> norm_num

/-- **Integrality Gap Theorem, Part 1 (`Applications.tex:66-69`)**: for every `ε > 0` and `k ≥ 6`,
there exist `κ > 0` and linear density `C ≥ 1` (`m = C * n`) such that with probability tending
to `1` as `n → ∞` for `F ~ XOR(C * n, n, k)`:
* there exists a fractional point `z*` in the `⌊κ n⌋`-round `sCP` relaxation of
  `maxXORLPHalfspaces F` achieving `lpObjective z* = m`, while
* every integral feasible solution `boolVec τ` satisfies
  `(2 - ε) * lpObjective (boolVec τ) ≤ lpObjective z*` (integrality gap at least `2 - ε`). -/
theorem random_kXOR_scp_integrality_gap_whp (k : ℕ) (hk6 : 6 ≤ k) {ε : ℝ} (hε : 0 < ε) :
    ∃ (C : ℕ) (κ : ℝ), 1 ≤ C ∧ 0 < κ ∧
      ∀ δ : ℝ, 0 < δ → ∃ N₀ : ℕ, k ≤ N₀ ∧ ∀ n ≥ N₀, ∀ (hn : k ≤ n),
        1 - δ ≤ ((randKXOR n (C * n) k hn).toOuterMeasure
          {ω | ∃ z : Fin (n + C * n) → ℝ,
            z ∈ scpRelaxation (maxXORLPHalfspaces ω) ⌊κ * (n : ℝ)⌋₊ ∧
            lpObjective z = ((C * n : ℕ) : ℝ) ∧
            ∀ τ : Fin (n + C * n) → Bool,
              (∀ H ∈ maxXORLPHalfspaces ω, H.mem (boolVec τ)) →
              (2 - ε) * lpObjective (boolVec τ) ≤ lpObjective z}).toReal := by
  classical
  set γ : ℝ := min (1 / 4) (ε / 4)
  have hγ_pos : 0 < γ := lt_min (by norm_num) (by linarith)
  obtain ⟨C₀, hC₀⟩ := exists_nat_gt (1 / γ ^ 2)
  let C : ℕ := max C₀ 1
  have hC1 : 1 ≤ C := le_max_right _ _
  have hCγ : 2 ≤ 2 * (C : ℝ) * γ ^ 2 := by
    have h1 : 1 / γ ^ 2 < (C : ℝ) := hC₀.trans_le (by exact_mod_cast le_max_left C₀ 1)
    have h2 : 1 < (C : ℝ) * γ ^ 2 := (div_lt_iff₀ (by positivity)).1 h1
    linarith
  let D : ℕ := 32 * ((3 * C) ^ 5 * 3 ^ (5 * k) * k ^ 6)
  have hD_pos : 0 < D := by dsimp [D]; positivity
  let κ : ℝ := 1 / (8 * (D : ℝ))
  refine ⟨C, κ, hC1, by dsimp [κ]; positivity, fun δ hδ => ?_⟩
  obtain ⟨N_exp, hN_exp_k, hExp⟩ :=
    random_kXOR_boundaryExpander_whp k C hk6 hC1 (δ / 2) (half_pos hδ)
  obtain ⟨N_sat, hN_sat⟩ : ∃ N_sat : ℕ, (1 / 2 : ℝ) ^ N_sat < δ / 2 := by
    obtain ⟨M, hM⟩ := exists_nat_gt (2 / δ)
    refine ⟨M, ?_⟩
    have hpow : (M : ℝ) < (2 : ℝ) ^ M := by exact_mod_cast Nat.lt_two_pow_self (n := M)
    rw [one_div, inv_pow, inv_lt_iff_one_lt_mul₀ (by positivity)]
    linarith [(div_lt_iff₀ hδ).1 (hM.trans hpow)]
  refine ⟨max (max N_exp N_sat) (2 * D), le_trans hN_exp_k (le_trans (le_max_left _ _)
    (le_max_left _ _)), fun n hn_ge hn => ?_⟩
  have hn_exp : N_exp ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hn_ge)
  have hn_sat : N_sat ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hn_ge)
  have hn_2D : 2 * D ≤ n := le_trans (le_max_right _ _) hn_ge
  have hr_pos : 0 < n / D := Nat.div_pos (by omega) hD_pos
  let E₁ : Set (Fin (C * n) → KXOREq n k) :=
    {ω | IsBoundaryExpander (constraintGraph (xorSampleToParitySystem ω)) (n / D) ((3 / 5 : ℝ) + 3)}
  let E₂ : Set (Fin (C * n) → KXOREq n k) :=
    {ω | ¬ ∃ σ : Fin n → Bool,
      ((1 / 2 : ℝ) + γ) * ((C * n : ℕ) : ℝ) ≤
        ((Finset.univ.filter fun i : Fin (C * n) => parityOn (ω i).1.1 σ = (ω i).2).card : ℝ)}
  have hfail1 : ((randKXOR n (C * n) k hn).toOuterMeasure E₁ᶜ).toReal < δ / 2 :=
    hExp n hn_exp hn
  have hfail2 : ((randKXOR n (C * n) k hn).toOuterMeasure E₂ᶜ).toReal < δ / 2 := by
    have : Nonempty (KXOREq n k) := ⟨(defaultKSubset hn, false)⟩
    have hhoeff := uniform_pi_max_sat_le_whp (α := KXOREq n k) (n := n) (m := C * n)
      (fun σ e => parityOn e.1.1 σ = e.2) (p₀ := 1 / 2) (γ := γ) hγ_pos.le
      (kXOR_sat_mean hn)
    have hcompl_eq : E₂ᶜ = {ω | ∃ σ : Fin n → Bool,
        ((1 / 2 : ℝ) + γ) * ((C * n : ℕ) : ℝ) ≤
          ((Finset.univ.filter fun i : Fin (C * n) =>
            parityOn (ω i).1.1 σ = (ω i).2).card : ℝ)} := by
      ext ω; simp [E₂]
    rw [hcompl_eq]
    have hexp_le : Real.exp (-2 * ((C * n : ℕ) : ℝ) * γ ^ 2) ≤ Real.exp (-2 : ℝ) ^ n := by
      rw [← Real.exp_nat_mul]
      refine Real.exp_le_exp.2 ?_
      have hn_nonneg : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      push_cast; nlinarith
    have hlt_half : (2 : ℝ) ^ n * Real.exp (-2 * ((C * n : ℕ) : ℝ) * γ ^ 2) ≤
        (1 / 2 : ℝ) ^ n := by
      calc (2 : ℝ) ^ n * Real.exp (-2 * ((C * n : ℕ) : ℝ) * γ ^ 2)
          ≤ (2 : ℝ) ^ n * Real.exp (-2 : ℝ) ^ n :=
            mul_le_mul_of_nonneg_left hexp_le (by positivity)
        _ = (2 * Real.exp (-2 : ℝ)) ^ n := (mul_pow _ _ _).symm
        _ ≤ (1 / 2 : ℝ) ^ n := pow_le_pow_left₀ (by positivity) two_mul_exp_neg_two_lt_half.le n
    exact (hhoeff.trans hlt_half).trans_lt
      ((pow_le_pow_of_le_one (by norm_num) (by norm_num) hn_sat).trans_lt hN_sat)
  have hinter := prob_inter_ge_one_sub (randKXOR n (C * n) k hn) E₁ E₂ hfail1 hfail2
  refine hinter.trans (ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
    (MeasureTheory.measure_mono fun ω hω => ?_))
  rcases hω with ⟨hE₁, hE₂⟩
  refine ⟨embedYOne (fun _ : Fin n => (1 / 2 : ℝ)), ?_, ?_, fun τ hfeas => ?_⟩
  · have hd_lt : 2 * (⌊κ * (n : ℝ)⌋₊ : ℝ) < ((n / D : ℕ) : ℝ) * (3 / 5 : ℝ) := by
      have hfl : (⌊κ * (n : ℝ)⌋₊ : ℝ) ≤ κ * (n : ℝ) := Nat.floor_le (by dsimp [κ]; positivity)
      have hdiv : (n : ℝ) / (2 * (D : ℝ)) ≤ ((n / D : ℕ) : ℝ) := by
        have h1 : n < D * (n / D + 1) := Nat.lt_mul_div_succ n hD_pos
        have h2 : n ≤ 2 * D * (n / D) := by have : 1 ≤ n / D := hr_pos; nlinarith
        have h2R : (n : ℝ) ≤ (2 * (D : ℝ)) * ((n / D : ℕ) : ℝ) := by exact_mod_cast h2
        rw [div_le_iff₀ (by positivity)]; linarith
      have hn_posR : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
      have hDR : (0 : ℝ) < D := Nat.cast_pos.2 hD_pos
      have hnd : 0 < (n : ℝ) / (D : ℝ) := div_pos hn_posR hDR
      have hL : 2 * (κ * (n : ℝ)) = (1 / 4 : ℝ) * ((n : ℝ) / (D : ℝ)) := by dsimp [κ]; ring
      have hR : ((n : ℝ) / (2 * (D : ℝ))) * (3 / 5 : ℝ) = (3 / 10 : ℝ) * ((n : ℝ) / (D : ℝ)) := by
        ring
      have hlt : 2 * (κ * (n : ℝ)) < ((n : ℝ) / (2 * (D : ℝ))) * (3 / 5 : ℝ) := by
        rw [hL, hR]; nlinarith
      linarith [mul_le_mul_of_nonneg_right hdiv (by norm_num : (0 : ℝ) ≤ 3 / 5)]
    have hhalf := half_mem_scpRelaxation_of_expander (xorSampleToParitySystem ω) hr_pos
      (by norm_num : (0 : ℝ) < 3 / 5) hE₁ hd_lt
    refine embedYOne_half_mem_scpRelaxation (by omega : 0 < n) (xorSampleCNF ω)
      (maxXORLPHalfspaces ω) (fun H hH => ?_) hhalf
    rcases hH with ⟨I, hI, rfl⟩ | ⟨i, c, hc, rfl⟩
    · exact restrictYOne_unitCube_mem_or_univ (xorSampleCNF ω) hI
    · left
      rw [restrictYOne_clauseLPHalfspace]
      refine ⟨c.toIneq, List.mem_append_right _ (List.mem_map.2 ⟨c, ?_, rfl⟩), rfl⟩
      exact mem_xorSampleCNF_iff.2 ⟨i, hc⟩
  · simp [lpObjective, embedYOne]
  · have hobj_z : lpObjective (embedYOne (m := C * n) (fun _ : Fin n => (1 / 2 : ℝ))) =
        ((C * n : ℕ) : ℝ) := by
      simp [lpObjective, embedYOne]
    rw [hobj_z]
    have hint := maxXORLP_integral_le_satCount ω τ hfeas
    have hlt_sat : ((Finset.univ.filter fun i : Fin (C * n) =>
        parityOn (ω i).1.1 (fun j => τ (Fin.castAdd (C * n) j)) = (ω i).2).card : ℝ) <
        ((1 / 2 : ℝ) + γ) * ((C * n : ℕ) : ℝ) := by
      by_contra hge
      push Not at hge
      exact hE₂ ⟨fun j => τ (Fin.castAdd (C * n) j), hge⟩
    have hobj_nonneg : 0 ≤ lpObjective (boolVec τ) := by
      rw [lpObjective]
      refine Finset.sum_nonneg fun i _ => ?_
      simp only [boolVec_eq_ite]; split_ifs <;> norm_num
    have hprod : (2 - ε) * ((1 / 2 : ℝ) + γ) ≤ 1 := by
      have hγ_le : γ ≤ ε / 4 := min_le_right _ _
      by_cases h2ε : 2 - ε ≤ 0
      · have : (2 - ε) * ((1 / 2 : ℝ) + γ) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg h2ε (by linarith)
        linarith
      · push Not at h2ε
        have : (2 - ε) * ((1 / 2 : ℝ) + γ) ≤ (2 - ε) * ((1 / 2 : ℝ) + ε / 4) :=
          mul_le_mul_of_nonneg_left (by linarith) h2ε.le
        nlinarith
    by_cases h2ε : 2 - ε ≤ 0
    · have : (2 - ε) * lpObjective (boolVec τ) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg h2ε hobj_nonneg
      linarith [Nat.cast_nonneg (α := ℝ) (C * n)]
    · push Not at h2ε
      calc (2 - ε) * lpObjective (boolVec τ)
          ≤ (2 - ε) * (((1 / 2 : ℝ) + γ) * ((C * n : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left (hint.trans hlt_sat.le) h2ε.le
        _ = ((2 - ε) * ((1 / 2 : ℝ) + γ)) * ((C * n : ℕ) : ℝ) := by ring
        _ ≤ 1 * ((C * n : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_right hprod (Nat.cast_nonneg _)
        _ = ((C * n : ℕ) : ℝ) := one_mul _

/-- **Integrality Gap Theorem, Part 2 (`Applications.tex:70`)**: for every `ε > 0` and `k ≥ 6`,
there exist `κ > 0` and linear density `C ≥ 1` (`m = C * n`) such that with probability tending
to `1` as `n → ∞` for `F ~ F(C * n, n, k)`:
* there exists a fractional point `z*` in the `⌊κ n⌋`-round `sCP` relaxation of
  `maxCNFLPHalfspaces (fun i => (F i).toClause)` achieving `lpObjective z* = m`, while
* every integral feasible solution `boolVec τ` satisfies
  `((2^k / (2^k - 1)) - ε) * lpObjective (boolVec τ) ≤ lpObjective z*`. -/
theorem random_kSAT_scp_integrality_gap_whp (k : ℕ) (hk6 : 6 ≤ k) {ε : ℝ} (hε : 0 < ε) :
    ∃ (C : ℕ) (κ : ℝ), 1 ≤ C ∧ 0 < κ ∧
      ∀ δ : ℝ, 0 < δ → ∃ N₀ : ℕ, k ≤ N₀ ∧ ∀ n ≥ N₀, ∀ (hn : k ≤ n),
        1 - δ ≤ ((randKCNF n (C * n) k hn).toOuterMeasure
          {ω | ∃ z : Fin (n + C * n) → ℝ,
            z ∈ scpRelaxation (maxCNFLPHalfspaces fun i => (ω i).toClause) ⌊κ * (n : ℝ)⌋₊ ∧
            lpObjective z = ((C * n : ℕ) : ℝ) ∧
            ∀ τ : Fin (n + C * n) → Bool,
              (∀ H ∈ maxCNFLPHalfspaces (fun i => (ω i).toClause), H.mem (boolVec τ)) →
              ((2 : ℝ) ^ k / ((2 : ℝ) ^ k - 1) - ε) * lpObjective (boolVec τ) ≤
                lpObjective z}).toReal := by
  classical
  set q : ℝ := (2 : ℝ) ^ k
  have hq2 : (2 : ℝ) ≤ q := by
    have : 2 ≤ 2 ^ k := le_trans (by norm_num : 2 ≤ 2 ^ 6) (Nat.pow_le_pow_right (by norm_num) hk6)
    dsimp [q]; exact_mod_cast this
  set γ : ℝ := min (1 / (2 * q)) (ε / 4)
  have hγ_pos : 0 < γ := lt_min (by positivity) (by linarith)
  obtain ⟨C₀, hC₀⟩ := exists_nat_gt (1 / γ ^ 2)
  let C : ℕ := max C₀ 1
  have hC1 : 1 ≤ C := le_max_right _ _
  have hCγ : 2 ≤ 2 * (C : ℝ) * γ ^ 2 := by
    have h1 : 1 / γ ^ 2 < (C : ℝ) := hC₀.trans_le (by exact_mod_cast le_max_left C₀ 1)
    have h2 : 1 < (C : ℝ) * γ ^ 2 := (div_lt_iff₀ (by positivity)).1 h1
    linarith
  let D : ℕ := 32 * ((3 * C) ^ 5 * 3 ^ (5 * k) * k ^ 6)
  have hD_pos : 0 < D := by dsimp [D]; positivity
  let κ : ℝ := 1 / (8 * (D : ℝ))
  refine ⟨C, κ, hC1, by dsimp [κ]; positivity, fun δ hδ => ?_⟩
  obtain ⟨N_exp, hN_exp_k, hExp⟩ :=
    random_kXOR_boundaryExpander_whp k C hk6 hC1 (δ / 2) (half_pos hδ)
  obtain ⟨N_sat, hN_sat⟩ : ∃ N_sat : ℕ, (1 / 2 : ℝ) ^ N_sat < δ / 2 := by
    obtain ⟨M, hM⟩ := exists_nat_gt (2 / δ)
    refine ⟨M, ?_⟩
    have hpow : (M : ℝ) < (2 : ℝ) ^ M := by exact_mod_cast Nat.lt_two_pow_self (n := M)
    rw [one_div, inv_pow, inv_lt_iff_one_lt_mul₀ (by positivity)]
    linarith [(div_lt_iff₀ hδ).1 (hM.trans hpow)]
  refine ⟨max (max N_exp N_sat) (2 * D), le_trans hN_exp_k (le_trans (le_max_left _ _)
    (le_max_left _ _)), fun n hn_ge hn => ?_⟩
  have hn_exp : N_exp ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hn_ge)
  have hn_sat : N_sat ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hn_ge)
  have hn_2D : 2 * D ≤ n := le_trans (le_max_right _ _) hn_ge
  have hr_pos : 0 < n / D := Nat.div_pos (by omega) hD_pos
  let push : (Fin (C * n) → KClause n k) → (Fin (C * n) → KXOREq n k) :=
    fun ω i => kClauseToKXOR (ω i)
  let E₁ : Set (Fin (C * n) → KClause n k) :=
    {ω | IsBoundaryExpander (constraintGraph (xorSampleToParitySystem (push ω)))
      (n / D) ((3 / 5 : ℝ) + 3)}
  let E₂ : Set (Fin (C * n) → KClause n k) :=
    {ω | ¬ ∃ σ : Fin n → Bool,
      ((1 - 1 / q) + γ) * ((C * n : ℕ) : ℝ) ≤
        ((Finset.univ.filter fun i : Fin (C * n) => (ω i).toClause.eval σ = true).card : ℝ)}
  have hfail1 : ((randKCNF n (C * n) k hn).toOuterMeasure E₁ᶜ).toReal < δ / 2 := by
    have hmap_eq : (randKCNF n (C * n) k hn).toOuterMeasure E₁ᶜ =
        (randKXOR n (C * n) k hn).toOuterMeasure
          {ω | ¬ IsBoundaryExpander (constraintGraph (xorSampleToParitySystem ω))
            (n / D) ((3 / 5 : ℝ) + 3)} := by
      rw [← randKCNF_map_eq_randKXOR (by omega : 0 < k) hn, PMF.toOuterMeasure_map_apply]
      rfl
    rw [hmap_eq]
    exact hExp n hn_exp hn
  have hfail2 : ((randKCNF n (C * n) k hn).toOuterMeasure E₂ᶜ).toReal < δ / 2 := by
    have : Nonempty (KClause n k) := ⟨(defaultKSubset hn, fun _ => false)⟩
    have hhoeff := uniform_pi_max_sat_le_whp (α := KClause n k) (n := n) (m := C * n)
      (fun σ c => c.toClause.eval σ = true) (p₀ := 1 - 1 / q) (γ := γ) hγ_pos.le
      (kClause_sat_mean hn)
    have hcompl_eq : E₂ᶜ = {ω | ∃ σ : Fin n → Bool,
        ((1 - 1 / q) + γ) * ((C * n : ℕ) : ℝ) ≤
          ((Finset.univ.filter fun i : Fin (C * n) =>
            (ω i).toClause.eval σ = true).card : ℝ)} := by
      ext ω; simp [E₂]
    rw [hcompl_eq]
    have hexp_le : Real.exp (-2 * ((C * n : ℕ) : ℝ) * γ ^ 2) ≤ Real.exp (-2 : ℝ) ^ n := by
      rw [← Real.exp_nat_mul]
      refine Real.exp_le_exp.2 ?_
      have hn_nonneg : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      push_cast; nlinarith
    have hlt_half : (2 : ℝ) ^ n * Real.exp (-2 * ((C * n : ℕ) : ℝ) * γ ^ 2) ≤
        (1 / 2 : ℝ) ^ n := by
      calc (2 : ℝ) ^ n * Real.exp (-2 * ((C * n : ℕ) : ℝ) * γ ^ 2)
          ≤ (2 : ℝ) ^ n * Real.exp (-2 : ℝ) ^ n :=
            mul_le_mul_of_nonneg_left hexp_le (by positivity)
        _ = (2 * Real.exp (-2 : ℝ)) ^ n := (mul_pow _ _ _).symm
        _ ≤ (1 / 2 : ℝ) ^ n := pow_le_pow_left₀ (by positivity) two_mul_exp_neg_two_lt_half.le n
    exact (hhoeff.trans hlt_half).trans_lt
      ((pow_le_pow_of_le_one (by norm_num) (by norm_num) hn_sat).trans_lt hN_sat)
  have hinter := prob_inter_ge_one_sub (randKCNF n (C * n) k hn) E₁ E₂ hfail1 hfail2
  refine hinter.trans (ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
    (MeasureTheory.measure_mono fun ω hω => ?_))
  rcases hω with ⟨hE₁, hE₂⟩
  refine ⟨embedYOne (fun _ : Fin n => (1 / 2 : ℝ)), ?_, ?_, fun τ hfeas => ?_⟩
  · have hd_lt : 2 * (⌊κ * (n : ℝ)⌋₊ : ℝ) < ((n / D : ℕ) : ℝ) * (3 / 5 : ℝ) := by
      have hfl : (⌊κ * (n : ℝ)⌋₊ : ℝ) ≤ κ * (n : ℝ) := Nat.floor_le (by dsimp [κ]; positivity)
      have hdiv : (n : ℝ) / (2 * (D : ℝ)) ≤ ((n / D : ℕ) : ℝ) := by
        have h1 : n < D * (n / D + 1) := Nat.lt_mul_div_succ n hD_pos
        have h2 : n ≤ 2 * D * (n / D) := by have : 1 ≤ n / D := hr_pos; nlinarith
        have h2R : (n : ℝ) ≤ (2 * (D : ℝ)) * ((n / D : ℕ) : ℝ) := by exact_mod_cast h2
        rw [div_le_iff₀ (by positivity)]; linarith
      have hn_posR : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
      have hDR : (0 : ℝ) < D := Nat.cast_pos.2 hD_pos
      have hnd : 0 < (n : ℝ) / (D : ℝ) := div_pos hn_posR hDR
      have hL : 2 * (κ * (n : ℝ)) = (1 / 4 : ℝ) * ((n : ℝ) / (D : ℝ)) := by dsimp [κ]; ring
      have hR : ((n : ℝ) / (2 * (D : ℝ))) * (3 / 5 : ℝ) = (3 / 10 : ℝ) * ((n : ℝ) / (D : ℝ)) := by
        ring
      have hlt : 2 * (κ * (n : ℝ)) < ((n : ℝ) / (2 * (D : ℝ))) * (3 / 5 : ℝ) := by
        rw [hL, hR]; nlinarith
      linarith [mul_le_mul_of_nonneg_right hdiv (by norm_num : (0 : ℝ) ≤ 3 / 5)]
    have hhalf := half_mem_scpRelaxation_of_expander (xorSampleToParitySystem (push ω)) hr_pos
      (by norm_num : (0 : ℝ) < 3 / 5) hE₁ hd_lt
    refine embedYOne_half_mem_scpRelaxation (by omega : 0 < n) (xorSampleCNF (push ω))
      (maxCNFLPHalfspaces fun i => (ω i).toClause) (fun H hH => ?_) hhalf
    rcases hH with ⟨I, hI, rfl⟩ | ⟨i, rfl⟩
    · exact restrictYOne_unitCube_mem_or_univ (xorSampleCNF (push ω)) hI
    · left
      rw [restrictYOne_clauseLPHalfspace]
      obtain ⟨c', hc', hfin⟩ := exists_mem_parityOnEq_toFinset_eq (ω i)
      have hineq : (ω i).toClause.toIneq = c'.toIneq := by
        simp [Clause.toIneq, hfin]
      rw [hineq]
      refine ⟨c'.toIneq, List.mem_append_right _ (List.mem_map.2 ⟨c', ?_, rfl⟩), rfl⟩
      exact mem_xorSampleCNF_iff.2 ⟨i, hc'⟩
  · simp [lpObjective, embedYOne]
  · have hobj_z : lpObjective (embedYOne (m := C * n) (fun _ : Fin n => (1 / 2 : ℝ))) =
        ((C * n : ℕ) : ℝ) := by
      simp [lpObjective, embedYOne]
    rw [hobj_z]
    have hint := maxCNFLP_integral_le_satCount (fun i => (ω i).toClause) τ hfeas
    have hlt_sat : ((Finset.univ.filter fun i : Fin (C * n) =>
        (ω i).toClause.eval (fun j => τ (Fin.castAdd (C * n) j)) = true).card : ℝ) <
        ((1 - 1 / q) + γ) * ((C * n : ℕ) : ℝ) := by
      by_contra hge
      push Not at hge
      exact hE₂ ⟨fun j => τ (Fin.castAdd (C * n) j), hge⟩
    have hobj_nonneg : 0 ≤ lpObjective (boolVec τ) := by
      rw [lpObjective]
      refine Finset.sum_nonneg fun i _ => ?_
      simp only [boolVec_eq_ite]; split_ifs <;> norm_num
    have hprod : (q / (q - 1) - ε) * ((1 - 1 / q) + γ) ≤ 1 := by
      have hγ_le : γ ≤ ε / 4 := min_le_right _ _
      have hq1_pos : (0 : ℝ) < q - 1 := by linarith
      have hq_pos : (0 : ℝ) < q := by linarith
      have h1_sub : 1 - 1 / q = (q - 1) / q := by field_simp
      have hmul_id : (q / (q - 1)) * (1 - 1 / q) = 1 := by rw [h1_sub]; field_simp
      have hratio_le2 : q / (q - 1) ≤ 2 := by rw [div_le_iff₀ hq1_pos]; linarith
      have h1sub_ge : (1 / 2 : ℝ) ≤ 1 - 1 / q := by
        rw [h1_sub, div_le_div_iff₀ (by norm_num) hq_pos]; linarith
      have h1 : (q / (q - 1) - ε) * ((1 - 1 / q) + γ) =
          1 + (q / (q - 1)) * γ - ε * (1 - 1 / q) - ε * γ := by
        calc (q / (q - 1) - ε) * ((1 - 1 / q) + γ)
            = (q / (q - 1)) * (1 - 1 / q) + (q / (q - 1)) * γ -
                ε * (1 - 1 / q) - ε * γ := by ring
          _ = 1 + (q / (q - 1)) * γ - ε * (1 - 1 / q) - ε * γ := by rw [hmul_id]
      rw [h1]
      have h2 : (q / (q - 1)) * γ ≤ 2 * γ := mul_le_mul_of_nonneg_right hratio_le2 hγ_pos.le
      have h3 : ε * (1 / 2 : ℝ) ≤ ε * (1 - 1 / q) := mul_le_mul_of_nonneg_left h1sub_ge hε.le
      have h4 : 0 ≤ ε * γ := mul_nonneg hε.le hγ_pos.le
      linarith
    by_cases hg : q / (q - 1) - ε ≤ 0
    · have : (q / (q - 1) - ε) * lpObjective (boolVec τ) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hg hobj_nonneg
      linarith [Nat.cast_nonneg (α := ℝ) (C * n)]
    · push Not at hg
      calc (q / (q - 1) - ε) * lpObjective (boolVec τ)
          ≤ (q / (q - 1) - ε) * (((1 - 1 / q) + γ) * ((C * n : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left (hint.trans hlt_sat.le) hg.le
        _ = ((q / (q - 1) - ε) * ((1 - 1 / q) + γ)) * ((C * n : ℕ) : ℝ) := by ring
        _ ≤ 1 * ((C * n : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_right hprod (Nat.cast_nonneg _)
        _ = ((C * n : ℕ) : ℝ) := one_mul _

end Papers.arxiv_2102_05019
