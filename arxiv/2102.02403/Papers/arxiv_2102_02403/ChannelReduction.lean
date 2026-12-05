module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nandini Negi, Aranya Chakrabortty,
   "Optimal Co-Designs of Communication and Control in Bandwidth-Constrained Cyber-Physical
   Systems", arXiv:2102.02403 (v1), https://arxiv.org/abs/2102.02403. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2102_02403.TopologyRedesign

import Mathlib.Tactic

/-!
# Channel Reduction and Repaired Proposition 2

This module formalizes the off-diagonal block density condition (`(54)` / ``),
the ratio identity (`(89)` / ``) and sharp upper bound `(C3)`
(`(94)` / ``), repaired Proposition 2 (``), and the combined Lemma 3 +
Proposition 2 total intra-layer delay reduction corollary from Section VI and Appendix I of Nandini
Negi and Aranya Chakrabortty, *Optimal Co-Designs of Communication and Control in
Bandwidth-Constrained Cyber-Physical Systems* (`arXiv:2102.02403v1`).

## Main declarations

- `Papers.arxiv_2102_02403.totalOffDiagBlocks`,
  `Papers.arxiv_2102_02403.outgoingIntraLinks_le_ncn_sub_one`,
  `Papers.arxiv_2102_02403.totalOffDiagBlocks_le_intraChannelCount`: bounds on total nonzero
  off-diagonal blocks and intra-layer channel counts.
- `Papers.arxiv_2102_02403.offDiagDensityLe`,
  `Papers.arxiv_2102_02403.offDiagDensityLe_iff_mul`: off-diagonal block density inequality
  between reduced and initial topologies.
- `Papers.arxiv_2102_02403.intraChannelCount_add_other_nVec_mul_outgoing`,
  `Papers.arxiv_2102_02403.phi_ratio_le_n_sub_one`,
  `Papers.arxiv_2102_02403.exists_phi_ratio_eq_n_sub_one`: sharp channel-ratio bound
  `\phi \le n - 1`.
- `Papers.arxiv_2102_02403.intraChannelCount_lt_of_offDiagDensityLe`,
  `Papers.arxiv_2102_02403.intraTransDelay_lt_of_offDiagDensityLe`,
  `Papers.arxiv_2102_02403.repaired_prop2_of_le`,
  `Papers.arxiv_2102_02403.repaired_prop2_of_gt`,
  `Papers.arxiv_2102_02403.exists_repaired_prop2_of_le`,
  `Papers.arxiv_2102_02403.exists_repaired_prop2_of_gt`,
  `Papers.arxiv_2102_02403.intraDelay_lt_of_worstPropDelay_le`: repaired channel-reduction and
  intra-layer delay decrease theorems.

## Source correspondence

- Proposition 2 (``, ``) and Appendix I (`(89)`, `(94)`,
  ``, ``).

## Formalization Notes

Proposition 2 in the source text omits the dimension lower bound `n \ge 3` (or `m \ge 3`), the
strict positivity condition `0 < n_{cc}(K^*, T_{in})`, and the CN rent-vs.-compute trade-off
condition ensuring `S_{CN}(T_N) \le S_{CN}(T_{in})`. See `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2102_02403

section ChannelReduction

/-- Total number of nonzero off-diagonal blocks across all CN columns of the block-permuted gain
matrix. -/
noncomputable def totalOffDiagBlocks {n m ncn : ℕ} (T : CyberTopology n m ncn)
    (K : Matrix (Fin m) (Fin n) ℝ) : ℕ :=
  ∑ q : Fin ncn, outgoingIntraLinks T K q

theorem totalOffDiagBlocks_def {n m ncn : ℕ} (T : CyberTopology n m ncn)
    (K : Matrix (Fin m) (Fin n) ℝ) :
    totalOffDiagBlocks T K = ∑ q : Fin ncn, outgoingIntraLinks T K q := rfl

/-- Each CN column has at most `ncn - 1` nonzero off-diagonal blocks. -/
theorem outgoingIntraLinks_le_ncn_sub_one {n m ncn : ℕ} (T : CyberTopology n m ncn)
    (K : Matrix (Fin m) (Fin n) ℝ) (q : Fin ncn) :
    outgoingIntraLinks T K q ≤ ncn - 1 := by
  classical
  rw [outgoingIntraLinks_def]
  have hsub :
      (@Finset.filter (Fin ncn) (fun p : Fin ncn ↦ p ≠ q ∧ blockNonzero T K p q)
        (Classical.decPred _) Finset.univ) ⊆ Finset.univ.erase q := by
    intro p hp
    rw [@Finset.mem_filter] at hp
    exact Finset.mem_erase.mpr ⟨hp.2.1, Finset.mem_univ p⟩
  calc (@Finset.filter (Fin ncn) (fun p : Fin ncn ↦ p ≠ q ∧ blockNonzero T K p q)
          (Classical.decPred _) Finset.univ).card
      ≤ (Finset.univ.erase q).card := Finset.card_le_card hsub
    _ = ncn - 1 := by simp [Finset.card_erase_of_mem (Finset.mem_univ q)]

/-- Total off-diagonal blocks cannot exceed `ncn * (ncn - 1)`. -/
theorem totalOffDiagBlocks_le_mul {n m ncn : ℕ} (T : CyberTopology n m ncn)
    (K : Matrix (Fin m) (Fin n) ℝ) :
    totalOffDiagBlocks T K ≤ ncn * (ncn - 1) := by
  calc totalOffDiagBlocks T K
      = ∑ q : Fin ncn, outgoingIntraLinks T K q := totalOffDiagBlocks_def T K
    _ ≤ ∑ _q : Fin ncn, (ncn - 1) :=
          Finset.sum_le_sum fun q _ ↦ outgoingIntraLinks_le_ncn_sub_one T K q
    _ = ncn * (ncn - 1) := by simp

/-- Total off-diagonal block count is at most the state-weighted intra-layer channel count. -/
theorem totalOffDiagBlocks_le_intraChannelCount {n m ncn : ℕ} (T : CyberTopology n m ncn)
    (K : Matrix (Fin m) (Fin n) ℝ) :
    totalOffDiagBlocks T K ≤ intraChannelCount T K := by
  rw [totalOffDiagBlocks_def, intraChannelCount_def]
  refine Finset.sum_le_sum fun q _ ↦ ?_
  calc outgoingIntraLinks T K q = 1 * outgoingIntraLinks T K q := (one_mul _).symm
    _ ≤ T.nVec q * outgoingIntraLinks T K q := Nat.mul_le_mul_right _ (T.nVec_pos q)

/-- Vanishing total off-diagonal blocks implies zero intra-layer channels. -/
theorem intraChannelCount_eq_zero_of_totalOffDiagBlocks_eq_zero {n m ncn : ℕ}
    (T : CyberTopology n m ncn) (K : Matrix (Fin m) (Fin n) ℝ)
    (hz : totalOffDiagBlocks T K = 0) :
    intraChannelCount T K = 0 := by
  rw [totalOffDiagBlocks_def] at hz
  have hall : ∀ q : Fin ncn, outgoingIntraLinks T K q = 0 := fun q ↦
    Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_univ q)).trans hz.le)
  simp [intraChannelCount_def, hall]

/-- Every CN owns at most `n - (ncn - 1)` state variables. -/
theorem nVec_le_sub_ncn_sub_one {n m ncn : ℕ} (T : CyberTopology n m ncn) (q : Fin ncn) :
    T.nVec q ≤ n - (ncn - 1) := by
  have hrest : ncn - 1 ≤ ∑ r ∈ Finset.univ.erase q, T.nVec r := by
    calc ncn - 1 = (Finset.univ.erase q).card := by
            simp [Finset.card_erase_of_mem (Finset.mem_univ q)]
      _ = ∑ _r ∈ Finset.univ.erase q, 1 := by simp
      _ ≤ ∑ r ∈ Finset.univ.erase q, T.nVec r :=
            Finset.sum_le_sum fun r _ ↦ T.nVec_pos r
  have hsplit : T.nVec q + ∑ r ∈ Finset.univ.erase q, T.nVec r = n := by
    rw [Finset.add_sum_erase Finset.univ T.nVec (Finset.mem_univ q)]
    exact T.sum_nVec
  omega

/-- Off-diagonal block density comparison stating that the fraction of nonzero off-diagonal blocks
under topology `T_N` is at most that under `T_in`. -/
def offDiagDensityLe {n m N N_m : ℕ} (T_N : CyberTopology n m N)
    (T_in : CyberTopology n m N_m) (K : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  (totalOffDiagBlocks T_N K : ℝ) / ((N * (N - 1) : ℕ) : ℝ) ≤
    (totalOffDiagBlocks T_in K : ℝ) / ((N_m * (N_m - 1) : ℕ) : ℝ)

theorem offDiagDensityLe_def {n m N N_m : ℕ} (T_N : CyberTopology n m N)
    (T_in : CyberTopology n m N_m) (K : Matrix (Fin m) (Fin n) ℝ) :
    offDiagDensityLe T_N T_in K =
      ((totalOffDiagBlocks T_N K : ℝ) / ((N * (N - 1) : ℕ) : ℝ) ≤
        (totalOffDiagBlocks T_in K : ℝ) / ((N_m * (N_m - 1) : ℕ) : ℝ)) := rfl

/-- Cross-multiplied integer characterization of `offDiagDensityLe`. -/
@[simp, grind =]
theorem offDiagDensityLe_iff_mul {n m N N_m : ℕ} (T_N : CyberTopology n m N)
    (T_in : CyberTopology n m N_m) (K : Matrix (Fin m) (Fin n) ℝ) :
    offDiagDensityLe T_N T_in K ↔
      totalOffDiagBlocks T_N K * (N_m * (N_m - 1)) ≤
        totalOffDiagBlocks T_in K * (N * (N - 1)) := by
  have hN : 2 ≤ N := T_N.two_le_ncn
  have hNm : 2 ≤ N_m := T_in.two_le_ncn
  have hden₁ : (0 : ℝ) < ((N * (N - 1) : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos (by omega) (by omega)
  have hden₂ : (0 : ℝ) < ((N_m * (N_m - 1) : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos (by omega) (by omega)
  rw [offDiagDensityLe_def, div_le_div_iff₀ hden₁ hden₂]
  norm_cast

/-- Complementary state-partition decomposition relating `intraChannelCount` and
`totalOffDiagBlocks`. -/
theorem intraChannelCount_add_other_nVec_mul_outgoing {n m ncn : ℕ} (T : CyberTopology n m ncn)
    (K : Matrix (Fin m) (Fin n) ℝ) :
    intraChannelCount T K +
        ∑ q : Fin ncn, (∑ j ∈ Finset.univ.erase q, T.nVec j) * outgoingIntraLinks T K q =
      n * totalOffDiagBlocks T K := by
  have hsum : ∀ q : Fin ncn,
      T.nVec q + ∑ j ∈ Finset.univ.erase q, T.nVec j = n := fun q ↦ by
    rw [Finset.add_sum_erase Finset.univ T.nVec (Finset.mem_univ q)]
    exact T.sum_nVec
  calc intraChannelCount T K +
        ∑ q : Fin ncn, (∑ j ∈ Finset.univ.erase q, T.nVec j) * outgoingIntraLinks T K q
      = ∑ q : Fin ncn, (T.nVec q * outgoingIntraLinks T K q +
          (∑ j ∈ Finset.univ.erase q, T.nVec j) * outgoingIntraLinks T K q) := by
            rw [intraChannelCount_def, Finset.sum_add_distrib]
    _ = ∑ q : Fin ncn, n * outgoingIntraLinks T K q := by
            refine Finset.sum_congr rfl fun q _ ↦ ?_
            rw [← add_mul, hsum q]
    _ = n * totalOffDiagBlocks T K := by
            rw [← Finset.mul_sum, totalOffDiagBlocks_def]

/-- Integer form of the complementary channel-ratio upper bound. -/
theorem sum_other_nVec_mul_outgoing_le {n m ncn : ℕ} (T : CyberTopology n m ncn)
    (K : Matrix (Fin m) (Fin n) ℝ) :
    ∑ q : Fin ncn, (∑ j ∈ Finset.univ.erase q, T.nVec j) * outgoingIntraLinks T K q ≤
      (n - 1) * intraChannelCount T K := by
  calc ∑ q : Fin ncn, (∑ j ∈ Finset.univ.erase q, T.nVec j) * outgoingIntraLinks T K q
      ≤ ∑ q : Fin ncn, ((n - 1) * T.nVec q) * outgoingIntraLinks T K q := by
          refine Finset.sum_le_sum fun q _ ↦ Nat.mul_le_mul_right _ ?_
          have hsplit : T.nVec q + ∑ j ∈ Finset.univ.erase q, T.nVec j = n := by
            rw [Finset.add_sum_erase Finset.univ T.nVec (Finset.mem_univ q)]
            exact T.sum_nVec
          have hpos := T.nVec_pos q
          have hsub : ∑ j ∈ Finset.univ.erase q, T.nVec j ≤ n - 1 := by omega
          calc ∑ j ∈ Finset.univ.erase q, T.nVec j ≤ n - 1 := hsub
            _ = (n - 1) * 1 := (mul_one _).symm
            _ ≤ (n - 1) * T.nVec q := Nat.mul_le_mul_left _ hpos
    _ = (n - 1) * intraChannelCount T K := by
          simp only [intraChannelCount_def, Finset.mul_sum, mul_assoc]

/-- Whenever `0 < intraChannelCount T K`, the complementary state-sum ratio is bounded above by
`n - 1`. -/
theorem phi_ratio_le_n_sub_one {n m ncn : ℕ} (T : CyberTopology n m ncn)
    (K : Matrix (Fin m) (Fin n) ℝ) (hncc : 0 < intraChannelCount T K) :
    ((∑ q : Fin ncn, (∑ j ∈ Finset.univ.erase q, T.nVec j) * outgoingIntraLinks T K q : ℕ) : ℝ) /
        (intraChannelCount T K : ℝ) ≤
      (n : ℝ) - 1 := by
  have h1n : 1 ≤ n := by
    have := T.two_le_ncn
    have := T.nVec_pos ⟨0, by omega⟩
    have := Finset.single_le_sum (fun i _ ↦ Nat.zero_le (T.nVec i))
      (Finset.mem_univ (⟨0, by omega⟩ : Fin ncn))
    rw [T.sum_nVec] at this
    omega
  have hden : (0 : ℝ) < (intraChannelCount T K : ℝ) := Nat.cast_pos.mpr hncc
  rw [div_le_iff₀ hden]
  have hnat : (∑ q : Fin ncn, (∑ j ∈ Finset.univ.erase q, T.nVec j) *
      outgoingIntraLinks T K q : ℕ) ≤ (n - 1) * intraChannelCount T K :=
    sum_other_nVec_mul_outgoing_le T K
  have hR : ((∑ q : Fin ncn, (∑ j ∈ Finset.univ.erase q, T.nVec j) *
      outgoingIntraLinks T K q : ℕ) : ℝ) ≤
      ((n - 1 : ℕ) : ℝ) * (intraChannelCount T K : ℝ) := by
    exact_mod_cast hnat
  rwa [Nat.cast_sub h1n, Nat.cast_one] at hR

/-- Sharpness of the complementary ratio upper bound: for every `2 ≤ N_m` with `N_m ≤ n` and
`N_m ≤ m`, some topology and gain matrix with positive intra-layer channel count attain `n - 1`.
-/
theorem exists_phi_ratio_eq_n_sub_one {n m N_m : ℕ} (hNm : 2 ≤ N_m) (hn : N_m ≤ n)
    (hm : N_m ≤ m) :
    ∃ (T : CyberTopology n m N_m) (K : Matrix (Fin m) (Fin n) ℝ),
      0 < intraChannelCount T K ∧
      ((∑ q : Fin N_m, (∑ j ∈ Finset.univ.erase q, T.nVec j) *
          outgoingIntraLinks T K q : ℕ) : ℝ) /
        (intraChannelCount T K : ℝ) = (n : ℝ) - 1 := by
  let q₀ : Fin N_m := ⟨0, by omega⟩
  let q₁ : Fin N_m := ⟨1, by omega⟩
  have hq01 : q₀ ≠ q₁ := by
    intro h
    have := congrArg Fin.val h
    simp [q₀, q₁] at this
  let nVec : Fin N_m → ℕ := fun i ↦ if i = q₁ then n - (N_m - 1) else 1
  let mVec : Fin N_m → ℕ := fun i ↦ if i = q₁ then m - (N_m - 1) else 1
  have hsum_vec : ∀ (k : ℕ), N_m ≤ k →
      ∑ i : Fin N_m, (if i = q₁ then k - (N_m - 1) else 1) = k := fun k hk ↦ by
    have hsplit := Finset.add_sum_erase (Finset.univ : Finset (Fin N_m))
      (fun i : Fin N_m ↦ if i = q₁ then k - (N_m - 1) else 1) (Finset.mem_univ q₁)
    have h1 : (if q₁ = q₁ then k - (N_m - 1) else 1) = k - (N_m - 1) := by simp
    have hrest : ∑ i ∈ Finset.univ.erase q₁,
        (if i = q₁ then k - (N_m - 1) else 1) = N_m - 1 := by
      have hcongr : ∑ i ∈ Finset.univ.erase q₁,
          (if i = q₁ then k - (N_m - 1) else 1) =
          ∑ _i ∈ Finset.univ.erase q₁, 1 := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hne : i ≠ q₁ := (Finset.mem_erase.mp hi).1
        simp [hne]
      rw [hcongr, Finset.sum_const, smul_eq_mul, mul_one,
        Finset.card_erase_of_mem (Finset.mem_univ q₁), Finset.card_fin]
    rw [← hsplit, h1, hrest]
    omega
  let T : CyberTopology n m N_m := {
    two_le_ncn := hNm
    statePerm := Equiv.refl (Fin n)
    inputPerm := Equiv.refl (Fin m)
    nVec := nVec
    mVec := mVec
    nVec_pos := fun i ↦ by dsimp [nVec]; split_ifs <;> omega
    mVec_pos := fun i ↦ by dsimp [mVec]; split_ifs <;> omega
    sum_nVec := hsum_vec n hn
    sum_mVec := hsum_vec m hm }
  have hm0 : mVec q₀ = 1 := by simp [mVec, hq01]
  have hn0 : nVec q₀ = 1 := by simp [nVec, hq01]
  let r₁ : Fin m := ⟨1, by omega⟩
  let c₀ : Fin n := ⟨0, by omega⟩
  let K : Matrix (Fin m) (Fin n) ℝ := Matrix.of fun i j ↦ if i = r₁ ∧ j = c₀ then 1 else 0
  have hbnz : ∀ p q : Fin N_m, blockNonzero T K p q ↔ p = q₁ ∧ q = q₀ := by
    intro p q
    simp only [blockNonzero_def, CyberTopology.inputMem_def, CyberTopology.stateMem_def,
      groupPrefix_def, Equiv.refl_symm, Equiv.refl_apply, K, Matrix.of_apply, ne_eq,
      ite_eq_right_iff, one_ne_zero, imp_false, Classical.not_not, T]
    constructor
    · rintro ⟨i, j, hi, hj, hrc⟩
      rcases hrc with ⟨rfl, rfl⟩
      have hq0 : q = q₀ := by
        by_contra hq
        have h0q : q₀ < q := Fin.mk_lt_mk.mpr
          (Nat.pos_of_ne_zero (fun hv ↦ hq (Fin.ext hv)))
        have hmem : q₀ ∈ Finset.univ.filter (· < q) := by simp [h0q]
        have hge : nVec q₀ ≤ ∑ x ∈ Finset.univ.filter (· < q), nVec x :=
          Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hmem
        simp only [c₀, hn0] at hj hge
        omega
      have hp1 : p = q₁ := by
        by_contra hp
        rcases lt_or_gt_of_ne hp with hlt | hgt
        · have hp0 : p = q₀ := Fin.ext (by
            have : p.val < q₁.val := hlt
            dsimp only [q₀, q₁] at this ⊢
            omega)
          subst hp0
          have hfilt : (Finset.univ.filter (· < q₀)) = ∅ := by
            ext x
            simp [q₀, Fin.lt_def]
          rw [hfilt, Finset.sum_empty, zero_add, hm0] at hi
          dsimp only [r₁] at hi
          omega
        · have h0mem : q₀ ∈ Finset.univ.filter (· < p) := by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact Fin.mk_lt_mk.mpr (by
              have : q₁.val < p.val := hgt
              dsimp only [q₀, q₁] at this ⊢
              omega)
          have h1mem : q₁ ∈ Finset.univ.filter (· < p) := by simp [hgt]
          have hdisj : ({q₀, q₁} : Finset (Fin N_m)) ⊆ Finset.univ.filter (· < p) := by
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> assumption
          have hsum : ∑ x ∈ ({q₀, q₁} : Finset (Fin N_m)), mVec x ≤
              ∑ x ∈ Finset.univ.filter (· < p), mVec x :=
            Finset.sum_le_sum_of_subset_of_nonneg hdisj fun _ _ _ ↦ Nat.zero_le _
          rw [Finset.sum_pair hq01] at hsum
          have hm1 : 1 ≤ mVec q₁ := by dsimp [mVec]; omega
          dsimp only [r₁] at hi
          omega
      exact ⟨hp1, hq0⟩
    · rintro ⟨rfl, rfl⟩
      refine ⟨r₁, c₀, ?_, ?_, rfl, rfl⟩
      · have hfilt : (Finset.univ.filter (· < q₁)) = {q₀} := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            Fin.ext_iff, Fin.lt_def]
          dsimp only [q₀, q₁]
          exact ⟨fun hx ↦ by omega, fun hx ↦ by omega⟩
        have hm1 : 1 ≤ mVec q₁ := by dsimp [mVec]; omega
        rw [hfilt, Finset.sum_singleton, hm0]
        dsimp only [r₁]
        omega
      · have hfilt : (Finset.univ.filter (· < q₀)) = ∅ := by
          ext x
          simp [q₀, Fin.lt_def]
        rw [hfilt, Finset.sum_empty, zero_add, hn0]
        simp [c₀]
  have hout : ∀ q : Fin N_m, outgoingIntraLinks T K q = if q = q₀ then 1 else 0 := by
    intro q
    classical
    rw [outgoingIntraLinks_def]
    have heq : (@Finset.filter (Fin N_m) (fun p : Fin N_m ↦ p ≠ q ∧ blockNonzero T K p q)
        (Classical.decPred _) Finset.univ) =
        if q = q₀ then {q₁} else ∅ := by
      ext p
      rw [@Finset.mem_filter]
      simp only [Finset.mem_univ, true_and, hbnz]
      by_cases hq : q = q₀
      · subst hq
        simp only [↓reduceIte, Finset.mem_singleton]
        exact ⟨fun ⟨_, hp, _⟩ ↦ hp, fun hp ↦ ⟨hp ▸ hq01.symm, hp, trivial⟩⟩
      · simp [hq]
    rw [heq]
    split_ifs <;> simp
  have hncc_eq : intraChannelCount T K = 1 := by
    simp only [intraChannelCount_def, hout]
    have hsum : (∑ q : Fin N_m, T.nVec q * (if q = q₀ then 1 else 0)) = T.nVec q₀ * 1 := by
      refine Finset.sum_eq_single q₀ (fun q _ hq ↦ by simp [hq]) (by simp)
    rw [hsum, mul_one]
    exact hn0
  have hnum_eq : (∑ q : Fin N_m, (∑ j ∈ Finset.univ.erase q, T.nVec j) *
      outgoingIntraLinks T K q) = n - 1 := by
    simp only [hout]
    have hsum : (∑ q : Fin N_m, (∑ j ∈ Finset.univ.erase q, T.nVec j) *
        (if q = q₀ then 1 else 0)) = (∑ j ∈ Finset.univ.erase q₀, T.nVec j) * 1 := by
      refine Finset.sum_eq_single q₀ (fun q _ hq ↦ by simp [hq]) (by simp)
    rw [hsum, mul_one]
    have hsplit : T.nVec q₀ + ∑ j ∈ Finset.univ.erase q₀, T.nVec j = n := by
      rw [Finset.add_sum_erase Finset.univ T.nVec (Finset.mem_univ q₀)]
      exact T.sum_nVec
    have h0 : T.nVec q₀ = 1 := hn0
    omega
  refine ⟨T, K, by omega, ?_⟩
  rw [hncc_eq, hnum_eq, Nat.cast_one, div_one, Nat.cast_sub (by omega), Nat.cast_one]

/-- Strict decrease of intra-layer channel count `n_{cc}` whenever `n * N * (N - 1) ≤ N_m *
(N_m - 1)`, `offDiagDensityLe T_N T_in K`, and `0 < intraChannelCount T_in K`. -/
theorem intraChannelCount_lt_of_offDiagDensityLe {n m N N_m : ℕ}
    (T_N : CyberTopology n m N) (T_in : CyberTopology n m N_m) (K : Matrix (Fin m) (Fin n) ℝ)
    (hn_bound : n * (N * (N - 1)) ≤ N_m * (N_m - 1))
    (hdens : offDiagDensityLe T_N T_in K) (hncc : 0 < intraChannelCount T_in K) :
    intraChannelCount T_N K < intraChannelCount T_in K := by
  by_cases hz : totalOffDiagBlocks T_N K = 0
  · rw [intraChannelCount_eq_zero_of_totalOffDiagBlocks_eq_zero T_N K hz]
    exact hncc
  · have hSpos : 0 < totalOffDiagBlocks T_N K := Nat.pos_of_ne_zero hz
    have hN : 2 ≤ N := T_N.two_le_ncn
    have hNN : 0 < N * (N - 1) := Nat.mul_pos (by omega) (by omega)
    have hsub_lt : n - (N - 1) < n := by
      have hn0 : 1 ≤ T_N.nVec ⟨0, by omega⟩ := T_N.nVec_pos _
      have hle : T_N.nVec ⟨0, by omega⟩ ≤ n := by
        calc T_N.nVec ⟨0, by omega⟩ ≤ ∑ i : Fin N, T_N.nVec i :=
              Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ _)
          _ = n := T_N.sum_nVec
      omega
    have hncc_N_le : intraChannelCount T_N K ≤ (n - (N - 1)) * totalOffDiagBlocks T_N K := by
      calc intraChannelCount T_N K
          = ∑ q : Fin N, T_N.nVec q * outgoingIntraLinks T_N K q := intraChannelCount_def T_N K
        _ ≤ ∑ q : Fin N, (n - (N - 1)) * outgoingIntraLinks T_N K q :=
              Finset.sum_le_sum fun q _ ↦ Nat.mul_le_mul_right _ (nVec_le_sub_ncn_sub_one T_N q)
        _ = (n - (N - 1)) * totalOffDiagBlocks T_N K := by
              rw [← Finset.mul_sum, totalOffDiagBlocks_def]
    have hlt_nS : (n - (N - 1)) * totalOffDiagBlocks T_N K < n * totalOffDiagBlocks T_N K :=
      Nat.mul_lt_mul_of_pos_right hsub_lt hSpos
    have hmul_dens := (offDiagDensityLe_iff_mul T_N T_in K).mp hdens
    have hnS_le : n * totalOffDiagBlocks T_N K ≤ totalOffDiagBlocks T_in K := by
      have hstep : (n * totalOffDiagBlocks T_N K) * (N * (N - 1)) ≤
          totalOffDiagBlocks T_in K * (N * (N - 1)) := by
        calc (n * totalOffDiagBlocks T_N K) * (N * (N - 1))
            = totalOffDiagBlocks T_N K * (n * (N * (N - 1))) := by ring
          _ ≤ totalOffDiagBlocks T_N K * (N_m * (N_m - 1)) :=
              Nat.mul_le_mul_left _ hn_bound
          _ ≤ totalOffDiagBlocks T_in K * (N * (N - 1)) := hmul_dens
      exact Nat.le_of_mul_le_mul_right hstep hNN
    exact (hncc_N_le.trans_lt hlt_nS).trans_le
      (hnS_le.trans (totalOffDiagBlocks_le_intraChannelCount T_in K))

/-- Strict decrease of intra-layer transmission delay under `offDiagDensityLe` for any positive
intra-layer bandwidth `b_{cc} > 0`. -/
theorem intraTransDelay_lt_of_offDiagDensityLe {n m N N_m : ℕ}
    (T_N : CyberTopology n m N) (T_in : CyberTopology n m N_m) (bp : BandwidthParams)
    (K : Matrix (Fin m) (Fin n) ℝ) {bcc : ℝ} (hbcc : 0 < bcc)
    (hn_bound : n * (N * (N - 1)) ≤ N_m * (N_m - 1))
    (hdens : offDiagDensityLe T_N T_in K) (hncc : 0 < intraChannelCount T_in K) :
    intraTransDelay T_N bp K bcc < intraTransDelay T_in bp K bcc := by
  have hlt := intraChannelCount_lt_of_offDiagDensityLe T_N T_in K hn_bound hdens hncc
  rw [intraTransDelay_def, intraTransDelay_def]
  exact mul_lt_mul_of_pos_left (div_lt_div_of_pos_right (Nat.cast_lt.mpr hlt) hbcc) bp.kappa_pos

/-- Exact condition characterizing `cnTotalCost T_N samples ≤ cnTotalCost T_in samples` in terms
of the computation-overhead increase versus the rent savings. -/
theorem cnTotalCost_le_iff_compute_sub_le_rent_sub {n m N N_m : ℕ}
    (T_N : CyberTopology n m N) (T_in : CyberTopology n m N_m)
    (samples : Fin (CyberTopology.maxNcn m n) → ℝ) :
    cnTotalCost T_N samples ≤ cnTotalCost T_in samples ↔
      (cnComputeCost T_N : ℝ) - (cnComputeCost T_in : ℝ) ≤
        cnTopologyRentCost T_in samples - cnTopologyRentCost T_N samples := by
  rw [cnTotalCost_def, cnTotalCost_def]
  constructor <;> intro h <;> linarith

/-- Repaired channel-reduction statement when `3 ≤ n ≤ m`: any `2`-CN topology `T_2` satisfying
the off-diagonal block density bound and compute-vs-rent spread achieves strictly smaller
intra-layer transmission delay than `T_in` and non-increasing total CN cost. -/
theorem repaired_prop2_of_le {n m : ℕ} (hnm : n ≤ m) (hn3 : 3 ≤ n)
    (T_in : CyberTopology n m (CyberTopology.maxNcn m n))
    (T_2 : CyberTopology n m 2) (bp : BandwidthParams) (K : Matrix (Fin m) (Fin n) ℝ)
    {bcc : ℝ} (hbcc : 0 < bcc) (hncc : 0 < intraChannelCount T_in K)
    (hdens : offDiagDensityLe T_2 T_in K)
    (samples : Fin (CyberTopology.maxNcn m n) → ℝ)
    (hcost : (cnComputeCost T_2 : ℝ) - (cnComputeCost T_in : ℝ) ≤
      cnTopologyRentCost T_in samples - cnTopologyRentCost T_2 samples) :
    2 < CyberTopology.maxNcn m n ∧
      intraTransDelay T_2 bp K bcc < intraTransDelay T_in bp K bcc ∧
      cnTotalCost T_2 samples ≤ cnTotalCost T_in samples := by
  have hmax_eq : CyberTopology.maxNcn m n = n := by
    rw [CyberTopology.maxNcn_def]
    exact min_eq_right hnm
  have hn_bound : n * (2 * (2 - 1)) ≤
      CyberTopology.maxNcn m n * (CyberTopology.maxNcn m n - 1) := by
    rw [hmax_eq]
    exact Nat.mul_le_mul_left n (by omega)
  have hScn := (cnTotalCost_le_iff_compute_sub_le_rent_sub T_2 T_in samples).mpr hcost
  refine ⟨by rw [hmax_eq]; omega, ?_, hScn⟩
  exact intraTransDelay_lt_of_offDiagDensityLe T_2 T_in bp K hbcc hn_bound hdens hncc

/-- Existential CN-count reduction theorem for `3 ≤ n ≤ m`: yields an explicit strictly smaller CN
count `NStar < maxNcn m n` and topology `TStar` achieving strictly smaller intra-layer
transmission delay and non-increasing total CN cost. -/
theorem exists_repaired_prop2_of_le {n m : ℕ} (hnm : n ≤ m) (hn3 : 3 ≤ n)
    (T_in : CyberTopology n m (CyberTopology.maxNcn m n))
    (T_2 : CyberTopology n m 2) (bp : BandwidthParams) (K : Matrix (Fin m) (Fin n) ℝ)
    {bcc : ℝ} (hbcc : 0 < bcc) (hncc : 0 < intraChannelCount T_in K)
    (hdens : offDiagDensityLe T_2 T_in K)
    (samples : Fin (CyberTopology.maxNcn m n) → ℝ)
    (hcost : (cnComputeCost T_2 : ℝ) - (cnComputeCost T_in : ℝ) ≤
      cnTopologyRentCost T_in samples - cnTopologyRentCost T_2 samples) :
    ∃ (NStar : ℕ) (_h2 : 2 ≤ NStar) (_hlt : NStar < CyberTopology.maxNcn m n)
      (TStar : CyberTopology n m NStar),
      intraTransDelay TStar bp K bcc < intraTransDelay T_in bp K bcc ∧
      cnTotalCost TStar samples ≤ cnTotalCost T_in samples := by
  have hrep := repaired_prop2_of_le hnm hn3 T_in T_2 bp K hbcc hncc hdens samples hcost
  exact ⟨2, le_rfl, hrep.1, T_2, hrep.2.1, hrep.2.2⟩

/-- Repaired channel-reduction statement when `3 ≤ m < n` and `2 * n ≤ m * (m - 1)`: any `2`-CN
topology `T_2` satisfying the off-diagonal block density bound and compute-vs-rent spread achieves
strictly smaller intra-layer transmission delay than `T_in` and non-increasing total CN cost. -/
theorem repaired_prop2_of_gt {n m : ℕ} (hmn : m < n) (hm3 : 3 ≤ m)
    (hbound : 2 * n ≤ m * (m - 1))
    (T_in : CyberTopology n m (CyberTopology.maxNcn m n))
    (T_2 : CyberTopology n m 2) (bp : BandwidthParams) (K : Matrix (Fin m) (Fin n) ℝ)
    {bcc : ℝ} (hbcc : 0 < bcc) (hncc : 0 < intraChannelCount T_in K)
    (hdens : offDiagDensityLe T_2 T_in K)
    (samples : Fin (CyberTopology.maxNcn m n) → ℝ)
    (hcost : (cnComputeCost T_2 : ℝ) - (cnComputeCost T_in : ℝ) ≤
      cnTopologyRentCost T_in samples - cnTopologyRentCost T_2 samples) :
    2 < CyberTopology.maxNcn m n ∧
      intraTransDelay T_2 bp K bcc < intraTransDelay T_in bp K bcc ∧
      cnTotalCost T_2 samples ≤ cnTotalCost T_in samples := by
  have hmax_eq : CyberTopology.maxNcn m n = m := by
    rw [CyberTopology.maxNcn_def]
    exact min_eq_left hmn.le
  have hn_bound : n * (2 * (2 - 1)) ≤
      CyberTopology.maxNcn m n * (CyberTopology.maxNcn m n - 1) := by
    rw [hmax_eq]
    simpa [mul_comm] using hbound
  have hScn := (cnTotalCost_le_iff_compute_sub_le_rent_sub T_2 T_in samples).mpr hcost
  refine ⟨by rw [hmax_eq]; omega, ?_, hScn⟩
  exact intraTransDelay_lt_of_offDiagDensityLe T_2 T_in bp K hbcc hn_bound hdens hncc

/-- Existential CN-count reduction theorem for `3 ≤ m < n` with `2 * n ≤ m * (m - 1)`: yields an
explicit strictly smaller CN count `NStar < maxNcn m n` and topology `TStar` achieving strictly
smaller intra-layer transmission delay and non-increasing total CN cost. -/
theorem exists_repaired_prop2_of_gt {n m : ℕ} (hmn : m < n) (hm3 : 3 ≤ m)
    (hbound : 2 * n ≤ m * (m - 1))
    (T_in : CyberTopology n m (CyberTopology.maxNcn m n))
    (T_2 : CyberTopology n m 2) (bp : BandwidthParams) (K : Matrix (Fin m) (Fin n) ℝ)
    {bcc : ℝ} (hbcc : 0 < bcc) (hncc : 0 < intraChannelCount T_in K)
    (hdens : offDiagDensityLe T_2 T_in K)
    (samples : Fin (CyberTopology.maxNcn m n) → ℝ)
    (hcost : (cnComputeCost T_2 : ℝ) - (cnComputeCost T_in : ℝ) ≤
      cnTopologyRentCost T_in samples - cnTopologyRentCost T_2 samples) :
    ∃ (NStar : ℕ) (_h2 : 2 ≤ NStar) (_hlt : NStar < CyberTopology.maxNcn m n)
      (TStar : CyberTopology n m NStar),
      intraTransDelay TStar bp K bcc < intraTransDelay T_in bp K bcc ∧
      cnTotalCost TStar samples ≤ cnTotalCost T_in samples := by
  have hrep := repaired_prop2_of_gt hmn hm3 hbound T_in T_2 bp K hbcc hncc hdens samples hcost
  exact ⟨2, le_rfl, hrep.1, T_2, hrep.2.1, hrep.2.2⟩

/-- Combined total intra-layer delay reduction: selecting an `N`-CN node subset via the greedy
deletion chain together with a topology satisfying the channel-reduction bounds yields strictly
smaller combined intra-layer delay `\tau_{ctr} + \tau_{cpr}` for every subset implemented over
the chosen CN embedding. -/
theorem intraDelay_lt_of_worstPropDelay_le {M_phys n m N N_m : ℕ}
    (G : PhysicalCnGraph M_phys) (V_in : Fin N_m ↪ Fin M_phys)
    (T_N : CyberTopology n m N) (T_in : CyberTopology n m N_m) (bp : BandwidthParams)
    (K : Matrix (Fin m) (Fin n) ℝ) {bcc : ℝ} (hbcc : 0 < bcc)
    (hNm : N ≤ N_m) (hn_bound : n * (N * (N - 1)) ≤ N_m * (N_m - 1))
    (hdens : offDiagDensityLe T_N T_in K) (hncc : 0 < intraChannelCount T_in K) :
    ∃ V_sub : Fin N ↪ Fin M_phys,
      (∀ i : Fin N, V_sub i ∈ Set.range V_in) ∧
      ∀ S : Finset (Fin M_phys), S ⊆ Finset.univ.map V_sub →
        intraTransDelay T_N bp K bcc + worstPropDelay G S <
          intraTransDelay T_in bp K bcc + worstPropDelayEmb G V_in := by
  obtain ⟨V_sub, hrange, _, hprop⟩ := lemma3_tauCpr_le G V_in T_N.two_le_ncn hNm
  have htr := intraTransDelay_lt_of_offDiagDensityLe T_N T_in bp K hbcc hn_bound hdens hncc
  exact ⟨V_sub, hrange, fun S hS ↦ add_lt_add_of_lt_of_le htr (hprop S hS)⟩

end ChannelReduction

end Papers.arxiv_2102_02403
