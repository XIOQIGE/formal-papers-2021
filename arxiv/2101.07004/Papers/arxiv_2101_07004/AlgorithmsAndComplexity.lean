module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thang X. Vu, Symeon Chatzinotas, Van-Dinh
   Nguyen, Dinh Thai Hoang, Diep N. Nguyen, Marco Di Renzo, Bjorn Ottersten, "Machine
   Learning-Enabled Joint Antenna Selection and Precoding Design: From Offline Complexity to
   Online Performance", arXiv:2101.07004 (v1), https://arxiv.org/abs/2101.07004. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Softmax.Basic
public import Papers.arxiv_2101_07004.DCFormulation
public import Papers.arxiv_2101_07004.SDRConvergence

/-!
# JASPD, L-ASPD, Deep Learning Components, Complexity Gain, and Non-Vacuity

This module formalizes Sections III-B, IV, and V-B of Vu et al. (`arXiv:2101.07004v1`) together
with a concrete joint non-vacuity verification:

- **Algorithm 3 (JASPD, `algo:JASPA`, Section III-B)**: Exhaustive search over all
  $\binom{N}{M}$ antenna subsets in $\boldsymbol{\mathcal{A}}$, optimality when paired with an
  optimal inner solver, and evaluation count `Nat.choose N M`.
- **Section IV (Deep Learning Architecture & Feature Preprocessing)**:
  - Zero-padded channel matrix $\bar{\mathbf{H}} \in \mathbb{C}^{M \times N}$ (for $K \le M$)
    preserving the Gram matrix $\bar{\mathbf{H}}^H \bar{\mathbf{H}} = \mathbf{H}^H \mathbf{H}$,
    normalized nonnegative feature vector $\mathbf{x}_{\mathrm{norm}} = \mathbf{x}/\max(\mathbf{x})$
    with entries in $[0, 1]$ and maximum $1$, and one-hot label vector $\mathbf{b} \in
    \{0, 1\}^{\binom{N}{M}}$ with $\|\mathbf{b}\|_0 = 1$.
  - Hidden-layer activation $\mathtt{tansig}(z) = 2(1 + e^{-2z})^{-1} - 1 = \tanh(z)$,
    strict monotonicity, and range $(-1, 1)$.
  - Output-layer canonical `InformationTheory.softmax` probability vector (strictly positive,
    summing to $1$).
- **Algorithm 4 (L-ASPD, `algo:4`, Section IV-C)**: Subset-restricted search over $K_{\mathcal{S}}$
  predicted subsets $\boldsymbol{\mathcal{K}}_S \subseteq \boldsymbol{\mathcal{A}}$, monotonicity
  in $\boldsymbol{\mathcal{K}}_S$, comparison with JASPD, and exact optimality whenever the optimal
  subset lies in $\boldsymbol{\mathcal{K}}_S$.
- **Section V-B Complexity Gain and Effective-Rate Comparison**:
  - Complexity gain $\theta(K_{\mathcal{S}}) = 1 - K_{\mathcal{S}} / \binom{N}{M}$ (eq. (17)),
    bounds in $[0, 1]$, and antitonicity in $K_{\mathcal{S}}$.
  - Sufficient condition under which L-ASPD achieves a strictly higher *effective* sum rate than
    exhaustive-search JASPD once processing-time overhead $\tau_{\mathrm{pro}}$ is accounted for.
- **Joint Non-Vacuity Theorem** (`joint_system_nonvacuous`): Concrete non-degenerate complex
  multi-user MISO system ($N = 4, M = 2, K = 2$, $N > M \ge K$, genuinely complex channels)
  where `P0`, `P1`, `(OP:SDR1)`, `(OP:SDR1 ini)`, `P2`, `(OP:dc1)`, repaired `P3`, Algorithm 1,
  and Algorithm 2 are all simultaneously feasible and convergent.
-/

public section

noncomputable section

namespace Papers.arxiv_2101_07004

open Filter Topology PaperLib

/-! ### Algorithm 3 (JASPD) and Algorithm 4 (L-ASPD) Subset Search -/

/-- Best sum rate obtained by evaluating an inner precoding score `score : AntennaSubset N M → ℝ`
over a finite candidate set `candidates : Finset (AntennaSubset N M)` starting from initial
value `0` (Algorithms 3 and 4). -/
def subsetSearchBestRate {N M : ℕ} (score : AntennaSubset N M → ℝ)
    (candidates : Finset (AntennaSubset N M)) : ℝ :=
  candidates.fold max 0 score

/-- **Algorithm 3 (JASPD, `algo:JASPA`)**: Exhaustive search evaluating `score` over all
$\binom{N}{M}$ antenna subsets $\mathcal{A} \in \boldsymbol{\mathcal{A}}$. -/
def jaspdBestRate {N M : ℕ} (score : AntennaSubset N M → ℝ) : ℝ :=
  subsetSearchBestRate score Finset.univ

/-- **Algorithm 4 (L-ASPD, `algo:4`)**: Learning-accelerated search evaluating `score` only over
the predicted candidate collection $\boldsymbol{\mathcal{K}}_S \subseteq \boldsymbol{\mathcal{A}}$.
-/
def laspdBestRate {N M : ℕ} (score : AntennaSubset N M → ℝ)
    (predicted : Finset (AntennaSubset N M)) : ℝ :=
  subsetSearchBestRate score predicted

lemma le_subsetSearchBestRate_of_mem {N M : ℕ} (score : AntennaSubset N M → ℝ)
    {candidates : Finset (AntennaSubset N M)} {A : AntennaSubset N M} (hA : A ∈ candidates) :
    score A ≤ subsetSearchBestRate score candidates := by
  induction candidates using Finset.cons_induction with
  | empty => exact absurd hA (Finset.notMem_empty _)
  | cons B s hBs ih =>
    simp only [subsetSearchBestRate, Finset.fold_cons]
    rcases Finset.mem_cons.mp hA with rfl | hAs
    · exact le_max_left _ _
    · exact (ih hAs).trans (le_max_right _ _)

lemma zero_le_subsetSearchBestRate {N M : ℕ} (score : AntennaSubset N M → ℝ)
    (candidates : Finset (AntennaSubset N M)) :
    0 ≤ subsetSearchBestRate score candidates := by
  induction candidates using Finset.cons_induction with
  | empty => simp [subsetSearchBestRate]
  | cons B s hBs ih =>
    simp only [subsetSearchBestRate, Finset.fold_cons]
    exact ih.trans (le_max_right _ _)

lemma subsetSearchBestRate_le {N M : ℕ} {score : AntennaSubset N M → ℝ}
    {candidates : Finset (AntennaSubset N M)} {c : ℝ}
    (hc0 : 0 ≤ c) (hc : ∀ A ∈ candidates, score A ≤ c) :
    subsetSearchBestRate score candidates ≤ c := by
  induction candidates using Finset.cons_induction with
  | empty => simpa [subsetSearchBestRate] using hc0
  | cons B s hBs ih =>
    simp only [subsetSearchBestRate, Finset.fold_cons]
    exact max_le (hc B (Finset.mem_cons_self B s))
      (ih fun A hAs => hc A (Finset.mem_cons_of_mem hAs))

/-- **Algorithm 4 Monotonicity in Candidate Set (Section IV-C, p. 7)**: Enlarging the set of
predicted antenna subsets $\boldsymbol{\mathcal{K}}_S \subseteq \boldsymbol{\mathcal{K}}_S'$
never decreases the L-ASPD sum rate. -/
theorem laspdBestRate_mono {N M : ℕ} (score : AntennaSubset N M → ℝ)
    {K₁ K₂ : Finset (AntennaSubset N M)} (hsub : K₁ ⊆ K₂) :
    laspdBestRate score K₁ ≤ laspdBestRate score K₂ := by
  apply subsetSearchBestRate_le (zero_le_subsetSearchBestRate score K₂)
  intro A hA
  exact le_subsetSearchBestRate_of_mem score (hsub hA)

/-- L-ASPD over any candidate set $\boldsymbol{\mathcal{K}}_S$ is bounded above by exhaustive
JASPD (for the same inner solver). -/
theorem laspdBestRate_le_jaspdBestRate {N M : ℕ} (score : AntennaSubset N M → ℝ)
    (predicted : Finset (AntennaSubset N M)) :
    laspdBestRate score predicted ≤ jaspdBestRate score :=
  laspdBestRate_mono score (Finset.subset_univ predicted)

/-- **Optimality of L-ASPD under Accurate Prediction**: If the predicted candidate set
$\boldsymbol{\mathcal{K}}_S$ contains an optimal antenna subset $\mathcal{A}^\star$, then
L-ASPD achieves the exact same raw sum rate as exhaustive-search JASPD. -/
theorem laspdBestRate_eq_jaspdBestRate_of_mem_opt {N M : ℕ} (score : AntennaSubset N M → ℝ)
    (predicted : Finset (AntennaSubset N M)) {Astar : AntennaSubset N M}
    (hmem : Astar ∈ predicted) (hopt : ∀ A : AntennaSubset N M, score A ≤ score Astar)
    (hnn : 0 ≤ score Astar) :
    laspdBestRate score predicted = jaspdBestRate score := by
  apply le_antisymm (laspdBestRate_le_jaspdBestRate score predicted)
  have h1 : jaspdBestRate score ≤ score Astar :=
    subsetSearchBestRate_le hnn fun A _ => hopt A
  exact h1.trans (le_subsetSearchBestRate_of_mem score hmem)

/-- **Global Optimality of Algorithm 3 (JASPD, Section III-B)**: When the inner precoding solver
returns `optValP1` on feasible antenna subsets and `0` on infeasible ones, Algorithm 3 attains
the exact global optimal value `optValP0` of Problem `P0`. -/
theorem jaspdBestRate_eq_optValP0 {N M K : ℕ} {Bbar σ_sq P_tot : ℝ}
    (hB : 0 ≤ Bbar) (hσ : 0 < σ_sq) (η : Fin K → ℝ) (h : Fin K → Fin N → ℂ)
    (hfeas : ∃ (A : AntennaSubset N M) (w : Fin K → Fin M → ℂ),
      IsFeasibleP0 Bbar σ_sq P_tot η h A w) :
    jaspdBestRate (fun A : AntennaSubset N M =>
      optValP1 Bbar σ_sq P_tot η (activeChannel h A.1 A.2)) =
      optValP0 M Bbar σ_sq P_tot η h := by
  let score : AntennaSubset N M → ℝ := fun A =>
    optValP1 Bbar σ_sq P_tot η (activeChannel h A.1 A.2)
  change jaspdBestRate score = optValP0 M Bbar σ_sq P_tot η h
  rw [optValP0_eq_sSup_optValP1 hB hσ η h hfeas]
  let S₁ : Set ℝ := {v : ℝ | ∃ A : AntennaSubset N M,
    (∃ w, IsFeasibleP1 Bbar σ_sq P_tot η (activeChannel h A.1 A.2) w) ∧
      v = optValP1 Bbar σ_sq P_tot η (activeChannel h A.1 A.2)}
  have hS₁_ne : S₁.Nonempty := by
    rcases hfeas with ⟨A, w, hAw⟩
    have hAw1 := (isFeasibleP0_iff ..).mp hAw
    exact ⟨optValP1 Bbar σ_sq P_tot η (activeChannel h A.1 A.2), A, ⟨w, hAw1⟩, rfl⟩
  have hS₁_bdd : BddAbove S₁ := by
    refine ⟨jaspdBestRate score, ?_⟩
    rintro v ⟨A, _, rfl⟩
    exact le_subsetSearchBestRate_of_mem score (Finset.mem_univ A)
  have h0_le_sSup : 0 ≤ sSup S₁ := by
    rcases hfeas with ⟨A, w, hAw⟩
    have hAw1 := (isFeasibleP0_iff ..).mp hAw
    have hrate_nn : 0 ≤ effectiveSumRate Bbar (activeChannel h A.1 A.2) w σ_sq := by
      rw [effectiveSumRate_eq_mul_sum]
      exact mul_nonneg hB (Finset.sum_nonneg fun k _ =>
        logb_two_one_add_sinr_nonneg (activeChannel h A.1 A.2) w hσ k)
    have hP1_bdd : BddAbove {r : ℝ | ∃ w',
        IsFeasibleP1 Bbar σ_sq P_tot η (activeChannel h A.1 A.2) w' ∧
          r = effectiveSumRate Bbar (activeChannel h A.1 A.2) w' σ_sq} := by
      refine ⟨p1SumRateUpperBound Bbar σ_sq P_tot (activeChannel h A.1 A.2), ?_⟩
      rintro r ⟨w', hw', rfl⟩
      exact effectiveSumRate_le_upperBound hB hσ hw'
    have hopt_nn : 0 ≤ optValP1 Bbar σ_sq P_tot η (activeChannel h A.1 A.2) := by
      rw [optValP1_def]
      exact hrate_nn.trans (le_csSup hP1_bdd ⟨w, hAw1, rfl⟩)
    exact hopt_nn.trans (le_csSup hS₁_bdd ⟨A, ⟨w, hAw1⟩, rfl⟩)
  apply le_antisymm
  · apply subsetSearchBestRate_le h0_le_sSup
    intro A _
    by_cases hA_feas : ∃ w, IsFeasibleP1 Bbar σ_sq P_tot η (activeChannel h A.1 A.2) w
    · exact le_csSup hS₁_bdd ⟨A, hA_feas, rfl⟩
    · have hempty : {r : ℝ | ∃ w,
          IsFeasibleP1 Bbar σ_sq P_tot η (activeChannel h A.1 A.2) w ∧
            r = effectiveSumRate Bbar (activeChannel h A.1 A.2) w σ_sq} = ∅ := by
        ext r; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨w, hw, _⟩; exact hA_feas ⟨w, hw⟩
      have hs : score A = 0 := by
        simp only [score, optValP1_def, hempty, Real.sSup_empty]
      rw [hs]
      exact h0_le_sSup
  · refine csSup_le hS₁_ne ?_
    rintro v ⟨A, _, rfl⟩
    exact le_subsetSearchBestRate_of_mem score (Finset.mem_univ A)

/-- The exhaustive search domain of Algorithm 3 has cardinality $\binom{N}{M}$. -/
theorem card_antennaSubset_univ (N M : ℕ) :
    Fintype.card (AntennaSubset N M) = Nat.choose N M := by
  have heq : Fintype.card (AntennaSubset N M) = (antennaSubsets N M).card := by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr
      { toFun := fun A => ⟨A.1, mem_antennaSubsets.mpr A.2⟩
        invFun := fun A => ⟨A.1, mem_antennaSubsets.mp A.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  rw [heq, card_antennaSubsets]

/-! ### Section IV: Deep Learning Preprocessing and Activation Functions -/

/-- Zero-padded channel matrix $\bar{\mathbf{H}} \in \mathbb{C}^{M \times N}$ obtained from
$\mathbf{H} \in \mathbb{C}^{K \times N}$ ($K \le M$) by appending $M - K$ zero rows
(Section IV-A). -/
def zeroPadChannel {N M K : ℕ} (h : Fin K → Fin N → ℂ) : Matrix (Fin M) (Fin N) ℂ :=
  fun m n => if hm : (m : ℕ) < K then h ⟨m.1, hm⟩ n else 0

lemma zeroPadChannel_of_lt {N M K : ℕ} (h : Fin K → Fin N → ℂ) (m : Fin M) (n : Fin N)
    (hm : (m : ℕ) < K) :
    zeroPadChannel h m n = h ⟨m.1, hm⟩ n := by
  simp [zeroPadChannel, hm]

lemma zeroPadChannel_of_ge {N M K : ℕ} (h : Fin K → Fin N → ℂ) (m : Fin M) (n : Fin N)
    (hm : K ≤ (m : ℕ)) :
    zeroPadChannel h m n = 0 := by
  have hnot : ¬ (m : ℕ) < K := not_lt.mpr hm
  simp [zeroPadChannel, hnot]

/-- Zero-padding preserves the channel Gram matrix $\bar{\mathbf{H}}^H \bar{\mathbf{H}} =
\mathbf{H}^H \mathbf{H}$ whenever $K \le M$ (Section IV-A feature extraction). -/
theorem zeroPadChannel_conjTranspose_mul {N M K : ℕ} (hKM : K ≤ M)
    (h : Fin K → Fin N → ℂ) :
    (zeroPadChannel (M := M) h).conjTranspose * zeroPadChannel (M := M) h =
      (Matrix.of h).conjTranspose * Matrix.of h := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, zeroPadChannel]
  rw [← Finset.sum_filter_of_ne (p := fun m : Fin M => (m : ℕ) < K)]
  · symm
    refine Finset.sum_nbij (fun k : Fin K => (⟨k.1, lt_of_lt_of_le k.2 hKM⟩ : Fin M))
      (fun k _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩)
      (fun a _ b _ hab => Fin.ext (by simpa using congrArg Fin.val hab))
      (fun m hm => ⟨⟨m.1, (Finset.mem_filter.mp hm).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      (fun k _ => by simp [k.2])
  · intro m _ hne
    by_contra hlt
    exact hne (by simp [hlt])

/-- One-hot training output label vector $\mathbf{b} \in \{0, 1\}^{\binom{N}{M}}$ associated with
the optimal antenna subset $\mathcal{A}^\star \in \boldsymbol{\mathcal{A}}$ (Section IV-A). -/
def oneHotLabel {N M : ℕ} (Astar : AntennaSubset N M) (A : AntennaSubset N M) : ℕ :=
  if A = Astar then 1 else 0

/-- Every entry of `oneHotLabel Astar` lies in $\{0, 1\}$, its support has cardinality
$\|\mathbf{b}\|_0 = 1$, and its entries sum to $1$. -/
theorem oneHotLabel_spec {N M : ℕ} (Astar : AntennaSubset N M) :
    (∀ A, oneHotLabel Astar A = 0 ∨ oneHotLabel Astar A = 1) ∧
    (Finset.univ.filter (fun A => oneHotLabel Astar A ≠ 0)).card = 1 ∧
    ∑ A : AntennaSubset N M, oneHotLabel Astar A = 1 := by
  refine ⟨fun A => by unfold oneHotLabel; split_ifs <;> simp, ?_, ?_⟩
  · have hfilt : Finset.univ.filter (fun A => oneHotLabel Astar A ≠ 0) = {Astar} := by
      ext A
      simp [oneHotLabel]
    rw [hfilt, Finset.card_singleton]
  · simp [oneHotLabel]

/-- Feature normalization $\mathbf{x}_{\mathrm{norm}} = \mathbf{x} / \max_i x_i$
(Section IV-A, IV-C). -/
def normalizeFeature {d : ℕ} (hd : 0 < d) (x : Fin d → ℝ) : Fin d → ℝ :=
  let m := Finset.univ.sup' (by
    have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    exact Finset.univ_nonempty) x
  fun i => x i / m

/-- Every entry of a normalized nonnegative nonzero feature vector lies in $[0, 1]$, and at least
one coordinate attains $1$. -/
theorem normalizeFeature_mem_Icc {d : ℕ} (hd : 0 < d) {x : Fin d → ℝ}
    (hnn : ∀ i, 0 ≤ x i) (hpos : ∃ i, 0 < x i) :
    (∀ i, normalizeFeature hd x i ∈ Set.Icc 0 1) ∧
    (∃ i, normalizeFeature hd x i = 1) := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  let m := Finset.univ.sup' Finset.univ_nonempty x
  have hm_pos : 0 < m := by
    rcases hpos with ⟨i₀, hi₀⟩
    exact hi₀.trans_le (Finset.le_sup' x (Finset.mem_univ i₀))
  constructor
  · intro i
    refine ⟨div_nonneg (hnn i) (le_of_lt hm_pos), ?_⟩
    rw [normalizeFeature, div_le_one hm_pos]
    exact Finset.le_sup' x (Finset.mem_univ i)
  · rcases Finset.exists_mem_eq_sup' Finset.univ_nonempty x with ⟨i₀, _, hi₀⟩
    refine ⟨i₀, ?_⟩
    change x i₀ / m = 1
    rw [← hi₀, div_self (ne_of_gt hm_pos)]

/-- Hidden-layer hyperbolic tangent sigmoid activation
$\mathtt{tansig}(z) = 2(1 + e^{-2z})^{-1} - 1$ (Section IV-B). -/
def tansig (z : ℝ) : ℝ :=
  2 * (1 + Real.exp (-2 * z))⁻¹ - 1

/-- Exact identity $\mathtt{tansig}(z) = \tanh(z)$. -/
theorem tansig_eq_tanh (z : ℝ) : tansig z = Real.tanh z := by
  unfold tansig
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
  have h1 : 0 < 1 + Real.exp (-2 * z) := by positivity
  have h2 : 0 < Real.exp z + Real.exp (-z) := by positivity
  have hexp : Real.exp (-2 * z) = Real.exp (-z) ^ 2 := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  have hcancel : Real.exp z * Real.exp (-z) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [hexp]
  field_simp [ne_of_gt h1, ne_of_gt h2]
  calc (2 - (1 + Real.exp (-z) ^ 2)) * (Real.exp z + Real.exp (-z))
      = (1 - Real.exp (-z) ^ 2) * (Real.exp z + Real.exp (-z)) := by ring
    _ = (Real.exp z * Real.exp (-z) + Real.exp (-z) ^ 2) * (Real.exp z - Real.exp (-z)) +
        (1 - Real.exp z * Real.exp (-z)) * (Real.exp z + Real.exp (-z)) := by ring
    _ = (1 + Real.exp (-z) ^ 2) * (Real.exp z - Real.exp (-z)) := by
          rw [hcancel]; ring

/-- $\mathtt{tansig}(z) \in (-1, 1)$ for every $z \in \mathbb{R}$. -/
theorem tansig_mem_Ioo (z : ℝ) : tansig z ∈ Set.Ioo (-1) 1 := by
  unfold tansig
  have hexp : 0 < Real.exp (-2 * z) := Real.exp_pos _
  have hden : 1 < 1 + Real.exp (-2 * z) := by linarith
  have hinv_pos : 0 < (1 + Real.exp (-2 * z))⁻¹ := inv_pos.mpr (by linarith)
  have hinv_lt : (1 + Real.exp (-2 * z))⁻¹ < 1 := inv_lt_one_of_one_lt₀ hden
  exact ⟨by linarith, by linarith⟩

/-- $\mathtt{tansig}$ is strictly increasing on $\mathbb{R}$. -/
theorem tansig_strictMono : StrictMono tansig := by
  intro a b hab
  unfold tansig
  have h1 : Real.exp (-2 * b) < Real.exp (-2 * a) := Real.exp_lt_exp.mpr (by linarith)
  have hpos : 0 < 1 + Real.exp (-2 * b) := by positivity
  have hinv : (1 + Real.exp (-2 * a))⁻¹ < (1 + Real.exp (-2 * b))⁻¹ :=
    inv_strictAnti₀ hpos (by linarith)
  linarith

/-- For $C \ge 1$, the output-layer canonical `InformationTheory.softmax` vector has strictly
positive entries summing to $1$ (Section IV-B). -/
theorem softmax_prob {C : ℕ} (hC : 0 < C) (z : Fin C → ℝ) :
    (∀ i, 0 < InformationTheory.softmax z i) ∧
      (∑ i : Fin C, InformationTheory.softmax z i = 1) := by
  have : Nonempty (Fin C) := ⟨⟨0, hC⟩⟩
  exact ⟨InformationTheory.softmax_pos z, InformationTheory.sum_softmax z⟩

/-! ### Section V-B: Complexity Gain and Effective-Rate Advantage -/

/-- Complexity gain of L-ASPD relative to exhaustive search (Section V-B, eq. (17)):
$\theta(K_{\mathcal{S}}) = \frac{\tau(\binom{N}{M} - K_{\mathcal{S}})}{\tau \binom{N}{M}}$. -/
def complexityGain (N M K_S : ℕ) (τ : ℝ) : ℝ :=
  (τ * ((Nat.choose N M : ℝ) - (K_S : ℝ))) / (τ * (Nat.choose N M : ℝ))

/-- **Section V-B, eq. (17)**: For $\tau > 0$ and $M \le N$, the computation-time factor $\tau$
cancels and $\theta(K_{\mathcal{S}}) = 1 - \frac{K_{\mathcal{S}}}{\binom{N}{M}}$. -/
theorem complexityGain_eq {N M K_S : ℕ} (hMN : M ≤ N) {τ : ℝ} (hτ : 0 < τ) :
    complexityGain N M K_S τ = 1 - (K_S : ℝ) / (Nat.choose N M : ℝ) := by
  unfold complexityGain
  have hch_pos : (0 : ℝ) < (Nat.choose N M : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos hMN)
  field_simp [ne_of_gt hτ, ne_of_gt hch_pos]

/-- Complexity gain lies in $[0, 1]$ for $K_{\mathcal{S}} \le \binom{N}{M}$. -/
theorem complexityGain_mem_Icc {N M K_S : ℕ} (hMN : M ≤ N) (hK : K_S ≤ Nat.choose N M)
    {τ : ℝ} (hτ : 0 < τ) :
    complexityGain N M K_S τ ∈ Set.Icc 0 1 := by
  rw [complexityGain_eq hMN hτ]
  have hch_pos : (0 : ℝ) < (Nat.choose N M : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hMN)
  have hle : (K_S : ℝ) ≤ (Nat.choose N M : ℝ) := Nat.cast_le.mpr hK
  have hdiv_le : (K_S : ℝ) / (Nat.choose N M : ℝ) ≤ 1 := (div_le_one hch_pos).mpr hle
  have hdiv_nn : 0 ≤ (K_S : ℝ) / (Nat.choose N M : ℝ) :=
    div_nonneg (Nat.cast_nonneg _) (le_of_lt hch_pos)
  exact ⟨by linarith, by linarith⟩

/-- Complexity gain $\theta(K_{\mathcal{S}})$ is antitone in the number of predicted subsets
$K_{\mathcal{S}}$ (Section V-B, eq. (17)). -/
theorem complexityGain_antitone {N M : ℕ} (hMN : M ≤ N) {τ : ℝ} (hτ : 0 < τ) :
    Antitone (fun K_S : ℕ => complexityGain N M K_S τ) := by
  intro K₁ K₂ hle
  dsimp only
  rw [complexityGain_eq hMN hτ, complexityGain_eq hMN hτ]
  have hch_pos : (0 : ℝ) < (Nat.choose N M : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hMN)
  have hcast : (K₁ : ℝ) ≤ (K₂ : ℝ) := Nat.cast_le.mpr hle
  have hdiv : (K₁ : ℝ) / (Nat.choose N M : ℝ) ≤ (K₂ : ℝ) / (Nat.choose N M : ℝ) :=
    div_le_div_of_nonneg_right hcast (le_of_lt hch_pos)
  linarith

/-- **Effective-Rate Advantage of L-ASPD under Limited Processing Time (Sections IV-C & V-C)**:
If L-ASPD achieves spectral efficiency $R_{\mathrm{L}}$ and JASPD achieves spectral efficiency
$R_{\mathrm{J}} > 0$ with $R_{\mathrm{L}} \ge \alpha R_{\mathrm{J}}$, and L-ASPD's shorter
processing time $\tau_{\mathrm{pro}}^{\mathrm{L}} < \tau_{\mathrm{pro}}^{\mathrm{J}}$ yields
$\alpha \bar{B}_{\mathrm{L}} > \bar{B}_{\mathrm{J}}$, then L-ASPD strictly surpasses JASPD in
effective sum rate. -/
theorem laspd_effectiveRate_gt_jaspd {B T τ_csi τ_pro_L τ_pro_J R_L R_J α : ℝ}
    (hRL_ge : α * R_J ≤ R_L) (hRJ_pos : 0 < R_J)
    (hBL_pos : 0 < effectiveBandwidth B T τ_csi τ_pro_L)
    (hgain : effectiveBandwidth B T τ_csi τ_pro_J < α * effectiveBandwidth B T τ_csi τ_pro_L) :
    effectiveBandwidth B T τ_csi τ_pro_J * R_J <
      effectiveBandwidth B T τ_csi τ_pro_L * R_L := by
  have h1 : effectiveBandwidth B T τ_csi τ_pro_J * R_J <
      (α * effectiveBandwidth B T τ_csi τ_pro_L) * R_J :=
    mul_lt_mul_of_pos_right hgain hRJ_pos
  have h2 : (α * effectiveBandwidth B T τ_csi τ_pro_L) * R_J ≤
      effectiveBandwidth B T τ_csi τ_pro_L * R_L := by
    calc (α * effectiveBandwidth B T τ_csi τ_pro_L) * R_J
        = effectiveBandwidth B T τ_csi τ_pro_L * (α * R_J) := by ring
      _ ≤ effectiveBandwidth B T τ_csi τ_pro_L * R_L :=
          mul_le_mul_of_nonneg_left hRL_ge (le_of_lt hBL_pos)
  exact h1.trans_le h2

/-! ### Joint Non-Vacuity Verification on a Genuine Complex Multi-User MISO System -/

/-- **Joint Non-Vacuity Theorem**: There exists a concrete, non-degenerate complex multi-user
MISO system ($N = 4 > M = 2 \ge K = 2$, genuinely complex channels with nonzero imaginary parts,
positive bandwidth $\bar{B} > 0$, positive noise variance $\sigma^2 > 0$, positive QoS thresholds
$\eta_k > 0$, and positive power budget $P_{\mathrm{tot}} > 0$) for which:
1. Problems `P0`, `P1(A)`, `(OP:SDR1)`, `(OP:SDR1 ini)`, `P2(y_0)`, `(OP:dc1)`, and repaired
   `P3(ŵ, û)` are all simultaneously feasible;
2. Both Algorithm 1 (Proposition 1) and Algorithm 2 admit infinite monotone convergent iterate
   sequences. -/
theorem joint_system_nonvacuous :
    ∃ (B T τ_pro σ_sq P_tot : ℝ) (η : Fin 2 → ℝ) (h : Fin 2 → Fin 4 → ℂ)
      (A : AntennaSubset 4 2) (w : Fin 2 → Fin 2 → ℂ),
      let τ_csi : ℝ := (tauCsi 4 2 2 : ℝ)
      let Bbar : ℝ := effectiveBandwidth B T τ_csi τ_pro
      let hA := activeChannel h A.1 A.2
      0 < B ∧ 0 < T ∧ τ_csi + τ_pro < T ∧ 0 < Bbar ∧ 0 < σ_sq ∧ 0 < P_tot ∧
      (∀ k, 0 < η k) ∧
      (∃ k m, (hA k m).im ≠ 0) ∧
      IsFeasibleP0 Bbar σ_sq P_tot η h A w ∧
      IsFeasibleSDR1Init Bbar σ_sq P_tot η hA (fun k => precodingMat (w k)) ∧
      (∃ seq1 : Algorithm1Sequence Bbar σ_sq P_tot η hA,
        Monotone seq1.objVal ∧ ∃ L, Tendsto seq1.objVal atTop (nhds L)) ∧
      (∃ seq2 : Algorithm2Sequence Bbar σ_sq P_tot η hA,
        Monotone seq2.objVal ∧ ∃ L, Tendsto seq2.objVal atTop (nhds L)) := by
  let B : ℝ := 2
  let T : ℝ := 20
  let τ_pro : ℝ := 4
  let σ_sq : ℝ := 1
  let P_tot : ℝ := 4
  let η : Fin 2 → ℝ := fun _ => 1
  -- Channel matrix with complex entries and orthogonal first two columns on A = {0, 1}
  let h : Fin 2 → Fin 4 → ℂ :=
    ![![(2 : ℂ) * Complex.I, 0, 1, 0], ![0, (2 : ℂ) * Complex.I, 0, 1]]
  let A : AntennaSubset 4 2 := ⟨{0, 1}, by decide⟩
  let w : Fin 2 → Fin 2 → ℂ := ![![1, 0], ![0, 1]]
  refine ⟨B, T, τ_pro, σ_sq, P_tot, η, h, A, w, ?_⟩
  have hτ_csi : (tauCsi 4 2 2 : ℝ) = 6 := by
    rw [tauCsi_def]; norm_num
  have hBbar : effectiveBandwidth B T (tauCsi 4 2 2 : ℝ) τ_pro = 1 := by
    rw [effectiveBandwidth_def, hτ_csi]; norm_num [B, T, τ_pro]
  have hmem0 : A.1.orderEmbOfFin A.2 0 ∈ ({0, 1} : Finset (Fin 4)) :=
    Finset.orderEmbOfFin_mem A.1 A.2 0
  have hmem1 : A.1.orderEmbOfFin A.2 1 ∈ ({0, 1} : Finset (Fin 4)) :=
    Finset.orderEmbOfFin_mem A.1 A.2 1
  have hlt01 : A.1.orderEmbOfFin A.2 0 < A.1.orderEmbOfFin A.2 1 :=
    (A.1.orderEmbOfFin A.2).strictMono (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem0 hmem1
  have hord0 : A.1.orderEmbOfFin A.2 0 = 0 := by
    rcases hmem0 with h0 | h0 <;> rcases hmem1 with h1 | h1 <;> simp_all
  have hord1 : A.1.orderEmbOfFin A.2 1 = 1 := by
    rcases hmem0 with h0 | h0 <;> rcases hmem1 with h1 | h1 <;> simp_all
  have hhA0 : activeChannel h A.1 A.2 0 = ![(2 : ℂ) * Complex.I, 0] := by
    ext m; fin_cases m <;> simp [activeChannel_apply, hord0, hord1, h]
  have hhA1 : activeChannel h A.1 A.2 1 = ![0, (2 : ℂ) * Complex.I] := by
    ext m; fin_cases m <;> simp [activeChannel_apply, hord0, hord1, h]
  have hproj00 : channelProj (activeChannel h A.1 A.2 0) (w 0) = 2 * Complex.I := by
    rw [channelProj_def, Fin.sum_univ_two, hhA0]; simp [w]
  have hproj01 : channelProj (activeChannel h A.1 A.2 0) (w 1) = 0 := by
    rw [channelProj_def, Fin.sum_univ_two, hhA0]; simp [w]
  have hproj10 : channelProj (activeChannel h A.1 A.2 1) (w 0) = 0 := by
    rw [channelProj_def, Fin.sum_univ_two, hhA1]; simp [w]
  have hproj11 : channelProj (activeChannel h A.1 A.2 1) (w 1) = 2 * Complex.I := by
    rw [channelProj_def, Fin.sum_univ_two, hhA1]; simp [w]
  have her0 : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
  have her1 : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
  have hsinr : ∀ k : Fin 2, sinr (activeChannel h A.1 A.2) w σ_sq k = 4 := by
    intro k
    have hk : k = 0 ∨ k = 1 := by fin_cases k <;> decide
    rcases hk with rfl | rfl
    · rw [sinr_def, signalPower_def, interferencePlusNoise_def, her0]
      simp [hproj00, hproj01, σ_sq]
      norm_num
    · rw [sinr_def, signalPower_def, interferencePlusNoise_def, her1]
      simp [hproj10, hproj11, σ_sq]
      norm_num
  have hpwr : totalTransmitPower w = 2 := by
    rw [totalTransmitPower_def, Fin.sum_univ_two, vecNormSq_def, vecNormSq_def,
      Fin.sum_univ_two, Fin.sum_univ_two]
    simp [w]
    norm_num
  have hBbar_pos : 0 < effectiveBandwidth B T (tauCsi 4 2 2 : ℝ) τ_pro := by
    rw [hBbar]; norm_num
  have hσ_pos : 0 < σ_sq := by norm_num [σ_sq]
  have hη_pos : ∀ k : Fin 2, 0 < η k := fun _ => by norm_num [η]
  have hp0 : IsFeasibleP0 (effectiveBandwidth B T (tauCsi 4 2 2 : ℝ) τ_pro) σ_sq P_tot η h A w := by
    rw [isFeasibleP0_iff, isFeasibleP1_iff]
    refine ⟨fun k => ?_, by rw [hpwr]; norm_num [P_tot]⟩
    rw [effectiveRate_def, hBbar, hsinr k, one_mul]
    have hlog : Real.logb 2 2 ≤ Real.logb 2 (1 + 4) :=
      Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by norm_num)
    rw [Real.logb_self_eq_one (by norm_num)] at hlog
    simpa [η] using hlog
  have hinit_sdr : IsFeasibleSDR1Init (effectiveBandwidth B T (tauCsi 4 2 2 : ℝ) τ_pro)
      σ_sq P_tot η (activeChannel h A.1 A.2) (fun k => precodingMat (w k)) := by
    rw [isFeasibleSDR1Init_iff]
    refine ⟨fun k => precodingMat_posSemidef (w k), fun k => ?_, ?_⟩
    · have hpow : (2 : ℝ) ^ (η k / effectiveBandwidth B T (tauCsi 4 2 2 : ℝ) τ_pro) - 1 = 1 := by
        rw [hBbar]; norm_num [η]
      rw [hpow, div_one]
      have hk : k = 0 ∨ k = 1 := by fin_cases k <;> decide
      rcases hk with rfl | rfl
      · rw [her0]; simp [sdrTrace_precodingMat, hproj00, hproj01, σ_sq]
      · rw [her1]; simp [sdrTrace_precodingMat, hproj10, hproj11, σ_sq]
    · have htr : ∑ k : Fin 2, (precodingMat (w k)).trace.re = totalTransmitPower w := by
        rw [totalTransmitPower_def]; simp [trace_precodingMat]
      rw [htr, hpwr]
      norm_num [P_tot]
  have hp2_init := remark2_init_yields_feasibleP2SDR hBbar_pos hσ_pos hη_pos hinit_sdr
  rcases exists_algorithm1Sequence hσ_pos η (activeChannel h A.1 A.2) _ ⟨_, _, _, hp2_init⟩ with
    ⟨seq1, _⟩
  have hseq1_conv := proposition1_sdr_converges (le_of_lt hBbar_pos) hσ_pos seq1
  have hrem4 := remark4_init_feasible hBbar_pos hσ_pos hη_pos hinit_sdr
  rcases exists_algorithm2Sequence hBbar_pos hσ_pos hη_pos (activeChannel h A.1 A.2) w _
      hrem4.1 with ⟨seq2, _, hseq2_u0⟩
  have hu0_pos : ∀ k, 0 < seq2.uHat 0 k := by
    intro k; rw [hseq2_u0]; dsimp only; rw [hsinr k]; norm_num
  have hseq2_conv := algorithm2_converges hBbar_pos hσ_pos hη_pos seq2 hu0_pos
  refine ⟨by norm_num [B], by norm_num [T], by rw [hτ_csi]; norm_num [T, τ_pro],
    hBbar_pos, hσ_pos, by norm_num [P_tot], hη_pos, ?_, hp0, hinit_sdr,
    ⟨seq1, proposition1_sdr_monotone seq1, hseq1_conv⟩,
    ⟨seq2, algorithm2_monotone hBbar_pos hσ_pos hη_pos seq2 hu0_pos, hseq2_conv⟩⟩
  refine ⟨0, 0, ?_⟩
  rw [hhA0]
  simp

end Papers.arxiv_2101_07004

end
