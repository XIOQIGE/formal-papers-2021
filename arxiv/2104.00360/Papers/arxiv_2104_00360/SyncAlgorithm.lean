module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xia Jiang, Xianlin Zeng, Jian Sun, Jie
   Chen, "Distributed synchronous and asynchronous algorithms for semi-definite programming with
   diagonal constraints", arXiv:2104.00360, https://arxiv.org/abs/2104.00360. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_00360.Defs

/-!
# Distributed Synchronous Algorithm, Compact Equivalence, and Objective Descent

Formalization of the Distributed Synchronous Algorithm (DSA), its step-size condition, its
equivalence with the compact Gauss–Seidel sphere iteration $h_{\mathrm{SM}}$, objective
equivalence, and exact per-iteration objective decrease for
*Distributed synchronous and asynchronous algorithms for semi-definite programming with diagonal
constraints* (`arXiv:2104.00360`).

## Main declarations

- `Papers.arxiv_2104_00360.ValidSyncStepSize`,
  `Papers.arxiv_2104_00360.sum_insert_ch_Mbar_eq_globalMatrix`,
  `Papers.arxiv_2104_00360.validSyncStepSize_globalRow_lt_one`,
  `Papers.arxiv_2104_00360.validSyncStepSize_globalRow_lt_one'`,
  `Papers.arxiv_2104_00360.validSyncStepSize_iff_lt_inv`.
- `Papers.arxiv_2104_00360.dsaLocalField`, `Papers.arxiv_2104_00360.dsaChildMsg`,
  `Papers.arxiv_2104_00360.dsaVarUpdate`, `Papers.arxiv_2104_00360.dsaAgentSweep`,
  `Papers.arxiv_2104_00360.dsaStep`.
- `Papers.arxiv_2104_00360.gsCoordStep`, `Papers.arxiv_2104_00360.gsCoordDenom_pos`,
  `Papers.arxiv_2104_00360.hSMVec`, `Papers.arxiv_2104_00360.hSM`.
- `Papers.arxiv_2104_00360.cmp_lem`, `Papers.arxiv_2104_00360.cmp_lem_iterate`,
  `Papers.arxiv_2104_00360.ques_equal`, `Papers.arxiv_2104_00360.f_decrease`,
  `Papers.arxiv_2104_00360.isCriticalPoint_iff_hSM_eq_self`,
  `Papers.arxiv_2104_00360.f_decrease_dsa`.

## Source correspondence

- `bare_jrnl.tex`:
  `\eqref{theta_de}`, `\eqref{distri_mes_syn}`, `\eqref{vupdatesm}`, `\eqref{syn_sup}`,
  `Algorithm \ref{algo_sum}` (DSA), `\eqref{msum}`, `Lemma \ref{cmp_lem}`,
  `Lemma \ref{ques_equal}`, and `Lemma \ref{f_decrease}`.
-/

public section

open Matrix Set
open scoped InnerProductSpace

namespace Papers.arxiv_2104_00360

section StepSize

/-- Valid synchronous step-size condition (`\eqref{theta_de}`): for each agent $i$ and owned
coordinate $j \in \mathcal{R}_{i, \mathrm{par}(i)}$, $\theta_j > 0$ and
$\theta_j \sum_{s \in \{i\} \cup \mathrm{ch}(i)} \|\overline{M}^s_{j,:}\|_1 < 1$. -/
def ValidSyncStepSize {m n : ℕ} (d : AgentDecomposition m n) (θ : Fin n → ℝ) : Prop :=
  ∀ i : Fin m, ∀ j ∈ d.R_par i,
    0 < θ j ∧ θ j * (∑ s ∈ insert i (d.ch i), ∑ l : Fin n, |d.Mbar s j l|) < 1

theorem validSyncStepSize_def {m n : ℕ} (d : AgentDecomposition m n) (θ : Fin n → ℝ) :
    ValidSyncStepSize d θ =
      ∀ i : Fin m, ∀ j ∈ d.R_par i,
        0 < θ j ∧ θ j * (∑ s ∈ insert i (d.ch i), ∑ l : Fin n, |d.Mbar s j l|) < 1 := by
  rfl

/-- Local-to-global matrix row aggregation (`\eqref{msum}`): for an owned coordinate
$j \in \mathcal{R}_{i, \mathrm{par}(i)}$, summing $\overline{M}^s_{j,l}$ over $s \in \{i\} \cup
\mathrm{ch}(i)$ recovers $M_{j,l}$. -/
theorem sum_insert_ch_Mbar_eq_globalMatrix {m n : ℕ} (d : AgentDecomposition m n)
    {i : Fin m} {j : Fin n} (hj : j ∈ d.R_par i) (l : Fin n) :
    ∑ s ∈ insert i (d.ch i), d.Mbar s j l = d.globalMatrix j l := by
  rw [d.globalMatrix_apply]
  refine Finset.sum_subset (Finset.subset_univ _) fun s _ hs ↦ ?_
  have hj_not_mem : j ∉ d.J s := by
    intro hjs
    have hown : d.owner j = i := (d.mem_R_par_iff_owner i j).mp hj
    have hle : i ≤ s := hown ▸ d.owner_le hjs
    have hne : s ≠ i := by rintro rfl; exact hs (Finset.mem_insert_self s _)
    have hlt : i < s := lt_of_le_of_ne hle hne.symm
    have hch : s ∈ d.ch i := by
      rw [d.mem_ch_iff]
      exact ⟨hlt, ⟨j, Finset.mem_inter.mpr ⟨hjs, d.R_par_subset_J i hj⟩⟩⟩
    exact hs (Finset.mem_insert_of_mem hch)
  exact d.Mbar_support s j l (Or.inl hj_not_mem)

/-- A valid synchronous step size satisfies $\theta_j > 0$ and $\theta_j \|M_{j,:}\|_1 < 1$
for every coordinate $j$. -/
theorem validSyncStepSize_globalRow_lt_one {m n : ℕ} {d : AgentDecomposition m n} {θ : Fin n → ℝ}
    (hθ : ValidSyncStepSize d θ) (j : Fin n) :
    0 < θ j ∧ θ j * (∑ l : Fin n, |d.globalMatrix j l|) < 1 := by
  have hj : j ∈ d.R_par (d.owner j) := (d.mem_R_par_iff_owner (d.owner j) j).mpr rfl
  obtain ⟨hpos, hlt⟩ := hθ (d.owner j) j hj
  refine ⟨hpos, lt_of_le_of_lt ?_ hlt⟩
  refine mul_le_mul_of_nonneg_left ?_ hpos.le
  calc ∑ l : Fin n, |d.globalMatrix j l|
      = ∑ l : Fin n, |∑ s ∈ insert (d.owner j) (d.ch (d.owner j)), d.Mbar s j l| := by
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [sum_insert_ch_Mbar_eq_globalMatrix d hj l]
    _ ≤ ∑ l : Fin n, ∑ s ∈ insert (d.owner j) (d.ch (d.owner j)), |d.Mbar s j l| :=
        Finset.sum_le_sum fun l _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ = ∑ s ∈ insert (d.owner j) (d.ch (d.owner j)), ∑ l : Fin n, |d.Mbar s j l| :=
        Finset.sum_comm

/-- Off-diagonal row-norm bound induced by `ValidSyncStepSize`: $\theta_j > 0$ and
$\theta_j \sum_{l \neq j} |M_{j,l}| < 1$ for every coordinate $j$. -/
theorem validSyncStepSize_globalRow_lt_one' {m n : ℕ} {d : AgentDecomposition m n} {θ : Fin n → ℝ}
    (hθ : ValidSyncStepSize d θ) (j : Fin n) :
    0 < θ j ∧ θ j * (∑ l : Fin n with l ≠ j, |d.globalMatrix j l|) < 1 := by
  obtain ⟨hpos, hlt⟩ := validSyncStepSize_globalRow_lt_one hθ j
  refine ⟨hpos, lt_of_le_of_lt ?_ hlt⟩
  refine mul_le_mul_of_nonneg_left ?_ hpos.le
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ abs_nonneg _

/-- Equivalent inverse-bound form of `ValidSyncStepSize` when every aggregated row norm is
strictly positive. -/
theorem validSyncStepSize_iff_lt_inv {m n : ℕ} {d : AgentDecomposition m n} {θ : Fin n → ℝ}
    (hpos : ∀ i : Fin m, ∀ j ∈ d.R_par i,
      0 < ∑ s ∈ insert i (d.ch i), ∑ l : Fin n, |d.Mbar s j l|) :
    ValidSyncStepSize d θ ↔
      ∀ i : Fin m, ∀ j ∈ d.R_par i,
        0 < θ j ∧ θ j < (∑ s ∈ insert i (d.ch i), ∑ l : Fin n, |d.Mbar s j l|)⁻¹ := by
  rw [validSyncStepSize_def]
  refine forall_congr' fun i ↦ forall_congr' fun j ↦ imp_congr_right fun hj ↦ ?_
  refine and_congr_right fun _ ↦ ?_
  rw [← one_div, lt_div_iff₀ (hpos i j hj)]

end StepSize

section DistributedAlgorithm

/-- Local field $p_j^i$ accumulated by agent $i$ over off-diagonal local indices
$l \in J_i \setminus \{j\}$. -/
def dsaLocalField {m n p : ℕ} (d : AgentDecomposition m n) (i : Fin m)
    (Vi : Fin n → EuclideanSpace ℝ (Fin p)) (j : Fin n) : EuclideanSpace ℝ (Fin p) :=
  ∑ l ∈ (d.J i).erase j, d.Mbar i j l • Vi l

theorem dsaLocalField_def {m n p : ℕ} (d : AgentDecomposition m n) (i : Fin m)
    (Vi : Fin n → EuclideanSpace ℝ (Fin p)) (j : Fin n) :
    dsaLocalField d i Vi j = ∑ l ∈ (d.J i).erase j, d.Mbar i j l • Vi l := by
  rfl

/-- Child-to-parent message $\varpi_j^{r,i} = \sum_{l \in J_r} \overline{M}^r_{j,l} v_l^r$
(`\eqref{distri_mes_syn}`); vanishes automatically when $j \notin J_r$. -/
def dsaChildMsg {m n p : ℕ} (d : AgentDecomposition m n) (r : Fin m)
    (Vr : Fin n → EuclideanSpace ℝ (Fin p)) (j : Fin n) : EuclideanSpace ℝ (Fin p) :=
  ∑ l ∈ d.J r, d.Mbar r j l • Vr l

theorem dsaChildMsg_def {m n p : ℕ} (d : AgentDecomposition m n) (r : Fin m)
    (Vr : Fin n → EuclideanSpace ℝ (Fin p)) (j : Fin n) :
    dsaChildMsg d r Vr j = ∑ l ∈ d.J r, d.Mbar r j l • Vr l := by
  rfl

/-- Single-coordinate update of agent $i$ for $j \in \mathcal{R}_{i,\mathrm{par}(i)}$
(`\eqref{vupdatesm}`), together with the immediate broadcast `\eqref{syn_sup}` to every child
$k \in \mathrm{ch}(i)$ sharing $j \in J_k$. -/
noncomputable def dsaVarUpdate {m n p : ℕ} (d : AgentDecomposition m n) (θ : Fin n → ℝ)
    (i : Fin m) (j : Fin n) (Vloc : Fin m → Fin n → EuclideanSpace ℝ (Fin p)) :
    Fin m → Fin n → EuclideanSpace ℝ (Fin p) :=
  if j ∈ d.R_par i then
    let g := dsaLocalField d i (Vloc i) j + ∑ r ∈ d.ch i, dsaChildMsg d r (Vloc r) j
    let vNew := normalizeVec (Vloc i j - θ j • g)
    fun k l ↦ if l = j ∧ (k = i ∨ (k ∈ d.ch i ∧ j ∈ d.J k)) then vNew else Vloc k l
  else
    Vloc

theorem dsaVarUpdate_def {m n p : ℕ} (d : AgentDecomposition m n) (θ : Fin n → ℝ)
    (i : Fin m) (j : Fin n) (Vloc : Fin m → Fin n → EuclideanSpace ℝ (Fin p)) :
    dsaVarUpdate d θ i j Vloc =
      if j ∈ d.R_par i then
        let g := dsaLocalField d i (Vloc i) j + ∑ r ∈ d.ch i, dsaChildMsg d r (Vloc r) j
        let vNew := normalizeVec (Vloc i j - θ j • g)
        fun k l ↦ if l = j ∧ (k = i ∨ (k ∈ d.ch i ∧ j ∈ d.J k)) then vNew else Vloc k l
      else
        Vloc := by
  rfl

theorem dsaVarUpdate_of_not_mem {m n p : ℕ} (d : AgentDecomposition m n) (θ : Fin n → ℝ)
    {i : Fin m} {j : Fin n} (hj : j ∉ d.R_par i)
    (Vloc : Fin m → Fin n → EuclideanSpace ℝ (Fin p)) :
    dsaVarUpdate d θ i j Vloc = Vloc := by
  rw [dsaVarUpdate_def, ite_eq_right_iff.mpr fun h ↦ False.elim (hj h)]

theorem dsaVarUpdate_apply_self {m n p : ℕ} (d : AgentDecomposition m n) (θ : Fin n → ℝ)
    {i : Fin m} {j : Fin n} (hj : j ∈ d.R_par i)
    (Vloc : Fin m → Fin n → EuclideanSpace ℝ (Fin p)) :
    dsaVarUpdate d θ i j Vloc i j =
      normalizeVec (Vloc i j -
        θ j • (dsaLocalField d i (Vloc i) j + ∑ r ∈ d.ch i, dsaChildMsg d r (Vloc r) j)) := by
  rw [dsaVarUpdate_def, ite_eq_left_iff.mpr fun h ↦ False.elim (h hj),
    ite_eq_left_iff.mpr fun h ↦ False.elim (h ⟨rfl, Or.inl rfl⟩)]

theorem dsaVarUpdate_apply_ne {m n p : ℕ} (d : AgentDecomposition m n) (θ : Fin n → ℝ)
    (i : Fin m) {j l : Fin n} (hlj : l ≠ j)
    (Vloc : Fin m → Fin n → EuclideanSpace ℝ (Fin p)) (k : Fin m) :
    dsaVarUpdate d θ i j Vloc k l = Vloc k l := by
  rw [dsaVarUpdate_def]
  by_cases hj : j ∈ d.R_par i
  · rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hj),
      ite_eq_right_iff.mpr fun h ↦ False.elim (hlj h.1)]
  · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hj h)]

theorem dsaVarUpdate_apply_of_mem {m n p : ℕ} (d : AgentDecomposition m n) (θ : Fin n → ℝ)
    {i : Fin m} {j : Fin n} (hj : j ∈ d.R_par i)
    (Vloc : Fin m → Fin n → EuclideanSpace ℝ (Fin p)) (k : Fin m) (l : Fin n) :
    dsaVarUpdate d θ i j Vloc k l =
      if l = j ∧ (k = i ∨ (k ∈ d.ch i ∧ j ∈ d.J k)) then
        normalizeVec (Vloc i j -
          θ j • (dsaLocalField d i (Vloc i) j + ∑ r ∈ d.ch i, dsaChildMsg d r (Vloc r) j))
      else
        Vloc k l := by
  rw [dsaVarUpdate_def, ite_eq_left_iff.mpr fun h ↦ False.elim (h hj)]

/-- Agent $i$'s inner sweep over $j = 0, \dots, n - 1$ (`Algorithm \ref{algo_sum}`). -/
noncomputable def dsaAgentSweep {m n p : ℕ} (d : AgentDecomposition m n) (θ : Fin n → ℝ)
    (i : Fin m) (Vloc : Fin m → Fin n → EuclideanSpace ℝ (Fin p)) :
    Fin m → Fin n → EuclideanSpace ℝ (Fin p) :=
  (List.finRange n).foldl (fun acc j ↦ dsaVarUpdate d θ i j acc) Vloc

theorem dsaAgentSweep_def {m n p : ℕ} (d : AgentDecomposition m n) (θ : Fin n → ℝ)
    (i : Fin m) (Vloc : Fin m → Fin n → EuclideanSpace ℝ (Fin p)) :
    dsaAgentSweep d θ i Vloc =
      (List.finRange n).foldl (fun acc j ↦ dsaVarUpdate d θ i j acc) Vloc := by
  rfl

/-- One full iteration of the Distributed Synchronous Algorithm (`Algorithm \ref{algo_sum}`),
sweeping agents $i = m - 1, \dots, 0$. -/
noncomputable def dsaStep {m n p : ℕ} (d : AgentDecomposition m n) (θ : Fin n → ℝ)
    (Vloc : Fin m → Fin n → EuclideanSpace ℝ (Fin p)) :
    Fin m → Fin n → EuclideanSpace ℝ (Fin p) :=
  (List.finRange m).foldr (fun i acc ↦ dsaAgentSweep d θ i acc) Vloc

theorem dsaStep_def {m n p : ℕ} (d : AgentDecomposition m n) (θ : Fin n → ℝ)
    (Vloc : Fin m → Fin n → EuclideanSpace ℝ (Fin p)) :
    dsaStep d θ Vloc = (List.finRange m).foldr (fun i acc ↦ dsaAgentSweep d θ i acc) Vloc := by
  rfl

end DistributedAlgorithm

section CompactGaussSeidel

private lemma sum_filter_ne_eq_sum_erase {n : ℕ} {α : Type*} [AddCommMonoid α]
    (j : Fin n) (f : Fin n → α) :
    (∑ l : Fin n with l ≠ j, f l) = ∑ l ∈ Finset.univ.erase j, f l := by
  rw [Finset.filter_ne']

private lemma sum_erase_eq_sum_lt_add_sum_gt {n : ℕ} {α : Type*} [AddCommMonoid α]
    (j : Fin n) (f : Fin n → α) :
    (∑ l ∈ Finset.univ.erase j, f l) =
      (∑ l : Fin n with l < j, f l) + ∑ l : Fin n with j < l, f l := by
  have hdisj : Disjoint (Finset.univ.filter (· < j)) (Finset.univ.filter (j < ·)) := by
    rw [Finset.disjoint_left]
    intro l hl1 hl2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl1 hl2
    exact lt_asymm hl1 hl2
  have hunion :
      Finset.univ.filter (· < j) ∪ Finset.univ.filter (j < ·) = Finset.univ.erase j := by
    ext l
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
    exact ⟨fun h ↦ ⟨h.elim ne_of_lt ne_of_gt, trivial⟩, fun h ↦ lt_or_gt_of_ne h.1⟩
  rw [← hunion, Finset.sum_union hdisj]

/-- Single-coordinate Gauss–Seidel sphere update $\psi_j(V)$ replacing coordinate $j$ by
$\mathrm{normal}(v_j - \theta_j \sum_{l \neq j} M_{j,l} v_l)$. -/
noncomputable def gsCoordStep {p n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (θ : Fin n → ℝ)
    (j : Fin n) (V : Fin n → EuclideanSpace ℝ (Fin p)) :
    Fin n → EuclideanSpace ℝ (Fin p) :=
  Function.update V j (normalizeVec (V j - θ j • ∑ l : Fin n with l ≠ j, M j l • V l))

theorem gsCoordStep_def {p n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (θ : Fin n → ℝ)
    (j : Fin n) (V : Fin n → EuclideanSpace ℝ (Fin p)) :
    gsCoordStep M θ j V =
      Function.update V j (normalizeVec (V j - θ j • ∑ l : Fin n with l ≠ j, M j l • V l)) := by
  rfl

@[simp]
theorem gsCoordStep_apply_self {p n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (θ : Fin n → ℝ)
    (j : Fin n) (V : Fin n → EuclideanSpace ℝ (Fin p)) :
    gsCoordStep M θ j V j =
      normalizeVec (V j - θ j • ∑ l : Fin n with l ≠ j, M j l • V l) := by
  rw [gsCoordStep_def, Function.update_self]

@[simp]
theorem gsCoordStep_apply_ne {p n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (θ : Fin n → ℝ)
    {j l : Fin n} (hlj : l ≠ j) (V : Fin n → EuclideanSpace ℝ (Fin p)) :
    gsCoordStep M θ j V l = V l := by
  rw [gsCoordStep_def, Function.update_of_ne hlj]

theorem gsCoordStep_apply {p n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (θ : Fin n → ℝ)
    (j : Fin n) (V : Fin n → EuclideanSpace ℝ (Fin p)) (l : Fin n) :
    gsCoordStep M θ j V l =
      if l = j then
        normalizeVec (V j - θ j • ∑ q : Fin n with q ≠ j, M j q • V q)
      else
        V l := by
  by_cases hlj : l = j
  · subst hlj
    rw [gsCoordStep_apply_self, ite_eq_left_iff.mpr fun h ↦ False.elim (h rfl)]
  · rw [gsCoordStep_apply_ne M θ hlj, ite_eq_right_iff.mpr fun h ↦ False.elim (hlj h)]

/-- Uniform lower bound on the normalization denominator $\|v_j - \theta_j \sum_{l \neq j}
M_{j,l} v_l\| \ge 1 - \theta_j \sum_{l \neq j} |M_{j,l}|$ on unit-norm configurations. -/
theorem gsCoordDenom_ge {p n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} {θ : Fin n → ℝ}
    {V : Fin n → EuclideanSpace ℝ (Fin p)} (hV : ∀ l : Fin n, ‖V l‖ = 1)
    {j : Fin n} (hθ_pos : 0 < θ j) :
    1 - θ j * (∑ l : Fin n with l ≠ j, |M j l|) ≤
      ‖V j - θ j • ∑ l : Fin n with l ≠ j, M j l • V l‖ := by
  have htri : ‖V j‖ - ‖θ j • ∑ l : Fin n with l ≠ j, M j l • V l‖ ≤
      ‖V j - θ j • ∑ l : Fin n with l ≠ j, M j l • V l‖ :=
    norm_sub_norm_le _ _
  have hsmul : ‖θ j • ∑ l : Fin n with l ≠ j, M j l • V l‖ ≤
      θ j * ∑ l : Fin n with l ≠ j, |M j l| := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hθ_pos]
    refine mul_le_mul_of_nonneg_left ?_ hθ_pos.le
    calc ‖∑ l : Fin n with l ≠ j, M j l • V l‖
        ≤ ∑ l : Fin n with l ≠ j, ‖M j l • V l‖ := norm_sum_le _ _
      _ = ∑ l : Fin n with l ≠ j, |M j l| := by
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [norm_smul, Real.norm_eq_abs, hV l, mul_one]
  rw [hV j] at htri
  linarith

/-- Strict positivity of the Gauss–Seidel normalization denominator on unit-norm
configurations. -/
theorem gsCoordDenom_pos {p n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} {θ : Fin n → ℝ}
    {V : Fin n → EuclideanSpace ℝ (Fin p)} (hV : ∀ l : Fin n, ‖V l‖ = 1)
    {j : Fin n} (hθ : 0 < θ j ∧ θ j * (∑ l : Fin n with l ≠ j, |M j l|) < 1) :
    0 < ‖V j - θ j • ∑ l : Fin n with l ≠ j, M j l • V l‖ := by
  have hge := gsCoordDenom_ge (M := M) hV hθ.1
  linarith [hθ.2]

theorem norm_gsCoordStep_eq_one {p n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} {θ : Fin n → ℝ}
    {V : Fin n → EuclideanSpace ℝ (Fin p)} (hV : ∀ l : Fin n, ‖V l‖ = 1)
    {j : Fin n} (hθ : 0 < θ j ∧ θ j * (∑ l : Fin n with l ≠ j, |M j l|) < 1) (l : Fin n) :
    ‖gsCoordStep M θ j V l‖ = 1 := by
  by_cases hlj : l = j
  · subst hlj
    rw [gsCoordStep_apply_self, normalizeVec_def, norm_smul, norm_inv, norm_norm]
    exact inv_mul_cancel₀ (gsCoordDenom_pos hV hθ).ne'
  · rw [gsCoordStep_apply_ne M θ hlj, hV l]

/-- Compact Gauss–Seidel vector sweep $V \mapsto \psi_{n-1}(\cdots \psi_0(V)\cdots)$. -/
noncomputable def hSMVec {p n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (θ : Fin n → ℝ)
    (V : Fin n → EuclideanSpace ℝ (Fin p)) : Fin n → EuclideanSpace ℝ (Fin p) :=
  (List.finRange n).foldl (fun acc j ↦ gsCoordStep M θ j acc) V

theorem hSMVec_def {p n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (θ : Fin n → ℝ)
    (V : Fin n → EuclideanSpace ℝ (Fin p)) :
    hSMVec M θ V = (List.finRange n).foldl (fun acc j ↦ gsCoordStep M θ j acc) V := by
  rfl

private noncomputable def gsPrefix {p n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (θ : Fin n → ℝ)
    (V : Fin n → EuclideanSpace ℝ (Fin p)) : (k : ℕ) → k ≤ n → Fin n → EuclideanSpace ℝ (Fin p)
  | 0, _ => V
  | k + 1, hk => gsCoordStep M θ ⟨k, hk⟩ (gsPrefix M θ V k (Nat.le_of_succ_le hk))

private lemma foldl_finRange_take_eq_gsPrefix {p n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (θ : Fin n → ℝ) (V : Fin n → EuclideanSpace ℝ (Fin p)) :
    ∀ (k : ℕ) (hk : k ≤ n),
      ((List.finRange n).take k).foldl (fun acc j ↦ gsCoordStep M θ j acc) V =
        gsPrefix M θ V k hk
  | 0, _ => rfl
  | k + 1, hk => by
    have hlt : k < (List.finRange n).length := by simpa using hk
    rw [List.take_succ_eq_append_getElem hlt, List.foldl_append, List.foldl_cons, List.foldl_nil,
      List.getElem_finRange]
    exact congrArg (gsCoordStep M θ ⟨k, hk⟩)
      (foldl_finRange_take_eq_gsPrefix M θ V k (Nat.le_of_succ_le hk))

private lemma hSMVec_eq_gsPrefix {p n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (θ : Fin n → ℝ)
    (V : Fin n → EuclideanSpace ℝ (Fin p)) :
    hSMVec M θ V = gsPrefix M θ V n le_rfl := by
  rw [hSMVec_def, ← foldl_finRange_take_eq_gsPrefix M θ V n le_rfl,
    List.take_of_length_le (by simp)]

private lemma gsPrefix_apply_of_le {p n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (θ : Fin n → ℝ)
    (V : Fin n → EuclideanSpace ℝ (Fin p)) :
    ∀ (k : ℕ) (hk : k ≤ n) (l : Fin n), k ≤ l.val → gsPrefix M θ V k hk l = V l
  | 0, _, _, _ => rfl
  | k + 1, hk, l, hkl => by
    have hne : l ≠ ⟨k, hk⟩ := fun h ↦ by
      have : l.val = k := congrArg Fin.val h
      omega
    rw [gsPrefix, gsCoordStep_apply_ne M θ hne]
    exact gsPrefix_apply_of_le M θ V k (Nat.le_of_succ_le hk) l (by omega)

private lemma gsPrefix_apply_of_lt {p n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (θ : Fin n → ℝ)
    (V : Fin n → EuclideanSpace ℝ (Fin p)) :
    ∀ (k : ℕ) (hk : k ≤ n) (l : Fin n), l.val < k →
      gsPrefix M θ V k hk l = gsPrefix M θ V (l.val + 1) l.isLt l
  | 0, _, l, h => by omega
  | k + 1, hk, l, h => by
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ h) with hEq | hLt
    · cases hEq
      rfl
    · have hne : l ≠ ⟨k, hk⟩ := fun heq ↦ by
        have : l.val = k := congrArg Fin.val heq
        omega
      rw [gsPrefix, gsCoordStep_apply_ne M θ hne]
      exact gsPrefix_apply_of_lt M θ V k (Nat.le_of_succ_le hk) l hLt

private lemma gsPrefix_apply_eq_hSMVec {p n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (θ : Fin n → ℝ)
    (V : Fin n → EuclideanSpace ℝ (Fin p)) (k : ℕ) (hk : k ≤ n) (l : Fin n) (hl : l.val < k) :
    gsPrefix M θ V k hk l = hSMVec M θ V l := by
  rw [hSMVec_eq_gsPrefix, gsPrefix_apply_of_lt M θ V k hk l hl,
    gsPrefix_apply_of_lt M θ V n le_rfl l l.isLt]

private lemma norm_gsPrefix_eq_one {p n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} {θ : Fin n → ℝ}
    (hθ : ∀ j : Fin n, 0 < θ j ∧ θ j * (∑ l : Fin n with l ≠ j, |M j l|) < 1)
    {V : Fin n → EuclideanSpace ℝ (Fin p)} (hV : ∀ l : Fin n, ‖V l‖ = 1) :
    ∀ (k : ℕ) (hk : k ≤ n) (l : Fin n), ‖gsPrefix M θ V k hk l‖ = 1
  | 0, _, l => hV l
  | k + 1, hk, l =>
    norm_gsCoordStep_eq_one (norm_gsPrefix_eq_one hθ hV k (Nat.le_of_succ_le hk)) (hθ ⟨k, hk⟩) l

theorem norm_hSMVec_eq_one {p n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} {θ : Fin n → ℝ}
    (hθ : ∀ j : Fin n, 0 < θ j ∧ θ j * (∑ l : Fin n with l ≠ j, |M j l|) < 1)
    {V : Fin n → EuclideanSpace ℝ (Fin p)} (hV : ∀ l : Fin n, ‖V l‖ = 1) (j : Fin n) :
    ‖hSMVec M θ V j‖ = 1 := by
  rw [hSMVec_eq_gsPrefix]
  exact norm_gsPrefix_eq_one hθ hV n le_rfl j

/-- Coordinate recurrence for `hSMVec` (`\eqref{distri_mapping}`): coordinate $j$ uses updated
coordinates $l < j$ and previous coordinates $l > j$. -/
theorem hSMVec_eq_normalizeVec {p n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (θ : Fin n → ℝ)
    (V : Fin n → EuclideanSpace ℝ (Fin p)) (j : Fin n) :
    hSMVec M θ V j =
      normalizeVec (V j -
        θ j • (∑ l : Fin n with l < j, M j l • hSMVec M θ V l +
          ∑ l : Fin n with j < l, M j l • V l)) := by
  conv_lhs =>
    rw [hSMVec_eq_gsPrefix, gsPrefix_apply_of_lt M θ V n le_rfl j j.isLt]
    rw [gsPrefix, show (⟨j.val, j.isLt⟩ : Fin n) = j from rfl, gsCoordStep_apply_self,
      gsPrefix_apply_of_le M θ V j.val (Nat.le_of_lt j.isLt) j le_rfl,
      sum_filter_ne_eq_sum_erase, sum_erase_eq_sum_lt_add_sum_gt]
  refine congrArg (fun z ↦ normalizeVec (V j - θ j • z)) (congrArg₂ (· + ·) ?_ ?_)
  · refine Finset.sum_congr rfl fun l hl ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
    rw [gsPrefix_apply_eq_hSMVec M θ V j.val (Nat.le_of_lt j.isLt) l hl]
  · refine Finset.sum_congr rfl fun l hl ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
    rw [gsPrefix_apply_of_le M θ V j.val (Nat.le_of_lt j.isLt) l (Nat.le_of_lt hl)]

/-- Compact Gauss–Seidel map $h_{\mathrm{SM}} : (S^{p-1})^n \to (S^{p-1})^n$ on `SphereConfig`. -/
noncomputable def hSM {p n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (θ : Fin n → ℝ)
    (hθ : ∀ j : Fin n, 0 < θ j ∧ θ j * (∑ l : Fin n with l ≠ j, |M j l|) < 1)
    (V : SphereConfig p n) : SphereConfig p n :=
  fun j ↦ ⟨hSMVec M θ (configVecs V) j, by
    rw [Metric.mem_sphere, dist_zero_right]
    exact norm_hSMVec_eq_one hθ
      (fun l ↦ by rw [configVecs_apply]; exact norm_coe_sphereVec (V l)) j⟩

@[simp]
theorem coe_hSM_apply {p n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (θ : Fin n → ℝ)
    (hθ : ∀ j : Fin n, 0 < θ j ∧ θ j * (∑ l : Fin n with l ≠ j, |M j l|) < 1)
    (V : SphereConfig p n) (j : Fin n) :
    (hSM M θ hθ V j : EuclideanSpace ℝ (Fin p)) = hSMVec M θ (configVecs V) j := by
  rfl

theorem configVecs_hSM {p n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (θ : Fin n → ℝ)
    (hθ : ∀ j : Fin n, 0 < θ j ∧ θ j * (∑ l : Fin n with l ≠ j, |M j l|) < 1)
    (V : SphereConfig p n) :
    configVecs (hSM M θ hθ V) = hSMVec M θ (configVecs V) := by
  funext j
  rw [configVecs_apply, coe_hSM_apply]

/-- Coordinatewise Gauss–Seidel formula for `hSM` (`\eqref{distri_mapping}`). -/
theorem coe_hSM_eq_normalizeVec {p n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (θ : Fin n → ℝ)
    (hθ : ∀ j : Fin n, 0 < θ j ∧ θ j * (∑ l : Fin n with l ≠ j, |M j l|) < 1)
    (V : SphereConfig p n) (j : Fin n) :
    (hSM M θ hθ V j : EuclideanSpace ℝ (Fin p)) =
      normalizeVec ((V j : EuclideanSpace ℝ (Fin p)) -
        θ j • (∑ l : Fin n with l < j, M j l • (hSM M θ hθ V l : EuclideanSpace ℝ (Fin p)) +
          ∑ l : Fin n with j < l, M j l • (V l : EuclideanSpace ℝ (Fin p)))) := by
  rw [coe_hSM_apply, hSMVec_eq_normalizeVec]
  simp only [configVecs_apply, coe_hSM_apply]

end CompactGaussSeidel

section SynchronousEquivalence

private def SyncStageInvariant {m n p : ℕ} (d : AgentDecomposition m n)
    (V0 Vnew : Fin n → EuclideanSpace ℝ (Fin p)) (i : Fin m) (j : ℕ)
    (Vloc : Fin m → Fin n → EuclideanSpace ℝ (Fin p)) : Prop :=
  ∀ k : Fin m, ∀ l ∈ d.J k,
    Vloc k l = if i < d.owner l ∨ (d.owner l = i ∧ l.val < j) then Vnew l else V0 l

private lemma dsaVarUpdate_preserves_invariant {m n p : ℕ} {d : AgentDecomposition m n}
    {θ : Fin n → ℝ} (htree : UniqueParentTree d) (hSR : SRIndice d) (htwo : TwoShare d)
    (hMbar_diag : ∀ i : Fin m, ∀ j : Fin n, d.Mbar i j j = 0)
    {V0 : Fin n → EuclideanSpace ℝ (Fin p)} {i : Fin m} {j : Fin n}
    {Vloc : Fin m → Fin n → EuclideanSpace ℝ (Fin p)}
    (hinv : SyncStageInvariant d V0 (hSMVec d.globalMatrix θ V0) i j.val Vloc) :
    SyncStageInvariant d V0 (hSMVec d.globalMatrix θ V0) i (j.val + 1)
      (dsaVarUpdate d θ i j Vloc) := by
  let Vnew := hSMVec d.globalMatrix θ V0
  by_cases hj : j ∈ d.R_par i
  · have hown_j : d.owner j = i := (d.mem_R_par_iff_owner i j).mp hj
    have hVloc_ij : Vloc i j = V0 j := by
      have h := hinv i j (d.R_par_subset_J i hj)
      rw [hown_j] at h
      simpa using h
    have hlocal :
        dsaLocalField d i (Vloc i) j =
          ∑ l : Fin n, d.Mbar i j l • (if l < j then Vnew l else V0 l) := by
      rw [dsaLocalField_def]
      have hval : ∀ l ∈ (d.J i).erase j,
          d.Mbar i j l • Vloc i l = d.Mbar i j l • (if l < j then Vnew l else V0 l) := by
        intro l hl
        obtain ⟨hlne, hli⟩ := Finset.mem_erase.mp hl
        rw [hinv i l hli]
        have hle : d.owner l ≤ i := d.owner_le hli
        rcases eq_or_lt_of_le hle with heq | hlt
        · have hiff : (i < d.owner l ∨ (d.owner l = i ∧ l.val < j.val)) ↔ l < j := by
            rw [heq]
            simp only [lt_self_iff_false, true_and, false_or]
            rfl
          simp only [hiff]
          rfl
        · have hS : l ∈ d.S_par i := by
            rw [d.mem_S_par_iff]
            refine ⟨hli, d.owner l, ?_, d.owner_mem_J l⟩
            rw [d.mem_parentSet_iff]
            exact ⟨hlt, ⟨l, Finset.mem_inter.mpr ⟨hli, d.owner_mem_J l⟩⟩⟩
          rw [srIndice_def] at hSR
          have hj_lt_l : j < l := (hSR i).2 j hj l hS
          have hcond1 : ¬ (i < d.owner l ∨ (d.owner l = i ∧ l.val < j.val)) := by omega
          have hcond2 : ¬ (l < j) := lt_asymm hj_lt_l
          rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hcond1 h),
            ite_eq_right_iff.mpr fun h ↦ False.elim (hcond2 h)]
      calc ∑ l ∈ (d.J i).erase j, d.Mbar i j l • Vloc i l
          = ∑ l ∈ (d.J i).erase j, d.Mbar i j l • (if l < j then Vnew l else V0 l) :=
            Finset.sum_congr rfl hval
        _ = ∑ l : Fin n, d.Mbar i j l • (if l < j then Vnew l else V0 l) := by
            refine Finset.sum_subset (Finset.subset_univ _) fun l _ hl ↦ ?_
            by_cases hlj : l = j
            · subst hlj; simp [hMbar_diag i l]
            · have hnot : l ∉ d.J i := fun h ↦ hl (Finset.mem_erase.mpr ⟨hlj, h⟩)
              rw [d.Mbar_support i j l (Or.inr hnot), zero_smul]
    have hchild : ∀ r ∈ d.ch i,
        dsaChildMsg d r (Vloc r) j =
          ∑ l : Fin n, d.Mbar r j l • (if l < j then Vnew l else V0 l) := by
      intro r hr
      rw [dsaChildMsg_def]
      have hval : ∀ l ∈ d.J r,
          d.Mbar r j l • Vloc r l = d.Mbar r j l • (if l < j then Vnew l else V0 l) := by
        intro l hlr
        rw [hinv r l hlr]
        by_cases hlR : l ∈ d.R_par r
        · have hown_l : d.owner l = r := (d.mem_R_par_iff_owner r l).mp hlR
          have hir : i < r := ((d.mem_ch_iff i r).mp hr).1
          rw [srIndice_def] at hSR
          have hlj : l < j := (hSR i).1 r hr l hlR j hj
          have hcond : i < d.owner l ∨ (d.owner l = i ∧ l.val < j.val) := Or.inl (hown_l ▸ hir)
          rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hcond),
            ite_eq_left_iff.mpr fun h ↦ False.elim (h hlj)]
        · have hlS : l ∈ d.S_par r := by
            have hu : l ∈ d.R_par r ∪ d.S_par r := (d.R_par_union_S_par r).symm ▸ hlr
            exact (Finset.mem_union.mp hu).resolve_left hlR
          have hli : l ∈ d.J i := by
            obtain ⟨_, k, hk_par, hlk⟩ := (d.mem_S_par_iff r l).mp hlS
            have hk_eq : k = i := by
              rw [htree.parentSet_eq_singleton hr] at hk_par
              exact Finset.mem_singleton.mp hk_par
            exact hk_eq ▸ hlk
          rw [twoShare_def] at htwo
          have hlRi : l ∈ d.R_par i := htwo i r hr (Finset.mem_inter.mpr ⟨hlr, hli⟩)
          have hown_l : d.owner l = i := (d.mem_R_par_iff_owner i l).mp hlRi
          have hiff : (i < d.owner l ∨ (d.owner l = i ∧ l.val < j.val)) ↔ l < j := by
            rw [hown_l]
            simp only [lt_self_iff_false, true_and, false_or]
            rfl
          simp only [hiff]
          rfl
      calc ∑ l ∈ d.J r, d.Mbar r j l • Vloc r l
          = ∑ l ∈ d.J r, d.Mbar r j l • (if l < j then Vnew l else V0 l) :=
            Finset.sum_congr rfl hval
        _ = ∑ l : Fin n, d.Mbar r j l • (if l < j then Vnew l else V0 l) := by
            refine Finset.sum_subset (Finset.subset_univ _) fun l _ hl ↦ ?_
            rw [d.Mbar_support r j l (Or.inr hl), zero_smul]
    have hg_eq :
        dsaLocalField d i (Vloc i) j + ∑ r ∈ d.ch i, dsaChildMsg d r (Vloc r) j =
          ∑ l : Fin n with l < j, d.globalMatrix j l • Vnew l +
            ∑ l : Fin n with j < l, d.globalMatrix j l • V0 l := by
      have hi_not_ch : i ∉ d.ch i := fun h ↦ lt_irrefl i ((d.mem_ch_iff i i).mp h).1
      calc dsaLocalField d i (Vloc i) j + ∑ r ∈ d.ch i, dsaChildMsg d r (Vloc r) j
          = (∑ l : Fin n, d.Mbar i j l • (if l < j then Vnew l else V0 l)) +
              ∑ r ∈ d.ch i, ∑ l : Fin n, d.Mbar r j l • (if l < j then Vnew l else V0 l) := by
            rw [hlocal, Finset.sum_congr rfl hchild]
        _ = ∑ s ∈ insert i (d.ch i),
              ∑ l : Fin n, d.Mbar s j l • (if l < j then Vnew l else V0 l) := by
            rw [Finset.sum_insert hi_not_ch]
        _ = ∑ l : Fin n,
              ∑ s ∈ insert i (d.ch i), d.Mbar s j l • (if l < j then Vnew l else V0 l) :=
            Finset.sum_comm
        _ = ∑ l : Fin n, d.globalMatrix j l • (if l < j then Vnew l else V0 l) := by
            refine Finset.sum_congr rfl fun l _ ↦ ?_
            rw [← Finset.sum_smul, sum_insert_ch_Mbar_eq_globalMatrix d hj l]
        _ = ∑ l ∈ Finset.univ.erase j, d.globalMatrix j l • (if l < j then Vnew l else V0 l) := by
            refine (Finset.sum_subset (Finset.subset_univ _) fun l _ hl ↦ ?_).symm
            have hlj : l = j := by
              by_contra hne
              exact hl (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ l⟩)
            subst hlj
            have hdiag : d.globalMatrix l l = 0 := by
              rw [d.globalMatrix_apply]
              exact Finset.sum_eq_zero fun s _ ↦ hMbar_diag s l
            rw [hdiag, zero_smul]
        _ = ∑ l : Fin n with l < j, d.globalMatrix j l • Vnew l +
              ∑ l : Fin n with j < l, d.globalMatrix j l • V0 l := by
            rw [sum_erase_eq_sum_lt_add_sum_gt]
            congr 1
            · refine Finset.sum_congr rfl fun l hl ↦ ?_
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
              rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hl)]
            · refine Finset.sum_congr rfl fun l hl ↦ ?_
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
              rw [ite_eq_right_iff.mpr fun h ↦ False.elim (lt_asymm h hl)]
    have hvNew :
        normalizeVec (Vloc i j -
          θ j • (dsaLocalField d i (Vloc i) j + ∑ r ∈ d.ch i, dsaChildMsg d r (Vloc r) j)) =
        Vnew j := by
      rw [hVloc_ij, hg_eq, ← hSMVec_eq_normalizeVec]
    intro k l hlk
    rw [dsaVarUpdate_def, ite_eq_left_iff.mpr fun h ↦ False.elim (h hj)]
    by_cases hlj : l = j
    · subst hlj
      have hcond_k : k = i ∨ (k ∈ d.ch i ∧ l ∈ d.J k) := by
        have hle : i ≤ k := hown_j ▸ d.owner_le hlk
        rcases eq_or_lt_of_le hle with rfl | hlt
        · exact Or.inl rfl
        · refine Or.inr ⟨?_, hlk⟩
          rw [d.mem_ch_iff]
          exact ⟨hlt, ⟨l, Finset.mem_inter.mpr ⟨hlk, d.R_par_subset_J i hj⟩⟩⟩
      rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h ⟨rfl, hcond_k⟩), hvNew]
      have hstage : i < d.owner l ∨ (d.owner l = i ∧ l.val < l.val + 1) :=
        Or.inr ⟨hown_j, Nat.lt_succ_self _⟩
      rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hstage)]
    · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hlj h.1), hinv k l hlk]
      have hiff : (i < d.owner l ∨ (d.owner l = i ∧ l.val < j.val)) ↔
          (i < d.owner l ∨ (d.owner l = i ∧ l.val < j.val + 1)) := by
        have hval_ne : l.val ≠ j.val := fun h ↦ hlj (Fin.ext h)
        constructor
        · rintro (h1 | ⟨h2, h3⟩)
          · exact Or.inl h1
          · exact Or.inr ⟨h2, Nat.lt_succ_of_lt h3⟩
        · rintro (h1 | ⟨h2, h3⟩)
          · exact Or.inl h1
          · exact Or.inr ⟨h2, by omega⟩
      simp only [hiff]
  · have hown_ne : d.owner j ≠ i := fun h ↦ hj ((d.mem_R_par_iff_owner i j).mpr h)
    intro k l hlk
    rw [dsaVarUpdate_def, ite_eq_right_iff.mpr fun h ↦ False.elim (hj h), hinv k l hlk]
    have hiff : (i < d.owner l ∨ (d.owner l = i ∧ l.val < j.val)) ↔
        (i < d.owner l ∨ (d.owner l = i ∧ l.val < j.val + 1)) := by
      constructor
      · rintro (h1 | ⟨h2, h3⟩)
        · exact Or.inl h1
        · exact Or.inr ⟨h2, Nat.lt_succ_of_lt h3⟩
      · rintro (h1 | ⟨h2, h3⟩)
        · exact Or.inl h1
        · refine Or.inr ⟨h2, ?_⟩
          have hne : l.val ≠ j.val := fun h ↦ hown_ne (by rw [← Fin.ext h, h2])
          omega
    simp only [hiff]

private lemma dsaAgentSweep_take_invariant {m n p : ℕ} {d : AgentDecomposition m n}
    {θ : Fin n → ℝ} (htree : UniqueParentTree d) (hSR : SRIndice d) (htwo : TwoShare d)
    (hMbar_diag : ∀ i : Fin m, ∀ j : Fin n, d.Mbar i j j = 0)
    {V0 : Fin n → EuclideanSpace ℝ (Fin p)} {i : Fin m}
    {Vloc : Fin m → Fin n → EuclideanSpace ℝ (Fin p)}
    (hinv : SyncStageInvariant d V0 (hSMVec d.globalMatrix θ V0) i 0 Vloc) :
    ∀ (k : ℕ), k ≤ n →
      SyncStageInvariant d V0 (hSMVec d.globalMatrix θ V0) i k
        (((List.finRange n).take k).foldl (fun acc j ↦ dsaVarUpdate d θ i j acc) Vloc)
  | 0, _ => hinv
  | k + 1, hk => by
    have hlt : k < (List.finRange n).length := by simpa using hk
    rw [List.take_succ_eq_append_getElem hlt, List.foldl_append, List.foldl_cons, List.foldl_nil,
      List.getElem_finRange]
    exact dsaVarUpdate_preserves_invariant htree hSR htwo hMbar_diag
      (dsaAgentSweep_take_invariant htree hSR htwo hMbar_diag hinv k (Nat.le_of_succ_le hk))

private lemma dsaStep_drop_invariant {m n p : ℕ} {d : AgentDecomposition m n}
    {θ : Fin n → ℝ} (htree : UniqueParentTree d) (hSR : SRIndice d) (htwo : TwoShare d)
    (hMbar_diag : ∀ i : Fin m, ∀ j : Fin n, d.Mbar i j j = 0)
    {V0 : Fin n → EuclideanSpace ℝ (Fin p)} {Vloc : Fin m → Fin n → EuclideanSpace ℝ (Fin p)}
    (hagree : ∀ k : Fin m, ∀ l ∈ d.J k, Vloc k l = V0 l) :
    ∀ (r : ℕ) (_hr : r ≤ m),
      ∀ k : Fin m, ∀ l ∈ d.J k,
        (((List.finRange m).drop (m - r)).foldr
            (fun i acc ↦ dsaAgentSweep d θ i acc) Vloc) k l =
          if m - r ≤ (d.owner l).val then hSMVec d.globalMatrix θ V0 l else V0 l
  | 0, _ => by
    intro k l hlk
    rw [Nat.sub_zero, List.drop_of_length_le (by simp), List.foldr_nil]
    have hlt : ¬ m ≤ (d.owner l).val := Nat.not_le.mpr (d.owner l).isLt
    rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hlt h)]
    exact hagree k l hlk
  | r + 1, hr => by
    have hc_lt : m - (r + 1) < m := by omega
    have hc_succ : m - (r + 1) + 1 = m - r := by omega
    let i : Fin m := ⟨m - (r + 1), hc_lt⟩
    have hdrop : (List.finRange m).drop (m - (r + 1)) =
        i :: (List.finRange m).drop (m - r) := by
      have hlen : m - (r + 1) < (List.finRange m).length := by simpa using hc_lt
      rw [List.drop_eq_getElem_cons hlen, hc_succ]
      congr 1
      exact Fin.ext (by simp [i])
    have hprev := dsaStep_drop_invariant (θ := θ) htree hSR htwo hMbar_diag hagree r
      (Nat.le_of_succ_le hr)
    have hinv0 : SyncStageInvariant d V0 (hSMVec d.globalMatrix θ V0) i 0
        (((List.finRange m).drop (m - r)).foldr (fun i acc ↦ dsaAgentSweep d θ i acc) Vloc) := by
      intro k l hlk
      rw [hprev k l hlk]
      have hiff : (m - r ≤ (d.owner l).val) ↔ (i < d.owner l ∨ (d.owner l = i ∧ l.val < 0)) := by
        simp only [Nat.not_lt_zero, and_false, or_false, Fin.lt_def, i]
        omega
      simp only [hiff]
    have hinvN := dsaAgentSweep_take_invariant htree hSR htwo hMbar_diag hinv0 n le_rfl
    rw [List.take_of_length_le (by simp), ← dsaAgentSweep_def] at hinvN
    intro k l hlk
    rw [hdrop, List.foldr_cons, hinvN k l hlk]
    have hiff : (i < d.owner l ∨ (d.owner l = i ∧ l.val < n)) ↔
        m - (r + 1) ≤ (d.owner l).val := by
      simp only [l.isLt, and_true, Fin.lt_def, Fin.ext_iff, i]
      omega
    simp only [hiff]

/-- **Equivalence of DSA and compact Gauss–Seidel map (`Lemma \ref{cmp_lem}`)**:
under `UniqueParentTree`, `SRIndice`, `TwoShare`, zero local diagonals, and `ValidSyncStepSize`,
one step of `dsaStep` produces a `DistributedFeasible` configuration agreeing with `hSM` on every
agent's local index set `J i`. -/
theorem cmp_lem {m n p : ℕ} {d : AgentDecomposition m n} {θ : Fin n → ℝ}
    (htree : UniqueParentTree d) (hSR : SRIndice d) (htwo : TwoShare d)
    (hMbar_diag : ∀ i : Fin m, ∀ j : Fin n, d.Mbar i j j = 0)
    (hθ : ValidSyncStepSize d θ)
    {Vloc : Fin m → Fin n → EuclideanSpace ℝ (Fin p)} {V : SphereConfig p n}
    (hagree : ∀ i : Fin m, ∀ j ∈ d.J i, Vloc i j = (V j : EuclideanSpace ℝ (Fin p))) :
    DistributedFeasible d (dsaStep d θ Vloc) ∧
      ∀ i : Fin m, ∀ j ∈ d.J i,
        dsaStep d θ Vloc i j =
          (hSM d.globalMatrix θ (validSyncStepSize_globalRow_lt_one' hθ) V j :
            EuclideanSpace ℝ (Fin p)) := by
  have hagree0 : ∀ k : Fin m, ∀ l ∈ d.J k, Vloc k l = configVecs V l := fun k l hl ↦ by
    rw [configVecs_apply]
    exact hagree k l hl
  have hdrop := dsaStep_drop_invariant htree hSR htwo hMbar_diag
    (V0 := configVecs V) (θ := θ) hagree0 m le_rfl
  have hagree' : ∀ i : Fin m, ∀ j ∈ d.J i,
      dsaStep d θ Vloc i j =
        (hSM d.globalMatrix θ (validSyncStepSize_globalRow_lt_one' hθ) V j :
          EuclideanSpace ℝ (Fin p)) := by
    intro i j hj
    have h := hdrop i j hj
    simp only [Nat.sub_self, List.drop_zero, Nat.zero_le, ↓reduceIte] at h
    rw [dsaStep_def, h, coe_hSM_apply]
  refine ⟨?_, hagree'⟩
  rw [distributedFeasible_def]
  refine ⟨fun i j hj ↦ ?_, fun i k j hj ↦ ?_⟩
  · rw [hagree' i j hj]
    exact norm_coe_sphereVec _
  · obtain ⟨hji, hjk⟩ := Finset.mem_inter.mp hj
    rw [hagree' i j hji, hagree' k j hjk]

/-- Multi-step equivalence of `dsaStep` and `hSM` by induction on the iteration count `t`. -/
theorem cmp_lem_iterate {m n p : ℕ} {d : AgentDecomposition m n} {θ : Fin n → ℝ}
    (htree : UniqueParentTree d) (hSR : SRIndice d) (htwo : TwoShare d)
    (hMbar_diag : ∀ i : Fin m, ∀ j : Fin n, d.Mbar i j j = 0)
    (hθ : ValidSyncStepSize d θ)
    {Vloc : Fin m → Fin n → EuclideanSpace ℝ (Fin p)} {V : SphereConfig p n}
    (hagree : ∀ i : Fin m, ∀ j ∈ d.J i, Vloc i j = (V j : EuclideanSpace ℝ (Fin p)))
    (t : ℕ) :
    DistributedFeasible d ((dsaStep d θ)^[t] Vloc) ∧
      ∀ i : Fin m, ∀ j ∈ d.J i,
        ((dsaStep d θ)^[t] Vloc) i j =
          (((hSM d.globalMatrix θ (validSyncStepSize_globalRow_lt_one' hθ))^[t] V) j :
            EuclideanSpace ℝ (Fin p)) := by
  induction t with
  | zero =>
    dsimp only [Function.iterate_zero, id_eq]
    refine ⟨?_, hagree⟩
    rw [distributedFeasible_def]
    refine ⟨fun i j hj ↦ ?_, fun i k j hj ↦ ?_⟩
    · rw [hagree i j hj]
      exact norm_coe_sphereVec _
    · obtain ⟨hji, hjk⟩ := Finset.mem_inter.mp hj
      rw [hagree i j hji, hagree k j hjk]
  | succ t ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact cmp_lem htree hSR htwo hMbar_diag hθ ih.2

/-- **Objective equivalence along DSA iterates (`Lemma \ref{ques_equal}`)**:
at every iteration $t$, the sum of local agent objectives equals the global Burer–Monteiro
objective evaluated at the corresponding `hSM` iterate. -/
theorem ques_equal {m n p : ℕ} {d : AgentDecomposition m n} {θ : Fin n → ℝ}
    (htree : UniqueParentTree d) (hSR : SRIndice d) (htwo : TwoShare d)
    (hMbar_diag : ∀ i : Fin m, ∀ j : Fin n, d.Mbar i j j = 0)
    (hθ : ValidSyncStepSize d θ)
    {Vloc : Fin m → Fin n → EuclideanSpace ℝ (Fin p)} {V : SphereConfig p n}
    (hagree : ∀ i : Fin m, ∀ j ∈ d.J i, Vloc i j = (V j : EuclideanSpace ℝ (Fin p)))
    (t : ℕ) :
    ∑ i : Fin m, localObjective d i (((dsaStep d θ)^[t] Vloc) i) =
      bmObjective d.globalMatrix
        (configVecs ((hSM d.globalMatrix θ (validSyncStepSize_globalRow_lt_one' hθ))^[t] V)) :=
  sum_localObjective_eq_bmObjective d (cmp_lem_iterate htree hSR htwo hMbar_diag hθ hagree t).2

end SynchronousEquivalence

section ObjectiveDecrease

private lemma bmObjective_sub_update {p n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM_symm : M.IsSymm) (hM_diag : ∀ j : Fin n, M j j = 0)
    (W : Fin n → EuclideanSpace ℝ (Fin p)) (j : Fin n) (w : EuclideanSpace ℝ (Fin p)) :
    bmObjective M W - bmObjective M (Function.update W j w) =
      2 * ⟪∑ l : Fin n with l ≠ j, M j l • W l, W j - w⟫_ℝ := by
  let W' := Function.update W j w
  have hdiff : ∀ a b : Fin n,
      M a b * ⟪W a, W b⟫_ℝ - M a b * ⟪W' a, W' b⟫_ℝ =
        if a = j ∧ b ≠ j then M j b * ⟪W b, W j - w⟫_ℝ
        else if a ≠ j ∧ b = j then M j a * ⟪W a, W j - w⟫_ℝ
        else 0 := by
    intro a b
    by_cases ha : a = j <;> by_cases hb : b = j
    · rw [ha, hb, hM_diag j]
      simp
    · rw [ha, ite_eq_left_iff.mpr fun h ↦ False.elim (h ⟨rfl, hb⟩)]
      simp only [W', Function.update_self, Function.update_of_ne hb]
      rw [← mul_sub, ← inner_sub_left, real_inner_comm]
    · rw [hb, ite_eq_right_iff.mpr fun h ↦ False.elim (ha h.1),
        ite_eq_left_iff.mpr fun h ↦ False.elim (h ⟨ha, rfl⟩)]
      simp only [W', Function.update_self, Function.update_of_ne ha]
      rw [hM_symm.apply j a, ← mul_sub, ← inner_sub_right]
    · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (ha h.1),
        ite_eq_right_iff.mpr fun h ↦ False.elim (hb h.2)]
      simp only [W', Function.update_of_ne ha, Function.update_of_ne hb, sub_self]
  rw [bmObjective_def, bmObjective_def, ← Finset.sum_sub_distrib]
  have hsum : (∑ a : Fin n, ((∑ b : Fin n, M a b * ⟪W a, W b⟫_ℝ) -
      ∑ b : Fin n, M a b * ⟪W' a, W' b⟫_ℝ)) =
      ∑ a : Fin n, ∑ b : Fin n,
        (if a = j ∧ b ≠ j then M j b * ⟪W b, W j - w⟫_ℝ
         else if a ≠ j ∧ b = j then M j a * ⟪W a, W j - w⟫_ℝ
         else 0) := by
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun b _ ↦ hdiff a b
  rw [hsum]
  have hsplit : (∑ a : Fin n, ∑ b : Fin n,
      (if a = j ∧ b ≠ j then M j b * ⟪W b, W j - w⟫_ℝ
       else if a ≠ j ∧ b = j then M j a * ⟪W a, W j - w⟫_ℝ
       else 0)) =
      (∑ b : Fin n with b ≠ j, M j b * ⟪W b, W j - w⟫_ℝ) +
        ∑ a : Fin n with a ≠ j, M j a * ⟪W a, W j - w⟫_ℝ := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    congr 1
    · rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      by_cases hb : b = j <;> simp [hb]
    · rw [sum_filter_ne_eq_sum_erase]
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      have haj : a ≠ j := (Finset.mem_erase.mp ha).1
      rw [Finset.sum_eq_single j]
      · simp [haj]
      · intro b _ hbj; simp [haj, hbj]
      · intro hj; exact False.elim (hj (Finset.mem_univ j))
  rw [hsplit, ← two_mul, sum_inner]
  congr 1
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [real_inner_smul_left]

private lemma gsCoordStep_bmObjective_sub {p n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM_symm : M.IsSymm) (hM_diag : ∀ j : Fin n, M j j = 0) {θ : Fin n → ℝ}
    {W : Fin n → EuclideanSpace ℝ (Fin p)} (hW : ∀ l : Fin n, ‖W l‖ = 1)
    {j : Fin n} (hθ : 0 < θ j ∧ θ j * (∑ l : Fin n with l ≠ j, |M j l|) < 1) :
    bmObjective M W - bmObjective M (gsCoordStep M θ j W) =
      ((1 + ‖W j - θ j • ∑ l : Fin n with l ≠ j, M j l • W l‖) / θ j) *
        ‖W j - gsCoordStep M θ j W j‖ ^ 2 := by
  let g := ∑ l : Fin n with l ≠ j, M j l • W l
  let u := W j - θ j • g
  let y := ‖u‖
  let w := normalizeVec u
  have hy_pos : 0 < y := gsCoordDenom_pos hW hθ
  have hθ_ne : θ j ≠ 0 := hθ.1.ne'
  have hw_norm : ‖w‖ = 1 := by
    rw [show w = normalizeVec u from rfl, normalizeVec_def, norm_smul, norm_inv, norm_norm]
    exact inv_mul_cancel₀ hy_pos.ne'
  have hu_eq : u = y • w := by
    rw [show w = normalizeVec u from rfl, normalizeVec_def, smul_smul,
      mul_inv_cancel₀ hy_pos.ne', one_smul]
  have hg_eq : g = (θ j)⁻¹ • (W j - y • w) := by
    have h1 : θ j • g = W j - y • w := by
      rw [← hu_eq]
      simp [u]
    calc g = (θ j)⁻¹ • (θ j • g) := by rw [smul_smul, inv_mul_cancel₀ hθ_ne, one_smul]
      _ = (θ j)⁻¹ • (W j - y • w) := by rw [h1]
  have hWj_inner : ⟪W j, W j⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, hW j, one_pow]
  have hw_inner : ⟪w, w⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, hw_norm, one_pow]
  have hnorm_sq : ‖W j - w‖ ^ 2 = 2 * (1 - ⟪W j, w⟫_ℝ) := by
    rw [norm_sub_sq_real, hW j, hw_norm]
    ring
  rw [gsCoordStep_def]
  change bmObjective M W - bmObjective M (Function.update W j w) =
    ((1 + y) / θ j) * ‖W j - Function.update W j w j‖ ^ 2
  rw [Function.update_self, bmObjective_sub_update hM_symm hM_diag W j w]
  change 2 * ⟪g, W j - w⟫_ℝ = ((1 + y) / θ j) * ‖W j - w‖ ^ 2
  have hcomm : ⟪w, W j⟫_ℝ = ⟪W j, w⟫_ℝ := real_inner_comm (W j) w
  rw [hg_eq, real_inner_smul_left, inner_sub_left, inner_sub_right, inner_sub_right,
    real_inner_smul_left, real_inner_smul_left, hWj_inner, hw_inner, hcomm, hnorm_sq]
  field_simp [hθ_ne]
  ring

private lemma gsPrefix_bmObjective_sub {p n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM_symm : M.IsSymm) (hM_diag : ∀ j : Fin n, M j j = 0) {θ : Fin n → ℝ}
    (hθ : ∀ j : Fin n, 0 < θ j ∧ θ j * (∑ l : Fin n with l ≠ j, |M j l|) < 1)
    {V : Fin n → EuclideanSpace ℝ (Fin p)} (hV : ∀ l : Fin n, ‖V l‖ = 1) :
    ∀ (k : ℕ) (hk : k ≤ n),
      bmObjective M V - bmObjective M (gsPrefix M θ V k hk) =
        ∑ j : Fin n with j.val < k,
          ((1 + ‖V j - θ j • (∑ l : Fin n with l < j, M j l • hSMVec M θ V l +
            ∑ l : Fin n with j < l, M j l • V l)‖) / θ j) *
          ‖V j - hSMVec M θ V j‖ ^ 2
  | 0, _ => by
    simp [gsPrefix]
  | k + 1, hk => by
    let jk : Fin n := ⟨k, hk⟩
    have hprev := gsPrefix_bmObjective_sub hM_symm hM_diag hθ hV k (Nat.le_of_succ_le hk)
    have hstep := gsCoordStep_bmObjective_sub hM_symm hM_diag
      (norm_gsPrefix_eq_one hθ hV k (Nat.le_of_succ_le hk)) (hθ jk)
    have hWk_self : gsPrefix M θ V k (Nat.le_of_succ_le hk) jk = V jk :=
      gsPrefix_apply_of_le M θ V k (Nat.le_of_succ_le hk) jk le_rfl
    have hWk_next : gsCoordStep M θ jk (gsPrefix M θ V k (Nat.le_of_succ_le hk)) jk =
        hSMVec M θ V jk := by
      have h1 : gsPrefix M θ V (k + 1) hk jk = hSMVec M θ V jk :=
        gsPrefix_apply_eq_hSMVec M θ V (k + 1) hk jk (Nat.lt_succ_self k)
      simpa only [gsPrefix] using h1
    have hWk_sum :
        (∑ l : Fin n with l ≠ jk, M jk l • gsPrefix M θ V k (Nat.le_of_succ_le hk) l) =
          ∑ l : Fin n with l < jk, M jk l • hSMVec M θ V l +
            ∑ l : Fin n with jk < l, M jk l • V l := by
      rw [sum_filter_ne_eq_sum_erase, sum_erase_eq_sum_lt_add_sum_gt]
      congr 1
      · refine Finset.sum_congr rfl fun l hl ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
        rw [gsPrefix_apply_eq_hSMVec M θ V k (Nat.le_of_succ_le hk) l hl]
      · refine Finset.sum_congr rfl fun l hl ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
        rw [gsPrefix_apply_of_le M θ V k (Nat.le_of_succ_le hk) l (Nat.le_of_lt hl)]
    have hfinset : Finset.univ.filter (fun j : Fin n ↦ j.val < k + 1) =
        insert jk (Finset.univ.filter (fun j : Fin n ↦ j.val < k)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, jk]
      omega
    have hnot_mem : jk ∉ Finset.univ.filter (fun j : Fin n ↦ j.val < k) := by
      simp [jk]
    calc bmObjective M V - bmObjective M (gsPrefix M θ V (k + 1) hk)
        = (bmObjective M V - bmObjective M (gsPrefix M θ V k (Nat.le_of_succ_le hk))) +
            (bmObjective M (gsPrefix M θ V k (Nat.le_of_succ_le hk)) -
              bmObjective M (gsCoordStep M θ jk (gsPrefix M θ V k (Nat.le_of_succ_le hk)))) := by
          rw [gsPrefix]; ring
      _ = (∑ j : Fin n with j.val < k,
            ((1 + ‖V j - θ j • (∑ l : Fin n with l < j, M j l • hSMVec M θ V l +
              ∑ l : Fin n with j < l, M j l • V l)‖) / θ j) * ‖V j - hSMVec M θ V j‖ ^ 2) +
            ((1 + ‖V jk - θ jk • (∑ l : Fin n with l < jk, M jk l • hSMVec M θ V l +
              ∑ l : Fin n with jk < l, M jk l • V l)‖) / θ jk) *
              ‖V jk - hSMVec M θ V jk‖ ^ 2 := by
          rw [hprev, hstep, hWk_self, hWk_next, hWk_sum]
      _ = ∑ j : Fin n with j.val < k + 1,
            ((1 + ‖V j - θ j • (∑ l : Fin n with l < j, M j l • hSMVec M θ V l +
              ∑ l : Fin n with j < l, M j l • V l)‖) / θ j) * ‖V j - hSMVec M θ V j‖ ^ 2 := by
          rw [hfinset, Finset.sum_insert hnot_mem, add_comm]

/-- **Exact one-step objective decrease (`Lemma \ref{f_decrease}`, `\eqref{f_f}`)**:
for symmetric $M$ with zero diagonal and valid step size $\theta$, one iteration of `hSM`
decreases `bmObjective M` by the exact weighted squared-displacement sum. -/
theorem f_decrease {p n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM_symm : M.IsSymm) (hM_diag : ∀ j : Fin n, M j j = 0) {θ : Fin n → ℝ}
    (hθ : ∀ j : Fin n, 0 < θ j ∧ θ j * (∑ l : Fin n with l ≠ j, |M j l|) < 1)
    (V : SphereConfig p n) :
    bmObjective M (configVecs V) - bmObjective M (configVecs (hSM M θ hθ V)) =
      ∑ j : Fin n,
        ((1 + ‖(V j : EuclideanSpace ℝ (Fin p)) -
          θ j • (∑ l : Fin n with l < j,
            M j l • (hSM M θ hθ V l : EuclideanSpace ℝ (Fin p)) +
            ∑ l : Fin n with j < l,
            M j l • (V l : EuclideanSpace ℝ (Fin p)))‖) / θ j) *
        ‖(V j : EuclideanSpace ℝ (Fin p)) -
          (hSM M θ hθ V j : EuclideanSpace ℝ (Fin p))‖ ^ 2 := by
  have h := gsPrefix_bmObjective_sub hM_symm hM_diag hθ
    (V := configVecs V) (fun l ↦ by rw [configVecs_apply]; exact norm_coe_sphereVec (V l)) n
    le_rfl
  rw [← hSMVec_eq_gsPrefix] at h
  have hall : Finset.univ.filter (fun j : Fin n ↦ j.val < n) = Finset.univ := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact j.isLt
  rw [hall] at h
  simpa [configVecs_hSM, coe_hSM_apply, configVecs_apply] using h

/-- Monotonic non-increase of `bmObjective M` under `hSM`. -/
theorem bmObjective_hSM_le {p n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM_symm : M.IsSymm) (hM_diag : ∀ j : Fin n, M j j = 0) {θ : Fin n → ℝ}
    (hθ : ∀ j : Fin n, 0 < θ j ∧ θ j * (∑ l : Fin n with l ≠ j, |M j l|) < 1)
    (V : SphereConfig p n) :
    bmObjective M (configVecs (hSM M θ hθ V)) ≤ bmObjective M (configVecs V) := by
  have hsub := f_decrease hM_symm hM_diag hθ V
  have hnonneg :
      0 ≤ bmObjective M (configVecs V) - bmObjective M (configVecs (hSM M θ hθ V)) := by
    rw [hsub]
    refine Finset.sum_nonneg fun j _ ↦ mul_nonneg ?_ (sq_nonneg _)
    exact div_nonneg (by linarith [norm_nonneg ((V j : EuclideanSpace ℝ (Fin p)) -
      θ j • (∑ l : Fin n with l < j, M j l • (hSM M θ hθ V l : EuclideanSpace ℝ (Fin p)) +
        ∑ l : Fin n with j < l, M j l • (V l : EuclideanSpace ℝ (Fin p))))]) (hθ j).1.le
  linarith

/-- One-step objective equality holds if and only if $V$ is a fixed point of `hSM`. -/
theorem bmObjective_hSM_eq_iff {p n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM_symm : M.IsSymm) (hM_diag : ∀ j : Fin n, M j j = 0) {θ : Fin n → ℝ}
    (hθ : ∀ j : Fin n, 0 < θ j ∧ θ j * (∑ l : Fin n with l ≠ j, |M j l|) < 1)
    (V : SphereConfig p n) :
    bmObjective M (configVecs (hSM M θ hθ V)) = bmObjective M (configVecs V) ↔
      hSM M θ hθ V = V := by
  constructor
  · intro heq
    have hsum_zero := f_decrease hM_symm hM_diag hθ V
    rw [heq, sub_self] at hsum_zero
    have hterm_nn : ∀ j ∈ (Finset.univ : Finset (Fin n)),
        0 ≤ ((1 + ‖(V j : EuclideanSpace ℝ (Fin p)) -
          θ j • (∑ l : Fin n with l < j,
            M j l • (hSM M θ hθ V l : EuclideanSpace ℝ (Fin p)) +
            ∑ l : Fin n with j < l,
            M j l • (V l : EuclideanSpace ℝ (Fin p)))‖) / θ j) *
          ‖(V j : EuclideanSpace ℝ (Fin p)) -
            (hSM M θ hθ V j : EuclideanSpace ℝ (Fin p))‖ ^ 2 := fun j _ ↦
      mul_nonneg (div_nonneg (by positivity) (hθ j).1.le) (sq_nonneg _)
    have hall_zero := (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp hsum_zero.symm
    funext j
    apply Subtype.ext
    have hj := hall_zero j (Finset.mem_univ j)
    have hcoeff_pos : 0 < (1 + ‖(V j : EuclideanSpace ℝ (Fin p)) -
        θ j • (∑ l : Fin n with l < j,
          M j l • (hSM M θ hθ V l : EuclideanSpace ℝ (Fin p)) +
          ∑ l : Fin n with j < l,
          M j l • (V l : EuclideanSpace ℝ (Fin p)))‖) / θ j :=
      div_pos (by linarith [norm_nonneg ((V j : EuclideanSpace ℝ (Fin p)) -
        θ j • (∑ l : Fin n with l < j,
          M j l • (hSM M θ hθ V l : EuclideanSpace ℝ (Fin p)) +
          ∑ l : Fin n with j < l,
          M j l • (V l : EuclideanSpace ℝ (Fin p))))]) (hθ j).1
    have hsq_zero : ‖(V j : EuclideanSpace ℝ (Fin p)) -
        (hSM M θ hθ V j : EuclideanSpace ℝ (Fin p))‖ ^ 2 = 0 :=
      (mul_eq_zero.mp hj).resolve_left hcoeff_pos.ne'
    have hsub_zero : (V j : EuclideanSpace ℝ (Fin p)) -
        (hSM M θ hθ V j : EuclideanSpace ℝ (Fin p)) = 0 :=
      norm_eq_zero.mp (sq_eq_zero_iff.mp hsq_zero)
    exact (sub_eq_zero.mp hsub_zero).symm
  · intro hfix
    rw [hfix]

/-- Strict decrease of `bmObjective M` at every non-fixed point of `hSM`. -/
theorem bmObjective_hSM_lt_of_ne {p n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM_symm : M.IsSymm) (hM_diag : ∀ j : Fin n, M j j = 0) {θ : Fin n → ℝ}
    (hθ : ∀ j : Fin n, 0 < θ j ∧ θ j * (∑ l : Fin n with l ≠ j, |M j l|) < 1)
    {V : SphereConfig p n} (hne : hSM M θ hθ V ≠ V) :
    bmObjective M (configVecs (hSM M θ hθ V)) < bmObjective M (configVecs V) :=
  lt_of_le_of_ne (bmObjective_hSM_le hM_symm hM_diag hθ V)
    fun heq ↦ hne ((bmObjective_hSM_eq_iff hM_symm hM_diag hθ V).mp heq)

/-- Fixed points of `hSM` coincide with first-order critical points of `bmObjective M` on
`SphereConfig p n` whenever `M` has zero diagonal and `θ` satisfies the row-norm step-size
bound. -/
theorem isCriticalPoint_iff_hSM_eq_self {p n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM_diag : ∀ j : Fin n, M j j = 0) {θ : Fin n → ℝ}
    (hθ : ∀ j : Fin n, 0 < θ j ∧ θ j * (∑ l : Fin n with l ≠ j, |M j l|) < 1)
    (V : SphereConfig p n) :
    IsCriticalPoint M V ↔ hSM M θ hθ V = V := by
  have hgrad_ne : ∀ j : Fin n,
      gradVec M (configVecs V) j =
        ∑ l : Fin n with l ≠ j, M j l • (V l : EuclideanSpace ℝ (Fin p)) := fun j ↦ by
    rw [gradVec_apply, sum_filter_ne_eq_sum_erase]
    simp only [configVecs_apply]
    refine (Finset.sum_subset (Finset.subset_univ _) fun l _ hl ↦ ?_).symm
    have hlj : l = j := by
      by_contra hne
      exact hl (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ l⟩)
    subst hlj
    rw [hM_diag l, zero_smul]
  constructor
  · intro hcrit
    rw [isCriticalPoint_iff_smul] at hcrit
    have hcoord : ∀ k : ℕ, ∀ (j : Fin n), j.val < k →
        (hSM M θ hθ V j : EuclideanSpace ℝ (Fin p)) = (V j : EuclideanSpace ℝ (Fin p)) := by
      intro k
      induction k with
      | zero => intro j hj; omega
      | succ k ih =>
        intro j hj
        rw [coe_hSM_eq_normalizeVec]
        have hsum_eq :
            (∑ l : Fin n with l < j, M j l • (hSM M θ hθ V l : EuclideanSpace ℝ (Fin p)) +
              ∑ l : Fin n with j < l, M j l • (V l : EuclideanSpace ℝ (Fin p))) =
            gradVec M (configVecs V) j := by
          rw [hgrad_ne j, sum_filter_ne_eq_sum_erase, sum_erase_eq_sum_lt_add_sum_gt]
          congr 1
          refine Finset.sum_congr rfl fun l hl ↦ ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at hl
          rw [ih l (by omega)]
        rw [hsum_eq, hcrit j]
        set c := ⟪(V j : EuclideanSpace ℝ (Fin p)), gradVec M (configVecs V) j⟫_ℝ
        have hc_le : |c| ≤ ∑ l : Fin n with l ≠ j, |M j l| := by
          calc |c| ≤ ‖(V j : EuclideanSpace ℝ (Fin p))‖ * ‖gradVec M (configVecs V) j‖ :=
                abs_real_inner_le_norm _ _
            _ = ‖∑ l : Fin n with l ≠ j, M j l • (V l : EuclideanSpace ℝ (Fin p))‖ := by
                rw [norm_coe_sphereVec, one_mul, hgrad_ne j]
            _ ≤ ∑ l : Fin n with l ≠ j, ‖M j l • (V l : EuclideanSpace ℝ (Fin p))‖ :=
                norm_sum_le _ _
            _ = ∑ l : Fin n with l ≠ j, |M j l| := by
                refine Finset.sum_congr rfl fun l _ ↦ ?_
                rw [norm_smul, Real.norm_eq_abs, norm_coe_sphereVec, mul_one]
        have hpos_coeff : 0 < 1 - θ j * c := by
          have h1 : θ j * c ≤ θ j * |c| := mul_le_mul_of_nonneg_left (le_abs_self c) (hθ j).1.le
          have h2 : θ j * |c| ≤ θ j * ∑ l : Fin n with l ≠ j, |M j l| :=
            mul_le_mul_of_nonneg_left hc_le (hθ j).1.le
          linarith [(hθ j).2]
        have hu_eq :
            (V j : EuclideanSpace ℝ (Fin p)) - θ j • (c • (V j : EuclideanSpace ℝ (Fin p))) =
              (1 - θ j * c) • (V j : EuclideanSpace ℝ (Fin p)) := by
          rw [smul_smul, sub_smul, one_smul]
        rw [hu_eq, normalizeVec_def, norm_smul, Real.norm_eq_abs, abs_of_pos hpos_coeff,
          norm_coe_sphereVec, mul_one, smul_smul, inv_mul_cancel₀ hpos_coeff.ne', one_smul]
    funext j
    exact Subtype.ext (hcoord n j j.isLt)
  · intro hfix
    rw [isCriticalPoint_iff]
    intro j
    have hstep := coe_hSM_eq_normalizeVec M θ hθ V j
    rw [hfix] at hstep
    have hsum_eq :
        (∑ l : Fin n with l < j, M j l • (V l : EuclideanSpace ℝ (Fin p)) +
          ∑ l : Fin n with j < l, M j l • (V l : EuclideanSpace ℝ (Fin p))) =
        gradVec M (configVecs V) j := by
      rw [hgrad_ne j, sum_filter_ne_eq_sum_erase, sum_erase_eq_sum_lt_add_sum_gt]
    rw [hsum_eq] at hstep
    let u := (V j : EuclideanSpace ℝ (Fin p)) - θ j • gradVec M (configVecs V) j
    have hu_eq : u = configVecs V j - θ j • ∑ l : Fin n with l ≠ j, M j l • configVecs V l := by
      simp only [u, configVecs_apply, hgrad_ne j]
    have hy_pos : 0 < ‖u‖ := by
      rw [hu_eq]
      exact gsCoordDenom_pos (V := configVecs V)
        (fun l ↦ by rw [configVecs_apply]; exact norm_coe_sphereVec (V l)) (hθ j)
    have hmul : ‖u‖ • (V j : EuclideanSpace ℝ (Fin p)) = u := by
      calc ‖u‖ • (V j : EuclideanSpace ℝ (Fin p))
          = ‖u‖ • normalizeVec u := by rw [← hstep]
        _ = ‖u‖ • (‖u‖⁻¹ • u) := by rw [normalizeVec_def]
        _ = u := by rw [smul_smul, mul_inv_cancel₀ hy_pos.ne', one_smul]
    have hg_smul : gradVec M (configVecs V) j =
        ((1 - ‖u‖) / θ j) • (V j : EuclideanSpace ℝ (Fin p)) := by
      have h1 : θ j • gradVec M (configVecs V) j =
          (1 - ‖u‖) • (V j : EuclideanSpace ℝ (Fin p)) := by
        rw [sub_smul, one_smul, hmul]
        simp only [u, sub_sub_cancel]
      calc gradVec M (configVecs V) j
          = (θ j)⁻¹ • (θ j • gradVec M (configVecs V) j) := by
            rw [smul_smul, inv_mul_cancel₀ (hθ j).1.ne', one_smul]
        _ = (θ j)⁻¹ • ((1 - ‖u‖) • (V j : EuclideanSpace ℝ (Fin p))) := by rw [h1]
        _ = ((1 - ‖u‖) / θ j) • (V j : EuclideanSpace ℝ (Fin p)) := by
            rw [smul_smul, div_eq_inv_mul]
    rw [tangentProj_def, hg_smul, real_inner_smul_right, real_inner_self_sphereVec, mul_one,
      sub_self]

/-- **Distributed one-step objective decrease (`f_decrease_dsa`)**: combining `cmp_lem`,
`ques_equal`, and `f_decrease`, the sum of local DSA objectives decreases by the exact weighted
squared-displacement sum at every iteration $t$. -/
theorem f_decrease_dsa {m n p : ℕ} {d : AgentDecomposition m n} {θ : Fin n → ℝ}
    (htree : UniqueParentTree d) (hSR : SRIndice d) (htwo : TwoShare d)
    (hMbar_diag : ∀ i : Fin m, ∀ j : Fin n, d.Mbar i j j = 0)
    (hθ : ValidSyncStepSize d θ)
    {Vloc : Fin m → Fin n → EuclideanSpace ℝ (Fin p)} {V : SphereConfig p n}
    (hagree : ∀ i : Fin m, ∀ j ∈ d.J i, Vloc i j = (V j : EuclideanSpace ℝ (Fin p)))
    (t : ℕ) :
    let hθ' := validSyncStepSize_globalRow_lt_one' hθ
    let Vt := (hSM d.globalMatrix θ hθ')^[t] V
    let Vt1 := hSM d.globalMatrix θ hθ' Vt
    (∑ i : Fin m, localObjective d i (((dsaStep d θ)^[t] Vloc) i)) -
        (∑ i : Fin m, localObjective d i (((dsaStep d θ)^[t + 1] Vloc) i)) =
      ∑ j : Fin n,
        ((1 + ‖(Vt j : EuclideanSpace ℝ (Fin p)) -
          θ j • (∑ l : Fin n with l < j,
            d.globalMatrix j l • (Vt1 l : EuclideanSpace ℝ (Fin p)) +
            ∑ l : Fin n with j < l,
            d.globalMatrix j l • (Vt l : EuclideanSpace ℝ (Fin p)))‖) / θ j) *
        ‖(Vt j : EuclideanSpace ℝ (Fin p)) - (Vt1 j : EuclideanSpace ℝ (Fin p))‖ ^ 2 := by
  have hM_diag : ∀ j : Fin n, d.globalMatrix j j = 0 := fun j ↦ by
    rw [d.globalMatrix_apply]
    exact Finset.sum_eq_zero fun s _ ↦ hMbar_diag s j
  dsimp only
  rw [ques_equal htree hSR htwo hMbar_diag hθ hagree t,
    ques_equal htree hSR htwo hMbar_diag hθ hagree (t + 1),
    Function.iterate_succ_apply']
  exact f_decrease d.globalMatrix_isSymm hM_diag (validSyncStepSize_globalRow_lt_one' hθ)
    ((hSM d.globalMatrix θ (validSyncStepSize_globalRow_lt_one' hθ))^[t] V)

/-- Monotonic non-increase of the total local objective along `dsaStep` iterates. -/
theorem sum_localObjective_dsa_le {m n p : ℕ} {d : AgentDecomposition m n} {θ : Fin n → ℝ}
    (htree : UniqueParentTree d) (hSR : SRIndice d) (htwo : TwoShare d)
    (hMbar_diag : ∀ i : Fin m, ∀ j : Fin n, d.Mbar i j j = 0)
    (hθ : ValidSyncStepSize d θ)
    {Vloc : Fin m → Fin n → EuclideanSpace ℝ (Fin p)} {V : SphereConfig p n}
    (hagree : ∀ i : Fin m, ∀ j ∈ d.J i, Vloc i j = (V j : EuclideanSpace ℝ (Fin p)))
    (t : ℕ) :
    ∑ i : Fin m, localObjective d i (((dsaStep d θ)^[t + 1] Vloc) i) ≤
      ∑ i : Fin m, localObjective d i (((dsaStep d θ)^[t] Vloc) i) := by
  have hM_diag : ∀ j : Fin n, d.globalMatrix j j = 0 := fun j ↦ by
    rw [d.globalMatrix_apply]
    exact Finset.sum_eq_zero fun s _ ↦ hMbar_diag s j
  rw [ques_equal htree hSR htwo hMbar_diag hθ hagree t,
    ques_equal htree hSR htwo hMbar_diag hθ hagree (t + 1),
    Function.iterate_succ_apply']
  exact bmObjective_hSM_le d.globalMatrix_isSymm hM_diag (validSyncStepSize_globalRow_lt_one' hθ)
    ((hSM d.globalMatrix θ (validSyncStepSize_globalRow_lt_one' hθ))^[t] V)

end ObjectiveDecrease

end Papers.arxiv_2104_00360
