module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rami Atar, Isaac Keslassy, Gal Mendelson,
   Ariel Orda, Shay Vargaftik, "On the Persistent-Idle Load Distribution Policy Under Batch
   Arrivals and Random Service Capacity", arXiv:2103.12140v1, https://arxiv.org/abs/2103.12140v1.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_12140.Model
public import Mathlib.Probability.Process.HittingTime
public import TauCeti.Probability.Process.MarkovChain
import TauCeti.Probability.Process.PathLaw.Filtration

/-!
# Sampling Times and Filtrations of the PI Chain

Formalization of the path law $\mathbb{P}_\alpha$, the natural filtration $\mathcal{F}_t$ and
tie-breaker filtration $\mathcal{F}^{\xi}_t$, the Last-Idle change event $\Omega$, the boundary
state space $\mathcal{A}^*$, the hitting time $\tau^A$, the sampling times $\tau_0, \tau_1, \dots$,
the sampled chain $Y_k = X(\tau_k)$, the return index $\sigma$, and the stopped time $\tau_\sigma$,
together with stopping-time proofs for both filtrations.

## Main declarations

* `piPathLaw`, `natFiltration`, `xiFiltration`: Path law $\mathbb{P}_\alpha$, natural filtration
  $\mathcal{F}_t$, and tie-breaker filtration $\mathcal{F}^{\xi}_t$.
* `changeSet`, `boundarySet`: Change event $\Omega$ and boundary state space $\mathcal{A}^*$.
* `tauA`, `tau0`, `tauSeq`, `sampledChain`, `sigmaSample`, `tauSigma`: Hitting and sampling
  stopping times and the sampled chain $Y_k = X(\tau_k)$.
* `isStoppingTime_tauA`, `isStoppingTime_tau0`, `isStoppingTime_tauSeq`,
  `isStoppingTime_tauSigma` (and `_xi` variants): Stopping-time properties with respect to
  $\mathcal{F}_t$ and $\mathcal{F}^{\xi}_t$.

## Source correspondence

* `main.tex` (`arXiv:2103.12140v1`), Section 3.3, Eq. (13)–(24).
-/

public section

open scoped ENNReal BigOperators
open MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2103_12140

/-! ### Path law and filtrations -/

/-- Path law $\mathbb{P}_\alpha$ of the PI Markov chain on $\hat{\mathcal{A}}$ started at
$\alpha$. -/
noncomputable def piPathLaw {n : ℕ} (νA : Measure ℕ) (νS : Fin n → Measure ℕ)
    [IsProbabilityMeasure νA] [∀ i, IsProbabilityMeasure (νS i)]
    (α : FullState n) : Measure (ℕ → FullState n) :=
  TauCeti.Probability.markovChainLaw (Measure.dirac α) (piFullKernel νA νS)

theorem piPathLaw_def {n : ℕ} (νA : Measure ℕ) (νS : Fin n → Measure ℕ)
    [IsProbabilityMeasure νA] [∀ i, IsProbabilityMeasure (νS i)] (α : FullState n) :
    piPathLaw νA νS α =
      TauCeti.Probability.markovChainLaw (Measure.dirac α) (piFullKernel νA νS) := by
  rfl

instance instIsProbabilityMeasure_piPathLaw {n : ℕ} (νA : Measure ℕ)
    (νS : Fin n → Measure ℕ) [IsProbabilityMeasure νA] [∀ i, IsProbabilityMeasure (νS i)]
    (α : FullState n) : IsProbabilityMeasure (piPathLaw νA νS α) := by
  rw [piPathLaw_def]; infer_instance

/-- Natural filtration $\mathcal{F}_t = \sigma(X(0), \dots, X(t))$ of the PI path space. -/
def natFiltration (n : ℕ) :
    Filtration ℕ (inferInstance : MeasurableSpace (ℕ → FullState n)) :=
  Filtration.piLE (X := fun _ : ℕ ↦ FullState n)

theorem natFiltration_def (n : ℕ) :
    natFiltration n = Filtration.piLE (X := fun _ : ℕ ↦ FullState n) := by
  rfl

/-- Tie-breaker filtration $\mathcal{F}^{\xi}_t = \sigma(X(0), \dots, X(t), LI(t+1))$ enriched
by the next Last-Idle server selection. -/
def xiFiltration (n : ℕ) :
    Filtration ℕ (inferInstance : MeasurableSpace (ℕ → FullState n)) where
  seq t :=
    natFiltration n t ⊔
      MeasurableSpace.comap (fun ω : ℕ → FullState n ↦ (ω (t + 1)).2) inferInstance
  mono' s t hst := by
    rcases eq_or_lt_of_le hst with rfl | hlt
    · exact le_rfl
    · refine sup_le ((natFiltration n).mono hst |>.trans le_sup_left) ?_
      have hcoord : (fun ω : ℕ → FullState n ↦ (ω (s + 1)).2) =
          (fun f : Set.Iic t → FullState n ↦ (f ⟨s + 1, Set.mem_Iic.mpr hlt⟩).2) ∘
            Preorder.restrictLe t := rfl
      rw [hcoord, ← MeasurableSpace.comap_comp]
      exact (MeasurableSpace.comap_mono (measurable_of_countable _).comap_le).trans le_sup_left
  le' t := sup_le ((natFiltration n).le t)
    (measurable_snd.comp (measurable_pi_apply (t + 1))).comap_le

theorem xiFiltration_def (n : ℕ) (t : ℕ) :
    xiFiltration n t =
      natFiltration n t ⊔
        MeasurableSpace.comap (fun ω : ℕ → FullState n ↦ (ω (t + 1)).2) inferInstance := by
  rfl

/-- The natural filtration is coarser than the tie-breaker filtration:
$\mathcal{F}_t \subseteq \mathcal{F}^{\xi}_t$. -/
theorem natFiltration_le_xiFiltration (n : ℕ) : natFiltration n ≤ xiFiltration n :=
  fun _ ↦ le_sup_left

/-- One-step lookahead bound $\mathcal{F}^{\xi}_t \subseteq \mathcal{F}_{t+1}$. -/
theorem xiFiltration_le_natFiltration_succ (n : ℕ) (t : ℕ) :
    xiFiltration n t ≤ natFiltration n (t + 1) := by
  rw [xiFiltration_def]
  refine sup_le ((natFiltration n).mono (Nat.le_succ t)) ?_
  have hcoord : (fun ω : ℕ → FullState n ↦ (ω (t + 1)).2) =
      (fun f : Set.Iic (t + 1) → FullState n ↦ (f ⟨t + 1, Set.mem_Iic.mpr le_rfl⟩).2) ∘
        Preorder.restrictLe (t + 1) := rfl
  rw [hcoord, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono (measurable_of_countable _).comap_le

/-! ### Change event, boundary space, and sampling times -/

/-- Event set $\Omega = \{\alpha = (q, l) \in \hat{\mathcal{A}} : \exists i \neq l,\ q_i = 0\}$
where an idle server other than the Last-Idle server is present. -/
def changeSet (n : ℕ) : Set (FullState n) := {α | ∃ i : Fin n, α.1 i = 0 ∧ i ≠ α.2}

@[simp] theorem mem_changeSet_iff {n : ℕ} (α : FullState n) :
    α ∈ changeSet n ↔ ∃ i : Fin n, α.1 i = 0 ∧ i ≠ α.2 := by
  rfl

@[measurability] theorem measurableSet_changeSet (n : ℕ) : MeasurableSet (changeSet n) :=
  (Set.to_countable _).measurableSet

/-- Boundary state space $\mathcal{A}^* = \mathcal{A} \cap \Omega$ reachable by the sampled
chain $Y$. -/
noncomputable def boundarySet {n : ℕ} (νA : Measure ℕ) (νS : Fin n → Measure ℕ) :
    Set (FullState n) :=
  reachableSet (piFullKernel νA νS) ∩ changeSet n

theorem boundarySet_def {n : ℕ} (νA : Measure ℕ) (νS : Fin n → Measure ℕ) :
    boundarySet νA νS = reachableSet (piFullKernel νA νS) ∩ changeSet n := by
  rfl

@[simp] theorem mem_boundarySet_iff {n : ℕ} (νA : Measure ℕ) (νS : Fin n → Measure ℕ)
    (α : FullState n) :
    α ∈ boundarySet νA νS ↔ α ∈ reachableSet (piFullKernel νA νS) ∧ α ∈ changeSet n := by
  rfl

/-- First hitting time $\tau^A = \inf \{t \ge 1 : X(t) \in A\}$ of a target set $A$. -/
noncomputable def tauA {n : ℕ} (A : Set (FullState n)) (ω : ℕ → FullState n) : WithTop ℕ :=
  hittingAfter (fun t (x : ℕ → FullState n) ↦ x t) A 1 ω

theorem tauA_def {n : ℕ} (A : Set (FullState n)) (ω : ℕ → FullState n) :
    tauA A ω = hittingAfter (fun t (x : ℕ → FullState n) ↦ x t) A 1 ω := by
  rfl

/-- First sampling time $\tau_0 = \inf \{t \ge 1 : X(t) \in \Omega\}$. -/
noncomputable def tau0 (n : ℕ) (ω : ℕ → FullState n) : WithTop ℕ :=
  hittingAfter (fun t (x : ℕ → FullState n) ↦ x t) (changeSet n) 1 ω

theorem tau0_def (n : ℕ) (ω : ℕ → FullState n) :
    tau0 n ω = hittingAfter (fun t (x : ℕ → FullState n) ↦ x t) (changeSet n) 1 ω := by
  rfl

/-- Sequence of sampling times $\tau_0, \tau_1, \dots$ defined recursively by
$\tau_{k+1} = \inf \{t > \tau_k : X(t) \in \Omega\}$ (and $\top$ once $\tau_k = \top$). -/
noncomputable def tauSeq (n : ℕ) : ℕ → (ℕ → FullState n) → WithTop ℕ
  | 0, ω => tau0 n ω
  | k + 1, ω =>
    match tauSeq n k ω with
    | ⊤ => ⊤
    | (t : ℕ) => hittingAfter (fun s (x : ℕ → FullState n) ↦ x s) (changeSet n) (t + 1) ω

@[simp] theorem tauSeq_zero (n : ℕ) (ω : ℕ → FullState n) : tauSeq n 0 ω = tau0 n ω := by
  rfl

@[simp] theorem tauSeq_succ_top {n k : ℕ} {ω : ℕ → FullState n} (h : tauSeq n k ω = ⊤) :
    tauSeq n (k + 1) ω = ⊤ := by simp [tauSeq, h]

@[simp] theorem tauSeq_succ_coe {n k t : ℕ} {ω : ℕ → FullState n}
    (h : tauSeq n k ω = (t : WithTop ℕ)) :
    tauSeq n (k + 1) ω =
      hittingAfter (fun s (x : ℕ → FullState n) ↦ x s) (changeSet n) (t + 1) ω := by
  simp [tauSeq, h]

theorem tauSeq_succ_of_ne_top {n k : ℕ} {ω : ℕ → FullState n} (h : tauSeq n k ω ≠ ⊤) :
    tauSeq n (k + 1) ω =
      hittingAfter (fun t (x : ℕ → FullState n) ↦ x t) (changeSet n)
        (WithTop.untopD 0 (tauSeq n k ω) + 1) ω := by
  cases hτ : tauSeq n k ω with
  | top => exact absurd hτ h
  | coe t =>
    rw [tauSeq_succ_coe hτ]
    rfl

/-- Lower bound $k + 1 \le \tau_k(\omega)$ for every $k \in \mathbb{N}$ and path $\omega$. -/
theorem add_one_le_tauSeq (n k : ℕ) (ω : ℕ → FullState n) :
    ((k + 1 : ℕ) : WithTop ℕ) ≤ tauSeq n k ω := by
  induction k with
  | zero =>
    simpa [tauSeq_zero, tau0_def] using
      (MeasureTheory.le_hittingAfter (u := fun t (x : ℕ → FullState n) ↦ x t)
        (s := changeSet n) (n := 1) ω)
  | succ k ih =>
    cases hτ : tauSeq n k ω with
    | top => simp [hτ]
    | coe t =>
      rw [hτ] at ih; rw [tauSeq_succ_coe hτ]
      exact (WithTop.coe_le_coe.mpr (Nat.succ_le_succ (WithTop.coe_le_coe.mp ih))).trans
        (MeasureTheory.le_hittingAfter (u := fun s (x : ℕ → FullState n) ↦ x s)
          (s := changeSet n) (n := t + 1) ω)

/-- Monotonicity $\tau_k(\omega) \le \tau_{k+1}(\omega)$ for every $k$ and $\omega$. -/
theorem tauSeq_le_succ (n k : ℕ) (ω : ℕ → FullState n) :
    tauSeq n k ω ≤ tauSeq n (k + 1) ω := by
  cases hτ : tauSeq n k ω with
  | top => simp [hτ]
  | coe t =>
    rw [tauSeq_succ_coe hτ]
    exact (WithTop.coe_le_coe.mpr (Nat.le_succ t)).trans
      (MeasureTheory.le_hittingAfter (u := fun s (x : ℕ → FullState n) ↦ x s)
        (s := changeSet n) (n := t + 1) ω)

/-- Monotonicity $j \le k \implies \tau_j(\omega) \le \tau_k(\omega)$. -/
theorem tauSeq_mono {n j k : ℕ} (hjk : j ≤ k) (ω : ℕ → FullState n) :
    tauSeq n j ω ≤ tauSeq n k ω := by
  induction hjk with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (tauSeq_le_succ n _ ω)

/-- Sampled Markov chain $Y_k = X(\tau_k)$ evaluated at the $k$-th sampling time. -/
noncomputable def sampledChain (n : ℕ) (k : ℕ) (ω : ℕ → FullState n) : FullState n :=
  ω (WithTop.untopD 0 (tauSeq n k ω))

theorem sampledChain_def (n : ℕ) (k : ℕ) (ω : ℕ → FullState n) :
    sampledChain n k ω = ω (WithTop.untopD 0 (tauSeq n k ω)) := by
  rfl

/-- Hitting index $\sigma = \inf \{k \ge 0 : Y_k \in A\}$ of $A$ by the sampled chain $Y$. -/
noncomputable def sigmaSample {n : ℕ} (A : Set (FullState n)) (ω : ℕ → FullState n) :
    WithTop ℕ :=
  hittingAfter (fun k (x : ℕ → FullState n) ↦ sampledChain n k x) A 0 ω

theorem sigmaSample_def {n : ℕ} (A : Set (FullState n)) (ω : ℕ → FullState n) :
    sigmaSample A ω =
      hittingAfter (fun k (x : ℕ → FullState n) ↦ sampledChain n k x) A 0 ω := by
  rfl

/-- Stopped sampling time $\tau_\sigma = \tau_{\sigma(\omega)}(\omega)$ (and $\top$ when
$\sigma(\omega) = \top$). -/
noncomputable def tauSigma {n : ℕ} (A : Set (FullState n)) (ω : ℕ → FullState n) : WithTop ℕ :=
  match sigmaSample A ω with
  | ⊤ => ⊤
  | (k : ℕ) => tauSeq n k ω

theorem tauSigma_def {n : ℕ} (A : Set (FullState n)) (ω : ℕ → FullState n) :
    tauSigma A ω = match sigmaSample A ω with | ⊤ => ⊤ | (k : ℕ) => tauSeq n k ω := by
  rfl

@[simp] theorem tauSigma_top {n : ℕ} {A : Set (FullState n)} {ω : ℕ → FullState n}
    (h : sigmaSample A ω = ⊤) : tauSigma A ω = ⊤ := by simp [tauSigma_def, h]

@[simp] theorem tauSigma_coe {n k : ℕ} {A : Set (FullState n)} {ω : ℕ → FullState n}
    (h : sigmaSample A ω = (k : WithTop ℕ)) : tauSigma A ω = tauSeq n k ω := by
  simp [tauSigma_def, h]

theorem tauSigma_of_ne_top {n : ℕ} {A : Set (FullState n)} {ω : ℕ → FullState n}
    (h : sigmaSample A ω ≠ ⊤) :
    tauSigma A ω = tauSeq n (WithTop.untopD 0 (sigmaSample A ω)) ω := by
  cases hσ : sigmaSample A ω with
  | top => exact absurd hσ h
  | coe k =>
    rw [tauSigma_coe hσ]
    rfl

private lemma hittingAfter_mem_of_eq_coe {α β : Type*} {u : ℕ → α → β} {s : Set β}
    {n₀ t : ℕ} {x : α} (hh : hittingAfter u s n₀ x = (t : WithTop ℕ)) : u t x ∈ s := by
  have hne : hittingAfter u s n₀ x ≠ ⊤ := by simp [hh]
  have hmem := MeasureTheory.hittingAfter_mem_set_of_ne_top hne
  have huntop : (hittingAfter u s n₀ x).untopA = t := by
    rw [WithTop.untopA_eq_untop hne, ← WithTop.coe_inj, WithTop.coe_untop, hh]; rfl
  rwa [huntop] at hmem

private lemma hittingAfter_eq_coe_iff {α β : Type*} {u : ℕ → α → β} {s : Set β}
    {n₀ t : ℕ} {x : α} :
    hittingAfter u s n₀ x = (t : WithTop ℕ) ↔
      n₀ ≤ t ∧ u t x ∈ s ∧ ∀ r, n₀ ≤ r → r < t → u r x ∉ s := by
  refine ⟨fun hh ↦ ⟨?_, hittingAfter_mem_of_eq_coe hh, fun r hr1 hrt ↦
      MeasureTheory.notMem_of_lt_hittingAfter (u := u) (hh ▸ WithTop.coe_lt_coe.mpr hrt) hr1⟩, ?_⟩
  · have h1 := MeasureTheory.le_hittingAfter (u := u) (s := s) (n := n₀) x
    rw [hh] at h1; exact WithTop.coe_le_coe.mp h1
  · rintro ⟨hn₀, hmem, hnot⟩
    have hle := MeasureTheory.hittingAfter_le_of_mem (u := u) hn₀ hmem
    obtain ⟨d, hd⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_le_ne_top WithTop.coe_ne_top hle)
    have hd_le : d ≤ t := WithTop.coe_le_coe.mp (hd ▸ hle)
    have hd_ge : n₀ ≤ d := WithTop.coe_le_coe.mp
      (hd ▸ MeasureTheory.le_hittingAfter (u := u) (s := s) (n := n₀) x)
    have hd_eq : d = t := by
      by_contra hne; exact hnot d hd_ge (by omega) (hittingAfter_mem_of_eq_coe hd.symm)
    rw [← hd, hd_eq]; rfl

/-! ### Stopping-time properties -/

/-- $\tau^A$ is a stopping time with respect to the natural filtration $\mathcal{F}_t$. -/
theorem isStoppingTime_tauA {n : ℕ} (A : Set (FullState n)) :
    IsStoppingTime (natFiltration n) (tauA A) := by
  rw [natFiltration_def, show tauA A = fun ω ↦
      hittingAfter (fun t (x : ℕ → FullState n) ↦ x t) A 1 ω from funext (tauA_def A)]
  exact Filtration.adapted_piLE.isStoppingTime_hittingAfter (n := 1)
    (Set.to_countable A).measurableSet

/-- $\tau^A$ is a stopping time with respect to the tie-breaker filtration
$\mathcal{F}^{\xi}_t$. -/
theorem isStoppingTime_tauA_xi {n : ℕ} (A : Set (FullState n)) :
    IsStoppingTime (xiFiltration n) (tauA A) :=
  fun i ↦ natFiltration_le_xiFiltration n i _ (isStoppingTime_tauA A i)

/-- $\tau_0$ is a stopping time with respect to the natural filtration $\mathcal{F}_t$. -/
theorem isStoppingTime_tau0 (n : ℕ) : IsStoppingTime (natFiltration n) (tau0 n) := by
  rw [show tau0 n = tauA (changeSet n) from funext fun ω ↦ by rw [tau0_def, tauA_def]]
  exact isStoppingTime_tauA (changeSet n)

/-- $\tau_0$ is a stopping time with respect to the tie-breaker filtration
$\mathcal{F}^{\xi}_t$. -/
theorem isStoppingTime_tau0_xi (n : ℕ) : IsStoppingTime (xiFiltration n) (tau0 n) :=
  isStoppingTime_tauA_xi (changeSet n)

/-- Each sampling time $\tau_k$ is a stopping time with respect to $\mathcal{F}_t$. -/
theorem isStoppingTime_tauSeq (n : ℕ) (k : ℕ) :
    IsStoppingTime (natFiltration n) (tauSeq n k) := by
  induction k with
  | zero =>
    rw [show tauSeq n 0 = tau0 n from funext (tauSeq_zero n)]
    exact isStoppingTime_tau0 n
  | succ k ih =>
    intro m
    have hset : {ω | tauSeq n (k + 1) ω ≤ m} = ⋃ t ∈ Finset.range m,
        ({ω | tauSeq n k ω = (t : WithTop ℕ)} ∩
          {ω | hittingAfter (fun s (x : ℕ → FullState n) ↦ x s) (changeSet n) (t + 1) ω ≤
            m}) := by
      ext ω; simp only [Set.mem_ofPred_eq, Finset.mem_range, Set.mem_iUnion, Set.mem_inter_iff]
      refine ⟨fun hle ↦ ?_, fun ⟨t, _, hτ, hle⟩ ↦ by rw [tauSeq_succ_coe hτ]; exact hle⟩
      cases hτ : tauSeq n k ω with
      | top => simp [hτ] at hle
      | coe t =>
        rw [tauSeq_succ_coe hτ] at hle
        have ht1 := (MeasureTheory.le_hittingAfter
          (u := fun s (x : ℕ → FullState n) ↦ x s) (s := changeSet n) (n := t + 1) ω).trans hle
        exact ⟨t, Nat.lt_of_succ_le (Nat.cast_le.mp ht1), rfl, hle⟩
    change MeasurableSet[natFiltration n m] {ω | tauSeq n (k + 1) ω ≤ m}; rw [hset]
    refine Finset.measurableSet_biUnion _ fun t ht ↦
      ((natFiltration n).mono (Nat.le_of_lt (Finset.mem_range.mp ht)) _
        (ih.measurableSet_eq_of_countable t)).inter ?_
    rw [natFiltration_def]
    exact Filtration.adapted_piLE.isStoppingTime_hittingAfter (n := t + 1)
      (measurableSet_changeSet n) m

/-- Each sampling time $\tau_k$ is a stopping time with respect to $\mathcal{F}^{\xi}_t$. -/
theorem isStoppingTime_tauSeq_xi (n : ℕ) (k : ℕ) :
    IsStoppingTime (xiFiltration n) (tauSeq n k) :=
  fun i ↦ natFiltration_le_xiFiltration n i _ (isStoppingTime_tauSeq n k i)

private theorem measurableSet_sampledChain_preimage_le {n k m : ℕ} (B : Set (FullState n)) :
    MeasurableSet[natFiltration n m] ({ω | tauSeq n k ω ≤ m} ∩ sampledChain n k ⁻¹' B) := by
  have heq : {ω | tauSeq n k ω ≤ m} ∩ sampledChain n k ⁻¹' B = ⋃ t ∈ Finset.Icc 1 m,
      ({ω | tauSeq n k ω = (t : WithTop ℕ)} ∩ {ω : ℕ → FullState n | ω t ∈ B}) := by
    ext ω; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage, sampledChain_def,
      Finset.mem_Icc, Set.mem_iUnion]
    refine ⟨fun ⟨hle, hB⟩ ↦ ?_,
      fun ⟨t, ⟨_, htm⟩, hτ, hB⟩ ↦ ⟨by rw [hτ]; exact WithTop.coe_le_coe.mpr htm,
        by rwa [hτ]⟩⟩
    have h1 := add_one_le_tauSeq n k ω
    cases hτ : tauSeq n k ω with
    | top => simp [hτ] at hle
    | coe t =>
      rw [hτ] at h1 hle hB
      change ω t ∈ B at hB
      exact ⟨t, ⟨Nat.le_trans (Nat.le_add_left 1 k) (WithTop.coe_le_coe.mp h1),
        WithTop.coe_le_coe.mp hle⟩, rfl, hB⟩
  rw [heq]; refine Finset.measurableSet_biUnion _ fun t ht ↦ ?_
  have htm : t ≤ m := (Finset.mem_Icc.mp ht).2
  refine ((natFiltration n).mono htm _
    ((isStoppingTime_tauSeq n k).measurableSet_eq_of_countable t)).inter
    ((natFiltration n).mono htm _ ?_)
  rw [natFiltration_def]
  exact (Filtration.adapted_piLE (X := fun _ : ℕ ↦ FullState n) t)
    (Set.to_countable B).measurableSet

/-- $\tau_\sigma$ is a stopping time with respect to the natural filtration $\mathcal{F}_t$. -/
theorem isStoppingTime_tauSigma {n : ℕ} (A : Set (FullState n)) :
    IsStoppingTime (natFiltration n) (tauSigma A) := by
  intro m
  have hset : {ω | tauSigma A ω ≤ m} = ⋃ k ∈ Finset.range m,
      ((⋂ j ∈ Finset.range k, ({ω | tauSeq n j ω ≤ m} ∩ sampledChain n j ⁻¹' Aᶜ)) ∩
        ({ω | tauSeq n k ω ≤ m} ∩ sampledChain n k ⁻¹' A)) := by
    ext ω; simp only [Set.mem_ofPred_eq, Finset.mem_range, Set.mem_iUnion, Set.mem_inter_iff,
      Set.mem_iInter, Set.mem_preimage, Set.mem_compl_iff]
    constructor
    · intro hle
      cases hσ : sigmaSample A ω with
      | top => simp [hσ] at hle
      | coe k =>
        rw [tauSigma_coe hσ] at hle
        refine ⟨k, Nat.lt_of_succ_le (WithTop.coe_le_coe.mp ((add_one_le_tauSeq n k ω).trans hle)),
          fun j hjk ↦ ⟨(tauSeq_mono (Nat.le_of_lt hjk) ω).trans hle, fun hjA ↦ ?_⟩, hle,
          hittingAfter_mem_of_eq_coe (by rw [← sigmaSample_def, hσ]; rfl)⟩
        have hle_j := MeasureTheory.hittingAfter_le_of_mem
          (u := fun r (x : ℕ → FullState n) ↦ sampledChain n r x) (Nat.zero_le j) hjA
        rw [← sigmaSample_def, hσ, WithTop.coe_le_coe] at hle_j; omega
    · rintro ⟨k, _, hlt, hkm, hkA⟩
      have hσ_le := MeasureTheory.hittingAfter_le_of_mem
        (u := fun r (x : ℕ → FullState n) ↦ sampledChain n r x) (Nat.zero_le k) hkA
      rw [← sigmaSample_def] at hσ_le
      obtain ⟨j, hj⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_le_ne_top WithTop.coe_ne_top hσ_le)
      have hjk : j = k := by
        by_contra hne
        exact (hlt j (Nat.lt_of_le_of_ne (WithTop.coe_le_coe.mp (hj ▸ hσ_le)) hne)).2
          (hittingAfter_mem_of_eq_coe (by rw [← sigmaSample_def]; exact hj.symm))
      subst hjk; rwa [tauSigma_coe hj.symm]
  change MeasurableSet[natFiltration n m] {ω | tauSigma A ω ≤ m}; rw [hset]
  exact Finset.measurableSet_biUnion _ fun k _ ↦
    (Finset.measurableSet_biInter _ fun _ _ ↦
      measurableSet_sampledChain_preimage_le Aᶜ).inter (measurableSet_sampledChain_preimage_le A)

/-- $\tau_\sigma$ is a stopping time with respect to the tie-breaker filtration
$\mathcal{F}^{\xi}_t$. -/
theorem isStoppingTime_tauSigma_xi {n : ℕ} (A : Set (FullState n)) :
    IsStoppingTime (xiFiltration n) (tauSigma A) :=
  fun i ↦ natFiltration_le_xiFiltration n i _ (isStoppingTime_tauSigma A i)

/-- Ordering $\tau_0(\omega) \le \tau_\sigma(\omega)$ for every target set $A$ and path
$\omega$. -/
theorem tau0_le_tauSigma {n : ℕ} (A : Set (FullState n)) (ω : ℕ → FullState n) :
    tau0 n ω ≤ tauSigma A ω := by
  cases hσ : sigmaSample A ω with
  | top => simp [hσ]
  | coe k => rw [tauSigma_coe hσ, ← tauSeq_zero n ω]; exact tauSeq_mono (Nat.zero_le k) ω

end Papers.arxiv_2103_12140
