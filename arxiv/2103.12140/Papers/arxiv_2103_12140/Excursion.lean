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

public import Papers.arxiv_2103_12140.Trajectory
public import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration

/-!
# Single-Excursion Model, Distributional Bridge, and Wald Identity

Formalization of the single-excursion i.i.d. innovation model (`ExcOmega`, `excLaw`), deterministic
excursion trajectory (`piExcState`, `piExcDelta`), the exact distributional bridge between a stopped
PI trajectory up to $\tau_0$ and the single-excursion model (`piPathLaw_map_stoppedExcursion`), the
Wald-type service sum identity (`integral_sum_service_piExcDelta`), and independence of the
excursion duration $\Delta$ from the Last-Idle server's own innovations
(`indepFun_piExcDelta_netIncrement`).

## Main declarations

* `ExcOmega`, `excLaw`, `piExcState`, `piExcDelta`: Single-excursion i.i.d. innovation model and
  excursion duration.
* `piPathLaw_map_stoppedExcursion`: Distributional bridge identifying the stopped excursion law
  under $\mathbb{P}_\alpha$ with
  $(l_0, w) \sim \mathrm{liKernel}(\alpha) \otimes \mathbb{P}_{\mathrm{exc}}$.
* `integral_sum_service_piExcDelta`: Wald-type service sum identity.
* `indepFun_piExcDelta_selfInnovations`, `indepFun_piExcDelta_netIncrement`: Independence of
  excursion duration $\Delta$ from server $l_0$'s arrival and service innovations.

## Source correspondence

* `main.tex` (`arXiv:2103.12140v1`), Section 3.3 and Section 5 (`Appendix`),
  independence of $\Delta_k$ from server $l_k$'s reflected random walk.
-/

public section

open scoped ENNReal BigOperators
open MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2103_12140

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

private theorem ae_service_bounds_slotNoiseMeasure {n smax : ℕ}
    (νA : Measure ℕ) (νS : Fin n → Measure ℕ) [∀ i, IsProbabilityMeasure (νS i)]
    (hS_supp : ∀ i, ∀ᵐ s ∂(νS i), 1 ≤ s ∧ s ≤ smax) :
    ∀ᵐ p ∂(slotNoiseMeasure νA νS), ∀ i : Fin n, 1 ≤ p.2 i ∧ p.2 i ≤ smax := by
  rw [slotNoiseMeasure_def]
  exact Measure.quasiMeasurePreserving_snd.ae
    (ae_all_iff.mpr fun i ↦ (measurePreserving_eval νS i).quasiMeasurePreserving.ae (hS_supp i))

/-! ### Single-excursion innovation model, distributional bridge, and Wald identity -/

/-- Sample space $\Omega_{\mathrm{exc}} = (\mathbb{N} \times \mathbb{N}^n)^{\mathbb{N}}$ of
single-excursion arrival and service innovations $(a(m+1), s(m+1))_{m \ge 0}$. -/
abbrev ExcOmega (n : ℕ) := ℕ → ℕ × (Fin n → ℕ)

/-- Product probability law of i.i.d. single-excursion slot innovations. -/
noncomputable def excLaw {n : ℕ} (νA : Measure ℕ) (νS : Fin n → Measure ℕ) :
    Measure (ExcOmega n) :=
  Measure.infinitePi (fun _ : ℕ ↦ slotNoiseMeasure νA νS)

theorem excLaw_def {n : ℕ} (νA : Measure ℕ) (νS : Fin n → Measure ℕ) :
    excLaw νA νS = Measure.infinitePi (fun _ : ℕ ↦ slotNoiseMeasure νA νS) := by rfl

instance instIsProbabilityMeasure_excLaw {n : ℕ} (νA : Measure ℕ) (νS : Fin n → Measure ℕ)
    [IsProbabilityMeasure νA] [∀ i, IsProbabilityMeasure (νS i)] :
    IsProbabilityMeasure (excLaw νA νS) := by
  rw [excLaw_def]; infer_instance

/-- Deterministic single-excursion state trajectory starting at $\alpha$ with fixed Last-Idle
server $l_0$ for all positive steps $m \ge 1$. -/
def piExcState {n : ℕ} (α : FullState n) (l₀ : Fin n) : ℕ → ExcOmega n → FullState n
  | 0, _ => α
  | m + 1, w => piStep (piExcState α l₀ m w).1 l₀ (w m).1 (w m).2

@[simp] theorem piExcState_zero {n : ℕ} (α : FullState n) (l₀ : Fin n) (w : ExcOmega n) :
    piExcState α l₀ 0 w = α := by rfl

@[simp] theorem piExcState_succ {n : ℕ} (α : FullState n) (l₀ : Fin n) (m : ℕ)
    (w : ExcOmega n) :
    piExcState α l₀ (m + 1) w = piStep (piExcState α l₀ m w).1 l₀ (w m).1 (w m).2 := by rfl

theorem snd_piExcState_of_pos {n : ℕ} (α : FullState n) (l₀ : Fin n) {m : ℕ} (hm : 1 ≤ m)
    (w : ExcOmega n) : (piExcState α l₀ m w).2 = l₀ := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩; simp

theorem fst_piExcState_of_ne {n : ℕ} (α : FullState n) (l₀ : Fin n) (m : ℕ)
    (w : ExcOmega n) {i : Fin n} (hi : i ≠ l₀) :
    (piExcState α l₀ m w).1 i = α.1 i - ∑ r ∈ Finset.range m, (w r).2 i := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [piExcState_succ, fst_piStep, ite_eq_right_iff.mpr fun h ↦ absurd h.symm hi, add_zero, ih,
      Finset.sum_range_succ]; omega

/-- Excursion duration $\Delta(\alpha, l_0, w) = \inf \{m \ge 1 :
X^{\mathrm{exc}}_m(\alpha, l_0, w) \in \Omega\}$ (defaulting to $0$ if the set is empty). -/
noncomputable def piExcDelta {n : ℕ} (α : FullState n) (l₀ : Fin n) (w : ExcOmega n) : ℕ :=
  WithTop.untopD 0 (hittingAfter (piExcState α l₀) (changeSet n) 1 w)

theorem piExcDelta_def {n : ℕ} (α : FullState n) (l₀ : Fin n) (w : ExcOmega n) :
    piExcDelta α l₀ w =
      WithTop.untopD 0 (hittingAfter (piExcState α l₀) (changeSet n) 1 w) := by rfl

private lemma hittingAfter_piExcState_ne_top {n : ℕ} (hn : 2 ≤ n)
    (α : FullState n) (l₀ : Fin n) {w : ExcOmega n} (hw : ∀ m i, 1 ≤ (w m).2 i) :
    hittingAfter (piExcState α l₀) (changeSet n) 1 w ≠ ⊤ ∧
      1 ≤ piExcDelta α l₀ w ∧ piExcDelta α l₀ w ≤ max (minOtherQueue α.1 l₀) 1 := by
  let M := max (minOtherQueue α.1 l₀) 1; have hM1 : 1 ≤ M := le_max_right _ _
  obtain ⟨i₀, hi₀_ne, hi₀_eq⟩ := exists_eq_minOtherQueue hn α.1 l₀
  have hsum : M ≤ ∑ r ∈ Finset.range M, (w r).2 i₀ :=
    calc M = ∑ _ ∈ Finset.range M, 1 := by simp
      _ ≤ ∑ r ∈ Finset.range M, (w r).2 i₀ := Finset.sum_le_sum fun r _ ↦ hw r i₀
  have hq0 : (piExcState α l₀ M w).1 i₀ = 0 := by
    rw [fst_piExcState_of_ne α l₀ M w hi₀_ne]
    have hqM : α.1 i₀ ≤ M := by rw [hi₀_eq]; exact le_max_left _ _
    omega
  have hle := MeasureTheory.hittingAfter_le_of_mem (u := piExcState α l₀) (s := changeSet n)
    (i := M) hM1 ((mem_changeSet_iff _).mpr ⟨i₀, hq0, by rwa [snd_piExcState_of_pos α l₀ hM1 w]⟩)
  have hge := MeasureTheory.le_hittingAfter (u := piExcState α l₀) (s := changeSet n) (n := 1) w
  obtain ⟨d, hd⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_le_ne_top WithTop.coe_ne_top hle)
  rw [← hd] at hle hge
  exact ⟨by rw [← hd]; exact WithTop.coe_ne_top,
    by rw [piExcDelta_def, ← hd, WithTop.untopD_coe]; exact WithTop.coe_le_coe.mp hge,
    by rw [piExcDelta_def, ← hd, WithTop.untopD_coe]; exact WithTop.coe_le_coe.mp hle⟩

/-- Bounds $1 \le \Delta(\alpha, l_0, w) \le \max(Q_{\min}(\alpha, l_0), 1)$ whenever every slot
serves at least one job. -/
theorem piExcDelta_bounds_of_pos {n : ℕ} (hn : 2 ≤ n)
    (α : FullState n) (l₀ : Fin n) {w : ExcOmega n} (hw : ∀ m i, 1 ≤ (w m).2 i) :
    1 ≤ piExcDelta α l₀ w ∧ piExcDelta α l₀ w ≤ max (minOtherQueue α.1 l₀) 1 :=
  ⟨(hittingAfter_piExcState_ne_top hn α l₀ hw).2.1,
   (hittingAfter_piExcState_ne_top hn α l₀ hw).2.2⟩

/-- Upper bound $\Delta(\alpha, l_0, w) \le \max(Q_M(\alpha), 1)$. -/
theorem piExcDelta_le_max_maxQueue_of_pos {n : ℕ} (hn : 2 ≤ n)
    (α : FullState n) (l₀ : Fin n) {w : ExcOmega n} (hw : ∀ m i, 1 ≤ (w m).2 i) :
    piExcDelta α l₀ w ≤ max (maxQueue α.1) 1 :=
  (piExcDelta_bounds_of_pos hn α l₀ hw).2.trans
    (max_le_max (minOtherQueue_le_maxQueue hn α.1 l₀) le_rfl)

/-- At time $\Delta(\alpha, l_0, w)$, the single-excursion process enters $\Omega$. -/
theorem piExcState_piExcDelta_mem_changeSet {n : ℕ} (hn : 2 ≤ n)
    (α : FullState n) (l₀ : Fin n) {w : ExcOmega n} (hw : ∀ m i, 1 ≤ (w m).2 i) :
    piExcState α l₀ (piExcDelta α l₀ w) w ∈ changeSet n := by
  obtain ⟨d, hd⟩ := WithTop.ne_top_iff_exists.mp (hittingAfter_piExcState_ne_top hn α l₀ hw).1
  rw [piExcDelta_def, ← hd, WithTop.untopD_coe]; exact hittingAfter_mem_of_eq_coe hd.symm

private lemma measurePreserving_exc_coord {n : ℕ}
    (νA : Measure ℕ) (νS : Fin n → Measure ℕ)
    [IsProbabilityMeasure νA] [∀ i, IsProbabilityMeasure (νS i)] (m : ℕ) :
    MeasurePreserving (fun w : ExcOmega n ↦ w m) (excLaw νA νS) (slotNoiseMeasure νA νS) :=
  ⟨measurable_pi_apply m, by
    rw [excLaw_def]; exact Measure.infinitePi_map_eval (fun _ : ℕ ↦ slotNoiseMeasure νA νS) m⟩

private lemma measurePreserving_exc_service {n : ℕ}
    (νA : Measure ℕ) (νS : Fin n → Measure ℕ)
    [IsProbabilityMeasure νA] [∀ j, IsProbabilityMeasure (νS j)] (m : ℕ) (i : Fin n) :
    MeasurePreserving (fun w : ExcOmega n ↦ (w m).2 i) (excLaw νA νS) (νS i) := by
  have hmp2 : MeasurePreserving (fun p : ℕ × (Fin n → ℕ) ↦ p.2)
      (slotNoiseMeasure νA νS) (Measure.pi νS) := by
    rw [slotNoiseMeasure_def]; exact MeasureTheory.measurePreserving_snd
  exact (measurePreserving_eval νS i).comp (hmp2.comp (measurePreserving_exc_coord νA νS m))

private lemma ae_service_pos_excLaw {n smax : ℕ}
    (νA : Measure ℕ) (νS : Fin n → Measure ℕ)
    [IsProbabilityMeasure νA] [∀ i, IsProbabilityMeasure (νS i)]
    (hS_supp : ∀ i, ∀ᵐ s ∂(νS i), 1 ≤ s ∧ s ≤ smax) :
    ∀ᵐ w ∂(excLaw νA νS), ∀ (m : ℕ) (i : Fin n), 1 ≤ (w m).2 i := by
  refine ae_all_iff.mpr fun m ↦ ae_all_iff.mpr fun i ↦ ?_
  have hm := (measurePreserving_exc_coord νA νS m).quasiMeasurePreserving.ae
    (ae_service_bounds_slotNoiseMeasure νA νS hS_supp)
  filter_upwards [hm] with w hw; exact (hw i).1

private lemma liKernel_apply_singleton_eq_one_of_notMem_changeSet {n : ℕ}
    {β : FullState n} (hβ : β ∉ changeSet n) : liKernel β {β.2} = 1 := by
  rw [liKernel_apply_singleton]; by_cases hidle : idleServers β.1 = ∅
  · simp [hidle]
  · simp only [hidle, ↓reduceIte]
    have hsub : ∀ i ∈ idleServers β.1, i = β.2 := fun i hi ↦ by
      by_contra hne; exact hβ ((mem_changeSet_iff _).mpr ⟨i, (mem_idleServers β.1 i).mp hi, hne⟩)
    have heq : idleServers β.1 = {β.2} := by
      ext i; refine ⟨fun hi ↦ Finset.mem_singleton.mpr (hsub i hi), fun hi ↦ ?_⟩
      obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.mpr hidle
      rw [Finset.mem_singleton.mp hi, ← hsub j hj]; exact hj
    simp [heq]

private lemma piFullKernel_apply_singleton_of_snd_eq {n : ℕ}
    (νA : Measure ℕ) (νS : Fin n → Measure ℕ) (α β : FullState n) :
    piFullKernel νA νS α {β} =
      liKernel α {β.2} *
        slotNoiseMeasure νA νS {p : ℕ × (Fin n → ℕ) | piStep α.1 β.2 p.1 p.2 = β} := by
  rw [piFullKernel_apply,
    Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _)]
  have hpre : (fun p : Fin n × (ℕ × (Fin n → ℕ)) ↦ piStep α.1 p.1 p.2.1 p.2.2) ⁻¹' {β} =
      ({β.2} : Set (Fin n)) ×ˢ {p : ℕ × (Fin n → ℕ) | piStep α.1 β.2 p.1 p.2 = β} := by
    ext ⟨l', q⟩
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_prod, Set.mem_ofPred_eq]
    refine ⟨fun h ↦ ?_, fun ⟨hl, h⟩ ↦ by rwa [hl]⟩
    have hl : l' = β.2 := by simpa using congrArg Prod.snd h
    subst hl; exact ⟨rfl, h⟩
  rw [hpre, Measure.prod_prod]

private def zeroPad {n : ℕ} (m : ℕ) (v : ℕ → ℕ × (Fin n → ℕ)) : ExcOmega n :=
  fun t ↦ if t < m then v t else (0, fun _ ↦ 0)

private lemma piExcState_zeroPad {n : ℕ} (α : FullState n) (l₀ : Fin n) (m : ℕ) :
    ∀ (r : ℕ), r ≤ m → ∀ (w : ExcOmega n), piExcState α l₀ r w = piExcState α l₀ r (zeroPad m w)
  | 0, _, _ => rfl
  | r + 1, hr, w => by
    rw [piExcState_succ, piExcState_succ, piExcState_zeroPad α l₀ m r (by omega) w]
    simp [zeroPad, show r < m by omega]

/-- Measurability of the single-excursion duration $\Delta(\alpha, l_0, \cdot)$ on
$\Omega_{\mathrm{exc}}$. -/
theorem measurable_piExcDelta {n : ℕ} (α : FullState n) (l₀ : Fin n) :
    Measurable (piExcDelta α l₀) := by
  have hadapt : Adapted (Filtration.piLE (X := fun _ : ℕ ↦ ℕ × (Fin n → ℕ)))
      (piExcState α l₀) := fun m ↦ by
    have heq : piExcState α l₀ m =
        (fun f : Set.Iic m → ℕ × (Fin n → ℕ) ↦
          piExcState α l₀ m (fun t ↦ if ht : t ≤ m then
            f ⟨t, Set.mem_Iic.mpr ht⟩ else (0, fun _ ↦ 0))) ∘ Preorder.restrictLe m := by
      funext w; rw [Function.comp_apply, piExcState_zeroPad α l₀ (m + 1) m (by omega) w]
      congr 1; funext t; by_cases htm : t ≤ m <;>
        simp [zeroPad, htm, show t < m + 1 ↔ t ≤ m by omega, Preorder.restrictLe]
    change Measurable[Filtration.piLE (X := fun _ : ℕ ↦ ℕ × (Fin n → ℕ)) m] (piExcState α l₀ m)
    rw [heq]; exact (measurable_of_countable _).comp (comap_measurable _)
  have hstop := Adapted.isStoppingTime_hittingAfter (n := 1) hadapt (measurableSet_changeSet n)
  rw [show piExcDelta α l₀ = fun w ↦
      WithTop.untopD 0 (hittingAfter (piExcState α l₀) (changeSet n) 1 w) from funext fun w ↦
        piExcDelta_def α l₀ w]
  exact (measurable_of_countable (WithTop.untopD (0 : ℕ))).comp
    (hstop.measurable.mono hstop.measurableSpace_le le_rfl)

private def IsValidExcSeg {n : ℕ} (α : FullState n)
    (seg : Σ T : ℕ, (Fin (T + 1) → FullState n)) : Prop :=
  ∃ l₀ : Fin n, 1 ≤ seg.1 ∧ seg.2 0 = α ∧
    (∀ (m : ℕ) (hm1 : 1 ≤ m) (hmT : m < seg.1 + 1), (seg.2 ⟨m, hmT⟩).2 = l₀) ∧
    (∀ (m : ℕ) (hm1 : 1 ≤ m) (hmT : m < seg.1), seg.2 ⟨m, by omega⟩ ∉ changeSet n) ∧
    seg.2 ⟨seg.1, Nat.lt_succ_self _⟩ ∈ changeSet n

private lemma measurable_of_singleton_preimage {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [Countable β] (f : α → β) (hf : ∀ b, MeasurableSet (f ⁻¹' {b})) :
    Measurable f := fun S _ ↦ by
  rw [← Set.biUnion_of_singleton S, Set.preimage_iUnion₂]
  exact MeasurableSet.biUnion (Set.to_countable S) fun p _ ↦ hf p

private lemma measurableSet_preimage_stoppedExcursion {n : ℕ}
    (seg : Σ T : ℕ, (Fin (T + 1) → FullState n)) :
    MeasurableSet
      ((fun ω : ℕ → FullState n ↦
        (⟨WithTop.untopD 0 (tau0 n ω), fun j ↦ ω j.1⟩ :
          Σ T : ℕ, (Fin (T + 1) → FullState n))) ⁻¹' {seg}) := by
  rcases seg with ⟨T, wL⟩
  have hpre : (fun ω : ℕ → FullState n ↦
        (⟨WithTop.untopD 0 (tau0 n ω), fun j ↦ ω j.1⟩ :
          Σ T : ℕ, (Fin (T + 1) → FullState n))) ⁻¹' {⟨T, wL⟩} =
      {ω : ℕ → FullState n | WithTop.untopD 0 (tau0 n ω) = T} ∩
        (fun ω (j : Fin (T + 1)) ↦ ω j.1) ⁻¹' {wL} := by
    ext ω; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff,
      Set.mem_ofPred_eq, Sigma.mk.inj_iff]
    refine ⟨fun ⟨hT, hw⟩ ↦ ⟨hT, ?_⟩, fun ⟨hT, hw⟩ ↦ ⟨hT, ?_⟩⟩ <;> (subst hT; simpa using hw)
  have htau_meas : Measurable (fun ω : ℕ → FullState n ↦ WithTop.untopD 0 (tau0 n ω)) :=
    (measurable_of_countable (WithTop.untopD (0 : ℕ))).comp
      ((isStoppingTime_tau0 n).measurable.mono (isStoppingTime_tau0 n).measurableSpace_le le_rfl)
  rw [hpre]; exact (htau_meas (measurableSet_singleton T)).inter
    ((by fun_prop : Measurable (fun ω : ℕ → FullState n ↦ fun j : Fin (T + 1) ↦ ω j.1))
      (measurableSet_singleton wL))

private lemma measurableSet_preimage_excSeg {n : ℕ} (α : FullState n)
    (seg : Σ T : ℕ, (Fin (T + 1) → FullState n)) :
    MeasurableSet
      ((fun p : Fin n × ExcOmega n ↦
        (⟨piExcDelta α p.1 p.2, fun j ↦ piExcState α p.1 j.1 p.2⟩ :
          Σ T : ℕ, (Fin (T + 1) → FullState n))) ⁻¹' {seg}) := by
  rcases seg with ⟨T, wL⟩
  have hpre : (fun p : Fin n × ExcOmega n ↦
        (⟨piExcDelta α p.1 p.2, fun j ↦ piExcState α p.1 j.1 p.2⟩ :
          Σ T : ℕ, (Fin (T + 1) → FullState n))) ⁻¹' {⟨T, wL⟩} =
      {p : Fin n × ExcOmega n | piExcDelta α p.1 p.2 = T} ∩
        {p : Fin n × ExcOmega n | ∀ j : Fin (T + 1), piExcState α p.1 j.1 p.2 = wL j} := by
    ext ⟨l', w⟩; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff,
      Set.mem_ofPred_eq, Sigma.mk.inj_iff]
    refine ⟨fun ⟨hD, hw⟩ ↦ ⟨hD, fun j ↦ ?_⟩, fun ⟨hD, hw⟩ ↦ ⟨hD, ?_⟩⟩
    · subst hD; exact congrFun (eq_of_heq hw) j
    · subst hD; exact heq_of_eq (funext hw)
  have hdel_meas : Measurable (fun p : Fin n × ExcOmega n ↦ piExcDelta α p.1 p.2) :=
    fun U _ ↦ by
      rw [show (fun p : Fin n × ExcOmega n ↦ piExcDelta α p.1 p.2) ⁻¹' U =
          ⋃ l₀ : Fin n, ({l₀} : Set (Fin n)) ×ˢ (piExcDelta α l₀ ⁻¹' U) by ext ⟨_, _⟩; simp]
      exact MeasurableSet.iUnion fun l₀ ↦
        (measurableSet_singleton l₀).prod (measurable_piExcDelta α l₀ trivial)
  have hst_meas : MeasurableSet
      {p : Fin n × ExcOmega n | ∀ j : Fin (T + 1), piExcState α p.1 j.1 p.2 = wL j} := by
    rw [show {p : Fin n × ExcOmega n | ∀ j : Fin (T + 1), piExcState α p.1 j.1 p.2 = wL j} =
        ⋂ j : Fin (T + 1), ⋃ l₀ : Fin n,
          ({l₀} : Set (Fin n)) ×ˢ {w : ExcOmega n | piExcState α l₀ j.1 w = wL j} by
        ext ⟨_, _⟩; simp]
    refine MeasurableSet.iInter fun j ↦ MeasurableSet.iUnion fun l₀ ↦
      (measurableSet_singleton l₀).prod ?_
    have hdep : {w : ExcOmega n | piExcState α l₀ j.1 w = wL j} =
        (fun w : ExcOmega n ↦ fun r : Fin (j.1 + 1) ↦ w r.1) ⁻¹'
          {v | piExcState α l₀ j.1
            (fun t ↦ if ht : t < j.1 + 1 then v ⟨t, ht⟩ else (0, fun _ ↦ 0)) = wL j} := by
      ext w; simp only [Set.mem_ofPred_eq, Set.mem_preimage]
      rw [piExcState_zeroPad α l₀ (j.1 + 1) j.1 (by omega) w]; rfl
    rw [hdep]; exact (measurable_pi_iff.mpr fun r ↦ measurable_pi_apply r.1)
      (Set.to_countable _).measurableSet
  rw [hpre]; exact (hdel_meas (measurableSet_singleton T)).inter hst_meas

/-- Exact distributional bridge: under $\mathbb{P}_\alpha$, the stopped excursion
$(X(0), X(1), \dots, X(\tau_0))$ has the same law as drawing $l_0 \sim \mathrm{liKernel}(\alpha)$
independently of $w \sim \mathbb{P}_{\mathrm{exc}}$ and forming
$(\alpha, X^{\mathrm{exc}}_1(\alpha, l_0, w), \dots,
X^{\mathrm{exc}}_{\Delta}(\alpha, l_0, w))$. -/
theorem piPathLaw_map_stoppedExcursion {n smax : ℕ} (hn : 2 ≤ n)
    (νA : Measure ℕ) (νS : Fin n → Measure ℕ)
    [IsProbabilityMeasure νA] [∀ i, IsProbabilityMeasure (νS i)]
    (hS_supp : ∀ i, ∀ᵐ s ∂(νS i), 1 ≤ s ∧ s ≤ smax) (α : FullState n) :
    (piPathLaw νA νS α).map
        (fun ω : ℕ → FullState n ↦
          (⟨WithTop.untopD 0 (tau0 n ω), fun j ↦ ω j.1⟩ :
            Σ T : ℕ, (Fin (T + 1) → FullState n))) =
      ((liKernel α).prod (excLaw νA νS)).map
        (fun p : Fin n × ExcOmega n ↦
          (⟨piExcDelta α p.1 p.2, fun j ↦ piExcState α p.1 j.1 p.2⟩ :
            Σ T : ℕ, (Fin (T + 1) → FullState n))) := by
  let f1 : (ℕ → FullState n) → Σ T : ℕ, (Fin (T + 1) → FullState n) :=
    fun ω ↦ ⟨WithTop.untopD 0 (tau0 n ω), fun j ↦ ω j.1⟩
  let f2 : Fin n × ExcOmega n → Σ T : ℕ, (Fin (T + 1) → FullState n) :=
    fun p ↦ ⟨piExcDelta α p.1 p.2, fun j ↦ piExcState α p.1 j.1 p.2⟩
  have h_ae1 : ∀ᵐ ω ∂(piPathLaw νA νS α), IsValidExcSeg α (f1 ω) := by
    have h0 := TauCeti.Probability.markovChainLaw_dirac_ae_apply_zero (piFullKernel νA νS) α
    rw [← piPathLaw_def] at h0
    filter_upwards [h0, ae_isValidPIPath_piPathLaw νA νS hS_supp α] with ω hω0 hω
    exact ⟨(ω 1).2, one_le_untopD_tau0_of_isValidPIPath hn hω, hω0,
      fun m hm1 hmT ↦ snd_eq_snd_one_of_le_tau0 hω hm1 (by omega),
      fun m hm1 hmT ↦ lt_tau0_notMem hm1 hmT le_rfl,
      stoppedValue_tau0_mem_changeSet_of_isValidPIPath hn hω⟩
  have h_ae2 : ∀ᵐ p ∂((liKernel α).prod (excLaw νA νS)), IsValidExcSeg α (f2 p) := by
    have hw := (Measure.quasiMeasurePreserving_snd
      (μ := liKernel α) (ν := excLaw νA νS)).ae (ae_service_pos_excLaw νA νS hS_supp)
    filter_upwards [hw] with ⟨l₀, w⟩ hpos
    refine ⟨l₀, (piExcDelta_bounds_of_pos hn α l₀ hpos).1, rfl,
      fun m hm1 _ ↦ snd_piExcState_of_pos α l₀ hm1 w, fun m hm1 hmD ↦ ?_,
      piExcState_piExcDelta_mem_changeSet hn α l₀ hpos⟩
    dsimp only [f2] at hmD ⊢
    refine MeasureTheory.notMem_of_lt_hittingAfter (u := piExcState α l₀) ?_ hm1
    cases hh : hittingAfter (piExcState α l₀) (changeSet n) 1 w with
    | top => exact WithTop.coe_lt_top m
    | coe d => rw [piExcDelta_def, hh, WithTop.untopD_coe] at hmD; exact WithTop.coe_lt_coe.mpr hmD
  have hf1 : Measurable f1 :=
    measurable_of_singleton_preimage f1 measurableSet_preimage_stoppedExcursion
  have hf2 : Measurable f2 :=
    measurable_of_singleton_preimage f2 (measurableSet_preimage_excSeg α)
  ext s hs; rw [Measure.map_apply hf1 hs, Measure.map_apply hf2 hs]
  conv_lhs => rw [← Set.biUnion_of_singleton s, Set.preimage_iUnion₂]
  conv_rhs => rw [← Set.biUnion_of_singleton s, Set.preimage_iUnion₂]
  rw [measure_biUnion (f := fun p ↦ f1 ⁻¹' {p}) (Set.to_countable s)
      (fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (h1.symm.trans h2))
      (fun p _ ↦ measurableSet_preimage_stoppedExcursion p),
    measure_biUnion (f := fun p ↦ f2 ⁻¹' {p}) (Set.to_countable s)
      (fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (h1.symm.trans h2))
      (fun p _ ↦ measurableSet_preimage_excSeg α p)]
  refine tsum_congr fun ⟨⟨T, wL⟩, _⟩ ↦ ?_
  by_cases hL : IsValidExcSeg α ⟨T, wL⟩
  · obtain ⟨l₀, hT1, hL0_eq, hsnd, hnot, hmemT⟩ := hL
    dsimp only at hT1 hL0_eq hsnd hnot hmemT
    have hl₀_eq : (wL ⟨1, by omega⟩).2 = l₀ := hsnd 1 le_rfl (by omega)
    let E : ℕ → Set (ℕ × (Fin n → ℕ)) := fun m ↦ if hm : m < T then
      {q : ℕ × (Fin n → ℕ) | piStep (wL ⟨m, by omega⟩).1 l₀ q.1 q.2 = wL ⟨m + 1, by omega⟩}
      else Set.univ
    have hpre1 : f1 ⁻¹' {⟨T, wL⟩} = (fun ω (j : Fin (T + 1)) ↦ ω j.1) ⁻¹' {wL} := by
      ext ω; simp only [f1, Set.mem_preimage, Set.mem_singleton_iff, Sigma.mk.inj_iff]
      refine ⟨fun ⟨hT, hw⟩ ↦ by subst hT; simpa using hw, fun h ↦ ?_⟩
      have htau : tau0 n ω = (T : WithTop ℕ) := by
        rw [tau0_def, hittingAfter_eq_coe_iff]
        refine ⟨hT1, by rw [congrFun h ⟨T, Nat.lt_succ_self T⟩]; exact hmemT, fun r hr1 hrt ↦ ?_⟩
        rw [congrFun h ⟨r, by omega⟩]; exact hnot r hr1 hrt
      have hT' : WithTop.untopD 0 (tau0 n ω) = T := by rw [htau]; rfl
      refine ⟨hT', ?_⟩; subst hT'; simpa using h
    have hpre2 : f2 ⁻¹' {⟨T, wL⟩} =
        ({l₀} : Set (Fin n)) ×ˢ ((Finset.range T : Set ℕ).pi E) := by
      ext ⟨l', w⟩; simp only [f2, Set.mem_preimage, Set.mem_singleton_iff, Sigma.mk.inj_iff,
        Set.mem_prod, Set.mem_pi, Finset.mem_coe, Finset.mem_range]
      constructor
      · rintro ⟨hD, hw⟩
        have hget : ∀ m (hm : m < T + 1), piExcState α l' m w = wL ⟨m, hm⟩ := fun m hm ↦ by
          subst hD; exact congrFun (eq_of_heq hw) ⟨m, hm⟩
        have hl' : l' = l₀ := by
          have hs1 : (piExcState α l' 1 w).2 = l' := snd_piExcState_of_pos α l' le_rfl w
          rw [hget 1 (by omega), hl₀_eq] at hs1; exact hs1.symm
        subst hl'; refine ⟨rfl, fun m hmT ↦ ?_⟩
        simp only [E, hmT, ↓reduceDIte, Set.mem_ofPred_eq]
        rw [← hget m (by omega), ← hget (m + 1) (by omega), piExcState_succ]
      · rintro ⟨hl', hwE⟩
        have hstep : ∀ m (hm : m < T + 1), piExcState α l₀ m w = wL ⟨m, hm⟩ := by
          intro m; induction m with
          | zero => exact fun _ ↦ hL0_eq.symm
          | succ m ih =>
            intro hm1; have hmT : m < T := by omega
            have hE := hwE m hmT; simp only [E, hmT, ↓reduceDIte, Set.mem_ofPred_eq] at hE
            rw [piExcState_succ, ih (by omega), hE]
        have heq : hittingAfter (piExcState α l₀) (changeSet n) 1 w = (T : WithTop ℕ) := by
          rw [hittingAfter_eq_coe_iff]
          refine ⟨hT1, by rw [hstep T (Nat.lt_succ_self T)]; exact hmemT, fun r hr1 hrt ↦ ?_⟩
          rw [hstep r (by omega)]; exact hnot r hr1 hrt
        have hdel : piExcDelta α l₀ w = T := by rw [piExcDelta_def, heq]; rfl
        subst hl'; refine ⟨hdel, ?_⟩
        rw [hdel]; exact heq_of_eq (funext fun j ↦ hstep j.1 j.2)
    rw [hpre1, ← Measure.map_apply (by fun_prop) (measurableSet_singleton wL), piPathLaw_def,
      TauCeti.Probability.markovChainLaw_map_prefix_apply_singleton
        (Measure.dirac α) (piFullKernel νA νS) T wL,
      Measure.dirac_apply' _ (measurableSet_singleton _)]
    have hwL0 : wL 0 = α := hL0_eq
    simp only [hwL0, Set.mem_singleton_iff, Set.indicator_of_mem, Pi.one_apply, one_mul]
    rw [hpre2, Measure.prod_prod, excLaw_def, Measure.infinitePi_pi
      (fun _ : ℕ ↦ slotNoiseMeasure νA νS) (fun _ _ ↦ (Set.to_countable _).measurableSet)]
    obtain ⟨T', rfl⟩ : ∃ T', T = T' + 1 := ⟨T - 1, by omega⟩
    rw [Fin.prod_univ_succ, Finset.prod_range_succ']
    have hw0_eq : wL (Fin.castSucc 0) = α := hL0_eq
    have hw0' : wL ⟨0, by omega⟩ = α := hL0_eq
    have hstep0 : piFullKernel νA νS (wL (Fin.castSucc 0)) {wL (Fin.succ 0)} =
        liKernel α {l₀} * slotNoiseMeasure νA νS (E 0) := by
      have hw1 : wL (Fin.succ 0) = wL ⟨1, by omega⟩ := rfl
      rw [hw0_eq, hw1, piFullKernel_apply_singleton_of_snd_eq, hl₀_eq]
      simp only [E, show 0 < T' + 1 by omega, ↓reduceDIte, hw0']
    have hsteps : ∀ m : Fin T',
        piFullKernel νA νS (wL m.succ.castSucc) {wL m.succ.succ} =
          slotNoiseMeasure νA νS (E (m.1 + 1)) := fun m ↦ by
      have hmc : wL m.succ.castSucc = wL ⟨m.1 + 1, by omega⟩ := rfl
      have hms : wL m.succ.succ = wL ⟨m.1 + 2, by omega⟩ := rfl
      rw [hmc, hms, piFullKernel_apply_singleton_of_snd_eq]
      have hm1 : (wL ⟨m.1 + 1, by omega⟩).2 = l₀ := hsnd (m.1 + 1) (by omega) (by omega)
      have hm2 : (wL ⟨m.1 + 2, by omega⟩).2 = l₀ := hsnd (m.1 + 2) (by omega) (by omega)
      have hli1 : liKernel (wL ⟨m.1 + 1, by omega⟩) {(wL ⟨m.1 + 2, by omega⟩).2} = 1 := by
        rw [hm2, ← hm1]
        exact liKernel_apply_singleton_eq_one_of_notMem_changeSet
          (hnot (m.1 + 1) (by omega) (by omega))
      rw [hli1, one_mul, hm2]; simp [E]
    rw [hstep0, Finset.prod_congr rfl (fun m _ ↦ hsteps m), ← Fin.prod_univ_eq_prod_range]; ring
  · rw [measure_mono_null (t := {ω | ¬ IsValidExcSeg α (f1 ω)}) (fun ω hω hv ↦ by
        simp only [Set.mem_preimage, Set.mem_singleton_iff] at hω; exact hL (hω ▸ hv)) h_ae1,
      measure_mono_null (t := {p | ¬ IsValidExcSeg α (f2 p)}) (fun p hp hv ↦ by
        simp only [Set.mem_preimage, Set.mem_singleton_iff] at hp; exact hL (hp ▸ hv)) h_ae2]

private lemma piExcDelta_lt_iff_of_ne_top {n : ℕ} (α : FullState n) (l₀ : Fin n)
    {w : ExcOmega n}
    (hne : hittingAfter (piExcState α l₀) (changeSet n) 1 w ≠ ⊤) (m : ℕ) :
    m < piExcDelta α l₀ w ↔ ∀ r ∈ Finset.Icc 1 m, piExcState α l₀ r w ∉ changeSet n := by
  cases hh : hittingAfter (piExcState α l₀) (changeSet n) 1 w with
  | top => exact absurd hh hne
  | coe d =>
    rw [piExcDelta_def, hh, WithTop.untopD_coe]
    rw [← not_le]
    have hle_iff := MeasureTheory.hittingAfter_le_iff
      (u := piExcState α l₀) (s := changeSet n) (n := 1) (ω := w) (i := m)
    rw [hh] at hle_iff; simp only [WithTop.coe_le_coe] at hle_iff; rw [hle_iff]; simp

private lemma indepFun_eval_prefix_excLaw {n : ℕ} (νA : Measure ℕ) (νS : Fin n → Measure ℕ)
    [IsProbabilityMeasure νA] [∀ i, IsProbabilityMeasure (νS i)] (m : ℕ) :
    IndepFun (fun w : ExcOmega n ↦ w m) (fun w : ExcOmega n ↦ fun r : Fin m ↦ w r.1)
      (excLaw νA νS) := by
  have hiind : iIndepFun (fun k (w : ExcOmega n) ↦ w k) (excLaw νA νS) := by
    rw [excLaw_def]
    exact iIndepFun_infinitePi (P := fun _ : ℕ ↦ slotNoiseMeasure νA νS)
      (X := fun _ p ↦ p) (fun _ ↦ measurable_id)
  have hfin :=
    hiind.indepFun_finset {m} (Finset.range m) (by simp) (fun k ↦ measurable_pi_apply k)
  exact hfin.comp (measurable_pi_apply (⟨m, Finset.mem_singleton_self m⟩ : ({m} : Finset ℕ)))
    (measurable_pi_iff.mpr fun (r : Fin m) ↦
      measurable_pi_apply (⟨r.1, Finset.mem_range.mpr r.2⟩ : (Finset.range m : Finset ℕ)))

/-- Wald-type service sum identity: for every server $i \in [n]$ (in particular $i \neq l_0$),
the expected total potential service at server $i$ over a single excursion equals
$\mu_i \mathbb{E}[\Delta(\alpha, l_0)]$. -/
theorem integral_sum_service_piExcDelta {n smax : ℕ} (hn : 2 ≤ n)
    (νA : Measure ℕ) (νS : Fin n → Measure ℕ)
    [IsProbabilityMeasure νA] [∀ j, IsProbabilityMeasure (νS j)]
    (hS_supp : ∀ j, ∀ᵐ s ∂(νS j), 1 ≤ s ∧ s ≤ smax)
    (α : FullState n) (l₀ i : Fin n) :
    ∫ w, (∑ m ∈ Finset.range (piExcDelta α l₀ w), ((w m).2 i : ℝ)) ∂(excLaw νA νS) =
      mu νS i * ∫ w, (piExcDelta α l₀ w : ℝ) ∂(excLaw νA νS) := by
  let M := max (minOtherQueue α.1 l₀) 1
  have hae_pos := ae_service_pos_excLaw νA νS hS_supp
  have hae_bdd : ∀ᵐ w ∂(excLaw νA νS), piExcDelta α l₀ w ≤ M := by
    filter_upwards [hae_pos] with w hw; exact (piExcDelta_bounds_of_pos hn α l₀ hw).2
  have hsum_eq : ∀ᵐ w ∂(excLaw νA νS),
      (∑ m ∈ Finset.range (piExcDelta α l₀ w), ((w m).2 i : ℝ)) =
        ∑ m ∈ Finset.range M,
          ((w m).2 i : ℝ) * (if m < piExcDelta α l₀ w then (1 : ℝ) else 0) := by
    filter_upwards [hae_bdd] with w hw
    rw [← Finset.sum_subset (Finset.range_mono hw)]
    · exact Finset.sum_congr rfl fun m hm ↦ by simp [Finset.mem_range.mp hm]
    · intro m _ hm_not
      simp [show ¬ m < piExcDelta α l₀ w by rw [Finset.mem_range] at hm_not; omega]
  have hdel_eq : ∀ᵐ w ∂(excLaw νA νS), (piExcDelta α l₀ w : ℝ) =
      ∑ m ∈ Finset.range M, (if m < piExcDelta α l₀ w then (1 : ℝ) else 0) := by
    filter_upwards [hae_bdd] with w hw
    have hfeq : Finset.filter (fun m ↦ m < piExcDelta α l₀ w) (Finset.range M) =
        Finset.range (piExcDelta α l₀ w) := by
      ext m; simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [Finset.sum_boole, hfeq, Finset.card_range]
  have hmeas_s : ∀ m : ℕ, Measurable (fun w : ExcOmega n ↦ ((w m).2 i : ℝ)) := fun m ↦
    (measurable_of_countable fun p : ℕ × (Fin n → ℕ) ↦ (p.2 i : ℝ)).comp (measurable_pi_apply m)
  have hmeas_ind : ∀ m : ℕ,
      Measurable (fun w : ExcOmega n ↦ if m < piExcDelta α l₀ w then (1 : ℝ) else 0) := fun m ↦
    Measurable.ite (measurableSet_lt measurable_const (measurable_piExcDelta α l₀))
      measurable_const measurable_const
  have hint_s : ∀ m : ℕ, Integrable (fun w : ExcOmega n ↦ ((w m).2 i : ℝ)) (excLaw νA νS) :=
    fun m ↦ (integrable_const (smax : ℝ)).mono' (hmeas_s m).aestronglyMeasurable <| by
      filter_upwards [(measurePreserving_exc_service νA νS m i).quasiMeasurePreserving.ae
        (hS_supp i)] with w hw
      rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]; exact Nat.cast_le.mpr hw.2
  have hint_ind : ∀ m : ℕ,
      Integrable (fun w : ExcOmega n ↦ if m < piExcDelta α l₀ w then (1 : ℝ) else 0)
        (excLaw νA νS) := fun m ↦
    (integrable_const (1 : ℝ)).mono' (hmeas_ind m).aestronglyMeasurable
      (Filter.Eventually.of_forall fun _ ↦ by split_ifs <;> simp)
  have hint_prod : ∀ m : ℕ, Integrable (fun w : ExcOmega n ↦
      ((w m).2 i : ℝ) * (if m < piExcDelta α l₀ w then (1 : ℝ) else 0)) (excLaw νA νS) :=
    fun m ↦ (hint_s m).mono' ((hmeas_s m).mul (hmeas_ind m)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun w ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
        exact mul_le_of_le_one_right (Nat.cast_nonneg _) (by split_ifs <;> simp))
  have hterm : ∀ m : ℕ,
      ∫ w, ((w m).2 i : ℝ) * (if m < piExcDelta α l₀ w then (1 : ℝ) else 0) ∂(excLaw νA νS) =
        mu νS i * ∫ w, (if m < piExcDelta α l₀ w then (1 : ℝ) else 0) ∂(excLaw νA νS) :=
    fun m ↦ by
      let S_m : Set (Fin m → ℕ × (Fin n → ℕ)) := {v | ∀ r ∈ Finset.Icc 1 m,
        piExcState α l₀ r (zeroPad m fun t ↦ if ht : t < m then v ⟨t, ht⟩ else (0, fun _ ↦ 0)) ∉
          changeSet n}
      have hae_ind_eq :
          (fun w : ExcOmega n ↦ if m < piExcDelta α l₀ w then (1 : ℝ) else 0) =ᵐ[excLaw νA νS]
            fun w : ExcOmega n ↦ S_m.indicator (fun _ ↦ (1 : ℝ)) (fun k : Fin m ↦ w k.1) := by
        filter_upwards [hae_pos] with w hw
        have hne := (hittingAfter_piExcState_ne_top hn α l₀ hw).1
        have hpad : zeroPad m (fun t ↦ if ht : t < m then w t else (0, fun _ ↦ 0)) =
            zeroPad m w := by funext t; by_cases htm : t < m <;> simp [zeroPad, htm]
        have hmem_iff : m < piExcDelta α l₀ w ↔ (fun k : Fin m ↦ w k.1) ∈ S_m := by
          rw [piExcDelta_lt_iff_of_ne_top α l₀ hne m]
          exact forall₂_congr fun r hr ↦ by
            rw [hpad, ← piExcState_zeroPad α l₀ m r (Finset.mem_Icc.mp hr).2 w]
        by_cases hm : m < piExcDelta α l₀ w
        · simp [hm, hmem_iff.mp hm]
        · simp [hm, show (fun k : Fin m ↦ w k.1) ∉ S_m from fun h ↦ hm (hmem_iff.mpr h)]
      have hae_mul_eq : (fun w : ExcOmega n ↦
          ((w m).2 i : ℝ) * (if m < piExcDelta α l₀ w then (1 : ℝ) else 0)) =ᵐ[excLaw νA νS]
          fun w : ExcOmega n ↦
            ((w m).2 i : ℝ) * S_m.indicator (fun _ ↦ (1 : ℝ)) (fun k : Fin m ↦ w k.1) := by
        filter_upwards [hae_ind_eq] with w hw; rw [hw]
      have hindep : IndepFun (fun w : ExcOmega n ↦ ((w m).2 i : ℝ))
          (fun w : ExcOmega n ↦ S_m.indicator (fun _ ↦ (1 : ℝ)) (fun k : Fin m ↦ w k.1))
          (excLaw νA νS) :=
        (indepFun_eval_prefix_excLaw νA νS m).comp
          (measurable_of_countable fun p : ℕ × (Fin n → ℕ) ↦ (p.2 i : ℝ))
          (measurable_of_countable (S_m.indicator (fun _ ↦ (1 : ℝ))))
      have hint_slot : ∫ w : ExcOmega n, ((w m).2 i : ℝ) ∂(excLaw νA νS) = mu νS i := by
        have hmp := measurePreserving_exc_service νA νS m i
        rw [mu_def, ← hmp.map_eq, MeasureTheory.integral_map hmp.measurable.aemeasurable
          (measurable_of_countable _).aestronglyMeasurable]
      rw [integral_congr_ae hae_mul_eq, hindep.integral_fun_mul_eq_mul_integral
          (hmeas_s m).aestronglyMeasurable
          ((measurable_of_countable (S_m.indicator (fun _ ↦ (1 : ℝ)))).comp
            (measurable_pi_iff.mpr fun k ↦ measurable_pi_apply k.1)).aestronglyMeasurable,
        hint_slot, ← integral_congr_ae hae_ind_eq]
  rw [integral_congr_ae hsum_eq, integral_congr_ae hdel_eq,
    MeasureTheory.integral_finsetSum _ (fun m _ ↦ hint_prod m),
    MeasureTheory.integral_finsetSum _ (fun m _ ↦ hint_ind m), Finset.mul_sum]
  exact Finset.sum_congr rfl fun m _ ↦ hterm m

private lemma indepFun_other_self_slot {n : ℕ} (νA : Measure ℕ) (νS : Fin n → Measure ℕ)
    [IsProbabilityMeasure νA] [∀ i, IsProbabilityMeasure (νS i)] (l₀ : Fin n) :
    IndepFun (fun p : ℕ × (Fin n → ℕ) ↦ (fun j : {j : Fin n // j ≠ l₀} ↦ p.2 j.1))
      (fun p : ℕ × (Fin n → ℕ) ↦ (p.1, p.2 l₀)) (slotNoiseMeasure νA νS) := by
  let f : ℕ × (Fin n → ℕ) → ({j : Fin n // j ≠ l₀} → ℕ) × (ℕ × ℕ) :=
    fun p ↦ (fun j ↦ p.2 j.1, (p.1, p.2 l₀))
  rw [ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map
    (measurable_of_countable _).aemeasurable (measurable_of_countable _).aemeasurable]
  change (slotNoiseMeasure νA νS).map f =
    ((slotNoiseMeasure νA νS).map (fun p ↦ (f p).1)).prod
      ((slotNoiseMeasure νA νS).map (fun p ↦ (f p).2))
  rw [Measure.ext_iff_singleton]; rintro ⟨u, a, b⟩
  let q : Fin n → ℕ := fun i ↦ if hi : i ≠ l₀ then u ⟨i, hi⟩ else b
  have hpre : f ⁻¹' {(u, (a, b))} = {(a, q)} := by
    ext ⟨a', q'⟩; simp only [f, Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq]
    refine ⟨fun ⟨hu, ha, hb⟩ ↦ ⟨ha, funext fun i ↦ ?_⟩, fun ⟨ha, hq⟩ ↦ ?_⟩
    · by_cases hi : i ≠ l₀
      · simp [q, hi, ← congrFun hu ⟨i, hi⟩]
      · rw [not_ne_iff.mp hi, hb]; simp [q]
    · subst ha; subst hq; exact ⟨funext fun j ↦ by simp [q, j.2], rfl, by simp [q]⟩
  have h1_pre : (fun p : ℕ × (Fin n → ℕ) ↦ (f p).1) ⁻¹' {u} =
      Set.univ ×ˢ Set.pi Set.univ fun i ↦ if hi : i ≠ l₀ then {u ⟨i, hi⟩} else Set.univ := by
    ext ⟨_, q'⟩; simp only [f, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_prod,
      Set.mem_univ, Set.mem_pi, true_and, funext_iff]
    refine ⟨fun h i ↦ ?_, fun h ⟨i, hi⟩ ↦ ?_⟩
    · by_cases hi : i ≠ l₀
      · simp [hi, h ⟨i, hi⟩]
      · simp [hi]
    · simpa [hi] using h i
  have h2_pre : (fun p : ℕ × (Fin n → ℕ) ↦ (f p).2) ⁻¹' {(a, b)} =
      {a} ×ˢ Set.pi Set.univ fun i ↦ if i = l₀ then {b} else Set.univ := by
    ext ⟨_, q'⟩; simp only [f, Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq,
      Set.mem_prod, Set.mem_pi, Set.mem_univ, forall_const]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun i ↦ by by_cases hi : i = l₀ <;> simp [hi, h2]⟩,
      fun ⟨h1, h2⟩ ↦ ⟨h1, by simpa using h2 l₀⟩⟩
  rw [Measure.map_apply (measurable_of_countable f) (measurableSet_singleton _), hpre,
    slotNoiseMeasure_singleton, ← Set.singleton_prod_singleton, Measure.prod_prod,
    Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _),
    Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _),
    h1_pre, h2_pre, slotNoiseMeasure_def, Measure.prod_prod, Measure.prod_prod,
    measure_univ, one_mul, Measure.pi_pi, Measure.pi_pi]
  have hp1 : (∏ i : Fin n, νS i (if hi : i ≠ l₀ then {u ⟨i, hi⟩} else Set.univ)) =
      ∏ i ∈ Finset.univ.erase l₀, νS i {q i} := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l₀)]
    simp only [ne_eq, not_true_eq_false, ↓reduceDIte, measure_univ, one_mul]
    exact Finset.prod_congr rfl fun i hi ↦ by simp [q, (Finset.mem_erase.mp hi).1]
  have hp2 : (∏ i : Fin n, νS i (if i = l₀ then {b} else Set.univ)) = νS l₀ {q l₀} := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l₀)]
    simp only [↓reduceIte]
    rw [Finset.prod_eq_one (fun i hi ↦ by simp [(Finset.mem_erase.mp hi).1]), mul_one]
    simp [q]
  rw [hp1, hp2, ← Finset.mul_prod_erase Finset.univ (fun i ↦ νS i {q i}) (Finset.mem_univ l₀)]
  ring

/-- Independence of the excursion duration $\Delta(\alpha, l_0, w)$ from server $l_0$'s own
innovations $(a(m+1), s_{l_0}(m+1))_{m \ge 0}$. -/
theorem indepFun_piExcDelta_selfInnovations {n : ℕ}
    (νA : Measure ℕ) (νS : Fin n → Measure ℕ)
    [IsProbabilityMeasure νA] [∀ i, IsProbabilityMeasure (νS i)]
    (α : FullState n) (l₀ : Fin n) :
    IndepFun (piExcDelta α l₀) (fun w m ↦ ((w m).1, (w m).2 l₀)) (excLaw νA νS) := by
  let S_other := {j : Fin n // j ≠ l₀} → ℕ
  let lift : (ℕ → S_other) → ExcOmega n :=
    fun u m ↦ (0, fun i ↦ if hi : i ≠ l₀ then u m ⟨i, hi⟩ else 0)
  have hlift_meas : Measurable lift :=
    measurable_pi_iff.mpr fun m ↦ measurable_const.prodMk <| measurable_pi_iff.mpr fun i ↦ by
      split_ifs with hi
      · exact (measurable_pi_apply (⟨i, hi⟩ : {j : Fin n // j ≠ l₀})).comp (measurable_pi_apply m)
      · exact measurable_const
  let otherProj : ExcOmega n → ℕ → S_other := fun w m j ↦ (w m).2 j.1
  let selfProj : ExcOmega n → ℕ → ℕ × ℕ := fun w m ↦ ((w m).1, (w m).2 l₀)
  have hfactor : piExcDelta α l₀ = (piExcDelta α l₀ ∘ lift) ∘ otherProj := by
    funext w
    have hmem_eq : ∀ m : ℕ, (piExcState α l₀ m w ∈ changeSet n) ↔
        (piExcState α l₀ m (lift (otherProj w)) ∈ changeSet n) := fun m ↦ by
      cases m with
      | zero => simp
      | succ m =>
        have hsum : ∀ i, i ≠ l₀ → ∑ r ∈ Finset.range (m + 1), (lift (otherProj w) r).2 i =
            ∑ r ∈ Finset.range (m + 1), (w r).2 i := fun i hi ↦
          Finset.sum_congr rfl fun r _ ↦ by simp [lift, otherProj, hi]
        simp only [mem_changeSet_iff, snd_piExcState_of_pos α l₀ (Nat.le_add_left 1 m)]
        refine exists_congr fun i ↦ and_congr_left fun hi ↦ ?_
        rw [fst_piExcState_of_ne α l₀ (m + 1) w hi,
          fst_piExcState_of_ne α l₀ (m + 1) (lift (otherProj w)) hi, hsum i hi]
    have hex_eq : (∃ j, 1 ≤ j ∧ piExcState α l₀ j w ∈ changeSet n) ↔
        (∃ j, 1 ≤ j ∧ piExcState α l₀ j (lift (otherProj w)) ∈ changeSet n) :=
      exists_congr fun j ↦ and_congr_right fun _ ↦ hmem_eq j
    simp only [Function.comp_def, piExcDelta_def, MeasureTheory.hittingAfter_def]
    split_ifs with h1 h2 h3
    · simp only [hmem_eq]
    · exact absurd (hex_eq.mp h1) h2
    · exact absurd (hex_eq.mpr h3) h1
    · rfl
  have hind : IndepFun otherProj selfProj (excLaw νA νS) := by
    let f₀ : ℕ × (Fin n → ℕ) → S_other × (ℕ × ℕ) := fun p ↦ (fun j ↦ p.2 j.1, (p.1, p.2 l₀))
    have hslot := indepFun_other_self_slot νA νS l₀
    rw [ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map
      (measurable_of_countable _).aemeasurable
      (measurable_of_countable _).aemeasurable] at hslot
    let ν₁ : Measure S_other := (slotNoiseMeasure νA νS).map (fun p ↦ (f₀ p).1)
    let ν₂ : Measure (ℕ × ℕ) := (slotNoiseMeasure νA νS).map (fun p ↦ (f₀ p).2)
    have hprod_law : (excLaw νA νS).map (fun w ↦ (otherProj w, selfProj w)) =
        (Measure.infinitePi (fun _ : ℕ ↦ ν₁)).prod (Measure.infinitePi (fun _ : ℕ ↦ ν₂)) := by
      have hcoord : (fun w ↦ (otherProj w, selfProj w)) =
          (fun g : ℕ → S_other × (ℕ × ℕ) ↦ (fun m ↦ (g m).1, fun m ↦ (g m).2)) ∘
            (fun w m ↦ f₀ (w m)) := rfl
      rw [hcoord, ← Measure.map_map (by fun_prop) (by fun_prop), excLaw_def,
        Measure.infinitePi_map_pi (fun _ : ℕ ↦ slotNoiseMeasure νA νS)
          (fun _ ↦ measurable_of_countable f₀)]
      simp_rw [show (slotNoiseMeasure νA νS).map f₀ = ν₁.prod ν₂ from hslot]
      refine (Measure.prod_eq_generateFrom
        (C := measurableCylinders (fun _ : ℕ ↦ S_other))
        (D := measurableCylinders (fun _ : ℕ ↦ ℕ × ℕ))
        generateFrom_measurableCylinders generateFrom_measurableCylinders
        isPiSystem_measurableCylinders isPiSystem_measurableCylinders
        ⟨fun _ ↦ Set.univ, fun _ ↦ univ_mem_measurableCylinders _, fun _ ↦ measure_lt_top _ _,
          iUnion_const _⟩
        ⟨fun _ ↦ Set.univ, fun _ ↦ univ_mem_measurableCylinders _, fun _ ↦ measure_lt_top _ _,
          iUnion_const _⟩ ?_).symm
      rintro _ hA _ hB
      obtain ⟨s, A, hA_m, rfl⟩ := (mem_measurableCylinders _).1 hA
      obtain ⟨t, B, hB_m, rfl⟩ := (mem_measurableCylinders _).1 hB
      let u : Finset ℕ := s ∪ t
      let A' : Set (↥u → S_other) :=
        Finset.restrict₂ (π := fun _ ↦ S_other) (Finset.subset_union_left (s₁ := s) (s₂ := t)) ⁻¹' A
      let B' : Set (↥u → ℕ × ℕ) :=
        Finset.restrict₂ (π := fun _ ↦ ℕ × ℕ) (Finset.subset_union_right (s₁ := s) (s₂ := t)) ⁻¹' B
      have hA'_m : MeasurableSet A' := hA_m.preimage (by fun_prop)
      have hB'_m : MeasurableSet B' := hB_m.preimage (by fun_prop)
      have huA : cylinder s A = cylinder (α := fun _ : ℕ ↦ S_other) u A' := by ext x; rfl
      have huB : cylinder t B = cylinder (α := fun _ : ℕ ↦ ℕ × ℕ) u B' := by ext x; rfl
      rw [Measure.map_apply (by fun_prop) (hA_m.cylinder.prod hB_m.cylinder), huA, huB,
        Measure.infinitePi_cylinder _ hA'_m, Measure.infinitePi_cylinder _ hB'_m]
      let e := MeasurableEquiv.arrowProdEquivProdArrow S_other (ℕ × ℕ) u
      have hpre : (fun g : ℕ → S_other × (ℕ × ℕ) ↦ (fun m ↦ (g m).1, fun m ↦ (g m).2)) ⁻¹'
          (cylinder (α := fun _ : ℕ ↦ S_other) u A' ×ˢ
            cylinder (α := fun _ : ℕ ↦ ℕ × ℕ) u B') =
          cylinder (α := fun _ : ℕ ↦ S_other × (ℕ × ℕ)) u (e ⁻¹' (A' ×ˢ B')) := rfl
      rw [hpre, Measure.infinitePi_cylinder _ ((hA'_m.prod hB'_m).preimage e.measurable),
        ← Measure.map_apply e.measurable (hA'_m.prod hB'_m),
        (MeasureTheory.measurePreserving_arrowProdEquivProdArrow
          S_other (ℕ × ℕ) u (fun _ ↦ ν₁) (fun _ ↦ ν₂)).map_eq, Measure.prod_prod]
    have hother_m : Measurable otherProj := measurable_pi_iff.mpr fun m ↦
      (measurable_of_countable fun p : ℕ × (Fin n → ℕ) ↦ (f₀ p).1).comp (measurable_pi_apply m)
    have hself_m : Measurable selfProj := measurable_pi_iff.mpr fun m ↦
      (measurable_of_countable fun p : ℕ × (Fin n → ℕ) ↦ (f₀ p).2).comp (measurable_pi_apply m)
    rw [ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map
      hother_m.aemeasurable hself_m.aemeasurable, hprod_law,
      show (excLaw νA νS).map otherProj = Measure.infinitePi (fun _ : ℕ ↦ ν₁) from by
        rw [excLaw_def]; exact Measure.infinitePi_map_pi _ fun _ ↦
          measurable_of_countable fun p : ℕ × (Fin n → ℕ) ↦ (f₀ p).1,
      show (excLaw νA νS).map selfProj = Measure.infinitePi (fun _ : ℕ ↦ ν₂) from by
        rw [excLaw_def]; exact Measure.infinitePi_map_pi _ fun _ ↦
          measurable_of_countable fun p : ℕ × (Fin n → ℕ) ↦ (f₀ p).2]
  rw [hfactor]
  exact hind.comp ((measurable_piExcDelta α l₀).comp hlift_meas) measurable_id

/-- Independence of the excursion duration $\Delta(\alpha, l_0, w)$ from server $l_0$'s own
queue increments $(a(m+1) - s_{l_0}(m+1))_{m \ge 0}$. -/
theorem indepFun_piExcDelta_netIncrement {n : ℕ}
    (νA : Measure ℕ) (νS : Fin n → Measure ℕ)
    [IsProbabilityMeasure νA] [∀ i, IsProbabilityMeasure (νS i)]
    (α : FullState n) (l₀ : Fin n) :
    IndepFun (piExcDelta α l₀) (fun w m ↦ ((w m).1 : ℝ) - ((w m).2 l₀ : ℝ)) (excLaw νA νS) := by
  have hcomp : (fun (w : ExcOmega n) (m : ℕ) ↦ ((w m).1 : ℝ) - ((w m).2 l₀ : ℝ)) =
      (fun (u : ℕ → ℕ × ℕ) (m : ℕ) ↦ ((u m).1 : ℝ) - ((u m).2 : ℝ)) ∘
        (fun (w : ExcOmega n) (m : ℕ) ↦ ((w m).1, (w m).2 l₀)) := rfl
  rw [hcomp]
  exact (indepFun_piExcDelta_selfInnovations νA νS α l₀).comp measurable_id
    (measurable_pi_iff.mpr fun m ↦ (measurable_of_countable
      fun p : ℕ × ℕ ↦ (p.1 : ℝ) - (p.2 : ℝ)).comp (measurable_pi_apply m))

end Papers.arxiv_2103_12140
