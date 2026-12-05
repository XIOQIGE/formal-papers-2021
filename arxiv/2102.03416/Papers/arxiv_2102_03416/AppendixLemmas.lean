module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. M. B. Nascimento, "Multiple Phase
   Transitions for an Infinite System of Spiking Neurons", arXiv:2102.03416,
   https://arxiv.org/abs/2102.03416, DOI: https://doi.org/10.1007/s10955-022-02931-5. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_03416.ProcessSurvival
public import PaperLib.Probability.ContactProcessPhaseTransition.PoissonMerge

import Mathlib.Data.Finsupp.Encodable
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Martingale.Convergence
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Appendix Lemmas: Leakage Monotonicity and Divergence on Global Survival

This module formalizes the two appendix lemmas of `main.tex`
together with the induced monotonicity of global and local survival probabilities in the leakage
parameter $\gamma \ge 0$.

## Main declarations

* `Papers.«arxiv-2102.03416».superposeLeakSample`,
  `Papers.«arxiv-2102.03416».measurePreserving_superposeLeakSample`,
  `Papers.«arxiv-2102.03416».ae_neuronProcess_superposeLeakSample_le`: measure-preserving
  superposition of leakage clocks yielding a pathwise monotone coupling ($0 < \gamma' < \gamma''$).
* `Papers.«arxiv-2102.03416».prob_totalPotential_ge_one_anti_gamma`,
  `Papers.«arxiv-2102.03416».lemma5_prob_ge_one_anti`,
  `Papers.«arxiv-2102.03416».probGlobalSurvival_anti_gamma`,
  `Papers.«arxiv-2102.03416».probLocalSurvival_anti_gamma`: anti-monotonicity in $\gamma$ of the
  survival probabilities (Lemma `\label{Lem5}` and Remark in `\label{SEC2}`).
* `Papers.«arxiv-2102.03416».prob_extinct_at_one_ge`,
  `Papers.«arxiv-2102.03416».ae_tendsto_totalPotential_atTop_on_globalSurvival`,
  `Papers.«arxiv-2102.03416».lemma1_ae_tendsto_totalPotential_atTop`: uniform unit-time
  extinction lower bound and almost-sure divergence $|\xi_t^\eta| \to \infty$ on the global
  survival event $\Omega_\infty$ for $\gamma > 0$ (Lemma `\label{Lem1}`).

## Source correspondence

* `main.tex`: Appendix `\label{AP1}`, Lemmas `\label{Lem5}` and
  `\label{Lem1}`, and the monotonicity remark in Section `\label{SEC2}`.

## Formalization notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Function Set SimpleGraph TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2102_03416

/-! ### Monotone coupling in the leakage parameter `γ` (Lemma 5) -/

section GammaMonotonicity

/-- Graphical clock superposition keeping all spiking clocks from `ω₁` and merging each leakage
clock `.inr (i, k)` of `ω₁` (weight `γ' / γ''`) with the independent clock `ω₂ (.inr (i, k))`. -/
def superposeLeakSample {V : Type*} (γ' γ'' : ℝ)
    (ω₁ ω₂ : NeuronClockSample V) : NeuronClockSample V
  | .inl i => ω₁ (.inl i)
  | .inr (i, k) => mergeStream (γ' / γ'') (ω₁ (.inr (i, k)), ω₂ (.inr (i, k)))

/-- Evaluation of `superposeLeakSample` on spiking clocks `.inl i`. -/
@[simp, grind =]
theorem superposeLeakSample_inl {V : Type*} (γ' γ'' : ℝ)
    (ω₁ ω₂ : NeuronClockSample V) (i : V) :
    superposeLeakSample γ' γ'' ω₁ ω₂ (.inl i) = ω₁ (.inl i) := by
  unfold superposeLeakSample; rfl

/-- Evaluation of `superposeLeakSample` on leakage clocks `.inr (i, k)`. -/
@[simp, grind =]
theorem superposeLeakSample_inr {V : Type*} (γ' γ'' : ℝ)
    (ω₁ ω₂ : NeuronClockSample V) (i : V) (k : ℕ) :
    superposeLeakSample γ' γ'' ω₁ ω₂ (.inr (i, k)) =
      mergeStream (γ' / γ'') (ω₁ (.inr (i, k)), ω₂ (.inr (i, k))) := by
  unfold superposeLeakSample; rfl

/-- Measurability of the graphical leakage superposition map. -/
theorem measurable_superposeLeakSample {V : Type*} (γ' γ'' : ℝ) :
    Measurable (fun z : NeuronClockSample V × NeuronClockSample V ↦
      superposeLeakSample γ' γ'' z.1 z.2) :=
  measurable_pi_iff.mpr fun c ↦ match c with
    | .inl i => (measurable_pi_apply (Sum.inl i)).comp measurable_fst
    | .inr (i, k) => (measurable_mergeStream _).comp
        (((measurable_pi_apply (Sum.inr (i, k))).comp measurable_fst).prodMk
          ((measurable_pi_apply (Sum.inr (i, k))).comp measurable_snd))

/-- For `0 < γ' < γ''`, `superposeLeakSample γ' γ''` preserves `neuronGraphicalMeasure V`. -/
theorem measurePreserving_superposeLeakSample {V : Type*} {γ' γ'' : ℝ}
    (hγ' : 0 < γ') (hγ : γ' < γ'') :
    MeasurePreserving
      (fun z : NeuronClockSample V × NeuronClockSample V ↦
        superposeLeakSample γ' γ'' z.1 z.2)
      ((neuronGraphicalMeasure V).prod (neuronGraphicalMeasure V))
      (neuronGraphicalMeasure V) where
  measurable := measurable_superposeLeakSample γ' γ''
  map_eq := by
    have hγ'' : 0 < γ'' := hγ'.trans hγ
    have hp0 : 0 < γ' / γ'' := div_pos hγ' hγ''
    have hp1 : γ' / γ'' < 1 := (div_lt_one hγ'').mpr hγ
    let μ := neuronGraphicalMeasure V
    refine Eq.trans ?_ (neuronGraphicalMeasure_def V).symm
    refine Measure.eq_infinitePi (fun _ : NeuronClockIndex V ↦ poissonStreamMeasure)
      fun s A hA ↦ ?_
    rw [Measure.map_apply (measurable_superposeLeakSample γ' γ'')
      (MeasurableSet.pi s.countable_toSet fun i _ ↦ hA i)]
    let f (i : NeuronClockIndex V) : (ℕ → ℝ) × (ℕ → ℝ) → (ℕ → ℝ) := match i with
      | .inl _ => Prod.fst
      | .inr _ => mergeStream (γ' / γ'')
    have hf_mp : ∀ i, MeasurePreserving (f i)
        (poissonStreamMeasure.prod poissonStreamMeasure) poissonStreamMeasure := fun i ↦ by
      cases i with
      | inl _ => exact MeasureTheory.measurePreserving_fst
      | inr _ => exact measurePreserving_mergeStream hp0 hp1
    let zip : NeuronClockSample V × NeuronClockSample V →
        NeuronClockIndex V → (ℕ → ℝ) × (ℕ → ℝ) := fun z i ↦ (z.1 i, z.2 i)
    have hzip_meas : Measurable zip :=
      measurable_pi_iff.mpr fun i ↦
        ((measurable_pi_apply i).comp measurable_fst).prodMk
          ((measurable_pi_apply i).comp measurable_snd)
    have hzip_mp : MeasurePreserving zip (μ.prod μ)
        (Measure.infinitePi fun _ : NeuronClockIndex V ↦
          poissonStreamMeasure.prod poissonStreamMeasure) := by
      refine ⟨hzip_meas, ?_⟩
      refine Measure.eq_infinitePi _ fun I B hB ↦ ?_
      rw [Measure.map_apply hzip_meas (MeasurableSet.pi I.countable_toSet fun i _ ↦ hB i)]
      let P2 := Measure.pi fun _ : I ↦ poissonStreamMeasure.prod poissonStreamMeasure
      let rI : NeuronClockSample V → (I → (ℕ → ℝ)) := fun ω i ↦ ω i.1
      have hrI_mp : MeasurePreserving rI μ (Measure.pi fun _ : I ↦ poissonStreamMeasure) := by
        refine ⟨measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1, ?_⟩
        refine (Measure.pi_eq fun E hE ↦ ?_).symm
        rw [Measure.map_apply (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1)
          (MeasurableSet.univ_pi hE)]
        classical
        let E' (i : NeuronClockIndex V) : Set (ℕ → ℝ) :=
          if hi : i ∈ I then E ⟨i, hi⟩ else Set.univ
        have hpre : rI ⁻¹' Set.univ.pi E = (I : Set (NeuronClockIndex V)).pi E' := by
          ext ω; simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left,
            Finset.mem_coe, rI, E']
          exact ⟨fun h i hi ↦ by simpa [hi] using h ⟨i, hi⟩,
            fun h i ↦ by simpa [i.2] using h i.1 i.2⟩
        rw [hpre, show μ = Measure.infinitePi fun _ ↦ poissonStreamMeasure from
          neuronGraphicalMeasure_def V, Measure.infinitePi_pi _ fun i hi ↦ by
            simp only [E', hi, ↓reduceDIte]; exact hE ⟨i, hi⟩]
        exact (Finset.prod_coe_sort I fun i ↦ poissonStreamMeasure (E' i)).symm.trans
          (Finset.prod_congr rfl fun i _ ↦ by simp [E', i.2])
      let swapI : (I → (ℕ → ℝ)) × (I → (ℕ → ℝ)) → I → (ℕ → ℝ) × (ℕ → ℝ) :=
        fun p i ↦ (p.1 i, p.2 i)
      have hswap_meas : Measurable swapI :=
        measurable_pi_iff.mpr fun i ↦
          ((measurable_pi_apply i).comp measurable_fst).prodMk
            ((measurable_pi_apply i).comp measurable_snd)
      have hswap_mp : MeasurePreserving swapI
          ((Measure.pi fun _ : I ↦ poissonStreamMeasure).prod
            (Measure.pi fun _ : I ↦ poissonStreamMeasure)) P2 := by
        refine ⟨hswap_meas, ?_⟩
        refine (Measure.pi_eq_generateFrom
          (C := fun _ : I ↦ Set.image2 (· ×ˢ ·) {s | MeasurableSet s} {t | MeasurableSet t})
          (fun _ ↦ generateFrom_prod) (fun _ ↦ isPiSystem_prod)
          (fun _ ↦ ⟨fun _ ↦ Set.univ ×ˢ Set.univ,
            fun _ ↦ ⟨Set.univ, MeasurableSet.univ, Set.univ, MeasurableSet.univ, rfl⟩,
            fun _ ↦ by simp, by simp [Set.iUnion_const]⟩)
          fun C hC ↦ ?_).symm
        have hC_meas : ∀ i : I, MeasurableSet (C i) := fun i ↦ by
          rcases hC i with ⟨s₁, hs₁, s₂, hs₂, hEq⟩
          exact hEq ▸ hs₁.prod hs₂
        rw [Measure.map_apply hswap_meas (MeasurableSet.univ_pi hC_meas)]
        choose s₁ hs₁ s₂ hs₂ hEq using hC
        have hpre : swapI ⁻¹' Set.univ.pi C = (Set.univ.pi s₁) ×ˢ (Set.univ.pi s₂) := by
          ext ⟨x, y⟩
          simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_prod,
            swapI]
          constructor
          · intro h
            refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
            · have hi := h i; rw [← hEq i] at hi; exact hi.1
            · have hi := h i; rw [← hEq i] at hi; exact hi.2
          · rintro ⟨hx, hy⟩ i
            rw [← hEq i]
            exact ⟨hx i, hy i⟩
        rw [hpre, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [← hEq i, Measure.prod_prod]
      have hpre_I : zip ⁻¹' (I : Set (NeuronClockIndex V)).pi B =
          (swapI ∘ Prod.map rI rI) ⁻¹' Set.univ.pi fun i : I ↦ B i.1 := by
        ext ⟨ω₁, ω₂⟩; simp [zip, swapI, rI]
      rw [hpre_I, ← Measure.map_apply (hswap_mp.measurable.comp (hrI_mp.prod hrI_mp).measurable)
        (MeasurableSet.univ_pi fun i ↦ hB i.1), (hswap_mp.comp (hrI_mp.prod hrI_mp)).map_eq,
        Measure.pi_pi]
      exact Finset.prod_coe_sort I fun i ↦ (poissonStreamMeasure.prod poissonStreamMeasure) (B i)
    have hpre_s : (fun z : NeuronClockSample V × NeuronClockSample V ↦
          superposeLeakSample γ' γ'' z.1 z.2) ⁻¹' (s : Set (NeuronClockIndex V)).pi A =
        zip ⁻¹' (s : Set (NeuronClockIndex V)).pi fun i ↦ f i ⁻¹' A i := by
      ext ⟨ω₁, ω₂⟩
      simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, zip]
      refine forall₂_congr fun i _ ↦ ?_
      cases i <;> rfl
    rw [hpre_s, ← Measure.map_apply hzip_mp.measurable
      (MeasurableSet.pi s.countable_toSet fun i _ ↦ (hf_mp i).measurable (hA i)),
      hzip_mp.map_eq, Measure.infinitePi_pi _ fun i _ ↦ (hf_mp i).measurable (hA i)]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← Measure.map_apply (hf_mp i).measurable (hA i), (hf_mp i).map_eq]

private lemma foldl_applyBoxEvent_filter_le {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [G.LocallyFinite] (w : V → V → ℕ) (W : Finset V) (q : NeuronClockIndex V × ℕ → Bool) :
    ∀ (l : List (NeuronClockIndex V × ℕ)) (ξ₂ ξ₁ : NeuronConfig V),
      ξ₂ ≤ ξ₁ →
      (∀ p ∈ l, q p = false → ∃ i k n, p = (.inr (i, k), n)) →
      l.foldl (applyBoxEvent G w W) ξ₂ ≤ (l.filter q).foldl (applyBoxEvent G w W) ξ₁
  | [], _, _, hξ, _ => hξ
  | p :: l, ξ₂, ξ₁, hξ, hfalse => by
    by_cases hqp : q p = true
    · simp only [List.filter_cons, hqp, ↓reduceIte, List.foldl_cons]
      refine foldl_applyBoxEvent_filter_le G w W q l _ _ ?_
        fun r hr ↦ hfalse r (List.mem_cons_of_mem _ hr)
      rcases p with ⟨c, n⟩; rcases c with i | ⟨i, k⟩
      · exact spikeJumpOn_mono_config G w W i hξ
      · exact leakJump_mono i k hξ
    · have hqf : q p = false := Bool.eq_false_iff.mpr hqp
      obtain ⟨i, k, n, rfl⟩ := hfalse p List.mem_cons_self hqf
      simp only [List.filter_cons, hqp, Bool.false_eq_true, ↓reduceIte, List.foldl_cons,
        applyBoxEvent_inr]
      exact foldl_applyBoxEvent_filter_le G w W q l _ _ ((leakJump_le i k ξ₂).trans hξ)
        fun r hr ↦ hfalse r (List.mem_cons_of_mem _ hr)

private lemma foldl_map_applyBoxEvent' {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [G.LocallyFinite] (w : V → V → ℕ) (W : Finset V)
    (f : NeuronClockIndex V × ℕ → NeuronClockIndex V × ℕ) (hf : ∀ p, (f p).1 = p.1) :
    ∀ (l : List (NeuronClockIndex V × ℕ)) (ξ : NeuronConfig V),
      (l.map f).foldl (applyBoxEvent G w W) ξ = l.foldl (applyBoxEvent G w W) ξ
  | [], _ => rfl
  | p :: l, ξ => by
    have hstep : applyBoxEvent G w W ξ (f p) = applyBoxEvent G w W ξ p := by
      have hf' : (f p).1 = p.1 := hf p
      rcases h1 : f p with ⟨c', n'⟩; rcases p with ⟨c, n⟩
      have hc : c' = c := by rw [h1] at hf'; exact hf'
      subst c'; rcases c with i | ⟨i, k⟩ <;> simp
    rw [List.map_cons, List.foldl_cons, List.foldl_cons, hstep]
    exact foldl_map_applyBoxEvent' G w W f hf l _

private lemma finset_sort_eq_filter_subset {α : Type*} [DecidableEq α] (lo : LinearOrder α)
    {E₁ E₂ : Finset α} (hsub : E₁ ⊆ E₂) :
    E₁.sort (· ≤ ·) = (E₂.sort (· ≤ ·)).filter (fun e ↦ decide (e ∈ E₁)) := by
  let l := (E₂.sort (· ≤ ·)).filter (fun e ↦ decide (e ∈ E₁))
  have hnodup : l.Nodup := (E₂.sort_nodup (· ≤ ·)).filter _
  have hpair : l.Pairwise (· ≤ ·) := (E₂.pairwise_sort (· ≤ ·)).filter _
  have htoFin : l.toFinset = E₁ := by
    ext x; simp only [l, List.mem_toFinset, List.mem_filter, Finset.mem_sort, decide_eq_true_eq]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨hsub h, h⟩⟩
  have hsort : l.toFinset.sort (· ≤ ·) = l := (List.toFinset_sort (· ≤ ·) hnodup).mpr hpair
  rwa [htoFin] at hsort

private lemma sort_eq_map_of_order' {α β : Type*} (lo₁ : LinearOrder α) (lo₂ : LinearOrder β)
    (E₁ : Finset α) (E₂ : Finset β) (f : α → β) (hf : Function.Injective f)
    (himg : ∀ b, b ∈ E₂ ↔ ∃ a ∈ E₁, f a = b)
    (hord : ∀ a ∈ E₁, ∀ b ∈ E₁, lo₁.le a b ↔ lo₂.le (f a) (f b)) :
    (let _ := lo₁; E₁.sort (· ≤ ·)).map f = (let _ := lo₂; E₂.sort (· ≤ ·)) := by
  let L₁ : List β := (let _ := lo₁; E₁.sort (· ≤ ·)).map f
  let L₂ : List β := by let _ := lo₂; exact E₂.sort (· ≤ ·)
  have hnd₁ : L₁.Nodup := by let _ := lo₁; exact (E₁.sort_nodup (· ≤ ·)).map hf
  have hnd₂ : L₂.Nodup := by let _ := lo₂; exact E₂.sort_nodup (· ≤ ·)
  have hperm : L₁.Perm L₂ := (List.perm_ext_iff_of_nodup hnd₁ hnd₂).mpr fun b ↦ by
    simp only [L₁, L₂, List.mem_map]
    have hm1 : ∀ a : α, a ∈ (let _ := lo₁; E₁.sort (· ≤ ·)) ↔ a ∈ E₁ := fun a ↦ by
      let _ := lo₁; exact E₁.mem_sort (· ≤ ·)
    have hm2 : b ∈ (let _ := lo₂; E₂.sort (· ≤ ·)) ↔ b ∈ E₂ := by
      let _ := lo₂; exact E₂.mem_sort (· ≤ ·)
    simp_rw [hm1, hm2]; exact (himg b).symm
  have hpair₁ : L₁.Pairwise lo₂.le := by
    rw [List.pairwise_map]
    have hp1 : (let _ := lo₁; E₁.sort (· ≤ ·)).Pairwise lo₁.le := by
      let _ := lo₁; exact E₁.pairwise_sort (· ≤ ·)
    refine hp1.imp_of_mem fun {a b} ha hb hab ↦ ?_
    have haE : a ∈ E₁ := by let _ := lo₁; exact (E₁.mem_sort (· ≤ ·)).mp ha
    have hbE : b ∈ E₁ := by let _ := lo₁; exact (E₁.mem_sort (· ≤ ·)).mp hb
    exact (hord a haE b hbE).mp hab
  have hpair₂ : L₂.Pairwise lo₂.le := by let _ := lo₂; exact E₂.pairwise_sort (· ≤ ·)
  exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 ↦ lo₂.le_antisymm _ _ h1 h2) hpair₁ hpair₂

private lemma sort_eq_sort_of_imp' {α : Type*} (lo₁ lo₂ : LinearOrder α) (E : Finset α)
    (hord : ∀ a ∈ E, ∀ b ∈ E, lo₁.le a b → lo₂.le a b) :
    (let _ := lo₁; E.sort (· ≤ ·)) = (let _ := lo₂; E.sort (· ≤ ·)) := by
  let L₁ : List α := by let _ := lo₁; exact E.sort (· ≤ ·)
  let L₂ : List α := by let _ := lo₂; exact E.sort (· ≤ ·)
  have hnd₁ : L₁.Nodup := by let _ := lo₁; exact E.sort_nodup (· ≤ ·)
  have hnd₂ : L₂.Nodup := by let _ := lo₂; exact E.sort_nodup (· ≤ ·)
  have hperm : L₁.Perm L₂ := (List.perm_ext_iff_of_nodup hnd₁ hnd₂).mpr fun x ↦ by
    have hm1 : x ∈ L₁ ↔ x ∈ E := by let _ := lo₁; exact E.mem_sort (· ≤ ·)
    have hm2 : x ∈ L₂ ↔ x ∈ E := by let _ := lo₂; exact E.mem_sort (· ≤ ·)
    exact hm1.trans hm2.symm
  have hpair₁ : L₁.Pairwise lo₂.le := by
    have hp1 : L₁.Pairwise lo₁.le := by let _ := lo₁; exact E.pairwise_sort (· ≤ ·)
    refine hp1.imp_of_mem fun {a b} ha hb hab ↦ ?_
    have haE : a ∈ E := by let _ := lo₁; exact (E.mem_sort (· ≤ ·)).mp ha
    have hbE : b ∈ E := by let _ := lo₁; exact (E.mem_sort (· ≤ ·)).mp hb
    exact hord a haE b hbE hab
  have hpair₂ : L₂.Pairwise lo₂.le := by let _ := lo₂; exact E.pairwise_sort (· ≤ ·)
  exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 ↦ lo₂.le_antisymm _ _ h1 h2) hpair₁ hpair₂

private lemma boxNeuronProcess_le_of_zero {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [G.LocallyFinite] (w : V → V → ℕ) (γ : ℝ) (W : Finset V) (η : NeuronConfig V)
    (ω : NeuronClockSample V) (t : ℝ) :
    boxNeuronProcess G w γ W η ω t ≤ boxNeuronProcess G w 0 W η ω t := by
  classical
  have hempty : boxLeakEvents G w 0 W η ω t = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro p hp
    obtain ⟨_, _, _, _, _, _, _, h0, _⟩ := (mem_boxLeakEvents_iff G w).mp hp
    rw [streamArrival_def] at h0; split_ifs at h0 <;> linarith
  let E₁ := boxSpikeEvents W ω t
  let E₂ := boxSpikeEvents W ω t ∪ boxLeakEvents G w γ W η ω t
  have hsub : E₁ ⊆ E₂ := Finset.subset_union_left
  have hsort1 :
      (let _ : LinearOrder (NeuronClockIndex V × ℕ) := neuronEventLinearOrder 0 ω
       E₁.sort (· ≤ ·)) =
      (let _ : LinearOrder (NeuronClockIndex V × ℕ) := neuronEventLinearOrder γ ω
       E₁.sort (· ≤ ·)) := by
    refine sort_eq_sort_of_imp' (neuronEventLinearOrder 0 ω) (neuronEventLinearOrder γ ω) E₁
      fun a ha b hb hab ↦ ?_
    obtain ⟨ia, _, na, _, rfl, _⟩ := mem_boxSpikeEvents_iff.mp ha
    obtain ⟨ib, _, nb, _, rfl, _⟩ := mem_boxSpikeEvents_iff.mp hb
    exact hab
  have hfilt :
      (let _ : LinearOrder (NeuronClockIndex V × ℕ) := neuronEventLinearOrder γ ω
       E₁.sort (· ≤ ·)) =
      (let _ : LinearOrder (NeuronClockIndex V × ℕ) := neuronEventLinearOrder γ ω
       (E₂.sort (· ≤ ·)).filter (fun p ↦ decide (p ∈ E₁))) :=
    finset_sort_eq_filter_subset (neuronEventLinearOrder γ ω) hsub
  rw [boxNeuronProcess_def, boxNeuronProcess_def, hempty, Finset.union_empty]
  change (let _ := neuronEventLinearOrder γ ω; E₂.sort (· ≤ ·)).foldl (applyBoxEvent G w W) η ≤
    (let _ := neuronEventLinearOrder 0 ω; E₁.sort (· ≤ ·)).foldl (applyBoxEvent G w W) η
  rw [hsort1, hfilt]
  refine foldl_applyBoxEvent_filter_le G w W (fun p ↦ decide (p ∈ E₁)) _ η η le_rfl
    fun p hp hq ↦ ?_
  have hpE₂ : p ∈ E₂ := (let _ := neuronEventLinearOrder γ ω; (E₂.mem_sort (· ≤ ·)).mp hp)
  have hpnot : p ∉ E₁ := fun h ↦ by simp [h] at hq
  rcases Finset.mem_union.mp hpE₂ with hpS | hpL
  · exact absurd hpS hpnot
  · obtain ⟨i, _, k, _, n, _, rfl, _⟩ := (mem_boxLeakEvents_iff G w).mp hpL
    exact ⟨i, k, n, rfl⟩

private lemma boxNeuronProcess_le_superposeLeakSample {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [G.LocallyFinite] (w : V → V → ℕ) {γ' γ'' : ℝ}
    (hγ' : 0 < γ') (hγ : γ' < γ'') (W : Finset V) (η : NeuronConfig V)
    {ω₁ ω₃ : NeuronClockSample V}
    (hnonneg₁ : ∀ (c : NeuronClockIndex V) (k : ℕ), 0 ≤ ω₁ c k)
    (hnonneg₃ : ∀ (c : NeuronClockIndex V) (k : ℕ), 0 ≤ ω₃ c k)
    (hlim₂ : ∀ c : NeuronClockIndex V,
      Tendsto (fun n ↦ arrival streamCoord n (superposeLeakSample γ' γ'' ω₁ ω₃ c)) atTop atTop)
    (hdisj₁ : ∀ p q : NeuronClockIndex V × ℕ, p ≠ q →
      clockArrivalTime γ' ω₁ p ≠ clockArrivalTime γ' ω₁ q)
    (t : ℝ) :
    boxNeuronProcess G w γ'' W η (superposeLeakSample γ' γ'' ω₁ ω₃) t ≤
      boxNeuronProcess G w γ' W η ω₁ t := by
  classical
  let ω₂ := superposeLeakSample γ' γ'' ω₁ ω₃
  have hsp_eq : boxSpikeEvents W ω₂ t = boxSpikeEvents W ω₁ t := by
    ext p
    simp only [mem_boxSpikeEvents_iff]
    constructor <;> rintro ⟨i, hi, n, hn, rfl, h0, hle⟩
    · refine ⟨i, hi, n, ?_, rfl, ?_, ?_⟩ <;> simpa [ω₂, superposeLeakSample_inl] using ‹_›
    · refine ⟨i, hi, n, ?_, rfl, ?_, ?_⟩ <;> simpa [ω₂, superposeLeakSample_inl] using ‹_›
  let E₁ := boxSpikeEvents W ω₁ t ∪ boxLeakEvents G w γ' W η ω₁ t
  let E₂ := boxSpikeEvents W ω₂ t ∪ boxLeakEvents G w γ'' W η ω₂ t
  have hγ'' : 0 < γ'' := hγ'.trans hγ
  have hδ : 0 < γ'' - γ' := sub_pos.mpr hγ
  have hdiv_rate : γ' / (γ' + (γ'' - γ')) = γ' / γ'' := by rw [add_sub_cancel]
  have hadd_rate : γ' + (γ'' - γ') = γ'' := add_sub_cancel γ' γ''
  have hmerge_ex : ∀ (i : V) (k n : ℕ), ∃ m : ℕ,
      streamArrival γ'' m (ω₂ (.inr (i, k))) = streamArrival γ' n (ω₁ (.inr (i, k))) := by
    intro i k n
    have hdiv_ps : Tendsto (fun m ↦ streamPartialSum m (ω₂ (.inr (i, k)))) atTop atTop := by
      refine tendsto_atTop.mpr fun B ↦ ?_
      obtain ⟨M, hM⟩ := exists_nat_ge B
      filter_upwards [tendsto_atTop.mp (hlim₂ (.inr (i, k))) (M : ℝ≥0)] with m hm
      rw [← coe_arrival_streamCoord]
      exact hM.trans (by exact_mod_cast hm)
    have hiff := mem_range_streamArrival_mergeStream_iff hγ' hδ (hnonneg₁ (.inr (i, k)))
      (hnonneg₃ (.inr (i, k)))
      (by simpa only [ω₂, superposeLeakSample_inr, hdiv_rate] using hdiv_ps)
      (streamArrival γ' n (ω₁ (.inr (i, k))))
    simp only [hadd_rate] at hiff
    exact hiff.mpr (Or.inl ⟨n, rfl⟩)
  let f : NeuronClockIndex V × ℕ → NeuronClockIndex V × ℕ
    | (.inl i, n) => (.inl i, n)
    | (.inr (i, k), n) => (.inr (i, k), (hmerge_ex i k n).choose)
  have hf_fst : ∀ p, (f p).1 = p.1 := fun p ↦ by
    rcases p with ⟨c, n⟩; rcases c with i | ⟨i, k⟩ <;> rfl
  have hf_arr : ∀ p, clockArrivalTime γ'' ω₂ (f p) = clockArrivalTime γ' ω₁ p := fun p ↦ by
    rcases p with ⟨c, n⟩; rcases c with i | ⟨i, k⟩
    · simp [f, ω₂, superposeLeakSample_inl]
    · simp only [f, clockArrivalTime_inr]
      exact (hmerge_ex i k n).choose_spec
  have hf_mem : ∀ p ∈ E₁, f p ∈ E₂ := fun p hp ↦ by
    rcases Finset.mem_union.mp hp with hpS | hpL
    · obtain ⟨i, hi, n, hn, rfl, h0, hle⟩ := mem_boxSpikeEvents_iff.mp hpS
      exact Finset.mem_union_left _ (hsp_eq ▸ hpS)
    · obtain ⟨i, hi, k, hk, n, _, rfl, h0, hle⟩ := (mem_boxLeakEvents_iff G w).mp hpL
      have h0' : 0 < streamArrival γ'' (hmerge_ex i k n).choose (ω₂ (.inr (i, k))) := by
        rw [(hmerge_ex i k n).choose_spec]; exact h0
      have hle' : streamArrival γ'' (hmerge_ex i k n).choose (ω₂ (.inr (i, k))) ≤ t := by
        rw [(hmerge_ex i k n).choose_spec]; exact hle
      have ht0 : 0 ≤ t := h0'.le.trans hle'
      have harr : arrival streamCoord ((hmerge_ex i k n).choose + 1) (ω₂ (.inr (i, k))) ≤
          (γ'' * t).toNNReal := by
        have : (arrival streamCoord ((hmerge_ex i k n).choose + 1) (ω₂ (.inr (i, k))) : ℝ) ≤
            ((γ'' * t).toNNReal : ℝ) := by
          rw [coe_arrival_streamCoord, Real.coe_toNNReal _ (mul_nonneg hγ''.le ht0)]
          rw [streamArrival_def, ite_eq_left hγ'', div_le_iff₀ hγ''] at hle'
          linarith
        exact_mod_cast this
      exact Finset.mem_union_right _ ((mem_boxLeakEvents_iff G w).mpr
        ⟨i, hi, k, hsp_eq ▸ hk, (hmerge_ex i k n).choose,
          Nat.lt_of_succ_le ((le_renewalCountNat_iff (hlim₂ (.inr (i, k)))).mpr harr),
          rfl, h0', hle'⟩)
  let F := E₁.image f
  have hF_sub : F ⊆ E₂ := Finset.image_subset_iff.mpr hf_mem
  have hf_injOn : Set.InjOn f E₁ := fun a _ b _ hab ↦ by
    by_contra hne
    have harr : clockArrivalTime γ' ω₁ a = clockArrivalTime γ' ω₁ b := by
      rw [← hf_arr a, ← hf_arr b, hab]
    exact hdisj₁ a b hne harr
  have hord : ∀ a ∈ E₁, ∀ b ∈ E₁,
      (neuronEventLinearOrder γ' ω₁).le a b ↔
        (neuronEventLinearOrder γ'' ω₂).le (f a) (f b) := by
    intro a ha b hb
    by_cases hab : a = b
    · subst hab; simp
    · have hne_arr : clockArrivalTime γ' ω₁ a ≠ clockArrivalTime γ' ω₁ b := hdisj₁ a b hab
      have hne_arr₂ : clockArrivalTime γ'' ω₂ (f a) ≠ clockArrivalTime γ'' ω₂ (f b) := by
        rwa [hf_arr a, hf_arr b]
      let _ : LinearOrder V := WellOrderingRel.isWellOrder.linearOrder
      have hkey_lt : ∀ (γ₀ : ℝ) (ω₀ : NeuronClockSample V) (p q : NeuronClockIndex V × ℕ),
          clockArrivalTime γ₀ ω₀ p ≠ clockArrivalTime γ₀ ω₀ q →
          ((neuronEventLinearOrder γ₀ ω₀).le p q ↔
            clockArrivalTime γ₀ ω₀ p < clockArrivalTime γ₀ ω₀ q) := by
        intro γ₀ ω₀ p q hne
        change neuronEventKey γ₀ ω₀ p ≤ neuronEventKey γ₀ ω₀ q ↔ _
        have h1 : neuronEventKey γ₀ ω₀ p = toLex (clockArrivalTime γ₀ ω₀ p,
            match p.1 with
            | .inl i => toLex (false, toLex (i, toLex (0, p.2)))
            | .inr (i, k) => toLex (true, toLex (i, toLex (k, p.2)))) := by
          rcases p with ⟨c, n⟩; rcases c with i | ⟨i, k⟩ <;> rfl
        have h2 : neuronEventKey γ₀ ω₀ q = toLex (clockArrivalTime γ₀ ω₀ q,
            match q.1 with
            | .inl i => toLex (false, toLex (i, toLex (0, q.2)))
            | .inr (i, k) => toLex (true, toLex (i, toLex (k, q.2)))) := by
          rcases q with ⟨c, n⟩; rcases c with i | ⟨i, k⟩ <;> rfl
        rw [h1, h2, Prod.Lex.toLex_le_toLex]
        simp [hne]
      rw [hkey_lt γ' ω₁ a b hne_arr, hkey_lt γ'' ω₂ (f a) (f b) hne_arr₂, hf_arr a, hf_arr b]
  let E₁' := E₁.attach
  have hmap_sort :
      (let _ := neuronEventLinearOrder γ' ω₁; E₁.sort (· ≤ ·)).map f =
      (let _ := neuronEventLinearOrder γ'' ω₂; F.sort (· ≤ ·)) := by
    let g : ↥E₁ → NeuronClockIndex V × ℕ := fun x ↦ f x.1
    have hg_inj : Function.Injective g := fun x y hxy ↦ Subtype.ext (hf_injOn x.2 y.2 hxy)
    let lo1 : LinearOrder ↥E₁ :=
      @LinearOrder.lift' _ _ (neuronEventLinearOrder γ' ω₁) Subtype.val Subtype.val_injective
    have hsort_att : (let _ := lo1; E₁'.sort (· ≤ ·)).map Subtype.val =
        (let _ := neuronEventLinearOrder γ' ω₁; E₁.sort (· ≤ ·)) := by
      refine sort_eq_map_of_order' lo1 (neuronEventLinearOrder γ' ω₁) E₁' E₁ Subtype.val
        Subtype.val_injective (fun b ↦ ⟨fun hb ↦ ⟨⟨b, hb⟩, Finset.mem_attach _ _, rfl⟩,
          fun ⟨a, _, ha⟩ ↦ ha ▸ a.2⟩)
        (fun a _ b _ ↦ by
          change (neuronEventLinearOrder γ' ω₁).le a.1 b.1 ↔
            (neuronEventLinearOrder γ' ω₁).le a.1 b.1
          exact Iff.rfl)
    have hsort_g : (let _ := lo1; E₁'.sort (· ≤ ·)).map g =
        (let _ := neuronEventLinearOrder γ'' ω₂; F.sort (· ≤ ·)) := by
      refine sort_eq_map_of_order' lo1 (neuronEventLinearOrder γ'' ω₂) E₁' F g hg_inj
        (fun b ↦ by
          simp only [F, Finset.mem_image, E₁', Finset.mem_attach, true_and, Subtype.exists, g]
          exact ⟨fun ⟨a, ha, hab⟩ ↦ ⟨a, ha, hab⟩, fun ⟨a, ha, hab⟩ ↦ ⟨a, ha, hab⟩⟩)
        (fun a _ b _ ↦ by
          change (neuronEventLinearOrder γ' ω₁).le a.1 b.1 ↔
            (neuronEventLinearOrder γ'' ω₂).le (f a.1) (f b.1)
          exact hord a.1 a.2 b.1 b.2)
    rw [← hsort_att, List.map_map, ← hsort_g]
    rfl
  have hfilt :
      (let _ := neuronEventLinearOrder γ'' ω₂; F.sort (· ≤ ·)) =
      (let _ := neuronEventLinearOrder γ'' ω₂;
        (E₂.sort (· ≤ ·)).filter (fun p ↦ decide (p ∈ F))) :=
    finset_sort_eq_filter_subset (neuronEventLinearOrder γ'' ω₂) hF_sub
  rw [boxNeuronProcess_def, boxNeuronProcess_def]
  change (let _ := neuronEventLinearOrder γ'' ω₂; E₂.sort (· ≤ ·)).foldl (applyBoxEvent G w W) η ≤
    (let _ := neuronEventLinearOrder γ' ω₁; E₁.sort (· ≤ ·)).foldl (applyBoxEvent G w W) η
  conv_rhs => rw [← foldl_map_applyBoxEvent' G w W f hf_fst, hmap_sort, hfilt]
  refine foldl_applyBoxEvent_filter_le G w W (fun p ↦ decide (p ∈ F)) _ η η le_rfl
    fun p hp hq ↦ ?_
  have hpE₂ : p ∈ E₂ := (let _ := neuronEventLinearOrder γ'' ω₂; (E₂.mem_sort (· ≤ ·)).mp hp)
  have hpnot : p ∉ F := fun h ↦ by simp [h] at hq
  rcases Finset.mem_union.mp hpE₂ with hpS | hpL
  · obtain ⟨i, hi, n, hn, rfl, h0, hle⟩ := mem_boxSpikeEvents_iff.mp hpS
    have hpS₁ : (.inl i, n) ∈ boxSpikeEvents W ω₁ t := hsp_eq ▸ hpS
    have hpF : (.inl i, n) ∈ F :=
      Finset.mem_image.mpr ⟨(.inl i, n), Finset.mem_union_left _ hpS₁, rfl⟩
    exact absurd hpF hpnot
  · obtain ⟨i, _, k, _, n, _, rfl, _⟩ := (mem_boxLeakEvents_iff G w).mp hpL
    exact ⟨i, k, n, rfl⟩

/-- Almost-sure pathwise monotonicity of `neuronProcess` at `0 < γ''` vs `γ' = 0`. -/
theorem ae_neuronProcess_le_of_zero_lt {V : Type*} [DecidableEq V] [Countable V]
    (G : SimpleGraph V) [G.LocallyFinite] (w : V → V → ℕ) [IsValidWeightMatrix G w]
    {Δ : ℕ} (hdeg : ∀ v : V, G.degree v ≤ Δ) (γ : ℝ) :
    ∀ᵐ ω ∂(neuronGraphicalMeasure V), ∀ (η : NeuronConfig V) (t : ℝ),
      neuronProcess G w γ η ω t ≤ neuronProcess G w 0 η ω t := by
  filter_upwards [ae_forall_eventually_boxNeuronProcess_eq_neuronProcess G w hdeg 0,
    ae_forall_eventually_boxNeuronProcess_eq_neuronProcess G w hdeg γ] with ω h0 hγs η t
  obtain ⟨N₁, hN₁⟩ := h0 η t
  obtain ⟨N₂, hN₂⟩ := hγs η t
  let N := max N₁ N₂
  rw [← hN₁ N (le_max_left _ _) t le_rfl, ← hN₂ N (le_max_right _ _) t le_rfl]
  exact boxNeuronProcess_le_of_zero G w γ _ η ω t

/-- Almost-sure pathwise monotonicity along the superposition coupling for `0 < γ' < γ''`. -/
theorem ae_neuronProcess_superposeLeakSample_le {V : Type*} [DecidableEq V] [Countable V]
    (G : SimpleGraph V) [G.LocallyFinite] (w : V → V → ℕ) [IsValidWeightMatrix G w]
    {Δ : ℕ} (hdeg : ∀ v : V, G.degree v ≤ Δ) {γ' γ'' : ℝ} (hγ' : 0 < γ') (hγ : γ' < γ'') :
    ∀ᵐ z ∂((neuronGraphicalMeasure V).prod (neuronGraphicalMeasure V)),
      ∀ (η : NeuronConfig V) (t : ℝ),
        neuronProcess G w γ'' η (superposeLeakSample γ' γ'' z.1 z.2) t ≤
          neuronProcess G w γ' η z.1 t := by
  let μ := neuronGraphicalMeasure V
  let sup := fun z : NeuronClockSample V × NeuronClockSample V ↦
    superposeLeakSample γ' γ'' z.1 z.2
  have hmp₁ : MeasurePreserving (Prod.fst : NeuronClockSample V × NeuronClockSample V → _)
      (μ.prod μ) μ := MeasureTheory.measurePreserving_fst
  have hmp₂ : MeasurePreserving (Prod.snd : NeuronClockSample V × NeuronClockSample V → _)
      (μ.prod μ) μ := MeasureTheory.measurePreserving_snd
  have hmp_sup : MeasurePreserving sup (μ.prod μ) μ :=
    measurePreserving_superposeLeakSample hγ' hγ
  have h1 : ∀ᵐ z ∂(μ.prod μ), z.1 ∈ GoodNeuronSample V :=
    hmp₁.quasiMeasurePreserving.ae ae_mem_goodNeuronSample
  have h2 : ∀ᵐ z ∂(μ.prod μ), z.2 ∈ GoodNeuronSample V :=
    hmp₂.quasiMeasurePreserving.ae ae_mem_goodNeuronSample
  have h3 : ∀ᵐ z ∂(μ.prod μ), ∀ p q : NeuronClockIndex V × ℕ, p ≠ q →
      clockArrivalTime γ' z.1 p ≠ clockArrivalTime γ' z.1 q :=
    hmp₁.quasiMeasurePreserving.ae (ae_pairwiseDistinct_clockArrivalTime hγ')
  have h4 : ∀ᵐ z ∂(μ.prod μ), ∀ (η : NeuronConfig V) (T : ℝ), ∃ N : ℕ, ∀ n ≥ N, ∀ u ≤ T,
      boxNeuronProcess G w γ' (canonExhaustion V n ∪ η.support) η z.1 u =
        neuronProcess G w γ' η z.1 u :=
    hmp₁.quasiMeasurePreserving.ae
      (ae_forall_eventually_boxNeuronProcess_eq_neuronProcess G w hdeg γ')
  have h5 : ∀ᵐ z ∂(μ.prod μ), sup z ∈ GoodNeuronSample V :=
    hmp_sup.quasiMeasurePreserving.ae ae_mem_goodNeuronSample
  have h6 : ∀ᵐ z ∂(μ.prod μ), ∀ (η : NeuronConfig V) (T : ℝ), ∃ N : ℕ, ∀ n ≥ N, ∀ u ≤ T,
      boxNeuronProcess G w γ'' (canonExhaustion V n ∪ η.support) η (sup z) u =
        neuronProcess G w γ'' η (sup z) u :=
    hmp_sup.quasiMeasurePreserving.ae
      (ae_forall_eventually_boxNeuronProcess_eq_neuronProcess G w hdeg γ'')
  filter_upwards [h1, h2, h3, h4, h5, h6] with z hg1 hg2 hdisj1 hstab1 hgsup hstabsup η t
  obtain ⟨N₁, hN₁⟩ := hstab1 η t
  obtain ⟨N₂, hN₂⟩ := hstabsup η t
  let N := max N₁ N₂
  rw [← hN₁ N (le_max_left _ _) t le_rfl, ← hN₂ N (le_max_right _ _) t le_rfl]
  exact boxNeuronProcess_le_superposeLeakSample G w hγ' hγ _ η
    (fun c k ↦ ((mem_goodNeuronSample_iff.mp hg1).1 c k).le)
    (fun c k ↦ ((mem_goodNeuronSample_iff.mp hg2).1 c k).le)
    (mem_goodNeuronSample_iff.mp hgsup).2.1 hdisj1 t

private lemma measureReal_anti_gamma_of_coupling {V : Type*} [DecidableEq V] [Countable V]
    (G : SimpleGraph V) [G.LocallyFinite] (w : V → V → ℕ) [IsValidWeightMatrix G w]
    {Δ : ℕ} (hdeg : ∀ v : V, G.degree v ≤ Δ) {γ' γ'' : ℝ} (hγ' : 0 ≤ γ') (hγ : γ' ≤ γ'')
    (S : ℝ → Set (NeuronClockSample V))
    (hS_meas : ∀ γ, NullMeasurableSet (S γ) (neuronGraphicalMeasure V))
    (hmono : ∀ {γ₁ γ₂ : ℝ} {ω₁ ω₂ : NeuronClockSample V},
      (∀ η t, neuronProcess G w γ₂ η ω₂ t ≤ neuronProcess G w γ₁ η ω₁ t) →
        ω₂ ∈ S γ₂ → ω₁ ∈ S γ₁) :
    (neuronGraphicalMeasure V).real (S γ'') ≤ (neuronGraphicalMeasure V).real (S γ') := by
  rcases eq_or_lt_of_le hγ with rfl | hlt
  · exact le_rfl
  · let μ := neuronGraphicalMeasure V
    rcases eq_or_lt_of_le hγ' with rfl | hγ'pos
    · refine ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae ?_)
      filter_upwards [ae_neuronProcess_le_of_zero_lt G w hdeg γ''] with ω hle hmem
      exact hmono hle hmem
    · let sup := fun z : NeuronClockSample V × NeuronClockSample V ↦
        superposeLeakSample γ' γ'' z.1 z.2
      have hmp_sup := measurePreserving_superposeLeakSample (V := V) hγ'pos hlt
      have hmp_fst : MeasurePreserving
          (Prod.fst : NeuronClockSample V × NeuronClockSample V → _) (μ.prod μ) μ :=
        MeasureTheory.measurePreserving_fst
      have hsub : sup ⁻¹' S γ'' ≤ᵐ[μ.prod μ] Prod.fst ⁻¹' S γ' := by
        filter_upwards [ae_neuronProcess_superposeLeakSample_le G w hdeg hγ'pos hlt]
          with z hle hmem
        exact hmono hle hmem
      have hm := measure_mono_ae hsub
      rw [hmp_sup.measure_preimage (hS_meas γ''), hmp_fst.measure_preimage (hS_meas γ')] at hm
      exact ENNReal.toReal_mono (measure_ne_top μ _) hm

/-- Anti-monotonicity in `γ` of single-time survival probability `ℙ(|ξ_t^{η, γ}| ≥ 1)`. -/
theorem prob_totalPotential_ge_one_anti_gamma {V : Type*} [DecidableEq V] [Countable V]
    (G : SimpleGraph V) [G.LocallyFinite] (w : V → V → ℕ) [IsValidWeightMatrix G w]
    {Δ : ℕ} (hdeg : ∀ v : V, G.degree v ≤ Δ) {γ' γ'' : ℝ} (hγ' : 0 ≤ γ') (hγ : γ' ≤ γ'')
    (η : NeuronConfig V) (t : ℝ≥0) :
    (neuronGraphicalMeasure V).real {ω | 1 ≤ totalPotential (neuronProcess G w γ'' η ω t)} ≤
      (neuronGraphicalMeasure V).real {ω | 1 ≤ totalPotential (neuronProcess G w γ' η ω t)} :=
  measureReal_anti_gamma_of_coupling G w hdeg hγ' hγ
    (fun γ ↦ {ω | 1 ≤ totalPotential (neuronProcess G w γ η ω t)})
    (fun γ ↦ (measurableSet_le measurable_const
      (measurable_totalPotential_neuronProcess G w γ η t)).nullMeasurableSet)
    (fun hle hmem ↦ hmem.trans (totalPotential_le_of_le (hle η t)))

/-- **Lemma 5 (`\label{Lem5}`):** For `0 ≤ γ' < γ''` and `t ≥ 0`,
`ℙ_w(|ξ_t^{e_o, γ'}| ≥ 1) ≥ ℙ_w(|ξ_t^{e_o, γ''}| ≥ 1)`. -/
theorem lemma5_prob_ge_one_anti {V : Type*} [DecidableEq V] [Countable V]
    (G : SimpleGraph V) [G.LocallyFinite] (w : V → V → ℕ) [IsValidWeightMatrix G w]
    {Δ : ℕ} (hdeg : ∀ v : V, G.degree v ≤ Δ) {γ' γ'' : ℝ} (hγ' : 0 ≤ γ') (hγ : γ' < γ'')
    (o : V) {t : ℝ} (ht : 0 ≤ t) :
    (neuronGraphicalMeasure V).real
        {ω | 1 ≤ totalPotential (neuronProcess G w γ'' (unitConfig o) ω t)} ≤
      (neuronGraphicalMeasure V).real
        {ω | 1 ≤ totalPotential (neuronProcess G w γ' (unitConfig o) ω t)} :=
  prob_totalPotential_ge_one_anti_gamma G w hdeg hγ' hγ.le (unitConfig o) ⟨t, ht⟩

/-- Global survival probability `probGlobalSurvival` is non-increasing in `γ ≥ 0`. -/
theorem probGlobalSurvival_anti_gamma {V : Type*} [DecidableEq V] [Countable V]
    (G : SimpleGraph V) [G.LocallyFinite] (w : V → V → ℕ) [IsValidWeightMatrix G w]
    {Δ : ℕ} (hdeg : ∀ v : V, G.degree v ≤ Δ) {γ' γ'' : ℝ} (hγ' : 0 ≤ γ') (hγ : γ' ≤ γ'')
    (o : V) :
    probGlobalSurvival G w γ'' o ≤ probGlobalSurvival G w γ' o := by
  rw [probGlobalSurvival_def, probGlobalSurvival_def]
  exact measureReal_anti_gamma_of_coupling G w hdeg hγ' hγ
    (fun γ ↦ neuronGlobalSurvivalEvent G w γ (unitConfig o))
    (fun γ ↦ nullMeasurableSet_neuronGlobalSurvivalEvent G w hdeg γ (unitConfig o))
    (fun hle hsurv ↦ mem_neuronGlobalSurvivalEvent_iff.mpr fun t ht ↦
      (mem_neuronGlobalSurvivalEvent_iff.mp hsurv t ht).trans
        (totalPotential_le_of_le (hle (unitConfig o) t)))

/-- Local survival probability `probLocalSurvival` is non-increasing in `γ ≥ 0`. -/
theorem probLocalSurvival_anti_gamma {V : Type*} [DecidableEq V] [Countable V]
    (G : SimpleGraph V) [G.LocallyFinite] (w : V → V → ℕ) [IsValidWeightMatrix G w]
    {Δ : ℕ} (hdeg : ∀ v : V, G.degree v ≤ Δ) {γ' γ'' : ℝ} (hγ' : 0 ≤ γ') (hγ : γ' ≤ γ'')
    (o : V) :
    probLocalSurvival G w γ'' o ≤ probLocalSurvival G w γ' o := by
  rw [probLocalSurvival_def, probLocalSurvival_def]
  exact measureReal_anti_gamma_of_coupling G w hdeg hγ' hγ
    (fun γ ↦ neuronLocalSurvivalEvent G w γ (unitConfig o) o)
    (fun γ ↦ nullMeasurableSet_neuronLocalSurvivalEvent G w hdeg γ (unitConfig o) o)
    (fun hle hloc ↦ mem_neuronLocalSurvivalEvent_iff.mpr fun t₀ ↦ by
      obtain ⟨t₁, ht₁, ho⟩ := mem_neuronLocalSurvivalEvent_iff.mp hloc t₀
      exact ⟨t₁, ht₁, ho.trans (hle (unitConfig o) t₁ o)⟩)

end GammaMonotonicity

/-! ### Divergence of total potential on global survival (Lemma 1) -/

section Lemma1Divergence

private def extinctInOneEvent {V : Type*} (γ : ℝ) (N : ℕ) (ξ : NeuronConfig V) :
    Set (NeuronClockSample V) :=
  {ω | (∀ i ∈ ξ.support, 1 < ω (.inl i) 0) ∧
    (∀ i ∈ ξ.support, ∀ m < ξ i, ω (.inr (i, 0)) m ≤ γ / ((N : ℝ) + 1))}

private def countLeakZero {V : Type*} [DecidableEq V] (i : V) :
    List (NeuronClockIndex V × ℕ) → ℕ
  | [] => 0
  | p :: l => countLeakZero i l + if p.1 = .inr (i, 0) then 1 else 0

private lemma foldl_applyBoxEvent_extinct {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [G.LocallyFinite] (w : V → V → ℕ) (W : Finset V) (ξ : NeuronConfig V) :
    ∀ (l : List (NeuronClockIndex V × ℕ)) (ζ : NeuronConfig V),
      ζ ≤ ξ →
      (∀ p ∈ l, ∀ j n, p = (.inl j, n) → j ∉ ξ.support) →
      l.foldl (applyBoxEvent G w W) ζ ≤ ξ ∧
        ∀ i ∈ ξ.support, (l.foldl (applyBoxEvent G w W) ζ) i ≤ ζ i - countLeakZero i l
  | [], ζ, hζ, _ => ⟨hζ, fun _ _ ↦ by simp [countLeakZero]⟩
  | p :: l, ζ, hζ, hnosp => by
    have hnosp' : ∀ r ∈ l, ∀ j n, r = (.inl j, n) → j ∉ ξ.support :=
      fun r hr ↦ hnosp r (List.mem_cons_of_mem _ hr)
    rcases p with ⟨c, n⟩; rcases c with j | ⟨j, k⟩
    · have hj_not : j ∉ ξ.support := hnosp (.inl j, n) List.mem_cons_self j n rfl
      have hζj : ζ j = 0 := Nat.eq_zero_of_le_zero ((hζ j).trans (by
        simp [Finsupp.notMem_support_iff.mp hj_not]))
      have hstep : applyBoxEvent G w W ζ (.inl j, n) = ζ := by
        rw [applyBoxEvent_inl, spikeJumpOn_of_eq_zero G w W hζj]
      obtain ⟨ih1, ih2⟩ := foldl_applyBoxEvent_extinct G w W ξ l ζ hζ hnosp'
      refine ⟨?_, fun i hi ↦ ?_⟩
      · simpa only [List.foldl_cons, hstep] using ih1
      · have hcnt : countLeakZero i ((.inl j, n) :: l) = countLeakZero i l := by
          simp [countLeakZero]
        simpa only [List.foldl_cons, hstep, hcnt] using ih2 i hi
    · have hstep_le : leakJump j k ζ ≤ ξ := (leakJump_le j k ζ).trans hζ
      obtain ⟨ih1, ih2⟩ := foldl_applyBoxEvent_extinct G w W ξ l (leakJump j k ζ) hstep_le hnosp'
      refine ⟨?_, fun i hi ↦ ?_⟩
      · simpa only [List.foldl_cons, applyBoxEvent_inr] using ih1
      · simp only [List.foldl_cons, applyBoxEvent_inr]
        refine (ih2 i hi).trans ?_
        by_cases hcond : j = i ∧ k = 0
        · rcases hcond with ⟨rfl, rfl⟩
          have hcnt : countLeakZero j ((.inr (j, 0), n) :: l) = countLeakZero j l + 1 := by
            simp [countLeakZero]
          rw [hcnt, leakJump_apply]
          split_ifs with h1
          · rw [Nat.sub_sub, add_comm 1]
          · have hζ0 : ζ j = 0 := by have : ¬ 0 + 1 ≤ ζ j := fun h ↦ h1 ⟨h, rfl⟩; omega
            simp [hζ0]
        · have hne : (Sum.inr (j, k) : NeuronClockIndex V) ≠ .inr (i, 0) := by
            intro h; apply hcond
            rcases Prod.mk.inj (Sum.inr.inj h) with ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
          have hcnt : countLeakZero i ((.inr (j, k), n) :: l) = countLeakZero i l := by
            simp [countLeakZero, hne]
          rw [hcnt]
          exact Nat.sub_le_sub_right (leakJump_le j k ζ i) _

private lemma boxNeuronProcess_eq_zero_of_extinctInOne {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [G.LocallyFinite] (w : V → V → ℕ) {γ : ℝ} (hγ : 0 < γ)
    {N : ℕ} {ξ : NeuronConfig V} (hξ : totalPotential ξ ≤ N)
    {W : Finset V} (hW : ξ.support ⊆ W) {ω : NeuronClockSample V}
    (hpos : ∀ (c : NeuronClockIndex V) (k : ℕ), 0 < ω c k)
    (hlim : ∀ c : NeuronClockIndex V, Tendsto (fun n ↦ arrival streamCoord n (ω c)) atTop atTop)
    (hext : ω ∈ extinctInOneEvent γ N ξ) :
    boxNeuronProcess G w γ W ξ ω 1 = 0 := by
  classical
  let E := boxSpikeEvents W ω 1 ∪ boxLeakEvents G w γ W ξ ω 1
  let l := (let _ := neuronEventLinearOrder γ ω; E.sort (· ≤ ·))
  have hnosp : ∀ p ∈ l, ∀ j n, p = (.inl j, n) → j ∉ ξ.support := by
    intro p hp j n hEq hj
    subst hEq
    have hpE : (.inl j, n) ∈ E :=
      (let _ := neuronEventLinearOrder γ ω; (E.mem_sort (· ≤ ·)).mp hp)
    rcases Finset.mem_union.mp hpE with hpS | hpL
    · obtain ⟨j', _, n', hEq', _, hle⟩ := (mem_boxSpikeEvents_le_iff hlim).mp hpS
      rcases Prod.mk.inj hEq' with ⟨hjEq, rfl⟩
      cases Sum.inl.inj hjEq
      have h1 : 1 < ω (.inl j) 0 := hext.1 j hj
      have harr0 : streamArrival 1 0 (ω (.inl j)) = ω (.inl j) 0 := by
        rw [streamArrival_def]
        split_ifs
        · rw [div_one, streamPartialSum_succ, streamPartialSum_zero, zero_add,
            max_eq_left (hpos (.inl j) 0).le]
        · linarith
      have hmono := monotone_streamArrival 1 (ω (.inl j)) (Nat.zero_le n)
      linarith
    · obtain ⟨_, _, _, _, _, _, hEq, _⟩ := (mem_boxLeakEvents_iff G w).mp hpL
      cases hEq
  obtain ⟨hle_ξ, hsub_cnt⟩ := foldl_applyBoxEvent_extinct G w W ξ l ξ le_rfl hnosp
  ext i
  rw [boxNeuronProcess_def]
  change (l.foldl (applyBoxEvent G w W) ξ) i = 0
  by_cases hi : i ∈ ξ.support
  · have hmem_leak : ∀ m < ξ i, (.inr (i, 0), m) ∈ E := fun m hm ↦ by
      have hps_le : streamPartialSum (m + 1) (ω (.inr (i, 0))) ≤ γ := by
        have hsum : ∀ k : ℕ, streamPartialSum (k + 1) (ω (.inr (i, 0))) =
            ∑ r ∈ Finset.range (k + 1), ω (.inr (i, 0)) r := fun k ↦ by
          induction k with
          | zero => simp [streamPartialSum_succ, max_eq_left (hpos (.inr (i, 0)) 0).le]
          | succ k ihk =>
            rw [streamPartialSum_succ (k + 1), ihk,
              max_eq_left (hpos (.inr (i, 0)) (k + 1)).le, ← Finset.sum_range_succ]
        rw [hsum m]
        calc ∑ r ∈ Finset.range (m + 1), ω (.inr (i, 0)) r
            ≤ ∑ _r ∈ Finset.range (m + 1), (γ / ((N : ℝ) + 1)) := by
              refine Finset.sum_le_sum fun r hr ↦ hext.2 i hi r ?_
              have hr' := Finset.mem_range.mp hr
              omega
          _ = ((m + 1 : ℕ) : ℝ) * (γ / ((N : ℝ) + 1)) := by simp
          _ ≤ ((N : ℝ) + 1) * (γ / ((N : ℝ) + 1)) := by
              gcongr
              have hiN : ξ i ≤ N := (apply_le_totalPotential ξ i).trans hξ
              exact_mod_cast (by omega : m + 1 ≤ N + 1)
          _ = γ := mul_div_cancel₀ γ (by positivity)
      have hps_pos : 0 < streamPartialSum (m + 1) (ω (.inr (i, 0))) := by
        rw [streamPartialSum_succ]
        exact add_pos_of_nonneg_of_pos (streamPartialSum_nonneg _ _)
          (lt_max_of_lt_left (hpos (.inr (i, 0)) m))
      have harr_pos : 0 < streamArrival γ m (ω (.inr (i, 0))) := by
        rw [streamArrival_def, ite_eq_left hγ]
        exact div_pos hps_pos hγ
      have harr_le : streamArrival γ m (ω (.inr (i, 0))) ≤ 1 := by
        rw [streamArrival_def, ite_eq_left hγ]
        exact (div_le_one hγ).mpr hps_le
      have harr_nn : arrival streamCoord (m + 1) (ω (.inr (i, 0))) ≤ (γ * 1).toNNReal := by
        have : (arrival streamCoord (m + 1) (ω (.inr (i, 0))) : ℝ) ≤ ((γ * 1).toNNReal : ℝ) := by
          rw [coe_arrival_streamCoord, mul_one, Real.coe_toNNReal γ hγ.le]
          exact hps_le
        exact_mod_cast this
      have hk_pos : 0 < totalPotential ξ + lambdaSup G w * (boxSpikeEvents W ω 1).card := by
        have h1 : 1 ≤ ξ i := Nat.succ_le_of_lt (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi))
        exact lt_of_lt_of_le (h1.trans (apply_le_totalPotential ξ i)) (Nat.le_add_right _ _)
      exact Finset.mem_union_right _ ((mem_boxLeakEvents_iff G w).mpr
        ⟨i, hW hi, 0, hk_pos, m,
          Nat.lt_of_succ_le ((le_renewalCountNat_iff (hlim (.inr (i, 0)))).mpr harr_nn),
          rfl, harr_pos, harr_le⟩)
    have hcnt_ge : ξ i ≤ countLeakZero i l := by
      have hsub_img : (Finset.range (ξ i)).image (fun m ↦ (Sum.inr (i, 0), m)) ⊆
          (l.filter fun p ↦ decide (p.1 = .inr (i, 0))).toFinset := by
        intro p hp
        rcases Finset.mem_image.mp hp with ⟨m, hm, rfl⟩
        rw [List.mem_toFinset, List.mem_filter]
        refine ⟨(let _ := neuronEventLinearOrder γ ω; (E.mem_sort (· ≤ ·)).mpr
          (hmem_leak m (Finset.mem_range.mp hm))), by simp⟩
      have hcard_le : ξ i ≤ (l.filter fun p ↦ decide (p.1 = .inr (i, 0))).length := by
        have hinj : Function.Injective (fun m : ℕ ↦ ((Sum.inr (i, 0) : NeuronClockIndex V), m)) :=
          fun _ _ h ↦ (Prod.mk.inj h).2
        calc ξ i = ((Finset.range (ξ i)).image fun m ↦ (Sum.inr (i, 0), m)).card := by
              rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
          _ ≤ (l.filter fun p ↦ decide (p.1 = .inr (i, 0))).toFinset.card :=
              Finset.card_le_card hsub_img
          _ ≤ (l.filter fun p ↦ decide (p.1 = .inr (i, 0))).length := List.toFinset_card_le _
      have hlen_eq : ∀ l' : List (NeuronClockIndex V × ℕ),
          (l'.filter fun p ↦ decide (p.1 = .inr (i, 0))).length = countLeakZero i l' := fun l' ↦ by
        induction l' with
        | nil => rfl
        | cons r l' ihl =>
          simp only [List.filter_cons, countLeakZero]
          by_cases hr : r.1 = .inr (i, 0) <;> simp [hr, ihl, add_comm]
      rwa [hlen_eq] at hcard_le
    have hle0 := hsub_cnt i hi
    omega
  · have hξ0 : ξ i = 0 := Finsupp.notMem_support_iff.mp hi
    exact Nat.eq_zero_of_le_zero ((hle_ξ i).trans_eq hξ0)

/-- Uniform unit-time extinction probability lower bound: for any initial configuration `ξ` with
`totalPotential ξ ≤ N`, `ℙ(ξ_1^{ξ, γ} = 0) ≥ (e^{-1} (1 - e^{-γ / (N + 1)}))^N`. -/
theorem prob_extinct_at_one_ge {V : Type*} [DecidableEq V] [Countable V]
    (G : SimpleGraph V) [G.LocallyFinite] (w : V → V → ℕ) [IsValidWeightMatrix G w]
    {Δ : ℕ} (hdeg : ∀ v : V, G.degree v ≤ Δ) {γ : ℝ} (hγ : 0 < γ)
    {N : ℕ} {ξ : NeuronConfig V} (hξ : totalPotential ξ ≤ N) :
    (Real.exp (-1) * (1 - Real.exp (-(γ / ((N : ℝ) + 1))))) ^ N ≤
      (neuronGraphicalMeasure V).real {ω | neuronProcess G w γ ξ ω 1 = 0} := by
  let x : ℝ := γ / ((N : ℝ) + 1)
  have hx_pos : 0 < x := div_pos hγ (by positivity)
  have hprob_gt1 : poissonStreamMeasure {w : ℕ → ℝ | 1 < w 0} = ENNReal.ofReal (Real.exp (-1)) := by
    let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
    have hmap : poissonStreamMeasure.map (fun w : ℕ → ℝ ↦ w 0) = expMeasure 1 := by
      rw [poissonStreamMeasure_def, Measure.infinitePi_map_eval]
    have hpre : {w : ℕ → ℝ | 1 < w 0} = (fun w : ℕ → ℝ ↦ w 0) ⁻¹' Set.Ioi 1 := rfl
    rw [hpre, ← Measure.map_apply (measurable_pi_apply 0) measurableSet_Ioi, hmap,
      measure_Ioi_expMeasure one_pos 1]
    split_ifs <;> simp_all
  have hprob_leak (k : ℕ) :
      poissonStreamMeasure {w : ℕ → ℝ | ∀ m < k, w m ≤ x} =
        ENNReal.ofReal ((1 - Real.exp (-x)) ^ k) := by
    let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
    have heq : {w : ℕ → ℝ | ∀ m < k, w m ≤ x} =
        (Finset.range k : Set ℕ).pi fun _ ↦ Set.Iic x := by
      ext w; simp
    rw [heq, poissonStreamMeasure_def, Measure.infinitePi_pi _ fun _ _ ↦ measurableSet_Iic]
    have hIic : (expMeasure 1) (Set.Iic x) = ENNReal.ofReal (1 - Real.exp (-x)) := by
      have hreal : (expMeasure 1).real (Set.Iic x) = 1 - Real.exp (-x) := by
        rw [← compl_Ioi, measureReal_compl measurableSet_Ioi, probReal_univ,
          measureReal_Ioi_expMeasure one_pos x]
        split_ifs <;> [rw [one_mul]; linarith]
      rw [← hreal, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    rw [hIic, Finset.prod_const, Finset.card_range,
      ← ENNReal.ofReal_pow (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx_pos.le)))]
  let I₁ : Finset (NeuronClockIndex V) := ξ.support.image Sum.inl
  let I₂ : Finset (NeuronClockIndex V) := ξ.support.image fun i ↦ Sum.inr (i, 0)
  have hdisj : Disjoint I₁ I₂ := by
    rw [Finset.disjoint_left]
    rintro c hc1 hc2
    rcases Finset.mem_image.mp hc1 with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp hc2 with ⟨j, _, hEq⟩
    cases hEq
  let A : NeuronClockIndex V → Set (ℕ → ℝ)
    | .inl _ => {w | 1 < w 0}
    | .inr (i, _) => {w | ∀ m < ξ i, w m ≤ x}
  have hAm : ∀ c ∈ I₁ ∪ I₂, MeasurableSet (A c) := fun c _ ↦ by
    rcases c with i | ⟨i, k⟩
    · exact (measurable_pi_apply 0) measurableSet_Ioi
    · dsimp only [A]
      have heq : {w : ℕ → ℝ | ∀ m < ξ i, w m ≤ x} =
          (Finset.range (ξ i) : Set ℕ).pi fun _ ↦ Set.Iic x := by
        ext w; simp
      rw [heq]
      exact MeasurableSet.pi (Finset.countable_toSet _) fun _ _ ↦ measurableSet_Iic
  have hext_eq :
      extinctInOneEvent γ N ξ = ((I₁ ∪ I₂ : Finset (NeuronClockIndex V)) : Set _).pi A := by
    ext ω
    simp only [extinctInOneEvent, Set.mem_ofPred_eq, Set.mem_pi, Finset.mem_coe, Finset.mem_union,
      Finset.mem_image, I₁, I₂]
    constructor
    · rintro ⟨h1, h2⟩ c (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
      · exact h1 i hi
      · exact h2 i hi
    · intro h
      refine ⟨fun i hi ↦ h (.inl i) (Or.inl ⟨i, hi, rfl⟩),
        fun i hi ↦ h (.inr (i, 0)) (Or.inr ⟨i, hi, rfl⟩)⟩
  have hmeas_ext : (neuronGraphicalMeasure V).real (extinctInOneEvent γ N ξ) =
      (Real.exp (-1)) ^ ξ.support.card * (1 - Real.exp (-x)) ^ totalPotential ξ := by
    have hm : (neuronGraphicalMeasure V) (extinctInOneEvent γ N ξ) =
        ENNReal.ofReal
          ((Real.exp (-1)) ^ ξ.support.card * (1 - Real.exp (-x)) ^ totalPotential ξ) := by
      rw [hext_eq, neuronGraphicalMeasure_def, Measure.infinitePi_pi _ hAm, Finset.prod_union hdisj]
      have hp1 : ∏ c ∈ I₁, poissonStreamMeasure (A c) =
          ENNReal.ofReal ((Real.exp (-1)) ^ ξ.support.card) := by
        rw [Finset.prod_image (fun _ _ _ _ h ↦ Sum.inl.inj h)]
        simp only [A, hprob_gt1, Finset.prod_const, ← ENNReal.ofReal_pow (Real.exp_nonneg _)]
      have hp2 : ∏ c ∈ I₂, poissonStreamMeasure (A c) =
          ENNReal.ofReal ((1 - Real.exp (-x)) ^ totalPotential ξ) := by
        rw [Finset.prod_image (fun _ _ _ _ h ↦ (Prod.mk.inj (Sum.inr.inj h)).1)]
        have hsub_nn : 0 ≤ 1 - Real.exp (-x) :=
          sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
        calc ∏ i ∈ ξ.support, poissonStreamMeasure (A (.inr (i, 0)))
            = ∏ i ∈ ξ.support, ENNReal.ofReal ((1 - Real.exp (-x)) ^ ξ i) := by
              refine Finset.prod_congr rfl fun i _ ↦ hprob_leak (ξ i)
          _ = ENNReal.ofReal (∏ i ∈ ξ.support, (1 - Real.exp (-x)) ^ ξ i) := by
              rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ pow_nonneg hsub_nn _)]
          _ = ENNReal.ofReal ((1 - Real.exp (-x)) ^ ∑ i ∈ ξ.support, ξ i) := by
              rw [Finset.prod_pow_eq_pow_sum]
          _ = ENNReal.ofReal ((1 - Real.exp (-x)) ^ totalPotential ξ) := rfl
      rw [hp1, hp2, ← ENNReal.ofReal_mul (pow_nonneg (Real.exp_nonneg _) _)]
    rw [measureReal_def, hm, ENNReal.toReal_ofReal (mul_nonneg (pow_nonneg (Real.exp_nonneg _) _)
      (pow_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))) _))]
  have hae_sub : extinctInOneEvent γ N ξ ≤ᵐ[neuronGraphicalMeasure V]
      {ω | neuronProcess G w γ ξ ω 1 = 0} := by
    filter_upwards [ae_mem_goodNeuronSample,
      ae_eventually_boxNeuronProcess_eq_neuronProcess G w hdeg γ ξ 1] with ω hgood ⟨K, hK⟩ hext
    rw [← hK K le_rfl 1 le_rfl]
    exact boxNeuronProcess_eq_zero_of_extinctInOne G w hγ hξ Finset.subset_union_right
      (mem_goodNeuronSample_iff.mp hgood).1 (mem_goodNeuronSample_iff.mp hgood).2.1 hext
  have hle_prob : (neuronGraphicalMeasure V).real (extinctInOneEvent γ N ξ) ≤
      (neuronGraphicalMeasure V).real {ω | neuronProcess G w γ ξ ω 1 = 0} :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hae_sub)
  have hpow1 : (Real.exp (-1)) ^ N ≤ (Real.exp (-1)) ^ ξ.support.card :=
    pow_le_pow_of_le_one (Real.exp_nonneg _) (Real.exp_le_one_iff.mpr (by norm_num))
      ((card_support_le_totalPotential ξ).trans hξ)
  have hsub_nn : 0 ≤ 1 - Real.exp (-x) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
  have hsub_le : 1 - Real.exp (-x) ≤ 1 := sub_le_self 1 (Real.exp_nonneg _)
  have hpow2 : (1 - Real.exp (-x)) ^ N ≤ (1 - Real.exp (-x)) ^ totalPotential ξ :=
    pow_le_pow_of_le_one hsub_nn hsub_le hξ
  calc (Real.exp (-1) * (1 - Real.exp (-x))) ^ N
      = (Real.exp (-1)) ^ N * (1 - Real.exp (-x)) ^ N := mul_pow _ _ _
    _ ≤ (Real.exp (-1)) ^ ξ.support.card * (1 - Real.exp (-x)) ^ totalPotential ξ :=
        mul_le_mul hpow1 hpow2 (pow_nonneg hsub_nn _) (pow_nonneg (Real.exp_nonneg _) _)
    _ = (neuronGraphicalMeasure V).real (extinctInOneEvent γ N ξ) := hmeas_ext.symm
    _ ≤ (neuronGraphicalMeasure V).real {ω | neuronProcess G w γ ξ ω 1 = 0} := hle_prob

private lemma measurableSpace_comap_neuronBefore_le {V : Type*} {γ s₁ s₂ : ℝ}
    (hγ : 0 ≤ γ) (hs : s₁ ≤ s₂) :
    MeasurableSpace.comap (neuronBefore (V := V) γ s₁) inferInstance ≤
      MeasurableSpace.comap (neuronBefore (V := V) γ s₂) inferInstance := by
  rintro s ⟨t, ht, rfl⟩
  refine ⟨neuronBefore γ s₁ ⁻¹' t, (measurable_neuronBefore γ s₁) ht, ?_⟩
  ext ω
  simp only [Set.mem_preimage, neuronBefore_neuronBefore_of_le hγ hs]

private def neuronFiltration {V : Type*} {γ : ℝ} (hγ : 0 ≤ γ) :
    Filtration ℕ (inferInstance : MeasurableSpace (NeuronClockSample V)) where
  seq M := MeasurableSpace.comap (neuronBefore γ (M : ℝ)) inferInstance
  mono' {_ _} hij := measurableSpace_comap_neuronBefore_le hγ (Nat.cast_le.mpr hij)
  le' M := (measurable_neuronBefore γ (M : ℝ)).comap_le

private lemma extinctConst_bounds {γ : ℝ} (hγ : 0 < γ) (N : ℕ) :
    let c : ℝ := (Real.exp (-1) * (1 - Real.exp (-(γ / ((N : ℝ) + 1))))) ^ N
    0 < c ∧ c ≤ 1 := by
  intro c
  have h1_pos : 0 < Real.exp (-1) := Real.exp_pos _
  have h1_le : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
  have hx_pos : 0 < γ / ((N : ℝ) + 1) := div_pos hγ (by positivity)
  have h2_pos : 0 < 1 - Real.exp (-(γ / ((N : ℝ) + 1))) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hx_pos))
  have h2_le : 1 - Real.exp (-(γ / ((N : ℝ) + 1))) ≤ 1 := sub_le_self 1 (Real.exp_nonneg _)
  refine ⟨pow_pos (mul_pos h1_pos h2_pos) N, pow_le_one₀ (mul_nonneg h1_pos.le h2_pos.le) ?_⟩
  calc Real.exp (-1) * (1 - Real.exp (-(γ / ((N : ℝ) + 1))))
      ≤ 1 * 1 := mul_le_mul h1_le h2_le h2_pos.le zero_le_one
    _ = 1 := one_mul 1

private lemma prob_inter_globalSurvival_dyadic_le {V : Type*} [DecidableEq V] [Countable V]
    (G : SimpleGraph V) [G.LocallyFinite] (w : V → V → ℕ) [IsValidWeightMatrix G w]
    {Δ : ℕ} (hdeg : ∀ v : V, G.degree v ≤ Δ) {γ : ℝ} (hγ : 0 < γ)
    (η : NeuronConfig V) (N M L m : ℕ)
    (F : Set (NeuronClockSample V)) (hF : MeasurableSet[neuronFiltration hγ.le M] F) :
    let μ := neuronGraphicalMeasure V
    let c : ℝ := (Real.exp (-1) * (1 - Real.exp (-(γ / ((N : ℝ) + 1))))) ^ N
    let t (j : ℕ) : ℝ := (M : ℝ) + (j : ℝ) / (2 : ℝ) ^ m
    let H (j : ℕ) : Set (NeuronClockSample V) :=
      {ω | totalPotential (neuronProcess G w γ η (neuronBefore γ (t j) ω) (t j)) ≤ N}
    μ (neuronGlobalSurvivalEvent G w γ η ∩ (⋃ j < (L - M) * 2 ^ m, H j) ∩ F) ≤
      ENNReal.ofReal (1 - c) * μ F := by
  intro μ c t H
  let K := (L - M) * 2 ^ m
  let E (j : ℕ) : Set (NeuronClockSample V) := (⋂ i < j, (H i)ᶜ) ∩ H j
  have hH_meas (j : ℕ) :
      MeasurableSet[MeasurableSpace.comap (neuronBefore γ (t j)) inferInstance] (H j) := by
    refine ⟨{ω' | totalPotential (neuronProcess G w γ η ω' (t j)) ≤ N},
      measurableSet_le (measurable_totalPotential_neuronProcess G w γ η (t j)) measurable_const,
      rfl⟩
  have ht_mono : Monotone t := fun i j hij ↦ by dsimp [t]; gcongr
  have hE_meas (j : ℕ) :
      MeasurableSet[MeasurableSpace.comap (neuronBefore γ (t j)) inferInstance] (E j) := by
    refine MeasurableSet.inter ?_ (hH_meas j)
    refine MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun hi ↦ ?_
    exact (measurableSpace_comap_neuronBefore_le hγ.le (ht_mono hi.le) _ (hH_meas i)).compl
  have ht0 (j : ℕ) : 0 ≤ t j := by dsimp [t]; positivity
  have hM_le (j : ℕ) : (M : ℝ) ≤ t j := by
    dsimp [t]; linarith [show (0 : ℝ) ≤ j / 2 ^ m by positivity]
  have hF_meas (j : ℕ) :
      MeasurableSet[MeasurableSpace.comap (neuronBefore γ (t j)) inferInstance] F :=
    measurableSpace_comap_neuronBefore_le hγ.le (hM_le j) _ hF
  have hOmega_eq : neuronGlobalSurvivalEvent G w γ η =ᵐ[μ]
      ⋂ n : ℕ, {ω | 1 ≤ totalPotential (neuronProcess G w γ η ω (n : ℝ))} :=
    (ae_iff_neuronGlobalSurvivalEvent_nat G w hdeg γ η).mono fun ω hω ↦
      hω.trans (by simp [Set.mem_iInter])
  let Ω' : Set (NeuronClockSample V) :=
    ⋂ n : ℕ, {ω | 1 ≤ totalPotential (neuronProcess G w γ η ω (n : ℝ))}
  have hΩ'_meas : MeasurableSet Ω' := MeasurableSet.iInter fun n ↦
    measurableSet_le measurable_const (measurable_totalPotential_neuronProcess G w γ η (n : ℝ))
  have hstep (j : ℕ) : μ (Ω' ∩ (E j ∩ F)) ≤ ENNReal.ofReal (1 - c) * μ (E j ∩ F) := by
    let S_N := {ξ₀ : NeuronConfig V // totalPotential ξ₀ ≤ N}
    let _ : Countable S_N := inferInstance
    let ξFn (ω : NeuronClockSample V) : NeuronConfig V :=
      neuronProcess G w γ η (neuronBefore γ (t j) ω) (t j)
    let A (ξ₀ : S_N) : Set (NeuronClockSample V) := {ω | ξFn ω = ξ₀.1} ∩ (E j ∩ F)
    have hA_meas_bef (ξ₀ : S_N) :
        MeasurableSet[MeasurableSpace.comap (neuronBefore γ (t j)) inferInstance] (A ξ₀) := by
      refine MeasurableSet.inter ?_ ((hE_meas j).inter (hF_meas j))
      exact ⟨{ω' | neuronProcess G w γ η ω' (t j) = ξ₀.1},
        measurableSet_eq_neuronProcess G w γ η (t j) ξ₀.1, rfl⟩
    have hA_meas (ξ₀ : S_N) : MeasurableSet (A ξ₀) :=
      (measurable_neuronBefore γ (t j)).comap_le _ (hA_meas_bef ξ₀)
    have hA_disj : Pairwise (Disjoint on A) := fun a b hab ↦ Set.disjoint_left.mpr fun ω ha hb ↦
      hab (Subtype.ext (ha.1.symm.trans hb.1))
    have hA_union : (⋃ ξ₀ : S_N, A ξ₀) = E j ∩ F := by
      ext ω
      simp only [Set.mem_iUnion, A, Set.mem_inter_iff, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨_, _, hEj, hFω⟩; exact ⟨hEj, hFω⟩
      · rintro ⟨hEj, hFω⟩; exact ⟨⟨ξFn ω, hEj.2⟩, rfl, hEj, hFω⟩
    have hA_piece (ξ₀ : S_N) : μ (Ω' ∩ A ξ₀) ≤ ENNReal.ofReal (1 - c) * μ (A ξ₀) := by
      let B : Set (NeuronClockSample V) := {ω' | 1 ≤ totalPotential (neuronProcess G w γ ξ₀.1 ω' 1)}
      have hB_meas : MeasurableSet B :=
        measurableSet_le measurable_const (measurable_totalPotential_neuronProcess G w γ ξ₀.1 1)
      have hB_pre_meas :
          MeasurableSet[MeasurableSpace.comap (neuronRestart γ (t j)) inferInstance]
            (neuronRestart γ (t j) ⁻¹' B) :=
        ⟨B, hB_meas, rfl⟩
      have hae_inc : Ω' ∩ A ξ₀ ≤ᵐ[μ] A ξ₀ ∩ neuronRestart γ (t j) ⁻¹' B := by
        filter_upwards [hOmega_eq,
          ae_neuronProcess_add_eq_neuronRestart G w hdeg hγ.le (ht0 j) zero_le_one,
          ae_neuronProcess_eq_neuronBefore G w γ (ht0 j)] with ω hOm hadd hbef ⟨hΩ'ω, hAω⟩
        refine ⟨hAω, ?_⟩
        have hsurv : ω ∈ neuronGlobalSurvivalEvent G w γ η := hOm.mpr hΩ'ω
        have h1 : 1 ≤ totalPotential (neuronProcess G w γ η ω (t j + 1)) :=
          (mem_neuronGlobalSurvivalEvent_iff.mp hsurv) (t j + 1) (add_nonneg (ht0 j) zero_le_one)
        have h2 : neuronProcess G w γ η ω (t j) = ξ₀.1 := by
          rw [← hbef η (t j) le_rfl]; exact hAω.1
        rw [hadd η, h2] at h1
        exact h1
      have hm1 : μ (Ω' ∩ A ξ₀) ≤ μ (A ξ₀ ∩ neuronRestart γ (t j) ⁻¹' B) :=
        measure_mono_ae hae_inc
      have hind := (indepFun_neuronBefore_neuronRestart (V := V) γ (t j)).meas_inter
        (hA_meas_bef ξ₀) hB_pre_meas
      have hmp := (measurePreserving_neuronRestart (V := V) γ (t j)).measure_preimage
        hB_meas.nullMeasurableSet
      have hB_le : μ.real B ≤ 1 - c := by
        have hcomp : Bᶜ = {ω' | neuronProcess G w γ ξ₀.1 ω' 1 = 0} := by
          ext ω'; simp [B, Nat.one_le_iff_ne_zero]
        have hext := prob_extinct_at_one_ge G w hdeg hγ ξ₀.2
        rw [← hcomp, measureReal_compl hB_meas, probReal_univ] at hext
        linarith
      have hB_le_e : μ B ≤ ENNReal.ofReal (1 - c) := by
        rw [← ENNReal.ofReal_toReal (measure_ne_top μ B)]
        exact ENNReal.ofReal_le_ofReal hB_le
      calc μ (Ω' ∩ A ξ₀)
          ≤ μ (A ξ₀ ∩ neuronRestart γ (t j) ⁻¹' B) := hm1
        _ = μ (A ξ₀) * μ (neuronRestart γ (t j) ⁻¹' B) := hind
        _ = μ (A ξ₀) * μ B := by rw [hmp]
        _ ≤ μ (A ξ₀) * ENNReal.ofReal (1 - c) := by gcongr
        _ = ENNReal.ofReal (1 - c) * μ (A ξ₀) := mul_comm _ _
    have hdisj_inter : Pairwise (Disjoint on fun ξ₀ : S_N ↦ Ω' ∩ A ξ₀) := fun a b hab ↦
      (hA_disj hab).mono Set.inter_subset_right Set.inter_subset_right
    have hmeas_inter (ξ₀ : S_N) : MeasurableSet (Ω' ∩ A ξ₀) := hΩ'_meas.inter (hA_meas ξ₀)
    calc μ (Ω' ∩ (E j ∩ F))
        = μ (⋃ ξ₀ : S_N, Ω' ∩ A ξ₀) := by rw [← Set.inter_iUnion, hA_union]
      _ = ∑' ξ₀ : S_N, μ (Ω' ∩ A ξ₀) := measure_iUnion hdisj_inter hmeas_inter
      _ ≤ ∑' ξ₀ : S_N, ENNReal.ofReal (1 - c) * μ (A ξ₀) :=
          tsum_le_tsum hA_piece
      _ = ENNReal.ofReal (1 - c) * ∑' ξ₀ : S_N, μ (A ξ₀) := ENNReal.tsum_mul_left
      _ = ENNReal.ofReal (1 - c) * μ (E j ∩ F) := by
          rw [← measure_iUnion hA_disj hA_meas, hA_union]
  have hE_disj : Pairwise (Disjoint on E) := fun i j hij ↦ by
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact Set.disjoint_left.mpr fun ω hi hj ↦ (Set.mem_iInter₂.mp hj.1 i hlt) hi.2
    · exact Set.disjoint_left.mpr fun ω hi hj ↦ (Set.mem_iInter₂.mp hi.1 j hgt) hj.2
  have hE_union : (⋃ j ∈ Finset.range K, E j) = ⋃ j < K, H j := by
    ext ω
    simp only [Set.mem_iUnion, Finset.mem_range, exists_prop]
    constructor
    · rintro ⟨j, hj, _, hHj⟩; exact ⟨j, hj, hHj⟩
    · rintro ⟨j, hj, hHj⟩
      classical
      have hex : ∃ k : ℕ, ω ∈ H k := ⟨j, hHj⟩
      refine ⟨Nat.find hex, ?_, ?_, Nat.find_spec hex⟩
      · exact (Nat.find_min' hex hHj).trans_lt hj
      · exact Set.mem_iInter₂.mpr fun i hi ↦ Nat.find_min hex hi
  have hE_meas_m0 (j : ℕ) : MeasurableSet (E j) :=
    (measurable_neuronBefore γ (t j)).comap_le _ (hE_meas j)
  have hF_meas_m0 : MeasurableSet F :=
    (measurable_neuronBefore γ (M : ℝ)).comap_le _ hF
  have hEF_disj : Pairwise (Disjoint on fun j : ℕ ↦ E j ∩ F) := fun i j hij ↦
    (hE_disj hij).mono Set.inter_subset_left Set.inter_subset_left
  have hOEF_disj : Pairwise (Disjoint on fun j : ℕ ↦ Ω' ∩ (E j ∩ F)) := fun i j hij ↦
    (hEF_disj hij).mono Set.inter_subset_right Set.inter_subset_right
  have hcongr : neuronGlobalSurvivalEvent G w γ η ∩ (⋃ j < K, H j) ∩ F =ᵐ[μ]
      Ω' ∩ ((⋃ j ∈ Finset.range K, E j) ∩ F) := by
    filter_upwards [hOmega_eq] with ω hω
    have hU : (ω ∈ ⋃ j < K, H j) ↔ (ω ∈ ⋃ j ∈ Finset.range K, E j) := by rw [hE_union]
    simp only [Set.mem_inter_iff, hU]
    exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨hω.mp h1, h2, h3⟩,
      fun ⟨h1, h2, h3⟩ ↦ ⟨⟨hω.mpr h1, h2⟩, h3⟩⟩
  rw [measure_congr hcongr]
  calc μ (Ω' ∩ ((⋃ j ∈ Finset.range K, E j) ∩ F))
      = μ (⋃ j ∈ Finset.range K, (Ω' ∩ (E j ∩ F))) := by
        rw [Set.iUnion₂_inter, Set.inter_iUnion₂]
    _ = ∑ j ∈ Finset.range K, μ (Ω' ∩ (E j ∩ F)) :=
        measure_biUnion_finset (fun i _ j _ hij ↦ hOEF_disj hij)
          fun j _ ↦ hΩ'_meas.inter ((hE_meas_m0 j).inter hF_meas_m0)
    _ ≤ ∑ j ∈ Finset.range K, ENNReal.ofReal (1 - c) * μ (E j ∩ F) :=
        Finset.sum_le_sum fun j _ ↦ hstep j
    _ = ENNReal.ofReal (1 - c) * ∑ j ∈ Finset.range K, μ (E j ∩ F) := by
        rw [← Finset.mul_sum]
    _ = ENNReal.ofReal (1 - c) * μ (⋃ j ∈ Finset.range K, (E j ∩ F)) := by
        rw [measure_biUnion_finset (fun i _ j _ hij ↦ hEF_disj hij)
          fun j _ ↦ (hE_meas_m0 j).inter hF_meas_m0]
    _ = ENNReal.ofReal (1 - c) * μ ((⋃ j ∈ Finset.range K, E j) ∩ F) := by
        rw [Set.iUnion₂_inter]
    _ ≤ ENNReal.ofReal (1 - c) * μ F := by gcongr; exact Set.inter_subset_right

private lemma ae_neuronProcess_eq_neuronBefore_rat {V : Type*} [DecidableEq V] [Countable V]
    (G : SimpleGraph V) [G.LocallyFinite] (w : V → V → ℕ) (γ : ℝ) (η : NeuronConfig V) :
    ∀ᵐ ω ∂(neuronGraphicalMeasure V), ∀ q : ℚ, 0 ≤ q →
      neuronProcess G w γ η (neuronBefore γ (q : ℝ) ω) (q : ℝ) =
        neuronProcess G w γ η ω (q : ℝ) :=
  ae_all_iff.mpr fun q ↦ by
    by_cases hq : (0 : ℚ) ≤ q
    · exact (ae_neuronProcess_eq_neuronBefore G w γ (Rat.cast_nonneg.mpr hq)).mono
        fun ω h _ ↦ h η (q : ℝ) le_rfl
    · exact ae_of_all _ fun _ h ↦ absurd h hq

private lemma prob_inter_globalSurvival_hitting_le {V : Type*} [DecidableEq V] [Countable V]
    (G : SimpleGraph V) [G.LocallyFinite] (w : V → V → ℕ) [IsValidWeightMatrix G w]
    {Δ : ℕ} (hdeg : ∀ v : V, G.degree v ≤ Δ) {γ : ℝ} (hγ : 0 < γ)
    (η : NeuronConfig V) (N M : ℕ)
    (F : Set (NeuronClockSample V)) (hF : MeasurableSet[neuronFiltration hγ.le M] F) :
    let μ := neuronGraphicalMeasure V
    let c : ℝ := (Real.exp (-1) * (1 - Real.exp (-(γ / ((N : ℝ) + 1))))) ^ N
    let U_M : Set (NeuronClockSample V) :=
      {ω | ∃ t : ℝ, (M : ℝ) ≤ t ∧ totalPotential (neuronProcess G w γ η ω t) ≤ N}
    μ (neuronGlobalSurvivalEvent G w γ η ∩ U_M ∩ F) ≤ ENNReal.ofReal (1 - c) * μ F := by
  intro μ c U_M
  let U_ML (L : ℕ) : Set (NeuronClockSample V) :=
    {ω | ∃ t ∈ Set.Ico (M : ℝ) (L : ℝ), totalPotential (neuronProcess G w γ η ω t) ≤ N}
  let A_m (L m : ℕ) : Set (NeuronClockSample V) :=
    ⋃ j < (L - M) * 2 ^ m,
      {ω | totalPotential (neuronProcess G w γ η (neuronBefore γ ((M : ℝ) + j / 2 ^ m) ω)
        ((M : ℝ) + j / 2 ^ m)) ≤ N}
  have hML_bound (L : ℕ) (hML : M < L) :
      μ (neuronGlobalSurvivalEvent G w γ η ∩ U_ML L ∩ F) ≤ ENNReal.ofReal (1 - c) * μ F := by
    let B (m : ℕ) : Set (NeuronClockSample V) :=
      neuronGlobalSurvivalEvent G w γ η ∩ A_m L m ∩ F
    have hB_mono : Monotone B := fun m₁ m₂ hm ω ⟨⟨h1, h2⟩, h3⟩ ↦ by
      refine ⟨⟨h1, ?_⟩, h3⟩
      simp only [A_m, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop] at h2 ⊢
      obtain ⟨j, hj, hpot⟩ := h2
      let d := 2 ^ (m₂ - m₁)
      have hm_eq : (M : ℝ) + (j : ℝ) / (2 : ℝ) ^ m₁ =
          (M : ℝ) + ((j * d : ℕ) : ℝ) / (2 : ℝ) ^ m₂ := by
        have hd : (2 : ℝ) ^ m₂ = (2 : ℝ) ^ m₁ * (d : ℝ) := by
          dsimp [d]
          rw [Nat.cast_pow, Nat.cast_ofNat, ← pow_add, show m₁ + (m₂ - m₁) = m₂ by omega]
        have hd0 : (d : ℝ) ≠ 0 := by positivity
        push_cast; rw [hd]; field_simp
      refine ⟨j * d, ?_, ?_⟩
      · have hd_pos : 2 ^ m₂ = 2 ^ m₁ * d := by
          dsimp [d]; rw [← pow_add, show m₁ + (m₂ - m₁) = m₂ by omega]
        rw [hd_pos, ← mul_assoc]
        exact Nat.mul_lt_mul_of_pos_right hj (Nat.pow_pos (by norm_num))
      · rwa [← hm_eq]
    have hU_sub : neuronGlobalSurvivalEvent G w γ η ∩ U_ML L ∩ F ≤ᵐ[μ] ⋃ m : ℕ, B m := by
      filter_upwards [ae_rightContinuous_neuronProcess G w hdeg γ,
        ae_neuronProcess_eq_neuronBefore_rat G w γ η] with
          ω hrc hrat ⟨⟨hsurv, ⟨t, ⟨htM, htL⟩, hpot⟩⟩, hFω⟩
      have ht0 : 0 ≤ t := (Nat.cast_nonneg M).trans htM
      obtain ⟨δ, hδ_pos, hconst⟩ := hrc η t ht0
      let eps := min δ ((L : ℝ) - t)
      have heps_pos : 0 < eps := lt_min hδ_pos (sub_pos.mpr htL)
      obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one heps_pos (by norm_num : (1 / 2 : ℝ) < 1)
      have hm_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
      have hm_inv : 1 / (2 : ℝ) ^ m < eps := by simpa [one_div, inv_pow] using hm
      let j : ℕ := Nat.ceil ((t - M) * (2 : ℝ) ^ m)
      have hj_nn : 0 ≤ (t - M) * (2 : ℝ) ^ m := mul_nonneg (sub_nonneg.mpr htM) hm_pos.le
      have hj_ge : (t - M) * (2 : ℝ) ^ m ≤ j := Nat.le_ceil _
      have hj_lt : (j : ℝ) < (t - M) * (2 : ℝ) ^ m + 1 := Nat.ceil_lt_add_one hj_nn
      let t_j : ℝ := (M : ℝ) + (j : ℝ) / (2 : ℝ) ^ m
      have ht_le : t ≤ t_j := by
        dsimp [t_j]; rw [← sub_le_iff_le_add', le_div_iff₀ hm_pos]; exact hj_ge
      have ht_lt : t_j < t + eps := by
        dsimp [t_j]
        have h1 : (j : ℝ) / (2 : ℝ) ^ m < t - M + 1 / (2 : ℝ) ^ m := by
          rw [div_lt_iff₀ hm_pos]; linarith [show (t - M + 1 / (2 : ℝ) ^ m) * (2 : ℝ) ^ m =
            (t - M) * (2 : ℝ) ^ m + 1 by field_simp]
        linarith
      have htj_Icc : t_j ∈ Set.Icc t (t + δ) :=
        ⟨ht_le, by linarith [min_le_left δ ((L : ℝ) - t)]⟩
      have htj_ltL : t_j < L := by linarith [min_le_right δ ((L : ℝ) - t)]
      have hj_bound : j < (L - M) * 2 ^ m := by
        have h1 : (j : ℝ) < ((L - M : ℕ) : ℝ) * (2 : ℝ) ^ m := by
          have hLM : ((L - M : ℕ) : ℝ) = (L : ℝ) - (M : ℝ) := by
            rw [Nat.cast_sub hML.le]
          rw [hLM]
          dsimp [t_j] at htj_ltL
          rw [← lt_sub_iff_add_lt', div_lt_iff₀ hm_pos] at htj_ltL
          exact htj_ltL
        exact_mod_cast h1
      let q : ℚ := (M : ℚ) + (j : ℚ) / (2 : ℚ) ^ m
      have hq_nn : 0 ≤ q := by positivity
      have hq_eq : (q : ℝ) = t_j := by dsimp [q, t_j]; push_cast; rfl
      refine Set.mem_iUnion.mpr ⟨m, ⟨⟨hsurv, ?_⟩, hFω⟩⟩
      refine Set.mem_iUnion₂.mpr ⟨j, hj_bound, ?_⟩
      change totalPotential (neuronProcess G w γ η (neuronBefore γ t_j ω) t_j) ≤ N
      rw [← hq_eq, hrat q hq_nn, hq_eq, hconst t_j htj_Icc]
      exact hpot
    calc μ (neuronGlobalSurvivalEvent G w γ η ∩ U_ML L ∩ F)
        ≤ μ (⋃ m : ℕ, B m) := measure_mono_ae hU_sub
      _ = ⨆ m : ℕ, μ (B m) := hB_mono.directed_le.measure_iUnion
      _ ≤ ENNReal.ofReal (1 - c) * μ F := iSup_le fun m ↦
          prob_inter_globalSurvival_dyadic_le G w hdeg hγ η N M L m F hF
  let C (k : ℕ) : Set (NeuronClockSample V) :=
    neuronGlobalSurvivalEvent G w γ η ∩ U_ML (M + 1 + k) ∩ F
  have hC_mono : Monotone C := fun k₁ k₂ hk ω ⟨⟨h1, t, ⟨ht1, ht2⟩, hpot⟩, h3⟩ ↦
    ⟨⟨h1, t, ⟨ht1, ht2.trans_le (by exact_mod_cast (by omega : M + 1 + k₁ ≤ M + 1 + k₂))⟩, hpot⟩,
      h3⟩
  have hU_eq : neuronGlobalSurvivalEvent G w γ η ∩ U_M ∩ F = ⋃ k : ℕ, C k := by
    ext ω
    simp only [Set.mem_inter_iff, U_M, U_ML, Set.mem_ofPred_eq, Set.mem_iUnion, C, Set.mem_Ico]
    constructor
    · rintro ⟨⟨h1, t, htM, hpot⟩, h3⟩
      obtain ⟨k, hk⟩ := exists_nat_gt (t - (M + 1))
      refine ⟨k, ⟨h1, t, ⟨htM, ?_⟩, hpot⟩, h3⟩
      push_cast; linarith
    · rintro ⟨k, ⟨h1, t, ⟨htM, _⟩, hpot⟩, h3⟩
      exact ⟨⟨h1, t, htM, hpot⟩, h3⟩
  rw [hU_eq, hC_mono.directed_le.measure_iUnion]
  exact iSup_le fun k ↦ hML_bound (M + 1 + k) (by omega)

/-- **Lemma 1 (`\label{Lem1}`):** Almost surely on the global survival event
`neuronGlobalSurvivalEvent G w γ η` (`γ > 0`), the total membrane potential diverges to `∞`. -/
theorem ae_tendsto_totalPotential_atTop_on_globalSurvival {V : Type*} [DecidableEq V]
    [Countable V] (G : SimpleGraph V) [G.LocallyFinite] (w : V → V → ℕ)
    [IsValidWeightMatrix G w] {Δ : ℕ} (hdeg : ∀ v : V, G.degree v ≤ Δ)
    {γ : ℝ} (hγ : 0 < γ) (η : NeuronConfig V) :
    ∀ᵐ ω ∂(neuronGraphicalMeasure V),
      ω ∈ neuronGlobalSurvivalEvent G w γ η →
        Tendsto (fun t : ℝ ↦ totalPotential (neuronProcess G w γ η ω t)) atTop atTop := by
  let μ := neuronGraphicalMeasure V
  let ℱ := neuronFiltration (V := V) hγ.le
  have hae_N (N : ℕ) : ∀ᵐ ω ∂μ,
      ω ∈ neuronGlobalSurvivalEvent G w γ η →
        ∃ M : ℕ, ∀ t : ℝ, (M : ℝ) ≤ t → N < totalPotential (neuronProcess G w γ η ω t) := by
    let c : ℝ := (Real.exp (-1) * (1 - Real.exp (-(γ / ((N : ℝ) + 1))))) ^ N
    obtain ⟨hc_pos, hc_le⟩ := extinctConst_bounds hγ N
    let U (M : ℕ) : Set (NeuronClockSample V) :=
      {ω | ∃ t : ℝ, (M : ℝ) ≤ t ∧ totalPotential (neuronProcess G w γ η ω t) ≤ N}
    let W : Set (NeuronClockSample V) := neuronGlobalSurvivalEvent G w γ η ∩ ⋂ M : ℕ, U M
    let Ω' : Set (NeuronClockSample V) :=
      ⋂ n : ℕ, {ω | 1 ≤ totalPotential (neuronProcess G w γ η (neuronBefore γ (n : ℝ) ω) (n : ℝ))}
    let U' (M : ℕ) : Set (NeuronClockSample V) :=
      ⋃ q : {q : ℚ // (M : ℝ) ≤ (q : ℝ)},
        {ω | totalPotential (neuronProcess G w γ η (neuronBefore γ (q.1 : ℝ) ω) (q.1 : ℝ)) ≤ N}
    let W' : Set (NeuronClockSample V) := Ω' ∩ ⋂ M : ℕ, U' M
    have hΩ'_meas : MeasurableSet[⨆ M, ℱ M] Ω' := by
      refine MeasurableSet.iInter fun n ↦ ?_
      have hn : MeasurableSet[ℱ n]
          {ω | 1 ≤ totalPotential (neuronProcess G w γ η (neuronBefore γ (n : ℝ) ω) (n : ℝ))} :=
        ⟨{ω' | 1 ≤ totalPotential (neuronProcess G w γ η ω' (n : ℝ))},
          measurableSet_le measurable_const
            (measurable_totalPotential_neuronProcess G w γ η (n : ℝ)),
          rfl⟩
      exact (le_iSup (fun M ↦ ℱ M) n) _ hn
    have hU'_meas (M : ℕ) : MeasurableSet[⨆ K, ℱ K] (U' M) := by
      refine MeasurableSet.iUnion fun q ↦ ?_
      obtain ⟨K, hK⟩ := exists_nat_ge (q.1 : ℝ)
      have hq_meas :
          MeasurableSet[MeasurableSpace.comap (neuronBefore γ (q.1 : ℝ)) inferInstance]
            {ω | totalPotential (neuronProcess G w γ η (neuronBefore γ (q.1 : ℝ) ω) (q.1 : ℝ)) ≤
              N} :=
        ⟨{ω' | totalPotential (neuronProcess G w γ η ω' (q.1 : ℝ)) ≤ N},
          measurableSet_le (measurable_totalPotential_neuronProcess G w γ η (q.1 : ℝ))
            measurable_const,
          rfl⟩
      have hK_meas : MeasurableSet[ℱ K]
          {ω | totalPotential (neuronProcess G w γ η (neuronBefore γ (q.1 : ℝ) ω) (q.1 : ℝ)) ≤
            N} :=
        measurableSpace_comap_neuronBefore_le hγ.le hK _ hq_meas
      exact (le_iSup (fun K ↦ ℱ K) K) _ hK_meas
    have hW'_meas : MeasurableSet[⨆ M, ℱ M] W' :=
      hΩ'_meas.inter (MeasurableSet.iInter hU'_meas)
    have hae_nat : ∀ᵐ ω ∂μ, ∀ n : ℕ,
        neuronProcess G w γ η (neuronBefore γ (n : ℝ) ω) (n : ℝ) =
          neuronProcess G w γ η ω (n : ℝ) :=
      ae_all_iff.mpr fun n ↦
        (ae_neuronProcess_eq_neuronBefore G w γ (Nat.cast_nonneg n)).mono
          fun ω h ↦ h η (n : ℝ) le_rfl
    have hW_ae : W =ᵐ[μ] W' := by
      filter_upwards [ae_iff_neuronGlobalSurvivalEvent_nat G w hdeg γ η,
        ae_rightContinuous_neuronProcess G w hdeg γ,
        ae_neuronProcess_eq_neuronBefore_rat G w γ η, hae_nat] with ω hsurv hrc hrat hnat
      have hOm : ω ∈ neuronGlobalSurvivalEvent G w γ η ↔ ω ∈ Ω' := by
        refine hsurv.trans ?_
        simp only [Ω', Set.mem_iInter, Set.mem_ofPred_eq]
        exact forall_congr' fun n ↦ by rw [hnat n]
      have hUM (M : ℕ) : ω ∈ U M ↔ ω ∈ U' M := by
        simp only [U, U', Set.mem_ofPred_eq, Set.mem_iUnion, Subtype.exists]
        constructor
        · rintro ⟨t, htM, hpot⟩
          have ht0 : 0 ≤ t := (Nat.cast_nonneg M).trans htM
          obtain ⟨δ, hδ, hconst⟩ := hrc η t ht0
          obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (lt_add_of_pos_right t hδ)
          have hMq : (M : ℝ) ≤ (q : ℝ) := htM.trans hq1.le
          have hq_nn : 0 ≤ q := Rat.cast_nonneg.mp ((Nat.cast_nonneg M).trans hMq)
          refine ⟨q, hMq, ?_⟩
          rw [hrat q hq_nn, hconst (q : ℝ) ⟨hq1.le, hq2.le⟩]
          exact hpot
        · rintro ⟨q, hMq, hpot⟩
          have hq_nn : 0 ≤ q := Rat.cast_nonneg.mp ((Nat.cast_nonneg M).trans hMq)
          rw [hrat q hq_nn] at hpot
          exact ⟨(q : ℝ), hMq, hpot⟩
      simp only [W, W', Set.mem_inter_iff, Set.mem_iInter, hOm, hUM]
    let g : NeuronClockSample V → ℝ := W'.indicator (fun _ ↦ 1)
    have hW'_m0 : MeasurableSet W' :=
      (iSup_le (fun M ↦ ℱ.le M)) _ hW'_meas
    have hg_int : Integrable g μ := (integrable_const (1 : ℝ)).indicator hW'_m0
    have hg_sm : StronglyMeasurable[⨆ M, ℱ M] g :=
      (stronglyMeasurable_const (b := (1 : ℝ))).indicator hW'_meas
    have hcond_le (M : ℕ) : μ[g | ℱ M] ≤ᵐ[μ] fun _ ↦ 1 - c := by
      have hset_le : ∀ F : Set (NeuronClockSample V), MeasurableSet[ℱ M] F →
          ∫ ω in F, (μ[g | ℱ M]) ω ∂μ ≤ ∫ _ω in F, (1 - c) ∂μ := fun F hF ↦ by
        have hbound : μ (W ∩ F) ≤ ENNReal.ofReal (1 - c) * μ F :=
          (measure_mono (Set.inter_subset_inter_left F
            (Set.inter_subset_inter_right _ (Set.iInter_subset U M)))).trans
            (prob_inter_globalSurvival_hitting_le G w hdeg hγ η N M F hF)
        have hcongr_WF : W' ∩ F =ᵐ[μ] W ∩ F := hW_ae.symm.inter .rfl
        have hm_eq : μ.real (W' ∩ F) = μ.real (W ∩ F) := measureReal_congr hcongr_WF
        have hreal_bound : μ.real (W ∩ F) ≤ (1 - c) * μ.real F := by
          have h1 := ENNReal.toReal_mono (by finiteness) hbound
          rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sub_nonneg.mpr hc_le)] at h1
        rw [setIntegral_condExp (ℱ.le M) hg_int hF]
        calc ∫ ω in F, g ω ∂μ
            = ∫ ω in F ∩ W', (1 : ℝ) ∂μ := by
              rw [← setIntegral_indicator hW'_m0]
          _ = μ.real (W' ∩ F) := by
              rw [setIntegral_const, smul_eq_mul, mul_one, Set.inter_comm F W']
          _ = μ.real (W ∩ F) := hm_eq
          _ ≤ (1 - c) * μ.real F := hreal_bound
          _ = ∫ _ω in F, (1 - c) ∂μ := by rw [setIntegral_const, smul_eq_mul, mul_comm]
      by_contra hnot
      rw [Filter.EventuallyLE, not_eventually] at hnot
      let B := {ω | 1 - c < (μ[g | ℱ M]) ω}
      have hB_meas : MeasurableSet[ℱ M] B :=
        measurableSet_lt measurable_const stronglyMeasurable_condExp.measurable
      have hB_m0 : MeasurableSet B := ℱ.le M _ hB_meas
      have hB_pos : 0 < μ B := by
        rw [pos_iff_ne_zero]
        intro h0
        apply hnot
        have hB0 : ∀ᵐ ω ∂μ, ω ∉ B := ae_iff.mpr (by simpa [B] using h0)
        exact hB0.mono fun ω hω ↦ not_not.mpr (not_lt.mp hω)
      have hint_pos : 0 < ∫ ω in B, ((μ[g | ℱ M]) ω - (1 - c)) ∂μ := by
        have hsub_int : IntegrableOn (fun ω ↦ (μ[g | ℱ M]) ω - (1 - c)) B μ :=
          (integrable_condExp.sub (integrable_const (1 - c))).integrableOn
        rw [setIntegral_pos_iff_support_of_nonneg_ae ?_ hsub_int]
        · have hsupp : Function.support (fun ω ↦ (μ[g | ℱ M]) ω - (1 - c)) ∩ B = B := by
            ext ω; simp only [Set.mem_inter_iff, Function.mem_support, ne_eq, sub_eq_zero, B,
              Set.mem_ofPred_eq]
            exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.ne', h⟩⟩
          rwa [hsupp]
        · filter_upwards [ae_restrict_mem hB_m0] with ω hω
          exact sub_nonneg.mpr (le_of_lt hω)
      have hint_le : ∫ ω in B, ((μ[g | ℱ M]) ω - (1 - c)) ∂μ ≤ 0 := by
        rw [integral_sub integrable_condExp.integrableOn (integrable_const _).integrableOn]
        linarith [hset_le B hB_meas]
      linarith
    have hae_cond : ∀ᵐ ω ∂μ, ∀ M : ℕ, (μ[g | ℱ M]) ω ≤ 1 - c := ae_all_iff.mpr hcond_le
    have hae_conv := hg_int.tendsto_ae_condExp hg_sm
    have hW'_zero : ∀ᵐ ω ∂μ, ω ∉ W' := by
      filter_upwards [hae_cond, hae_conv] with ω hle htend hω
      have hlim_le : g ω ≤ 1 - c := le_of_tendsto htend (Eventually.of_forall hle)
      have hg1 : g ω = 1 := Set.indicator_of_mem hω _
      linarith
    filter_upwards [hW'_zero, hW_ae] with ω hnotW' heq hsurv
    have hnotW : ω ∉ W := fun hW ↦ hnotW' (heq.mp hW)
    have hnot_all : ¬ ∀ M : ℕ, ω ∈ U M := fun hall ↦ hnotW ⟨hsurv, Set.mem_iInter.mpr hall⟩
    push Not at hnot_all
    obtain ⟨M, hM⟩ := hnot_all
    refine ⟨M, fun t ht ↦ ?_⟩
    by_contra hle
    exact hM ⟨t, ht, not_lt.mp hle⟩
  filter_upwards [ae_all_iff.mpr hae_N] with ω hall hsurv
  rw [Filter.tendsto_atTop_atTop]
  intro b
  obtain ⟨M, hM⟩ := hall b hsurv
  exact ⟨(M : ℝ), fun t ht ↦ (hM t ht).le⟩

/-- **Lemma 1 (`\label{Lem1}`):** Specialized to `η = unitConfig o`, almost surely on global
survival for `γ > 0`, `totalPotential (neuronProcess G w γ (unitConfig o) ω t) → ∞`. -/
theorem lemma1_ae_tendsto_totalPotential_atTop {V : Type*} [DecidableEq V] [Countable V]
    (G : SimpleGraph V) [G.LocallyFinite] (w : V → V → ℕ) [IsValidWeightMatrix G w]
    {Δ : ℕ} (hdeg : ∀ v : V, G.degree v ≤ Δ) {γ : ℝ} (hγ : 0 < γ) (o : V) :
    ∀ᵐ ω ∂(neuronGraphicalMeasure V),
      ω ∈ neuronGlobalSurvivalEvent G w γ (unitConfig o) →
        Tendsto (fun t : ℝ ↦ totalPotential (neuronProcess G w γ (unitConfig o) ω t))
          atTop atTop :=
  ae_tendsto_totalPotential_atTop_on_globalSurvival G w hdeg hγ (unitConfig o)

end Lemma1Divergence

end Papers.arxiv_2102_03416
