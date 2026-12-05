module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaodong Jia, Michael Mislove, Vladimir
   Zamdzhiev, "The Central Valuations Monad", arXiv:2111.10873,
   https://arxiv.org/abs/2111.10873, DOI: https://doi.org/10.4230/LIPIcs.CALCO.2021.18. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.CompactOpen.CoreCompact
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Papers.arxiv_2111_10873.CentralValuations

/-!
# Core-Compact Spaces, Lemma 3, Theorem 4, Theorem 5, and the Lebesgue Valuation

This module formalizes the core-compactness results and push-forward centrality theorems from
Section 2 of Xiaodong Jia, Michael Mislove, and Vladimir Zamdzhiev, *The Central Valuations Monad*
(`arXiv:2111.10873v1`, CALCO 2021), using the canonical `CoreCompactSpace` carrier from
`PaperLib.Topology.CompactOpen.CoreCompact`:

- **Core-compact spaces** (Section 2, lines 182–183): pointwise way-below characterization
  (`coreCompactSpace_iff_forall_exists_wayBelow`), local compactness implies core-compactness
  (reused from `instCoreCompactSpaceOfLocallyCompactSpace`), and core-compactness of the unit
  interval $[0, 1]$ (`coreCompactSpace_unitInterval`).
- **Lemma 3** (``, lines 186–197,
  `isLowerSemicontinuousToDcpo_prod_id`): if $X$ is core-compact and $f : X \to D$ is lower
  semi-continuous into a dcpo $D$, then $f \times \mathrm{id}_E : X \times \Sigma E \to D \times E$
  is lower semi-continuous for every dcpo $E$.
- **Theorem 4** (``, lines 201–223,
  `isCentralValuation_pushforwardToDcpo_of_coreCompactSpace`,
  `isCentralValuation_of_coreCompactSpace`, `centralValuations_eq_univ_of_coreCompactSpace`): for a
  core-compact space $X$, lower semi-continuous $f : X \to D$, and $\nu \in \mathcal{V}X$, the
  push-forward $f_*(\nu)$ is central; in particular, $\mathcal{V}D = \mathcal{Z}D$ for every
  core-compact dcpo $D$.
- **Theorem 5** (lines 226–231, `isCentralValuation_pushforwardToDcpo_unitInterval`): for any lower
  semi-continuous $f : [0, 1] \to D$ and continuous valuation $\nu \in \mathcal{V}[0, 1]$,
  $f_*(\nu) \in \mathcal{Z}D$.
- **Lebesgue valuation** (Section 2, lines 180–181, `lebesgueValuation`,
  `isCentralValuation_pushforwardToDcpo_lebesgueValuation`): the continuous Lebesgue probability
  valuation on $[0, 1]$ together with non-vacuity witnesses showing it is non-zero and distinct
  from every Dirac valuation (`lebesgueValuation_ne_bot`, `lebesgueValuation_ne_dirac`,
  `exists_nonDirac_centralValuation_unitInterval`).

## Main declarations

- `Papers.arxiv_2111_10873.coreCompactSpace_iff_forall_exists_wayBelow`,
  `Papers.arxiv_2111_10873.coreCompactSpace_unitInterval`: core-compactness characterizations.
- `Papers.arxiv_2111_10873.isLowerSemicontinuousToDcpo_prod_id`: Lemma 3.
- `Papers.arxiv_2111_10873.isCentralValuation_pushforwardToDcpo_of_coreCompactSpace`,
  `Papers.arxiv_2111_10873.isCentralValuation_of_coreCompactSpace`,
  `Papers.arxiv_2111_10873.centralValuations_eq_univ_of_coreCompactSpace`: Theorem 4.
- `Papers.arxiv_2111_10873.isCentralValuation_pushforwardToDcpo_unitInterval`: Theorem 5.
- `Papers.arxiv_2111_10873.lebesgueValuation`,
  `Papers.arxiv_2111_10873.isCentralValuation_pushforwardToDcpo_lebesgueValuation`,
  `Papers.arxiv_2111_10873.lebesgueValuation_ne_dirac`,
  `Papers.arxiv_2111_10873.exists_nonDirac_centralValuation_unitInterval`: Lebesgue valuation and
  non-vacuity witnesses.

## Source correspondence

- `Cental-valuations.tex`:
  - Section 2, lines 180–183: Lebesgue valuation on $[0, 1]$, core-compactness, locally compact
    implies core-compact, $[0, 1]$ core-compact.
  - Section 2, Lemma 3 (``), lines 186–197.
  - Section 2, Theorem 4 (``), lines 201–223.
  - Section 2, Theorem 5, lines 226–231.

## Formalization Notes

None.
-/

public section

open Set Filter TopologicalSpace MeasureTheory PaperLib PaperLib.Topology
open scoped Topology unitInterval

namespace Papers.arxiv_2111_10873

universe u

/-! ### Core-Compact Topological Spaces and Lemma 3 (`lemma:core-compact-to-dcpo`) -/

section CoreCompactAndLemma3

/-- Pointwise way-below characterization of core-compactness (Section 2, lines 182–183):
$X$ is core-compact if and only if for every open set $U \in \mathcal{O}X$ and every $x \in U$,
there exists $V \in \mathcal{O}X$ such that $x \in V$ and $V \ll U$. -/
theorem coreCompactSpace_iff_forall_exists_wayBelow (X : Type*) [TopologicalSpace X] :
    CoreCompactSpace X ↔
      ∀ (U : Opens X) (x : X), x ∈ U → ∃ V : Opens X, x ∈ V ∧ Order.WayBelow V U := by
  refine ⟨fun _ U x hxU ↦ CoreCompactSpace.exists_wayBelow_mem hxU, fun h ↦ ?_⟩
  rw [coreCompactSpace_iff_forall_eq_sSup_wayBelow]
  intro U
  refine le_antisymm (fun x hxU ↦ ?_) (sSup_le fun _ hV ↦ hV.le)
  obtain ⟨V, hxV, hVU⟩ := h U x hxU
  exact Opens.mem_sSup.mpr ⟨V, hVU, hxV⟩

/-- The unit interval $[0, 1]$ with the usual metric topology is core-compact (Section 2,
line 183). -/
theorem coreCompactSpace_unitInterval : CoreCompactSpace I :=
  inferInstance

/-- Countable way-below interpolation chain in a core-compact space (Section 2, Lemma 3,
lines 194–195): for any open set $A \in \mathcal{O}X$ and $x_0 \in A$ in a core-compact space $X$,
there exist an open set $U \in \mathcal{O}X$ and a sequence
$U_n \in \mathcal{O}X$ ($n \in \mathbb{N}$) such that $x_0 \in U$ and
$U \ll U_{n+1} \ll U_n \ll A$ for all $n \in \mathbb{N}$. -/
theorem exists_wayBelow_chain_of_coreCompactSpace {X : Type*} [TopologicalSpace X]
    [CoreCompactSpace X] (A : Opens X) {x₀ : X} (hx₀ : x₀ ∈ A) :
    ∃ (U : Opens X) (U_seq : ℕ → Opens X),
      x₀ ∈ U ∧
      (∀ n : ℕ, Order.WayBelow U (U_seq n)) ∧
      (∀ n : ℕ, Order.WayBelow (U_seq n) A) ∧
      (∀ n : ℕ, Order.WayBelow (U_seq (n + 1)) (U_seq n)) := by
  have hbetween :
      ∀ {V W : Opens X}, Order.WayBelow V W →
        ∃ Z : Opens X, Order.WayBelow V Z ∧ Order.WayBelow Z W := by
    intro V W hVW
    have hbot : ∀ B : Opens X, Order.WayBelow (⊥ : Opens X) B :=
      fun B ↦ Order.wayBelow_iff_sSup.mpr fun _ ⟨d, hd⟩ _ _ ↦ ⟨d, hd, bot_le⟩
    have hsup : ∀ {a₁ a₂ b : Opens X},
        Order.WayBelow a₁ b → Order.WayBelow a₂ b → Order.WayBelow (a₁ ⊔ a₂) b := by
      intro a₁ a₂ b ha₁ ha₂
      rw [Order.wayBelow_iff_sSup]
      intro D hDne hDdir hbD
      obtain ⟨d₁, hd₁, ha₁d₁⟩ := Order.wayBelow_iff_sSup.mp ha₁ hDne hDdir hbD
      obtain ⟨d₂, hd₂, ha₂d₂⟩ := Order.wayBelow_iff_sSup.mp ha₂ hDne hDdir hbD
      obtain ⟨d₃, hd₃, hd₁₃, hd₂₃⟩ := hDdir d₁ hd₁ d₂ hd₂
      exact ⟨d₃, hd₃, sup_le (ha₁d₁.trans hd₁₃) (ha₂d₂.trans hd₂₃)⟩
    let S : Set (Opens X) :=
      {Z : Opens X | ∃ M : Opens X, Order.WayBelow Z M ∧ Order.WayBelow M W}
    have hSne : S.Nonempty := ⟨⊥, ⊥, hbot ⊥, hbot W⟩
    have hSdir : DirectedOn (· ≤ ·) S := by
      rintro Z₁ ⟨M₁, hZM₁, hM₁W⟩ Z₂ ⟨M₂, hZM₂, hM₂W⟩
      refine ⟨Z₁ ⊔ Z₂, ⟨M₁ ⊔ M₂, ?_, hsup hM₁W hM₂W⟩, le_sup_left, le_sup_right⟩
      exact hsup (hZM₁.mono le_rfl le_sup_left) (hZM₂.mono le_rfl le_sup_right)
    have hW_le : W ≤ sSup S := by
      intro x hxW
      obtain ⟨M, hxM, hMW⟩ := CoreCompactSpace.exists_wayBelow_mem hxW
      obtain ⟨Z, hxZ, hZM⟩ := CoreCompactSpace.exists_wayBelow_mem hxM
      exact Opens.mem_sSup.mpr ⟨Z, ⟨M, hZM, hMW⟩, hxZ⟩
    obtain ⟨Z, ⟨M, hZM, hMW⟩, hVZ⟩ := Order.wayBelow_iff_sSup.mp hVW hSne hSdir hW_le
    exact ⟨M, hZM.mono hVZ le_rfl, hMW⟩
  obtain ⟨U, hx₀U, hUA⟩ := CoreCompactSpace.exists_wayBelow_mem hx₀
  obtain ⟨U₀, hUU₀, hU₀A⟩ := hbetween hUA
  let step :
      {W : Opens X // Order.WayBelow U W ∧ Order.WayBelow W A} →
        {W : Opens X // Order.WayBelow U W ∧ Order.WayBelow W A} :=
    fun p ↦
      let h := hbetween p.2.1
      ⟨Classical.choose h,
        (Classical.choose_spec h).1,
        (Classical.choose_spec h).2.mono le_rfl p.2.2.le⟩
  let chain : ℕ → {W : Opens X // Order.WayBelow U W ∧ Order.WayBelow W A} :=
    fun n ↦ Nat.rec ⟨U₀, hUU₀, hU₀A⟩ (fun _ p ↦ step p) n
  refine ⟨U, fun n ↦ (chain n).1, hx₀U, fun n ↦ (chain n).2.1, fun n ↦ (chain n).2.2, fun n ↦ ?_⟩
  exact (Classical.choose_spec (hbetween (chain n).2.1)).2

/-- **Lemma 3** (``, Section 2, lines 186–197): Let $X$ be a
core-compact topological space, $D$ and $E$ be preorders (in particular, dcpos), and
$f : X \to D$ be a lower semi-continuous map. Then the product map
$f \times \mathrm{id}_E : X \times \Sigma E \to D \times E$ is also lower semi-continuous. -/
theorem isLowerSemicontinuousToDcpo_prod_id {X : Type*} [TopologicalSpace X] [CoreCompactSpace X]
    {D : Type*} [Preorder D] {E : Type*} [Preorder E] {f : X → D}
    (hf : IsLowerSemicontinuousToDcpo f) :
    IsLowerSemicontinuousToDcpo
      (fun p : X × Topology.WithScott E ↦ (f p.1, Topology.WithScott.ofScott p.2)) := by
  rw [isLowerSemicontinuousToDcpo_iff, continuous_def]
  intro O hO_open
  have hO_both :=
    (Topology.IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn
      (α := Topology.WithScott (D × E)) (D := Set.univ)).mp hO_open
  have hO_upper : IsUpperSet O := hO_both.1
  have hO_dir : DirSupInacc O := dirSupInaccOn_univ.mp hO_both.2
  have hslice_left_open :
      ∀ e : E, IsOpen {x : X | Topology.WithScott.toScott (f x, e) ∈ O} :=
    fun e ↦ hO_open.preimage (hf.comp_scottContinuous (scottContinuous_prodMk_right e))
  rw [isOpen_prod_iff]
  intro x₀ e₀ hxe₀
  let A : Opens X :=
    ⟨{x : X | Topology.WithScott.toScott (f x, Topology.WithScott.ofScott e₀) ∈ O},
      hslice_left_open (Topology.WithScott.ofScott e₀)⟩
  have hx₀A : x₀ ∈ A := hxe₀
  obtain ⟨U, U_seq, hx₀U, hUU_seq, hU_seqA, hU_seq_step⟩ :=
    exists_wayBelow_chain_of_coreCompactSpace A hx₀A
  let V_seq : ℕ → Set (Topology.WithScott E) :=
    fun n ↦ {e : Topology.WithScott E |
      ∀ x ∈ U_seq n, Topology.WithScott.toScott (f x, Topology.WithScott.ofScott e) ∈ O}
  let V : Set (Topology.WithScott E) := ⋃ n : ℕ, V_seq n
  have he₀V : e₀ ∈ V := by
    refine mem_iUnion.mpr ⟨0, fun x hx ↦ ?_⟩
    exact (hU_seqA 0).le hx
  have hV_scott : IsOpen V := by
    rw [Topology.IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn
      (α := Topology.WithScott E) (D := Set.univ), dirSupInaccOn_univ]
    refine ⟨?_, ?_⟩
    · intro e₁ e₂ he₁₂ he₁
      rcases mem_iUnion.mp he₁ with ⟨n, hn⟩
      refine mem_iUnion.mpr ⟨n, fun x hx ↦ ?_⟩
      have hle :
          Topology.WithScott.toScott (f x, Topology.WithScott.ofScott e₁) ≤
            Topology.WithScott.toScott (f x, Topology.WithScott.ofScott e₂) :=
        ⟨le_rfl, he₁₂⟩
      exact hO_upper hle (hn x hx)
    · intro S hSne hSdir u hu_lub huV
      rcases mem_iUnion.mp huV with ⟨n, hun⟩
      let W : Topology.WithScott E → Opens X :=
        fun e ↦
          ⟨{x : X | Topology.WithScott.toScott (f x, Topology.WithScott.ofScott e) ∈ O},
            hslice_left_open (Topology.WithScott.ofScott e)⟩
      have hWS_ne : (W '' S).Nonempty := hSne.image W
      have hWS_dir : DirectedOn (· ≤ ·) (W '' S) := by
        rintro _ ⟨e₁, he₁, rfl⟩ _ ⟨e₂, he₂, rfl⟩
        obtain ⟨e₃, he₃, h₁₃, h₂₃⟩ := hSdir e₁ he₁ e₂ he₂
        refine ⟨W e₃, ⟨e₃, he₃, rfl⟩, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
        · have hle :
              Topology.WithScott.toScott (f x, Topology.WithScott.ofScott e₁) ≤
                Topology.WithScott.toScott (f x, Topology.WithScott.ofScott e₃) :=
            ⟨le_rfl, h₁₃⟩
          exact hO_upper hle hx
        · have hle :
              Topology.WithScott.toScott (f x, Topology.WithScott.ofScott e₂) ≤
                Topology.WithScott.toScott (f x, Topology.WithScott.ofScott e₃) :=
            ⟨le_rfl, h₂₃⟩
          exact hO_upper hle hx
      have hUn_le : U_seq n ≤ sSup (W '' S) := by
        intro x hxUn
        have hfxu : Topology.WithScott.toScott (f x, Topology.WithScott.ofScott u) ∈ O :=
          hun x hxUn
        let inj : Topology.WithScott E → Topology.WithScott (D × E) :=
          fun e ↦ Topology.WithScott.toScott (f x, Topology.WithScott.ofScott e)
        have hinj_sc : ScottContinuous inj := by
          intro T hTne _ a halub
          refine ⟨?_, fun b hb ↦ ⟨?_, halub.2 fun s hs ↦ (hb ⟨s, hs, rfl⟩).2⟩⟩
          · rintro _ ⟨s, hsT, rfl⟩
            exact ⟨le_rfl, halub.1 hsT⟩
          · obtain ⟨s₀, hs₀⟩ := hTne
            exact (hb ⟨s₀, hs₀, rfl⟩).1
        have hsec_lub : IsLUB (inj '' S) (inj u) :=
          hinj_sc hSne hSdir hu_lub
        have hex :=
          hO_dir (hSne.image inj)
            (by
              rintro _ ⟨e₁, he₁, rfl⟩ _ ⟨e₂, he₂, rfl⟩
              obtain ⟨e₃, he₃, h₁₃, h₂₃⟩ := hSdir e₁ he₁ e₂ he₂
              exact ⟨inj e₃, ⟨e₃, he₃, rfl⟩, ⟨le_rfl, h₁₃⟩, ⟨le_rfl, h₂₃⟩⟩)
            hsec_lub hfxu
        rcases hex with ⟨_, ⟨⟨e, heS, rfl⟩, hfxe⟩⟩
        rw [Opens.mem_sSup]
        exact ⟨W e, ⟨e, heS, rfl⟩, hfxe⟩
      obtain ⟨_, ⟨e_j, he_jS, rfl⟩, hUn1_le⟩ :=
        Order.wayBelow_iff_sSup.mp (hU_seq_step n) hWS_ne hWS_dir hUn_le
      exact ⟨e_j, he_jS, mem_iUnion.mpr ⟨n + 1, fun x hx ↦ hUn1_le hx⟩⟩
  refine ⟨(U : Set X), V, U.isOpen, hV_scott, hx₀U, he₀V, ?_⟩
  rintro ⟨x, e⟩ ⟨hxU, heV⟩
  rcases mem_iUnion.mp heV with ⟨n, hen⟩
  exact hen x ((hUU_seq n).le hxU)

end CoreCompactAndLemma3

/-! ### Theorem 4 (`mainth`), Theorem 5, and the Lebesgue Valuation on $[0, 1]$ -/

section MainTheorem4AndTheorem5

/-- **Theorem 4, Part 1** (``, Section 2, lines 201–221): Let $X$ be a core-compact
topological space and $f : X \to D$ be a lower semi-continuous map into a dcpo $D$. If
$\nu \in \mathcal{V}X$ is any valuation on $X$, then the push-forward valuation
$f_*(\nu) \in \mathcal{V}D$ is a central valuation on $D$. -/
theorem isCentralValuation_pushforwardToDcpo_of_coreCompactSpace {X : Type*} [TopologicalSpace X]
    [CoreCompactSpace X] {D : Type u} [Preorder D] {f : X → D} (hf : IsLowerSemicontinuousToDcpo f)
    (ν : Valuation X) :
    IsCentralValuation (pushforwardToDcpo f hf ν) := by
  intro E _ _ μ h hh
  have hg₁_sc : ScottContinuous (fun x : D ↦ dcpoIntegral μ (fun y : E ↦ h (x, y))) :=
    scottContinuous_dcpoIntegral_fst μ hh
  have hLHS₁ := dcpoIntegral_pushforwardToDcpo hf ν hg₁_sc
  have hLHS₂ :
      ((fun x : D ↦ dcpoIntegral μ (fun y : E ↦ h (x, y))) ∘ f) =
        fun x : X ↦
          choquetIntegral μ (fun y : Topology.WithScott E ↦
            h (f x, Topology.WithScott.ofScott y)) :=
    rfl
  have hLHS :
      dcpoIntegral (pushforwardToDcpo f hf ν)
        (fun x : D ↦ dcpoIntegral μ (fun y : E ↦ h (x, y))) =
      choquetIntegral ν
        (fun x : X ↦
          choquetIntegral μ (fun y : Topology.WithScott E ↦
            h (f x, Topology.WithScott.ofScott y))) :=
    hLHS₁.trans (congrArg (choquetIntegral ν) hLHS₂)
  have hRHS :
      dcpoIntegral μ
        (fun y : E ↦ dcpoIntegral (pushforwardToDcpo f hf ν) (fun x : D ↦ h (x, y))) =
      choquetIntegral μ
        (fun y : Topology.WithScott E ↦
          choquetIntegral ν (fun x : X ↦
            h (f x, Topology.WithScott.ofScott y))) := by
    rw [dcpoIntegral_def]
    refine congrArg (choquetIntegral μ) (funext fun y ↦ ?_)
    have hy_sc : ScottContinuous (fun x : D ↦ h (x, Topology.WithScott.ofScott y)) :=
      (scottContinuous_prodMk_right (Topology.WithScott.ofScott y)).comp hh
    exact dcpoIntegral_pushforwardToDcpo hf ν hy_sc
  have hprod_lsc :
      IsLowerSemicontinuousToDcpo
        (fun p : X × Topology.WithScott E ↦ (f p.1, Topology.WithScott.ofScott p.2)) :=
    isLowerSemicontinuousToDcpo_prod_id hf
  have hH_lsc :
      LowerSemicontinuous
        (fun p : X × Topology.WithScott E ↦ h (f p.1, Topology.WithScott.ofScott p.2)) :=
    isLowerSemicontinuousToDcpo_unitInterval_iff_lowerSemicontinuous.mp
      (hprod_lsc.comp_scottContinuous hh)
  exact hLHS.trans ((choquetIntegral_prod_swap ν μ hH_lsc).trans hRHS.symm)

/-- **Theorem 4, Part 2** (``, Section 2, lines 203–204, 222): For a core-compact
dcpo $D$ (i.e., when $(D, \sigma D)$ is core-compact), every valuation $\nu \in \mathcal{V}D$ is a
central valuation. -/
theorem isCentralValuation_of_coreCompactSpace {D : Type u} [Preorder D]
    [CoreCompactSpace (Topology.WithScott D)] (ν : DcpoValuation D) :
    IsCentralValuation ν := by
  have h :=
    isCentralValuation_pushforwardToDcpo_of_coreCompactSpace
      (X := Topology.WithScott D) (D := D) (f := Topology.WithScott.ofScott)
      continuous_id ν
  rwa [pushforwardToDcpo_ofScott] at h

/-- **Theorem 4, Part 2 (Set Form)** (``, Section 2, line 203): For a core-compact
dcpo $D$, $\mathcal{Z}D = \mathcal{V}D$. -/
theorem centralValuations_eq_univ_of_coreCompactSpace (D : Type u) [Preorder D]
    [CoreCompactSpace (Topology.WithScott D)] :
    centralValuations D = Set.univ := by
  ext ν
  simp [isCentralValuation_of_coreCompactSpace ν]

/-- **Theorem 5** (Section 2, lines 226–231): Let $f : [0, 1] \to D$ be a lower semi-continuous map
from the unit interval $[0, 1]$ (with its usual topology) into a dcpo $D$. If
$\nu \in \mathcal{V}[0, 1]$ is any continuous valuation on $[0, 1]$, then $f_*(\nu)$ is a central
valuation on $D$. -/
theorem isCentralValuation_pushforwardToDcpo_unitInterval {D : Type u} [Preorder D]
    {f : I → D} (hf : IsLowerSemicontinuousToDcpo f) (ν : Valuation I) :
    IsCentralValuation (pushforwardToDcpo f hf ν) :=
  isCentralValuation_pushforwardToDcpo_of_coreCompactSpace hf ν

/-- The *Lebesgue valuation* $\lambda \in \mathcal{V}[0, 1]$ on the unit interval $[0, 1]$
equipped with the metric topology (Section 2, line 180), sending each open subset
$U \in \mathcal{O}[0, 1]$ to its Lebesgue measure $\mathrm{volume}(U) \in [0, 1]$. -/
noncomputable def lebesgueValuation : Valuation I where
  toFun U :=
    ⟨(volume (U : Set I)).toReal,
      ENNReal.toReal_nonneg,
      ENNReal.toReal_le_of_le_ofReal zero_le_one (by
        rw [ENNReal.ofReal_one, ← measure_univ (μ := (volume : Measure I))]
        exact measure_mono (subset_univ (U : Set I)))⟩
  strict' := by
    ext
    simp
  modular' U V := by
    change (volume (U : Set I)).toReal + (volume (V : Set I)).toReal =
      (volume ((U : Set I) ∪ (V : Set I))).toReal +
        (volume ((U : Set I) ∩ (V : Set I))).toReal
    have hU_fin : volume (U : Set I) ≠ ⊤ := measure_ne_top volume (U : Set I)
    have hV_fin : volume (V : Set I) ≠ ⊤ := measure_ne_top volume (V : Set I)
    have hUV_fin : volume ((U : Set I) ∪ (V : Set I)) ≠ ⊤ :=
      measure_ne_top volume ((U : Set I) ∪ (V : Set I))
    have hUI_fin : volume ((U : Set I) ∩ (V : Set I)) ≠ ⊤ :=
      measure_ne_top volume ((U : Set I) ∩ (V : Set I))
    rw [← ENNReal.toReal_add hU_fin hV_fin, ← ENNReal.toReal_add hUV_fin hUI_fin,
      measure_union_add_inter (U : Set I) V.isOpen.measurableSet]
  scottContinuous' := by
    intro S hSne hSdir U₀ hU₀
    refine ⟨?_, ?_⟩
    · rintro _ ⟨U, hUS, rfl⟩
      rw [← Subtype.coe_le_coe]
      exact ENNReal.toReal_mono (measure_ne_top volume (U₀ : Set I))
        (measure_mono (hU₀.1 hUS))
    · intro b hb
      rw [← Subtype.coe_le_coe]
      change (volume (U₀ : Set I)).toReal ≤ (b : ℝ)
      refine ENNReal.toReal_le_of_le_ofReal (b : I).2.1 ?_
      rcases U₀.isOpen.exists_iUnion_isClosed with ⟨F, hF_closed, -, hF_eq, hF_mono⟩
      have hU₀_eq : (U₀ : Set I) = ⋃ n : ℕ, F n := hF_eq.symm
      have hmeas_union : volume (U₀ : Set I) = ⨆ n : ℕ, volume (F n) := by
        rw [hU₀_eq, hF_mono.measure_iUnion]
      rw [hmeas_union, iSup_le_iff]
      intro n
      have hFn_compact : IsCompact (F n) := (hF_closed n).isCompact
      have hFn_sub : F n ⊆ ⋃₀ ((fun W : Opens I ↦ (W : Set I)) '' S) := by
        intro x hxF
        have hxU₀ : x ∈ U₀ := by
          rw [← SetLike.mem_coe, hU₀_eq]
          exact mem_iUnion.mpr ⟨n, hxF⟩
        rw [← hU₀.sSup_eq, Opens.mem_sSup] at hxU₀
        rcases hxU₀ with ⟨W, hWS, hxW⟩
        exact ⟨(W : Set I), ⟨W, hWS, rfl⟩, hxW⟩
      have hdir_set : DirectedOn (· ⊆ ·) ((fun W : Opens I ↦ (W : Set I)) '' S) := by
        rintro _ ⟨W₁, hW₁, rfl⟩ _ ⟨W₂, hW₂, rfl⟩
        obtain ⟨W₃, hW₃, h₁₃, h₂₃⟩ := hSdir W₁ hW₁ W₂ hW₂
        exact ⟨(W₃ : Set I), ⟨W₃, hW₃, rfl⟩, h₁₃, h₂₃⟩
      obtain ⟨_, ⟨W, hWS, rfl⟩, hFnW⟩ :=
        hFn_compact.elim_directedOn_cover ((fun W : Opens I ↦ (W : Set I)) '' S)
          (by rintro _ ⟨W, _, rfl⟩; exact W.isOpen) hFn_sub hdir_set (hSne.image _)
      have hW_le_b : (volume (W : Set I)).toReal ≤ (b : ℝ) :=
        Subtype.coe_le_coe.mpr (hb ⟨W, hWS, rfl⟩)
      have hW_ofReal : volume (W : Set I) ≤ ENNReal.ofReal (b : ℝ) := by
        calc volume (W : Set I)
          _ = ENNReal.ofReal (volume (W : Set I)).toReal :=
            (ENNReal.ofReal_toReal (measure_ne_top volume (W : Set I))).symm
          _ ≤ ENNReal.ofReal (b : ℝ) := ENNReal.ofReal_le_ofReal hW_le_b
      exact (measure_mono hFnW).trans hW_ofReal

@[simp]
theorem coe_lebesgueValuation_apply (U : Opens I) :
    (lebesgueValuation U : ℝ) = (volume (U : Set I)).toReal := by
  rfl

/-- The Lebesgue valuation on $[0, 1]$ is a probability valuation: $\lambda([0, 1]) = 1$. -/
@[simp]
theorem lebesgueValuation_top : lebesgueValuation ⊤ = 1 := by
  ext
  simp

/-- The push-forward $f_*(\lambda)$ of the Lebesgue valuation $\lambda \in \mathcal{V}[0, 1]$ along
any lower semi-continuous map $f : [0, 1] \to D$ into a dcpo $D$ is a central valuation on $D$
(Section 2, lines 180–181 and Theorem 5, lines 226–231). -/
theorem isCentralValuation_pushforwardToDcpo_lebesgueValuation {D : Type u} [Preorder D]
    {f : I → D} (hf : IsLowerSemicontinuousToDcpo f) :
    IsCentralValuation (pushforwardToDcpo f hf lebesgueValuation) :=
  isCentralValuation_pushforwardToDcpo_unitInterval hf lebesgueValuation

/-- Non-vacuity witness: the Lebesgue valuation on $[0, 1]$ is non-zero. -/
theorem lebesgueValuation_ne_bot : lebesgueValuation ≠ ⊥ := by
  intro h
  have h1 : (lebesgueValuation ⊤ : I) = (⊥ : Valuation I) ⊤ := congrArg (fun ν ↦ ν ⊤) h
  rw [lebesgueValuation_top] at h1
  exact one_ne_zero (congrArg Subtype.val h1)

/-- Non-vacuity witness: the Lebesgue valuation on $[0, 1]$ is genuinely non-atomic, distinct from
every Dirac valuation $\delta_x$. -/
theorem lebesgueValuation_ne_dirac (x : I) : lebesgueValuation ≠ dirac x := by
  intro h
  let U : Opens I := ⟨({x} : Set I)ᶜ, isClosed_singleton.isOpen_compl⟩
  have hU : (lebesgueValuation U : ℝ) = (dirac x U : ℝ) :=
    congrArg (fun ν : Valuation I ↦ (ν U : ℝ)) h
  have hdirac : (dirac x U : ℝ) = 0 := by
    have hxU : x ∉ U := by simp [U]
    simp [hxU]
  have hvol_sing : volume ({x} : Set I) = 0 := by
    rw [unitInterval.volume_def, Measure.comap_apply Subtype.val Subtype.val_injective
      (fun s hs ↦ (MeasurableEmbedding.subtype_coe measurableSet_Icc).measurableSet_image.mpr hs)
      _ (measurableSet_singleton x), Set.image_singleton, Real.volume_singleton]
  have hvol_U : volume (U : Set I) = 1 := by
    change volume ({x} : Set I)ᶜ = 1
    rw [measure_compl (measurableSet_singleton x) (measure_ne_top volume _), hvol_sing,
      tsub_zero, measure_univ]
  rw [coe_lebesgueValuation_apply, hvol_U, ENNReal.toReal_one, hdirac] at hU
  exact one_ne_zero hU

/-- Non-vacuity witness: pushing forward the Lebesgue valuation along `id : [0, 1] → [0, 1]` yields
a central valuation on the dcpo `[0, 1]` that is distinct from every Dirac valuation. -/
theorem exists_nonDirac_centralValuation_unitInterval :
    ∃ ν : CentralValuation I, ∀ x : I, ν ≠ centralUnit I x := by
  have hid : IsLowerSemicontinuousToDcpo (id : I → I) :=
    isLowerSemicontinuousToDcpo_unitInterval_iff_lowerSemicontinuous.mpr
      continuous_id.lowerSemicontinuous
  refine ⟨⟨pushforwardToDcpo id hid lebesgueValuation,
    isCentralValuation_pushforwardToDcpo_lebesgueValuation hid⟩, fun x hx ↦ ?_⟩
  let half : I := ⟨(1 : ℝ) / 2, by norm_num, by norm_num⟩
  let U : Opens (Topology.WithScott I) :=
    ⟨Topology.WithScott.ofScott ⁻¹' Set.Ioi half, by
      rw [Topology.IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn
        (α := Topology.WithScott I) (D := Set.univ), dirSupInaccOn_univ]
      refine ⟨fun _ _ hxy hy ↦ lt_of_lt_of_le hy hxy, fun S _ _ u hulub hu ↦ ?_⟩
      by_contra hno
      exact not_le_of_gt hu (hulub.2 fun s hs ↦ le_of_not_gt fun hst ↦ hno ⟨s, hs, hst⟩)⟩
  have hEq :
      ((pushforwardToDcpo id hid lebesgueValuation) U : ℝ) = (unit I x U : ℝ) :=
    congrArg (fun ν : CentralValuation I ↦ ((ν : DcpoValuation I) U : ℝ)) hx
  have hvol :
      ((pushforwardToDcpo id hid lebesgueValuation) U : ℝ) = (1 : ℝ) / 2 := by
    change (volume (Set.Ioi half : Set I)).toReal = (1 : ℝ) / 2
    have hpre :
        Subtype.val '' (Set.Ioi half : Set I) = Set.Ioc ((1 : ℝ) / 2) 1 := by
      ext r
      simp only [Set.mem_image, Set.mem_Ioi, Set.mem_Ioc, Subtype.exists]
      constructor
      · rintro ⟨a, ha, hhalf, rfl⟩
        exact ⟨hhalf, ha.2⟩
      · rintro ⟨hr1, hr2⟩
        exact ⟨r, ⟨by linarith, hr2⟩, hr1, rfl⟩
    rw [unitInterval.volume_def, Measure.comap_apply Subtype.val Subtype.val_injective
      (fun s hs ↦ (MeasurableEmbedding.subtype_coe measurableSet_Icc).measurableSet_image.mpr hs)
      _ measurableSet_Ioi, hpre, Real.volume_Ioc, ENNReal.toReal_ofReal (by norm_num)]
    norm_num
  rw [hvol, unit_apply] at hEq
  by_cases hxU : Topology.WithScott.toScott x ∈ U
  · simp [hxU] at hEq
  · simp [hxU] at hEq

end MainTheorem4AndTheorem5

end Papers.arxiv_2111_10873
