module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Renan Maneli Mezabarba, "Pointless proofs of the Menger and Rothberger games",
arXiv:2102.12901 (2021-02-25), https://arxiv.org/abs/2102.12901.
Original paper copyright (c) 2021 Renan Maneli Mezabarba, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2102_12901.Basic

import Mathlib.Data.Nat.Nth

/-!
# Pointless Pawlikowski Theorem for Rothberger Games on Prime-Separated Lattices

Formalizes Section 2 of Renan Maneli Mezabarba, *Pointless proofs of the Menger and Rothberger
games* (`lattices.tex`), using
`Papers.arxiv_2102_12901.IsPrePawlikowski` and `Papers.arxiv_2102_12901.IsPawlikowski` (from
`Papers.arxiv_2102_12901.Defs`), proving countable-product preservation of the Menger selection
principle on `Order.supCovers ⊤`, establishing the strong-defeat proposition for finite-selection
games and the single-selection extraction lemma, and deriving the order-theoretic Pawlikowski
theorem for the Rothberger selection principle $S_1$ together with an unconditional intended-domain
witness on `Bool`.

## Main declarations

- `Papers.arxiv_2102_12901.hasFinSelection_supCovers_top_pi`,
  `Papers.arxiv_2102_12901.isPrePawlikowski_and_hasFinSelection_supCovers_top_pi`,
  `Papers.arxiv_2102_12901.pi_isPrePawlikowski_and_hasFinSelection`: countable-product
  preservation of `Papers.arxiv_2102_12901.IsPrePawlikowski` and
  $S_{\mathrm{fin}}(\mathsf{V}_{\top}, \mathsf{V}_{\top})$.
- `Papers.arxiv_2102_12901.exists_legalFinPlay_forall_not_le_infinitely_often`,
`Papers.arxiv_2102_12901.exists_legalFinPlay_forall_not_le_infinitely_often_of_isPrePawlikowski`:
  every strategy in $\mathsf{G}_{\mathrm{fin}}(\mathsf{V}_{\top}, \mathsf{V}_{\top})$ admits a
  legal play whose finite joins fail to lie below every non-top element infinitely often.
- `Papers.arxiv_2102_12901.exists_mem_range_supCovers_top_of_frequently_not_le`,
  `Papers.arxiv_2102_12901.exists_mem_range_supCovers_of_isPrePawlikowski`,
  `Papers.arxiv_2102_12901.exists_frequently_not_le_not_exists_mem`,
  `Papers.arxiv_2102_12901.exists_strictMono_mem_supCovers_top_of_frequently_not_le`:
  single-selection extraction from frequently evading finite sets (nonempty-guarded form, `Bool`
  counterexample without nonemptiness, and unguarded subsequence form).
- `Papers.arxiv_2102_12901.not_hasWinningSingleStrategyOne_supCovers_top`,
  `Papers.arxiv_2102_12901.not_hasWinningSingleStrategyOne_of_isPawlikowski`,
  `Papers.arxiv_2102_12901.hasSingleSelection_supCovers_top_iff_not_hasWinningSingleStrategyOne`:
  order-theoretic Pawlikowski equivalence $S_1(\mathsf{V}_{\top}, \mathsf{V}_{\top}) \iff
  \mathsf{I}\not\uparrow\mathsf{G}_1(\mathsf{V}_{\top}, \mathsf{V}_{\top})$.
- `Papers.arxiv_2102_12901.not_hasWinningSingleStrategyOne_supCovers_top_bool`: unconditional
  non-degenerate intended-domain witness on `Bool`.

## Source correspondence

- `lattices.tex` (Section 2):
  - Countable product lemma (`lattices.tex`, lines 217--219):
    `Papers.arxiv_2102_12901.hasFinSelection_supCovers_top_pi`,
    `Papers.arxiv_2102_12901.isPrePawlikowski_and_hasFinSelection_supCovers_top_pi`, and
    `Papers.arxiv_2102_12901.pi_isPrePawlikowski_and_hasFinSelection` (with
    `Pi.instHasEnoughInfPrimes`).
  - Strong-defeat proposition (``):
    `Papers.arxiv_2102_12901.exists_legalFinPlay_forall_not_le_infinitely_often` and
`Papers.arxiv_2102_12901.exists_legalFinPlay_forall_not_le_infinitely_often_of_isPrePawlikowski`.
  - Single-selection extraction lemma (`lattices.tex`, lines 242--244):
    `Papers.arxiv_2102_12901.exists_mem_range_supCovers_top_of_frequently_not_le`,
    `Papers.arxiv_2102_12901.exists_mem_range_supCovers_of_isPrePawlikowski`, and
    `Papers.arxiv_2102_12901.exists_strictMono_mem_supCovers_top_of_frequently_not_le`.
  - Pointless Pawlikowski Theorem (``):
    `Papers.arxiv_2102_12901.not_hasWinningSingleStrategyOne_supCovers_top`,
    `Papers.arxiv_2102_12901.not_hasWinningSingleStrategyOne_of_isPawlikowski`, and
  `Papers.arxiv_2102_12901.hasSingleSelection_supCovers_top_iff_not_hasWinningSingleStrategyOne`.

## Formalization notes

- Section 2 (`lattices.tex`, lines 242--244) omits `∀ n, (F n).Nonempty` from the
  single-selection extraction lemma; in `Bool`, $F_0 = \emptyset$ and $F_{n+1} = \{\top\}$ is a
  counterexample (`Papers.arxiv_2102_12901.exists_frequently_not_le_not_exists_mem`). Adding
  nonemptiness gives
  `Papers.arxiv_2102_12901.exists_mem_range_supCovers_top_of_frequently_not_le`,
  and without it a strictly increasing subsequence selector exists
  (`Papers.arxiv_2102_12901.exists_strictMono_mem_supCovers_top_of_frequently_not_le`).
- Section 2 (`lattices.tex`, line 237) defines $N := \{n : \delta_n(a) \in F \text{ for some } a\}$,
  which equals $\omega$ whenever $\underline{0} \in \tilde{F}_j$; tracking nonzero coordinates of
  $\bigcup_{j \le n_0} \tilde{F}_j$ avoids this oversight.
- Section 2 (`lattices.tex`, line 253) defines Pawlikowski lattices under the standing
  pre-Pawlikowski assumption (line 213), which is used in ``.
-/

public section

namespace Papers.arxiv_2102_12901

open _root_.Order PaperLib PaperLib.Order

@[instance_reducible]
private noncomputable def boundedOrderOfIsPrePawlikowski
    {P : Type*} [Lattice P] (hP : IsPrePawlikowski P) (topP : P) (htop : ∀ x, x ≤ topP) :
    BoundedOrder P :=
  have hex : ∃ b : P, ∀ x : P, b ≤ x :=
    let ⟨b, _, hbt⟩ := (isPrePawlikowski_iff.mp hP).1
    ⟨b, fun x ↦ (hbt x).1⟩
  { bot := Classical.choose hex
    bot_le := Classical.choose_spec hex
    top := topP
    le_top := htop }

/-! ### Countable product of pre-Pawlikowski lattices -/

section ProductPrePawlikowski

private lemma isLUB_proj_top {ι : Type*} {P : ι → Type*} [∀ i, Lattice (P i)]
    [∀ i, BoundedOrder (P i)] {S : Set (∀ i, P i)} (hS : S ∈ supCovers (⊤ : ∀ i, P i)) (i : ι) :
    ((fun x : ∀ j, P j ↦ x i) '' S) ∈ supCovers (⊤ : P i) := by
  classical
  rw [mem_supCovers_iff] at hS ⊢
  refine ⟨fun _ _ ↦ le_top, fun u hu ↦ ?_⟩
  let g : ∀ j, P j := Function.update (⊤ : ∀ j, P j) i u
  have hg_ub : g ∈ upperBounds S := by
    intro x hx j
    by_cases hji : j = i
    · subst hji
      simpa [g] using hu ⟨x, hx, rfl⟩
    · simp [g, hji]
  simpa [g] using hS.2 hg_ub i

/-- A countable product of bounded lattices satisfying
$S_{\mathrm{fin}}(\mathsf{V}_{\top}, \mathsf{V}_{\top})$ coordinatewise also satisfies
$S_{\mathrm{fin}}(\mathsf{V}_{\top}, \mathsf{V}_{\top})$. -/
theorem hasFinSelection_supCovers_top_pi {P : ℕ → Type*} [∀ n, Lattice (P n)]
    [∀ n, BoundedOrder (P n)]
    (hsel : ∀ n, Topology.HasFinSelection (supCovers (⊤ : P n)) (supCovers (⊤ : P n))) :
    Topology.HasFinSelection (supCovers (⊤ : ∀ n, P n)) (supCovers (⊤ : ∀ n, P n)) := by
  classical
  rw [Topology.hasFinSelection_iff]
  intro A hA
  have hcoord : ∀ n : ℕ, ∃ W : ℕ → Set (P n),
      (∀ m, W m ⊆ (fun x : ∀ i, P i ↦ x n) '' A (Nat.pair n m) ∧ (W m).Finite) ∧
      (⋃ m, W m) ∈ supCovers (⊤ : P n) := fun n ↦
    (Topology.hasFinSelection_iff.mp (hsel n))
      (fun m ↦ (fun x : ∀ i, P i ↦ x n) '' A (Nat.pair n m))
      fun m ↦ isLUB_proj_top (hA (Nat.pair n m)) n
  choose W hW_prop hW_sup using hcoord
  have hpick : ∀ n m : ℕ, ∃ Vnm : Set (∀ i, P i),
      Vnm ⊆ A (Nat.pair n m) ∧ Vnm.Finite ∧
      ∀ y ∈ W n m, ∃ x ∈ Vnm, x n = y := by
    intro n m
    let pick (y : W n m) : ∀ i, P i := Classical.choose ((hW_prop n m).1 y.2)
    refine ⟨Set.range pick, ?_, ?_, fun y hy ↦ ?_⟩
    · rintro _ ⟨y, rfl⟩
      exact (Classical.choose_spec ((hW_prop n m).1 y.2)).1
    · have : Finite (W n m) := (hW_prop n m).2.to_subtype
      exact Set.finite_range pick
    · exact ⟨pick ⟨y, hy⟩, ⟨⟨y, hy⟩, rfl⟩,
        (Classical.choose_spec ((hW_prop n m).1 hy)).2⟩
  choose Vnm hV_sub hV_fin hV_img using hpick
  let V : ℕ → Set (∀ i, P i) := fun k ↦ Vnm (Nat.unpair k).1 (Nat.unpair k).2
  refine ⟨V, fun k ↦ ⟨?_, hV_fin _ _⟩, mem_supCovers_iff.mpr ⟨fun _ _ ↦ le_top, fun u hu n ↦ ?_⟩⟩
  · simpa [V, Nat.pair_unpair] using hV_sub (Nat.unpair k).1 (Nat.unpair k).2
  · refine (mem_supCovers_iff.mp (hW_sup n)).2 ?_
    rintro y hy
    obtain ⟨m, hym⟩ := Set.mem_iUnion.mp hy
    obtain ⟨x, hxV, hxy⟩ := hV_img n m y hym
    have hxV' : x ∈ V (Nat.pair n m) := by simpa [V, Nat.unpair_pair] using hxV
    have hxu : x ≤ u := hu (Set.mem_iUnion.mpr ⟨Nat.pair n m, hxV'⟩)
    exact hxy ▸ hxu n

/-- A countable product of pre-Pawlikowski lattices satisfying
$S_{\mathrm{fin}}(\mathsf{V}_{\top}, \mathsf{V}_{\top})$ coordinatewise is pre-Pawlikowski and
satisfies $S_{\mathrm{fin}}(\mathsf{V}_{\top}, \mathsf{V}_{\top})$. -/
theorem isPrePawlikowski_and_hasFinSelection_supCovers_top_pi {P : ℕ → Type*}
    [∀ n, Lattice (P n)] [∀ n, BoundedOrder (P n)] [∀ n, HasEnoughInfPrimes (P n)]
    (hsel : ∀ n, Topology.HasFinSelection (supCovers (⊤ : P n)) (supCovers (⊤ : P n))) :
    IsPrePawlikowski (∀ n : ℕ, P n) ∧
      Topology.HasFinSelection (supCovers (⊤ : ∀ n, P n)) (supCovers (⊤ : ∀ n, P n)) :=
  ⟨isPrePawlikowski_of_boundedOrder, hasFinSelection_supCovers_top_pi hsel⟩

/-- Predicate form of the countable product lemma for pre-Pawlikowski lattices: if each `P n` is
pre-Pawlikowski (`Papers.arxiv_2102_12901.IsPrePawlikowski`) with maximum `topP n` and satisfies
$S_{\mathrm{fin}}(\mathsf{V}_{\top}, \mathsf{V}_{\top})$, then the countable product
`∀ n : ℕ, P n` is pre-Pawlikowski and satisfies
$S_{\mathrm{fin}}(\mathsf{V}_{\top}, \mathsf{V}_{\top})$ with respect to `topP`. -/
theorem pi_isPrePawlikowski_and_hasFinSelection {P : ℕ → Type*} [∀ n, Lattice (P n)]
    (hP : ∀ n, IsPrePawlikowski (P n)) (topP : ∀ n, P n) (htop : ∀ n x, x ≤ topP n)
    (hsel : ∀ n, Topology.HasFinSelection (supCovers (topP n)) (supCovers (topP n))) :
    IsPrePawlikowski (∀ n : ℕ, P n) ∧
      Topology.HasFinSelection (supCovers topP) (supCovers topP) := by
  classical
  choose botP _ hbt using fun n ↦ (isPrePawlikowski_iff.mp (hP n)).1
  let _ : ∀ n, BoundedOrder (P n) := fun n ↦
    { bot := botP n
      bot_le := fun x ↦ (hbt n x).1
      top := topP n
      le_top := htop n }
  let _ : ∀ n, HasEnoughInfPrimes (P n) := fun n ↦ (isPrePawlikowski_iff.mp (hP n)).2
  exact isPrePawlikowski_and_hasFinSelection_supCovers_top_pi hsel

end ProductPrePawlikowski

/-! ### Strong defeat in $\mathsf{G}_{\mathrm{fin}}(\mathsf{V}_{\top}, \mathsf{V}_{\top})$ -/

section StrongDefeat

private def coordEmbed {P : Type*} [Bot P] (n : ℕ) (a : P) : ℕ → P :=
  Function.update (⊥ : ℕ → P) n a

private lemma coordEmbed_mem_supCovers {P : Type*} [Lattice P] [BoundedOrder P]
    {A : Set P} (hA : A ∈ supCovers (⊤ : P)) :
    {g : ℕ → P | ∃ n a, a ∈ A ∧ coordEmbed n a = g} ∈ supCovers (⊤ : ℕ → P) := by
  rw [mem_supCovers_iff] at hA ⊢
  refine ⟨fun _ _ ↦ le_top, fun u hu n ↦ hA.2 fun a ha ↦ ?_⟩
  have hle : coordEmbed n a ≤ u := hu ⟨n, a, ha, rfl⟩
  simpa [coordEmbed] using hle n

private noncomputable def coordExtract {P : Type*} [Bot P] (g : ℕ → P) : P := by
  classical
  exact if h : ∃ n, g n ≠ ⊥ then g (Nat.find h) else ⊥

private lemma coordExtract_coordEmbed {P : Type*} [Bot P] (n : ℕ) (a : P) :
    coordExtract (coordEmbed n a) = a := by
  classical
  by_cases ha : a = ⊥
  · subst ha
    have hnone : ¬ ∃ m, coordEmbed n (⊥ : P) m ≠ ⊥ := by
      rintro ⟨m, hm⟩
      by_cases hmn : m = n
      · subst hmn; simp [coordEmbed] at hm
      · simp [coordEmbed, hmn] at hm
    simp [coordExtract, hnone]
  · have hex : ∃ m, coordEmbed n a m ≠ ⊥ := ⟨n, by simpa [coordEmbed] using ha⟩
    have hfind : Nat.find hex = n := by
      have hspec := Nat.find_spec hex
      by_contra hne
      apply hspec
      change Function.update (⊥ : ℕ → P) n a (Nat.find hex) = ⊥
      rw [Function.update_of_ne hne]
      rfl
    dsimp only [coordExtract]
    split_ifs
    rw [hfind]
    simp [coordEmbed]

/-- In a bounded lattice with enough meet-primes satisfying
$S_{\mathrm{fin}}(\mathsf{V}_{\top}, \mathsf{V}_{\top})$, every Player I strategy $\sigma$ in
$\mathsf{G}_{\mathrm{fin}}(\mathsf{V}_{\top}, \mathsf{V}_{\top})$ admits a legal play $F$ such
that for every non-top element $p$, $\sup F_n \not\leq p$ for infinitely many $n$. -/
theorem exists_legalFinPlay_forall_not_le_infinitely_often
    {P : Type*} [Lattice P] [BoundedOrder P] [HasEnoughInfPrimes P]
    (hsel : Topology.HasFinSelection (supCovers (⊤ : P)) (supCovers (⊤ : P)))
    (σ : List (Finset P) → Set P) (hσ : Topology.IsFinGameStrategy (supCovers (⊤ : P)) σ) :
    ∃ F : ℕ → Finset P, Topology.IsLegalFinPlay σ F ∧
      ∀ p : P, p ≠ ⊤ → {n : ℕ | ¬ (F n).sup id ≤ p}.Infinite := by
  classical
  let σ' : List (Finset (ℕ → P)) → Set (ℕ → P) := fun s' ↦
    {g : ℕ → P | ∃ n a, a ∈ σ (s'.map fun K ↦ K.image coordExtract) ∧ coordEmbed n a = g}
  have hσ' : Topology.IsFinGameStrategy (supCovers (⊤ : ℕ → P)) σ' :=
    Topology.isFinGameStrategy_iff.mpr fun s' ↦ coordEmbed_mem_supCovers (hσ.mem _)
  have hpi_sel : Topology.HasFinSelection (supCovers (⊤ : ℕ → P)) (supCovers (⊤ : ℕ → P)) :=
    hasFinSelection_supCovers_top_pi fun _ ↦ hsel
  have hnot_win : ¬ Topology.HasWinningFinStrategyOne (supCovers (⊤ : ℕ → P))
      (supCovers (⊤ : ℕ → P)) :=
    (hasFinSelection_supCovers_iff_not_hasWinningFinStrategyOne (⊤ : ℕ → P)).mp hpi_sel
  have hnot_σ' : ¬ Topology.IsWinningFinOne (supCovers (⊤ : ℕ → P)) (supCovers (⊤ : ℕ → P)) σ' :=
    fun h ↦ hnot_win h.hasWinningFinStrategyOne
  rw [Topology.isWinningFinOne_iff] at hnot_σ'
  push Not at hnot_σ'
  obtain ⟨F', hF'_legal, hF'_sup⟩ := hnot_σ' hσ'
  let F : ℕ → Finset P := fun k ↦ (F' k).image coordExtract
  have hF_legal : Topology.IsLegalFinPlay σ F := Topology.isLegalFinPlay_iff.mpr fun k a ha ↦ by
    obtain ⟨g, hgF, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ha)
    obtain ⟨n, a', ha', rfl⟩ := (Topology.isLegalFinPlay_iff.mp hF'_legal) k hgF
    have hmap : (List.ofFn fun i : Fin k ↦ F' i).map (fun K ↦ K.image coordExtract) =
        List.ofFn fun i : Fin k ↦ F i := by
      rw [List.map_ofFn]
      rfl
    rw [coordExtract_coordEmbed]
    simpa [hmap] using ha'
  refine ⟨F, hF_legal, fun p hp ↦ Set.infinite_iff_exists_gt.mpr fun N₀ ↦ ?_⟩
  have hsupp_fin : ∀ (j : ℕ) (g : ℕ → P), g ∈ F' j → {m : ℕ | g m ≠ ⊥}.Finite := by
    intro j g hg
    obtain ⟨n, a, _, rfl⟩ := (Topology.isLegalFinPlay_iff.mp hF'_legal) j hg
    refine (Set.finite_singleton n).subset fun m hm ↦ ?_
    by_contra hmn
    have hne : m ≠ n := hmn
    apply hm
    change Function.update (⊥ : ℕ → P) n a m = ⊥
    rw [Function.update_of_ne hne]
    rfl
  let S : Set ℕ := ⋃ j ∈ Finset.range (N₀ + 1), ⋃ g ∈ F' j, {m : ℕ | g m ≠ ⊥}
  have hS_fin : S.Finite :=
    (Finset.range (N₀ + 1)).finite_toSet.biUnion fun j _ ↦
      (F' j).finite_toSet.biUnion fun g hg ↦ hsupp_fin j g hg
  obtain ⟨m, -, hmS⟩ := (Set.infinite_univ.sdiff hS_fin).nonempty
  let p' : ℕ → P := Function.update (⊤ : ℕ → P) m p
  have hnot_top : ¬ (⊤ : ℕ → P) ≤ p' := fun hle ↦ hp (top_unique (by simpa [p'] using hle m))
  have hnot_ub : ¬ ∀ g ∈ (⋃ k : ℕ, (F' k : Set (ℕ → P))), g ≤ p' :=
    fun hub ↦ hnot_top ((mem_supCovers_iff.mp hF'_sup).2 hub)
  push Not at hnot_ub
  obtain ⟨g, hgU, hgp'⟩ := hnot_ub
  obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hgU
  have hgm_not_le : ¬ g m ≤ p := by
    intro hgm
    apply hgp'
    intro i
    by_cases him : i = m
    · subst him; simpa [p'] using hgm
    · simp [p', him]
  have hgm_ne_bot : g m ≠ ⊥ := fun hbot ↦ hgm_not_le (hbot ▸ bot_le)
  have hk_gt : N₀ < k := by
    by_contra hle
    have hk_rng : k ∈ Finset.range (N₀ + 1) := Finset.mem_range.mpr (by omega)
    exact hmS (Set.mem_iUnion₂.mpr ⟨k, hk_rng, Set.mem_iUnion₂.mpr ⟨g, hk, hgm_ne_bot⟩⟩)
  obtain ⟨n, a, haσ, rfl⟩ := (Topology.isLegalFinPlay_iff.mp hF'_legal) k hk
  have hmn : m = n := by
    by_contra hne
    simp [coordEmbed, hne] at hgm_ne_bot
  subst hmn
  have ha_mem : a ∈ F k := Finset.mem_image.mpr ⟨coordEmbed m a, hk, coordExtract_coordEmbed m a⟩
  have ha_not_le : ¬ a ≤ p := by simpa [coordEmbed] using hgm_not_le
  exact ⟨k, fun hsup ↦ ha_not_le ((Finset.le_sup (f := id) ha_mem).trans hsup), hk_gt⟩

/-- Predicate form of the strong-defeat proposition (``): in any
pre-Pawlikowski lattice (`Papers.arxiv_2102_12901.IsPrePawlikowski`) with maximum `topP`
satisfying $S_{\mathrm{fin}}(\mathsf{V}_{\top}, \mathsf{V}_{\top})$, every Player I strategy
$\sigma$ in $\mathsf{G}_{\mathrm{fin}}(\mathsf{V}_{\top}, \mathsf{V}_{\top})$ admits a legal
play $F$ whose finite joins fail to lie below every non-top element infinitely often. -/
theorem exists_legalFinPlay_forall_not_le_infinitely_often_of_isPrePawlikowski
    {P : Type*} [Lattice P] (hP : IsPrePawlikowski P) (topP : P) (htop : ∀ x, x ≤ topP)
    (hsel : Topology.HasFinSelection (supCovers topP) (supCovers topP))
    (σ : List (Finset P) → Set P) (hσ : Topology.IsFinGameStrategy (supCovers topP) σ) :
    ∃ F : ℕ → Finset P, Topology.IsLegalFinPlay σ F ∧
      ∀ p : P, p ≠ topP → {n : ℕ | ∃ x ∈ F n, ¬ x ≤ p}.Infinite := by
  let _ : BoundedOrder P := boundedOrderOfIsPrePawlikowski hP topP htop
  let _ : HasEnoughInfPrimes P := (isPrePawlikowski_iff.mp hP).2
  obtain ⟨F, hF_legal, hF_inf⟩ := exists_legalFinPlay_forall_not_le_infinitely_often hsel σ hσ
  refine ⟨F, hF_legal, fun p hp ↦ ?_⟩
  simpa only [Finset.sup_le_iff, id_eq, not_forall, exists_prop] using hF_inf p hp

end StrongDefeat

/-! ### Single-selection extraction from frequently evading finite sets -/

section FrequentlyNotLeSelection

private lemma infPrime_finset_inf'_le {P ι : Type*} [SemilatticeInf P] {q : P}
    (hq : InfPrime q) {s : Finset ι} (hs : s.Nonempty) {f : ι → P} (hle : s.inf' hs f ≤ q) :
    ∃ i ∈ s, f i ≤ q := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i =>
    exact ⟨i, Finset.mem_singleton_self i, by simpa using hle⟩
  | cons i t hit ht ih =>
    rw [Finset.inf'_cons (H := ht)] at hle
    rcases hq.inf_le.mp hle with hi | ht_le
    · exact ⟨i, Finset.mem_cons_self i t, hi⟩
    · obtain ⟨j, hj, hjq⟩ := ih ht_le
      exact ⟨j, Finset.mem_cons_of_mem hj, hjq⟩

private lemma nontrivial_of_hasSingleSelection_supCovers_top {P : Type*} [Lattice P]
    [BoundedOrder P] (hsel : Topology.HasSingleSelection (supCovers (⊤ : P)) (supCovers (⊤ : P))) :
    Nontrivial P := by
  by_contra hsub
  have : Subsingleton P := not_nontrivial_iff_subsingleton.mp hsub
  have hemp : (∅ : Set P) ∈ supCovers (⊤ : P) :=
    mem_supCovers_iff.mpr ⟨fun _ h ↦ h.elim, fun u _ ↦ le_of_eq (Subsingleton.elim _ _)⟩
  obtain ⟨u, hu, _⟩ := (Topology.hasSingleSelection_iff.mp hsel) (fun _ ↦ ∅) (fun _ ↦ hemp)
  exact hu 0

/-- In a bounded lattice with enough meet-primes satisfying
$S_1(\mathsf{V}_{\top}, \mathsf{V}_{\top})$, if $(F_n)_{n \in \mathbb{N}}$ is a sequence of
nonempty finite subsets such that for every $p \neq \top$ there are infinitely many $n$ with
$\sup F_n \not\leq p$, then one can pick $f_n \in F_n$ for all $n$ with $\sup_n f_n = \top$. -/
theorem exists_mem_range_supCovers_top_of_frequently_not_le
    {P : Type*} [Lattice P] [BoundedOrder P] [HasEnoughInfPrimes P]
    (hsel : Topology.HasSingleSelection (supCovers (⊤ : P)) (supCovers (⊤ : P)))
    {F : ℕ → Finset P} (hFne : ∀ n, (F n).Nonempty)
    (hinf : ∀ p : P, p ≠ ⊤ → {n : ℕ | ¬ (F n).sup id ≤ p}.Infinite) :
    ∃ f : ℕ → P, (∀ n, f n ∈ F n) ∧ Set.range f ∈ supCovers (⊤ : P) := by
  classical
  let 𝒱 : ℕ → Set P := fun n ↦
    {x : P | ∃ (J : Finset ℕ) (hJ : J.Nonempty) (g : ℕ → P),
      J.card = n + 1 ∧ (∀ j ∈ J, g j ∈ F j) ∧ J.inf' hJ g = x}
  have h𝒱 : ∀ n, 𝒱 n ∈ supCovers (⊤ : P) := fun n ↦ by
    rw [mem_supCovers_iff]
    refine ⟨fun _ _ ↦ le_top, fun u hu ↦ by_contra fun hnot ↦ ?_⟩
    obtain ⟨q, hq_prime, huq, htop_not_le⟩ := HasEnoughInfPrimes.exists_infPrime_le_not_le hnot
    have hq_ne : q ≠ ⊤ := fun hq_eq ↦ htop_not_le (hq_eq ▸ le_rfl)
    obtain ⟨J, hJsub, hJcard⟩ := (hinf q hq_ne).exists_subset_card_eq (n + 1)
    have hJne : J.Nonempty := Finset.card_pos.mp (hJcard ▸ Nat.succ_pos n)
    have hchoose : ∀ j : ℕ, ∃ a : P, (j ∈ J → a ∈ F j ∧ ¬ a ≤ q) := fun j ↦ by
      by_cases hj : j ∈ J
      · have hnot_sup : ¬ (F j).sup id ≤ q := hJsub hj
        rw [Finset.sup_le_iff] at hnot_sup
        push Not at hnot_sup
        obtain ⟨a, haF, haq⟩ := hnot_sup
        exact ⟨a, fun _ ↦ ⟨haF, haq⟩⟩
      · exact ⟨⊥, fun h ↦ (hj h).elim⟩
    choose g hg using hchoose
    have hmem : J.inf' hJne g ∈ 𝒱 n :=
      ⟨J, hJne, g, hJcard, fun j hj ↦ (hg j hj).1, rfl⟩
    have hle_q : J.inf' hJne g ≤ q := (hu hmem).trans huq
    obtain ⟨j, hj, hjq⟩ := infPrime_finset_inf'_le hq_prime hJne hle_q
    exact (hg j hj).2 hjq
  obtain ⟨v, hv_mem, hv_sup⟩ := (Topology.hasSingleSelection_iff.mp hsel) 𝒱 h𝒱
  choose J hJne g hJcard hg_mem hv_eq using hv_mem
  let step (n : ℕ) (prev : ∀ i, i < n → ℕ) : ℕ :=
    let used : Finset ℕ := (Finset.univ : Finset (Fin n)).image fun i ↦ prev i.1 i.2
    have hlt : used.card < (J n).card := by
      calc used.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_image_le
        _ = n := Finset.card_fin n
        _ < n + 1 := Nat.lt_succ_self n
        _ = (J n).card := (hJcard n).symm
    have hdiff_ne : (J n \ used).Nonempty := by
      obtain ⟨m, hmJ, hmU⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      exact ⟨m, Finset.mem_sdiff.mpr ⟨hmJ, hmU⟩⟩
    (J n \ used).min' hdiff_ne
  let k : ℕ → ℕ := WellFounded.fix Nat.lt_wfRel.wf step
  have hk_eq : ∀ n, k n = step n (fun i _ ↦ k i) := WellFounded.fix_eq Nat.lt_wfRel.wf step
  have hk_mem : ∀ n, k n ∈ J n := fun n ↦ by
    rw [hk_eq n]
    exact (Finset.mem_sdiff.mp (Finset.min'_mem _ _)).1
  have hk_ne_prev : ∀ {i n : ℕ}, i < n → k n ≠ k i := fun {i n} hin hEq ↦ by
    have hmem_sdiff : k n ∈ J n \
        ((Finset.univ : Finset (Fin n)).image fun j : Fin n ↦ k j.1) := by
      rw [hk_eq n]
      exact Finset.min'_mem _ _
    have him : k i ∈ (Finset.univ : Finset (Fin n)).image fun j : Fin n ↦ k j.1 :=
      Finset.mem_image.mpr ⟨⟨i, hin⟩, Finset.mem_univ _, rfl⟩
    exact (Finset.mem_sdiff.mp hmem_sdiff).2 (hEq ▸ him)
  have hk_inj : Function.Injective k := by
    intro a b hab
    rcases lt_trichotomy a b with h | rfl | h
    · exact absurd hab.symm (hk_ne_prev h)
    · rfl
    · exact absurd hab (hk_ne_prev h)
  let f : ℕ → P := fun m ↦
    if hm : ∃ n, k n = m then g (Classical.choose hm) m else Classical.choose (hFne m)
  refine ⟨f, fun m ↦ ?_, mem_supCovers_iff.mpr ⟨fun _ _ ↦ le_top, fun u hu ↦ ?_⟩⟩
  · dsimp only [f]
    split_ifs with hm
    · have h1 := hg_mem (Classical.choose hm) (k (Classical.choose hm)) (hk_mem _)
      rwa [Classical.choose_spec hm] at h1
    · exact Classical.choose_spec (hFne m)
  · refine (mem_supCovers_iff.mp hv_sup).2 ?_
    rintro _ ⟨n, rfl⟩
    have hex : ∃ i, k i = k n := ⟨n, rfl⟩
    have hch : Classical.choose hex = n := hk_inj (Classical.choose_spec hex)
    have hfk : f (k n) = g n (k n) := by
      dsimp only [f]
      simp only [hex, ↓reduceDIte, hch]
    have hv_le : v n ≤ f (k n) := by
      rw [hfk, ← hv_eq n]
      exact Finset.inf'_le (g n) (hk_mem n)
    exact hv_le.trans (hu ⟨k n, rfl⟩)

/-- Predicate form of the single-selection extraction lemma: in any pre-Pawlikowski lattice
(`Papers.arxiv_2102_12901.IsPrePawlikowski`) with maximum `topP` satisfying
$S_1(\mathsf{V}_{\top}, \mathsf{V}_{\top})$, every sequence of nonempty finite subsets
frequently evading every non-top element admits a selector sequence with supremum `topP`. -/
theorem exists_mem_range_supCovers_of_isPrePawlikowski
    {P : Type*} [Lattice P] (hP : IsPrePawlikowski P) (topP : P) (htop : ∀ x, x ≤ topP)
    (hsel : Topology.HasSingleSelection (supCovers topP) (supCovers topP))
    {F : ℕ → Finset P} (hFne : ∀ n, (F n).Nonempty)
    (hinf : ∀ p : P, p ≠ topP → {n : ℕ | ∃ x ∈ F n, ¬ x ≤ p}.Infinite) :
    ∃ f : ℕ → P, (∀ n, f n ∈ F n) ∧ Set.range f ∈ supCovers topP := by
  let _ : BoundedOrder P := boundedOrderOfIsPrePawlikowski hP topP htop
  let _ : HasEnoughInfPrimes P := (isPrePawlikowski_iff.mp hP).2
  refine exists_mem_range_supCovers_top_of_frequently_not_le hsel hFne fun p hp ↦ ?_
  simpa only [Finset.sup_le_iff, id_eq, not_forall, exists_prop] using hinf p hp

private lemma hasSingleSelection_supCovers_top_bool :
    Topology.HasSingleSelection (supCovers (⊤ : Bool)) (supCovers (⊤ : Bool)) := by
  rw [Topology.hasSingleSelection_iff]
  intro U hU
  have htrue : ∀ n, (⊤ : Bool) ∈ U n := fun n ↦ by
    by_contra hnot
    have hsub : U n ⊆ {false} := fun b hb ↦ by
      cases b with | false => rfl | true => exact False.elim (hnot hb)
    have hfalse_ub : (false : Bool) ∈ upperBounds (U n) := fun b hb ↦ by
      rw [Set.mem_singleton_iff.mp (hsub hb)]
    exact absurd ((mem_supCovers_iff.mp (hU n)).2 hfalse_ub) (by decide)
  exact ⟨fun _ ↦ ⊤, htrue, mem_supCovers_iff.mpr ⟨fun _ _ ↦ le_top, fun _ hu ↦ hu ⟨0, rfl⟩⟩⟩

/-- Counterexample in `Bool` witnessing that dropping the nonemptiness hypothesis
`∀ n, (F n).Nonempty` breaks the full-sequence selector conclusion: taking `F 0 = ∅` and
`F (n + 1) = {true}` satisfies `HasSingleSelection (supCovers ⊤) (supCovers ⊤)` and
`∀ p ≠ ⊤, {n | ¬ (F n).sup id ≤ p}.Infinite`, yet admits no selector `f n ∈ F n`. -/
theorem exists_frequently_not_le_not_exists_mem :
    ∃ (P : Type) (_ : Lattice P) (_ : BoundedOrder P) (_ : HasEnoughInfPrimes P)
      (F : ℕ → Finset P),
      Topology.HasSingleSelection (supCovers (⊤ : P)) (supCovers (⊤ : P)) ∧
      (∀ p : P, p ≠ ⊤ → {n : ℕ | ¬ (F n).sup id ≤ p}.Infinite) ∧
      ¬ ∃ f : ℕ → P, ∀ n, f n ∈ F n := by
  let F : ℕ → Finset Bool
    | 0 => ∅
    | _ + 1 => {true}
  refine ⟨Bool, inferInstance, inferInstance, inferInstance, F,
    hasSingleSelection_supCovers_top_bool, fun p hp ↦ ?_, fun ⟨f, hf⟩ ↦ ?_⟩
  · have hpf : p = false := by cases p with | false => rfl | true => exact False.elim (hp rfl)
    subst hpf
    refine Set.infinite_iff_exists_gt.mpr fun N₀ ↦ ⟨N₀ + 1, ?_, Nat.lt_succ_self N₀⟩
    change ¬ (F (N₀ + 1)).sup id ≤ false
    simp [F]
  · have hf0 := hf 0
    simp [F] at hf0

/-- Unguarded subsequence form of the single-selection extraction lemma: without assuming
`∀ n, (F n).Nonempty`, one obtains a strictly increasing subsequence `φ : ℕ → ℕ` and selectors
`f k ∈ F (φ k)` with `Set.range f ∈ supCovers (⊤ : P)`. -/
theorem exists_strictMono_mem_supCovers_top_of_frequently_not_le
    {P : Type*} [Lattice P] [BoundedOrder P] [HasEnoughInfPrimes P]
    (hsel : Topology.HasSingleSelection (supCovers (⊤ : P)) (supCovers (⊤ : P)))
    {F : ℕ → Finset P}
    (hinf : ∀ p : P, p ≠ ⊤ → {n : ℕ | ¬ (F n).sup id ≤ p}.Infinite) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ f : ℕ → P,
      (∀ k, f k ∈ F (φ k)) ∧ Set.range f ∈ supCovers (⊤ : P) := by
  have hnt : Nontrivial P := nontrivial_of_hasSingleSelection_supCovers_top hsel
  have hS_inf : {n : ℕ | (F n).Nonempty}.Infinite :=
    (hinf ⊥ bot_ne_top).mono fun n hn ↦ by_contra fun hemp ↦
      absurd (by simp [Finset.not_nonempty_iff_eq_empty.mp hemp]) hn
  let φ : ℕ → ℕ := Nat.nth (fun n ↦ (F n).Nonempty)
  have hφ_mono : StrictMono φ := Nat.nth_strictMono hS_inf
  have hφ_ne : ∀ k, (F (φ k)).Nonempty := fun k ↦ Nat.nth_mem_of_infinite hS_inf k
  have hφ_rng : Set.range φ = {n : ℕ | (F n).Nonempty} := Nat.range_nth_of_infinite hS_inf
  have hinf' : ∀ p : P, p ≠ ⊤ → {k : ℕ | ¬ (F (φ k)).sup id ≤ p}.Infinite := by
    intro p hp
    have himg : φ '' {k : ℕ | ¬ (F (φ k)).sup id ≤ p} = {n : ℕ | ¬ (F n).sup id ≤ p} := by
      ext n
      refine ⟨fun ⟨k, hk, hkn⟩ ↦ hkn ▸ hk, fun hn ↦ ?_⟩
      have hn_ne : (F n).Nonempty := by_contra fun hemp ↦
        hn (by simp [Finset.not_nonempty_iff_eq_empty.mp hemp])
      obtain ⟨k, rfl⟩ := show n ∈ Set.range φ from hφ_rng ▸ hn_ne
      exact ⟨k, hn, rfl⟩
    exact (Set.infinite_image_iff hφ_mono.injective.injOn).mp (himg ▸ hinf p hp)
  obtain ⟨f, hf_mem, hf_sup⟩ :=
    exists_mem_range_supCovers_top_of_frequently_not_le hsel hφ_ne hinf'
  exact ⟨φ, hφ_mono, f, hf_mem, hf_sup⟩

end FrequentlyNotLeSelection

/-! ### Pointless Pawlikowski theorem -/

section PointlessPawlikowski

private noncomputable def coverOfHistories {P : Type*} [Lattice P] [BoundedOrder P]
    (σ : List P → Set P) (H : Finset (List P)) : Set P :=
  {x : P | ∃ g : List P → P, (∀ h ∈ H, g h ∈ σ h) ∧ H.inf g = x}

private lemma coverOfHistories_mem_supCovers {P : Type*} [Lattice P] [BoundedOrder P]
    [IsSupMeetDistrib P] {σ : List P → Set P}
    (hσ : Topology.IsSingleGameStrategy (supCovers (⊤ : P)) σ)
    {H : Finset (List P)} (hH : H.Nonempty) :
    coverOfHistories σ H ∈ supCovers (⊤ : P) :=
  IsSupMeetDistrib.supCovers_top_finset_inf hH fun h _ ↦ hσ.mem h

private noncomputable def historyStepAt {P : Type*} [Lattice P] [BoundedOrder P]
    (σ : List P → Set P) (H : Finset (List P)) (a : P) (h : List P) : P := by
  classical
  exact if ha : a ∈ coverOfHistories σ H then Classical.choose ha h else ⊥

private lemma historyStepAt_mem {P : Type*} [Lattice P] [BoundedOrder P]
    {σ : List P → Set P} {H : Finset (List P)} {a : P}
    (ha : a ∈ coverOfHistories σ H) {h : List P} (hh : h ∈ H) :
    historyStepAt σ H a h ∈ σ h := by
  classical
  dsimp only [historyStepAt]
  split_ifs
  exact (Classical.choose_spec ha).1 h hh

private lemma le_historyStepAt {P : Type*} [Lattice P] [BoundedOrder P]
    {σ : List P → Set P} {H : Finset (List P)} {a : P}
    (ha : a ∈ coverOfHistories σ H) {h : List P} (hh : h ∈ H) :
    a ≤ historyStepAt σ H a h := by
  classical
  dsimp only [historyStepAt]
  split_ifs
  exact le_of_eq_of_le (Classical.choose_spec ha).2.symm (Finset.inf_le hh)

private noncomputable def g1Histories {P : Type*} [Lattice P] [BoundedOrder P]
    (σ : List P → Set P) : List (Finset P) → Finset (List P)
  | [] => {[]}
  | G :: t => by
    classical
    exact if G.Nonempty then
      (g1Histories σ t).biUnion fun h ↦
        G.image fun a ↦ h ++ [historyStepAt σ (g1Histories σ t) a h]
    else g1Histories σ t

private lemma g1Histories_nonempty {P : Type*} [Lattice P] [BoundedOrder P]
    (σ : List P → Set P) (t : List (Finset P)) : (g1Histories σ t).Nonempty := by
  classical
  induction t with
  | nil => exact ⟨[], Finset.mem_singleton_self []⟩
  | cons G t ih =>
    dsimp only [g1Histories]
    split_ifs with hG
    · obtain ⟨h, hh⟩ := ih
      obtain ⟨a, ha⟩ := hG
      exact ⟨_, Finset.mem_biUnion.mpr ⟨h, hh, Finset.mem_image.mpr ⟨a, ha, rfl⟩⟩⟩
    · exact ih

private lemma append_historyStepAt_mem_g1Histories {P : Type*} [Lattice P] [BoundedOrder P]
    {σ : List P → Set P} {t : List (Finset P)} {G : Finset P}
    {a : P} (ha : a ∈ G) {h : List P} (hh : h ∈ g1Histories σ t) :
    h ++ [historyStepAt σ (g1Histories σ t) a h] ∈ g1Histories σ (G :: t) := by
  classical
  have hG : G.Nonempty := ⟨a, ha⟩
  dsimp only [g1Histories]
  simp only [hG, ↓reduceIte, Finset.mem_biUnion]
  exact ⟨h, hh, Finset.mem_image.mpr ⟨a, ha, rfl⟩⟩

/-- Order-theoretic Pawlikowski theorem: in a Pawlikowski lattice (a bounded lattice with enough
meet-primes and sup-meet distributivity), the Rothberger single-selection principle
$S_1(\mathsf{V}_{\top}, \mathsf{V}_{\top})$ implies that Player I has no winning strategy in
the game $\mathsf{G}_1(\mathsf{V}_{\top}, \mathsf{V}_{\top})$. -/
theorem not_hasWinningSingleStrategyOne_supCovers_top
    {P : Type*} [Lattice P] [BoundedOrder P] [HasEnoughInfPrimes P] [IsSupMeetDistrib P]
    (hsel : Topology.HasSingleSelection (supCovers (⊤ : P)) (supCovers (⊤ : P))) :
    ¬ Topology.HasWinningSingleStrategyOne (supCovers (⊤ : P)) (supCovers (⊤ : P)) := by
  classical
  intro hwin
  rw [Topology.hasWinningSingleStrategyOne_iff] at hwin
  obtain ⟨σ, hσ⟩ := hwin
  rw [Topology.isWinningSingleOne_iff] at hσ
  let σ' : List (Finset P) → Set P := fun s ↦ coverOfHistories σ (g1Histories σ s.reverse)
  have hσ' : Topology.IsFinGameStrategy (supCovers (⊤ : P)) σ' :=
    Topology.isFinGameStrategy_iff.mpr fun s ↦
      coverOfHistories_mem_supCovers hσ.1 (g1Histories_nonempty σ s.reverse)
  obtain ⟨F, hF_legal, hF_inf⟩ :=
    exists_legalFinPlay_forall_not_le_infinitely_often hsel.hasFinSelection σ' hσ'
  obtain ⟨φ, hφ_mono, f, hf_mem, hf_sup⟩ :=
    exists_strictMono_mem_supCovers_top_of_frequently_not_le hsel hF_inf
  have hS_inf : {n : ℕ | (F n).Nonempty}.Infinite := by
    refine (Set.infinite_range_of_injective hφ_mono.injective).mono ?_
    rintro _ ⟨k, rfl⟩
    exact ⟨f k, hf_mem k⟩
  let ψ : ℕ → ℕ := Nat.nth (fun n ↦ (F n).Nonempty)
  have hψ_mono : StrictMono ψ := Nat.nth_strictMono hS_inf
  have hψ_ne : ∀ m, (F (ψ m)).Nonempty := fun m ↦ Nat.nth_mem_of_infinite hS_inf m
  have hψ_rng : Set.range ψ = {n : ℕ | (F n).Nonempty} := Nat.range_nth_of_infinite hS_inf
  let pickMove (n : ℕ) : P :=
    if hφn : ∃ k, φ k = n then f (Classical.choose hφn)
    else if hn : (F n).Nonempty then Classical.choose hn else ⊥
  have hpick_mem : ∀ {n : ℕ}, (F n).Nonempty → pickMove n ∈ F n := fun {n} hn ↦ by
    dsimp only [pickMove]
    split_ifs with hφn
    · have h1 := hf_mem (Classical.choose hφn)
      rwa [Classical.choose_spec hφn] at h1
    · exact Classical.choose_spec hn
  have hpick_φ : ∀ k, pickMove (φ k) = f k := fun k ↦ by
    have hex : ∃ j, φ j = φ k := ⟨k, rfl⟩
    have hch : Classical.choose hex = k := hφ_mono.injective (Classical.choose_spec hex)
    dsimp only [pickMove]
    simp only [hex, ↓reduceDIte, hch]
  let prefRev (n : ℕ) : List (Finset P) := (List.ofFn fun i : Fin n ↦ F i).reverse
  have hprefRev_succ : ∀ n, prefRev (n + 1) = F n :: prefRev n := fun n ↦ by
    dsimp only [prefRev]
    rw [List.ofFn_succ' (f := fun i : Fin (n + 1) ↦ F i.1), List.concat_eq_append,
      List.reverse_append, List.reverse_singleton, List.singleton_append]
    rfl
  let H : ℕ → List P := Nat.rec [] fun n prev ↦
    if (F n).Nonempty then
      prev ++ [historyStepAt σ (g1Histories σ (prefRev n)) (pickMove n) prev]
    else prev
  have hH_mem : ∀ n, H n ∈ g1Histories σ (prefRev n) := fun n ↦ by
    induction n with
    | zero => exact Finset.mem_singleton_self []
    | succ n ih =>
      rw [hprefRev_succ n]
      dsimp only [H]
      split_ifs with hn
      · exact append_historyStepAt_mem_g1Histories (hpick_mem hn) ih
      · dsimp only [g1Histories]
        simp only [hn, ↓reduceIte]
        exact ih
  have hH_const : ∀ {a b : ℕ}, a ≤ b → (∀ n, a ≤ n → n < b → ¬ (F n).Nonempty) →
      H b = H a := by
    intro a b hab hno
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    induction d with
    | zero => rfl
    | succ d ih =>
      have hbad : ¬ (F (a + d)).Nonempty := hno (a + d) (Nat.le_add_right a d) (by omega)
      have ih' := ih (Nat.le_add_right a d) fun n hn1 hn2 ↦ hno n hn1 (by omega)
      change (if (F (a + d)).Nonempty then
          H (a + d) ++ [historyStepAt σ (g1Histories σ (prefRev (a + d)))
            (pickMove (a + d)) (H (a + d))]
        else H (a + d)) = H a
      split_ifs
      exact ih'
  have hno_lt_zero : ∀ n < ψ 0, ¬ (F n).Nonempty := fun n hn hne ↦ by
    obtain ⟨j, rfl⟩ := show n ∈ Set.range ψ from hψ_rng ▸ hne
    exact absurd (hψ_mono.lt_iff_lt.mp hn) (Nat.not_lt_zero j)
  have hno_between : ∀ m n, ψ m < n → n < ψ (m + 1) → ¬ (F n).Nonempty := fun m n h1 h2 hne ↦ by
    obtain ⟨j, rfl⟩ := show n ∈ Set.range ψ from hψ_rng ▸ hne
    have hj1 : m < j := hψ_mono.lt_iff_lt.mp h1
    have hj2 : j < m + 1 := hψ_mono.lt_iff_lt.mp h2
    omega
  let u : ℕ → P := fun m ↦
    historyStepAt σ (g1Histories σ (prefRev (ψ m))) (pickMove (ψ m)) (H (ψ m))
  have hH_ψ : ∀ m, H (ψ m) = List.ofFn fun i : Fin m ↦ u i := fun m ↦ by
    induction m with
    | zero => exact hH_const (Nat.zero_le (ψ 0)) fun n _ hn ↦ hno_lt_zero n hn
    | succ m ih =>
      have hstep : H (ψ (m + 1)) = H (ψ m + 1) :=
        hH_const (hψ_mono (Nat.lt_succ_self m)) fun n hn1 hn2 ↦ hno_between m n hn1 hn2
      have hsucc : H (ψ m + 1) = H (ψ m) ++ [u m] := by
        change (if (F (ψ m)).Nonempty then H (ψ m) ++ [u m] else H (ψ m)) = H (ψ m) ++ [u m]
        split_ifs with hne
        · rfl
        · exact absurd (hψ_ne m) hne
      rw [hstep, hsucc, ih, List.ofFn_succ' (f := fun i : Fin (m + 1) ↦ u i.1),
        List.concat_eq_append]
      rfl
  have hpick_cov : ∀ m, pickMove (ψ m) ∈ coverOfHistories σ (g1Histories σ (prefRev (ψ m))) :=
    fun m ↦ (Topology.isLegalFinPlay_iff.mp hF_legal) (ψ m) (hpick_mem (hψ_ne m))
  have hu_legal : Topology.IsLegalSinglePlay σ u := Topology.isLegalSinglePlay_iff.mpr fun m ↦ by
    dsimp only [u]
    rw [← hH_ψ m]
    exact historyStepAt_mem (hpick_cov m) (hH_mem (ψ m))
  have hu_sup : Set.range u ∈ supCovers (⊤ : P) := by
    rw [mem_supCovers_iff]
    refine ⟨fun _ _ ↦ le_top, fun w hw ↦ (mem_supCovers_iff.mp hf_sup).2 ?_⟩
    rintro _ ⟨k, rfl⟩
    obtain ⟨m, hm⟩ := show φ k ∈ Set.range ψ from hψ_rng ▸ ⟨f k, hf_mem k⟩
    have hle_u : f k ≤ u m := by
      have hle := le_historyStepAt (hpick_cov m) (hH_mem (ψ m))
      dsimp only [u]
      rw [hm, hpick_φ k] at hle ⊢
      exact hle
    exact hle_u.trans (hw ⟨m, rfl⟩)
  exact hσ.2 u hu_legal hu_sup

/-- Predicate form of the order-theoretic Pawlikowski theorem: in any Pawlikowski lattice
(`Papers.arxiv_2102_12901.IsPawlikowski`) with maximum `topP`,
$S_1(\mathsf{V}_{\top}, \mathsf{V}_{\top})$ implies that Player I has no winning strategy in
$\mathsf{G}_1(\mathsf{V}_{\top}, \mathsf{V}_{\top})$. -/
theorem not_hasWinningSingleStrategyOne_of_isPawlikowski {P : Type*} [Lattice P]
    (hP : IsPawlikowski P) (topP : P) (htop : ∀ x, x ≤ topP)
    (hsel : Topology.HasSingleSelection (supCovers topP) (supCovers topP)) :
    ¬ Topology.HasWinningSingleStrategyOne (supCovers topP) (supCovers topP) := by
  obtain ⟨hpre, hdist⟩ := isPawlikowski_iff.mp hP
  let _ : BoundedOrder P := boundedOrderOfIsPrePawlikowski hpre topP htop
  let _ : HasEnoughInfPrimes P := (isPrePawlikowski_iff.mp hpre).2
  let _ : IsSupMeetDistrib P := hdist
  exact not_hasWinningSingleStrategyOne_supCovers_top hsel

/-- Equivalence characterization of the pointless Pawlikowski theorem: in any Pawlikowski lattice,
$S_1(\mathsf{V}_{\top}, \mathsf{V}_{\top})$ holds if and only if Player I has no winning strategy
in $\mathsf{G}_1(\mathsf{V}_{\top}, \mathsf{V}_{\top})$. -/
theorem hasSingleSelection_supCovers_top_iff_not_hasWinningSingleStrategyOne
    {P : Type*} [Lattice P] [BoundedOrder P] [HasEnoughInfPrimes P] [IsSupMeetDistrib P] :
    Topology.HasSingleSelection (supCovers (⊤ : P)) (supCovers (⊤ : P)) ↔
      ¬ Topology.HasWinningSingleStrategyOne (supCovers (⊤ : P)) (supCovers (⊤ : P)) :=
  ⟨not_hasWinningSingleStrategyOne_supCovers_top,
    Topology.HasSingleSelection.of_not_hasWinningSingleStrategyOne⟩

/-- Unconditional non-degenerate intended-domain witness on `Bool`: `Bool` is a Pawlikowski
lattice satisfying $S_1(\mathsf{V}_{\top}, \mathsf{V}_{\top})$, and Player I has no winning
strategy in $\mathsf{G}_1(\mathsf{V}_{\top}, \mathsf{V}_{\top})$. -/
theorem not_hasWinningSingleStrategyOne_supCovers_top_bool :
    IsPawlikowski Bool ∧
      Topology.HasSingleSelection (supCovers (⊤ : Bool)) (supCovers (⊤ : Bool)) ∧
      ¬ Topology.HasWinningSingleStrategyOne (supCovers (⊤ : Bool)) (supCovers (⊤ : Bool)) := by
  have hdist : IsSupMeetDistrib Bool := isSupMeetDistrib_iff.mpr fun A s b hA ↦ by
    cases b with
    | true => simpa using hA
    | false =>
      by_cases hne : A.Nonempty
      · have himg : (fun a : Bool ↦ a ⊓ false) '' A = {false} := by
          ext x
          simp only [Set.mem_image, Set.mem_singleton_iff]
          exact ⟨fun ⟨a, _, ha⟩ ↦ ha ▸ by cases a <;> rfl,
            fun hx ↦ ⟨hne.some, hne.some_mem, hx.symm ▸ by cases hne.some <;> rfl⟩⟩
        rw [himg, show s ⊓ false = false by cases s <;> rfl]
        exact isLUB_singleton
      · obtain rfl := Set.not_nonempty_iff_eq_empty.mp hne
        rw [show s = false from le_bot_iff.mp (hA.2 fun _ h ↦ h.elim)]
        simp
  have hpaw : IsPawlikowski Bool := isPawlikowski_of_boundedOrder
  exact ⟨hpaw, hasSingleSelection_supCovers_top_bool,
    not_hasWinningSingleStrategyOne_of_isPawlikowski hpaw ⊤ (fun _ ↦ le_top)
      hasSingleSelection_supCovers_top_bool⟩

end PointlessPawlikowski

end Papers.arxiv_2102_12901
