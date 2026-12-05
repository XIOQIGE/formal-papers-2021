module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zequn Lv, Mei Lu, "Rainbow Independent Sets
   in Cycles", arXiv:2103.05202, https://arxiv.org/abs/2103.05202. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Data.ENat.Lattice
import Mathlib.Data.Finset.Sort

/-!
# Definitions for Rainbow Independent Sets in Cycles

This module formalizes the definitions and basic properties from Section 1 of Zequn Lv and Mei Lu,
"Rainbow Independent Sets in Cycles" (`arXiv:2103.05202`):
- Definition 1 (`IsRainbowSet`, and its equivalence with the strictly-increasing index formulation
  on `Fin m`),
- Rainbow independent sets (`IsRainbowIndepSet`, `IsNRainbowIndepSet`),
- The rainbow independence parameters $f_G(n, m)$ (`rainbowIndepNum`) and
  $f_{\mathcal{C}}(n, m)$ (`rainbowIndepClassNum`),
- Conjecture 1 (`AharoniCycleRainbowConjecture`, Aharoni–Briggs–Kim–Kim Conjecture 2.9),
- The lower bound $f_{C_t}(s, s) \ge s$ for $2s \le t$ (`le_rainbowIndepNum_cycleGraph`),
- Consecutive $s$-vertex arcs on the odd cycle $C_{2s+1}$ (`consecutiveArc`, `IsConsecutiveArc`).
-/

namespace Papers.arxiv_2103_05202

public section

open SimpleGraph

/-- A finite set `R` is a (partial) rainbow set for a family `F : ι → Finset α` if its elements
can be matched injectively to indices `i : ι` with each `x ∈ F i` (Definition 1). -/
def IsRainbowSet {α ι : Type*} (F : ι → Finset α) (R : Finset α) : Prop :=
  ∃ φ : R ↪ ι, ∀ x : R, (x : α) ∈ F (φ x)

lemma isRainbowSet_def {α ι : Type*} (F : ι → Finset α) (R : Finset α) :
    IsRainbowSet F R = ∃ φ : R ↪ ι, ∀ x : R, (x : α) ∈ F (φ x) := by
  unfold IsRainbowSet; rfl

@[simp]
lemma isRainbowSet_iff {α ι : Type*} {F : ι → Finset α} {R : Finset α} :
    IsRainbowSet F R ↔ ∃ φ : R ↪ ι, ∀ x : R, (x : α) ∈ F (φ x) :=
  Iff.rfl

/-- Empty set is always a rainbow set. -/
lemma isRainbowSet_empty {α ι : Type*} (F : ι → Finset α) : IsRainbowSet F ∅ :=
  ⟨⟨fun x => absurd x.2 (Finset.notMem_empty _), fun x => absurd x.2 (Finset.notMem_empty _)⟩,
    fun x => absurd x.2 (Finset.notMem_empty _)⟩

/-- For a finite family `F : Fin m → Finset α`, `IsRainbowSet F R` is equivalent to the literal
Definition 1 formulation: there exist strictly increasing indices `idx : Fin R.card ↪o Fin m` and
distinct elements `x : Fin R.card ↪ α` with `x j ∈ F (idx j)` and `R = univ.map x`. -/
theorem isRainbowSet_iff_orderEmbedding {α : Type*} {m : ℕ} {F : Fin m → Finset α}
    {R : Finset α} :
    IsRainbowSet F R ↔
      ∃ (idx : Fin R.card ↪o Fin m) (x : Fin R.card ↪ α),
        (∀ j, x j ∈ F (idx j)) ∧ R = Finset.univ.map x := by
  constructor
  · rintro ⟨φ, hφ⟩
    let S : Finset (Fin m) := Finset.univ.map ⟨φ, φ.injective⟩
    have hScard : S.card = R.card := by
      simp [S]
    let idx : Fin R.card ↪o Fin m :=
      (Fin.castOrderIso hScard.symm).toOrderEmbedding.trans (S.orderEmbOfFin rfl)
    have hmem : ∀ j : Fin R.card, idx j ∈ S := by
      intro j
      exact Finset.orderEmbOfFin_mem S rfl (Fin.cast hScard.symm j)
    have hex : ∀ j : Fin R.card, ∃ y : R, φ y = idx j := by
      intro j
      obtain ⟨y, _, hy⟩ := Finset.mem_map.mp (hmem j)
      exact ⟨y, hy⟩
    choose y hy using hex
    have hy_inj : Function.Injective (fun j : Fin R.card => (y j : α)) := by
      intro j₁ j₂ h
      have hsub : y j₁ = y j₂ := Subtype.ext h
      have hidx : idx j₁ = idx j₂ := by rw [← hy j₁, ← hy j₂, hsub]
      exact idx.injective hidx
    refine ⟨idx, ⟨fun j => (y j : α), hy_inj⟩, ?_, ?_⟩
    · intro j
      rw [← hy j]
      exact hφ (y j)
    · apply Finset.eq_of_subset_of_card_le
      · intro a ha
        have hmemS : φ ⟨a, ha⟩ ∈ (S : Set (Fin m)) :=
          Finset.mem_map.mpr ⟨⟨a, ha⟩, Finset.mem_univ _, rfl⟩
        rw [← Finset.range_orderEmbOfFin S rfl] at hmemS
        obtain ⟨k, hk⟩ := hmemS
        refine Finset.mem_map.mpr ⟨Fin.cast hScard k, Finset.mem_univ _, ?_⟩
        have hidxk : idx (Fin.cast hScard k) = φ ⟨a, ha⟩ := by
          simpa [idx] using hk
        have hyeq : y (Fin.cast hScard k) = ⟨a, ha⟩ :=
          φ.injective (by rw [hy, hidxk])
        exact congrArg Subtype.val hyeq
      · simp
  · rintro ⟨idx, x, hx, hR⟩
    have hex : ∀ a : R, ∃ j : Fin R.card, x j = a.1 := by
      intro a
      have ha : a.1 ∈ Finset.univ.map x := by
        simp [← hR]
      obtain ⟨j, _, hj⟩ := Finset.mem_map.mp ha
      exact ⟨j, hj⟩
    choose j hj using hex
    have hφ_inj : Function.Injective (fun a : R => idx (j a)) := by
      intro a₁ a₂ h
      have hj_eq : j a₁ = j a₂ := idx.injective h
      apply Subtype.ext
      rw [← hj a₁, ← hj a₂, hj_eq]
    refine ⟨⟨fun a => idx (j a), hφ_inj⟩, ?_⟩
    intro a
    rw [← hj a]
    exact hx (j a)

/-- Image of a rainbow set under an equivalence is a rainbow set for the pushed-forward family. -/
lemma isRainbowSet_map_equiv {α β ι : Type*} [DecidableEq β] (e : α ≃ β)
    {F : ι → Finset α} {R : Finset α} (hR : IsRainbowSet F R) :
    IsRainbowSet (fun i => (F i).image e) (R.image e) := by
  obtain ⟨φ, hφ⟩ := hR
  refine ⟨⟨fun y => φ ⟨e.symm y.1, ?_⟩, ?_⟩, ?_⟩
  · obtain ⟨x, hx, hxy⟩ := Finset.mem_image.mp y.2
    simpa [← hxy] using hx
  · intro y₁ y₂ h
    have hsub := φ.injective h
    have hval : e.symm y₁.1 = e.symm y₂.1 := congrArg Subtype.val hsub
    exact Subtype.ext (e.symm.injective hval)
  · intro y
    obtain ⟨x, hx, hxy⟩ := Finset.mem_image.mp y.2
    have hmem : e.symm y.1 ∈ F (φ ⟨e.symm y.1, by simpa [← hxy] using hx⟩) :=
      hφ ⟨e.symm y.1, by simpa [← hxy] using hx⟩
    exact Finset.mem_image.mpr ⟨e.symm y.1, hmem, e.apply_symm_apply y.1⟩

/-- Reindexing a family by an equivalence preserves rainbow sets. -/
lemma isRainbowSet_comp_equiv {α ι κ : Type*} (σ : κ ≃ ι) {F : ι → Finset α} {R : Finset α} :
    IsRainbowSet (F ∘ σ) R ↔ IsRainbowSet F R := by
  constructor
  · rintro ⟨φ, hφ⟩
    exact ⟨φ.trans σ.toEmbedding, fun x => hφ x⟩
  · rintro ⟨φ, hφ⟩
    refine ⟨φ.trans σ.symm.toEmbedding, fun x => ?_⟩
    simpa [Function.comp] using hφ x

/-- Cardinality of a rainbow set is bounded above by the size of the index type. -/
lemma card_le_of_isRainbowSet {α ι : Type*} [Fintype ι] {F : ι → Finset α} {R : Finset α}
    (hR : IsRainbowSet F R) : R.card ≤ Fintype.card ι := by
  obtain ⟨φ, _⟩ := hR
  simpa [Fintype.card_coe] using Fintype.card_le_of_injective φ φ.injective

/-- A rainbow independent set for a family `F` of vertex sets in a simple graph `G` is an
independent set of `G` that is a (partial) rainbow set for `F`. -/
def IsRainbowIndepSet {V ι : Type*} (G : SimpleGraph V) (F : ι → Finset V) (R : Finset V) :
    Prop :=
  G.IsIndepSet (R : Set V) ∧ IsRainbowSet F R

lemma isRainbowIndepSet_def {V ι : Type*} (G : SimpleGraph V) (F : ι → Finset V) (R : Finset V) :
    IsRainbowIndepSet G F R = (G.IsIndepSet (R : Set V) ∧ IsRainbowSet F R) := by
  unfold IsRainbowIndepSet; rfl

@[simp]
lemma isRainbowIndepSet_iff {V ι : Type*} {G : SimpleGraph V} {F : ι → Finset V} {R : Finset V} :
    IsRainbowIndepSet G F R ↔ G.IsIndepSet (R : Set V) ∧ IsRainbowSet F R :=
  Iff.rfl

/-- A rainbow independent `m`-set for a family `F` in `G`. -/
def IsNRainbowIndepSet {V ι : Type*} (G : SimpleGraph V) (F : ι → Finset V) (m : ℕ)
    (R : Finset V) : Prop :=
  G.IsNIndepSet m R ∧ IsRainbowSet F R

lemma isNRainbowIndepSet_def {V ι : Type*} (G : SimpleGraph V) (F : ι → Finset V) (m : ℕ)
    (R : Finset V) :
    IsNRainbowIndepSet G F m R = (G.IsNIndepSet m R ∧ IsRainbowSet F R) := by
  unfold IsNRainbowIndepSet; rfl

@[simp]
lemma isNRainbowIndepSet_iff {V ι : Type*} {G : SimpleGraph V} {F : ι → Finset V} {m : ℕ}
    {R : Finset V} :
    IsNRainbowIndepSet G F m R ↔ G.IsNIndepSet m R ∧ IsRainbowSet F R :=
  Iff.rfl

/-- The property that every family of `k` independent `n`-sets in `G` has a partial rainbow
independent `m`-set. -/
def HasRainbowIndepProp {V : Type*} (G : SimpleGraph V) (n m k : ℕ) : Prop :=
  ∀ F : Fin k → Finset V, (∀ i, G.IsNIndepSet n (F i)) →
    ∃ R : Finset V, IsNRainbowIndepSet G F m R

lemma hasRainbowIndepProp_def {V : Type*} (G : SimpleGraph V) (n m k : ℕ) :
    HasRainbowIndepProp G n m k =
      ∀ F : Fin k → Finset V, (∀ i, G.IsNIndepSet n (F i)) →
        ∃ R : Finset V, IsNRainbowIndepSet G F m R := by
  unfold HasRainbowIndepProp; rfl

@[simp]
lemma hasRainbowIndepProp_iff {V : Type*} {G : SimpleGraph V} {n m k : ℕ} :
    HasRainbowIndepProp G n m k ↔
      ∀ F : Fin k → Finset V, (∀ i, G.IsNIndepSet n (F i)) →
        ∃ R : Finset V, IsNRainbowIndepSet G F m R :=
  Iff.rfl

/-- The parameter $f_G(n, m)$: the minimal $k \in \mathbb{N}$ (or $\infty$ if none exists) such
that every $k$ independent $n$-sets in $G$ admit a partial rainbow independent $m$-set. -/
noncomputable def rainbowIndepNum {V : Type*} (G : SimpleGraph V) (n m : ℕ) : ℕ∞ :=
  ⨅ (k : ℕ) (_ : HasRainbowIndepProp G n m k), (k : ℕ∞)

lemma rainbowIndepNum_def {V : Type*} (G : SimpleGraph V) (n m : ℕ) :
    rainbowIndepNum G n m = ⨅ (k : ℕ) (_ : HasRainbowIndepProp G n m k), (k : ℕ∞) := by
  unfold rainbowIndepNum; rfl

/-- The class parameter $f_{\mathcal{C}}(n, m) = \sup \{ f_G(n, m) \mid G \in \mathcal{C} \}$. -/
noncomputable def rainbowIndepClassNum.{u} (C : Set (Σ V : Type u, SimpleGraph V))
    (n m : ℕ) : ℕ∞ :=
  ⨆ G ∈ C, rainbowIndepNum G.2 n m

lemma rainbowIndepClassNum_def.{u} (C : Set (Σ V : Type u, SimpleGraph V)) (n m : ℕ) :
    rainbowIndepClassNum C n m = ⨆ G ∈ C, rainbowIndepNum G.2 n m := by
  unfold rainbowIndepClassNum; rfl

@[simp]
lemma rainbowIndepClassNum_singleton.{u} (G : Σ V : Type u, SimpleGraph V) (n m : ℕ) :
    rainbowIndepClassNum ({G} : Set (Σ V : Type u, SimpleGraph V)) n m =
      rainbowIndepNum G.2 n m := by
  simp [rainbowIndepClassNum_def]

/-- Upper bound on $f_G(n, m)$ from a witness `HasRainbowIndepProp G n m k`. -/
lemma rainbowIndepNum_le_of_hasRainbowIndepProp {V : Type*} {G : SimpleGraph V} {n m k : ℕ}
    (hk : HasRainbowIndepProp G n m k) :
    rainbowIndepNum G n m ≤ (k : ℕ∞) := by
  rw [rainbowIndepNum_def]
  exact iInf₂_le k hk

/-- If $G$ contains at least one independent $n$-set, then $f_G(n, m) \ge m$. -/
theorem le_rainbowIndepNum_of_exists_isNIndepSet {V : Type*} {G : SimpleGraph V} {n m : ℕ}
    (hI : ∃ I : Finset V, G.IsNIndepSet n I) :
    (m : ℕ∞) ≤ rainbowIndepNum G n m := by
  obtain ⟨I, hI⟩ := hI
  rw [rainbowIndepNum_def]
  refine le_iInf₂ fun k hk => ?_
  obtain ⟨R, hR_indep, hR_rain⟩ := hk (fun _ => I) (fun _ => hI)
  have hcard : m ≤ k := by
    have h1 := card_le_of_isRainbowSet hR_rain
    rw [hR_indep.card_eq, Fintype.card_fin] at h1
    exact h1
  exact Nat.cast_le.mpr hcard

/-- Exact characterization of $f_G(n, m) = m$ when $G$ has an independent $n$-set and satisfies
`HasRainbowIndepProp G n m m`. -/
lemma rainbowIndepNum_eq_of_hasRainbowIndepProp {V : Type*} {G : SimpleGraph V} {n m : ℕ}
    (hI : ∃ I : Finset V, G.IsNIndepSet n I) (hm : HasRainbowIndepProp G n m m) :
    rainbowIndepNum G n m = (m : ℕ∞) :=
  le_antisymm (rainbowIndepNum_le_of_hasRainbowIndepProp hm)
    (le_rainbowIndepNum_of_exists_isNIndepSet hI)

/-- Conjecture 1 (Conjecture 2.9 of Aharoni, Briggs, Kim, and Kim): if $s < t / 2$, then
$f_{C_t}(s, s) = s$. -/
def AharoniCycleRainbowConjecture : Prop :=
  ∀ s t : ℕ, 2 * s < t → rainbowIndepNum (cycleGraph t) s s = (s : ℕ∞)

lemma aharoniCycleRainbowConjecture_def :
    AharoniCycleRainbowConjecture =
      ∀ s t : ℕ, 2 * s < t → rainbowIndepNum (cycleGraph t) s s = (s : ℕ∞) := by
  unfold AharoniCycleRainbowConjecture; rfl

@[simp]
lemma aharoniCycleRainbowConjecture_iff :
    AharoniCycleRainbowConjecture ↔
      ∀ s t : ℕ, 2 * s < t → rainbowIndepNum (cycleGraph t) s s = (s : ℕ∞) :=
  Iff.rfl

/-- An explicit independent $s$-set `{0, 2, ..., 2*(s-1)}` in `cycleGraph t` when `2 * s ≤ t`. -/
theorem exists_isNIndepSet_cycleGraph {s t : ℕ} (hst : 2 * s ≤ t) :
    ∃ I : Finset (Fin t), (cycleGraph t).IsNIndepSet s I := by
  let f : Fin s ↪ Fin t :=
    ⟨fun j => ⟨2 * j.val, by omega⟩, fun j₁ j₂ h => Fin.ext (by
      have := congrArg Fin.val h
      dsimp at this
      omega)⟩
  refine ⟨Finset.univ.map f, ?_, ?_⟩
  · intro u hu v hv huv hadj
    obtain ⟨j₁, _, rfl⟩ := Finset.mem_map.mp hu
    obtain ⟨j₂, _, rfl⟩ := Finset.mem_map.mp hv
    rw [cycleGraph_adj'] at hadj
    rcases hadj with h | h
    · rw [Fin.val_sub] at h
      have hmod : (t - 2 * j₂.val + 2 * j₁.val) % t = 1 := h
      by_cases hle : j₂.val ≤ j₁.val
      · have h1 : t - 2 * j₂.val + 2 * j₁.val = t + (2 * j₁.val - 2 * j₂.val) := by omega
        rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hmod
        omega
      · have h1 : t - 2 * j₂.val + 2 * j₁.val < t := by omega
        rw [Nat.mod_eq_of_lt h1] at hmod
        omega
    · rw [Fin.val_sub] at h
      have hmod : (t - 2 * j₁.val + 2 * j₂.val) % t = 1 := h
      by_cases hle : j₁.val ≤ j₂.val
      · have h1 : t - 2 * j₁.val + 2 * j₂.val = t + (2 * j₂.val - 2 * j₁.val) := by omega
        rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hmod
        omega
      · have h1 : t - 2 * j₁.val + 2 * j₂.val < t := by omega
        rw [Nat.mod_eq_of_lt h1] at hmod
        omega
  · simp

/-- Remark in Section 1 (`main.tex:113`): $f_{C_t}(s, s) \ge s$ whenever $2s \le t$ (in particular
for $s < t / 2$ or $t = 2s + 1$). -/
theorem le_rainbowIndepNum_cycleGraph {s t : ℕ} (hst : 2 * s ≤ t) :
    (s : ℕ∞) ≤ rainbowIndepNum (cycleGraph t) s s :=
  le_rainbowIndepNum_of_exists_isNIndepSet (exists_isNIndepSet_cycleGraph hst)

/-- The set of `s` successive vertices `{a, a + 1, ..., a + s - 1}` (modulo `2s + 1`) on
`cycleGraph (2 * s + 1)`. -/
def consecutiveArc (s : ℕ) (a : Fin (2 * s + 1)) : Finset (Fin (2 * s + 1)) :=
  Finset.univ.image (fun j : Fin s => a + ⟨j.val, by omega⟩)

lemma consecutiveArc_def (s : ℕ) (a : Fin (2 * s + 1)) :
    consecutiveArc s a = Finset.univ.image (fun j : Fin s => a + ⟨j.val, by omega⟩) := by
  unfold consecutiveArc; rfl

@[simp]
lemma mem_consecutiveArc {s : ℕ} {a v : Fin (2 * s + 1)} :
    v ∈ consecutiveArc s a ↔ ∃ j : Fin s, a + ⟨j.val, by omega⟩ = v := by
  simp [consecutiveArc]

/-- Cardinality of `consecutiveArc s a` is `s`. -/
@[simp]
lemma card_consecutiveArc (s : ℕ) (a : Fin (2 * s + 1)) :
    (consecutiveArc s a).card = s := by
  rw [consecutiveArc, Finset.card_image_of_injective]
  · simp
  · intro j₁ j₂ h
    have hval := congrArg Fin.val h
    simp only [Fin.val_add] at hval
    have hlt1 : j₁.val < s := j₁.isLt
    have hlt2 : j₂.val < s := j₂.isLt
    have ha : a.val < 2 * s + 1 := a.isLt
    apply Fin.ext
    by_cases h1 : a.val + j₁.val < 2 * s + 1 <;> by_cases h2 : a.val + j₂.val < 2 * s + 1
    · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hval
      omega
    · have h2' : (a.val + j₂.val) % (2 * s + 1) = a.val + j₂.val - (2 * s + 1) := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [Nat.mod_eq_of_lt h1, h2'] at hval
      omega
    · have h1' : (a.val + j₁.val) % (2 * s + 1) = a.val + j₁.val - (2 * s + 1) := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [h1', Nat.mod_eq_of_lt h2] at hval
      omega
    · have h1' : (a.val + j₁.val) % (2 * s + 1) = a.val + j₁.val - (2 * s + 1) := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      have h2' : (a.val + j₂.val) % (2 * s + 1) = a.val + j₂.val - (2 * s + 1) := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [h1', h2'] at hval
      omega

/-- A vertex subset of `cycleGraph (2 * s + 1)` consists of `s` successive vertices on the cycle
if it equals `consecutiveArc s a` for some starting vertex `a`. -/
def IsConsecutiveArc (s : ℕ) (V : Finset (Fin (2 * s + 1))) : Prop :=
  ∃ a : Fin (2 * s + 1), V = consecutiveArc s a

lemma isConsecutiveArc_def (s : ℕ) (V : Finset (Fin (2 * s + 1))) :
    IsConsecutiveArc s V = ∃ a : Fin (2 * s + 1), V = consecutiveArc s a := by
  unfold IsConsecutiveArc; rfl

@[simp]
lemma isConsecutiveArc_iff {s : ℕ} {V : Finset (Fin (2 * s + 1))} :
    IsConsecutiveArc s V ↔ ∃ a : Fin (2 * s + 1), V = consecutiveArc s a :=
  Iff.rfl

/-- Every consecutive `s`-arc has cardinality `s`. -/
lemma IsConsecutiveArc.card_eq {s : ℕ} {V : Finset (Fin (2 * s + 1))}
    (hV : IsConsecutiveArc s V) : V.card = s := by
  obtain ⟨a, rfl⟩ := hV
  exact card_consecutiveArc s a

end

end Papers.arxiv_2103_05202
