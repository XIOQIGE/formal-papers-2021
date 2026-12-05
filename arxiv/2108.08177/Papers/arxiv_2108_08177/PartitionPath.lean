module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qinghui Liu, Zhiyi Tang, "A note on
   circular wirelength for hypercubes", arXiv:2108.08177, https://arxiv.org/abs/2108.08177, DOI:
   https://doi.org/10.1007/s10473-023-0223-3. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2108_08177.CircularCut

/-!
# Derived Network, Partition Paths, and Bijection with Vertex Labelings

This module formalizes the derived network `derivedNetwork n`, the partition-path predicate
`IsPartitionPath`, the explicit bijection `partitionPathEquiv` between vertex labelings
`(Fin n → Bool) ≃ Fin (2 ^ n)` and partition paths, and the wirelength formula `\eqref{wl}` from
Section 2.2 of Qinghui Liu and Zhiyi Tang, *A note on circular wirelength for hypercubes*
(`arXiv:2108.08177v1`).

## Main declarations

* `Papers.arxiv_2108_08177.derivedVertices`, `Papers.arxiv_2108_08177.derivedDist`,
  `Papers.arxiv_2108_08177.derivedNetwork`, `Papers.arxiv_2108_08177.derivedCompl`:
  vertices of cardinality $2^{n-1}$ in $Q_n$, symmetric-difference metric $d_D$, derived network
  $D$, and complement involution.
* `Papers.arxiv_2108_08177.IsPartitionPath`,
  `Papers.arxiv_2108_08177.IsPartitionPath.derivedDist_eq`,
  `Papers.arxiv_2108_08177.nonempty_isPartitionPath`:
  partition paths from $U$ to $U^c$, exact geodesic-distance preservation along partition paths,
  and non-vacuity for `1 ≤ n`.
* `Papers.arxiv_2108_08177.equivToPartitionPath`,
  `Papers.arxiv_2108_08177.partitionPathToEquiv`,
  `Papers.arxiv_2108_08177.partitionPathToEquiv_sdiff`,
  `Papers.arxiv_2108_08177.partitionPathToEquiv_apply_of_mem_sdiff`,
  `Papers.arxiv_2108_08177.partitionPathEquiv`,
  `Papers.arxiv_2108_08177.wirelength_eq_sum_equivToPartitionPath`:
  1-to-1 correspondence with vertex bijections, consecutive difference-set evaluations
  `η_F(F_i \ F_{i+1}) = i` and `η_F(F_{i+1} \ F_i) = i + 2^{n-1}`, and `\eqref{wl}`.

## Source correspondence

* `cwl-2021.tex` (`arXiv:2108.08177v1`), Section 2.2
  (`\eqref{wl}`, lines 295--338): `derivedVertices`, `derivedDist`, `derivedNetwork`,
  `derivedCompl`, `IsPartitionPath`, `nonempty_isPartitionPath`, `equivToPartitionPath`,
  `partitionPathToEquiv`, `partitionPathToEquiv_sdiff`,
  `partitionPathToEquiv_apply_of_mem_sdiff`, `partitionPathEquiv`,
  `wirelength_eq_sum_equivToPartitionPath`.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2108_08177

open Finset SimpleGraph

private lemma two_pow_eq_two_mul {n : ℕ} (hn : 1 ≤ n) : 2 ^ n = 2 * 2 ^ (n - 1) := by
  rw [← Nat.sub_add_cancel hn, pow_succ']; simp

/-- Vertex type `V(D)` of the derived network: subsets of `Q_n` of cardinality `2 ^ (n - 1)`. -/
abbrev derivedVertices (n : ℕ) : Type :=
  {S : Finset (Fin n → Bool) // S.card = 2 ^ (n - 1)}

/-- Metric `d_D(U, W) = |U ∆ W|` on `derivedVertices n`. -/
def derivedDist {n : ℕ} (U W : derivedVertices n) : ℕ :=
  (symmDiff U.1 W.1).card

theorem derivedDist_def {n : ℕ} (U W : derivedVertices n) :
    derivedDist U W = (symmDiff U.1 W.1).card := by rfl

@[simp, grind =]
theorem derivedDist_self {n : ℕ} (U : derivedVertices n) : derivedDist U U = 0 := by
  simp [derivedDist_def]

@[simp]
theorem derivedDist_eq_zero_iff {n : ℕ} {U W : derivedVertices n} :
    derivedDist U W = 0 ↔ U = W := by
  rw [derivedDist_def, Finset.card_eq_zero]
  refine ⟨fun h ↦ Subtype.ext (by
    ext x; have := Finset.ext_iff.mp h x; simp [mem_symmDiff] at this; tauto),
    fun h ↦ h ▸ by simp⟩

theorem derivedDist_comm {n : ℕ} (U W : derivedVertices n) :
    derivedDist U W = derivedDist W U := by
  simp [derivedDist_def, symmDiff_comm]

theorem derivedDist_triangle {n : ℕ} (U V W : derivedVertices n) :
    derivedDist U W ≤ derivedDist U V + derivedDist V W := by
  rw [derivedDist_def, derivedDist_def, derivedDist_def]
  have hsub : symmDiff U.1 W.1 ⊆ symmDiff U.1 V.1 ∪ symmDiff V.1 W.1 := by
    intro x hx
    rw [mem_symmDiff] at hx
    rw [mem_union, mem_symmDiff, mem_symmDiff]
    by_cases hxV : x ∈ V.1 <;> tauto
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

theorem derivedDist_eq_two_mul_card_sdiff {n : ℕ} (U W : derivedVertices n) :
    derivedDist U W = 2 * (U.1 \ W.1).card := by
  have hU : (U.1 \ W.1).card + (U.1 ∩ W.1).card = 2 ^ (n - 1) := by
    rw [Finset.card_sdiff_add_card_inter, U.2]
  have hW : (W.1 \ U.1).card + (W.1 ∩ U.1).card = 2 ^ (n - 1) := by
    rw [Finset.card_sdiff_add_card_inter, W.2]
  have hsymm : (symmDiff U.1 W.1).card = (U.1 \ W.1).card + (W.1 \ U.1).card := by
    rw [symmDiff_def]
    exact Finset.card_union_of_disjoint disjoint_sdiff_sdiff
  rw [inter_comm W.1 U.1] at hW
  rw [derivedDist_def, hsymm]
  omega

/-- The derived network `D` on `derivedVertices n`, where `U` and `W` are adjacent iff
`derivedDist U W = 2`. -/
def derivedNetwork (n : ℕ) : SimpleGraph (derivedVertices n) where
  Adj U W := derivedDist U W = 2
  symm := ⟨fun U W h ↦ (derivedDist_comm U W).symm.trans h⟩
  loopless := ⟨fun U h ↦ by simp at h⟩

theorem derivedNetwork_def (n : ℕ) :
    derivedNetwork n =
      { Adj := fun U W ↦ derivedDist U W = 2
        symm := ⟨fun U W h ↦ (derivedDist_comm U W).symm.trans h⟩
        loopless := ⟨fun U h ↦ by simp at h⟩ } := by rfl

@[simp, grind =]
theorem derivedNetwork_adj {n : ℕ} {U W : derivedVertices n} :
    (derivedNetwork n).Adj U W ↔ derivedDist U W = 2 := by rfl

/-- Complement `Uᶜ` in `derivedVertices n` when `1 ≤ n`. -/
def derivedCompl {n : ℕ} (hn : 1 ≤ n) (U : derivedVertices n) : derivedVertices n :=
  ⟨U.1ᶜ, by
    rw [Finset.card_compl, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, U.2,
      two_pow_eq_two_mul hn]
    omega⟩

@[simp]
theorem derivedCompl_val {n : ℕ} (hn : 1 ≤ n) (U : derivedVertices n) :
    (derivedCompl hn U).1 = U.1ᶜ := by rfl

@[simp]
theorem derivedCompl_derivedCompl {n : ℕ} (hn : 1 ≤ n) (U : derivedVertices n) :
    derivedCompl hn (derivedCompl hn U) = U :=
  Subtype.ext (by simp)

theorem derivedDist_compl_compl {n : ℕ} (hn : 1 ≤ n) (U W : derivedVertices n) :
    derivedDist (derivedCompl hn U) (derivedCompl hn W) = derivedDist U W := by
  rw [derivedDist_def, derivedDist_def, derivedCompl_val, derivedCompl_val]
  congr 1; ext x; simp [mem_symmDiff]

theorem derivedDist_self_derivedCompl {n : ℕ} (hn : 1 ≤ n) (U : derivedVertices n) :
    derivedDist U (derivedCompl hn U) = 2 ^ n := by
  rw [derivedDist_eq_two_mul_card_sdiff, derivedCompl_val, sdiff_compl, inter_self, U.2,
    two_pow_eq_two_mul hn]

theorem derivedDist_derivedCompl {n : ℕ} (hn : 1 ≤ n) (U W : derivedVertices n) :
    derivedDist U (derivedCompl hn W) = 2 * (U.1 ∩ W.1).card := by
  rw [derivedDist_eq_two_mul_card_sdiff, derivedCompl_val, sdiff_compl]

theorem derivedDist_derivedCompl_compl {n : ℕ} (hn : 1 ≤ n) (U W : derivedVertices n) :
    derivedDist U (derivedCompl hn W) = 2 ^ n - derivedDist U W := by
  rw [derivedDist_derivedCompl hn, derivedDist_eq_two_mul_card_sdiff]
  have h := Finset.card_sdiff_add_card_inter U.1 W.1
  rw [U.2, two_pow_eq_two_mul hn] at *
  omega

/-- A partition path in `derivedNetwork n` is an injective path `F` of `2 ^ (n - 1)` edges
starting at `F 0` and ending at `derivedCompl hn (F 0)`. -/
def IsPartitionPath {n : ℕ} (hn : 1 ≤ n)
    (F : Fin (2 ^ (n - 1) + 1) → derivedVertices n) : Prop :=
  Function.Injective F ∧
    F (Fin.last (2 ^ (n - 1))) = derivedCompl hn (F 0) ∧
    ∀ i : Fin (2 ^ (n - 1)), (derivedNetwork n).Adj (F i.castSucc) (F i.succ)

theorem isPartitionPath_def {n : ℕ} (hn : 1 ≤ n)
    (F : Fin (2 ^ (n - 1) + 1) → derivedVertices n) :
    IsPartitionPath hn F =
      (Function.Injective F ∧
        F (Fin.last (2 ^ (n - 1))) = derivedCompl hn (F 0) ∧
        ∀ i : Fin (2 ^ (n - 1)), (derivedNetwork n).Adj (F i.castSucc) (F i.succ)) := by rfl

@[simp, grind =]
theorem isPartitionPath_iff {n : ℕ} (hn : 1 ≤ n)
    {F : Fin (2 ^ (n - 1) + 1) → derivedVertices n} :
    IsPartitionPath hn F ↔
      Function.Injective F ∧
        F (Fin.last (2 ^ (n - 1))) = derivedCompl hn (F 0) ∧
        ∀ i : Fin (2 ^ (n - 1)), (derivedNetwork n).Adj (F i.castSucc) (F i.succ) := by rfl

private lemma derivedDist_step_le {n : ℕ} (hn : 1 ≤ n)
    {F : Fin (2 ^ (n - 1) + 1) → derivedVertices n}
    (hstep : ∀ i : Fin (2 ^ (n - 1)), (derivedNetwork n).Adj (F i.castSucc) (F i.succ)) :
    ∀ d : ℕ, ∀ i : Fin (2 ^ (n - 1) + 1), (hi : i.val + d ≤ 2 ^ (n - 1)) →
      derivedDist (F i) (F ⟨i.val + d, by omega⟩) ≤ 2 * d
  | 0, i, _ => by simp
  | d + 1, i, hi => by
    have ih := derivedDist_step_le hn hstep d i (by omega)
    let m : Fin (2 ^ (n - 1)) := ⟨i.val + d, by omega⟩
    have hadj := (derivedNetwork_adj).mp (hstep m)
    have htri := derivedDist_triangle (F i) (F m.castSucc) (F m.succ)
    have hm1 : m.castSucc = ⟨i.val + d, by omega⟩ := rfl
    have hm2 : m.succ = ⟨i.val + (d + 1), by omega⟩ := by ext; simp [m]; omega
    rw [hm1] at htri
    rw [hm2] at htri hadj
    rw [hm1] at hadj
    omega

/-- Along any partition path `F`, `derivedDist (F i) (F j) = 2 * Nat.dist i.val j.val`. -/
theorem IsPartitionPath.derivedDist_eq {n : ℕ} {hn : 1 ≤ n}
    {F : Fin (2 ^ (n - 1) + 1) → derivedVertices n} (hF : IsPartitionPath hn F)
    (i j : Fin (2 ^ (n - 1) + 1)) :
    derivedDist (F i) (F j) = 2 * Nat.dist i.val j.val := by
  have hle : ∀ a b : Fin (2 ^ (n - 1) + 1), a ≤ b →
      derivedDist (F a) (F b) = 2 * (b.val - a.val) := by
    intro a b hab
    have ha_le : a.val ≤ 2 ^ (n - 1) := Nat.le_of_lt_succ a.isLt
    have hb_le : b.val ≤ 2 ^ (n - 1) := Nat.le_of_lt_succ b.isLt
    have h0a := derivedDist_step_le hn hF.2.2 a.val 0 (by rw [Fin.val_zero, zero_add]; exact ha_le)
    have hab_le := derivedDist_step_le hn hF.2.2 (b.val - a.val) a (by
      have := Fin.le_def.mp hab; omega)
    have hbl_le := derivedDist_step_le hn hF.2.2 (2 ^ (n - 1) - b.val) b (by omega)
    have ha0 : (⟨(0 : Fin (2 ^ (n - 1) + 1)).val + a.val, by
        rw [Fin.val_zero, zero_add]; exact a.isLt⟩ : Fin (2 ^ (n - 1) + 1)) = a := by
      ext; simp
    have hba : (⟨a.val + (b.val - a.val), by
        have := Fin.le_def.mp hab; omega⟩ : Fin (2 ^ (n - 1) + 1)) = b := by
      ext; dsimp; have := Fin.le_def.mp hab; omega
    have hlb : (⟨b.val + (2 ^ (n - 1) - b.val), by omega⟩ : Fin (2 ^ (n - 1) + 1)) =
        Fin.last (2 ^ (n - 1)) := by ext; dsimp; omega
    rw [ha0] at h0a; rw [hba] at hab_le; rw [hlb] at hbl_le
    have htot : derivedDist (F 0) (F (Fin.last (2 ^ (n - 1)))) = 2 * 2 ^ (n - 1) := by
      rw [hF.2.1, derivedDist_self_derivedCompl hn, two_pow_eq_two_mul hn]
    have htri1 := derivedDist_triangle (F 0) (F a) (F (Fin.last (2 ^ (n - 1))))
    have htri2 := derivedDist_triangle (F a) (F b) (F (Fin.last (2 ^ (n - 1))))
    omega
  rcases le_total i j with hij | hji
  · rw [hle i j hij, Nat.dist_eq_sub_of_le (Fin.le_def.mp hij)]
  · rw [derivedDist_comm, hle j i hji, Nat.dist_eq_sub_of_le_right (Fin.le_def.mp hji)]

private def circularArcExt (n : ℕ) (i : Fin (2 ^ (n - 1) + 1)) : Finset (Fin (2 ^ n)) :=
  let hle : 2 ^ (n - 1) ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) (Nat.sub_le n 1)
  Finset.univ.image fun d : Fin (2 ^ (n - 1)) ↦ Fin.ofNat (2 ^ n) i.val + Fin.castLE hle d

private lemma mem_circularArcExt_iff {n : ℕ} (hn : 1 ≤ n) {i : Fin (2 ^ (n - 1) + 1)}
    {x : Fin (2 ^ n)} :
    x ∈ circularArcExt n i ↔ i.val ≤ x.val ∧ x.val < i.val + 2 ^ (n - 1) := by
  have h2pow := two_pow_eq_two_mul hn
  have hi := i.isLt
  have h1half : 1 ≤ 2 ^ (n - 1) := Nat.one_le_two_pow
  rw [circularArcExt, mem_image]
  refine ⟨fun ⟨d, _, hd⟩ ↦ ?_, fun hx ↦ ?_⟩
  · have hd_lt := d.isLt
    have hval := congrArg Fin.val hd
    rw [Fin.val_add, Fin.val_ofNat, Fin.val_castLE,
      Nat.mod_eq_of_lt (show i.val < 2 ^ n from by omega),
      Nat.mod_eq_of_lt (show i.val + d.val < 2 ^ n from by omega)] at hval
    omega
  · refine ⟨⟨x.val - i.val, by omega⟩, mem_univ _, ?_⟩
    ext
    rw [Fin.val_add, Fin.val_ofNat, Fin.val_castLE,
      Nat.mod_eq_of_lt (show i.val < 2 ^ n from by omega)]
    dsimp only
    rw [Nat.mod_eq_of_lt (show i.val + (x.val - i.val) < 2 ^ n from by omega)]
    omega

private lemma circularArcExt_castSucc {n : ℕ} (i : Fin (2 ^ (n - 1))) :
    circularArcExt n i.castSucc = circularArc n i := by
  have hle : 2 ^ (n - 1) ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) (Nat.sub_le n 1)
  have hof : Fin.ofNat (2 ^ n) i.castSucc.val = Fin.castLE hle i := by
    ext; dsimp; exact Nat.mod_eq_of_lt (lt_of_lt_of_le i.isLt hle)
  rw [circularArcExt, circularArc_def]
  simp_rw [hof]

private lemma circularArcExt_last {n : ℕ} (hn : 1 ≤ n) :
    circularArcExt n (Fin.last (2 ^ (n - 1))) = (circularArc n 0)ᶜ := by
  have h2pow := two_pow_eq_two_mul hn
  ext x
  rw [mem_circularArcExt_iff hn, mem_compl, ← circularArcExt_castSucc 0, mem_circularArcExt_iff hn]
  have hx := x.isLt
  simp [Fin.val_last]
  omega

private lemma card_circularArcExt {n : ℕ} (hn : 1 ≤ n) (i : Fin (2 ^ (n - 1) + 1)) :
    (circularArcExt n i).card = 2 ^ (n - 1) := by
  rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
  · rw [circularArcExt_castSucc, card_circularArc]
  · rw [circularArcExt_last hn, Finset.card_compl, Fintype.card_fin, card_circularArc,
      two_pow_eq_two_mul hn]
    omega

private lemma circularArcExt_sdiff_succ {n : ℕ} (hn : 1 ≤ n) (i : Fin (2 ^ (n - 1))) :
    circularArcExt n i.castSucc \ circularArcExt n i.succ =
      {⟨i.val, lt_of_lt_of_le i.isLt (Nat.pow_le_pow_right (by decide) (Nat.sub_le n 1))⟩} ∧
    circularArcExt n i.succ \ circularArcExt n i.castSucc =
      {⟨i.val + 2 ^ (n - 1), by rw [two_pow_eq_two_mul hn]; have := i.isLt; omega⟩} := by
  constructor <;>
  · ext x; simp only [mem_sdiff, mem_circularArcExt_iff hn, mem_singleton, Fin.ext_iff,
      Fin.val_castSucc, Fin.val_succ]; omega

/-- Partition path associated to a vertex bijection `e : (Fin n → Bool) ≃ Fin (2 ^ n)`. -/
def equivToPartitionPath {n : ℕ} (hn : 1 ≤ n) (e : (Fin n → Bool) ≃ Fin (2 ^ n)) :
    Fin (2 ^ (n - 1) + 1) → derivedVertices n := fun i ↦
  ⟨Finset.univ.filter fun x ↦ e x ∈ circularArcExt n i, by
    rw [← Finset.card_map e.toEmbedding]
    have himg : (Finset.univ.filter fun x ↦ e x ∈ circularArcExt n i).map e.toEmbedding =
        circularArcExt n i := by
      ext y; simp [mem_filter]
    rw [himg, card_circularArcExt hn i]⟩

theorem equivToPartitionPath_apply_castSucc {n : ℕ} (hn : 1 ≤ n)
    (e : (Fin n → Bool) ≃ Fin (2 ^ n)) (i : Fin (2 ^ (n - 1))) :
    (equivToPartitionPath hn e i.castSucc).1 =
      Finset.univ.filter fun x ↦ e x ∈ circularArc n i := by
  simp [equivToPartitionPath, circularArcExt_castSucc]

/-- Every bijection `e : (Fin n → Bool) ≃ Fin (2 ^ n)` produces a valid partition path. -/
theorem isPartitionPath_equivToPartitionPath {n : ℕ} (hn : 1 ≤ n)
    (e : (Fin n → Bool) ≃ Fin (2 ^ n)) :
    IsPartitionPath hn (equivToPartitionPath hn e) := by
  have hstep : ∀ i : Fin (2 ^ (n - 1)),
      (derivedNetwork n).Adj (equivToPartitionPath hn e i.castSucc)
        (equivToPartitionPath hn e i.succ) := by
    intro i
    rw [derivedNetwork_adj, derivedDist_eq_two_mul_card_sdiff]
    have hsdiff : (equivToPartitionPath hn e i.castSucc).1 \
          (equivToPartitionPath hn e i.succ).1 =
        {e.symm ⟨i.val, lt_of_lt_of_le i.isLt
          (Nat.pow_le_pow_right (by decide) (Nat.sub_le n 1))⟩} := by
      ext x
      have hx : e x ∈ circularArcExt n i.castSucc \ circularArcExt n i.succ ↔
          e x = ⟨i.val, lt_of_lt_of_le i.isLt
            (Nat.pow_le_pow_right (by decide) (Nat.sub_le n 1))⟩ := by
        rw [(circularArcExt_sdiff_succ hn i).1, mem_singleton]
      simpa [equivToPartitionPath, Equiv.eq_symm_apply] using hx
    rw [hsdiff, Finset.card_singleton]
  have hlast : equivToPartitionPath hn e (Fin.last (2 ^ (n - 1))) =
      derivedCompl hn (equivToPartitionPath hn e 0) :=
    Subtype.ext (by
      ext x
      simp [equivToPartitionPath, circularArcExt_last hn, ← circularArcExt_castSucc 0])
  refine ⟨fun i j hij ↦ ?_, hlast, hstep⟩
  have hset : circularArcExt n i = circularArcExt n j := by
    ext y
    have hx := congrArg (fun S : derivedVertices n ↦ e.symm y ∈ S.1) hij
    simpa [equivToPartitionPath] using hx
  have hsum : ∀ x : Fin (2 ^ n), x ∈ circularArcExt n i ↔ x ∈ circularArcExt n j := fun x ↦ by
    rw [hset]
  rcases le_total i j with hij_le | hji_le
  · by_contra hne
    have hlt : i.val < j.val := lt_of_le_of_ne hij_le (Fin.val_ne_of_ne hne)
    have h2pow := two_pow_eq_two_mul hn
    have hi_le : i.val < 2 ^ n := lt_of_lt_of_le i.isLt (by omega)
    have hmem : (⟨i.val, hi_le⟩ : Fin (2 ^ n)) ∈ circularArcExt n i := by
      rw [mem_circularArcExt_iff hn]
      exact ⟨le_rfl, by dsimp; have : 1 ≤ 2 ^ (n - 1) := Nat.one_le_two_pow; omega⟩
    have hmem' := (hsum _).mp hmem
    rw [mem_circularArcExt_iff hn] at hmem'
    dsimp at hmem'
    omega
  · by_contra hne
    have hlt : j.val < i.val := lt_of_le_of_ne hji_le (Fin.val_ne_of_ne (Ne.symm hne))
    have h2pow := two_pow_eq_two_mul hn
    have hj_le : j.val < 2 ^ n := lt_of_lt_of_le j.isLt (by omega)
    have hmem : (⟨j.val, hj_le⟩ : Fin (2 ^ n)) ∈ circularArcExt n j := by
      rw [mem_circularArcExt_iff hn]
      exact ⟨le_rfl, by dsimp; have : 1 ≤ 2 ^ (n - 1) := Nat.one_le_two_pow; omega⟩
    have hmem' := (hsum _).mpr hmem
    rw [mem_circularArcExt_iff hn] at hmem'
    dsimp at hmem'
    omega

/-- Non-vacuity for `IsPartitionPath`: for every `1 ≤ n`, the subtype of partition paths in
`derivedNetwork n` is inhabited. -/
theorem nonempty_isPartitionPath {n : ℕ} (hn : 1 ≤ n) :
    Nonempty {F : Fin (2 ^ (n - 1) + 1) → derivedVertices n // IsPartitionPath hn F} :=
  let e : (Fin n → Bool) ≃ Fin (2 ^ n) := Fintype.equivFinOfCardEq (by simp)
  ⟨⟨equivToPartitionPath hn e, isPartitionPath_equivToPartitionPath hn e⟩⟩

private lemma partitionPath_step_sdiff {n : ℕ} {hn : 1 ≤ n}
    {F : Fin (2 ^ (n - 1) + 1) → derivedVertices n} (hF : IsPartitionPath hn F)
    (i : Fin (2 ^ (n - 1))) :
    ∃ (a b : Fin n → Bool),
      (F i.castSucc).1 \ (F i.succ).1 = {a} ∧
      (F i.succ).1 \ (F i.castSucc).1 = {b} ∧
      (∀ m : Fin (2 ^ (n - 1) + 1), a ∈ (F m).1 ↔ m.val ≤ i.val) ∧
      (∀ m : Fin (2 ^ (n - 1) + 1), b ∈ (F m).1 ↔ i.val < m.val) := by
  have hadj := (derivedNetwork_adj).mp (hF.2.2 i)
  have hc1 : ((F i.castSucc).1 \ (F i.succ).1).card = 1 := by
    have := derivedDist_eq_two_mul_card_sdiff (F i.castSucc) (F i.succ); omega
  have hc2 : ((F i.succ).1 \ (F i.castSucc).1).card = 1 := by
    have := derivedDist_eq_two_mul_card_sdiff (F i.succ) (F i.castSucc)
    rw [derivedDist_comm] at this; omega
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hc1
  obtain ⟨b, hb⟩ := Finset.card_eq_one.mp hc2
  have ha_mem : a ∈ (F i.castSucc).1 ∧ a ∉ (F i.succ).1 :=
    mem_sdiff.mp (ha ▸ mem_singleton_self a)
  have hb_mem : b ∈ (F i.succ).1 ∧ b ∉ (F i.castSucc).1 :=
    mem_sdiff.mp (hb ▸ mem_singleton_self b)
  have hC_eq : (F i.succ).1 = insert b ((F i.castSucc).1.erase a) := by
    ext x
    by_cases hxa : x = a
    · subst hxa; simp [ha_mem.2, show x ≠ b from fun h ↦ hb_mem.2 (h ▸ ha_mem.1)]
    · by_cases hxb : x = b
      · subst hxb; simp [hb_mem.1]
      · have h1 : x ∉ (F i.castSucc).1 \ (F i.succ).1 := by rw [ha, mem_singleton]; exact hxa
        have h2 : x ∉ (F i.succ).1 \ (F i.castSucc).1 := by rw [hb, mem_singleton]; exact hxb
        simp only [mem_sdiff, not_and, not_not] at h1 h2
        simp only [mem_insert, hxb, mem_erase, hxa, false_or, ne_eq, not_false_eq_true, true_and]
        exact ⟨fun h ↦ h2 h, fun h ↦ h1 h⟩
  have hsdiff_card : ∀ A : Finset (Fin n → Bool),
      (A \ (F i.succ).1).card + (if b ∈ A then 1 else 0) =
        (A \ (F i.castSucc).1).card + (if a ∈ A then 1 else 0) := by
    intro A
    have hA_erase : (A \ ((F i.castSucc).1.erase a)).card =
        (A \ (F i.castSucc).1).card + (if a ∈ A then 1 else 0) := by
      by_cases haA : a ∈ A
      · have heq : A \ ((F i.castSucc).1.erase a) = insert a (A \ (F i.castSucc).1) := by
          ext x; simp only [mem_sdiff, mem_insert, mem_erase]
          by_cases hxa : x = a <;> simp [hxa, haA, ha_mem.1]
        rw [heq, card_insert_of_notMem (fun h ↦ (mem_sdiff.mp h).2 ha_mem.1)]
        simp [haA]
      · have heq : A \ ((F i.castSucc).1.erase a) = A \ (F i.castSucc).1 := by
          ext x; simp only [mem_sdiff, mem_erase]
          by_cases hxa : x = a <;> simp [hxa, haA]
        rw [heq]; simp [haA]
    have hA_ins : A \ (F i.succ).1 = (A \ ((F i.castSucc).1.erase a)).erase b := by
      rw [hC_eq]; ext x; simp [mem_sdiff, mem_erase, mem_insert]; tauto
    rw [hA_ins]
    by_cases hbA : b ∈ A
    · have hb_in : b ∈ A \ ((F i.castSucc).1.erase a) := by
        simp [mem_sdiff, mem_erase, hbA, hb_mem.2]
      simp only [hbA, ↓reduceIte]
      rw [Finset.card_erase_add_one hb_in, hA_erase]
    · have hb_not : b ∉ A \ ((F i.castSucc).1.erase a) := fun h ↦ hbA (mem_sdiff.mp h).1
      rw [Finset.erase_eq_of_notMem hb_not, hA_erase]; simp [hbA]
  have hstep : ∀ m : Fin (2 ^ (n - 1) + 1),
      (a ∈ (F m).1 ∧ b ∉ (F m).1 ∧ m.val ≤ i.val) ∨
      (b ∈ (F m).1 ∧ a ∉ (F m).1 ∧ i.val < m.val) := by
    intro m
    have hc_step := hsdiff_card (F m).1
    have hd1 := hF.derivedDist_eq m i.castSucc
    have hd2 := hF.derivedDist_eq m i.succ
    rw [derivedDist_eq_two_mul_card_sdiff] at hd1 hd2
    rcases le_or_gt m.val i.val with hm_le | hm_gt
    · have hc_eq : ((F m).1 \ (F i.succ).1).card = ((F m).1 \ (F i.castSucc).1).card + 1 := by
        have : Nat.dist m.val i.succ.val = Nat.dist m.val i.castSucc.val + 1 := by
          simp [Nat.dist]; omega
        omega
      by_cases ha_m : a ∈ (F m).1 <;> by_cases hb_m : b ∈ (F m).1
      · simp [ha_m, hb_m] at hc_step; omega
      · exact Or.inl ⟨ha_m, hb_m, hm_le⟩
      · simp [ha_m, hb_m] at hc_step; omega
      · simp [ha_m, hb_m] at hc_step; omega
    · have hc_eq : ((F m).1 \ (F i.succ).1).card + 1 = ((F m).1 \ (F i.castSucc).1).card := by
        have : Nat.dist m.val i.succ.val + 1 = Nat.dist m.val i.castSucc.val := by
          simp [Nat.dist]; omega
        omega
      by_cases ha_m : a ∈ (F m).1 <;> by_cases hb_m : b ∈ (F m).1
      · simp [ha_m, hb_m] at hc_step; omega
      · simp [ha_m, hb_m] at hc_step; omega
      · exact Or.inr ⟨hb_m, ha_m, hm_gt⟩
      · simp [ha_m, hb_m] at hc_step; omega
  refine ⟨a, b, ha, hb, fun m ↦ ⟨fun hm ↦ ?_, fun hm ↦ ?_⟩, fun m ↦ ⟨fun hm ↦ ?_, fun hm ↦ ?_⟩⟩
  · rcases hstep m with ⟨_, _, hle⟩ | ⟨_, hnot, _⟩
    · exact hle
    · exact absurd hm hnot
  · rcases hstep m with ⟨hmem, _, _⟩ | ⟨_, _, hgt⟩
    · exact hmem
    · omega
  · rcases hstep m with ⟨_, hnot, _⟩ | ⟨_, _, hgt⟩
    · exact absurd hm hnot
    · exact hgt
  · rcases hstep m with ⟨_, _, hle⟩ | ⟨hmem, _, _⟩
    · omega
    · exact hmem

private noncomputable def stepOut {n : ℕ} {hn : 1 ≤ n}
    {F : Fin (2 ^ (n - 1) + 1) → derivedVertices n} (hF : IsPartitionPath hn F)
    (i : Fin (2 ^ (n - 1))) : Fin n → Bool :=
  Classical.choose (partitionPath_step_sdiff hF i)

private noncomputable def stepIn {n : ℕ} {hn : 1 ≤ n}
    {F : Fin (2 ^ (n - 1) + 1) → derivedVertices n} (hF : IsPartitionPath hn F)
    (i : Fin (2 ^ (n - 1))) : Fin n → Bool :=
  Classical.choose (Classical.choose_spec (partitionPath_step_sdiff hF i))

private lemma stepOut_stepIn_spec {n : ℕ} {hn : 1 ≤ n}
    {F : Fin (2 ^ (n - 1) + 1) → derivedVertices n} (hF : IsPartitionPath hn F)
    (i : Fin (2 ^ (n - 1))) :
    (F i.castSucc).1 \ (F i.succ).1 = {stepOut hF i} ∧
    (F i.succ).1 \ (F i.castSucc).1 = {stepIn hF i} ∧
    (∀ m : Fin (2 ^ (n - 1) + 1), stepOut hF i ∈ (F m).1 ↔ m.val ≤ i.val) ∧
    (∀ m : Fin (2 ^ (n - 1) + 1), stepIn hF i ∈ (F m).1 ↔ i.val < m.val) :=
  Classical.choose_spec (Classical.choose_spec (partitionPath_step_sdiff hF i))

private noncomputable def partitionPathVertexMap {n : ℕ} (hn : 1 ≤ n)
    {F : Fin (2 ^ (n - 1) + 1) → derivedVertices n} (hF : IsPartitionPath hn F)
    (j : Fin (2 ^ n)) : Fin n → Bool :=
  if hj : j.val < 2 ^ (n - 1) then stepOut hF ⟨j.val, hj⟩
  else stepIn hF ⟨j.val - 2 ^ (n - 1), by have := two_pow_eq_two_mul hn; omega⟩

private lemma partitionPathVertexMap_bijective {n : ℕ} (hn : 1 ≤ n)
    {F : Fin (2 ^ (n - 1) + 1) → derivedVertices n} (hF : IsPartitionPath hn F) :
    Function.Bijective (partitionPathVertexMap hn hF) := by
  refine (Fintype.bijective_iff_injective_and_card (partitionPathVertexMap hn hF)).mpr ⟨?_, ?_⟩
  · intro j₁ j₂ hEq
    dsimp only [partitionPathVertexMap] at hEq
    split_ifs at hEq with h1 h2 h2
    · by_contra hne
      have hne_val : j₁.val ≠ j₂.val := Fin.val_ne_of_ne hne
      rcases lt_or_gt_of_ne hne_val with hlt | hgt
      · let m : Fin (2 ^ (n - 1) + 1) := ⟨j₁.val + 1, by omega⟩
        have hm1 : stepOut hF ⟨j₁.val, h1⟩ ∉ (F m).1 := by
          rw [(stepOut_stepIn_spec hF _).2.2.1]; dsimp [m]; omega
        have hm2 : stepOut hF ⟨j₂.val, h2⟩ ∈ (F m).1 := by
          rw [(stepOut_stepIn_spec hF _).2.2.1]; dsimp [m]; omega
        exact hm1 (hEq ▸ hm2)
      · let m : Fin (2 ^ (n - 1) + 1) := ⟨j₂.val + 1, by omega⟩
        have hm1 : stepOut hF ⟨j₁.val, h1⟩ ∈ (F m).1 := by
          rw [(stepOut_stepIn_spec hF _).2.2.1]; dsimp [m]; omega
        have hm2 : stepOut hF ⟨j₂.val, h2⟩ ∉ (F m).1 := by
          rw [(stepOut_stepIn_spec hF _).2.2.1]; dsimp [m]; omega
        exact hm2 (hEq ▸ hm1)
    · have hm1 : stepOut hF ⟨j₁.val, h1⟩ ∈ (F 0).1 := by
        rw [(stepOut_stepIn_spec hF _).2.2.1]; exact Nat.zero_le _
      have hm2 : stepIn hF ⟨j₂.val - 2 ^ (n - 1), by
          have := two_pow_eq_two_mul hn; omega⟩ ∉ (F 0).1 := by
        rw [(stepOut_stepIn_spec hF _).2.2.2]; simp
      exact absurd (hEq ▸ hm1) hm2
    · have hm1 : stepIn hF ⟨j₁.val - 2 ^ (n - 1), by
          have := two_pow_eq_two_mul hn; omega⟩ ∉ (F 0).1 := by
        rw [(stepOut_stepIn_spec hF _).2.2.2]; simp
      have hm2 : stepOut hF ⟨j₂.val, h2⟩ ∈ (F 0).1 := by
        rw [(stepOut_stepIn_spec hF _).2.2.1]; exact Nat.zero_le _
      exact absurd (hEq.symm ▸ hm2) hm1
    · by_contra hne
      have hne_val : j₁.val ≠ j₂.val := Fin.val_ne_of_ne hne
      rcases lt_or_gt_of_ne hne_val with hlt | hgt
      · let m : Fin (2 ^ (n - 1) + 1) := ⟨j₁.val - 2 ^ (n - 1) + 1, by
          have := two_pow_eq_two_mul hn; omega⟩
        have hm1 : stepIn hF ⟨j₁.val - 2 ^ (n - 1), by
            have := two_pow_eq_two_mul hn; omega⟩ ∈ (F m).1 := by
          rw [(stepOut_stepIn_spec hF _).2.2.2]; dsimp [m]; omega
        have hm2 : stepIn hF ⟨j₂.val - 2 ^ (n - 1), by
            have := two_pow_eq_two_mul hn; omega⟩ ∉ (F m).1 := by
          rw [(stepOut_stepIn_spec hF _).2.2.2]; dsimp [m]; omega
        exact hm2 (hEq ▸ hm1)
      · let m : Fin (2 ^ (n - 1) + 1) := ⟨j₂.val - 2 ^ (n - 1) + 1, by
          have := two_pow_eq_two_mul hn; omega⟩
        have hm1 : stepIn hF ⟨j₁.val - 2 ^ (n - 1), by
            have := two_pow_eq_two_mul hn; omega⟩ ∉ (F m).1 := by
          rw [(stepOut_stepIn_spec hF _).2.2.2]; dsimp [m]; omega
        have hm2 : stepIn hF ⟨j₂.val - 2 ^ (n - 1), by
            have := two_pow_eq_two_mul hn; omega⟩ ∈ (F m).1 := by
          rw [(stepOut_stepIn_spec hF _).2.2.2]; dsimp [m]; omega
        exact hm1 (hEq ▸ hm2)
  · simp

/-- Vertex bijection `η_F : (Fin n → Bool) ≃ Fin (2 ^ n)` induced by a partition path `F`,
sending `F i \ F (i + 1)` to `i` and `F (i + 1) \ F i` to `i + 2 ^ (n - 1)`. -/
noncomputable def partitionPathToEquiv {n : ℕ} (hn : 1 ≤ n)
    {F : Fin (2 ^ (n - 1) + 1) → derivedVertices n} (hF : IsPartitionPath hn F) :
    (Fin n → Bool) ≃ Fin (2 ^ n) :=
  (Equiv.ofBijective (partitionPathVertexMap hn hF) (partitionPathVertexMap_bijective hn hF)).symm

/-- Exact single-element difference sets along a partition path `F`: for each `i`,
`F i \ F (i + 1) = {(partitionPathToEquiv hn hF).symm i}` and
`F (i + 1) \ F i = {(partitionPathToEquiv hn hF).symm (i + 2 ^ (n - 1))}`. -/
theorem partitionPathToEquiv_sdiff {n : ℕ} (hn : 1 ≤ n)
    {F : Fin (2 ^ (n - 1) + 1) → derivedVertices n} (hF : IsPartitionPath hn F)
    (i : Fin (2 ^ (n - 1))) :
    (F i.castSucc).1 \ (F i.succ).1 =
        {(partitionPathToEquiv hn hF).symm
          ⟨i.val, lt_of_lt_of_le i.isLt (Nat.pow_le_pow_right (by decide) (Nat.sub_le n 1))⟩} ∧
      (F i.succ).1 \ (F i.castSucc).1 =
        {(partitionPathToEquiv hn hF).symm
          ⟨i.val + 2 ^ (n - 1), by
            have h2 : 2 ^ n = 2 * 2 ^ (n - 1) := by
              rw [← Nat.sub_add_cancel hn, pow_succ']; simp
            have := i.isLt
            omega⟩} := by
  have hs := stepOut_stepIn_spec hF i
  have h1 : (partitionPathToEquiv hn hF).symm
      ⟨i.val, lt_of_lt_of_le i.isLt (Nat.pow_le_pow_right (by decide) (Nat.sub_le n 1))⟩ =
      stepOut hF i := by
    change partitionPathVertexMap hn hF _ = stepOut hF i
    dsimp only [partitionPathVertexMap]
    split_ifs with h
    · rfl
    · exact absurd i.isLt h
  have h2 : (partitionPathToEquiv hn hF).symm
      ⟨i.val + 2 ^ (n - 1), by
        have h2 : 2 ^ n = 2 * 2 ^ (n - 1) := by
          rw [← Nat.sub_add_cancel hn, pow_succ']; simp
        have := i.isLt
        omega⟩ =
      stepIn hF i := by
    change partitionPathVertexMap hn hF _ = stepIn hF i
    dsimp only [partitionPathVertexMap]
    split_ifs with h
    · omega
    · congr 1
      ext
      exact Nat.add_sub_cancel i.val (2 ^ (n - 1))
  exact ⟨h1 ▸ hs.1, h2 ▸ hs.2.1⟩

/-- Evaluation of `η_F = partitionPathToEquiv hn hF` on consecutive difference sets
(`cwl-2021.tex:318`): `η_F(F i \ F (i + 1)) = i` and
`η_F(F (i + 1) \ F i) = i + 2 ^ (n - 1)`. -/
theorem partitionPathToEquiv_apply_of_mem_sdiff {n : ℕ} (hn : 1 ≤ n)
    {F : Fin (2 ^ (n - 1) + 1) → derivedVertices n} (hF : IsPartitionPath hn F)
    (i : Fin (2 ^ (n - 1))) :
    (∀ x ∈ (F i.castSucc).1 \ (F i.succ).1,
        (partitionPathToEquiv hn hF x).val = i.val) ∧
      (∀ y ∈ (F i.succ).1 \ (F i.castSucc).1,
        (partitionPathToEquiv hn hF y).val = i.val + 2 ^ (n - 1)) := by
  have hs := partitionPathToEquiv_sdiff hn hF i
  refine ⟨fun x hx ↦ ?_, fun y hy ↦ ?_⟩
  · rw [hs.1, mem_singleton] at hx
    rw [hx, Equiv.apply_symm_apply]
  · rw [hs.2, mem_singleton] at hy
    rw [hy, Equiv.apply_symm_apply]

theorem partitionPathToEquiv_equivToPartitionPath {n : ℕ} (hn : 1 ≤ n)
    (e : (Fin n → Bool) ≃ Fin (2 ^ n)) :
    partitionPathToEquiv hn (isPartitionPath_equivToPartitionPath hn e) = e := by
  have hinj : (partitionPathToEquiv hn (isPartitionPath_equivToPartitionPath hn e)).symm =
      e.symm := by
    apply Equiv.ext; intro j
    change partitionPathVertexMap hn (isPartitionPath_equivToPartitionPath hn e) j = e.symm j
    dsimp only [partitionPathVertexMap]
    have h2pow := two_pow_eq_two_mul hn
    split_ifs with hj
    · have hs1 := (stepOut_stepIn_spec (isPartitionPath_equivToPartitionPath hn e)
          ⟨j.val, hj⟩).1
      have hs2 : (equivToPartitionPath hn e ⟨j.val, by omega⟩).1 \
            (equivToPartitionPath hn e ⟨j.val + 1, by omega⟩).1 = {e.symm j} := by
        ext x
        have hx : e x ∈ circularArcExt n ⟨j.val, by omega⟩ \
              circularArcExt n ⟨j.val + 1, by omega⟩ ↔ e x = j := by
          have := (circularArcExt_sdiff_succ hn ⟨j.val, hj⟩).1
          rw [show (⟨j.val, hj⟩ : Fin (2 ^ (n - 1))).castSucc = ⟨j.val, by omega⟩ from rfl,
            show (⟨j.val, hj⟩ : Fin (2 ^ (n - 1))).succ = ⟨j.val + 1, by omega⟩ from rfl] at this
          rw [this, mem_singleton, Fin.ext_iff]
        simpa [equivToPartitionPath, Equiv.eq_symm_apply] using hx
      have heq := hs1.symm.trans hs2
      exact (mem_singleton.mp (heq ▸ mem_singleton_self _))
    · let i : Fin (2 ^ (n - 1)) := ⟨j.val - 2 ^ (n - 1), by omega⟩
      have hs1 := (stepOut_stepIn_spec (isPartitionPath_equivToPartitionPath hn e) i).2.1
      have hs2 : (equivToPartitionPath hn e i.succ).1 \
            (equivToPartitionPath hn e i.castSucc).1 = {e.symm j} := by
        ext x
        have hx : e x ∈ circularArcExt n i.succ \ circularArcExt n i.castSucc ↔ e x = j := by
          rw [(circularArcExt_sdiff_succ hn i).2, mem_singleton, Fin.ext_iff]
          dsimp [i]; omega
        simpa [equivToPartitionPath, Equiv.eq_symm_apply] using hx
      have heq := hs1.symm.trans hs2
      exact (mem_singleton.mp (heq ▸ mem_singleton_self _))
  exact Equiv.symm_bijective.injective hinj

theorem equivToPartitionPath_partitionPathToEquiv {n : ℕ} (hn : 1 ≤ n)
    {F : Fin (2 ^ (n - 1) + 1) → derivedVertices n} (hF : IsPartitionPath hn F) :
    equivToPartitionPath hn (partitionPathToEquiv hn hF) = F := by
  funext m; apply Subtype.ext; ext x
  simp only [equivToPartitionPath, mem_filter, mem_univ, true_and]
  obtain ⟨j, rfl⟩ := (partitionPathVertexMap_bijective hn hF).surjective x
  have hej : partitionPathToEquiv hn hF (partitionPathVertexMap hn hF j) = j :=
    (Equiv.ofBijective (partitionPathVertexMap hn hF)
      (partitionPathVertexMap_bijective hn hF)).left_inv j
  rw [hej, mem_circularArcExt_iff hn]
  dsimp only [partitionPathVertexMap]
  have hm := m.isLt
  have hj := j.isLt
  have h2pow := two_pow_eq_two_mul hn
  split_ifs with hj_lt
  · rw [(stepOut_stepIn_spec hF ⟨j.val, hj_lt⟩).2.2.1]
    dsimp; omega
  · rw [(stepOut_stepIn_spec hF ⟨j.val - 2 ^ (n - 1), by omega⟩).2.2.2]
    dsimp; omega

/-- 1-to-1 bijection between vertex bijections `(Fin n → Bool) ≃ Fin (2 ^ n)` and partition
paths in `derivedNetwork n` for `1 ≤ n`. -/
noncomputable def partitionPathEquiv {n : ℕ} (hn : 1 ≤ n) :
    ((Fin n → Bool) ≃ Fin (2 ^ n)) ≃
      {F : Fin (2 ^ (n - 1) + 1) → derivedVertices n // IsPartitionPath hn F} where
  toFun e := ⟨equivToPartitionPath hn e, isPartitionPath_equivToPartitionPath hn e⟩
  invFun F := partitionPathToEquiv hn F.2
  left_inv := partitionPathToEquiv_equivToPartitionPath hn
  right_inv F := Subtype.ext (equivToPartitionPath_partitionPathToEquiv hn F.2)

/-- Equation `\eqref{wl}`: circular wirelength of `η` equals the sum of `hypercubeTheta n`
along the first `2 ^ (n - 1)` vertices of `equivToPartitionPath hn η.toEquiv`. -/
theorem wirelength_eq_sum_equivToPartitionPath {n : ℕ} (hn : 1 ≤ n)
    (η : GraphEmbedding (hypercubeGraph n) (cycleGraph (2 ^ n))) :
    wirelength η =
      ∑ i : Fin (2 ^ (n - 1)),
        hypercubeTheta n ((equivToPartitionPath hn η.toEquiv) i.castSucc).1 := by
  rw [wirelength_eq_sum_hypercubeTheta_arc hn η]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [equivToPartitionPath_apply_castSucc hn η.toEquiv i]

end Papers.arxiv_2108_08177
