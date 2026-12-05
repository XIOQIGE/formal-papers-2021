module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Renan Maneli Mezabarba, "Pointless proofs of the Menger and Rothberger games",
arXiv:2102.12901 (2021-02-25), https://arxiv.org/abs/2102.12901.
Original paper copyright (c) 2021 Renan Maneli Mezabarba, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2102_12901.Defs

/-!
# Tail-Set Lemma for Strict Nice Lattice Trees (`arXiv:2102.12901`)

Formalizes the Section 1 Tail-Set Lemma from Renan Maneli Mezabarba, *Pointless proofs of the
Menger and Rothberger games* (`lattices.tex`), showing that every
level of a strictly monotone nice lattice tree in a lattice with `Order.HasEnoughInfPrimes` is a
tail set with respect to `Order.supCovers`, together with an unconditional positive witness in
`Set ℕ` and the `Fin 3` sharpness counterexample showing that strict monotonicity cannot be
relaxed to monotonicity.

## Main declarations

- `Papers.arxiv_2102_12901.isTailSet_niceTreeLevel`: every level
  `Papers.arxiv_2102_12901.niceTreeLevel A n` of a strict nice lattice tree
  `Papers.arxiv_2102_12901.IsStrictNiceLatticeTree` in a lattice with
  `Order.HasEnoughInfPrimes` is a `Papers.arxiv_2102_12901.IsTailSet`.
- `Papers.arxiv_2102_12901.exists_isStrictNiceLatticeTree_set_nat`: unconditional non-degenerate
  positive witness in `Set ℕ` with `p = ⊤`.
- `Papers.arxiv_2102_12901.exists_isNiceLatticeTree_not_isTailSet_niceTreeLevel`: `Fin 3`
  counterexample witnessing failure of the tail-set property when strict monotonicity is relaxed to
  `Papers.arxiv_2102_12901.IsNiceLatticeTree`.
-/

public section

namespace Papers.arxiv_2102_12901

open _root_.Order PaperLib PaperLib.Order

section TailSetLemma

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

private lemma lt_of_strictMono_mem_supCovers {P : Type*} [PartialOrder P] {p : P} {f : ℕ → P}
    (hmono : StrictMono f) (hlub : Set.range f ∈ supCovers p) (m : ℕ) : f m < p :=
  (hmono (Nat.lt_succ_self m)).trans_le (le_of_mem_supCovers hlub ⟨m + 1, rfl⟩)

private lemma finite_le_of_strictMono_not_le {P : Type*} [PartialOrder P] {p : P} {f : ℕ → P}
    (hmono : StrictMono f) (hlub : Set.range f ∈ supCovers p) {x : P} (hx : ¬ p ≤ x) :
    {m : ℕ | f m ≤ x}.Finite := by
  by_contra hinf
  rw [Set.not_finite] at hinf
  apply hx
  refine (mem_supCovers_iff.mp hlub).2 ?_
  rintro _ ⟨k, rfl⟩
  obtain ⟨m, hm, hkm⟩ := hinf.exists_gt k
  exact (hmono.monotone hkm.le).trans hm

private lemma finite_pairs_le_of_strictNiceTree {P : Type*} [Lattice P] {p : P}
    {A : List ℕ → ℕ → P} (hA : IsStrictNiceLatticeTree p A) (n : ℕ) {x : P} (hx : ¬ p ≤ x) :
    {q : {l : List ℕ // l.length = n} × ℕ | A q.1.1 q.2 ≤ x}.Finite := by
  induction n with
  | zero =>
    have hfin : {m : ℕ | A [] m ≤ x}.Finite :=
      finite_le_of_strictMono_not_le (hA.strictMono []) (hA.range_mem_supCovers []) hx
    refine (hfin.image fun m : ℕ ↦ ((⟨[], rfl⟩ : {l : List ℕ // l.length = 0}), m)).subset ?_
    rintro ⟨⟨l, hl⟩, m⟩ hm
    obtain rfl : l = [] := List.length_eq_zero_iff.mp hl
    exact ⟨m, hm, rfl⟩
  | succ n ih =>
    let S : Set ({l : List ℕ // l.length = n} × ℕ) :=
      {q : {l : List ℕ // l.length = n} × ℕ | A q.1.1 q.2 ≤ x}
    have hS : S.Finite := ih
    have hsub : {q : {l : List ℕ // l.length = n + 1} × ℕ | A q.1.1 q.2 ≤ x} ⊆
        ⋃ r ∈ S, (fun k : ℕ ↦ (⟨r.1.1 ++ [r.2], by simp [r.1.2]⟩, k)) ''
          {k : ℕ | A (r.1.1 ++ [r.2]) k ≤ x} := by
      rintro ⟨⟨l, hl⟩, j⟩ hlj
      have hne : l ≠ [] := List.ne_nil_of_length_eq_add_one hl
      have hslen : l.dropLast.length = n := by simp [hl]
      have hconcat : l.dropLast ++ [l.getLast hne] = l := List.dropLast_concat_getLast hne
      have hle_parent : A l.dropLast (l.getLast hne) ≤ x := by
        rw [← hA.zero_snoc l.dropLast (l.getLast hne), hconcat]
        exact ((hA.strictMono l).monotone (Nat.zero_le j)).trans hlj
      refine Set.mem_iUnion₂.mpr ⟨(⟨l.dropLast, hslen⟩, l.getLast hne), hle_parent, j, ?_, ?_⟩
      · change A (l.dropLast ++ [l.getLast hne]) j ≤ x
        rw [hconcat]
        exact hlj
      · ext <;> simp [hconcat]
    refine (hS.biUnion fun r _ ↦ ?_).subset hsub
    exact (finite_le_of_strictMono_not_le (hA.strictMono (r.1.1 ++ [r.2]))
      (hA.range_mem_supCovers (r.1.1 ++ [r.2])) hx).image _

private lemma finite_pairs_mem_of_strictNiceTree {P : Type*} [Lattice P] {p : P}
    {A : List ℕ → ℕ → P} (hA : IsStrictNiceLatticeTree p A) (n : ℕ) {K : Set P}
    (hKsub : K ⊆ niceTreeLevel A n) (hKfin : K.Finite) :
    {q : {l : List ℕ // l.length = n} × ℕ | A q.1.1 q.2 ∈ K}.Finite := by
  have hsub : {q : {l : List ℕ // l.length = n} × ℕ | A q.1.1 q.2 ∈ K} ⊆
      ⋃ y ∈ K, {q : {l : List ℕ // l.length = n} × ℕ | A q.1.1 q.2 ≤ y} := by
    intro q hq
    exact Set.mem_iUnion₂.mpr ⟨A q.1.1 q.2, hq, le_rfl⟩
  refine (hKfin.biUnion fun y hy ↦ ?_).subset hsub
  obtain ⟨s, _, m, rfl⟩ := mem_niceTreeLevel_iff.mp (hKsub hy)
  have hlt : A s m < p := lt_of_strictMono_mem_supCovers (hA.strictMono s)
    (hA.range_mem_supCovers s) m
  exact finite_pairs_le_of_strictNiceTree hA n hlt.not_ge

private lemma niceTreeLevel_infinite {P : Type*} [Lattice P] {p : P} {A : List ℕ → ℕ → P}
    (hA : IsStrictNiceLatticeTree p A) (n : ℕ) : (niceTreeLevel A n).Infinite := by
  have hsub : Set.range (A (List.replicate n 0)) ⊆ niceTreeLevel A n := by
    rintro _ ⟨m, rfl⟩
    exact mem_niceTreeLevel_iff.mpr ⟨List.replicate n 0, List.length_replicate, m, rfl⟩
  exact (Set.infinite_range_of_injective (hA.strictMono (List.replicate n 0)).injective).mono hsub

private lemma niceTreeLevel_zero_tailSet {P : Type*} [PartialOrder P] {p : P} {f : ℕ → P}
    (hmono : StrictMono f) (hlub : Set.range f ∈ supCovers p) : IsTailSet p (Set.range f) := by
  classical
  have hLUB : IsLUB (Set.range f) p := mem_supCovers_iff.mp hlub
  have hinf : ∀ B ⊆ Set.range f, (Set.range f \ B).Finite → ∃ b : P, IsGLB B b := by
    intro B hBA hcof
    have hpre_cof : (f ⁻¹' B)ᶜ.Finite := by
      refine (hcof.preimage hmono.injective.injOn).subset fun k hk ↦ ?_
      exact ⟨⟨k, rfl⟩, hk⟩
    have hpre_ne : (f ⁻¹' B).Nonempty := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty] at hemp
      rw [hemp, Set.compl_empty] at hpre_cof
      exact Set.infinite_univ hpre_cof
    let k₀ : ℕ := Nat.find hpre_ne
    have hk₀ : f k₀ ∈ B := Nat.find_spec hpre_ne
    refine ⟨f k₀, ⟨?_, fun z hz ↦ hz hk₀⟩⟩
    rintro x hxB
    obtain ⟨k, rfl⟩ := hBA hxB
    exact hmono.monotone (Nat.find_min' hpre_ne hxB)
  refine isTailSet_iff.mpr ⟨hLUB, hinf, ⟨?_, fun u hu ↦ ?_⟩⟩
  · rintro b ⟨B, hBA, hcof, hb⟩
    have hinf_rng : (Set.range f).Infinite := Set.infinite_range_of_injective hmono.injective
    obtain ⟨x, hx1, hx2⟩ := (hinf_rng.sdiff hcof).nonempty
    have hxB : x ∈ B := by_contra fun hnot ↦ hx2 ⟨hx1, hnot⟩
    exact (hb.1 hxB).trans (hLUB.1 (hBA hxB))
  · refine hLUB.2 ?_
    rintro _ ⟨k, rfl⟩
    refine hu ⟨f '' Set.Ici k, ?_, ?_,
      ⟨?_, fun z hz ↦ hz ⟨k, Set.mem_Ici.mpr le_rfl, rfl⟩⟩⟩
    · rintro _ ⟨m, _, rfl⟩
      exact ⟨m, rfl⟩
    · refine ((Set.finite_lt_nat k).image f).subset ?_
      rintro _ ⟨⟨m, rfl⟩, hmnot⟩
      refine ⟨m, ?_, rfl⟩
      by_contra hge
      exact hmnot ⟨m, Nat.le_of_not_gt hge, rfl⟩
    · rintro _ ⟨m, hm, rfl⟩
      exact hmono.monotone hm

private lemma isTailSet_niceTreeLevel_succ_exists_isGLB {P : Type*} [Lattice P] {p : P}
    {A : List ℕ → ℕ → P} (hA : IsStrictNiceLatticeTree p A) (n : ℕ)
    (ih : IsTailSet p (niceTreeLevel A n))
    {B : Set P} (hBA : B ⊆ niceTreeLevel A (n + 1)) (hcof : (niceTreeLevel A (n + 1) \ B).Finite) :
    ∃ b : P, IsGLB B b := by
  classical
  let D : Set P := niceTreeLevel A n ∩ B
  have hD_cof : (niceTreeLevel A n \ D).Finite := hcof.subset fun y hy ↦
    ⟨niceTreeLevel_subset_succ hA.zero_snoc n hy.1, fun hyB ↦ hy.2 ⟨hy.1, hyB⟩⟩
  obtain ⟨d, hd⟩ := ih.exists_isGLB Set.inter_subset_left hD_cof
  have hchild_mem : ∀ q : {l : List ℕ // l.length = n} × ℕ,
      ∃ k : ℕ, A (q.1.1 ++ [q.2]) k ∈ B := fun q ↦ by
    have hinf_rng : (Set.range (A (q.1.1 ++ [q.2]))).Infinite :=
      Set.infinite_range_of_injective (hA.strictMono (q.1.1 ++ [q.2])).injective
    have hsub_rng : Set.range (A (q.1.1 ++ [q.2])) ⊆ niceTreeLevel A (n + 1) := by
      rintro _ ⟨k, rfl⟩
      exact mem_niceTreeLevel_iff.mpr ⟨q.1.1 ++ [q.2], by simp [q.1.2], k, rfl⟩
    obtain ⟨y, ⟨k, rfl⟩, hy2⟩ := (hinf_rng.sdiff hcof).nonempty
    exact ⟨k, by_contra fun hkB ↦ hy2 ⟨hsub_rng ⟨k, rfl⟩, hkB⟩⟩
  let idx : {l : List ℕ // l.length = n} × ℕ → ℕ := fun q ↦ Nat.find (hchild_mem q)
  let K : Set P := niceTreeLevel A n \ B
  have hK_fin : K.Finite :=
    hcof.subset fun y hy ↦ ⟨niceTreeLevel_subset_succ hA.zero_snoc n hy.1, hy.2⟩
  have hBad_fin : {q : {l : List ℕ // l.length = n} × ℕ | A q.1.1 q.2 ∈ K}.Finite :=
    finite_pairs_mem_of_strictNiceTree hA n Set.sdiff_subset hK_fin
  let F : Finset ({l : List ℕ // l.length = n} × ℕ) := hBad_fin.toFinset
  let b : P :=
    if hF : F.Nonempty then d ⊓ F.inf' hF (fun q ↦ A (q.1.1 ++ [q.2]) (idx q)) else d
  refine ⟨b, ⟨?_, fun z hz ↦ ?_⟩⟩
  · intro y hyB
    obtain ⟨l, hl, k, rfl⟩ := mem_niceTreeLevel_iff.mp (hBA hyB)
    have hne : l ≠ [] := List.ne_nil_of_length_eq_add_one hl
    have hslen : l.dropLast.length = n := by simp [hl]
    let m : ℕ := l.getLast hne
    have hconcat : l.dropLast ++ [m] = l := List.dropLast_concat_getLast hne
    let q : {l : List ℕ // l.length = n} × ℕ := (⟨l.dropLast, hslen⟩, m)
    by_cases hq : q ∈ F
    · have hF : F.Nonempty := ⟨q, hq⟩
      have hidx_le : idx q ≤ k := by
        refine Nat.find_min' (hchild_mem q) ?_
        change A (l.dropLast ++ [m]) k ∈ B
        rwa [hconcat]
      have hle_b : b ≤ F.inf' hF (fun q ↦ A (q.1.1 ++ [q.2]) (idx q)) := by
        dsimp only [b]; simp only [hF, ↓reduceDIte]; exact inf_le_right
      have hle_inf : F.inf' hF (fun q ↦ A (q.1.1 ++ [q.2]) (idx q)) ≤
          A (q.1.1 ++ [q.2]) (idx q) := Finset.inf'_le _ hq
      have hle_y : A (q.1.1 ++ [q.2]) (idx q) ≤ A l k := by
        have heq : q.1.1 ++ [q.2] = l := hconcat
        rw [heq]; exact (hA.strictMono l).monotone hidx_le
      exact hle_b.trans (hle_inf.trans hle_y)
    · have hqK : A q.1.1 q.2 ∉ K := by simpa [F, Set.Finite.mem_toFinset] using hq
      have hmemN : A q.1.1 q.2 ∈ niceTreeLevel A n :=
        mem_niceTreeLevel_iff.mpr ⟨q.1.1, q.1.2, q.2, rfl⟩
      have hmemD : A q.1.1 q.2 ∈ D := ⟨hmemN, by_contra fun hnotB ↦ hqK ⟨hmemN, hnotB⟩⟩
      have hle_d : b ≤ d := by dsimp only [b]; split_ifs <;> simp [inf_le_left]
      have hle_y : A q.1.1 q.2 ≤ A l k := by
        rw [← hA.zero_snoc q.1.1 q.2, hconcat]
        exact (hA.strictMono l).monotone (Nat.zero_le k)
      exact hle_d.trans ((hd.1 hmemD).trans hle_y)
  · have hzd : z ≤ d := hd.2 fun y hyD ↦ hz hyD.2
    dsimp only [b]
    split_ifs with hF
    · exact le_inf hzd (Finset.le_inf' hF _ fun q _ ↦ hz (Nat.find_spec (hchild_mem q)))
    · exact hzd

private lemma isTailSet_niceTreeLevel_succ_isLUB {P : Type*} [Lattice P] [HasEnoughInfPrimes P]
    {p : P} {A : List ℕ → ℕ → P} (hA : IsStrictNiceLatticeTree p A) (n : ℕ)
    (ih : IsTailSet p (niceTreeLevel A n))
    (hLUB : IsLUB (niceTreeLevel A (n + 1)) p)
    (hexGLB : ∀ B ⊆ niceTreeLevel A (n + 1), (niceTreeLevel A (n + 1) \ B).Finite →
      ∃ b : P, IsGLB B b) :
    IsLUB {b : P | ∃ B ⊆ niceTreeLevel A (n + 1),
      (niceTreeLevel A (n + 1) \ B).Finite ∧ IsGLB B b} p := by
  classical
  refine ⟨?_, fun q hq ↦ ?_⟩
  · rintro b ⟨B, hBA, hcof, hb⟩
    obtain ⟨y, hy1, hy2⟩ := ((niceTreeLevel_infinite hA (n + 1)).sdiff hcof).nonempty
    have hyB : y ∈ B := by_contra fun hnot ↦ hy2 ⟨hy1, hnot⟩
    exact (hb.1 hyB).trans (hLUB.1 (hBA hyB))
  · by_contra hnot_le
    obtain ⟨q', hq'_prime, hqq', hpq'⟩ := HasEnoughInfPrimes.exists_infPrime_le_not_le hnot_le
    have hih_not : ¬ ∀ b ∈ {c : P | ∃ C ⊆ niceTreeLevel A n,
        (niceTreeLevel A n \ C).Finite ∧ IsGLB C c}, b ≤ q' :=
      fun hle ↦ hpq' ((isTailSet_iff.mp ih).2.2.2 hle)
    push Not at hih_not
    obtain ⟨c, ⟨C, _, hcofC, hc_glb⟩, hcq'⟩ := hih_not
    let K : Set P := niceTreeLevel A n \ C
    have hBad_fin : {r : {l : List ℕ // l.length = n} × ℕ | A r.1.1 r.2 ∈ K}.Finite :=
      finite_pairs_mem_of_strictNiceTree hA n Set.sdiff_subset hcofC
    have hex_not_le : ∀ r : {l : List ℕ // l.length = n} × ℕ,
        ∃ k : ℕ, ¬ A (r.1.1 ++ [r.2]) k ≤ q' := fun r ↦ by
      by_contra hall; push Not at hall; apply hpq'
      refine (mem_supCovers_iff.mp (hA.range_mem_supCovers (r.1.1 ++ [r.2]))).2 ?_
      rintro _ ⟨k, rfl⟩; exact hall k
    choose k_r hk_r using hex_not_le
    let F_Bad : Finset ({l : List ℕ // l.length = n} × ℕ) := hBad_fin.toFinset
    let E : Set P := {y ∈ niceTreeLevel A (n + 1) |
      ∃ (s : {l : List ℕ // l.length = n}) (m k : ℕ), A (s.1 ++ [m]) k = y ∧
        ((s, m) ∉ F_Bad ∨ k_r (s, m) ≤ k)}
    have hE_sub : E ⊆ niceTreeLevel A (n + 1) := fun _ hy ↦ hy.1
    have hE_cof : (niceTreeLevel A (n + 1) \ E).Finite := by
      refine (hBad_fin.biUnion fun r _ ↦
        (Set.finite_lt_nat (k_r r)).image fun k ↦ A (r.1.1 ++ [r.2]) k).subset ?_
      rintro y ⟨hyN, hyE⟩
      obtain ⟨l, hl, k, rfl⟩ := mem_niceTreeLevel_iff.mp hyN
      have hne : l ≠ [] := List.ne_nil_of_length_eq_add_one hl
      let s : {l : List ℕ // l.length = n} := ⟨l.dropLast, by simp [hl]⟩
      let m : ℕ := l.getLast hne
      have hconcat : s.1 ++ [m] = l := List.dropLast_concat_getLast hne
      have hnot_cond : ¬ ((s, m) ∉ F_Bad ∨ k_r (s, m) ≤ k) := fun hcond ↦
        hyE ⟨hyN, s, m, k, congrArg (fun u ↦ A u k) hconcat, hcond⟩
      rw [not_or, not_not, not_le] at hnot_cond
      refine Set.mem_iUnion₂.mpr ⟨(s, m), ?_, k, hnot_cond.2, congrArg (fun u ↦ A u k) hconcat⟩
      simpa [F_Bad, Set.Finite.mem_toFinset] using hnot_cond.1
    obtain ⟨b, hb⟩ := hexGLB E hE_sub hE_cof
    let e : P :=
      if hF : F_Bad.Nonempty then c ⊓ F_Bad.inf' hF (fun r ↦ A (r.1.1 ++ [r.2]) (k_r r)) else c
    have he_lb : e ∈ lowerBounds E := by
      rintro y ⟨_, s, m, k, rfl, hsm_or_hk⟩
      by_cases hrF : (s, m) ∈ F_Bad
      · have hk : k_r (s, m) ≤ k := hsm_or_hk.resolve_left (fun h ↦ h hrF)
        have hF : F_Bad.Nonempty := ⟨(s, m), hrF⟩
        have he_inf : e ≤ F_Bad.inf' hF (fun r ↦ A (r.1.1 ++ [r.2]) (k_r r)) := by
          dsimp only [e]; simp only [hF, ↓reduceDIte]; exact inf_le_right
        have hinf_le : F_Bad.inf' hF (fun r ↦ A (r.1.1 ++ [r.2]) (k_r r)) ≤
            A (s.1 ++ [m]) (k_r (s, m)) := Finset.inf'_le _ hrF
        exact he_inf.trans (hinf_le.trans ((hA.strictMono (s.1 ++ [m])).monotone hk))
      · have hnotK : A s.1 m ∉ K := by simpa [F_Bad, Set.Finite.mem_toFinset] using hrF
        have hmemN : A s.1 m ∈ niceTreeLevel A n :=
          mem_niceTreeLevel_iff.mpr ⟨s.1, s.2, m, rfl⟩
        have hmemC : A s.1 m ∈ C := by_contra fun hnotC ↦ hnotK ⟨hmemN, hnotC⟩
        have he_c : e ≤ c := by dsimp only [e]; split_ifs <;> simp [inf_le_left]
        have hc_y : c ≤ A (s.1 ++ [m]) k := (hc_glb.1 hmemC).trans (by
          rw [← hA.zero_snoc s.1 m]; exact (hA.strictMono (s.1 ++ [m])).monotone (Nat.zero_le k))
        exact he_c.trans hc_y
    have he_le_q' : e ≤ q' := (hb.2 he_lb).trans ((hq ⟨E, hE_sub, hE_cof, hb⟩).trans hqq')
    dsimp only [e] at he_le_q'
    split_ifs at he_le_q' with hF
    · rcases hq'_prime.inf_le.mp he_le_q' with hcq | hinfq
      · exact hcq' hcq
      · obtain ⟨r, _, hrq'⟩ := infPrime_finset_inf'_le hq'_prime hF hinfq
        exact hk_r r hrq'
    · exact hcq' he_le_q'

/-- Every level `Papers.arxiv_2102_12901.niceTreeLevel A n` of a strict nice lattice tree `A` in
a lattice with `Order.HasEnoughInfPrimes` is a tail set with respect to `p`. -/
theorem isTailSet_niceTreeLevel {P : Type*} [Lattice P] [HasEnoughInfPrimes P] {p : P}
    {A : List ℕ → ℕ → P} (hA : IsStrictNiceLatticeTree p A) (n : ℕ) :
    IsTailSet p (niceTreeLevel A n) := by
  induction n with
  | zero =>
    rw [niceTreeLevel_zero]
    exact niceTreeLevel_zero_tailSet (hA.strictMono []) (hA.range_mem_supCovers [])
  | succ n ih =>
    have hLUB : IsLUB (niceTreeLevel A (n + 1)) p := by
      refine ⟨fun y hy ↦ ?_, fun u hu ↦ ?_⟩
      · obtain ⟨s, _, m, rfl⟩ := mem_niceTreeLevel_iff.mp hy
        exact le_of_mem_supCovers (hA.range_mem_supCovers s) ⟨m, rfl⟩
      · refine (mem_supCovers_iff.mp (hA.range_mem_supCovers (List.replicate (n + 1) 0))).2 ?_
        rintro _ ⟨m, rfl⟩
        exact hu (mem_niceTreeLevel_iff.mpr
          ⟨List.replicate (n + 1) 0, List.length_replicate, m, rfl⟩)
    have hexGLB : ∀ B ⊆ niceTreeLevel A (n + 1), (niceTreeLevel A (n + 1) \ B).Finite →
        ∃ b : P, IsGLB B b := fun _ hBA hcof ↦
      isTailSet_niceTreeLevel_succ_exists_isGLB hA n ih hBA hcof
    exact isTailSet_iff.mpr ⟨hLUB, hexGLB, isTailSet_niceTreeLevel_succ_isLUB hA n ih hLUB hexGLB⟩

/-- Unconditional non-degenerate positive witness for
`Papers.arxiv_2102_12901.isTailSet_niceTreeLevel` in `Set ℕ` with `p = ⊤`, given by
`A s m = Set.Iic (s.sum + m)`. -/
theorem exists_isStrictNiceLatticeTree_set_nat :
    ∃ A : List ℕ → ℕ → Set ℕ,
      IsStrictNiceLatticeTree (⊤ : Set ℕ) A ∧
        ∀ n : ℕ, IsTailSet (⊤ : Set ℕ) (niceTreeLevel A n) := by
  let A : List ℕ → ℕ → Set ℕ := fun s m ↦ Set.Iic (s.sum + m)
  have hA : IsStrictNiceLatticeTree (⊤ : Set ℕ) A := by
    refine isStrictNiceLatticeTree_iff.mpr ⟨fun s a b hab ↦ ?_, fun s ↦ ?_, fun s m ↦ ?_⟩
    · have hlt : s.sum + a < s.sum + b := Nat.add_lt_add_left hab s.sum
      exact lt_iff_le_not_ge.mpr
        ⟨fun _ hx ↦ Set.mem_Iic.mpr ((Set.mem_Iic.mp hx).trans hlt.le),
          fun h ↦ absurd (Set.mem_Iic.mp (h (Set.mem_Iic.mpr le_rfl))) hlt.not_ge⟩
    · refine mem_supCovers_iff.mpr ⟨fun _ _ ↦ le_top, fun u hu x _ ↦ ?_⟩
      exact hu ⟨x, rfl⟩ (Nat.le_add_left x s.sum)
    · simp [A]
  exact ⟨A, hA, fun n ↦ isTailSet_niceTreeLevel hA n⟩

/-- Counterexample witnessing that relaxing strict monotonicity to monotonicity in
`Papers.arxiv_2102_12901.IsNiceLatticeTree` breaks
`Papers.arxiv_2102_12901.isTailSet_niceTreeLevel`: in `Fin 3` with `p = 1`, the constant nice
tree `A _ _ = 1` has `∅` cofinite in level `0`, yet `IsGLB ∅ 2` and `¬ (2 ≤ 1)`. -/
theorem exists_isNiceLatticeTree_not_isTailSet_niceTreeLevel :
    ∃ (P : Type) (_ : Lattice P) (_ : HasEnoughInfPrimes P) (p : P) (A : List ℕ → ℕ → P),
      IsNiceLatticeTree p A ∧ ¬ IsTailSet p (niceTreeLevel A 0) := by
  refine ⟨Fin 3, inferInstance, inferInstance, 1, fun _ _ ↦ 1, ?_, ?_⟩
  · refine isNiceLatticeTree_iff.mpr ⟨fun _ ↦ monotone_const, fun _ ↦ ?_, fun _ _ ↦ rfl⟩
    rw [Set.range_const]
    exact singleton_mem_supCovers 1
  · intro htail
    have hrng : niceTreeLevel (fun _ _ ↦ (1 : Fin 3)) 0 = {1} := by
      rw [niceTreeLevel_zero, Set.range_const]
    rw [hrng] at htail
    have hglb : IsGLB (∅ : Set (Fin 3)) 2 := isGLB_empty_iff.mpr fun x ↦ by
      fin_cases x <;> decide
    have hmem : (2 : Fin 3) ∈ {b : Fin 3 | ∃ B ⊆ ({1} : Set (Fin 3)),
        (({1} : Set (Fin 3)) \ B).Finite ∧ IsGLB B b} :=
      ⟨∅, Set.empty_subset _, by simp, hglb⟩
    have hle : (2 : Fin 3) ≤ 1 := (isTailSet_iff.mp htail).2.2.1 hmem
    change (2 : ℕ) ≤ 1 at hle
    omega

end TailSetLemma

end Papers.arxiv_2102_12901
