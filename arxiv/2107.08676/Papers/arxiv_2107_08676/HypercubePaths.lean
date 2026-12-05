module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aniruddha Biswas, Palash Sarkar, "Influence
   of a Set of Variables on a Boolean Function", arXiv:2107.08676,
   https://arxiv.org/abs/2107.08676. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Walk.Counting
public import Papers.arxiv_2107_08676.Preliminaries

/-!
# Hypercube Graph, Cut-Path Geometry, and Geometric Autocorrelation

Combinatorial hypercube graph $H_\iota$ on $\iota \to \mathrm{ZMod}\,2$, shortest-walk and
shortest-path counting between vertices at Hamming distance $t$ ($t!$ geodesics), edge
boundaries $E(A, \overline{A})$, cut-path counts $n_\alpha(f)$, the geometric autocorrelation
identity (Proposition `\label{prop-ac-path}`), and the geometric Walsh–Fourier amplitude formula
(Remark `\label{rem-geom}`).

## Main declarations

- `Papers.arxiv_2107_08676.hypercubeGraph`, `Papers.arxiv_2107_08676.hypercubeGraph_def`,
  `Papers.arxiv_2107_08676.hypercubeGraph_adj`,
  `Papers.arxiv_2107_08676.hypercubeGraph_adj_iff_exists_singleOne`,
  `Papers.arxiv_2107_08676.instDecidableRelHypercubeGraphAdj`: hypercube graph carrier on
  $\iota \to \mathrm{ZMod}\,2$, unit-flip adjacency characterization, and decidable adjacency.
- `Papers.arxiv_2107_08676.hammingDist_le_walk_length`,
  `Papers.arxiv_2107_08676.isPath_of_walk_length_eq_hammingDist`,
  `Papers.arxiv_2107_08676.card_walk_length_eq_hammingNorm`,
  `Papers.arxiv_2107_08676.card_path_length_eq_hammingNorm`: Hamming lower bound on walk length,
  simplicity of geodesic walks, and exact $t!$ counting of shortest walks and paths.
- `Papers.arxiv_2107_08676.edgeBoundary`, `Papers.arxiv_2107_08676.edgeBoundary_def`,
  `Papers.arxiv_2107_08676.mem_edgeBoundary`, `Papers.arxiv_2107_08676.cutPathCount`,
  `Papers.arxiv_2107_08676.cutPathCount_def`,
  `Papers.arxiv_2107_08676.cutPathCount_eq_factorial_mul_card`,
  `Papers.arxiv_2107_08676.sum_cutPathCount_singleOne_eq_edgeBoundary_card`: edge boundary,
  cut-path count $n_\alpha(f)$, factorial factorization, and unit-direction boundary edge sum.
- `Papers.arxiv_2107_08676.zmodAutoCorr_eq_one_sub_cutPathCount_div`: geometric autocorrelation
  formula expressing $C_f(\alpha)$ via $n_\alpha(f)$.
- `Papers.arxiv_2107_08676.zmodWalshTransform_sq_eq_cutPathCount`: geometric Walsh–Fourier
  squared amplitude formula expressing $W_f(\beta)^2$ via $n_\alpha(f)$.
- `Papers.arxiv_2107_08676.cutPathCount_andTwoZMod_singleOne_zero`,
  `Papers.arxiv_2107_08676.cutPathCount_andTwoZMod_one`,
  `Papers.arxiv_2107_08676.card_edgeBoundary_zmodFunSupport_andTwoZMod`: concrete witnesses on
  $\mathrm{Fin}\,2 \to \mathrm{ZMod}\,2$.

## Source correspondence

- `output.tex`: Subsection `\label{subsec-path}`
  (hypercube $H_n$, edge boundary $e(A, \overline{A})$, $t!$ shortest paths, cut-path count
  $n_{\bm{\alpha}}$, Proposition `\label{prop-ac-path}`, and Remark `\label{rem-geom}`).

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2107_08676

open BooleanFunction
open scoped BigOperators Papers.arxiv_2107_08676

private lemma zmod2_eq_zero_or_one : ∀ a : ZMod 2, a = 0 ∨ a = 1
  | ⟨0, _⟩ => Or.inl rfl
  | ⟨1, _⟩ => Or.inr rfl

private lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;> decide

private lemma zmod2_vec_add_self {ι : Type*} (x : ι → ZMod 2) : x + x = 0 :=
  funext fun i ↦ zmod2_add_self (x i)

private lemma zmod2_add_add_cancel {ι : Type*} (x y : ι → ZMod 2) : x + (x + y) = y := by
  rw [← add_assoc, zmod2_vec_add_self, zero_add]

private lemma zmod2_neg_eq_self {ι : Type*} (x : ι → ZMod 2) : -x = x :=
  neg_eq_iff_add_eq_zero.mpr (zmod2_vec_add_self x)

private lemma hammingDist_eq_hammingNorm_add {ι : Type*} [Fintype ι] (u v : ι → ZMod 2) :
    hammingDist u v = hammingNorm (u + v) := by
  rw [hammingDist_eq_hammingNorm, zmod2_neg_eq_self]

private lemma singleOne_inj {ι : Type*} : Function.Injective (singleOne (ι := ι)) := by
  intro i j hij
  rw [singleOne_eq_chiVec_singleton, singleOne_eq_chiVec_singleton] at hij
  exact Finset.singleton_injective (chiVec_inj hij)

private lemma add_singleOne_inj {ι : Type*} (u : ι → ZMod 2) :
    Function.Injective (fun i : ι ↦ u + singleOne i) :=
  fun _ _ h ↦ singleOne_inj (add_left_cancel h)

/-! ### Hypercube Graph on `ι → ZMod 2` -/

section HypercubeGraph

/-- The hypercube graph on $\iota \to \mathrm{ZMod}\,2$, in which two vertices are adjacent iff
their Hamming distance equals $1$. -/
def hypercubeGraph (ι : Type*) [Fintype ι] : SimpleGraph (ι → ZMod 2) where
  Adj u v := hammingDist u v = 1
  symm := ⟨fun u v h ↦ by rwa [hammingDist_comm]⟩
  loopless := ⟨fun u h ↦ by simp at h⟩

lemma hypercubeGraph_def (ι : Type*) [Fintype ι] :
    hypercubeGraph ι =
      { Adj := fun u v ↦ hammingDist u v = 1
        symm := ⟨fun u v h ↦ by rwa [hammingDist_comm]⟩
        loopless := ⟨fun u h ↦ by simp at h⟩ } := rfl

@[simp, grind =]
lemma hypercubeGraph_adj {ι : Type*} [Fintype ι] {u v : ι → ZMod 2} :
    (hypercubeGraph ι).Adj u v ↔ hammingDist u v = 1 := Iff.rfl

/-- Decidable adjacency instance for `Papers.arxiv_2107_08676.hypercubeGraph ι`. -/
scoped instance instDecidableRelHypercubeGraphAdj {ι : Type*} [Fintype ι] :
    DecidableRel (hypercubeGraph ι).Adj :=
  fun u v ↦ decidable_of_iff (hammingDist u v = 1) hypercubeGraph_adj.symm

/-- Two vertices $u, v : \iota \to \mathrm{ZMod}\,2$ are adjacent in
`BooleanFunction.hypercubeGraph ι` iff $v = u + \mathbf{e}_i$ for some $i \in \iota$. -/
theorem hypercubeGraph_adj_iff_exists_singleOne {ι : Type*} [Fintype ι] {u v : ι → ZMod 2} :
    (hypercubeGraph ι).Adj u v ↔ ∃ i : ι, v = u + singleOne i := by
  classical
  rw [hypercubeGraph_adj, hammingDist_eq_hammingNorm_add, ← card_zmodVecSupport_eq_hammingNorm,
    Finset.card_eq_one]
  constructor
  · rintro ⟨i, hi⟩
    refine ⟨i, ?_⟩
    have huv : u + v = singleOne i := by
      rw [← chiVec_zmodVecSupport (u + v), hi, singleOne_eq_chiVec_singleton]
    calc v = u + (u + v) := (zmod2_add_add_cancel u v).symm
      _ = u + singleOne i := by rw [huv]
  · rintro ⟨i, rfl⟩
    refine ⟨i, ?_⟩
    rw [zmod2_add_add_cancel, singleOne_eq_chiVec_singleton, zmodVecSupport_chiVec]

end HypercubeGraph

/-! ### Shortest Walks and Paths in the Hypercube Graph -/

section ShortestPaths

variable {ι : Type*} [Fintype ι]

/-- Every walk in `BooleanFunction.hypercubeGraph ι` from $u$ to $v$ has length at least
$\mathrm{d}_H(u, v)$. -/
theorem hammingDist_le_walk_length {u v : ι → ZMod 2}
    (p : (hypercubeGraph ι).Walk u v) : hammingDist u v ≤ p.length := by
  induction p with
  | nil => simp
  | @cons u w v hadj p' ih =>
    have htri := hammingDist_triangle u w v
    have hadj1 : hammingDist u w = 1 := hypercubeGraph_adj.mp hadj
    rw [SimpleGraph.Walk.length_cons]
    omega

/-- Every walk in `BooleanFunction.hypercubeGraph ι` from $u$ to $v$ of length $\mathrm{d}_H(u, v)$
is a simple path. -/
theorem isPath_of_walk_length_eq_hammingDist {u v : ι → ZMod 2}
    {p : (hypercubeGraph ι).Walk u v} (hp : p.length = hammingDist u v) : p.IsPath := by
  induction p with
  | nil => exact SimpleGraph.Walk.IsPath.nil
  | @cons u w v hadj p' ih =>
    have htri := hammingDist_triangle u w v
    have hadj1 : hammingDist u w = 1 := hypercubeGraph_adj.mp hadj
    have hle := hammingDist_le_walk_length p'
    rw [SimpleGraph.Walk.length_cons] at hp
    have hp' : p'.length = hammingDist w v := by omega
    refine (SimpleGraph.Walk.cons_isPath_iff hadj p').mpr ⟨ih hp', fun hu ↦ ?_⟩
    obtain ⟨q, r, hqr⟩ := SimpleGraph.Walk.mem_support_iff_exists_append.mp hu
    have hlen : p'.length = q.length + r.length := by rw [hqr, SimpleGraph.Walk.length_append]
    have hq : hammingDist w u ≤ q.length := hammingDist_le_walk_length q
    have hr : hammingDist u v ≤ r.length := hammingDist_le_walk_length r
    rw [hammingDist_comm] at hq
    omega

private lemma zmodVecSupport_add_singleOne_mem [DecidableEq ι] {x : ι → ZMod 2} {i : ι}
    (hi : i ∈ zmodVecSupport x) :
    zmodVecSupport (x + singleOne i) = (zmodVecSupport x).erase i := by
  ext j
  simp only [mem_zmodVecSupport, Pi.add_apply, Finset.mem_erase]
  by_cases hj : j = i
  · subst hj
    rw [singleOne_apply_same, mem_zmodVecSupport.mp hi]
    simp [show (1 : ZMod 2) + 1 = 0 by decide, zero_ne_one]
  · simp [hj, singleOne_apply_ne]

private lemma zmodVecSupport_add_singleOne_notMem [DecidableEq ι] {x : ι → ZMod 2} {i : ι}
    (hi : i ∉ zmodVecSupport x) :
    zmodVecSupport (x + singleOne i) = insert i (zmodVecSupport x) := by
  ext j
  simp only [mem_zmodVecSupport, Pi.add_apply, Finset.mem_insert]
  by_cases hj : j = i
  · subst hj
    have hx0 : x j = 0 := (zmod2_eq_zero_or_one (x j)).resolve_right (mt mem_zmodVecSupport.mpr hi)
    simp [hx0, singleOne_apply_same]
  · simp [hj, singleOne_apply_ne]

private lemma hammingNorm_add_singleOne_of_mem {x : ι → ZMod 2} {i : ι}
    (hi : i ∈ zmodVecSupport x) :
    hammingNorm (x + singleOne i) + 1 = hammingNorm x := by
  classical
  rw [← card_zmodVecSupport_eq_hammingNorm, ← card_zmodVecSupport_eq_hammingNorm,
    zmodVecSupport_add_singleOne_mem hi, Finset.card_erase_add_one hi]

private lemma hammingNorm_add_singleOne_of_notMem {x : ι → ZMod 2} {i : ι}
    (hi : i ∉ zmodVecSupport x) :
    hammingNorm (x + singleOne i) = hammingNorm x + 1 := by
  classical
  rw [← card_zmodVecSupport_eq_hammingNorm, ← card_zmodVecSupport_eq_hammingNorm,
    zmodVecSupport_add_singleOne_notMem hi, Finset.card_insert_of_notMem hi]

private lemma card_walk_length_eq_of_hammingNorm_eq :
    ∀ (k : ℕ) (u v : ι → ZMod 2), hammingNorm (u + v) = k →
      Fintype.card {p : (hypercubeGraph ι).Walk u v // p.length = k} = Nat.factorial k
  | 0, u, v, h0 => by
    have huv : u = v := by
      rw [← hammingDist_eq_hammingNorm_add, hammingDist_eq_zero] at h0
      exact h0
    subst huv
    have huniq : Unique {p : (hypercubeGraph ι).Walk u u // p.length = 0} :=
      { default := ⟨SimpleGraph.Walk.nil, rfl⟩
        uniq := fun ⟨p, hp⟩ ↦ Subtype.ext (by
          cases p with
          | nil => rfl
          | cons _ _ => simp at hp) }
    rw [Fintype.card_unique, Nat.factorial_zero]
  | k + 1, u, v, hk => by
    classical
    let S := zmodVecSupport (u + v)
    have hScard : S.card = k + 1 := by
      rw [card_zmodVecSupport_eq_hammingNorm, hk]
    let f : (Σ i : S, {p' : (hypercubeGraph ι).Walk (u + singleOne i.1) v // p'.length = k}) →
        {p : (hypercubeGraph ι).Walk u v // p.length = k + 1} :=
      fun ⟨i, ⟨p', hp'⟩⟩ ↦
        ⟨SimpleGraph.Walk.cons (hypercubeGraph_adj_iff_exists_singleOne.mpr ⟨i.1, rfl⟩) p',
          by simp [hp']⟩
    have hf_inj : Function.Injective f := by
      rintro ⟨⟨i₁, hi₁⟩, ⟨p₁, hp₁⟩⟩ ⟨⟨i₂, hi₂⟩, ⟨p₂, hp₂⟩⟩ heq
      have hwalk : SimpleGraph.Walk.cons
          (hypercubeGraph_adj_iff_exists_singleOne.mpr ⟨i₁, rfl⟩) p₁ =
          SimpleGraph.Walk.cons
            (hypercubeGraph_adj_iff_exists_singleOne.mpr ⟨i₂, rfl⟩) p₂ :=
        congrArg Subtype.val heq
      have hmid : u + singleOne i₁ = u + singleOne i₂ := by
        simpa [SimpleGraph.Walk.getVert] using congrArg (fun q ↦ q.getVert 1) hwalk
      have hi : i₁ = i₂ := add_singleOne_inj u hmid
      subst hi
      cases hwalk
      rfl
    have hf_surj : Function.Surjective f := by
      rintro ⟨p, hp⟩
      cases p with
      | nil => simp at hp
      | @cons _ w _ hadj p' =>
        have hp' : p'.length = k := by simpa using hp
        obtain ⟨i, rfl⟩ := hypercubeGraph_adj_iff_exists_singleOne.mp hadj
        have hi : i ∈ S := by
          by_contra hnot
          have hle : hammingDist (u + singleOne i) v ≤ p'.length := hammingDist_le_walk_length p'
          rw [hammingDist_eq_hammingNorm_add, add_right_comm,
            hammingNorm_add_singleOne_of_notMem hnot, hk, hp'] at hle
          omega
        exact ⟨⟨⟨i, hi⟩, ⟨p', hp'⟩⟩, rfl⟩
    have heq := Fintype.card_congr (Equiv.ofBijective f ⟨hf_inj, hf_surj⟩)
    rw [← heq, Fintype.card_sigma]
    have hterm : ∀ i : S,
        Fintype.card {p' : (hypercubeGraph ι).Walk (u + singleOne i.1) v // p'.length = k} =
          Nat.factorial k := fun i ↦ by
      apply card_walk_length_eq_of_hammingNorm_eq k (u + singleOne i.1) v
      have hnorm := hammingNorm_add_singleOne_of_mem i.2
      rw [add_right_comm]
      omega
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_coe, hScard,
      smul_eq_mul, Nat.factorial_succ]

/-- Exact count of shortest walks in `BooleanFunction.hypercubeGraph ι` between $u$ and $v$:
there are $(\mathrm{wt}_H(u + v))!$ walks from $u$ to $v$ of length $\mathrm{wt}_H(u + v)$. -/
theorem card_walk_length_eq_hammingNorm (u v : ι → ZMod 2) :
    Fintype.card {p : (hypercubeGraph ι).Walk u v // p.length = hammingNorm (u + v)} =
      Nat.factorial (hammingNorm (u + v)) :=
  card_walk_length_eq_of_hammingNorm_eq (hammingNorm (u + v)) u v rfl

/-- Exact count of shortest simple paths in `BooleanFunction.hypercubeGraph ι` between $u$ and $v$:
there are $(\mathrm{wt}_H(u + v))!$ paths from $u$ to $v$ of length $\mathrm{wt}_H(u + v)$. -/
theorem card_path_length_eq_hammingNorm (u v : ι → ZMod 2) :
    Fintype.card {p : (hypercubeGraph ι).Path u v // p.1.length = hammingNorm (u + v)} =
      Nat.factorial (hammingNorm (u + v)) := by
  let e : {p : (hypercubeGraph ι).Walk u v // p.length = hammingNorm (u + v)} ≃
      {p : (hypercubeGraph ι).Path u v // p.1.length = hammingNorm (u + v)} :=
    { toFun := fun ⟨p, hp⟩ ↦
        ⟨⟨p, isPath_of_walk_length_eq_hammingDist
          (hp.trans (hammingDist_eq_hammingNorm_add u v).symm)⟩, hp⟩
      invFun := fun ⟨p, hp⟩ ↦ ⟨p.1, hp⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
  rw [← Fintype.card_congr e, card_walk_length_eq_hammingNorm]

end ShortestPaths

/-! ### Edge Boundary and Cut-Path Counts -/

section EdgeBoundaryAndCutPaths

variable {ι : Type*} [Fintype ι]

/-- Edge boundary $E(A, \overline{A})$ of a vertex subset $A \subseteq (\iota \to \mathrm{ZMod}\,2)$
in `BooleanFunction.hypercubeGraph ι`. -/
def edgeBoundary (A : Finset (ι → ZMod 2)) : Finset (Sym2 (ι → ZMod 2)) := by
  classical exact (hypercubeGraph ι).edgeFinset.filter fun e ↦ ∃ u ∈ A, ∃ v ∉ A, e = s(u, v)

lemma edgeBoundary_def (A : Finset (ι → ZMod 2)) :
    edgeBoundary A =
      by classical exact (hypercubeGraph ι).edgeFinset.filter fun e ↦
        ∃ u ∈ A, ∃ v ∉ A, e = s(u, v) := rfl

@[simp, grind =]
lemma mem_edgeBoundary {A : Finset (ι → ZMod 2)} {e : Sym2 (ι → ZMod 2)} :
    e ∈ edgeBoundary A ↔
      e ∈ (hypercubeGraph ι).edgeSet ∧ ∃ u ∈ A, ∃ v ∉ A, e = s(u, v) := by
  classical
  rw [edgeBoundary_def, Finset.mem_filter, SimpleGraph.mem_edgeFinset]

/-- Number $n_\alpha(f)$ of shortest paths in `BooleanFunction.hypercubeGraph ι` from
$\mathrm{supp}(f)$ to $\overline{\mathrm{supp}(f)}$ whose endpoints $(u, v)$ satisfy
$u + v = \alpha$. -/
def cutPathCount (f : (ι → ZMod 2) → ZMod 2) (α : ι → ZMod 2) : ℕ := by
  classical
  exact Fintype.card
    (Σ (u : ι → ZMod 2) (v : ι → ZMod 2),
      {p : (hypercubeGraph ι).Path u v //
        u ∈ zmodFunSupport f ∧ v ∉ zmodFunSupport f ∧ u + v = α ∧
          p.1.length = hammingNorm α})

lemma cutPathCount_def (f : (ι → ZMod 2) → ZMod 2) (α : ι → ZMod 2) :
    cutPathCount f α = by
      classical
      exact Fintype.card
        (Σ (u : ι → ZMod 2) (v : ι → ZMod 2),
          {p : (hypercubeGraph ι).Path u v //
            u ∈ zmodFunSupport f ∧ v ∉ zmodFunSupport f ∧ u + v = α ∧
              p.1.length = hammingNorm α}) := rfl

/-- Exact factorization $n_\alpha(f) = \mathrm{wt}_H(\alpha)! \cdot
|\{u \in (\iota \to \mathrm{ZMod}\,2) : f(u) = 1 \wedge f(u + \alpha) = 0\}|$. -/
theorem cutPathCount_eq_factorial_mul_card (f : (ι → ZMod 2) → ZMod 2) (α : ι → ZMod 2) :
    cutPathCount f α =
      Nat.factorial (hammingNorm α) *
        (Finset.univ.filter fun u : ι → ZMod 2 ↦ f u = 1 ∧ f (u + α) = 0).card := by
  classical
  rw [cutPathCount_def]
  let A := Finset.univ.filter fun u : ι → ZMod 2 ↦ f u = 1 ∧ f (u + α) = 0
  let g : (Σ u : A, {p : (hypercubeGraph ι).Path u.1 (u.1 + α) //
        p.1.length = hammingNorm (u.1 + (u.1 + α))}) →
      (Σ (u : ι → ZMod 2) (v : ι → ZMod 2),
        {p : (hypercubeGraph ι).Path u v //
          u ∈ zmodFunSupport f ∧ v ∉ zmodFunSupport f ∧ u + v = α ∧
            p.1.length = hammingNorm α}) :=
    fun ⟨⟨u, hu⟩, ⟨p, hp⟩⟩ ↦ by
      have huA := (Finset.mem_filter.mp hu).2
      refine ⟨u, u + α, ⟨p, mem_zmodFunSupport.mpr huA.1, ?_, zmod2_add_add_cancel u α, ?_⟩⟩
      · rw [mem_zmodFunSupport, huA.2]
        exact zero_ne_one
      · simpa [zmod2_add_add_cancel] using hp
  have hg_inj : Function.Injective g := by
    rintro ⟨⟨u₁, hu₁⟩, ⟨p₁, hp₁⟩⟩ ⟨⟨u₂, hu₂⟩, ⟨p₂, hp₂⟩⟩ heq
    have hu : u₁ = u₂ := by
      cases heq
      rfl
    subst hu
    cases heq
    rfl
  have hg_surj : Function.Surjective g := by
    rintro ⟨u, v, ⟨p, hu, hv, huv, hlen⟩⟩
    have hv_eq : v = u + α :=
      (zmod2_add_add_cancel u v).symm.trans (congrArg (u + ·) huv)
    subst hv_eq
    have hu1 : f u = 1 := mem_zmodFunSupport.mp hu
    have huα0 : f (u + α) = 0 :=
      (zmod2_eq_zero_or_one (f (u + α))).resolve_right (mt mem_zmodFunSupport.mpr hv)
    exact ⟨⟨⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu1, huα0⟩⟩,
      ⟨p, by simpa [zmod2_add_add_cancel] using hlen⟩⟩, rfl⟩
  rw [← Fintype.card_congr (Equiv.ofBijective g ⟨hg_inj, hg_surj⟩), Fintype.card_sigma]
  have hterm : ∀ u : A,
      Fintype.card {p : (hypercubeGraph ι).Path u.1 (u.1 + α) //
        p.1.length = hammingNorm (u.1 + (u.1 + α))} = Nat.factorial (hammingNorm α) := fun u ↦ by
    convert card_path_length_eq_hammingNorm u.1 (u.1 + α) using 1
    rw [zmod2_add_add_cancel]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul, mul_comm]
  congr 1

private lemma card_edgeBoundary_eq_sum (A : Finset (ι → ZMod 2)) :
    (edgeBoundary A).card =
      ∑ i : ι, (Finset.univ.filter fun u : ι → ZMod 2 ↦ u ∈ A ∧ u + singleOne i ∉ A).card := by
  classical
  let φ : (Σ i : ι, {u : ι → ZMod 2 // u ∈ A ∧ u + singleOne i ∉ A}) → edgeBoundary A :=
    fun ⟨i, ⟨u, hu, hu'⟩⟩ ↦
      ⟨s(u, u + singleOne i), mem_edgeBoundary.mpr
        ⟨hypercubeGraph_adj_iff_exists_singleOne.mpr ⟨i, rfl⟩, u, hu, u + singleOne i, hu', rfl⟩⟩
  have hφ_inj : Function.Injective φ := by
    rintro ⟨i₁, ⟨u₁, hu₁, hu₁'⟩⟩ ⟨i₂, ⟨u₂, hu₂, hu₂'⟩⟩ heq
    have hsym : s(u₁, u₁ + singleOne i₁) = s(u₂, u₂ + singleOne i₂) := congrArg Subtype.val heq
    rw [Sym2.eq_iff] at hsym
    rcases hsym with ⟨hu, huv⟩ | ⟨huv, _⟩
    · subst hu
      have hi : i₁ = i₂ := add_singleOne_inj u₁ huv
      subst hi
      rfl
    · exact absurd (huv ▸ hu₁) hu₂'
  have hφ_surj : Function.Surjective φ := by
    rintro ⟨e, he⟩
    obtain ⟨he_edge, u, hu, v, hv, rfl⟩ := mem_edgeBoundary.mp he
    have hadj : (hypercubeGraph ι).Adj u v := he_edge
    obtain ⟨i, rfl⟩ := hypercubeGraph_adj_iff_exists_singleOne.mp hadj
    exact ⟨⟨i, ⟨u, hu, hv⟩⟩, rfl⟩
  have hcard := Fintype.card_congr (Equiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩)
  rw [Fintype.card_coe, Fintype.card_sigma] at hcard
  rw [← hcard]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Fintype.card_subtype]

/-- Sum of unit-direction cut-path counts equals the edge-boundary size:
$\sum_{i \in \iota} n_{\mathbf{e}_i}(f) = |E(\mathrm{supp}(f), \overline{\mathrm{supp}(f)})|$. -/
theorem sum_cutPathCount_singleOne_eq_edgeBoundary_card (f : (ι → ZMod 2) → ZMod 2) :
    ∑ i : ι, cutPathCount f (singleOne i) = (edgeBoundary (zmodFunSupport f)).card := by
  rw [card_edgeBoundary_eq_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [cutPathCount_eq_factorial_mul_card, hammingNorm_singleOne, Nat.factorial_one, one_mul]
  congr 1
  ext u
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_zmodFunSupport]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · intro h0 h1
    rw [h0] at h1
    exact zero_ne_one h1
  · intro hne
    exact (zmod2_eq_zero_or_one (f (u + singleOne i))).resolve_right hne

end EdgeBoundaryAndCutPaths

/-! ### Geometric Autocorrelation and Walsh Transform Identities -/

section GeometricIdentities

variable {ι : Type*} [Fintype ι]

private lemma card_filter_ne_add_eq_two_mul (f : (ι → ZMod 2) → ZMod 2) (α : ι → ZMod 2) :
    (Finset.univ.filter fun u : ι → ZMod 2 ↦ f u ≠ f (u + α)).card =
      2 * (Finset.univ.filter fun u : ι → ZMod 2 ↦ f u = 1 ∧ f (u + α) = 0).card := by
  classical
  let A := Finset.univ.filter fun u : ι → ZMod 2 ↦ f u = 1 ∧ f (u + α) = 0
  let B := Finset.univ.filter fun u : ι → ZMod 2 ↦ f u = 0 ∧ f (u + α) = 1
  have hpart : (Finset.univ.filter fun u : ι → ZMod 2 ↦ f u ≠ f (u + α)) = A ∪ B := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, A, B]
    rcases zmod2_eq_zero_or_one (f u) with ha | ha <;>
      rcases zmod2_eq_zero_or_one (f (u + α)) with hb | hb <;>
      simp [ha, hb]
  have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun u huA huB ↦ by
    have h1 := (Finset.mem_filter.mp huA).2.1
    have h0 := (Finset.mem_filter.mp huB).2.1
    rw [h1] at h0
    exact one_ne_zero h0
  have hAB : B.card = A.card := by
    refine Finset.card_bij (fun u _ ↦ u + α) ?_ ?_ ?_
    · intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, A, B] at hu ⊢
      rw [add_assoc, zmod2_vec_add_self, add_zero]
      exact ⟨hu.2, hu.1⟩
    · intro u₁ _ u₂ _ h
      exact add_right_cancel h
    · intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, A, B] at hu ⊢
      refine ⟨u + α, ⟨hu.2, ?_⟩, ?_⟩
      · rw [add_assoc, zmod2_vec_add_self, add_zero]
        exact hu.1
      · rw [add_assoc, zmod2_vec_add_self, add_zero]
  rw [hpart, Finset.card_union_of_disjoint hdisj, hAB, two_mul]

/-- Geometric expression for discrete autocorrelation in terms of shortest cut-path counts:
$C_f(\alpha) = 1 - \frac{n_\alpha(f)}{\mathrm{wt}_H(\alpha)!\,2^{|\iota| - 2}}$ for every finite
index type $\iota$. -/
theorem zmodAutoCorr_eq_one_sub_cutPathCount_div (f : (ι → ZMod 2) → ZMod 2)
    (α : ι → ZMod 2) :
    zmodAutoCorr f α =
      1 - (cutPathCount f α : ℝ) /
        ((Nat.factorial (hammingNorm α) : ℝ) * (2 : ℝ) ^ ((Fintype.card ι : ℤ) - 2)) := by
  rw [zmodAutoCorr_eq_one_sub_two_mul_prob, card_filter_ne_add_eq_two_mul,
    cutPathCount_eq_factorial_mul_card]
  push_cast
  have hfac : (Nat.factorial (hammingNorm α) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h2n : (2 : ℝ) ^ Fintype.card ι ≠ 0 := by positivity
  have hzpow : (2 : ℝ) ^ ((Fintype.card ι : ℤ) - 2) = (2 : ℝ) ^ Fintype.card ι / (4 : ℝ) := by
    rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast]
    norm_num
  rw [hzpow]
  field_simp [hfac, h2n]
  ring

private lemma sum_zmod2Sign_dotProduct (β : ι → ZMod 2) :
    ∑ α : ι → ZMod 2, zmod2Sign (dotProduct α β) =
      if β = 0 then (2 : ℝ) ^ Fintype.card ι else 0 := by
  by_cases hβ : β = 0
  · subst hβ
    simp only [↓reduceIte, dotProduct_zero, zmod2Sign_zero, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_one]
    classical
    rw [Subsingleton.elim instFintypeZModCube Pi.instFintype, Fintype.card_fun, ZMod.card]
    norm_cast
  · simp only [hβ, ↓reduceIte]
    have hex : ∃ i : ι, β i = 1 := by
      by_contra! h0
      apply hβ
      ext i
      exact (zmod2_eq_zero_or_one (β i)).resolve_right (h0 i)
    obtain ⟨i, hi⟩ := hex
    have hneg : (∑ α : ι → ZMod 2, zmod2Sign (dotProduct α β)) =
        - ∑ α : ι → ZMod 2, zmod2Sign (dotProduct α β) := by
      conv_lhs => rw [← Equiv.sum_comp (Equiv.addRight (singleOne i))]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      change zmod2Sign (dotProduct (α + singleOne i) β) = -zmod2Sign (dotProduct α β)
      simp only [add_dotProduct, singleOne_dotProduct, hi, zmod2Sign_add, zmod2Sign_one,
        mul_neg_one]
    linarith

/-- Geometric expression for the squared Walsh transform in terms of shortest cut-path counts:
$W_f(\beta)^2 = \delta_{\beta, 0} - 2^{-(2|\iota| - 2)} \sum_{\alpha}
(-1)^{\alpha \cdot \beta} \frac{n_\alpha(f)}{\mathrm{wt}_H(\alpha)!}$. -/
theorem zmodWalshTransform_sq_eq_cutPathCount (f : (ι → ZMod 2) → ZMod 2)
    (β : ι → ZMod 2) :
    zmodWalshTransform f β ^ 2 =
      (if β = 0 then (1 : ℝ) else 0) -
        ((2 : ℝ) ^ (2 * (Fintype.card ι : ℤ) - 2))⁻¹ *
          ∑ α : ι → ZMod 2,
            zmod2Sign (dotProduct α β) *
              ((cutPathCount f α : ℝ) / (Nat.factorial (hammingNorm α) : ℝ)) := by
  rw [wienerKhintchine_zmodWalshTransform, zmodFourier_apply]
  simp_rw [zmodAutoCorr_eq_one_sub_cutPathCount_div, sub_mul, one_mul, Finset.sum_sub_distrib,
    mul_sub]
  have hfirst :
      ((2 : ℝ) ^ Fintype.card ι)⁻¹ * ∑ α : ι → ZMod 2, zmod2Sign (dotProduct α β) =
        if β = 0 then (1 : ℝ) else 0 := by
    rw [sum_zmod2Sign_dotProduct]
    split_ifs
    · exact inv_mul_cancel₀ (by positivity)
    · simp
  have hzpow_mul :
      ((2 : ℝ) ^ Fintype.card ι)⁻¹ * ((2 : ℝ) ^ ((Fintype.card ι : ℤ) - 2))⁻¹ =
        ((2 : ℝ) ^ (2 * (Fintype.card ι : ℤ) - 2))⁻¹ := by
    have h2 : (2 : ℝ) ≠ 0 := by norm_num
    rw [← zpow_natCast (2 : ℝ) (Fintype.card ι), ← zpow_neg, ← zpow_neg, ← zpow_add₀ h2,
      ← zpow_neg]
    exact congrArg ((2 : ℝ) ^ ·) (by ring)
  have hsecond :
      ((2 : ℝ) ^ Fintype.card ι)⁻¹ *
          ∑ α : ι → ZMod 2,
            (cutPathCount f α : ℝ) /
              ((Nat.factorial (hammingNorm α) : ℝ) * (2 : ℝ) ^ ((Fintype.card ι : ℤ) - 2)) *
              zmod2Sign (dotProduct α β) =
        ((2 : ℝ) ^ (2 * (Fintype.card ι : ℤ) - 2))⁻¹ *
          ∑ α : ι → ZMod 2,
            zmod2Sign (dotProduct α β) *
              ((cutPathCount f α : ℝ) / (Nat.factorial (hammingNorm α) : ℝ)) := by
    rw [← hzpow_mul, mul_assoc, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    simp_rw [div_eq_mul_inv, mul_inv]
    ring
  rw [hfirst, hsecond]

end GeometricIdentities

/-! ### Concrete Witnesses on `Fin 2 → ZMod 2` -/

section Witnesses

private lemma card_filter_andTwoZMod_eq_one (α : Fin 2 → ZMod 2) (hα : α ≠ 0) :
    ((@Finset.univ (Fin 2 → ZMod 2) instFintypeZModCube).filter fun u : Fin 2 → ZMod 2 ↦
      andTwoZMod u = 1 ∧ andTwoZMod (u + α) = 0).card = 1 := by
  have hfilt :
      (@Finset.univ (Fin 2 → ZMod 2) instFintypeZModCube).filter
        (fun u : Fin 2 → ZMod 2 ↦ andTwoZMod u = 1 ∧ andTwoZMod (u + α) = 0) = {1} := by
    refine Finset.ext fun u ↦ ?_
    rw [Finset.mem_filter, Finset.mem_singleton]
    simp only [Finset.mem_univ, true_and, andTwoZMod_def, Pi.add_apply]
    constructor
    · rintro ⟨hu, _⟩
      ext i
      rcases zmod2_eq_zero_or_one (u 0) with h0 | h0 <;>
        rcases zmod2_eq_zero_or_one (u 1) with h1 | h1
      · simp [h0] at hu
      · simp [h0] at hu
      · simp [h1] at hu
      · fin_cases i <;> [exact h0; exact h1]
    · rintro rfl
      refine ⟨by decide, ?_⟩
      have h01 : α 0 = 1 ∨ α 1 = 1 := by
        by_contra! h
        apply hα
        ext i
        fin_cases i
        · exact (zmod2_eq_zero_or_one (α 0)).resolve_right h.1
        · exact (zmod2_eq_zero_or_one (α 1)).resolve_right h.2
      rcases h01 with h0 | h1
      · simp [h0, show (1 : ZMod 2) + 1 = 0 by decide]
      · simp [h1, show (1 : ZMod 2) + 1 = 0 by decide]
  rw [hfilt, Finset.card_singleton]

private lemma cutPathCount_andTwoZMod_singleOne (i : Fin 2) :
    cutPathCount andTwoZMod (singleOne i) = 1 := by
  have hne : singleOne i ≠ 0 := by
    intro h0
    have := congrFun h0 i
    rw [singleOne_apply_same] at this
    exact one_ne_zero this
  rw [cutPathCount_eq_factorial_mul_card, hammingNorm_singleOne, Nat.factorial_one, one_mul]
  convert card_filter_andTwoZMod_eq_one _ hne

/-- Concrete cut-path witness on $\mathrm{Fin}\,2 \to \mathrm{ZMod}\,2$:
$n_{\mathbf{e}_0}(\mathrm{andTwoZMod}) = 1$. -/
theorem cutPathCount_andTwoZMod_singleOne_zero :
    cutPathCount andTwoZMod (singleOne 0) = 1 :=
  cutPathCount_andTwoZMod_singleOne 0

/-- Concrete antipodal cut-path witness on $\mathrm{Fin}\,2 \to \mathrm{ZMod}\,2$:
$n_{\mathbf{1}}(\mathrm{andTwoZMod}) = 2$. -/
theorem cutPathCount_andTwoZMod_one :
    cutPathCount andTwoZMod (1 : Fin 2 → ZMod 2) = 2 := by
  have hne : (1 : Fin 2 → ZMod 2) ≠ 0 := by
    intro h0
    exact one_ne_zero (congrFun h0 0)
  have hnorm : hammingNorm (1 : Fin 2 → ZMod 2) = 2 := by
    rw [← chiVec_univ, hammingNorm_chiVec, Finset.card_univ, Fintype.card_fin]
  rw [cutPathCount_eq_factorial_mul_card, hnorm]
  convert congrArg (Nat.factorial 2 * ·) (card_filter_andTwoZMod_eq_one _ hne) using 1
  · simp [Nat.factorial_two]

/-- Concrete edge-boundary witness on $\mathrm{Fin}\,2 \to \mathrm{ZMod}\,2$:
$|E(\mathrm{supp}(\mathrm{andTwoZMod}), \overline{\mathrm{supp}(\mathrm{andTwoZMod})})| = 2$. -/
theorem card_edgeBoundary_zmodFunSupport_andTwoZMod :
    (edgeBoundary (zmodFunSupport andTwoZMod)).card = 2 := by
  rw [← sum_cutPathCount_singleOne_eq_edgeBoundary_card, Fin.sum_univ_two,
    cutPathCount_andTwoZMod_singleOne, cutPathCount_andTwoZMod_singleOne]

end Witnesses

end Papers.arxiv_2107_08676
