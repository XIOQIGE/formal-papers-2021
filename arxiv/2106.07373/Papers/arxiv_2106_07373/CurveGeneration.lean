module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: David Goldberg,
"Triangle Sides for Congruent Numbers less than 10,000", arXiv:2106.07373 (v1),
https://arxiv.org/abs/2106.07373. Original paper copyright (c) 2021 David Goldberg,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md.
-/

public import PaperLib.NumberTheory.EllipticCurve.CongruentNumber.Basic
public import PaperLib.NumberTheory.EllipticCurve.CongruentNumber.CurveDuplication

/-!
# Point-Generation Heuristics and Cleared-Denominator Duplication on $E_N(\mathbb{Q})$

Lean 4 formalization (under standard Lean axioms) of Section 4 ("Strategy for Generating the
Table") and Section 5 ("Details on Generating the Table") of David Goldberg, *Triangle Sides for
Congruent Numbers less than 10,000* (`arXiv:2106.07373v1`):

1. **Reduced side representations and heights from rational points on $E_N(\mathbb{Q})$**:
   - `Papers.arxiv_2106_07373.exists_rightTriangle_iff_exists_point_two_nsmul_ne_zero`: Koblitz's
     equivalence between rational right triangles of area $N > 0$ and non-$2$-torsion rational
     points on $E_N(\mathbb{Q})$.
   - `Papers.arxiv_2106_07373.congruentPointReducedSides` and
     `Papers.arxiv_2106_07373.congruentPointHeight` extract the reduced numerator-denominator
     tuple $(\alpha_1, \alpha_2, \beta_1, \beta_2)$ and representation height
     $\max(\alpha_1, \alpha_2, \beta_1, \beta_2)$ from a rational point $(x, y)$ on
     $y^2 = x^3 - N^2 x$.
   - `Papers.arxiv_2106_07373.isCongruentSideRep_congruentPointReducedSides` proves that every
     non-$2$-torsion rational point on $E_N(\mathbb{Q})$ ($N > 0$, $y \neq 0$) yields a certified
     `Nat.IsCongruentSideRep` with $\alpha_1 / \alpha_2 < \beta_1 / \beta_2$ and height equal to
     $\max(\alpha_1, \beta_1)$.
2. **Height-reduction point generation on $E_N(\mathbb{Q})$ (Section 4)**:
   - *Generator linear combinations in rank $\ge 2$*:
     `Papers.arxiv_2106_07373.generatorComboCandidates` enumerates $g_i$ and $g_i \pm g_j$
     ($i < j$), characterized by `Papers.arxiv_2106_07373.mem_generatorComboCandidates_iff`, with
     side-representation extraction
     (`Papers.arxiv_2106_07373.exists_sideRep_of_mem_generatorComboCandidates`), minimal-height
     candidate existence
     (`Papers.arxiv_2106_07373.exists_min_height_of_generatorComboCandidates`),
     and the concrete $N = 330$ witness (`Papers.arxiv_2106_07373.rank_two_combo_witness_330`,
     Table 1 row 3) where $g_0 = (-30, 1800)$ has height $60$, $g_1 = (405, 4725)$ has height
     $396$, and $g_0 - g_1 = (-150, -3600)$ lowers the height to $55$ via $(24, 1, 55, 2)$.
   - *Torsion-coset $k$-division $k \cdot Q = g + t$*:
     `Papers.arxiv_2106_07373.not_exists_two_nsmul_eq_twoTorsion` proves that no affine
     $2$-torsion point on $E_N(\mathbb{Q})$ ($N > 0$) is divisible by $2$ in $E_N(\mathbb{Q})$;
     `Papers.arxiv_2106_07373.two_nsmul_ne_zero_of_nsmul_eq_add_twoTorsion` shows that any
     solution of $k \cdot Q = g + t$ with $2 \cdot g \neq 0$ and $2 \cdot t = 0$ satisfies $k > 0$
     and $2 \cdot Q \neq 0$; `Papers.arxiv_2106_07373.torsion_coset_shift_needed_for_two_div`
     proves that shifting $2 \cdot Q$ by $t_0 = (0, 0)$ always yields an element $g$ of infinite
     order modulo $2$-torsion that is not $2$-divisible without restoring the torsion shift
     $g + t_0$; and `Papers.arxiv_2106_07373.heegner_two_div_witness_205` certifies the Table 2
     row 1 ($k = 2$) witness at $N = 205$, reducing height from $70{,}292{,}040$ at $2 \cdot Q$ to
     $287$ at $Q = (245, 2100)$ with sides $(60, 7, 287, 6)$.
3. **Cleared-denominator duplication, radical quotients, and $\gcd$ reduction (Section 5)**:
   - `Papers.arxiv_2106_07373.congruentDup_chain_eq` establishes the cleared-denominator
     duplication chain for $x(2 P) = s' / \tau^2 = s' / t'$.
   - `Papers.arxiv_2106_07373.congruentDupSqrtAdd` and
     `Papers.arxiv_2106_07373.congruentDupSqrtSub` formalize $\sqrt{s' + N t'}$ and
     $\sqrt{s' - N t'}$, proving their closed forms $|v (s^2 \pm 2 N s t - N^2 t^2)|$, exact
     squaring identities, positivity, and strict ordering.
   - `Papers.arxiv_2106_07373.congruentPointAlpha_eq_sqrt_sub_div_natAbs_tau` and
     `Papers.arxiv_2106_07373.congruentPointBeta_eq_sqrt_add_div_natAbs_tau` express $\alpha$
     and $\beta$ over $|\tau|$ (specializing to signed $\tau$ when $u > 0$), while
     `Papers.arxiv_2106_07373.congruentDup_signed_tau_counterexample_five`,
     `Papers.arxiv_2106_07373.even_and_not_coprime_congruentDupSqrt_tau`, and
     `Papers.arxiv_2106_07373.congruentDup_unreduced_counterexample_five` certify the sign and
     even-parity common-factor behavior on $E_5(\mathbb{Q})$ and across all $E_N(\mathbb{Q})$,
     repaired by `Papers.arxiv_2106_07373.congruentDupReducedSides` and
     `Papers.arxiv_2106_07373.congruentDupReducedSides_eq_and_isCongruentSideRep`.

## Main declarations

- `Papers.arxiv_2106_07373.exists_rightTriangle_iff_exists_point_two_nsmul_ne_zero`,
  `Papers.arxiv_2106_07373.congruentPointReducedSides`,
  `Papers.arxiv_2106_07373.congruentPointHeight`,
  `Papers.arxiv_2106_07373.isCongruentSideRep_congruentPointReducedSides`,
  `Papers.arxiv_2106_07373.congruentPointReducedSides_eq_of_eq`.
- `Papers.arxiv_2106_07373.generatorComboCandidates`,
  `Papers.arxiv_2106_07373.mem_generatorComboCandidates_iff`,
  `Papers.arxiv_2106_07373.exists_sideRep_of_mem_generatorComboCandidates`,
  `Papers.arxiv_2106_07373.exists_min_height_of_generatorComboCandidates`,
  `Papers.arxiv_2106_07373.rank_two_combo_witness_330`.
- `Papers.arxiv_2106_07373.not_exists_two_nsmul_eq_twoTorsion`,
  `Papers.arxiv_2106_07373.two_nsmul_ne_zero_of_nsmul_eq_add_twoTorsion`,
  `Papers.arxiv_2106_07373.nonsingular_congruentCurve_zero_zero`,
  `Papers.arxiv_2106_07373.torsion_coset_shift_needed_for_two_div`,
  `Papers.arxiv_2106_07373.heegner_two_div_witness_205`.
- `Papers.arxiv_2106_07373.congruentDup_chain_eq`,
  `Papers.arxiv_2106_07373.congruentDupSqrtAdd`,
  `Papers.arxiv_2106_07373.congruentDupSqrtSub`,
  `Papers.arxiv_2106_07373.congruentDupSqrtAdd_eq_natAbs`,
  `Papers.arxiv_2106_07373.congruentDupSqrtSub_eq_natAbs`,
  `Papers.arxiv_2106_07373.congruentDupSqrtAdd_sq`,
  `Papers.arxiv_2106_07373.congruentDupSqrtSub_sq`,
  `Papers.arxiv_2106_07373.congruentDupSqrtSub_pos`,
  `Papers.arxiv_2106_07373.congruentDupSqrtSub_lt_congruentDupSqrtAdd`.
- `Papers.arxiv_2106_07373.congruentPointAlpha_eq_sqrt_sub_div_natAbs_tau`,
  `Papers.arxiv_2106_07373.congruentPointBeta_eq_sqrt_add_div_natAbs_tau`,
  `Papers.arxiv_2106_07373.congruentPointAlpha_eq_sqrt_sub_div_tau_of_pos`,
  `Papers.arxiv_2106_07373.congruentPointBeta_eq_sqrt_add_div_tau_of_pos`,
  `Papers.arxiv_2106_07373.congruentDup_signed_tau_counterexample_five`,
  `Papers.arxiv_2106_07373.even_and_not_coprime_congruentDupSqrt_tau`,
  `Papers.arxiv_2106_07373.congruentDup_unreduced_counterexample_five`,
  `Papers.arxiv_2106_07373.congruentDupReducedSides`,
  `Papers.arxiv_2106_07373.congruentDupReducedSides_eq_and_isCongruentSideRep`.

## Source correspondence

`congruent.tex` (`arXiv:2106.07373v1`):

- Section 1 (lines 72–75, Table 1 row 3 line 90) and Section 4 ("Strategy for Generating the
  Table", lines 255–314, Table 2 ``):
  - Elliptic-curve correspondence, point-to-reduced-sides, and height extraction (lines 72–75,
    257–261):
    `Papers.arxiv_2106_07373.exists_rightTriangle_iff_exists_point_two_nsmul_ne_zero`,
    `Papers.arxiv_2106_07373.congruentPointReducedSides`,
    `Papers.arxiv_2106_07373.congruentPointReducedSides_def`,
    `Papers.arxiv_2106_07373.congruentPointHeight`,
    `Papers.arxiv_2106_07373.congruentPointHeight_def`,
    `Papers.arxiv_2106_07373.isCongruentSideRep_congruentPointReducedSides`,
    `Papers.arxiv_2106_07373.congruentPointReducedSides_eq_of_eq`.
  - Rank $\ge 2$ generator combinations $g_i$ and $g_i \pm g_j$ ($i < j$, lines 282–285, Table 1
    row 3 line 90): `Papers.arxiv_2106_07373.generatorComboCandidates`,
    `Papers.arxiv_2106_07373.generatorComboCandidates_def`,
    `Papers.arxiv_2106_07373.mem_generatorComboCandidates_iff`,
    `Papers.arxiv_2106_07373.exists_sideRep_of_mem_generatorComboCandidates`,
    `Papers.arxiv_2106_07373.exists_min_height_of_generatorComboCandidates`,
    `Papers.arxiv_2106_07373.rank_two_combo_witness_330`.
  - Torsion-coset $k$-division $k \cdot Q = g + t$ (lines 285–290, Table 2 ``
    lines 300–313): `Papers.arxiv_2106_07373.not_exists_two_nsmul_eq_twoTorsion`,
    `Papers.arxiv_2106_07373.two_nsmul_ne_zero_of_nsmul_eq_add_twoTorsion`,
    `Papers.arxiv_2106_07373.nonsingular_congruentCurve_zero_zero`,
    `Papers.arxiv_2106_07373.torsion_coset_shift_needed_for_two_div`,
    `Papers.arxiv_2106_07373.heegner_two_div_witness_205`.
- Section 5 ("Details on Generating the Table", lines 316–352, equation ``):
  - Cleared-denominator duplication chain (lines 318–330):
    `Papers.arxiv_2106_07373.congruentDup_chain_eq`.
  - Integer square roots $\sqrt{s' \pm N t'}$ (lines 332–342):
    `Papers.arxiv_2106_07373.congruentDupSqrtAdd`,
    `Papers.arxiv_2106_07373.congruentDupSqrtAdd_def`,
    `Papers.arxiv_2106_07373.congruentDupSqrtSub`,
    `Papers.arxiv_2106_07373.congruentDupSqrtSub_def`,
    `Papers.arxiv_2106_07373.congruentDupSqrtAdd_eq_natAbs`,
    `Papers.arxiv_2106_07373.congruentDupSqrtSub_eq_natAbs`,
    `Papers.arxiv_2106_07373.congruentDupSqrtAdd_sq`,
    `Papers.arxiv_2106_07373.congruentDupSqrtSub_sq`,
    `Papers.arxiv_2106_07373.congruentDupSqrtSub_pos`,
    `Papers.arxiv_2106_07373.congruentDupSqrtSub_lt_congruentDupSqrtAdd`.
  - Radical quotients and $\gcd$-reduced side formulas (lines 340–349):
    `Papers.arxiv_2106_07373.congruentPointAlpha_eq_sqrt_sub_div_natAbs_tau`,
    `Papers.arxiv_2106_07373.congruentPointBeta_eq_sqrt_add_div_natAbs_tau`,
    `Papers.arxiv_2106_07373.congruentPointAlpha_eq_sqrt_sub_div_tau_of_pos`,
    `Papers.arxiv_2106_07373.congruentPointBeta_eq_sqrt_add_div_tau_of_pos`,
    `Papers.arxiv_2106_07373.congruentDup_signed_tau_counterexample_five`,
    `Papers.arxiv_2106_07373.even_and_not_coprime_congruentDupSqrt_tau`,
    `Papers.arxiv_2106_07373.congruentDup_unreduced_counterexample_five`,
    `Papers.arxiv_2106_07373.congruentDupReducedSides`,
    `Papers.arxiv_2106_07373.congruentDupReducedSides_def`,
    `Papers.arxiv_2106_07373.congruentDupReducedSides_eq_and_isCongruentSideRep`.

## Formalization Notes

Statement discrepancies and formalization notes on Section 5 of `arXiv:2106.07373v1`
(`congruent.tex`, lines 325–349):

1. **Absolute value $|\tau|$ vs. signed $\tau = 2 u t^2$ when $u < 0$ (lines 340–341)**:
   For $(x, y) = (s / t, u / v)$ on $y^2 = x^3 - N^2 x$ with $t \neq 0$ and $u \neq 0$, line 329
   writes $x' = s' / t' = s' / \tau^2$ with $\tau = 2 u t^2$, and lines 340–341 rewrite
   $\sqrt{x' + N} \mp \sqrt{x' - N}$ as $(\sqrt{s' + N t'} \mp \sqrt{s' - N t'}) / \tau$. Because
   $\sqrt{\tau^2} = |\tau|$, the signed denominator $\tau$ agrees with $|\tau|$ when $u > 0$
   (`Papers.arxiv_2106_07373.congruentPointAlpha_eq_sqrt_sub_div_tau_of_pos`,
   `Papers.arxiv_2106_07373.congruentPointBeta_eq_sqrt_add_div_tau_of_pos`), whereas when $u < 0$
   dividing by signed $\tau$ negates both side lengths: at $N = 5$ and $(s, t, u, v) =
   (-4, 1, -6, 1)$, $(\sqrt{s' + N t'} - \sqrt{s' - N t'}) / \tau = -3 / 2 < 0$ rather than
   $3 / 2$ (`Papers.arxiv_2106_07373.congruentDup_signed_tau_counterexample_five`). Replacing
   $\tau$ by $|\tau|$ holds for all nonzero ordinates
   (`Papers.arxiv_2106_07373.congruentPointAlpha_eq_sqrt_sub_div_natAbs_tau`,
   `Papers.arxiv_2106_07373.congruentPointBeta_eq_sqrt_add_div_natAbs_tau`). In addition,
   lines 325–328 write lowercase $n^2$ in place of $N^2$.
2. **Unreduced even numerators and denominators in lines 345–348 and typographic $\beta_2 = d$ on
   line 348**:
   Lines 343–349 identify the reduced side components $(\alpha_1, \alpha_2, \beta_1, \beta_2)$ of
   Section 1 (lines 73–75) directly with
   $(\sqrt{s' + N t'} - \sqrt{s' - N t'},\, \tau,\, \sqrt{s' + N t'} + \sqrt{s' - N t'},\, d)$,
   where line 348 prints an undefined symbol $d$ in place of the denominator $\tau$. Even after
   reading $d$ as $|\tau|$ and taking $u > 0$, $\sqrt{s' + N t'}$ and $\sqrt{s' - N t'}$ always
   have equal parity while $\tau = 2 u t^2$ is always even, so for every $N > 0$ and every
   non-$2$-torsion rational point $(s / t, u / v)$ on $y^2 = x^3 - N^2 x$ both
   $\sqrt{s' + N t'} \mp \sqrt{s' - N t'}$ and $|\tau|$ are even and therefore never coprime
   (`Papers.arxiv_2106_07373.even_and_not_coprime_congruentDupSqrt_tau`). Concretely, at $N = 5$
   and $(s, t, u, v) = (-4, 1, 6, 1)$, the unreduced formulas give $(18, 12)$ and $(80, 12)$ with
   $\gcd(18, 12) = 6 \neq 1$ and $\gcd(80, 12) = 4 \neq 1$
   (`Papers.arxiv_2106_07373.congruentDup_unreduced_counterexample_five`), whereas row 1 of
   Section 6 (line 364) records the $\gcd$-reduced tuple $(3, 2, 20, 3)$. Dividing both pairs by
   their respective greatest common divisors in `Papers.arxiv_2106_07373.congruentDupReducedSides`
   recovers the certified reduced side representation for every non-$2$-torsion point
   (`Papers.arxiv_2106_07373.congruentDupReducedSides_eq_and_isCongruentSideRep`).
-/

@[expose] public section

namespace Papers.arxiv_2106_07373

open PaperLib
open PaperLib.WeierstrassCurve _root_.WeierstrassCurve

/-! ### 1. Reduced Side Representations and Heights from Rational Points on $E_N(\mathbb{Q})$ -/

/-- Koblitz's elliptic-curve correspondence (Section 4): for $N > 0$, $N$ admits a positive
rational right triangle of area $N$ if and only if $E_N(\mathbb{Q}) : y^2 = x^3 - N^2 x$
contains a rational point not of order dividing $2$. -/
theorem exists_rightTriangle_iff_exists_point_two_nsmul_ne_zero {N : ℕ} (hN : 0 < N) :
    (∃ α β γ : ℚ, 0 < α ∧ 0 < β ∧ 0 < γ ∧ α ^ 2 + β ^ 2 = γ ^ 2 ∧ α * β / 2 = (N : ℚ)) ↔
      ∃ P : (congruentCurve ℚ (N : ℚ)).toAffine.Point, 2 • P ≠ 0 :=
  WeierstrassCurve.exists_rightTriangle_iff_exists_point_two_nsmul_ne_zero hN

private lemma rat_natAbs_div_den_eq_of_pos {q : ℚ} (hq : 0 < q) :
    (q.num.natAbs : ℚ) / (q.den : ℚ) = q := by
  have hcast : ((q.num.natAbs : ℤ) : ℚ) = (q.num : ℚ) := by
    exact_mod_cast Int.natAbs_of_nonneg (Rat.num_pos.mpr hq).le
  rw [show (q.num.natAbs : ℚ) = ((q.num.natAbs : ℤ) : ℚ) by simp, hcast, Rat.num_div_den]

private lemma rat_num_natAbs_and_den_of_coprime {a b : ℕ} (hb : 0 < b) (hcop : Nat.Coprime a b) :
    ((a : ℚ) / (b : ℚ)).num.natAbs = a ∧ ((a : ℚ) / (b : ℚ)).den = b := by
  have hq : (a : ℚ) / (b : ℚ) = ((a : ℤ) : ℚ) / (b : ℤ) := by simp
  have hb_int : (0 : ℤ) < (b : ℤ) := Int.natCast_pos.mpr hb
  have hcop_int : Int.gcd (a : ℤ) (b : ℤ) = 1 := hcop
  rw [hq]
  exact ⟨by rw [Rat.num_div_eq_of_coprime hb_int hcop_int, Int.natAbs_natCast],
    Int.ofNat.inj (Rat.den_div_eq_of_coprime hb_int hcop_int)⟩

/-- Reduced numerator-denominator tuple $(\alpha_1, \alpha_2, \beta_1, \beta_2)$ of the ordered
perpendicular rational legs $\alpha = \alpha_1 / \alpha_2$ and $\beta = \beta_1 / \beta_2$
associated to $(x, y)$ on $E_N(\mathbb{Q})$. -/
def congruentPointReducedSides (N : ℕ) (x y : ℚ) : ℕ × ℕ × ℕ × ℕ :=
  ((congruentPointAlpha N x y).num.natAbs, (congruentPointAlpha N x y).den,
    (congruentPointBeta N x y).num.natAbs, (congruentPointBeta N x y).den)

/-- Defining formula for `congruentPointReducedSides`. -/
theorem congruentPointReducedSides_def (N : ℕ) (x y : ℚ) :
    congruentPointReducedSides N x y =
      ((congruentPointAlpha N x y).num.natAbs, (congruentPointAlpha N x y).den,
        (congruentPointBeta N x y).num.natAbs, (congruentPointBeta N x y).den) :=
  rfl

/-- Height $\max(\alpha_1, \alpha_2, \beta_1, \beta_2)$ of the reduced perpendicular side
representation extracted from $(x, y)$ on $E_N(\mathbb{Q})$. -/
def congruentPointHeight (N : ℕ) (x y : ℚ) : ℕ :=
  let s := congruentPointReducedSides N x y
  max (max s.1 s.2.1) (max s.2.2.1 s.2.2.2)

/-- Defining formula for `congruentPointHeight`. -/
theorem congruentPointHeight_def (N : ℕ) (x y : ℚ) :
    congruentPointHeight N x y =
      let s := congruentPointReducedSides N x y
      max (max s.1 s.2.1) (max s.2.2.1 s.2.2.2) :=
  rfl

/-- For $N > 0$ and any rational point $(x, y)$ on $y^2 = x^3 - N^2 x$ with $y \neq 0$,
`congruentPointReducedSides N x y` forms a reduced side representation of area $N$ whose rational
quotients equal `congruentPointAlpha N x y` and `congruentPointBeta N x y` with
$\alpha_1 / \alpha_2 < \beta_1 / \beta_2$ and height equal to $\max(\alpha_1, \beta_1)$. -/
theorem isCongruentSideRep_congruentPointReducedSides {N : ℕ} {x y : ℚ}
    (hN : 0 < N) (heq : y ^ 2 = x ^ 3 - (N : ℚ) ^ 2 * x) (hy : y ≠ 0) :
    let s := congruentPointReducedSides N x y
    Nat.IsCongruentSideRep N s.1 s.2.1 s.2.2.1 s.2.2.2 ∧
      (s.1 : ℚ) / s.2.1 = congruentPointAlpha N x y ∧
      (s.2.2.1 : ℚ) / s.2.2.2 = congruentPointBeta N x y ∧
      (s.1 : ℚ) / s.2.1 < (s.2.2.1 : ℚ) / s.2.2.2 ∧
      congruentPointHeight N x y = max s.1 s.2.2.1 := by
  have hα_pos : 0 < congruentPointAlpha N x y := congruentPointAlpha_pos hN heq hy
  have hβ_pos : 0 < congruentPointBeta N x y := congruentPointBeta_pos hN hy
  have htri : Rat.IsRightTriangleWithArea
      (congruentPointAlpha N x y) (congruentPointBeta N x y) (congruentPointGamma N x y) (N : ℚ) :=
    Rat.isRightTriangleWithArea_iff.mpr
      ⟨hα_pos, hβ_pos, congruentPointGamma_pos (x := x) hN hy,
        congruentPointAlpha_sq_add_congruentPointBeta_sq heq hy,
        congruentPointAlpha_mul_congruentPointBeta_div_two heq hy⟩
  have hside := htri.isCongruentSideRep
  have hα_div := rat_natAbs_div_den_eq_of_pos hα_pos
  have hβ_div := rat_natAbs_div_den_eq_of_pos hβ_pos
  dsimp only [congruentPointReducedSides]
  exact ⟨hside, hα_div, hβ_div,
    by rw [hα_div, hβ_div]; exact congruentPointAlpha_lt_congruentPointBeta hN hy,
    by rw [congruentPointHeight_def]; exact hside.max_all_eq_max_num⟩

/-- Algebraic evaluation of `congruentPointReducedSides` and `congruentPointHeight` when
`congruentPointAlpha N x y` and `congruentPointBeta N x y` equal reduced positive-denominator
fractions $\alpha_1 / \alpha_2$ and $\beta_1 / \beta_2$. -/
theorem congruentPointReducedSides_eq_of_eq {N α₁ α₂ β₁ β₂ : ℕ} {x y : ℚ}
    (hα₂ : 0 < α₂) (hβ₂ : 0 < β₂)
    (hcop_α : Nat.Coprime α₁ α₂) (hcop_β : Nat.Coprime β₁ β₂)
    (hα : congruentPointAlpha N x y = (α₁ : ℚ) / α₂)
    (hβ : congruentPointBeta N x y = (β₁ : ℚ) / β₂) :
    congruentPointReducedSides N x y = (α₁, α₂, β₁, β₂) ∧
      congruentPointHeight N x y = max (max α₁ α₂) (max β₁ β₂) := by
  obtain ⟨hα_num, hα_den⟩ := rat_num_natAbs_and_den_of_coprime hα₂ hcop_α
  obtain ⟨hβ_num, hβ_den⟩ := rat_num_natAbs_and_den_of_coprime hβ₂ hcop_β
  have hs : congruentPointReducedSides N x y = (α₁, α₂, β₁, β₂) := by
    rw [congruentPointReducedSides_def, hα, hβ, hα_num, hα_den, hβ_num, hβ_den]
  exact ⟨hs, by rw [congruentPointHeight_def, hs]⟩

/-! ### 2. Height-Reduction Point Generation on $E_N(\mathbb{Q})$ -/

/-! #### 2A. Generator Linear Combinations $g_i$ and $g_i \pm g_j$ ($i < j$) -/

/-- Candidate list of group elements generated from an $r$-tuple `g : Fin r → G` by taking every
generator `g i` together with every sum `g i + g j` and difference `g i - g j` for `i < j`. -/
def generatorComboCandidates {G : Type*} [AddCommGroup G] {r : ℕ} (g : Fin r → G) : List G :=
  (List.finRange r).map g ++
    (List.finRange r).flatMap fun i ↦
      ((List.finRange r).filter (i < ·)).flatMap fun j ↦ [g i + g j, g i - g j]

/-- Defining formula for `generatorComboCandidates`. -/
theorem generatorComboCandidates_def {G : Type*} [AddCommGroup G] {r : ℕ} (g : Fin r → G) :
    generatorComboCandidates g =
      (List.finRange r).map g ++
        (List.finRange r).flatMap fun i ↦
          ((List.finRange r).filter (i < ·)).flatMap fun j ↦ [g i + g j, g i - g j] :=
  rfl

@[simp, grind =]
theorem mem_generatorComboCandidates_iff {G : Type*} [AddCommGroup G] {r : ℕ} {g : Fin r → G}
    {p : G} :
    p ∈ generatorComboCandidates g ↔
      (∃ i, p = g i) ∨ ∃ i j, i < j ∧ (p = g i + g j ∨ p = g i - g j) := by
  rw [generatorComboCandidates_def, List.mem_append, List.mem_map, List.mem_flatMap]
  constructor
  · rintro (⟨i, _, rfl⟩ | ⟨i, _, hmem⟩)
    · exact Or.inl ⟨i, rfl⟩
    · rw [List.mem_flatMap] at hmem
      obtain ⟨j, hj, hp⟩ := hmem
      rw [List.mem_filter] at hj
      have hij : i < j := of_decide_eq_true hj.2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      exact Or.inr ⟨i, j, hij, hp⟩
  · rintro (⟨i, rfl⟩ | ⟨i, j, hij, hp⟩)
    · exact Or.inl ⟨i, List.mem_finRange i, rfl⟩
    · refine Or.inr ⟨i, List.mem_finRange i, ?_⟩
      rw [List.mem_flatMap]
      refine ⟨j, List.mem_filter.mpr ⟨List.mem_finRange j, decide_eq_true hij⟩, ?_⟩
      simpa only [List.mem_cons, List.not_mem_nil, or_false] using hp

/-- Every non-$2$-torsion candidate $P \in \mathrm{generatorComboCandidates}(g)$ on
`congruentCurve ℚ N` ($N > 0$) is a nonsingular affine point $(x, y)$ of the form $g_i$ or
$g_i \pm g_j$ ($i < j$) whose reduced side tuple `congruentPointReducedSides N x y` satisfies
`Nat.IsCongruentSideRep` with height $\max(\alpha_1, \beta_1)$. -/
theorem exists_sideRep_of_mem_generatorComboCandidates {N r : ℕ} (hN : 0 < N)
    {g : Fin r → (congruentCurve ℚ (N : ℚ)).toAffine.Point}
    {P : (congruentCurve ℚ (N : ℚ)).toAffine.Point}
    (hP : P ∈ generatorComboCandidates g) (hP2 : 2 • P ≠ 0) :
    ∃ x y : ℚ, ∃ hns : (congruentCurve ℚ (N : ℚ)).toAffine.Nonsingular x y,
      P = Affine.Point.some x y hns ∧
        ((∃ i, Affine.Point.some x y hns = g i) ∨
          ∃ i j, i < j ∧
            (Affine.Point.some x y hns = g i + g j ∨
              Affine.Point.some x y hns = g i - g j)) ∧
        let s := congruentPointReducedSides N x y
        Nat.IsCongruentSideRep N s.1 s.2.1 s.2.2.1 s.2.2.2 ∧
          congruentPointHeight N x y = max s.1 s.2.2.1 := by
  obtain ⟨x, y, hns, rfl, hy⟩ := (two_nsmul_congruentCurve_ne_zero_iff two_ne_zero P).mp hP2
  have heq : y ^ 2 = x ^ 3 - (N : ℚ) ^ 2 * x :=
    (congruentCurve_equation_iff (N : ℚ) x y).mp hns.1
  have hrep := isCongruentSideRep_congruentPointReducedSides hN heq hy
  exact ⟨x, y, hns, rfl, mem_generatorComboCandidates_iff.mp hP, hrep.1, hrep.2.2.2.2⟩

/-- Whenever `generatorComboCandidates g` on `congruentCurve ℚ N` ($N > 0$) contains at least one
non-$2$-torsion point, there exists a non-$2$-torsion candidate in `generatorComboCandidates g`
giving a certified `Nat.IsCongruentSideRep` of minimal `congruentPointHeight` among all
non-$2$-torsion candidates in `generatorComboCandidates g`. -/
theorem exists_min_height_of_generatorComboCandidates {N r : ℕ} (hN : 0 < N)
    {g : Fin r → (congruentCurve ℚ (N : ℚ)).toAffine.Point}
    (hex : ∃ P ∈ generatorComboCandidates g, 2 • P ≠ 0) :
    ∃ P₀ ∈ generatorComboCandidates g,
      ∃ x₀ y₀ : ℚ, ∃ hns₀ : (congruentCurve ℚ (N : ℚ)).toAffine.Nonsingular x₀ y₀,
        P₀ = Affine.Point.some x₀ y₀ hns₀ ∧
          2 • P₀ ≠ 0 ∧
          Nat.IsCongruentSideRep N (congruentPointReducedSides N x₀ y₀).1
            (congruentPointReducedSides N x₀ y₀).2.1
            (congruentPointReducedSides N x₀ y₀).2.2.1
            (congruentPointReducedSides N x₀ y₀).2.2.2 ∧
          ∀ x y : ℚ, ∀ hns : (congruentCurve ℚ (N : ℚ)).toAffine.Nonsingular x y,
            Affine.Point.some x y hns ∈ generatorComboCandidates g →
            2 • Affine.Point.some x y hns ≠ 0 →
            congruentPointHeight N x₀ y₀ ≤ congruentPointHeight N x y := by
  classical
  let ptHeight : (congruentCurve ℚ (N : ℚ)).toAffine.Point → ℕ := fun P ↦
    match P with
    | 0 => 0
    | Affine.Point.some x y _ => congruentPointHeight N x y
  let S : Finset (congruentCurve ℚ (N : ℚ)).toAffine.Point :=
    (generatorComboCandidates g).toFinset.filter fun P ↦ 2 • P ≠ 0
  obtain ⟨P₁, hP₁_mem, hP₁_ne⟩ := hex
  have hS_ne : S.Nonempty := ⟨P₁, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hP₁_mem, hP₁_ne⟩⟩
  obtain ⟨P₀, hP₀_S, hmin⟩ := Finset.exists_min_image S ptHeight hS_ne
  obtain ⟨hP₀_toFin, hP₀_ne⟩ := Finset.mem_filter.mp hP₀_S
  have hP₀_mem : P₀ ∈ generatorComboCandidates g := List.mem_toFinset.mp hP₀_toFin
  obtain ⟨x₀, y₀, hns₀, rfl, _, hside₀, _⟩ :=
    exists_sideRep_of_mem_generatorComboCandidates hN hP₀_mem hP₀_ne
  refine ⟨Affine.Point.some x₀ y₀ hns₀, hP₀_mem, x₀, y₀, hns₀, rfl, hP₀_ne, hside₀, ?_⟩
  intro x y hns hmem hne
  exact hmin (Affine.Point.some x y hns)
    (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hmem, hne⟩)

/-- Intended-domain witness for $N = 330$ on `congruentCurve ℚ 330`: for
$g_0 = (-30, 1800)$ (reduced sides $(11, 1, 60, 1)$ of height $60$) and $g_1 = (405, 4725)$
(reduced sides $(35, 3, 396, 7)$ of height $396$), the difference $g_0 - g_1$ belongs to
`generatorComboCandidates ![g₀, g₁]`, equals $(-150, -3600)$ with $2 \cdot (g_0 - g_1) \neq 0$, and
produces the reduced side representation $(24, 1, 55, 2)$ of strictly smaller height $55$. -/
theorem rank_two_combo_witness_330 :
    ∃ (hns₀ : (congruentCurve ℚ 330).toAffine.Nonsingular (-30) 1800)
      (hns₁ : (congruentCurve ℚ 330).toAffine.Nonsingular 405 4725)
      (hns_diff : (congruentCurve ℚ 330).toAffine.Nonsingular (-150) (-3600)),
      let g₀ := Affine.Point.some (-30) 1800 hns₀
      let g₁ := Affine.Point.some 405 4725 hns₁
      g₀ - g₁ ∈ generatorComboCandidates ![g₀, g₁] ∧
        g₀ - g₁ = Affine.Point.some (-150) (-3600) hns_diff ∧
        2 • (g₀ - g₁) ≠ 0 ∧
        congruentPointReducedSides 330 (-30) 1800 = (11, 1, 60, 1) ∧
        congruentPointHeight 330 (-30) 1800 = 60 ∧
        congruentPointReducedSides 330 405 4725 = (35, 3, 396, 7) ∧
        congruentPointHeight 330 405 4725 = 396 ∧
        congruentPointReducedSides 330 (-150) (-3600) = (24, 1, 55, 2) ∧
        congruentPointHeight 330 (-150) (-3600) = 55 ∧
        congruentPointHeight 330 (-150) (-3600) <
          min (congruentPointHeight 330 (-30) 1800) (congruentPointHeight 330 405 4725) := by
  have hns₀ : (congruentCurve ℚ 330).toAffine.Nonsingular (-30) 1800 := by
    rw [congruentCurve_nonsingular_iff two_ne_zero (by norm_num)]
    norm_num
  have hns₁ : (congruentCurve ℚ 330).toAffine.Nonsingular 405 4725 := by
    rw [congruentCurve_nonsingular_iff two_ne_zero (by norm_num)]
    norm_num
  have hns_diff : (congruentCurve ℚ 330).toAffine.Nonsingular (-150) (-3600) := by
    rw [congruentCurve_nonsingular_iff two_ne_zero (by norm_num)]
    norm_num
  set g₀ := Affine.Point.some (-30) 1800 hns₀
  set g₁ := Affine.Point.some 405 4725 hns₁
  have hmem : g₀ - g₁ ∈ generatorComboCandidates ![g₀, g₁] := by
    rw [mem_generatorComboCandidates_iff]
    exact Or.inr ⟨0, 1, by decide, Or.inr rfl⟩
  have hdiff : g₀ - g₁ = Affine.Point.some (-150) (-3600) hns_diff := by
    rw [sub_eq_add_neg, Affine.Point.neg_some,
      Affine.Point.add_of_X_ne (by norm_num : (-30 : ℚ) ≠ 405), Affine.Point.some.injEq]
    norm_num [Affine.addY, Affine.negAddY, Affine.negY, Affine.addX, Affine.slope_of_X_ne]
  have hne : 2 • (g₀ - g₁) ≠ 0 := by
    rw [hdiff, ne_eq, two_nsmul_congruentCurve_some_eq_zero_iff two_ne_zero hns_diff]
    norm_num
  obtain ⟨hs₀, hh₀⟩ := congruentPointReducedSides_eq_of_eq (N := 330)
    (α₁ := 11) (α₂ := 1) (β₁ := 60) (β₂ := 1) (x := -30) (y := 1800)
    (by decide) (by decide) (by decide) (by decide)
    (by rw [congruentPointAlpha_def]; norm_num)
    (by rw [congruentPointBeta_def]; norm_num)
  obtain ⟨hs₁, hh₁⟩ := congruentPointReducedSides_eq_of_eq (N := 330)
    (α₁ := 35) (α₂ := 3) (β₁ := 396) (β₂ := 7) (x := 405) (y := 4725)
    (by decide) (by decide) (by decide) (by decide)
    (by rw [congruentPointAlpha_def]; norm_num)
    (by rw [congruentPointBeta_def]; norm_num)
  obtain ⟨hsd, hhd⟩ := congruentPointReducedSides_eq_of_eq (N := 330)
    (α₁ := 24) (α₂ := 1) (β₁ := 55) (β₂ := 2) (x := -150) (y := -3600)
    (by decide) (by decide) (by decide) (by decide)
    (by rw [congruentPointAlpha_def]; norm_num)
    (by rw [congruentPointBeta_def]; norm_num)
  have hh₀' : congruentPointHeight 330 (-30) 1800 = 60 := by rw [hh₀]; decide
  have hh₁' : congruentPointHeight 330 405 4725 = 396 := by rw [hh₁]; decide
  have hhd' : congruentPointHeight 330 (-150) (-3600) = 55 := by rw [hhd]; decide
  refine ⟨hns₀, hns₁, hns_diff, hmem, hdiff, hne, hs₀, hh₀', hs₁, hh₁', hsd, hhd', ?_⟩
  rw [hh₀', hh₁', hhd']
  decide

/-! #### 2B. Torsion-Coset $k$-Division $k \cdot Q = g + t$ -/

/-- For $N > 0$, no affine $2$-torsion point $(x_0, 0)$ on `congruentCurve ℚ N` is of the form
$2 \cdot Q$ for a rational point $Q \in E_N(\mathbb{Q})$. -/
theorem not_exists_two_nsmul_eq_twoTorsion {N : ℕ} (hN : 0 < N) {x₀ : ℚ}
    (h₀ : (congruentCurve ℚ (N : ℚ)).toAffine.Nonsingular x₀ 0) :
    ¬ ∃ Q : (congruentCurve ℚ (N : ℚ)).toAffine.Point,
      2 • Q = Affine.Point.some x₀ 0 h₀ := by
  rintro ⟨Q, hQ⟩
  have hNq_pos : (0 : ℚ) < (N : ℚ) := Nat.cast_pos.mpr hN
  have hx₀_cases :=
    (congruentCurve_nonsingular_y_eq_zero_iff two_ne_zero hNq_pos.ne' x₀).mp h₀
  have hx₀_le : x₀ ≤ (N : ℚ) := by
    rcases hx₀_cases with rfl | rfl | rfl <;> linarith
  have h2Q_ne : 2 • Q ≠ 0 := by
    rw [hQ]
    exact Affine.Point.some_ne_zero h₀
  obtain ⟨x, y, hns, rfl, hy⟩ := (two_nsmul_congruentCurve_ne_zero_iff two_ne_zero Q).mp h2Q_ne
  obtain ⟨y', h', h2_eq⟩ := exists_two_nsmul_congruentCurve_some_eq two_ne_zero hns hy
  rw [h2_eq] at hQ
  obtain ⟨hx_eq, _⟩ := Affine.Point.some.inj hQ
  have heq : y ^ 2 = x ^ 3 - (N : ℚ) ^ 2 * x :=
    (congruentCurve_equation_iff (N : ℚ) x y).mp hns.1
  have hgt : 0 < ((x ^ 2 + (N : ℚ) ^ 2) / (2 * y)) ^ 2 - (N : ℚ) :=
    congruentCurve_dblX_sub_pos hN heq hy
  linarith

/-- If $2 \cdot g \neq 0$, $2 \cdot t = 0$, and $k \cdot Q = g + t$ in
`(congruentCurve ℚ N).toAffine.Point`, then $k > 0$ and $2 \cdot Q \neq 0$. -/
theorem two_nsmul_ne_zero_of_nsmul_eq_add_twoTorsion {N k : ℕ}
    {g t Q : (congruentCurve ℚ (N : ℚ)).toAffine.Point}
    (hg : 2 • g ≠ 0) (ht : 2 • t = 0) (hkQ : k • Q = g + t) :
    0 < k ∧ 2 • Q ≠ 0 := by
  have hk2 : k • (2 • Q) = 2 • g := by
    rw [← mul_smul, mul_comm, mul_smul, hkQ, smul_add, ht, add_zero]
  refine ⟨Nat.pos_of_ne_zero fun hk0 ↦ ?_, fun h2Q ↦ ?_⟩
  · rw [hk0, zero_smul] at hk2
    exact hg hk2.symm
  · rw [h2Q, smul_zero] at hk2
    exact hg hk2.symm

/-- For $N > 0$, $(0, 0)$ is a nonsingular $2$-torsion point on `congruentCurve ℚ N`. -/
theorem nonsingular_congruentCurve_zero_zero {N : ℕ} (hN : 0 < N) :
    (congruentCurve ℚ (N : ℚ)).toAffine.Nonsingular 0 0 :=
  (congruentCurve_nonsingular_y_eq_zero_iff two_ne_zero (Nat.cast_ne_zero.mpr hN.ne') 0).mpr
    (Or.inl rfl)

/-- Torsion-coset obstruction to $2$-divisibility on `congruentCurve ℚ N`: for any $N > 0$ and
$Q \in E_N(\mathbb{Q})$ with $2 \cdot Q \neq 0$, setting $t_0 = (0, 0)$ and $g = 2 \cdot Q + t_0$
gives $2 \cdot t_0 = 0$, $2 \cdot g \neq 0$, $\neg \exists R,\, 2 \cdot R = g$, and
$2 \cdot Q = g + t_0$. -/
theorem torsion_coset_shift_needed_for_two_div {N : ℕ} (hN : 0 < N)
    {Q : (congruentCurve ℚ (N : ℚ)).toAffine.Point} (hQ : 2 • Q ≠ 0) :
    let t₀ : (congruentCurve ℚ (N : ℚ)).toAffine.Point :=
      Affine.Point.some 0 0 (nonsingular_congruentCurve_zero_zero hN)
    let g := 2 • Q + t₀
    2 • t₀ = 0 ∧ 2 • g ≠ 0 ∧ (¬ ∃ R, 2 • R = g) ∧ 2 • Q = g + t₀ := by
  set h₀ := nonsingular_congruentCurve_zero_zero hN
  set t₀ : (congruentCurve ℚ (N : ℚ)).toAffine.Point := Affine.Point.some 0 0 h₀
  set g := 2 • Q + t₀
  have ht₀ : 2 • t₀ = 0 :=
    (two_nsmul_congruentCurve_some_eq_zero_iff two_ne_zero h₀).mpr rfl
  have hg_ne : 2 • g ≠ 0 := by
    intro hg0
    have h4Q : 2 • (2 • Q) = 0 := by
      calc 2 • (2 • Q) = 2 • (2 • Q) + 2 • t₀ := by rw [ht₀, add_zero]
        _ = 2 • g := (smul_add 2 (2 • Q) t₀).symm
        _ = 0 := hg0
    rcases h2Q_eq : 2 • Q with _ | ⟨x₁, y₁, hns₁⟩
    · exact hQ h2Q_eq
    · rw [h2Q_eq] at h4Q
      have hy₁ : y₁ = 0 :=
        (two_nsmul_congruentCurve_some_eq_zero_iff two_ne_zero hns₁).mp h4Q
      subst hy₁
      exact not_exists_two_nsmul_eq_twoTorsion hN hns₁ ⟨Q, h2Q_eq⟩
  have hnot_div : ¬ ∃ R, 2 • R = g := by
    rintro ⟨R, hR⟩
    have hdiff : 2 • (R - Q) = t₀ := by
      calc 2 • (R - Q) = (R + R) - (Q + Q) := by rw [two_nsmul]; abel
        _ = 2 • R - 2 • Q := by rw [two_nsmul, two_nsmul]
        _ = (2 • Q + t₀) - 2 • Q := by rw [hR]
        _ = t₀ := add_sub_cancel_left (2 • Q) t₀
    exact not_exists_two_nsmul_eq_twoTorsion hN h₀ ⟨R - Q, hdiff⟩
  have hshift : 2 • Q = g + t₀ := by
    calc 2 • Q = 2 • Q + 2 • t₀ := by rw [ht₀, add_zero]
      _ = 2 • Q + (t₀ + t₀) := by rw [two_nsmul t₀]
      _ = g + t₀ := (add_assoc (2 • Q) t₀ t₀).symm
  exact ⟨ht₀, hg_ne, hnot_div, hshift⟩

/-- Intended-domain $2$-division witness for $N = 205$ on `congruentCurve ℚ 205`: the point
$Q = (245, 2100)$ satisfies
$2 \cdot Q = (4{,}165{,}681 / 7{,}056,\; -7{,}973{,}127{,}721 / 592{,}704)$, where $2 \cdot Q$
produces height $70{,}292{,}040$ while its $2$-division point $Q$ produces the reduced side
representation $(60, 7, 287, 6)$ of height $287 < 70{,}292{,}040$. -/
theorem heegner_two_div_witness_205 :
    ∃ (hQ : (congruentCurve ℚ 205).toAffine.Nonsingular 245 2100)
      (hP : (congruentCurve ℚ 205).toAffine.Nonsingular
        (4165681 / 7056) (-7973127721 / 592704)),
      let Q := Affine.Point.some 245 2100 hQ
      let P := Affine.Point.some (4165681 / 7056) (-7973127721 / 592704) hP
      2 • Q = P ∧
        2 • Q ≠ 0 ∧
        congruentPointHeight 205 (4165681 / 7056) (-7973127721 / 592704) = 70292040 ∧
        congruentPointReducedSides 205 245 2100 = (60, 7, 287, 6) ∧
        congruentPointHeight 205 245 2100 = 287 ∧
        congruentPointHeight 205 245 2100 <
          congruentPointHeight 205 (4165681 / 7056) (-7973127721 / 592704) := by
  have hQ : (congruentCurve ℚ 205).toAffine.Nonsingular 245 2100 := by
    rw [congruentCurve_nonsingular_iff two_ne_zero (by norm_num)]; norm_num
  have hP : (congruentCurve ℚ 205).toAffine.Nonsingular
      (4165681 / 7056) (-7973127721 / 592704) := by
    rw [congruentCurve_nonsingular_iff two_ne_zero (by norm_num)]; norm_num
  have hneY : (2100 : ℚ) ≠ (congruentCurve ℚ 205).toAffine.negY 245 2100 := by
    norm_num [Affine.negY]
  have h2Q : 2 • Affine.Point.some 245 2100 hQ =
      Affine.Point.some (4165681 / 7056) (-7973127721 / 592704) hP := by
    rw [two_nsmul, Affine.Point.add_self_of_Y_ne hneY, Affine.Point.some.injEq]
    norm_num [Affine.addY, Affine.negAddY, Affine.negY, Affine.addX, Affine.slope_of_Y_ne']
  have h2Q_ne : 2 • Affine.Point.some 245 2100 hQ ≠ 0 := by
    rw [ne_eq, two_nsmul_congruentCurve_some_eq_zero_iff two_ne_zero hQ]; norm_num
  obtain ⟨_, hhP⟩ := congruentPointReducedSides_eq_of_eq (N := 205)
    (α₁ := 70292040) (α₂ := 3906481) (β₁ := 3906481) (β₂ := 171444)
    (x := 4165681 / 7056) (y := -7973127721 / 592704)
    (by decide) (by decide)
    (Nat.coprime_iff_gcd_eq_one.mpr (by norm_num))
    (Nat.coprime_iff_gcd_eq_one.mpr (by norm_num))
    (by rw [congruentPointAlpha_def]; norm_num)
    (by rw [congruentPointBeta_def]; norm_num)
  obtain ⟨hsQ, hhQ⟩ := congruentPointReducedSides_eq_of_eq (N := 205)
    (α₁ := 60) (α₂ := 7) (β₁ := 287) (β₂ := 6) (x := 245) (y := 2100)
    (by decide) (by decide) (by decide) (by decide)
    (by rw [congruentPointAlpha_def]; norm_num)
    (by rw [congruentPointBeta_def]; norm_num)
  have hhP' : congruentPointHeight 205 (4165681 / 7056) (-7973127721 / 592704) = 70292040 := by
    rw [hhP]; norm_num
  have hhQ' : congruentPointHeight 205 245 2100 = 287 := by rw [hhQ]; decide
  refine ⟨hQ, hP, h2Q, h2Q_ne, hhP', hsQ, hhQ', ?_⟩
  rw [hhQ', hhP']; norm_num

/-! ### 3. Cleared-Denominator Duplication, Radical Quotients, and Repaired Reduced Formula -/

/-- Cleared-denominator algebraic chain for the duplicated abscissa of $(s / t, u / v)$ ($t, u, v
\neq 0$), connecting $-2 (s / t) + ((3 (s / t)^2 - N^2) / (2 (u / v)))^2$ to
$-(2 s) / t + ((3 s^2 v - t^2 v N^2) / (2 u t^2))^2$, `congruentDupNum / congruentDupTau ^ 2`, and
`congruentDupNum / congruentDupDen`. -/
theorem congruentDup_chain_eq (N s : ℤ) {t u v : ℤ} (ht : t ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0) :
    -2 * ((s : ℚ) / t) + ((3 * ((s : ℚ) / t) ^ 2 - (N : ℚ) ^ 2) / (2 * ((u : ℚ) / v))) ^ 2 =
        -(2 * s : ℚ) / t +
          (((3 * s ^ 2 * v - t ^ 2 * v * N ^ 2 : ℤ) : ℚ) / (2 * u * t ^ 2 : ℤ)) ^ 2 ∧
      -2 * ((s : ℚ) / t) + ((3 * ((s : ℚ) / t) ^ 2 - (N : ℚ) ^ 2) / (2 * ((u : ℚ) / v))) ^ 2 =
        (congruentDupNum N s t u v : ℚ) / (congruentDupTau t u : ℚ) ^ 2 ∧
      -2 * ((s : ℚ) / t) + ((3 * ((s : ℚ) / t) ^ 2 - (N : ℚ) ^ 2) / (2 * ((u : ℚ) / v))) ^ 2 =
        (congruentDupNum N s t u v : ℚ) / (congruentDupDen t u : ℚ) := by
  have htq : (t : ℚ) ≠ 0 := Int.cast_ne_zero.mpr ht
  have huq : (u : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hu
  have hvq : (v : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hv
  have hden := (congruentDup_div_eq N s ht hu hv).symm
  have htau : (congruentDupNum N s t u v : ℚ) / (congruentDupTau t u : ℚ) ^ 2 =
      (congruentDupNum N s t u v : ℚ) / (congruentDupDen t u : ℚ) := by
    rw [congruentDupDen_def, Int.cast_pow]
  refine ⟨?_, hden.trans htau.symm, hden⟩
  push_cast
  field_simp [htq, huq, hvq]

/-- Nonnegative integer square root $\sqrt{s' + N t'}$ of
`congruentDupNum (N : ℤ) s t u v + (N : ℤ) * congruentDupDen t u`. -/
def congruentDupSqrtAdd (N : ℕ) (s t u v : ℤ) : ℕ :=
  Nat.sqrt (congruentDupNum (N : ℤ) s t u v + (N : ℤ) * congruentDupDen t u).toNat

/-- Defining formula for `congruentDupSqrtAdd`. -/
theorem congruentDupSqrtAdd_def (N : ℕ) (s t u v : ℤ) :
    congruentDupSqrtAdd N s t u v =
      Nat.sqrt (congruentDupNum (N : ℤ) s t u v + (N : ℤ) * congruentDupDen t u).toNat :=
  rfl

/-- Nonnegative integer square root $\sqrt{s' - N t'}$ of
`congruentDupNum (N : ℤ) s t u v - (N : ℤ) * congruentDupDen t u`. -/
def congruentDupSqrtSub (N : ℕ) (s t u v : ℤ) : ℕ :=
  Nat.sqrt (congruentDupNum (N : ℤ) s t u v - (N : ℤ) * congruentDupDen t u).toNat

/-- Defining formula for `congruentDupSqrtSub`. -/
theorem congruentDupSqrtSub_def (N : ℕ) (s t u v : ℤ) :
    congruentDupSqrtSub N s t u v =
      Nat.sqrt (congruentDupNum (N : ℤ) s t u v - (N : ℤ) * congruentDupDen t u).toNat :=
  rfl

private lemma nat_sqrt_toNat_sq (z : ℤ) : Nat.sqrt (z ^ 2).toNat = z.natAbs := by
  have hz : z ^ 2 = ((z.natAbs ^ 2 : ℕ) : ℤ) := by
    rw [← Int.natAbs_sq z]
    push_cast
    rfl
  rw [hz, Int.toNat_natCast, Nat.sqrt_eq']

/-- For $(s / t, u / v)$ ($t, v \neq 0$) on $y^2 = x^3 - N^2 x$, `congruentDupSqrtAdd N s t u v`
evaluates in closed form to `|v * (s ^ 2 + 2 * N * s * t - N ^ 2 * t ^ 2)|`. -/
theorem congruentDupSqrtAdd_eq_natAbs {N : ℕ} {s t u v : ℤ} (ht : t ≠ 0) (hv : v ≠ 0)
    (heq : ((u : ℚ) / v) ^ 2 = ((s : ℚ) / t) ^ 3 - (N : ℚ) ^ 2 * ((s : ℚ) / t)) :
    congruentDupSqrtAdd N s t u v =
      (v * (s ^ 2 + 2 * (N : ℤ) * s * t - (N : ℤ) ^ 2 * t ^ 2)).natAbs := by
  have heq' : ((u : ℚ) / v) ^ 2 = ((s : ℚ) / t) ^ 3 - ((N : ℤ) : ℚ) ^ 2 * ((s : ℚ) / t) := by
    simpa only [Int.cast_natCast] using heq
  rw [congruentDupSqrtAdd_def, congruentDupNum_add_eq_sq ht hv heq', nat_sqrt_toNat_sq]

/-- For $(s / t, u / v)$ ($t, v \neq 0$) on $y^2 = x^3 - N^2 x$, `congruentDupSqrtSub N s t u v`
evaluates in closed form to `|v * (s ^ 2 - 2 * N * s * t - N ^ 2 * t ^ 2)|`. -/
theorem congruentDupSqrtSub_eq_natAbs {N : ℕ} {s t u v : ℤ} (ht : t ≠ 0) (hv : v ≠ 0)
    (heq : ((u : ℚ) / v) ^ 2 = ((s : ℚ) / t) ^ 3 - (N : ℚ) ^ 2 * ((s : ℚ) / t)) :
    congruentDupSqrtSub N s t u v =
      (v * (s ^ 2 - 2 * (N : ℤ) * s * t - (N : ℤ) ^ 2 * t ^ 2)).natAbs := by
  have heq' : ((u : ℚ) / v) ^ 2 = ((s : ℚ) / t) ^ 3 - ((N : ℤ) : ℚ) ^ 2 * ((s : ℚ) / t) := by
    simpa only [Int.cast_natCast] using heq
  rw [congruentDupSqrtSub_def, congruentDupNum_sub_eq_sq ht hv heq', nat_sqrt_toNat_sq]

/-- Exact integer square identity `(congruentDupSqrtAdd N s t u v) ^ 2 = s' + N t'` for points
$(s / t, u / v)$ ($t, v \neq 0$) on $y^2 = x^3 - N^2 x$. -/
theorem congruentDupSqrtAdd_sq {N : ℕ} {s t u v : ℤ} (ht : t ≠ 0) (hv : v ≠ 0)
    (heq : ((u : ℚ) / v) ^ 2 = ((s : ℚ) / t) ^ 3 - (N : ℚ) ^ 2 * ((s : ℚ) / t)) :
    (congruentDupSqrtAdd N s t u v : ℤ) ^ 2 =
      congruentDupNum (N : ℤ) s t u v + (N : ℤ) * congruentDupDen t u := by
  have heq' : ((u : ℚ) / v) ^ 2 = ((s : ℚ) / t) ^ 3 - ((N : ℤ) : ℚ) ^ 2 * ((s : ℚ) / t) := by
    simpa only [Int.cast_natCast] using heq
  rw [congruentDupSqrtAdd_eq_natAbs ht hv heq, Int.natAbs_sq,
    ← congruentDupNum_add_eq_sq ht hv heq']

/-- Exact integer square identity `(congruentDupSqrtSub N s t u v) ^ 2 = s' - N t'` for points
$(s / t, u / v)$ ($t, v \neq 0$) on $y^2 = x^3 - N^2 x$. -/
theorem congruentDupSqrtSub_sq {N : ℕ} {s t u v : ℤ} (ht : t ≠ 0) (hv : v ≠ 0)
    (heq : ((u : ℚ) / v) ^ 2 = ((s : ℚ) / t) ^ 3 - (N : ℚ) ^ 2 * ((s : ℚ) / t)) :
    (congruentDupSqrtSub N s t u v : ℤ) ^ 2 =
      congruentDupNum (N : ℤ) s t u v - (N : ℤ) * congruentDupDen t u := by
  have heq' : ((u : ℚ) / v) ^ 2 = ((s : ℚ) / t) ^ 3 - ((N : ℤ) : ℚ) ^ 2 * ((s : ℚ) / t) := by
    simpa only [Int.cast_natCast] using heq
  rw [congruentDupSqrtSub_eq_natAbs ht hv heq, Int.natAbs_sq,
    ← congruentDupNum_sub_eq_sq ht hv heq']

/-- For $N > 0$ and $(s / t, u / v)$ ($t, v \neq 0$) on $y^2 = x^3 - N^2 x$,
`congruentDupSqrtSub N s t u v` is strictly positive. -/
theorem congruentDupSqrtSub_pos {N : ℕ} {s t u v : ℤ} (hN : 0 < N) (ht : t ≠ 0) (hv : v ≠ 0)
    (heq : ((u : ℚ) / v) ^ 2 = ((s : ℚ) / t) ^ 3 - (N : ℚ) ^ 2 * ((s : ℚ) / t)) :
    0 < congruentDupSqrtSub N s t u v := by
  rw [congruentDupSqrtSub_eq_natAbs ht hv heq, Int.natAbs_pos]
  refine mul_ne_zero hv fun hquad ↦ ?_
  have htq : (t : ℚ) ≠ 0 := Int.cast_ne_zero.mpr ht
  apply congruentCurve_quad_sub_ne_zero hN ((s : ℚ) / t)
  have hq : ((s ^ 2 - 2 * (N : ℤ) * s * t - (N : ℤ) ^ 2 * t ^ 2 : ℤ) : ℚ) = 0 := by
    exact_mod_cast hquad
  push_cast at hq
  field_simp [htq]
  linear_combination hq

/-- For $N > 0$ and $(s / t, u / v)$ ($t, u, v \neq 0$) on $y^2 = x^3 - N^2 x$,
`congruentDupSqrtSub N s t u v < congruentDupSqrtAdd N s t u v`. -/
theorem congruentDupSqrtSub_lt_congruentDupSqrtAdd {N : ℕ} {s t u v : ℤ}
    (hN : 0 < N) (ht : t ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0)
    (heq : ((u : ℚ) / v) ^ 2 = ((s : ℚ) / t) ^ 3 - (N : ℚ) ^ 2 * ((s : ℚ) / t)) :
    congruentDupSqrtSub N s t u v < congruentDupSqrtAdd N s t u v := by
  have hsq_add := congruentDupSqrtAdd_sq ht hv heq
  have hsq_sub := congruentDupSqrtSub_sq ht hv heq
  have hden_pos : 0 < congruentDupDen t u := congruentDupDen_pos ht hu
  have hN_int : (0 : ℤ) < (N : ℤ) := Int.natCast_pos.mpr hN
  have hlt_sq :
      (congruentDupSqrtSub N s t u v : ℤ) ^ 2 < (congruentDupSqrtAdd N s t u v : ℤ) ^ 2 := by
    linarith [mul_pos hN_int hden_pos]
  have hlt_nat_sq :
      (congruentDupSqrtSub N s t u v) ^ 2 < (congruentDupSqrtAdd N s t u v) ^ 2 := by
    exact_mod_cast hlt_sq
  nlinarith

private lemma congruentDupSqrtSub_le_congruentDupSqrtAdd {N : ℕ} {s t u v : ℤ}
    (ht : t ≠ 0) (hv : v ≠ 0)
    (heq : ((u : ℚ) / v) ^ 2 = ((s : ℚ) / t) ^ 3 - (N : ℚ) ^ 2 * ((s : ℚ) / t)) :
    congruentDupSqrtSub N s t u v ≤ congruentDupSqrtAdd N s t u v := by
  have hsq_add := congruentDupSqrtAdd_sq ht hv heq
  have hsq_sub := congruentDupSqrtSub_sq ht hv heq
  have hden_nonneg : 0 ≤ congruentDupDen t u := by
    rw [congruentDupDen_def]; exact sq_nonneg _
  have hN_nonneg : (0 : ℤ) ≤ (N : ℤ) := Int.natCast_nonneg N
  have hle_sq :
      (congruentDupSqrtSub N s t u v : ℤ) ^ 2 ≤ (congruentDupSqrtAdd N s t u v : ℤ) ^ 2 := by
    linarith [mul_nonneg hN_nonneg hden_nonneg]
  have hle_nat_sq :
      (congruentDupSqrtSub N s t u v) ^ 2 ≤ (congruentDupSqrtAdd N s t u v) ^ 2 := by
    exact_mod_cast hle_sq
  nlinarith

private lemma sqrt_div_natAbs_tau_eq {N : ℕ} {s t u v : ℤ}
    (ht : t ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0)
    (heq : ((u : ℚ) / v) ^ 2 = ((s : ℚ) / t) ^ 3 - (N : ℚ) ^ 2 * ((s : ℚ) / t)) :
    (congruentDupSqrtAdd N s t u v : ℚ) / ((congruentDupTau t u).natAbs : ℚ) =
        |(((s : ℚ) / t) ^ 2 + 2 * (N : ℚ) * ((s : ℚ) / t) - (N : ℚ) ^ 2) /
          (2 * ((u : ℚ) / v))| ∧
      (congruentDupSqrtSub N s t u v : ℚ) / ((congruentDupTau t u).natAbs : ℚ) =
        |(((s : ℚ) / t) ^ 2 - 2 * (N : ℚ) * ((s : ℚ) / t) - (N : ℚ) ^ 2) /
          (2 * ((u : ℚ) / v))| := by
  have htq : (t : ℚ) ≠ 0 := Int.cast_ne_zero.mpr ht
  have huq : (u : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hu
  have hvq : (v : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hv
  have hcast_abs : ∀ z : ℤ, (z.natAbs : ℚ) = |(z : ℚ)| := fun z ↦ by
    have hz : ((z.natAbs : ℤ) : ℚ) = |(z : ℚ)| := by
      rw [Int.natCast_natAbs, Int.cast_abs]
    simpa only [Int.cast_natCast] using hz
  rw [congruentDupSqrtAdd_eq_natAbs ht hv heq, congruentDupSqrtSub_eq_natAbs ht hv heq,
    hcast_abs, hcast_abs, hcast_abs, ← abs_div, ← abs_div]
  refine ⟨congrArg abs ?_, congrArg abs ?_⟩
  · rw [congruentDupTau_def]
    push_cast
    field_simp [htq, huq, hvq]
  · rw [congruentDupTau_def]
    push_cast
    field_simp [htq, huq, hvq]

/-- Radical quotient formula over $|\tau|$ for `congruentPointAlpha`: for any $(s / t, u / v)$
($t, u, v \neq 0$) on $y^2 = x^3 - N^2 x$,
`congruentPointAlpha N (s / t) (u / v) = (congruentDupSqrtAdd - congruentDupSqrtSub) / |τ|`. -/
theorem congruentPointAlpha_eq_sqrt_sub_div_natAbs_tau {N : ℕ} {s t u v : ℤ}
    (ht : t ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0)
    (heq : ((u : ℚ) / v) ^ 2 = ((s : ℚ) / t) ^ 3 - (N : ℚ) ^ 2 * ((s : ℚ) / t)) :
    congruentPointAlpha N ((s : ℚ) / t) ((u : ℚ) / v) =
      ((congruentDupSqrtAdd N s t u v - congruentDupSqrtSub N s t u v : ℕ) : ℚ) /
        ((congruentDupTau t u).natAbs : ℚ) := by
  obtain ⟨hadd, hsub⟩ := sqrt_div_natAbs_tau_eq ht hu hv heq
  have hle := congruentDupSqrtSub_le_congruentDupSqrtAdd ht hv heq
  rw [Nat.cast_sub hle, sub_div, hadd, hsub, congruentPointAlpha_def]

/-- Radical quotient formula over $|\tau|$ for `congruentPointBeta`: for any $(s / t, u / v)$
($t, u, v \neq 0$) on $y^2 = x^3 - N^2 x$,
`congruentPointBeta N (s / t) (u / v) = (congruentDupSqrtAdd + congruentDupSqrtSub) / |τ|`. -/
theorem congruentPointBeta_eq_sqrt_add_div_natAbs_tau {N : ℕ} {s t u v : ℤ}
    (ht : t ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0)
    (heq : ((u : ℚ) / v) ^ 2 = ((s : ℚ) / t) ^ 3 - (N : ℚ) ^ 2 * ((s : ℚ) / t)) :
    congruentPointBeta N ((s : ℚ) / t) ((u : ℚ) / v) =
      ((congruentDupSqrtAdd N s t u v + congruentDupSqrtSub N s t u v : ℕ) : ℚ) /
        ((congruentDupTau t u).natAbs : ℚ) := by
  obtain ⟨hadd, hsub⟩ := sqrt_div_natAbs_tau_eq ht hu hv heq
  rw [Nat.cast_add, add_div, hadd, hsub, congruentPointBeta_def]

/-- When $u > 0$ (and $t, v \neq 0$), $\tau = 2 u t^2 > 0$ so `congruentPointAlpha` equals the
signed quotient `(congruentDupSqrtAdd - congruentDupSqrtSub) / congruentDupTau t u`. -/
theorem congruentPointAlpha_eq_sqrt_sub_div_tau_of_pos {N : ℕ} {s t u v : ℤ}
    (ht : t ≠ 0) (hu : 0 < u) (hv : v ≠ 0)
    (heq : ((u : ℚ) / v) ^ 2 = ((s : ℚ) / t) ^ 3 - (N : ℚ) ^ 2 * ((s : ℚ) / t)) :
    congruentPointAlpha N ((s : ℚ) / t) ((u : ℚ) / v) =
      ((congruentDupSqrtAdd N s t u v - congruentDupSqrtSub N s t u v : ℕ) : ℚ) /
        (congruentDupTau t u : ℚ) := by
  have htau_pos : 0 < congruentDupTau t u := by
    rw [congruentDupTau_def]
    exact mul_pos (mul_pos two_pos hu) (sq_pos_of_ne_zero ht)
  have htau_cast : ((congruentDupTau t u).natAbs : ℚ) = (congruentDupTau t u : ℚ) := by
    rw [← Int.cast_natCast, Int.natAbs_of_nonneg htau_pos.le]
  rw [congruentPointAlpha_eq_sqrt_sub_div_natAbs_tau ht hu.ne' hv heq, htau_cast]

/-- When $u > 0$ (and $t, v \neq 0$), $\tau = 2 u t^2 > 0$ so `congruentPointBeta` equals the
signed quotient `(congruentDupSqrtAdd + congruentDupSqrtSub) / congruentDupTau t u`. -/
theorem congruentPointBeta_eq_sqrt_add_div_tau_of_pos {N : ℕ} {s t u v : ℤ}
    (ht : t ≠ 0) (hu : 0 < u) (hv : v ≠ 0)
    (heq : ((u : ℚ) / v) ^ 2 = ((s : ℚ) / t) ^ 3 - (N : ℚ) ^ 2 * ((s : ℚ) / t)) :
    congruentPointBeta N ((s : ℚ) / t) ((u : ℚ) / v) =
      ((congruentDupSqrtAdd N s t u v + congruentDupSqrtSub N s t u v : ℕ) : ℚ) /
        (congruentDupTau t u : ℚ) := by
  have htau_pos : 0 < congruentDupTau t u := by
    rw [congruentDupTau_def]; exact mul_pos (mul_pos two_pos hu) (sq_pos_of_ne_zero ht)
  have htau_cast : ((congruentDupTau t u).natAbs : ℚ) = (congruentDupTau t u : ℚ) := by
    rw [← Int.cast_natCast, Int.natAbs_of_nonneg htau_pos.le]
  rw [congruentPointBeta_eq_sqrt_add_div_natAbs_tau ht hu.ne' hv heq, htau_cast]

/-- Counterexample to dividing by signed $\tau = 2 u t^2$ when $u < 0$: at $N = 5$ and the reduced
coordinate representation $(s, t, u, v) = (-4, 1, -6, 1)$ of the non-$2$-torsion rational point
$(-4, -6)$ on `congruentCurve ℚ 5` ($t = v = 1 > 0$), dividing
`congruentDupSqrtAdd - congruentDupSqrtSub` by signed `congruentDupTau 1 (-6) = -12` yields
$-3 / 2 \neq 3 / 2 = \mathrm{congruentPointAlpha}\ 5\ (-4)\ (-6)$. -/
theorem congruentDup_signed_tau_counterexample_five :
    ∃ hns : (congruentCurve ℚ 5).toAffine.Nonsingular (-4) (-6),
      2 • Affine.Point.some (-4) (-6) hns ≠ 0 ∧
        0 < (1 : ℤ) ∧
        Int.gcd (-4) 1 = 1 ∧
        Int.gcd (-6) 1 = 1 ∧
        ((congruentDupSqrtAdd 5 (-4) 1 (-6) 1 -
            congruentDupSqrtSub 5 (-4) 1 (-6) 1 : ℕ) : ℚ) /
          (congruentDupTau 1 (-6) : ℚ) = -3 / 2 ∧
        congruentPointAlpha 5 (-4) (-6) = 3 / 2 ∧
        ((congruentDupSqrtAdd 5 (-4) 1 (-6) 1 -
            congruentDupSqrtSub 5 (-4) 1 (-6) 1 : ℕ) : ℚ) /
          (congruentDupTau 1 (-6) : ℚ) ≠ congruentPointAlpha 5 (-4) (-6) := by
  have hns : (congruentCurve ℚ 5).toAffine.Nonsingular (-4) (-6) := by
    rw [congruentCurve_nonsingular_iff two_ne_zero (by norm_num)]; norm_num
  have hne : 2 • Affine.Point.some (-4) (-6) hns ≠ 0 := by
    rw [ne_eq, two_nsmul_congruentCurve_some_eq_zero_iff two_ne_zero hns]; norm_num
  have heq : ((-6 : ℤ) / (1 : ℤ) : ℚ) ^ 2 =
      ((-4 : ℤ) / (1 : ℤ) : ℚ) ^ 3 - (5 : ℚ) ^ 2 * ((-4 : ℤ) / (1 : ℤ) : ℚ) := by norm_num
  have hrAdd : congruentDupSqrtAdd 5 (-4) 1 (-6) 1 = 49 := by
    rw [congruentDupSqrtAdd_eq_natAbs one_ne_zero one_ne_zero heq]; decide
  have hrSub : congruentDupSqrtSub 5 (-4) 1 (-6) 1 = 31 := by
    rw [congruentDupSqrtSub_eq_natAbs one_ne_zero one_ne_zero heq]; decide
  have hquot :
      ((congruentDupSqrtAdd 5 (-4) 1 (-6) 1 -
          congruentDupSqrtSub 5 (-4) 1 (-6) 1 : ℕ) : ℚ) /
        (congruentDupTau 1 (-6) : ℚ) = -3 / 2 := by
    rw [hrAdd, hrSub, congruentDupTau_def]; norm_num
  have hα : congruentPointAlpha 5 (-4) (-6) = 3 / 2 := by
    rw [congruentPointAlpha_def]; norm_num
  refine ⟨hns, hne, zero_lt_one, by decide, by decide, hquot, hα, ?_⟩
  rw [hquot, hα]; norm_num

/-- Universal evenness and non-coprimality of the unreduced radical numerators and $|\tau|$: for
every $N > 0$ and every $(s / t, u / v)$ ($t, u, v \neq 0$) on $y^2 = x^3 - N^2 x$, all three of
`congruentDupSqrtAdd - congruentDupSqrtSub`, `congruentDupSqrtAdd + congruentDupSqrtSub`, and
`(congruentDupTau t u).natAbs` are even, and neither radical numerator is coprime to
`(congruentDupTau t u).natAbs`. -/
theorem even_and_not_coprime_congruentDupSqrt_tau {N : ℕ} {s t u v : ℤ}
    (hN : 0 < N) (ht : t ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0)
    (heq : ((u : ℚ) / v) ^ 2 = ((s : ℚ) / t) ^ 3 - (N : ℚ) ^ 2 * ((s : ℚ) / t)) :
    Even (congruentDupSqrtAdd N s t u v - congruentDupSqrtSub N s t u v) ∧
      Even (congruentDupSqrtAdd N s t u v + congruentDupSqrtSub N s t u v) ∧
      Even (congruentDupTau t u).natAbs ∧
      ¬ Nat.Coprime (congruentDupSqrtAdd N s t u v - congruentDupSqrtSub N s t u v)
        (congruentDupTau t u).natAbs ∧
      ¬ Nat.Coprime (congruentDupSqrtAdd N s t u v + congruentDupSqrtSub N s t u v)
        (congruentDupTau t u).natAbs := by
  have hlt := congruentDupSqrtSub_lt_congruentDupSqrtAdd hN ht hu hv heq
  set zAdd : ℤ := v * (s ^ 2 + 2 * (N : ℤ) * s * t - (N : ℤ) ^ 2 * t ^ 2)
  set zSub : ℤ := v * (s ^ 2 - 2 * (N : ℤ) * s * t - (N : ℤ) ^ 2 * t ^ 2)
  have hz_diff : Even (zAdd - zSub) := ⟨2 * v * (N : ℤ) * s * t, by dsimp [zAdd, zSub]; ring⟩
  have hpar_z : Even zAdd ↔ Even zSub := by
    refine ⟨fun hAdd ↦ ?_, fun hSub ↦ ?_⟩
    · rw [show zSub = zAdd - (zAdd - zSub) by ring]; exact hAdd.sub hz_diff
    · rw [show zAdd = zSub + (zAdd - zSub) by ring]; exact hSub.add hz_diff
  have hpar_nat :
      Even (congruentDupSqrtAdd N s t u v) ↔ Even (congruentDupSqrtSub N s t u v) := by
    rw [congruentDupSqrtAdd_eq_natAbs ht hv heq, congruentDupSqrtSub_eq_natAbs ht hv heq,
      Int.natAbs_even, Int.natAbs_even]
    exact hpar_z
  have hmod_eq : congruentDupSqrtAdd N s t u v % 2 = congruentDupSqrtSub N s t u v % 2 := by
    rcases Nat.even_or_odd (congruentDupSqrtAdd N s t u v) with he | ho
    · rw [Nat.even_iff.mp he, Nat.even_iff.mp (hpar_nat.mp he)]
    · have ho' : Odd (congruentDupSqrtSub N s t u v) := by
        rcases Nat.even_or_odd (congruentDupSqrtSub N s t u v) with he' | ho'
        · exact absurd (hpar_nat.mpr he') (Nat.not_even_iff_odd.mpr ho)
        · exact ho'
      rw [Nat.odd_iff.mp ho, Nat.odd_iff.mp ho']
  have heven_sub : Even (congruentDupSqrtAdd N s t u v - congruentDupSqrtSub N s t u v) :=
    Nat.even_iff.mpr (by omega)
  have heven_add : Even (congruentDupSqrtAdd N s t u v + congruentDupSqrtSub N s t u v) :=
    Nat.even_iff.mpr (by omega)
  have heven_tau : Even (congruentDupTau t u).natAbs := by
    rw [Int.natAbs_even, congruentDupTau_def]; exact ⟨u * t ^ 2, by ring⟩
  exact ⟨heven_sub, heven_add, heven_tau,
    Nat.not_coprime_of_dvd_of_dvd one_lt_two
      (even_iff_two_dvd.mp heven_sub) (even_iff_two_dvd.mp heven_tau),
    Nat.not_coprime_of_dvd_of_dvd one_lt_two
      (even_iff_two_dvd.mp heven_add) (even_iff_two_dvd.mp heven_tau)⟩

/-- Concrete benchmark at $N = 5$, $(s, t, u, v) = (-4, 1, 6, 1)$ (nonsingular point $(-4, 6)$ on
`congruentCurve ℚ 5` with $u = 6 > 0$ and coprime coordinates): the unreduced radical formulas give
$(18, 12)$ and $(80, 12)$ with $\gcd(18, 12) = 6 \neq 1$ and $\gcd(80, 12) = 4 \neq 1$, so
$(18, 12, 80, 12)$ does not satisfy `Nat.IsCongruentSideRep`, while `congruentDupReducedSides`
below reduces this point to $(3, 2, 20, 3)$. -/
theorem congruentDup_unreduced_counterexample_five :
    ∃ hns : (congruentCurve ℚ 5).toAffine.Nonsingular (-4) 6,
      2 • Affine.Point.some (-4) 6 hns ≠ 0 ∧
        0 < (6 : ℤ) ∧ Int.gcd (-4) 1 = 1 ∧ Int.gcd 6 1 = 1 ∧
        congruentDupSqrtAdd 5 (-4) 1 6 1 - congruentDupSqrtSub 5 (-4) 1 6 1 = 18 ∧
        congruentDupSqrtAdd 5 (-4) 1 6 1 + congruentDupSqrtSub 5 (-4) 1 6 1 = 80 ∧
        (congruentDupTau 1 6).natAbs = 12 ∧ Nat.gcd 18 12 = 6 ∧ Nat.gcd 80 12 = 4 ∧
        ¬ Nat.IsCongruentSideRep 5 18 12 80 12 := by
  have hns := nonsingular_congruentCurve_five_neg_four_six
  have hne : 2 • Affine.Point.some (-4) 6 hns ≠ 0 := by
    rw [ne_eq, two_nsmul_congruentCurve_some_eq_zero_iff two_ne_zero hns]; norm_num
  have heq : ((6 : ℤ) / (1 : ℤ) : ℚ) ^ 2 =
      ((-4 : ℤ) / (1 : ℤ) : ℚ) ^ 3 - (5 : ℚ) ^ 2 * ((-4 : ℤ) / (1 : ℤ) : ℚ) := by norm_num
  have hrAdd : congruentDupSqrtAdd 5 (-4) 1 6 1 = 49 := by
    rw [congruentDupSqrtAdd_eq_natAbs one_ne_zero one_ne_zero heq]; decide
  have hrSub : congruentDupSqrtSub 5 (-4) 1 6 1 = 31 := by
    rw [congruentDupSqrtSub_eq_natAbs one_ne_zero one_ne_zero heq]; decide
  refine ⟨hns, hne, by decide, by decide, by decide,
    by rw [hrAdd, hrSub], by rw [hrAdd, hrSub],
    by rw [congruentDupTau_def]; decide, by decide, by decide,
    fun hrep ↦ absurd hrep.coprime_left.gcd_eq_one (by decide)⟩

/-- Repaired $\gcd$-reduced side tuple $(\alpha_1, \alpha_2, \beta_1, \beta_2)$ from cleared
integer duplication coordinates $(s, t, u, v)$, dividing
$(\sqrt{s' + N t'} - \sqrt{s' - N t'},\, |\tau|)$ and
$(\sqrt{s' + N t'} + \sqrt{s' - N t'},\, |\tau|)$ by their respective greatest common divisors. -/
def congruentDupReducedSides (N : ℕ) (s t u v : ℤ) : ℕ × ℕ × ℕ × ℕ :=
  let rAdd := congruentDupSqrtAdd N s t u v
  let rSub := congruentDupSqrtSub N s t u v
  let tau := (congruentDupTau t u).natAbs
  let g₁ := Nat.gcd (rAdd - rSub) tau
  let g₂ := Nat.gcd (rAdd + rSub) tau
  ((rAdd - rSub) / g₁, tau / g₁, (rAdd + rSub) / g₂, tau / g₂)

/-- Defining formula for `congruentDupReducedSides`. -/
theorem congruentDupReducedSides_def (N : ℕ) (s t u v : ℤ) :
    congruentDupReducedSides N s t u v =
      let rAdd := congruentDupSqrtAdd N s t u v
      let rSub := congruentDupSqrtSub N s t u v
      let tau := (congruentDupTau t u).natAbs
      let g₁ := Nat.gcd (rAdd - rSub) tau
      let g₂ := Nat.gcd (rAdd + rSub) tau
      ((rAdd - rSub) / g₁, tau / g₁, (rAdd + rSub) / g₂, tau / g₂) :=
  rfl

private lemma rat_num_den_eq_div_gcd {q : ℚ} {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hq : q = (a : ℚ) / b) :
    q.num.natAbs = a / Nat.gcd a b ∧ q.den = b / Nat.gcd a b := by
  set g := Nat.gcd a b
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left b ha
  have ha_mul : a / g * g = a := Nat.div_mul_cancel (Nat.gcd_dvd_left a b)
  have hb_mul : b / g * g = b := Nat.div_mul_cancel (Nat.gcd_dvd_right a b)
  have hb_div_pos : 0 < b / g :=
    Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, zero_mul] at hb_mul; omega
  have hcop : Nat.Coprime (a / g) (b / g) := by
    rw [Nat.coprime_iff_gcd_eq_one]
    apply Nat.eq_of_mul_eq_mul_right hg_pos
    rw [← Nat.gcd_mul_right, one_mul, ha_mul, hb_mul]
  have hg_rat_ne : (g : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hg_pos.ne'
  have ha_q : (a : ℚ) = ((a / g : ℕ) : ℚ) * g := by exact_mod_cast ha_mul.symm
  have hb_q : (b : ℚ) = ((b / g : ℕ) : ℚ) * g := by exact_mod_cast hb_mul.symm
  rw [hq, ha_q, hb_q, mul_div_mul_right _ _ hg_rat_ne]
  exact rat_num_natAbs_and_den_of_coprime hb_div_pos hcop

/-- For $N > 0$ and any $(s / t, u / v)$ ($t, u, v \neq 0$) on $y^2 = x^3 - N^2 x$,
`congruentDupReducedSides N s t u v` coincides with
`congruentPointReducedSides N ((s : ℚ) / t) ((u : ℚ) / v)` and forms a certified reduced side
representation `Nat.IsCongruentSideRep` of area $N$. -/
theorem congruentDupReducedSides_eq_and_isCongruentSideRep {N : ℕ} {s t u v : ℤ}
    (hN : 0 < N) (ht : t ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0)
    (heq : ((u : ℚ) / v) ^ 2 = ((s : ℚ) / t) ^ 3 - (N : ℚ) ^ 2 * ((s : ℚ) / t)) :
    let d := congruentDupReducedSides N s t u v
    d = congruentPointReducedSides N ((s : ℚ) / t) ((u : ℚ) / v) ∧
      Nat.IsCongruentSideRep N d.1 d.2.1 d.2.2.1 d.2.2.2 ∧
      (d.1 : ℚ) / d.2.1 = congruentPointAlpha N ((s : ℚ) / t) ((u : ℚ) / v) ∧
      (d.2.2.1 : ℚ) / d.2.2.2 = congruentPointBeta N ((s : ℚ) / t) ((u : ℚ) / v) := by
  have hlt := congruentDupSqrtSub_lt_congruentDupSqrtAdd hN ht hu hv heq
  have hsub_pos : 0 < congruentDupSqrtAdd N s t u v - congruentDupSqrtSub N s t u v :=
    Nat.sub_pos_of_lt hlt
  have hadd_pos : 0 < congruentDupSqrtAdd N s t u v + congruentDupSqrtSub N s t u v := by omega
  have htau_pos : 0 < (congruentDupTau t u).natAbs := Int.natAbs_pos.mpr <| by
    rw [congruentDupTau_def]; exact mul_ne_zero (mul_ne_zero two_ne_zero hu) (pow_ne_zero 2 ht)
  obtain ⟨hα_num, hα_den⟩ := rat_num_den_eq_div_gcd hsub_pos htau_pos
    (congruentPointAlpha_eq_sqrt_sub_div_natAbs_tau ht hu hv heq)
  obtain ⟨hβ_num, hβ_den⟩ := rat_num_den_eq_div_gcd hadd_pos htau_pos
    (congruentPointBeta_eq_sqrt_add_div_natAbs_tau ht hu hv heq)
  have hd_eq : congruentDupReducedSides N s t u v =
      congruentPointReducedSides N ((s : ℚ) / t) ((u : ℚ) / v) := by
    rw [congruentDupReducedSides_def, congruentPointReducedSides_def,
      hα_num, hα_den, hβ_num, hβ_den]
  have hy_ne : ((u : ℚ) / v) ≠ 0 :=
    div_ne_zero (Int.cast_ne_zero.mpr hu) (Int.cast_ne_zero.mpr hv)
  have hrep := isCongruentSideRep_congruentPointReducedSides hN heq hy_ne
  dsimp only
  rw [hd_eq]
  exact ⟨rfl, hrep.1, hrep.2.1, hrep.2.2.1⟩

end Papers.arxiv_2106_07373

end
