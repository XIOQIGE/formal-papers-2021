module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jing-Yu Ma, Quan-Lin Li, "Sensitivity-Based
   Optimization for Blockchain Selfish Mining", arXiv:2111.07070 (v1),
   https://arxiv.org/abs/2111.07070. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_07070.CertificateEngine

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Certified Benchmark Witnesses and Monotonicity Regimes

Exact rational stationary and Poisson-potential tables and degree-6 Bernstein polynomial weight
certificates for four intended-domain parameter families of Jing-Yu Ma and Quan-Lin Li,
*Sensitivity-Based Optimization for Blockchain Selfish Mining*, `arXiv:2111.07070v1`:

1. **`counterexampleAParams` (`m = 5`, `λ₁ = 11/10 > λ₂ = 1`, `μ = 1/2`)**:
   Honest-majority regime exhibiting non-monotone `unitAvgProfit` (`η_unit(1/2) < η_unit(0) <
   η_unit(1)`), refuting Eqs. (13)–(16) and Theorems 2–4.
2. **`counterexampleBParams` (`m = 5`, `λ₁ = 11/10 > λ₂ = 1`, `μ = 1/10`)**:
   Honest-majority regime with strictly negative derivative `correctedABar < 0` across all
   `p ∈ (0, 1)` (strictly decreasing on `[0, 1]`, unique global maximizer `p* = 0`), witnessing
   Repaired Theorem 3 and refuting Theorem 2 at large block rewards.
3. **`strictMonoParams` (`m = 5`, `λ₁ = 2 > λ₂ = 1`, `μ = 2`)**:
   Honest-majority regime with strictly positive derivative `0 < correctedABar` across all
   `p ∈ (0, 1)` (strictly increasing on `[0, 1]`, unique global maximizer `p* = 1`), witnessing
   Repaired Theorem 2.
4. **`interiorMaxParams` (`m = 7`, `α₁ = 7/6 > α₂ = 1/6`, `λ₁ = 1/3`, `λ₂ = 1`, `μ = 15`)**:
   Regime achieving a strictly interior global maximizer `p* ∈ (0, 1)` where
   `unitAvgProfit 0 < unitAvgProfit (1/100)` and `unitAvgProfit 1 < unitAvgProfit (1/100)`.

## Main declarations

* `Papers.arxiv_2111_07070.counterexampleAParams`,
  `Papers.arxiv_2111_07070.isHonestMajority_counterexampleAParams`.
* `Papers.arxiv_2111_07070.counterexampleBParams`,
  `Papers.arxiv_2111_07070.isHonestMajority_counterexampleBParams`.
* `Papers.arxiv_2111_07070.strictMonoParams`,
  `Papers.arxiv_2111_07070.isHonestMajority_strictMonoParams`.
* `Papers.arxiv_2111_07070.interiorMaxParams`.
* Certified stationary distributions, unit performance potentials, unit average profits, and global
  derivative sign theorems for each regime.

## Source correspondence

* Exact rational and Bernstein-polynomial witnesses supporting Section 4 of
  Jing-Yu Ma and Quan-Lin Li, *Sensitivity-Based Optimization for Blockchain Selfish Mining*,
  `arXiv:2111.07070v1`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2111_07070


/-! ### 1. Parameter families -/

/-- Honest-majority parameter family `counterexampleAParams` (`m = 5`, `α₁ = 6/5`, `α̃₂ = 4/5`,
`τ = 1/9`, `γ = 1/10`, `μ = 1/2`, `c_P = c_A = 1/2`) parameterized by block reward `rB` and
transaction fee `rF`. -/
noncomputable def counterexampleAParams (rB rF : ℝ) (hrB : 0 ≤ rB) (hrF : 0 ≤ rF) :
    SelfishMiningParams where
  m := 5
  hm := by decide
  alpha1 := 6 / 5
  alpha2Tilde := 4 / 5
  tau := 1 / 9
  gamma := 1 / 10
  mu := 1 / 2
  rB := rB
  rF := rF
  cP := 1 / 2
  cA := 1 / 2
  halpha1 := by norm_num
  halpha2Tilde := by norm_num
  htau := by norm_num
  hgamma_nonneg := by norm_num
  hgamma_lt := by norm_num
  hmu := by norm_num
  hrB := hrB
  hrF := hrF
  hcP := by norm_num
  hcA := by norm_num

/-- `counterexampleAParams` satisfies the honest-majority condition (`α₂ = 8/9 < 6/5 = α₁` and
`λ₂ = 1 < 11/10 = λ₁`). -/
theorem isHonestMajority_counterexampleAParams (rB rF : ℝ) (hrB : 0 ≤ rB) (hrF : 0 ≤ rF) :
    (counterexampleAParams rB rF hrB hrF).IsHonestMajority := by
  simp only [SelfishMiningParams.isHonestMajority_iff, SelfishMiningParams.alpha2_def,
    SelfishMiningParams.lambda1_def, SelfishMiningParams.lambda2_def, counterexampleAParams]
  norm_num

/-- Total cost rate of `counterexampleAParams` equals `19/20`. -/
theorem costRate_counterexampleAParams (rB rF : ℝ) (hrB : 0 ≤ rB) (hrF : 0 ≤ rF) :
    (counterexampleAParams rB rF hrB hrF).costRate = 19 / 20 := by
  simp only [SelfishMiningParams.costRate_def, counterexampleAParams]
  norm_num

/-- Honest-majority strictly-decreasing parameter family `counterexampleBParams` (`m = 5`,
`α₁ = 6/5`, `α̃₂ = 4/5`, `τ = 1/9`, `γ = 1/10`, `μ = 1/10`, `c_P = c_A = 1/2`). -/
noncomputable def counterexampleBParams (rB rF : ℝ) (hrB : 0 ≤ rB) (hrF : 0 ≤ rF) :
    SelfishMiningParams where
  m := 5
  hm := by decide
  alpha1 := 6 / 5
  alpha2Tilde := 4 / 5
  tau := 1 / 9
  gamma := 1 / 10
  mu := 1 / 10
  rB := rB
  rF := rF
  cP := 1 / 2
  cA := 1 / 2
  halpha1 := by norm_num
  halpha2Tilde := by norm_num
  htau := by norm_num
  hgamma_nonneg := by norm_num
  hgamma_lt := by norm_num
  hmu := by norm_num
  hrB := hrB
  hrF := hrF
  hcP := by norm_num
  hcA := by norm_num

/-- `counterexampleBParams` satisfies the honest-majority condition (`α₂ = 8/9 < 6/5 = α₁` and
`λ₂ = 1 < 11/10 = λ₁`). -/
theorem isHonestMajority_counterexampleBParams (rB rF : ℝ) (hrB : 0 ≤ rB) (hrF : 0 ≤ rF) :
    (counterexampleBParams rB rF hrB hrF).IsHonestMajority := by
  simp only [SelfishMiningParams.isHonestMajority_iff, SelfishMiningParams.alpha2_def,
    SelfishMiningParams.lambda1_def, SelfishMiningParams.lambda2_def, counterexampleBParams]
  norm_num

/-- Total cost rate of `counterexampleBParams` equals `19/20`. -/
theorem costRate_counterexampleBParams (rB rF : ℝ) (hrB : 0 ≤ rB) (hrF : 0 ≤ rF) :
    (counterexampleBParams rB rF hrB hrF).costRate = 19 / 20 := by
  simp only [SelfishMiningParams.costRate_def, counterexampleBParams]
  norm_num

/-- Honest-majority strictly-increasing parameter witness `strictMonoParams` (`m = 5`,
`α₁ = 21/10`, `α̃₂ = 4/5`, `τ = 1/9`, `γ = 1/10`, `μ = 2`, `r_B = 1`, `r_F = 0`). -/
noncomputable def strictMonoParams : SelfishMiningParams where
  m := 5
  hm := by decide
  alpha1 := 21 / 10
  alpha2Tilde := 4 / 5
  tau := 1 / 9
  gamma := 1 / 10
  mu := 2
  rB := 1
  rF := 0
  cP := 1 / 2
  cA := 1 / 2
  halpha1 := by norm_num
  halpha2Tilde := by norm_num
  htau := by norm_num
  hgamma_nonneg := by norm_num
  hgamma_lt := by norm_num
  hmu := by norm_num
  hrB := by norm_num
  hrF := by norm_num
  hcP := by norm_num
  hcA := by norm_num

/-- `strictMonoParams` satisfies the honest-majority condition (`α₂ = 8/9 < 21/10 = α₁` and
`λ₂ = 1 < 2 = λ₁`). -/
theorem isHonestMajority_strictMonoParams : strictMonoParams.IsHonestMajority := by
  simp only [SelfishMiningParams.isHonestMajority_iff, SelfishMiningParams.alpha2_def,
    SelfishMiningParams.lambda1_def, SelfishMiningParams.lambda2_def, strictMonoParams]
  norm_num

/-- Parameter witness `interiorMaxParams` (`m = 7`, `α₁ = 7/6`, `α̃₂ = 1/6`, `τ = 0`, `γ = 5/6`,
`μ = 15`, `r_B = 1`, `r_F = 0`, `c_P = c_A = 1/2`) exhibiting an interior global maximizer in
`(0, 1)`. -/
noncomputable def interiorMaxParams : SelfishMiningParams where
  m := 7
  hm := by decide
  alpha1 := 7 / 6
  alpha2Tilde := 1 / 6
  tau := 0
  gamma := 5 / 6
  mu := 15
  rB := 1
  rF := 0
  cP := 1 / 2
  cA := 1 / 2
  halpha1 := by norm_num
  halpha2Tilde := by norm_num
  htau := by norm_num
  hgamma_nonneg := by norm_num
  hgamma_lt := by norm_num
  hmu := by norm_num
  hrB := by norm_num
  hrF := by norm_num
  hcP := by norm_num
  hcA := by norm_num

/-! ### 2. Exact rational and polynomial witness tables -/

/-- Unnormalized stationary weights for `counterexampleAParams` at `p = 0`. -/
def wA0Table (n1 n2 : ℕ) : ℚ :=
  match n1, n2 with
  | 0, 0 => 387306079856640
  | 0, 1 => 184431466598400
  | 0, 2 => 87824507904000
  | 0, 3 => 41821194240000
  | 0, 4 => 19914854400000
  | 0, 5 => 12446784000000
  | 1, 0 => 202874613258240
  | 1, 1 => 193213917388800
  | 1, 2 => 138009940992000
  | 1, 3 => 87625359360000
  | 1, 4 => 52157952000000
  | 1, 5 => 41155884000000
  | 2, 0 => 148774716389376
  | 2, 1 => 172052393103360
  | 2, 2 => 154220632473600
  | 2, 3 => 119337394176000
  | 2, 4 => 84148162560000
  | 2, 5 => 80887271850000
  | 3, 1 => 126171754942464
  | 3, 2 => 140864024125440
  | 3, 3 => 129588170342400
  | 3, 4 => 105786261504000
  | 3, 5 => 121726412836875
  | 4, 2 => 103300284358656
  | 4, 3 => 117070129397760
  | 4, 4 => 111159531929600
  | 4, 5 => 222780532772875
  | 5, 3 => 85851428225024
  | 5, 4 => 99108053975040
  | 5, 5 => 312878763659275
  | 6, 4 => 72679239581696
  | 6, 5 => 378950799642635
  | 7, 5 => 833691759213797
  | _, _ => 0
/-- Unit-reward Poisson potential for `counterexampleAParams` at `p = 0`. -/
def aA0Table (n1 n2 : ℕ) : ℚ :=
  match n1, n2 with
  | 0, 0 => 837494405957932227920806693750 / 80180814716208916410821653650627
  | 0, 1 => (12451383650649810170698889509111579703125 :
              ℚ) / 32091721465201788068790606396625579370046
  | 0, 2 => 8950228014048839384625004337547495259375 / 9169063275771939448225887541893022677156
  | 0, 3 => 1534754925635182745622322589276357759375 / 873244121502089471259608337323145016872
  | 0, 4 => 221694060953048907525258845158430681875 / 83166106809722806786629365459347144464
  | 0, 5 => 9160201368163470679951947591868025 / 2565786070918685325146292916820064
  | 1, 0 => (-3532404546256228326253932730525292631250 :
              ℚ) / 16045860732600894034395303198312789685023
  | 1, 1 => -78033731830564790337807367948113640625 / 2292265818942984862056471885473255669289
  | 1, 2 => 1529822636659296169391309978578175000 / 4042796858805969774350038598718263967
  | 1, 3 => 603290575470498963044947412213721875 / 577542408400852824907148371245466281
  | 1, 4 => 484165703287271220415408871649087875 / 247518175028936924960206444819485549
  | 1, 5 => 485588561641226139668974087493675 / 160361629432417832821643307301254
  | 2, 0 => -12943882767072108652292076028427871875 / 46780935080469078817479018070882768761
  | 2, 1 => -4621322949467470232371296705427656250 / 15593645026823026272493006023627589587
  | 2, 2 => -9452743491640387818951874897534375 / 82506058342978974986735481606495183
  | 2, 3 => 81330348209673026277945654700077500 / 247518175028936924960206444819485549
  | 2, 4 => 12896519498030281336536517196684875 / 11786579763282710712390783086642169
  | 2, 5 => 179576808915892504141379671384600 / 80180814716208916410821653650627
  | 3, 1 => -259140816671450986476794121804078125 / 742554525086810774880619334458456647
  | 3, 2 => -100195512556859079051496405207018750 / 247518175028936924960206444819485549
  | 3, 3 => -3002840252115154558566431404043125 / 11786579763282710712390783086642169
  | 3, 4 => 10318713010888414585198420402750 / 62362855890384712763972397283821
  | 3, 5 => 87624122509026226769587129766800 / 80180814716208916410821653650627
  | 4, 2 => -2645881239921164120125872349728125 / 6173922733148086563633267331098279
  | 4, 3 => -3236114708934964873939585820181250 / 6173922733148086563633267331098279
  | 4, 4 => -498291728916254074281984886778125 / 881988961878298080519038190156897
  | 4, 5 => -507377634910571943483222238450000 / 881988961878298080519038190156897
  | 5, 3 => -330240013087465716659098993871875 / 881988961878298080519038190156897
  | 5, 4 => -390687569495944102667330961606250 / 881988961878298080519038190156897
  | 5, 5 => -408033390030550943869693178434375 / 881988961878298080519038190156897
  | 6, 4 => -275574396857189611051654431746875 / 881988961878298080519038190156897
  | 6, 5 => -308689145150529944256164118418750 / 881988961878298080519038190156897
  | 7, 5 => -19031354570046267694785005309375 / 80180814716208916410821653650627
  | _, _ => 0
/-- Unnormalized stationary weights for `counterexampleAParams` at `p = 1/2`. -/
def wAHalfTable (n1 n2 : ℕ) : ℚ :=
  match n1, n2 with
  | 0, 0 => 1692012177287296850442240
  | 0, 1 => 805720084422522309734400
  | 0, 2 => 435524369958120167424000
  | 0, 3 => 117709289177870315520000
  | 0, 4 => 31813321399424409600000
  | 0, 5 => 9941662937320128000000
  | 1, 0 => 886292092864774540707840
  | 1, 1 => 844087707490261467340800
  | 1, 2 => 630078340211520786432000
  | 1, 3 => 410572193679555747840000
  | 1, 4 => 129881486691429580800000
  | 1, 5 => 47422857860479332000000
  | 2, 0 => 649947534767501329852416
  | 2, 1 => 751640006193709020917760
  | 2, 2 => 687964847822086612377600
  | 2, 3 => 542663933747427588096000
  | 2, 4 => 370558686004324392960000
  | 2, 5 => 148402804155430913550000
  | 3, 1 => 551202671208719948673024
  | 3, 2 => 622840001815721534423040
  | 3, 3 => 580843013779948514918400
  | 3, 4 => 470694080183193022464000
  | 3, 5 => 396210727971354392105625
  | 4, 2 => 456749334664862458576896
  | 4, 3 => 521750785629907535708160
  | 4, 4 => 495006797062580885913600
  | 4, 5 => 846216907119155197481625
  | 5, 3 => 382617242795265526185984
  | 5, 4 => 441487961697192619376640
  | 5, 5 => 1247569599571148487824025
  | 6, 4 => 323757838577941254209536
  | 6, 5 => 1541894907369276900741785
  | 7, 5 => 3392168796212409181631927
  | _, _ => 0
/-- Unnormalized stationary weights for `counterexampleAParams` at `p = 1`. -/
def wA1Table (n1 n2 : ℕ) : ℚ :=
  match n1, n2 with
  | 0, 0 => 24400283030968320
  | 0, 1 => 11619182395699200
  | 0, 2 => 7261988997312000
  | 0, 3 => 0
  | 0, 4 => 0
  | 0, 5 => 0
  | 1, 0 => 12781100635269120
  | 1, 1 => 12172476795494400
  | 1, 2 => 9600316520256000
  | 1, 3 => 6000197825160000
  | 1, 4 => 0
  | 1, 5 => 0
  | 2, 0 => 9372807132530688
  | 2, 1 => 10839300765511680
  | 2, 2 => 10190309017996800
  | 2, 3 => 7995488869368000
  | 2, 4 => 4997180543355000
  | 2, 5 => 0
  | 3, 1 => 7948820561375232
  | 3, 2 => 9122933562462720
  | 3, 3 => 8532367294651200
  | 3, 4 => 6680602805877000
  | 3, 5 => 4175376753673125
  | 4, 2 => 6690151279139328
  | 4, 3 => 7655121572978880
  | 4, 4 => 7144659361639800
  | 4, 5 => 10670521627891125
  | 5, 3 => 5613755820184512
  | 5, 4 => 6415657675232520
  | 5, 5 => 16502937696284325
  | 6, 4 => 4704815628503848
  | 6, 5 => 20780042813106005
  | 7, 5 => 45716094188833211
  | _, _ => 0
/-- Unnormalized stationary weights for `counterexampleBParams` at `p = 0`. -/
def wB0Table (n1 n2 : ℕ) : ℚ :=
  match n1, n2 with
  | 0, 0 => 302582874888
  | 0, 1 => 144087083280
  | 0, 2 => 68612896800
  | 0, 3 => 32672808000
  | 0, 4 => 15558480000
  | 0, 5 => 12965400000
  | 1, 0 => 158495791608
  | 1, 1 => 150948372960
  | 1, 2 => 107820266400
  | 1, 3 => 68457312000
  | 1, 4 => 40748400000
  | 1, 5 => 45841950000
  | 2, 0 => 158495791608
  | 2, 1 => 154542381840
  | 2, 2 => 130068892800
  | 2, 3 => 97796160000
  | 2, 4 => 67914000000
  | 2, 5 => 98616787500
  | 3, 1 => 154542381840
  | 3, 2 => 141722935200
  | 3, 3 => 118713672000
  | 3, 4 => 92104320000
  | 3, 5 => 167152321875
  | 4, 2 => 141722935200
  | 4, 3 => 129670464000
  | 4, 4 => 109992960000
  | 4, 5 => 267145921875
  | 5, 3 => 129670464000
  | 5, 4 => 119363200000
  | 5, 5 => 375657921875
  | 6, 4 => 119363200000
  | 6, 5 => 484169921875
  | 7, 5 => 5325869140625
  | _, _ => 0
/-- Unit-reward Poisson potential for `counterexampleBParams` at `p = 0`. -/
def aB0Table (n1 n2 : ℕ) : ℚ :=
  match n1, n2 with
  | 0, 0 => 117455916504845701778843750 / 1042062895848197857328006411
  | 0, 1 => 2664056873276740686141049231568909375 / 11261085244280793818005351351359818106
  | 0, 2 => 459023666688400338349242297311811875 / 1072484308979123220762414414415220772
  | 0, 3 => 23463296309443291254779931722387125 / 34047120919972165738489346489372088
  | 0, 4 => 1409858659618543504687414652816425 / 1389678404896823091366912101607024
  | 0, 5 => 3736964286213080124693612466825 / 2701027026038528846194192617312
  | 1, 0 => 86009163455818605103467407692281250 / 5630542622140396909002675675679909053
  | 1, 1 => 20834129867627941852075843812690625 / 268121077244780805190603603603805193
  | 1, 2 => 2627038200744504126385358645816875 / 12767670344989562151933504933514533
  | 1, 3 => 496723452648606382221548535249125 / 1215968604284720204946048088906146
  | 1, 4 => 11484917493147414028006370970325 / 16543790534485989182939429781036
  | 1, 5 => 238517850691821086781128787995 / 225085585503210737182849384776
  | 2, 0 => -1232158358633697622886914619046875 / 46814791264961727890422851422886621
  | 2, 1 => -100223861918645345558322057893750 / 4255890114996520717311168311171511
  | 2, 2 => 7418043844203058483669624958125 / 202661434047453367491008014817691
  | 2, 3 => 1581909932807966915898124015250 / 9650544478450160356714667372271
  | 2, 4 => 24758707484900444292101122750 / 65649962438436465011664403893
  | 2, 5 => 13249593028021249024790527705 / 18757132125267561431904115398
  | 3, 1 => -6695847487695223436532909021875 / 106155989262951763923861341094981
  | 3, 2 => -617448753430011194604834203750 / 9650544478450160356714667372271
  | 3, 3 => -6779533409912815328439857875 / 459549737069055255081650827251
  | 3, 4 => 871993380410357172173101850 / 9378566062633780715952057699
  | 3, 5 => 1003375590191933951349293170 / 3126188687544593571984019233
  | 4, 2 => -67575527957837117912045640625 / 722149586822801115128308442823
  | 4, 3 => -6402886160821050913323906250 / 65649962438436465011664403893
  | 4, 4 => -309867783249141720705765625 / 3126188687544593571984019233
  | 4, 5 => -103683257019030823289312500 / 1042062895848197857328006411
  | 5, 3 => -927650568341117775249484375 / 11462691854330176430608070521
  | 5, 4 => -87135427707720335018906250 / 1042062895848197857328006411
  | 5, 5 => -87887601767325357213015625 / 1042062895848197857328006411
  | 6, 4 => -777215756420113336427609375 / 11462691854330176430608070521
  | 6, 5 => -6553813319601808285156250 / 94732990531654350666182401
  | 7, 5 => -56296291263914425060421875 / 1042062895848197857328006411
  | _, _ => 0
/-- Degree-6 polynomial stationary weights for `counterexampleBParams` on `[0, 1]`. -/
def wPolyAntiTable (n1 n2 : ℕ) : Fin 7 → ℚ :=
  match n1, n2 with
  | 0, 0 =>
    ![747570025601664552, -1922322922975708848, 2059631703188259480, -1176932401821862560,
      378299700585598680, -64851377243245488, 4632241231660392]
  | 0, 1 =>
    ![355985726476983120, -915391868083670880, 980777001518218800, -560444000867553600,
      180142714564570800, -30881608211069280, 2205829157933520]
  | 0, 2 =>
    ![169517012608087200, -363250741303044000, 311357778259752000, -133439047825608000,
      28594081676916000, -2450921286592800, 0]
  | 0, 3 =>
    ![80722386956232000, -219103621738344000, 227340599999184000, -114376326707664000,
      28140207364584000, -2723245873992000, 0]
  | 0, 4 =>
    ![38439231883920000, -126300333332880000, 158463772256160000, -94809300798240000,
      27232458739920000, -3025828748880000, 0]
  | 0, 5 =>
    ![32032693236600000, -137282971014000000, 237303421324200000, -211060894212000000,
      101701466281800000, -25215239574000000, 2521523957400000]
  | 1, 0 =>
    ![391584299124681432, -1006931054892037968, 1078854701670040680, -616488400954308960,
      198156986021027880, -33969769032176208, 2426412073726872]
  | 1, 1 =>
    ![372937427737791840, -958981957040036160, 1027480668257181600, -587131810432675200,
      188720939067645600, -32352160983024960, 2310868641644640]
  | 1, 2 =>
    ![266383876955565600, -646932272606373600, 652368678258528000, -349483220495640000,
      104844966148692000, -16689606856322400, 1100413638878400]
  | 1, 3 =>
    ![169132620289248000, -350346142027728000, 279586576396512000, -106509171960576000,
      19019494992960000, -1222681820976000, 0]
  | 1, 4 =>
    ![100674178743600000, -270382080054240000, 267094759932000000, -119047950141120000,
      23019626876400000, -1358535356640000, 0]
  | 1, 5 =>
    ![113258451086550000, -435056272427700000, 665425502869050000, -515258078088600000,
      211615991606250000, -43429104803700000, 3443509758150000]
  | 2, 0 =>
    ![391584299124681432, -1006931054892037968, 1078854701670040680, -616488400954308960,
      198156986021027880, -33969769032176208, 2426412073726872]
  | 2, 1 =>
    ![381816890302977360, -981814860779084640, 1051944493691876400, -601111139252500800,
      193214294759732400, -33122450530239840, 2365889323588560]
  | 2, 2 =>
    ![321351978549571200, -806400171736236000, 842642876083932000, -469306038951288000,
      146925598820616000, -24514770510568800, 1703021107788000]
  | 2, 3 =>
    ![241618028984640000, -567514727603208000, 547708623866712000, -279269584813296000,
      79927163482320000, -12314152625544000, 810962432280000]
  | 2, 4 =>
    ![167790297906000000, -339963689308320000, 255021685435440000, -86048958607920000,
      13240328713920000, -901069369200000, 0]
  | 2, 5 =>
    ![243645495084337500, -821929905737325000, 1105794523249762500, -756545441617350000,
      276722398407262500, -51594511139325000, 3907441752637500]
  | 3, 1 =>
    ![381816890302977360, -981814860779084640, 1051944493691876400, -601111139252500800,
      193214294759732400, -33122450530239840, 2365889323588560]
  | 3, 2 =>
    ![350144793670240800, -889930976042354400, 942310313040096000, -532070372428056000,
      168967834982100000, -28613665758031200, 2018672639121600]
  | 3, 3 =>
    ![293297440739688000, -721046274478992000, 735614190139752000, -399650912248896000,
      122327483244120000, -20075825545776000, 1386062530776000]
  | 3, 4 =>
    ![227555604017280000, -521431587008640000, 483875259104160000, -235383222246480000,
      65186592775920000, -10031905643760000, 660029776560000]
  | 3, 5 =>
    ![412971373841709375, -1187962069433081250, 1416874362232415625, -889652673354637500,
      307984359186590625, -55654889914181250, 4131846420384375]
  | 4, 2 =>
    ![350144793670240800, -889930976042354400, 942310313040096000, -532070372428056000,
      168967834982100000, -28613665758031200, 2018672639121600]
  | 4, 3 =>
    ![320367608801856000, -801467560937736000, 834040915330392000, -462707798048496000,
      144537174547920000, -24141463742088000, 1687305439512000]
  | 4, 4 =>
    ![271751796771840000, -654782050784400000, 650620809688080000, -343633020247440000,
      102972584095920000, -16750742833440000, 1149208663680000]
  | 4, 5 =>
    ![660018461816109375, -1783218479237081250, 2008347825585215625, -1202046328125037500,
      401595799273790625, -70882837944581250, 5176581569184375]
  | 5, 3 =>
    ![320367608801856000, -801467560937736000, 834040915330392000, -462707798048496000,
      144537174547920000, -24141463742088000, 1687305439512000]
  | 5, 4 =>
    ![294902183452800000, -724632293714560000, 737963717136800000, -400335295390800000,
      122765246215920000, -20270133742320000, 1405445223600000]
  | 5, 5 =>
    ![928111355864109375, -2441975109886681250, 2679223932073215625, -1565987505753037500,
      513200568560990625, -89310232255781250, 6454259045184375]
  | 6, 4 =>
    ![294902183452800000, -724632293714560000, 737963717136800000, -400335295390800000,
      122765246215920000, -20270133742320000, 1405445223600000]
  | 6, 5 =>
    ![1196204249912109375, -3100731740536281250, 3350100038561215625, -1929928683381037500,
      624805337848190625, -107737626566981250, 7731936521184375]
  | 7, 5 =>
    ![13158246749033203125, -34108049145899093750, 36851100424173371875, -21229215517191412500,
      6872858716330096875, -1185113892236793750, 85051301733028125]
  | _, _ => ![0, 0, 0, 0, 0, 0, 0]
/-- Degree-6 polynomial stationary weights for `strictMonoParams` on `[0, 1]`. -/
def wPolyMonoTable (n1 n2 : ℕ) : Fin 7 → ℚ :=
  match n1, n2 with
  | 0, 0 => ![1377495072, 2754990144, 2295825120, 1020366720, 255091680, 34012224, 1889568]
  | 0, 1 => ![459165024, 918330048, 765275040, 340122240, 85030560, 11337408, 629856]
  | 0, 2 => ![153055008, 255091680, 170061120, 56687040, 9447840, 629856, 0]
  | 0, 3 => ![51018336, 17006112, -34012224, -26453952, -6928416, -629856, 0]
  | 0, 4 => ![17006112, -17006112, -11337408, 6298560, 4408992, 629856, 0]
  | 0, 5 => ![4251528, -8503056, 1417176, 4408992, -472392, -944784, -157464]
  | 1, 0 => ![918330048, 1836660096, 1530550080, 680244480, 170061120, 22674816, 1259712]
  | 1, 1 => ![612220032, 1224440064, 1020366720, 453496320, 113374080, 15116544, 839808]
  | 1, 2 => ![306110016, 578207808, 453496320, 188956800, 44089920, 5458752, 279936]
  | 1, 3 => ![136048896, 158723712, 75582720, 20155392, 3359232, 279936, 0]
  | 1, 4 => ![56687040, -22674816, -27713664, -5038848, -979776, -279936, 0]
  | 1, 5 => ![16297524, -24091992, -551124, 7873200, 778572, -297432, -8748]
  | 2, 0 => ![612220032, 1224440064, 1020366720, 453496320, 113374080, 15116544, 839808]
  | 2, 1 => ![612220032, 1224440064, 1020366720, 453496320, 113374080, 15116544, 839808]
  | 2, 2 => ![408146688, 793618560, 642453120, 277136640, 67184640, 8678016, 466560]
  | 2, 3 => ![226748160, 370355328, 264539520, 105815808, 24634368, 3079296, 155520]
  | 2, 4 => ![113374080, 70543872, 46189440, 16516224, 2052864, 155520, 0]
  | 2, 5 => ![36492282, -22753548, -6364170, -3481704, -3226554, -623052, -43254]
  | 3, 1 => ![408146688, 816293376, 680244480, 302330880, 75582720, 10077696, 559872]
  | 3, 2 => ![408146688, 801176832, 655050240, 285534720, 69984000, 9144576, 497664]
  | 3, 3 => ![287214336, 513962496, 394709760, 165722112, 39750912, 5101056, 269568]
  | 3, 4 => ![171320832, 218350080, 162362880, 66251520, 14618880, 1804032, 89856]
  | 3, 5 => ![61076349, 43210746, 37408635, 14822028, 2041443, 139482, 837]
  | 4, 2 => ![272097792, 534117888, 436700160, 190356480, 46656000, 6096384, 331776]
  | 4, 3 => ![282175488, 520680960, 408706560, 173933568, 42052608, 5432832, 290304]
  | 4, 4 => ![208272384, 319127040, 244477440, 102145536, 23763456, 3013632, 156672]
  | 4, 5 => ![165212541, 202774266, 159647355, 65894796, 13923171, 1646298, 79173]
  | 5, 3 => ![188116992, 347120640, 272471040, 115955712, 28035072, 3621888, 193536]
  | 5, 4 => ![201553920, 328458240, 253808640, 106748928, 25187328, 3216384, 168960]
  | 5, 5 => ![265989501, 367003386, 286551675, 119269260, 26516835, 3254490, 163653]
  | 6, 4 => ![134369280, 218972160, 169205760, 71165952, 16791552, 2144256, 112640]
  | 6, 5 => ![333174141, 476489466, 371154555, 154852236, 34912611, 4326618, 219973]
  | 7, 5 => ![333174141, 476489466, 371154555, 154852236, 34912611, 4326618, 219973]
  | _, _ => ![0, 0, 0, 0, 0, 0, 0]
/-- Unnormalized stationary weights for `interiorMaxParams` at `p = 0`. -/
def wC0Table (n1 n2 : ℕ) : ℚ :=
  match n1, n2 with
  | 0, 0 => 29298092631058305515520
  | 0, 1 => 21973569473293729136640
  | 0, 2 => 16480177104970296852480
  | 0, 3 => 12360132828727722639360
  | 0, 4 => 9270099621545791979520
  | 0, 5 => 6952574716159343984640
  | 0, 6 => 5214431037119507988480
  | 0, 7 => 340071589377359216640
  | 1, 0 => 7324523157764576378880
  | 1, 1 => 10986784736646864568320
  | 1, 2 => 12360132828727722639360
  | 1, 3 => 12360132828727722639360
  | 1, 4 => 11587624526932239974400
  | 1, 5 => 10428862074239015976960
  | 1, 6 => 9125254314959138979840
  | 1, 7 => 602518142049016872960
  | 2, 0 => 152594232453428674560
  | 2, 1 => 2861141858501787648000
  | 2, 2 => 5235889601058271395840
  | 2, 3 => 7016950407975634206720
  | 2, 4 => 8159618937714785648640
  | 2, 5 => 8726929721845843230720
  | 2, 6 => 8826510870124167168000
  | 2, 7 => 588740233748293877760
  | 3, 1 => 59607122052120576000
  | 3, 2 => 1353677741803658280960
  | 3, 3 => 2769495908346652262400
  | 3, 4 => 4117026665688685608960
  | 3, 5 => 5269502429727975014400
  | 3, 6 => 6158754539827023052800
  | 3, 7 => 414456605504986152960
  | 4, 2 => 28201619620909547520
  | 4, 3 => 713525191802345226240
  | 4, 4 => 1564400560273930321920
  | 4, 5 => 2490676027637441495040
  | 4, 6 => 3407695655684836884480
  | 4, 7 => 231250947229554278400
  | 5, 3 => 14865108162548858880
  | 5, 4 => 402248971190394224640
  | 5, 5 => 924355735302156042240
  | 5, 6 => 1545190715397826252800
  | 5, 7 => 105800502030935500800
  | 6, 4 => 8380186899799879680
  | 6, 5 => 237374074000388920320
  | 6, 6 => 564328234349748253440
  | 6, 7 => 1798785205080180261120
  | 7, 5 => 4945293208341435840
  | 7, 6 => 144791028493693140240
  | 7, 7 => 2233158290561259681840
  | 8, 6 => 3016479760285273755
  | 8, 7 => 2242207729842115503105
  | 9, 7 => 49826838440935900069
  | _, _ => 0
/-- Unnormalized stationary weights for `interiorMaxParams` at `p = 1/100`. -/
def wCOptTable (n1 n2 : ℕ) : ℚ :=
  match n1, n2 with
  | 0, 0 => 36844257674823313055813815389796307168133120
  | 0, 1 => 27633193256117484791860361542347230376099840
  | 0, 2 => 18755561033563903704882598331909884870656000
  | 0, 3 => 12602718613050858371832877159677004087296000
  | 0, 4 => 8468342597457250987408064516796538945536000
  | 0, 5 => 5690266405983718423665599912870072549376000
  | 0, 6 => 3823550051079557402327337498014505762816000
  | 0, 7 => 246868340254484467063308529763110480773120
  | 1, 0 => 9211064418705828263953453847449076792033280
  | 1, 1 => 13816596628058742395930180771173615188049920
  | 1, 2 => 15051337729435032723168285161357682608701440
  | 1, 3 => 13067133891709492430166907837952500432896000
  | 1, 4 => 10696319062405982693439769410750105255936000
  | 1, 5 => 8474736203920698421534324674841150488576000
  | 1, 6 => 6559619135005437039430832982419168034816000
  | 1, 7 => 428889938504796358134193097555392164003840
  | 2, 0 => 191897175389704755499030288488522433167360
  | 2, 1 => 3598072038556964165606817909159795621888000
  | 2, 2 => 6461388461276481304997184722209267368591360
  | 2, 3 => 8112824818884734086289615501145075634667520
  | 2, 4 => 7926423873090539581970275093707088723968000
  | 2, 5 => 7243487580769140493209511697545521266688000
  | 2, 6 => 6351307070110810928566308308626553438208000
  | 2, 7 => 419397216015954452521220190742962084249600
  | 3, 1 => 74959834136603420116808706440829075456000
  | 3, 2 => 1671566990921572891336902710382938648739840
  | 3, 3 => 3281881447912363190075080908073472895221760
  | 3, 4 => 4443017054206907288048879454481876852408320
  | 3, 5 => 4654420530178701890804558837328314892288000
  | 3, 6 => 4564465168493564602772816302147431825408000
  | 3, 7 => 303823016661779159190358361046105100124160
  | 4, 2 => 34824312310866101902852139799644555182080
  | 4, 3 => 846588596211240373945909331868101640192000
  | 4, 4 => 1745695710710157102471651862521545443246080
  | 4, 5 => 2472876915577293299554878606223237805506560
  | 4, 6 => 2711107673127928620234717674393019285504000
  | 4, 7 => 181648104475037546984510214217247225610240
  | 5, 3 => 17637262421067507790539777747252117504000
  | 5, 4 => 449651874493339906460817798940825448939520
  | 5, 5 => 955458134764328254734333000761428538081280
  | 5, 6 => 1394370519355228346109429169169326224936960
  | 5, 7 => 94886079620450490985060820037504910878720
  | 6, 4 => 9367747385277914717933704144600530186240
  | 6, 5 => 245890344230040499722033528298807532160000
  | 6, 6 => 533010388011337461318882438516437205354240
  | 6, 7 => 1693917243654462874941708135586816526941440
  | 7, 5 => 5122715504792510410875698506225156920000
  | 7, 6 => 137094633631428748137877383508778169028560
  | 7, 7 => 2105201144548749119355340286113151034027120
  | 8, 6 => 2856138200654765586205778823099545188095
  | 8, 7 => 2113769559150713416113957622582449669591405
  | 9, 7 => 46972656870015853691421280501832214879809
  | _, _ => 0
/-- Unnormalized stationary weights for `interiorMaxParams` at `p = 1`. -/
def wC1Table (n1 n2 : ℕ) : ℚ :=
  match n1, n2 with
  | 0, 0 => 29298092631058305515520
  | 0, 1 => 21973569473293729136640
  | 0, 2 => 1433058878693069291520
  | 0, 3 => 0
  | 0, 4 => 0
  | 0, 5 => 0
  | 0, 6 => 0
  | 0, 7 => 0
  | 1, 0 => 7324523157764576378880
  | 1, 1 => 10986784736646864568320
  | 1, 2 => 8598353272158415749120
  | 1, 3 => 560762169923374940160
  | 1, 4 => 0
  | 1, 5 => 0
  | 1, 6 => 0
  | 1, 7 => 0
  | 2, 0 => 152594232453428674560
  | 2, 1 => 2861141858501787648000
  | 2, 2 => 4295444711915944673280
  | 2, 3 => 3361774076417802240000
  | 2, 4 => 219246135418552320000
  | 2, 5 => 0
  | 2, 6 => 0
  | 2, 7 => 0
  | 3, 1 => 59607122052120576000
  | 3, 2 => 1118566519518076600320
  | 3, 3 => 1679368408743008010240
  | 3, 4 => 1314337840411894087680
  | 3, 5 => 85717685244253962240
  | 3, 6 => 0
  | 3, 7 => 0
  | 4, 2 => 23303469156626595840
  | 4, 3 => 437319704053221949440
  | 4, 4 => 656574238142889984000
  | 4, 5 => 513860099918230978560
  | 4, 6 => 33512615212058542080
  | 4, 7 => 0
  | 5, 3 => 9110827167775457280
  | 5, 4 => 170976679911554088960
  | 5, 5 => 256697534913223311360
  | 5, 6 => 200901304987932119040
  | 5, 7 => 13102259020952094720
  | 6, 4 => 3562014164824043520
  | 6, 5 => 66845894351923860480
  | 6, 6 => 100359747010925925120
  | 6, 7 => 314181500053729870080
  | 7, 5 => 1392622798998413760
  | 7, 6 => 26134403851980291600
  | 7, 7 => 392584711609670744880
  | 8, 6 => 544466746916256075
  | 8, 7 => 394218111850419513105
  | 9, 7 => 8760402485564878069
  | _, _ => 0

/-! ### 3. Certified rational and Bernstein polynomial theorems -/

private theorem check_wA0 :
    checkStationaryRat 5 (11 / 10) 1 (1 / 2) 0 wA0Table = true := by
  decide +kernel

private theorem check_aA0 :
    checkUnitPotentialRat 5 (11 / 10) 1 (1 / 2) 0 wA0Table aA0Table = true := by
  decide +kernel

private theorem check_wAHalf :
    checkStationaryRat 5 (11 / 10) 1 (1 / 2) (1 / 2) wAHalfTable = true := by
  decide +kernel

private theorem check_wA1 :
    checkStationaryRat 5 (11 / 10) 1 (1 / 2) 1 wA1Table = true := by
  decide +kernel

private theorem check_wB0 :
    checkStationaryRat 5 (11 / 10) 1 (1 / 10) 0 wB0Table = true := by
  decide +kernel

private theorem check_aB0 :
    checkUnitPotentialRat 5 (11 / 10) 1 (1 / 10) 0 wB0Table aB0Table = true := by
  decide +kernel

private theorem check_wC0 :
    checkStationaryRat 7 (1 / 3) 1 15 0 wC0Table = true := by
  decide +kernel

private theorem check_wCOpt :
    checkStationaryRat 7 (1 / 3) 1 15 (1 / 100) wCOptTable = true := by
  decide +kernel

private theorem check_wC1 :
    checkStationaryRat 7 (1 / 3) 1 15 1 wC1Table = true := by
  decide +kernel

private theorem check_polyAnti :
    checkPolyStationarySign 5 (11 / 10) 1 (1 / 10) wPolyAntiTable false = true := by
  decide +kernel

private theorem check_polyMono :
    checkPolyStationarySign 5 2 1 2 wPolyMonoTable true = true := by
  decide +kernel

/-- Certified stationary distribution of `counterexampleAParams` at `p = 0`. -/
theorem stationaryDist_counterexampleA_zero (rB rF : ℝ) (hrB : 0 ≤ rB) (hrF : 0 ≤ rF)
    (s : OmegaState 5) :
    stationaryDist (counterexampleAParams rB rF hrB hrF) 0 s =
      ((wA0Table s.n1 s.n2 / totalWeightRat 5 wA0Table : ℚ) : ℝ) := by
  have h := stationaryDist_eq_of_checkStationaryRat (counterexampleAParams rB rF hrB hrF)
    (11 / 10) 1 (1 / 2) 0 wA0Table
    (by simp [SelfishMiningParams.lambda1_def, counterexampleAParams]; norm_num)
    (by simp [SelfishMiningParams.lambda2_def, counterexampleAParams]; norm_num)
    (by simp [counterexampleAParams])
    (by norm_num) (by norm_num) check_wA0 s
  simpa only [counterexampleAParams, Rat.cast_zero] using h

/-- Certified unit performance potential of `counterexampleAParams` at `p = 0`. -/
theorem unitPerfPotential_counterexampleA_zero (rB rF : ℝ) (hrB : 0 ≤ rB) (hrF : 0 ≤ rF)
    (s : OmegaState 5) :
    unitPerfPotential (counterexampleAParams rB rF hrB hrF) 0 s =
      ((aA0Table s.n1 s.n2 : ℚ) : ℝ) := by
  have h := unitPerfPotential_eq_of_checkUnitPotentialRat (counterexampleAParams rB rF hrB hrF)
    (11 / 10) 1 (1 / 2) 0 wA0Table aA0Table
    (by simp [SelfishMiningParams.lambda1_def, counterexampleAParams]; norm_num)
    (by simp [SelfishMiningParams.lambda2_def, counterexampleAParams]; norm_num)
    (by simp [counterexampleAParams])
    (by norm_num) (by norm_num) check_aA0 s
  simpa only [counterexampleAParams, Rat.cast_zero] using h

/-- Certified unit average profit of `counterexampleAParams` at `p = 0`. -/
theorem unitAvgProfit_counterexampleA_zero (rB rF : ℝ) (hrB : 0 ≤ rB) (hrF : 0 ≤ rF) :
    unitAvgProfit (counterexampleAParams rB rF hrB hrF) 0 =
      ((unitAvgProfitRat 5 (1 / 2) 0 wA0Table : ℚ) : ℝ) := by
  have h := unitAvgProfit_eq_of_checkStationaryRat (counterexampleAParams rB rF hrB hrF)
    (11 / 10) 1 (1 / 2) 0 wA0Table
    (by simp [SelfishMiningParams.lambda1_def, counterexampleAParams]; norm_num)
    (by simp [SelfishMiningParams.lambda2_def, counterexampleAParams]; norm_num)
    (by simp [counterexampleAParams])
    (by norm_num) (by norm_num) check_wA0
  simpa only [counterexampleAParams, Rat.cast_zero] using h

/-- Certified unit average profit of `counterexampleAParams` at `p = 1/2`. -/
theorem unitAvgProfit_counterexampleA_half (rB rF : ℝ) (hrB : 0 ≤ rB) (hrF : 0 ≤ rF) :
    unitAvgProfit (counterexampleAParams rB rF hrB hrF) ((1 / 2 : ℚ) : ℝ) =
      ((unitAvgProfitRat 5 (1 / 2) (1 / 2) wAHalfTable : ℚ) : ℝ) := by
  have h := unitAvgProfit_eq_of_checkStationaryRat (counterexampleAParams rB rF hrB hrF)
    (11 / 10) 1 (1 / 2) (1 / 2) wAHalfTable
    (by simp [SelfishMiningParams.lambda1_def, counterexampleAParams]; norm_num)
    (by simp [SelfishMiningParams.lambda2_def, counterexampleAParams]; norm_num)
    (by simp [counterexampleAParams])
    (by norm_num) (by norm_num) check_wAHalf
  simpa only [counterexampleAParams] using h

/-- Certified unit average profit of `counterexampleAParams` at `p = 1`. -/
theorem unitAvgProfit_counterexampleA_one (rB rF : ℝ) (hrB : 0 ≤ rB) (hrF : 0 ≤ rF) :
    unitAvgProfit (counterexampleAParams rB rF hrB hrF) 1 =
      ((unitAvgProfitRat 5 (1 / 2) 1 wA1Table : ℚ) : ℝ) := by
  have h := unitAvgProfit_eq_of_checkStationaryRat (counterexampleAParams rB rF hrB hrF)
    (11 / 10) 1 (1 / 2) 1 wA1Table
    (by simp [SelfishMiningParams.lambda1_def, counterexampleAParams]; norm_num)
    (by simp [SelfishMiningParams.lambda2_def, counterexampleAParams]; norm_num)
    (by simp [counterexampleAParams])
    (by norm_num) (by norm_num) check_wA1
  simpa only [counterexampleAParams, Rat.cast_one] using h

/-- Certified stationary distribution of `counterexampleBParams` at `p = 0`. -/
theorem stationaryDist_counterexampleB_zero (rB rF : ℝ) (hrB : 0 ≤ rB) (hrF : 0 ≤ rF)
    (s : OmegaState 5) :
    stationaryDist (counterexampleBParams rB rF hrB hrF) 0 s =
      ((wB0Table s.n1 s.n2 / totalWeightRat 5 wB0Table : ℚ) : ℝ) := by
  have h := stationaryDist_eq_of_checkStationaryRat (counterexampleBParams rB rF hrB hrF)
    (11 / 10) 1 (1 / 10) 0 wB0Table
    (by simp [SelfishMiningParams.lambda1_def, counterexampleBParams]; norm_num)
    (by simp [SelfishMiningParams.lambda2_def, counterexampleBParams]; norm_num)
    (by simp [counterexampleBParams])
    (by norm_num) (by norm_num) check_wB0 s
  simpa only [counterexampleBParams, Rat.cast_zero] using h

/-- Certified unit performance potential of `counterexampleBParams` at `p = 0`. -/
theorem unitPerfPotential_counterexampleB_zero (rB rF : ℝ) (hrB : 0 ≤ rB) (hrF : 0 ≤ rF)
    (s : OmegaState 5) :
    unitPerfPotential (counterexampleBParams rB rF hrB hrF) 0 s =
      ((aB0Table s.n1 s.n2 : ℚ) : ℝ) := by
  have h := unitPerfPotential_eq_of_checkUnitPotentialRat (counterexampleBParams rB rF hrB hrF)
    (11 / 10) 1 (1 / 10) 0 wB0Table aB0Table
    (by simp [SelfishMiningParams.lambda1_def, counterexampleBParams]; norm_num)
    (by simp [SelfishMiningParams.lambda2_def, counterexampleBParams]; norm_num)
    (by simp [counterexampleBParams])
    (by norm_num) (by norm_num) check_aB0 s
  simpa only [counterexampleBParams, Rat.cast_zero] using h

/-- Global negativity of `correctedABar` on `(0, 1)` for `counterexampleBParams`. -/
theorem correctedABar_neg_counterexampleBParams (rB rF : ℝ) (hrB : 0 ≤ rB) (hrF : 0 ≤ rF)
    {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    correctedABar (counterexampleBParams rB rF hrB hrF) p < 0 :=
  correctedABar_neg_of_checkPolyStationarySign (counterexampleBParams rB rF hrB hrF)
    (11 / 10) 1 (1 / 10) wPolyAntiTable
    (by simp [SelfishMiningParams.lambda1_def, counterexampleBParams]; norm_num)
    (by simp [SelfishMiningParams.lambda2_def, counterexampleBParams]; norm_num)
    (by simp [counterexampleBParams])
    check_polyAnti hp

/-- Global positivity of `correctedABar` on `(0, 1)` for `strictMonoParams`. -/
theorem correctedABar_pos_strictMonoParams {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    0 < correctedABar strictMonoParams p :=
  correctedABar_pos_of_checkPolyStationarySign strictMonoParams
    2 1 2 wPolyMonoTable
    (by simp [SelfishMiningParams.lambda1_def, strictMonoParams]; norm_num)
    (by simp [SelfishMiningParams.lambda2_def, strictMonoParams]; norm_num)
    (by simp [strictMonoParams])
    check_polyMono hp

/-- Certified unit average profit of `interiorMaxParams` at `p = 0`. -/
theorem unitAvgProfit_interiorMax_zero :
    unitAvgProfit interiorMaxParams 0 =
      ((unitAvgProfitRat 7 15 0 wC0Table : ℚ) : ℝ) := by
  have h := unitAvgProfit_eq_of_checkStationaryRat interiorMaxParams
    (1 / 3) 1 15 0 wC0Table
    (by simp [SelfishMiningParams.lambda1_def, interiorMaxParams]; norm_num)
    (by simp [SelfishMiningParams.lambda2_def, interiorMaxParams]; norm_num)
    (by simp [interiorMaxParams])
    (by norm_num) (by norm_num) check_wC0
  simpa only [interiorMaxParams, Rat.cast_zero] using h

/-- Certified unit average profit of `interiorMaxParams` at `p = 1/100`. -/
theorem unitAvgProfit_interiorMax_opt :
    unitAvgProfit interiorMaxParams ((1 / 100 : ℚ) : ℝ) =
      ((unitAvgProfitRat 7 15 (1 / 100) wCOptTable : ℚ) : ℝ) := by
  have h := unitAvgProfit_eq_of_checkStationaryRat interiorMaxParams
    (1 / 3) 1 15 (1 / 100) wCOptTable
    (by simp [SelfishMiningParams.lambda1_def, interiorMaxParams]; norm_num)
    (by simp [SelfishMiningParams.lambda2_def, interiorMaxParams]; norm_num)
    (by simp [interiorMaxParams])
    (by norm_num) (by norm_num) check_wCOpt
  simpa only [interiorMaxParams] using h

/-- Certified unit average profit of `interiorMaxParams` at `p = 1`. -/
theorem unitAvgProfit_interiorMax_one :
    unitAvgProfit interiorMaxParams 1 =
      ((unitAvgProfitRat 7 15 1 wC1Table : ℚ) : ℝ) := by
  have h := unitAvgProfit_eq_of_checkStationaryRat interiorMaxParams
    (1 / 3) 1 15 1 wC1Table
    (by simp [SelfishMiningParams.lambda1_def, interiorMaxParams]; norm_num)
    (by simp [SelfishMiningParams.lambda2_def, interiorMaxParams]; norm_num)
    (by simp [interiorMaxParams])
    (by norm_num) (by norm_num) check_wC1
  simpa only [interiorMaxParams, Rat.cast_one] using h

end Papers.arxiv_2111_07070
