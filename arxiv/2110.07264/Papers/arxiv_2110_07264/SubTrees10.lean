module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Pollicott, Benedict Sewell, "An upper
   bound on the dimension of the Rauzy gasket", arXiv:2110.07264,
   https://arxiv.org/abs/2110.07264. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_07264.TailCert

/-!
# Precomputed sparse incoming-weight trees (block 10) for Theorem 1.1
-/

@[expose] public section

namespace Papers.arxiv_2110_07264

/-- Certificate definition `subTree50Val`. -/
def subTree50Val : NatTree :=
  .node (.node (.node (.node (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node
  (.node (.empty) (.node (.node (.leaf 33985089059687) (.empty)) (.empty))) (.node (.empty) (.node
  (.node (.leaf 12340257050070) (.empty)) (.empty)))))) (.node (.node (.node (.empty) (.node
  (.node (.node (.empty) (.leaf 62838369087392)) (.empty)) (.empty))) (.empty)) (.empty)))
  (.empty)) (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.empty) (.node (.node
  (.leaf 14003437967322) (.empty)) (.empty))) (.node (.empty) (.node (.node (.leaf 30561182724488)
  (.empty)) (.empty))))) (.empty))) (.node (.node (.node (.node (.empty) (.node (.node (.node
  (.empty) (.leaf 132104655916077)) (.empty)) (.empty))) (.empty)) (.empty)) (.empty)))) (.node
  (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.node (.leaf
  47777594496367) (.empty)) (.empty))) (.node (.empty) (.node (.node (.leaf 36936603807156)
  (.empty)) (.empty)))))) (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.leaf
  42489172053406) (.empty)) (.empty))) (.node (.empty) (.node (.node (.leaf 43317608249782)
  (.empty)) (.empty))))) (.empty))) (.node (.node (.node (.node (.empty) (.node (.node (.node
  (.empty) (.leaf 116689027223661)) (.empty)) (.empty))) (.empty)) (.empty)) (.empty))) (.node
  (.empty) (.node (.node (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf
  207888106536774)) (.empty)) (.empty))) (.empty)) (.empty)) (.empty))))) (.node (.node (.node
  (.node (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.node (.leaf
  13643298436152) (.empty)) (.empty))) (.node (.empty) (.node (.node (.leaf 39357985383618)
  (.empty)) (.empty)))))) (.empty)) (.empty)) (.node (.node (.empty) (.node (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.node (.leaf 56840032737560) (.empty)) (.empty))))) (.empty)))
  (.node (.node (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf 36365157750107))
  (.empty)) (.empty))) (.empty)) (.empty)) (.empty)))) (.node (.node (.node (.empty) (.node (.node
  (.empty) (.node (.node (.empty) (.node (.node (.leaf 45231675218586) (.empty)) (.empty))) (.node
  (.empty) (.node (.node (.leaf 12350795178062) (.empty)) (.empty))))) (.empty))) (.node (.node
  (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf 39220039812832)) (.empty))
  (.empty))) (.empty)) (.empty)) (.empty))) (.node (.empty) (.node (.node (.node (.node (.empty)
  (.node (.node (.node (.empty) (.leaf 22852598201694)) (.empty)) (.empty))) (.empty)) (.empty))
  (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.leaf 63616239019852) (.empty))
  (.empty))) (.empty))) (.empty))))))) (.node (.node (.node (.node (.node (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.node (.leaf 22576125884596) (.empty))
  (.empty)))))) (.node (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf
  47451064816557)) (.empty)) (.empty))) (.empty)) (.empty))) (.empty)) (.node (.node (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.leaf 20003259682922)
  (.empty)) (.empty)))))) (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.leaf
  18260990663709) (.empty)) (.empty))) (.node (.empty) (.node (.node (.leaf 22034070903577)
  (.empty)) (.empty))))) (.empty))) (.node (.node (.node (.node (.empty) (.node (.node (.node
  (.empty) (.leaf 95911797019329)) (.empty)) (.empty))) (.empty)) (.empty)) (.empty)))) (.node
  (.node (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node
  (.leaf 85929078927862) (.empty)) (.empty)))))) (.node (.node (.empty) (.node (.node (.empty)
  (.node (.node (.leaf 25488612231816) (.empty)) (.empty))) (.node (.empty) (.node (.node (.leaf
  26932522413505) (.empty)) (.empty))))) (.empty))) (.node (.node (.node (.node (.empty) (.node
  (.node (.node (.empty) (.leaf 39212716896696)) (.empty)) (.empty))) (.empty)) (.empty))
  (.empty))) (.node (.empty) (.node (.node (.node (.node (.empty) (.node (.node (.node (.empty)
  (.leaf 53754181122302)) (.empty)) (.empty))) (.empty)) (.empty)) (.empty))))) (.node (.node
  (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.node (.leaf
  29789547029276) (.empty)) (.empty))) (.node (.empty) (.node (.node (.leaf 22356361628346)
  (.empty)) (.empty)))))) (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.leaf
  98846127466314) (.empty)) (.empty))) (.empty))) (.empty))) (.empty)) (.node (.empty) (.node
  (.node (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf 89709344305605)) (.empty))
  (.empty))) (.empty)) (.empty)) (.empty)))) (.node (.node (.node (.empty) (.node (.node (.empty)
  (.node (.node (.empty) (.node (.node (.leaf 25718407695178) (.empty)) (.empty))) (.empty)))
  (.empty))) (.node (.node (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf
  89630176676315)) (.empty)) (.empty))) (.empty)) (.empty)) (.empty))) (.node (.empty) (.node
  (.node (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf 38579979821363)) (.empty))
  (.empty))) (.node (.node (.empty) (.node (.node (.leaf 22944600124839) (.empty)) (.empty)))
  (.empty))) (.empty)) (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.leaf
  24580627647118) (.empty)) (.empty))) (.node (.empty) (.node (.node (.leaf 16121935497097)
  (.empty)) (.empty))))) (.empty)))))))) (.node (.node (.node (.node (.node (.node (.node (.empty)
  (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.leaf 21175945064408) (.empty))
  (.empty)))))) (.node (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf
  150688831115689)) (.empty)) (.empty))) (.empty)) (.empty))) (.empty)) (.node (.node (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.leaf 99064708036270)
  (.empty)) (.empty)))))) (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.leaf
  31995723648027) (.empty)) (.empty))) (.node (.empty) (.node (.node (.leaf 16140246204471)
  (.empty)) (.empty))))) (.empty))) (.node (.node (.node (.node (.empty) (.node (.node (.node
  (.empty) (.leaf 615103690430336)) (.empty)) (.empty))) (.empty)) (.empty)) (.empty)))) (.node
  (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.node (.leaf
  278750910231428) (.empty)) (.empty))) (.node (.empty) (.node (.node (.leaf 19871770062169)
  (.empty)) (.empty)))))) (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.leaf
  16054298080422) (.empty)) (.empty))) (.node (.empty) (.node (.node (.leaf 54314855775176)
  (.empty)) (.empty))))) (.empty))) (.node (.node (.node (.node (.empty) (.node (.node (.node
  (.empty) (.leaf 30617945073465)) (.empty)) (.empty))) (.empty)) (.empty)) (.empty))) (.node
  (.empty) (.node (.node (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf
  25820551307971)) (.empty)) (.empty))) (.empty)) (.empty)) (.empty))))) (.node (.node (.node
  (.node (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.node (.leaf
  41750198596465) (.empty)) (.empty))) (.node (.empty) (.node (.node (.leaf 27131679923734)
  (.empty)) (.empty)))))) (.empty)) (.empty)) (.node (.empty) (.node (.node (.node (.node (.empty)
  (.node (.node (.node (.empty) (.leaf 34232212957209)) (.empty)) (.empty))) (.empty)) (.empty))
  (.empty)))) (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.empty) (.node
  (.node (.leaf 39372267248477) (.empty)) (.empty))) (.empty))) (.empty))) (.node (.node (.node
  (.node (.empty) (.node (.node (.node (.empty) (.leaf 132342302916351)) (.empty)) (.empty)))
  (.empty)) (.empty)) (.empty))) (.node (.empty) (.node (.node (.node (.node (.empty) (.node
  (.node (.node (.empty) (.leaf 29568344563500)) (.empty)) (.empty))) (.node (.node (.empty)
  (.node (.node (.leaf 72266054621597) (.empty)) (.empty))) (.empty))) (.empty)) (.node (.node
  (.empty) (.node (.node (.empty) (.node (.node (.leaf 21225784234471) (.empty)) (.empty))) (.node
  (.empty) (.node (.node (.leaf 58933394521779) (.empty)) (.empty))))) (.empty))))))) (.node
  (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty)
  (.node (.node (.leaf 34480265969407) (.empty)) (.empty)))))) (.empty)) (.empty)) (.node (.node
  (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.leaf
  62723915138761) (.empty)) (.empty)))))) (.node (.node (.empty) (.node (.node (.empty) (.node
  (.node (.leaf 66506701026351) (.empty)) (.empty))) (.node (.empty) (.node (.node (.leaf
  19019959311335) (.empty)) (.empty))))) (.empty))) (.node (.node (.node (.node (.empty) (.node
  (.node (.node (.empty) (.leaf 66065925465818)) (.empty)) (.empty))) (.empty)) (.empty))
  (.empty)))) (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.empty) (.node
  (.node (.leaf 31201238524762) (.empty)) (.empty))) (.node (.empty) (.node (.node (.leaf
  37651994853138) (.empty)) (.empty))))) (.empty))) (.node (.node (.node (.node (.empty) (.node
  (.node (.node (.empty) (.leaf 46245511515136)) (.empty)) (.empty))) (.empty)) (.empty))
  (.empty))) (.node (.empty) (.node (.node (.node (.node (.empty) (.node (.node (.node (.empty)
  (.leaf 24661822247576)) (.empty)) (.empty))) (.empty)) (.empty)) (.empty))))) (.node (.node
  (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.node (.leaf
  59824652781534) (.empty)) (.empty))) (.node (.empty) (.node (.node (.leaf 14051441592208)
  (.empty)) (.empty)))))) (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.leaf
  22758945167005) (.empty)) (.empty))) (.node (.empty) (.node (.node (.leaf 254642262983756)
  (.empty)) (.empty))))) (.empty))) (.node (.node (.node (.node (.empty) (.node (.node (.node
  (.empty) (.leaf 30195483438967)) (.empty)) (.empty))) (.empty)) (.empty)) (.empty))) (.node
  (.empty) (.node (.node (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf
  29558722132955)) (.empty)) (.empty))) (.empty)) (.empty)) (.empty)))) (.node (.node (.node
  (.empty) (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.leaf 24076804732173)
  (.empty)) (.empty))) (.empty))) (.empty))) (.node (.node (.node (.node (.empty) (.node (.node
  (.node (.empty) (.leaf 91373115527042)) (.empty)) (.empty))) (.empty)) (.empty)) (.empty)))
  (.node (.empty) (.node (.node (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf
  238908923834894)) (.empty)) (.empty))) (.node (.node (.empty) (.node (.node (.leaf
  113966828175358) (.empty)) (.empty))) (.empty))) (.empty)) (.node (.node (.empty) (.node (.node
  (.empty) (.node (.node (.leaf 17982374718187) (.empty)) (.empty))) (.node (.empty) (.node (.node
  (.leaf 28206171788276) (.empty)) (.empty))))) (.empty))))))))) (.node (.node (.node (.node
  (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node
  (.node (.leaf 9516932685235) (.empty)) (.empty)))))) (.node (.node (.node (.empty) (.node (.node
  (.node (.empty) (.leaf 76203498518348)) (.empty)) (.empty))) (.node (.node (.empty) (.node
  (.node (.leaf 22716011422227) (.empty)) (.empty))) (.empty))) (.empty))) (.empty)) (.node (.node
  (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.leaf
  26231578061401) (.empty)) (.empty)))))) (.node (.node (.empty) (.node (.node (.empty) (.node
  (.node (.leaf 11656746810816) (.empty)) (.empty))) (.node (.empty) (.node (.node (.leaf
  10977088016659) (.empty)) (.empty))))) (.empty))) (.node (.node (.node (.node (.empty) (.node
  (.node (.node (.empty) (.leaf 104952898938976)) (.empty)) (.empty))) (.empty)) (.empty))
  (.empty)))) (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node
  (.node (.leaf 59753797454065) (.empty)) (.empty))) (.node (.empty) (.node (.node (.leaf
  21004565866058) (.empty)) (.empty)))))) (.node (.node (.empty) (.node (.node (.empty) (.node
  (.node (.leaf 14010151452350) (.empty)) (.empty))) (.node (.empty) (.node (.node (.leaf
  36848811629278) (.empty)) (.empty))))) (.empty))) (.node (.node (.node (.node (.empty) (.node
  (.node (.node (.empty) (.leaf 53800380977930)) (.empty)) (.empty))) (.empty)) (.empty))
  (.empty))) (.node (.empty) (.node (.node (.node (.node (.empty) (.node (.node (.node (.empty)
  (.leaf 47929069740175)) (.empty)) (.empty))) (.empty)) (.empty)) (.empty))))) (.node (.node
  (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.node (.leaf
  52735299250556) (.empty)) (.empty))) (.node (.empty) (.node (.node (.leaf 14999041248033)
  (.empty)) (.empty)))))) (.empty)) (.empty)) (.node (.empty) (.node (.node (.node (.node (.empty)
  (.node (.node (.node (.empty) (.leaf 54573983357413)) (.empty)) (.empty))) (.empty)) (.empty))
  (.empty)))) (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.empty) (.node
  (.node (.leaf 202112317843780) (.empty)) (.empty))) (.node (.empty) (.node (.node (.leaf
  14569107560631) (.empty)) (.empty))))) (.empty))) (.node (.node (.node (.node (.empty) (.node
  (.node (.node (.empty) (.leaf 74221632332743)) (.empty)) (.empty))) (.empty)) (.empty))
  (.empty))) (.node (.empty) (.node (.node (.node (.node (.empty) (.node (.node (.node (.empty)
  (.leaf 50809042272593)) (.empty)) (.empty))) (.empty)) (.empty)) (.node (.node (.empty) (.node
  (.node (.empty) (.node (.node (.leaf 17976219752010) (.empty)) (.empty))) (.empty)))
  (.empty))))))) (.node (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.node (.leaf 14153182807129) (.empty)) (.empty)))))) (.empty))
  (.empty)) (.node (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node
  (.node (.leaf 31662533678816) (.empty)) (.empty)))))) (.node (.node (.empty) (.node (.node
  (.empty) (.node (.node (.leaf 21188339546940) (.empty)) (.empty))) (.node (.empty) (.node (.node
  (.leaf 12549716675145) (.empty)) (.empty))))) (.empty))) (.node (.node (.node (.node (.empty)
  (.node (.node (.node (.empty) (.leaf 83583266553532)) (.empty)) (.empty))) (.empty)) (.empty))
  (.empty)))) (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.empty) (.node
  (.node (.leaf 47094603088802) (.empty)) (.empty))) (.node (.empty) (.node (.node (.leaf
  16937400941006) (.empty)) (.empty))))) (.empty))) (.node (.node (.node (.node (.empty) (.node
  (.node (.node (.empty) (.leaf 138365503170952)) (.empty)) (.empty))) (.empty)) (.empty))
  (.empty))) (.node (.empty) (.node (.node (.node (.node (.empty) (.node (.node (.node (.empty)
  (.leaf 67806908105311)) (.empty)) (.empty))) (.empty)) (.empty)) (.empty))))) (.node (.node
  (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.node (.leaf
  20610921063501) (.empty)) (.empty))) (.node (.empty) (.node (.node (.leaf 10703517058496)
  (.empty)) (.empty)))))) (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.leaf
  30144663197940) (.empty)) (.empty))) (.empty))) (.empty))) (.empty)) (.node (.empty) (.node
  (.node (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf 50986003791901)) (.empty))
  (.empty))) (.empty)) (.empty)) (.empty)))) (.node (.node (.node (.empty) (.node (.node (.empty)
  (.node (.node (.empty) (.node (.node (.leaf 37450975090796) (.empty)) (.empty))) (.empty)))
  (.empty))) (.node (.node (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf
  41152989100942)) (.empty)) (.empty))) (.empty)) (.empty)) (.empty))) (.node (.empty) (.node
  (.node (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf 140663878420348)) (.empty))
  (.empty))) (.node (.node (.empty) (.node (.node (.leaf 41160256495149) (.empty)) (.empty)))
  (.empty))) (.empty)) (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.leaf
  11218591815182) (.empty)) (.empty))) (.node (.empty) (.node (.node (.leaf 15420877525235)
  (.empty)) (.empty))))) (.empty)))))))) (.node (.node (.node (.node (.node (.node (.node (.empty)
  (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.leaf 32932022321032) (.empty))
  (.empty)))))) (.node (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf
  47860171676595)) (.empty)) (.empty))) (.empty)) (.empty))) (.empty)) (.node (.node (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.leaf 35728763972734)
  (.empty)) (.empty)))))) (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.leaf
  17466360099882) (.empty)) (.empty))) (.node (.empty) (.node (.node (.leaf 10067483394241)
  (.empty)) (.empty))))) (.empty))) (.node (.node (.node (.node (.empty) (.node (.node (.node
  (.empty) (.leaf 430120081664016)) (.empty)) (.empty))) (.empty)) (.empty)) (.empty)))) (.node
  (.node (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node
  (.leaf 26190666699738) (.empty)) (.empty)))))) (.node (.node (.empty) (.node (.node (.empty)
  (.node (.node (.leaf 12239749425713) (.empty)) (.empty))) (.node (.empty) (.node (.node (.leaf
  18665466149246) (.empty)) (.empty))))) (.empty))) (.node (.node (.node (.node (.empty) (.node
  (.node (.node (.empty) (.leaf 24537325001888)) (.empty)) (.empty))) (.empty)) (.empty))
  (.empty))) (.node (.empty) (.node (.node (.node (.node (.empty) (.node (.node (.node (.empty)
  (.leaf 33831790907546)) (.empty)) (.empty))) (.empty)) (.empty)) (.empty))))) (.node (.node
  (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.node (.leaf
  18738192625620) (.empty)) (.empty))) (.node (.empty) (.node (.node (.leaf 40954756041117)
  (.empty)) (.empty)))))) (.empty)) (.empty)) (.node (.empty) (.node (.node (.node (.node (.empty)
  (.node (.node (.node (.empty) (.leaf 79407564754680)) (.empty)) (.empty))) (.empty)) (.empty))
  (.empty)))) (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.empty) (.node
  (.node (.leaf 16157709448868) (.empty)) (.empty))) (.empty))) (.empty))) (.node (.node (.node
  (.node (.empty) (.node (.node (.node (.empty) (.leaf 45395855060609)) (.empty)) (.empty)))
  (.empty)) (.empty)) (.empty))) (.node (.empty) (.node (.node (.node (.node (.empty) (.node
  (.node (.node (.empty) (.leaf 44857573028528)) (.empty)) (.empty))) (.node (.node (.empty)
  (.node (.node (.leaf 36489533136856) (.empty)) (.empty))) (.empty))) (.empty)) (.node (.node
  (.empty) (.node (.node (.empty) (.node (.node (.leaf 14013443321162) (.empty)) (.empty))) (.node
  (.empty) (.node (.node (.leaf 18732187345168) (.empty)) (.empty))))) (.empty))))))) (.node
  (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.node
  (.leaf 16141733306607) (.empty)) (.empty))) (.node (.empty) (.node (.node (.leaf
  176221103732937) (.empty)) (.empty)))))) (.empty)) (.empty)) (.node (.node (.empty) (.node
  (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.leaf 16085780654926) (.empty))
  (.empty))))) (.empty))) (.node (.node (.node (.node (.empty) (.node (.node (.node (.empty)
  (.leaf 99596811945541)) (.empty)) (.empty))) (.empty)) (.empty)) (.empty)))) (.node (.node
  (.node (.empty) (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.leaf
  17174180179079) (.empty)) (.empty))) (.node (.empty) (.node (.node (.leaf 47785125902932)
  (.empty)) (.empty))))) (.empty))) (.node (.node (.node (.node (.empty) (.node (.node (.node
  (.empty) (.leaf 26715466481594)) (.empty)) (.empty))) (.empty)) (.empty)) (.empty))) (.node
  (.empty) (.node (.node (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf
  36995315056714)) (.empty)) (.empty))) (.empty)) (.empty)) (.empty))))) (.node (.node (.node
  (.node (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.node (.leaf
  40517815200040) (.empty)) (.empty))) (.node (.empty) (.node (.node (.leaf 12220430733830)
  (.empty)) (.empty)))))) (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.leaf
  24176902129958) (.empty)) (.empty))) (.node (.empty) (.node (.node (.leaf 54417236640027)
  (.empty)) (.empty))))) (.empty))) (.node (.node (.node (.node (.empty) (.node (.node (.node
  (.empty) (.leaf 35597143989216)) (.empty)) (.empty))) (.empty)) (.empty)) (.empty))) (.node
  (.empty) (.node (.node (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf
  63504942658356)) (.empty)) (.empty))) (.empty)) (.empty)) (.empty)))) (.node (.node (.node
  (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.leaf
  19877266531621) (.empty)) (.empty)))))) (.node (.node (.empty) (.node (.node (.empty) (.node
  (.node (.leaf 10814139651882) (.empty)) (.empty))) (.empty))) (.empty))) (.node (.node (.node
  (.node (.empty) (.node (.node (.node (.empty) (.leaf 65295507091824)) (.empty)) (.empty)))
  (.empty)) (.empty)) (.empty))) (.node (.empty) (.node (.node (.node (.node (.empty) (.node
  (.node (.node (.empty) (.leaf 86080019318120)) (.empty)) (.empty))) (.node (.node (.empty)
  (.node (.node (.leaf 30056550974954) (.empty)) (.empty))) (.empty))) (.empty)) (.node (.node
  (.empty) (.node (.node (.empty) (.node (.node (.leaf 12221618769837) (.empty)) (.empty))) (.node
  (.empty) (.node (.node (.leaf 10265212712308) (.empty)) (.empty))))) (.empty)))))))))

/-- Certificate definition `subTree51Val`. -/
def subTree51Val : NatTree :=
  .node (.node (.node (.node (.node (.node (.node (.node (.empty) (.node (.node (.empty) (.node
  (.node (.empty) (.node (.node (.leaf 19490948187145) (.empty)) (.empty))) (.empty))) (.empty)))
  (.node (.empty) (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.leaf
  54896783128162) (.empty)) (.empty))) (.empty))) (.empty)))) (.node (.node (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.node (.leaf 17040904025952) (.empty))
  (.empty)))))) (.node (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf
  29002995435024)) (.empty)) (.empty))) (.empty)) (.empty))) (.node (.empty) (.node (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.node (.leaf 49537582113456) (.empty))
  (.empty))))) (.empty))))) (.node (.node (.node (.empty) (.node (.node (.node (.empty) (.node
  (.node (.node (.empty) (.leaf 84946321558555)) (.empty)) (.empty))) (.empty)) (.empty)))
  (.empty)) (.node (.node (.empty) (.node (.node (.node (.empty) (.node (.node (.node (.empty)
  (.leaf 102308029457962)) (.empty)) (.empty))) (.node (.node (.empty) (.node (.node (.leaf
  28044081426021) (.empty)) (.empty))) (.empty))) (.empty))) (.node (.empty) (.node (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.node (.leaf 24996123117533) (.empty))
  (.empty))))) (.empty)))))) (.node (.node (.node (.node (.empty) (.node (.node (.node (.empty)
  (.node (.node (.node (.empty) (.leaf 152197498909746)) (.empty)) (.empty))) (.node (.node
  (.empty) (.node (.node (.leaf 25255742909173) (.empty)) (.empty))) (.empty))) (.empty)))
  (.empty)) (.node (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node
  (.node (.leaf 37566198509516) (.empty)) (.empty)))))) (.node (.node (.node (.empty) (.node
  (.node (.node (.empty) (.leaf 40107649413631)) (.empty)) (.empty))) (.node (.node (.empty)
  (.node (.node (.leaf 29618094727096) (.empty)) (.empty))) (.empty))) (.empty))) (.node (.node
  (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.leaf 32350596396434) (.empty))
  (.empty))))) (.empty)) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node
  (.leaf 33985194668668) (.empty)) (.empty))))) (.empty))))) (.node (.node (.node (.node (.empty)
  (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.leaf 22295209483414) (.empty))
  (.empty)))))) (.node (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf
  323276556050412)) (.empty)) (.empty))) (.empty)) (.empty))) (.empty)) (.node (.node (.node
  (.empty) (.node (.empty) (.node (.node (.empty) (.node (.node (.leaf 35178855745937) (.empty))
  (.empty))) (.empty)))) (.node (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf
  110208375479976)) (.empty)) (.empty))) (.node (.node (.empty) (.node (.node (.leaf
  37973236284761) (.empty)) (.empty))) (.empty))) (.empty))) (.node (.node (.node (.empty) (.node
  (.node (.empty) (.node (.node (.leaf 42858646247382) (.empty)) (.empty))) (.empty))) (.empty))
  (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.leaf 26464274602737)
  (.empty)) (.empty))))) (.empty))))))) (.node (.node (.node (.node (.node (.empty) (.node (.node
  (.empty) (.node (.node (.empty) (.node (.node (.leaf 26751192639720) (.empty)) (.empty)))
  (.empty))) (.empty))) (.empty)) (.node (.node (.empty) (.node (.node (.node (.empty) (.node
  (.node (.node (.empty) (.leaf 33153498910636)) (.empty)) (.empty))) (.empty)) (.empty))) (.node
  (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.leaf 64498851835287)
  (.empty)) (.empty))))) (.empty)) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node
  (.node (.leaf 19433789595248) (.empty)) (.empty))))) (.empty))))) (.node (.node (.node (.empty)
  (.node (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf 192749757589509)) (.empty))
  (.empty))) (.empty)) (.empty))) (.empty)) (.node (.node (.empty) (.node (.node (.node (.empty)
  (.node (.node (.node (.empty) (.leaf 662291613858157)) (.empty)) (.empty))) (.node (.node
  (.empty) (.node (.node (.leaf 69757201238608) (.empty)) (.empty))) (.empty))) (.empty))) (.node
  (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.leaf 73357269840029) (.empty))
  (.empty))) (.empty))) (.empty)) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node
  (.node (.leaf 14180024881605) (.empty)) (.empty))))) (.empty)))))) (.node (.node (.node (.node
  (.empty) (.node (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf 302026827637569))
  (.empty)) (.empty))) (.empty)) (.empty))) (.empty)) (.node (.node (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.node (.leaf 63634035615168) (.empty))
  (.empty)))))) (.node (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf
  45393832193361)) (.empty)) (.empty))) (.node (.node (.empty) (.node (.node (.leaf
  15855144475459) (.empty)) (.empty))) (.empty))) (.empty))) (.node (.empty) (.node (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.node (.leaf 62085122712950) (.empty))
  (.empty))))) (.empty))))) (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.empty)
  (.node (.empty) (.node (.node (.leaf 23624541069236) (.empty)) (.empty)))))) (.node (.node
  (.node (.empty) (.node (.node (.node (.empty) (.leaf 33253096288986)) (.empty)) (.empty)))
  (.empty)) (.empty))) (.empty)) (.node (.node (.node (.empty) (.node (.empty) (.node (.node
  (.empty) (.node (.node (.leaf 69705369459924) (.empty)) (.empty))) (.empty)))) (.node (.node
  (.empty) (.node (.node (.empty) (.node (.node (.leaf 21623446889408) (.empty)) (.empty)))
  (.empty))) (.empty))) (.empty)))))) (.node (.node (.node (.node (.node (.node (.empty) (.node
  (.node (.empty) (.node (.node (.empty) (.node (.node (.leaf 38966307977503) (.empty)) (.empty)))
  (.empty))) (.empty))) (.empty)) (.node (.node (.empty) (.node (.node (.node (.empty) (.node
  (.node (.node (.empty) (.leaf 64957181266984)) (.empty)) (.empty))) (.empty)) (.empty))) (.node
  (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.leaf 45348493680584)
  (.empty)) (.empty))))) (.empty)) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node
  (.node (.leaf 30459176481422) (.empty)) (.empty))))) (.empty))))) (.node (.node (.node (.empty)
  (.node (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf 52572009956230)) (.empty))
  (.empty))) (.empty)) (.empty))) (.empty)) (.node (.node (.empty) (.node (.node (.node (.empty)
  (.node (.node (.node (.empty) (.leaf 150304901371962)) (.empty)) (.empty))) (.node (.node
  (.empty) (.node (.node (.leaf 12719203256024) (.empty)) (.empty))) (.empty))) (.empty))) (.node
  (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.leaf 126738169134072) (.empty))
  (.empty))) (.empty))) (.empty)) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node
  (.node (.leaf 17217392922395) (.empty)) (.empty))))) (.empty)))))) (.node (.node (.node (.node
  (.empty) (.node (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf 262184474424369))
  (.empty)) (.empty))) (.node (.node (.empty) (.node (.node (.leaf 35687160746532) (.empty))
  (.empty))) (.empty))) (.empty))) (.empty)) (.node (.node (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.node (.leaf 35309419545563) (.empty)) (.empty)))))) (.node
  (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf 133943944479988)) (.empty))
  (.empty))) (.node (.node (.empty) (.node (.node (.leaf 20116681221806) (.empty)) (.empty)))
  (.empty))) (.empty))) (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.empty)
  (.node (.node (.leaf 12313752731726) (.empty)) (.empty))))) (.empty))))) (.node (.node (.node
  (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.leaf
  18982528006922) (.empty)) (.empty)))))) (.node (.node (.node (.empty) (.node (.node (.node
  (.empty) (.leaf 42287177495559)) (.empty)) (.empty))) (.empty)) (.empty))) (.empty)) (.node
  (.node (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.node (.leaf
  55028690686188) (.empty)) (.empty))) (.empty)))) (.node (.node (.node (.empty) (.node (.node
  (.node (.empty) (.leaf 107901750178106)) (.empty)) (.empty))) (.node (.node (.empty) (.node
  (.node (.leaf 24235913015845) (.empty)) (.empty))) (.empty))) (.empty))) (.empty))))) (.node
  (.node (.node (.node (.node (.empty) (.node (.node (.node (.empty) (.node (.node (.node (.empty)
  (.leaf 81308643019464)) (.empty)) (.empty))) (.node (.node (.empty) (.node (.node (.leaf
  21532109894680) (.empty)) (.empty))) (.empty))) (.empty))) (.empty)) (.node (.node (.empty)
  (.node (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf 293445031680820)) (.empty))
  (.empty))) (.empty)) (.empty))) (.node (.node (.node (.empty) (.node (.empty) (.node (.empty)
  (.node (.node (.leaf 50630231692377) (.empty)) (.empty))))) (.empty)) (.node (.node (.empty)
  (.node (.empty) (.node (.empty) (.node (.node (.leaf 21817659822192) (.empty)) (.empty)))))
  (.empty))))) (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.node (.leaf 31603905935537) (.empty)) (.empty)))))) (.node (.node (.node
  (.empty) (.node (.node (.node (.empty) (.leaf 74209037837137)) (.empty)) (.empty))) (.empty))
  (.empty))) (.empty)) (.node (.node (.empty) (.node (.node (.node (.empty) (.node (.node (.node
  (.empty) (.leaf 153791333222525)) (.empty)) (.empty))) (.node (.node (.empty) (.node (.node
  (.leaf 13779266871305) (.empty)) (.empty))) (.empty))) (.empty))) (.node (.node (.node (.empty)
  (.node (.node (.empty) (.node (.node (.leaf 40470035973448) (.empty)) (.empty))) (.empty)))
  (.empty)) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.leaf
  17956264433446) (.empty)) (.empty))))) (.empty)))))) (.node (.node (.node (.node (.empty) (.node
  (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf 183314758244685)) (.empty))
  (.empty))) (.empty)) (.empty))) (.empty)) (.node (.node (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.node (.leaf 109997050528598) (.empty)) (.empty)))))) (.node
  (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf 50748226062802)) (.empty))
  (.empty))) (.node (.node (.empty) (.node (.node (.leaf 19206220644625) (.empty)) (.empty)))
  (.empty))) (.empty))) (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.empty)
  (.node (.node (.leaf 11353830451588) (.empty)) (.empty))))) (.empty))))) (.node (.node (.node
  (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.leaf
  34183433895836) (.empty)) (.empty)))))) (.node (.node (.node (.empty) (.node (.node (.node
  (.empty) (.leaf 26740428110483)) (.empty)) (.empty))) (.empty)) (.empty))) (.empty)) (.node
  (.node (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.node (.leaf
  48896571858261) (.empty)) (.empty))) (.empty)))) (.node (.node (.empty) (.node (.node (.empty)
  (.node (.node (.leaf 33860828200076) (.empty)) (.empty))) (.empty))) (.empty))) (.empty)))))))
  (.node (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node
  (.node (.empty) (.node (.node (.leaf 330886585000833) (.empty)) (.empty))) (.empty)))
  (.empty)))) (.node (.node (.empty) (.node (.node (.node (.empty) (.node (.node (.node (.empty)
  (.leaf 80069327327383)) (.empty)) (.empty))) (.empty)) (.empty))) (.node (.empty) (.node (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.node (.leaf 65084276122732) (.empty))
  (.empty))))) (.empty))))) (.node (.node (.node (.empty) (.node (.node (.node (.empty) (.node
  (.node (.node (.empty) (.leaf 44754379463514)) (.empty)) (.empty))) (.empty)) (.empty)))
  (.empty)) (.node (.node (.empty) (.node (.node (.node (.empty) (.node (.node (.node (.empty)
  (.leaf 115457254825589)) (.empty)) (.empty))) (.node (.node (.empty) (.node (.node (.leaf
  15814250410253) (.empty)) (.empty))) (.empty))) (.empty))) (.node (.node (.node (.empty) (.node
  (.node (.empty) (.node (.node (.leaf 926478326985113) (.empty)) (.empty))) (.empty))) (.empty))
  (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.leaf 57855573829756)
  (.empty)) (.empty))))) (.empty)))))) (.node (.node (.node (.node (.empty) (.node (.node (.node
  (.empty) (.node (.node (.node (.empty) (.leaf 83905963580828)) (.empty)) (.empty))) (.node
  (.node (.empty) (.node (.node (.leaf 55249929749738) (.empty)) (.empty))) (.empty))) (.empty)))
  (.empty)) (.node (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node
  (.node (.leaf 78271116928331) (.empty)) (.empty)))))) (.node (.node (.node (.empty) (.node
  (.node (.node (.empty) (.leaf 75308743800243)) (.empty)) (.empty))) (.node (.node (.empty)
  (.node (.node (.leaf 44407448848500) (.empty)) (.empty))) (.empty))) (.empty))) (.node (.node
  (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.leaf 46495926462000) (.empty))
  (.empty))))) (.empty)) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node
  (.leaf 17822730228527) (.empty)) (.empty))))) (.empty))))) (.node (.node (.node (.node (.empty)
  (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.leaf 35889308141875) (.empty))
  (.empty)))))) (.node (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf
  147407221682463)) (.empty)) (.empty))) (.empty)) (.empty))) (.empty)) (.node (.node (.node
  (.empty) (.node (.empty) (.node (.node (.empty) (.node (.node (.leaf 22962796324266) (.empty))
  (.empty))) (.empty)))) (.node (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf
  50246736069498)) (.empty)) (.empty))) (.node (.node (.empty) (.node (.node (.leaf
  72533162857740) (.empty)) (.empty))) (.empty))) (.empty))) (.node (.node (.node (.empty) (.node
  (.node (.empty) (.node (.node (.leaf 118963060472016) (.empty)) (.empty))) (.empty))) (.empty))
  (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.leaf 126299249074364)
  (.empty)) (.empty))))) (.empty))))))) (.node (.node (.node (.node (.node (.empty) (.node (.node
  (.node (.empty) (.node (.node (.node (.empty) (.leaf 40655690890887)) (.empty)) (.empty)))
  (.node (.node (.empty) (.node (.node (.leaf 48282471241595) (.empty)) (.empty))) (.empty)))
  (.empty))) (.empty)) (.node (.node (.empty) (.node (.node (.node (.empty) (.node (.node (.node
  (.empty) (.leaf 61813592056194)) (.empty)) (.empty))) (.empty)) (.empty))) (.node (.node (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.node (.leaf 276458564585007) (.empty))
  (.empty))))) (.empty)) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node
  (.leaf 44285404517226) (.empty)) (.empty))))) (.empty))))) (.node (.node (.node (.node (.empty)
  (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.leaf 138817480210837) (.empty))
  (.empty)))))) (.node (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf
  99893026191181)) (.empty)) (.empty))) (.empty)) (.empty))) (.empty)) (.node (.node (.empty)
  (.node (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf 120535528936632)) (.empty))
  (.empty))) (.node (.node (.empty) (.node (.node (.leaf 23433805457898) (.empty)) (.empty)))
  (.empty))) (.empty))) (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.leaf
  95813137389460) (.empty)) (.empty))) (.empty))) (.empty)) (.node (.node (.empty) (.node (.empty)
  (.node (.empty) (.node (.node (.leaf 27668047135044) (.empty)) (.empty))))) (.empty)))))) (.node
  (.node (.node (.node (.empty) (.node (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf
  88710902723178)) (.empty)) (.empty))) (.empty)) (.empty))) (.empty)) (.node (.node (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.leaf 128614254790369)
  (.empty)) (.empty)))))) (.node (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf
  71280755076769)) (.empty)) (.empty))) (.node (.node (.empty) (.node (.node (.leaf
  36169855441508) (.empty)) (.empty))) (.empty))) (.empty))) (.node (.empty) (.node (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.node (.leaf 17878329699886) (.empty))
  (.empty))))) (.empty))))) (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.empty)
  (.node (.empty) (.node (.node (.leaf 82554441076716) (.empty)) (.empty)))))) (.node (.node
  (.node (.empty) (.node (.node (.node (.empty) (.leaf 58885008288770)) (.empty)) (.empty)))
  (.empty)) (.empty))) (.empty)) (.node (.node (.node (.empty) (.node (.empty) (.node (.node
  (.empty) (.node (.node (.leaf 18054379402755) (.empty)) (.empty))) (.empty)))) (.node (.node
  (.empty) (.node (.node (.empty) (.node (.node (.leaf 47120802715612) (.empty)) (.empty)))
  (.empty))) (.empty))) (.empty)))))) (.node (.node (.node (.node (.node (.node (.empty) (.node
  (.node (.empty) (.node (.node (.empty) (.node (.node (.leaf 93193095271794) (.empty)) (.empty)))
  (.empty))) (.empty))) (.empty)) (.node (.node (.empty) (.node (.node (.node (.empty) (.node
  (.node (.node (.empty) (.leaf 42063289411614)) (.empty)) (.empty))) (.empty)) (.empty))) (.node
  (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.leaf 16702074331042)
  (.empty)) (.empty))))) (.empty)) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node
  (.node (.leaf 42299813037366) (.empty)) (.empty))))) (.empty))))) (.node (.node (.node (.empty)
  (.node (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf 55481383441250)) (.empty))
  (.empty))) (.empty)) (.empty))) (.empty)) (.node (.node (.empty) (.node (.node (.node (.empty)
  (.node (.node (.node (.empty) (.leaf 695001666094755)) (.empty)) (.empty))) (.node (.node
  (.empty) (.node (.node (.leaf 20079684745726) (.empty)) (.empty))) (.empty))) (.empty))) (.node
  (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.leaf 146620172267921) (.empty))
  (.empty))) (.empty))) (.empty)) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node
  (.node (.leaf 32520945077394) (.empty)) (.empty))))) (.empty)))))) (.node (.node (.node (.node
  (.empty) (.node (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf 1901747221931819))
  (.empty)) (.empty))) (.node (.node (.empty) (.node (.node (.leaf 155691936845937) (.empty))
  (.empty))) (.empty))) (.empty))) (.empty)) (.node (.node (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.node (.leaf 83173827976974) (.empty)) (.empty)))))) (.node
  (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf 99279145946866)) (.empty))
  (.empty))) (.node (.node (.empty) (.node (.node (.leaf 31006577204112) (.empty)) (.empty)))
  (.empty))) (.empty))) (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.empty)
  (.node (.node (.leaf 20902880212767) (.empty)) (.empty))))) (.empty))))) (.node (.node (.node
  (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.leaf
  42853607488020) (.empty)) (.empty)))))) (.node (.node (.node (.empty) (.node (.node (.node
  (.empty) (.leaf 49464191640342)) (.empty)) (.empty))) (.empty)) (.empty))) (.empty)) (.node
  (.node (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.node (.leaf
  300109853037150) (.empty)) (.empty))) (.empty)))) (.node (.node (.node (.empty) (.node (.node
  (.node (.empty) (.leaf 39631539280925)) (.empty)) (.empty))) (.node (.node (.empty) (.node
  (.node (.leaf 48978456768390) (.empty)) (.empty))) (.empty))) (.empty))) (.empty))))) (.node
  (.node (.node (.node (.node (.empty) (.node (.node (.node (.empty) (.node (.node (.node (.empty)
  (.leaf 199255386507742)) (.empty)) (.empty))) (.node (.node (.empty) (.node (.node (.leaf
  40755803132325) (.empty)) (.empty))) (.empty))) (.empty))) (.empty)) (.node (.node (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.leaf 105014920421078)
  (.empty)) (.empty)))))) (.node (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf
  92414519514456)) (.empty)) (.empty))) (.node (.node (.empty) (.node (.node (.leaf
  141034529176650) (.empty)) (.empty))) (.empty))) (.empty))) (.node (.node (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.node (.leaf 21191174895667) (.empty)) (.empty))))) (.empty))
  (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.leaf 65462665982857)
  (.empty)) (.empty))))) (.empty))))) (.node (.node (.node (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.node (.leaf 49125926517472) (.empty)) (.empty)))))) (.node
  (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf 114439249942406)) (.empty))
  (.empty))) (.empty)) (.empty))) (.empty)) (.node (.node (.node (.empty) (.node (.empty) (.node
  (.node (.empty) (.node (.node (.leaf 50567850994074) (.empty)) (.empty))) (.empty)))) (.node
  (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf 76833215519820)) (.empty))
  (.empty))) (.node (.node (.empty) (.node (.node (.leaf 19949471767061) (.empty)) (.empty)))
  (.empty))) (.empty))) (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.leaf
  88898745523732) (.empty)) (.empty))) (.empty))) (.empty)) (.node (.node (.empty) (.node (.empty)
  (.node (.empty) (.node (.node (.leaf 39867892087750) (.empty)) (.empty))))) (.empty)))))) (.node
  (.node (.node (.node (.empty) (.node (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf
  245704381000408)) (.empty)) (.empty))) (.empty)) (.empty))) (.empty)) (.node (.node (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.leaf 804509838025221)
  (.empty)) (.empty)))))) (.node (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf
  151421881252598)) (.empty)) (.empty))) (.node (.node (.empty) (.node (.node (.leaf
  64246124577050) (.empty)) (.empty))) (.empty))) (.empty))) (.node (.empty) (.node (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.node (.leaf 14087240020399) (.empty))
  (.empty))))) (.empty))))) (.node (.node (.node (.empty) (.node (.node (.node (.empty) (.node
  (.node (.node (.empty) (.leaf 42091544717973)) (.empty)) (.empty))) (.empty)) (.empty))) (.node
  (.empty) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.leaf
  301190282653013) (.empty)) (.empty))))) (.empty)))) (.node (.node (.empty) (.node (.node
  (.empty) (.node (.node (.empty) (.node (.node (.leaf 71849422064464) (.empty)) (.empty)))
  (.empty))) (.empty))) (.empty)))))))

/-- Certificate definition `subTree52Val`. -/
def subTree52Val : NatTree :=
  .node (.node (.node (.node (.node (.node (.node (.node (.empty) (.node (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.node (.leaf 79012053302478) (.empty)) (.empty))))) (.empty)))
  (.node (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.node (.leaf
  37277276452236) (.empty)) (.empty))) (.empty)))) (.node (.node (.node (.empty) (.node (.node
  (.node (.empty) (.leaf 59214496219271)) (.empty)) (.empty))) (.empty)) (.empty)))) (.node (.node
  (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.node (.leaf 85993507134697)
  (.empty)) (.empty))) (.empty)))) (.empty)) (.node (.node (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.node (.leaf 34595226903333) (.empty)) (.empty))))) (.empty)) (.node (.node
  (.node (.empty) (.node (.node (.node (.empty) (.leaf 181842979074034)) (.empty)) (.empty)))
  (.empty)) (.empty))))) (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.empty)
  (.node (.node (.node (.empty) (.leaf 60514942743411)) (.empty)) (.empty))) (.empty)) (.empty))))
  (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.node (.leaf
  24373090879264) (.empty)) (.empty))) (.empty)))) (.empty)) (.node (.node (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.node (.leaf 22474794509649) (.empty)) (.empty))))) (.empty))
  (.node (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf 145210315264230)) (.empty))
  (.empty))) (.empty)) (.empty)))))) (.node (.node (.node (.node (.empty) (.node (.node (.empty)
  (.node (.empty) (.node (.empty) (.node (.node (.leaf 23176686621841) (.empty)) (.empty)))))
  (.empty))) (.node (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.leaf
  37200420481788) (.empty)) (.empty))))) (.node (.empty) (.node (.node (.empty) (.node (.node
  (.leaf 165980760409494) (.empty)) (.empty))) (.empty)))) (.node (.node (.node (.empty) (.node
  (.node (.node (.empty) (.leaf 87198158903767)) (.empty)) (.empty))) (.empty)) (.empty)))) (.node
  (.node (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.node (.leaf
  19994459078715) (.empty)) (.empty))) (.empty)))) (.empty)) (.node (.empty) (.node (.node (.node
  (.empty) (.node (.node (.node (.empty) (.leaf 120082382408571)) (.empty)) (.empty))) (.empty))
  (.empty))))) (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node
  (.node (.leaf 25183985995434) (.empty)) (.empty))) (.empty)))) (.empty)) (.node (.node (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.node (.leaf 155443319526817) (.empty))
  (.empty))))) (.node (.empty) (.node (.node (.empty) (.node (.node (.leaf 39327327639366)
  (.empty)) (.empty))) (.empty)))) (.node (.node (.node (.empty) (.node (.node (.node (.empty)
  (.leaf 115879858316984)) (.empty)) (.empty))) (.empty)) (.empty)))) (.node (.empty) (.node
  (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.leaf 18532931308879)
  (.empty)) (.empty))))) (.empty)) (.empty)))))) (.node (.node (.node (.node (.node (.empty)
  (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.leaf 40982559529238)
  (.empty)) (.empty))))) (.empty))) (.node (.node (.empty) (.node (.empty) (.node (.node (.empty)
  (.node (.node (.leaf 68575783426446) (.empty)) (.empty))) (.empty)))) (.node (.node (.node
  (.empty) (.node (.node (.node (.empty) (.leaf 41641673080350)) (.empty)) (.empty))) (.empty))
  (.empty)))) (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.node
  (.leaf 35560913828129) (.empty)) (.empty))) (.empty)))) (.empty)) (.node (.empty) (.node (.node
  (.node (.empty) (.node (.node (.node (.empty) (.leaf 50868659467844)) (.empty)) (.empty)))
  (.empty)) (.empty))))) (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.node
  (.empty) (.node (.node (.leaf 61060232593816) (.empty)) (.empty))) (.empty)))) (.empty)) (.node
  (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.node (.leaf 32138994034812)
  (.empty)) (.empty))) (.empty)))) (.node (.node (.node (.empty) (.node (.node (.node (.empty)
  (.leaf 35679380960584)) (.empty)) (.empty))) (.empty)) (.empty)))) (.node (.node (.node (.empty)
  (.node (.empty) (.node (.node (.empty) (.node (.node (.leaf 19174187610510) (.empty)) (.empty)))
  (.empty)))) (.empty)) (.node (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node
  (.node (.leaf 35847922118613) (.empty)) (.empty))))) (.empty)) (.empty))))) (.node (.node (.node
  (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.leaf
  56035800516543) (.empty)) (.empty))))) (.empty))) (.node (.node (.node (.empty) (.node (.empty)
  (.node (.empty) (.node (.node (.leaf 30325275138438) (.empty)) (.empty))))) (.empty)) (.node
  (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf 109679529250496)) (.empty))
  (.empty))) (.empty)) (.empty)))) (.node (.node (.node (.empty) (.node (.empty) (.node (.node
  (.empty) (.node (.node (.leaf 38538369923141) (.empty)) (.empty))) (.empty)))) (.empty)) (.node
  (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.leaf 17714193947400)
  (.empty)) (.empty))))) (.empty)) (.node (.node (.node (.empty) (.node (.node (.node (.empty)
  (.leaf 161301317823805)) (.empty)) (.empty))) (.empty)) (.empty))))) (.node (.node (.node (.node
  (.empty) (.node (.empty) (.node (.node (.empty) (.node (.node (.leaf 44650312860802) (.empty))
  (.empty))) (.empty)))) (.empty)) (.node (.node (.node (.empty) (.node (.empty) (.node (.empty)
  (.node (.node (.leaf 63866876921256) (.empty)) (.empty))))) (.empty)) (.node (.node (.node
  (.empty) (.node (.node (.node (.empty) (.leaf 738973813369955)) (.empty)) (.empty))) (.empty))
  (.empty)))) (.node (.node (.empty) (.node (.node (.node (.empty) (.node (.node (.node (.empty)
  (.leaf 164722695662805)) (.empty)) (.empty))) (.empty)) (.empty))) (.node (.node (.node (.empty)
  (.node (.empty) (.node (.empty) (.node (.node (.leaf 32862615823151) (.empty)) (.empty)))))
  (.empty)) (.empty))))))) (.node (.node (.node (.node (.node (.node (.empty) (.node (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.node (.leaf 15346119034746) (.empty))
  (.empty))))) (.empty))) (.node (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node
  (.node (.leaf 24144384700987) (.empty)) (.empty))) (.empty)))) (.node (.node (.node (.empty)
  (.node (.node (.node (.empty) (.leaf 52837200100465)) (.empty)) (.empty))) (.empty)) (.empty))))
  (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.node (.leaf
  15708924239568) (.empty)) (.empty))) (.empty)))) (.empty)) (.node (.empty) (.node (.node (.node
  (.empty) (.node (.node (.node (.empty) (.leaf 42625246411356)) (.empty)) (.empty))) (.empty))
  (.empty))))) (.node (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.node
  (.empty) (.node (.node (.leaf 61669826712830) (.empty)) (.empty))) (.empty)))) (.node (.node
  (.node (.empty) (.node (.node (.node (.empty) (.leaf 50804077350678)) (.empty)) (.empty)))
  (.empty)) (.empty)))) (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.empty)
  (.node (.node (.leaf 42327500916806) (.empty)) (.empty))) (.empty)))) (.empty)) (.node (.node
  (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.leaf 77862839452823) (.empty))
  (.empty))))) (.empty)) (.node (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf
  57212834136172)) (.empty)) (.empty))) (.empty)) (.empty)))))) (.node (.node (.node (.node
  (.empty) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.leaf
  35169864140638) (.empty)) (.empty))))) (.empty))) (.node (.node (.node (.empty) (.node (.empty)
  (.node (.empty) (.node (.node (.leaf 186292453572296) (.empty)) (.empty))))) (.empty)) (.node
  (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf 81339868245339)) (.empty))
  (.empty))) (.empty)) (.empty)))) (.node (.node (.node (.empty) (.node (.empty) (.node (.node
  (.empty) (.node (.node (.leaf 25994720009100) (.empty)) (.empty))) (.empty)))) (.empty)) (.node
  (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.leaf 31333939174330)
  (.empty)) (.empty))))) (.empty)) (.node (.node (.node (.empty) (.node (.node (.node (.empty)
  (.leaf 435530574015008)) (.empty)) (.empty))) (.empty)) (.empty))))) (.node (.node (.node (.node
  (.empty) (.node (.empty) (.node (.node (.empty) (.node (.node (.leaf 28437736895130) (.empty))
  (.empty))) (.empty)))) (.empty)) (.node (.node (.node (.empty) (.node (.empty) (.node (.empty)
  (.node (.node (.leaf 32939862871065) (.empty)) (.empty))))) (.node (.empty) (.node (.node
  (.empty) (.node (.node (.leaf 25989439237476) (.empty)) (.empty))) (.empty)))) (.node (.node
  (.node (.empty) (.node (.node (.node (.empty) (.leaf 53541974619832)) (.empty)) (.empty)))
  (.empty)) (.empty)))) (.node (.empty) (.node (.node (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.node (.leaf 22194602431574) (.empty)) (.empty))))) (.empty)) (.empty))))))
  (.node (.node (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.node (.leaf 26234898501192) (.empty)) (.empty))))) (.empty))) (.node (.node
  (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.leaf 24657306255868) (.empty))
  (.empty))))) (.node (.empty) (.node (.node (.empty) (.node (.node (.leaf 35336292817731)
  (.empty)) (.empty))) (.empty)))) (.node (.node (.node (.empty) (.node (.node (.node (.empty)
  (.leaf 151244193135265)) (.empty)) (.empty))) (.empty)) (.empty)))) (.node (.node (.node
  (.empty) (.node (.empty) (.node (.node (.empty) (.node (.node (.leaf 23923720628806) (.empty))
  (.empty))) (.empty)))) (.empty)) (.node (.empty) (.node (.node (.node (.empty) (.node (.node
  (.node (.empty) (.leaf 95731375172197)) (.empty)) (.empty))) (.empty)) (.empty))))) (.node
  (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.node (.leaf
  38333004544600) (.empty)) (.empty))) (.empty)))) (.empty)) (.node (.node (.empty) (.node
  (.empty) (.node (.node (.empty) (.node (.node (.leaf 197847759712608) (.empty)) (.empty)))
  (.empty)))) (.node (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf 33624621741643))
  (.empty)) (.empty))) (.empty)) (.empty)))) (.node (.node (.node (.empty) (.node (.empty) (.node
  (.node (.empty) (.node (.node (.leaf 33854437419470) (.empty)) (.empty))) (.empty)))) (.empty))
  (.node (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.leaf
  24126259808706) (.empty)) (.empty))))) (.empty)) (.empty))))) (.node (.node (.node (.empty)
  (.node (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.leaf
  58012481420161) (.empty)) (.empty))))) (.empty)) (.node (.node (.node (.empty) (.node (.node
  (.node (.empty) (.leaf 365493726387610)) (.empty)) (.empty))) (.empty)) (.empty)))) (.node
  (.node (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.node (.leaf
  84738138416983) (.empty)) (.empty))) (.empty)))) (.empty)) (.node (.node (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.node (.leaf 38908627444406) (.empty)) (.empty))))) (.empty))
  (.node (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf 133895124599634)) (.empty))
  (.empty))) (.empty)) (.empty))))) (.node (.node (.node (.node (.empty) (.node (.empty) (.node
  (.node (.empty) (.node (.node (.leaf 16676059727195) (.empty)) (.empty))) (.empty)))) (.empty))
  (.node (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.leaf
  22456770575551) (.empty)) (.empty))))) (.empty)) (.node (.node (.node (.empty) (.node (.node
  (.node (.empty) (.leaf 60335616578537)) (.empty)) (.empty))) (.empty)) (.empty)))) (.node (.node
  (.empty) (.node (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf 49371381218761))
  (.empty)) (.empty))) (.empty)) (.empty))) (.node (.node (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.node (.leaf 14482620183672) (.empty)) (.empty))))) (.empty)) (.empty))))))))
  (.node (.node (.node (.node (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.empty)
  (.node (.empty) (.node (.node (.leaf 25896036455937) (.empty)) (.empty))))) (.empty))) (.node
  (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.node (.leaf 18380376290332)
  (.empty)) (.empty))) (.empty)))) (.node (.node (.node (.empty) (.node (.node (.node (.empty)
  (.leaf 183123386475167)) (.empty)) (.empty))) (.empty)) (.empty)))) (.node (.node (.node
  (.empty) (.node (.empty) (.node (.node (.empty) (.node (.node (.leaf 25121272124078) (.empty))
  (.empty))) (.empty)))) (.empty)) (.node (.node (.node (.empty) (.node (.empty) (.node (.empty)
  (.node (.node (.leaf 69376413642173) (.empty)) (.empty))))) (.empty)) (.node (.node (.node
  (.empty) (.node (.node (.node (.empty) (.leaf 84976104036070)) (.empty)) (.empty))) (.empty))
  (.empty))))) (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.empty) (.node (.node
  (.node (.empty) (.leaf 53927746264837)) (.empty)) (.empty))) (.empty)) (.empty)))) (.node (.node
  (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.node (.leaf 22758057760205)
  (.empty)) (.empty))) (.empty)))) (.empty)) (.node (.node (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.node (.leaf 25117790362068) (.empty)) (.empty))))) (.empty)) (.node (.node
  (.node (.empty) (.node (.node (.node (.empty) (.leaf 85999724896152)) (.empty)) (.empty)))
  (.empty)) (.empty)))))) (.node (.node (.node (.node (.empty) (.node (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.node (.leaf 49884054498373) (.empty)) (.empty))))) (.empty)))
  (.node (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.leaf
  69256668916229) (.empty)) (.empty))))) (.empty)) (.node (.node (.node (.empty) (.node (.node
  (.node (.empty) (.leaf 40228965367742)) (.empty)) (.empty))) (.empty)) (.empty)))) (.node (.node
  (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.node (.leaf 39727888342768)
  (.empty)) (.empty))) (.empty)))) (.empty)) (.node (.empty) (.node (.node (.node (.empty) (.node
  (.node (.node (.empty) (.leaf 397892243726523)) (.empty)) (.empty))) (.empty)) (.empty)))))
  (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.node (.leaf
  56551002685653) (.empty)) (.empty))) (.empty)))) (.empty)) (.node (.node (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.node (.leaf 46485325925092) (.empty)) (.empty))))) (.node
  (.empty) (.node (.node (.empty) (.node (.node (.leaf 65985460394375) (.empty)) (.empty)))
  (.empty)))) (.node (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf 81546804832850))
  (.empty)) (.empty))) (.empty)) (.empty)))) (.node (.empty) (.node (.node (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.node (.leaf 42035444332818) (.empty)) (.empty))))) (.empty))
  (.empty)))))) (.node (.node (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.empty)
  (.node (.empty) (.node (.node (.leaf 79614137064932) (.empty)) (.empty))))) (.empty))) (.node
  (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.node (.leaf 39536916216310)
  (.empty)) (.empty))) (.empty)))) (.node (.node (.node (.empty) (.node (.node (.node (.empty)
  (.leaf 73656014488943)) (.empty)) (.empty))) (.empty)) (.empty)))) (.node (.node (.node (.empty)
  (.node (.empty) (.node (.node (.empty) (.node (.node (.leaf 78535591739028) (.empty)) (.empty)))
  (.empty)))) (.empty)) (.node (.empty) (.node (.node (.node (.empty) (.node (.node (.node
  (.empty) (.leaf 166400562918000)) (.empty)) (.empty))) (.empty)) (.empty))))) (.node (.node
  (.node (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.node (.leaf
  80820525382021) (.empty)) (.empty))) (.empty)))) (.empty)) (.node (.node (.empty) (.node
  (.empty) (.node (.node (.empty) (.node (.node (.leaf 49517979382016) (.empty)) (.empty)))
  (.empty)))) (.node (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf 42756411853497))
  (.empty)) (.empty))) (.empty)) (.empty)))) (.node (.node (.node (.empty) (.node (.empty) (.node
  (.node (.empty) (.node (.node (.leaf 14917522854710) (.empty)) (.empty))) (.empty)))) (.empty))
  (.node (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.leaf
  52756001891076) (.empty)) (.empty))))) (.empty)) (.empty))))) (.node (.node (.node (.node
  (.empty) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.leaf
  321508357133165) (.empty)) (.empty))))) (.empty))) (.node (.node (.node (.empty) (.node (.empty)
  (.node (.empty) (.node (.node (.leaf 34417511871855) (.empty)) (.empty))))) (.empty)) (.node
  (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf 77445895798896)) (.empty))
  (.empty))) (.empty)) (.empty)))) (.node (.node (.node (.empty) (.node (.empty) (.node (.node
  (.empty) (.node (.node (.leaf 186951294211177) (.empty)) (.empty))) (.empty)))) (.empty)) (.node
  (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.leaf 14577963964490)
  (.empty)) (.empty))))) (.empty)) (.node (.node (.node (.empty) (.node (.node (.node (.empty)
  (.leaf 79667158439386)) (.empty)) (.empty))) (.empty)) (.empty))))) (.node (.node (.node (.node
  (.empty) (.node (.empty) (.node (.node (.empty) (.node (.node (.leaf 23720104933824) (.empty))
  (.empty))) (.empty)))) (.empty)) (.node (.node (.node (.empty) (.node (.empty) (.node (.empty)
  (.node (.node (.leaf 20072488563254) (.empty)) (.empty))))) (.empty)) (.node (.node (.node
  (.empty) (.node (.node (.node (.empty) (.leaf 170685858467904)) (.empty)) (.empty))) (.empty))
  (.empty)))) (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.node
  (.leaf 7416441839153) (.empty)) (.empty))) (.empty)))) (.node (.node (.node (.empty) (.node
  (.node (.node (.empty) (.leaf 91999346285597)) (.empty)) (.empty))) (.empty)) (.empty))) (.node
  (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.leaf 18392842278764)
  (.empty)) (.empty))))) (.empty)) (.empty))))))) (.node (.node (.node (.node (.node (.node
  (.empty) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.leaf
  21770422251262) (.empty)) (.empty))))) (.empty))) (.node (.node (.empty) (.node (.empty) (.node
  (.node (.empty) (.node (.node (.leaf 21583070785788) (.empty)) (.empty))) (.empty)))) (.node
  (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf 32449694160353)) (.empty))
  (.empty))) (.empty)) (.empty)))) (.node (.node (.node (.empty) (.node (.empty) (.node (.node
  (.empty) (.node (.node (.leaf 19936252143252) (.empty)) (.empty))) (.empty)))) (.empty)) (.node
  (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.leaf 6868017143640)
  (.empty)) (.empty))))) (.empty)) (.node (.node (.node (.empty) (.node (.node (.node (.empty)
  (.leaf 55525138220506)) (.empty)) (.empty))) (.empty)) (.empty))))) (.node (.node (.node (.node
  (.empty) (.node (.empty) (.node (.node (.empty) (.node (.node (.leaf 350286538828447) (.empty))
  (.empty))) (.empty)))) (.empty)) (.node (.node (.empty) (.node (.empty) (.node (.node (.empty)
  (.node (.node (.leaf 36582240894360) (.empty)) (.empty))) (.empty)))) (.node (.node (.node
  (.empty) (.node (.node (.node (.empty) (.leaf 95472705165200)) (.empty)) (.empty))) (.empty))
  (.empty)))) (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.node
  (.leaf 15818996049824) (.empty)) (.empty))) (.empty)))) (.empty)) (.node (.node (.node (.empty)
  (.node (.empty) (.node (.empty) (.node (.node (.leaf 174868267962626) (.empty)) (.empty)))))
  (.empty)) (.empty))))) (.node (.node (.node (.node (.empty) (.node (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.node (.leaf 74559619236842) (.empty)) (.empty))))) (.empty)))
  (.node (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.leaf
  46599547860811) (.empty)) (.empty))))) (.empty)) (.node (.node (.node (.empty) (.node (.node
  (.node (.empty) (.leaf 52784577115083)) (.empty)) (.empty))) (.empty)) (.empty)))) (.node (.node
  (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.node (.leaf 56585030815424)
  (.empty)) (.empty))) (.empty)))) (.empty)) (.node (.node (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.node (.leaf 13774122247541) (.empty)) (.empty))))) (.empty)) (.node (.node
  (.node (.empty) (.node (.node (.node (.empty) (.leaf 108211320103683)) (.empty)) (.empty)))
  (.empty)) (.empty))))) (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.node
  (.empty) (.node (.node (.leaf 85923307827618) (.empty)) (.empty))) (.empty)))) (.empty)) (.node
  (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.leaf 36890114504244)
  (.empty)) (.empty))))) (.empty)) (.node (.node (.node (.empty) (.node (.node (.node (.empty)
  (.leaf 129553290585793)) (.empty)) (.empty))) (.empty)) (.empty)))) (.node (.node (.empty)
  (.node (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf 16291464072998)) (.empty))
  (.empty))) (.empty)) (.empty))) (.node (.node (.node (.empty) (.node (.empty) (.node (.empty)
  (.node (.node (.leaf 72960990081333) (.empty)) (.empty))))) (.empty)) (.empty)))))) (.node
  (.node (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.empty)
  (.node (.node (.leaf 52288371900707) (.empty)) (.empty))))) (.empty))) (.node (.node (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.node (.leaf 62502219192810) (.empty))
  (.empty))))) (.node (.empty) (.node (.node (.empty) (.node (.node (.leaf 49749247065740)
  (.empty)) (.empty))) (.empty)))) (.node (.node (.node (.empty) (.node (.node (.node (.empty)
  (.leaf 47370266101262)) (.empty)) (.empty))) (.empty)) (.empty)))) (.node (.node (.node (.empty)
  (.node (.empty) (.node (.node (.empty) (.node (.node (.leaf 45162608755092) (.empty)) (.empty)))
  (.empty)))) (.empty)) (.node (.empty) (.node (.node (.node (.empty) (.node (.node (.node
  (.empty) (.leaf 82201452750589)) (.empty)) (.empty))) (.empty)) (.empty))))) (.node (.node
  (.node (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.node (.leaf
  54344879700983) (.empty)) (.empty))) (.empty)))) (.empty)) (.node (.node (.empty) (.node
  (.empty) (.node (.node (.empty) (.node (.node (.leaf 73289165641720) (.empty)) (.empty)))
  (.empty)))) (.node (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf 76179227837748))
  (.empty)) (.empty))) (.empty)) (.empty)))) (.node (.empty) (.node (.node (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.node (.leaf 36804894127305) (.empty)) (.empty))))) (.empty))
  (.empty))))) (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.empty) (.node
  (.node (.node (.empty) (.leaf 185035871454505)) (.empty)) (.empty))) (.empty)) (.empty))))
  (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.node (.leaf
  27336629664459) (.empty)) (.empty))) (.empty)))) (.empty)) (.node (.node (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.node (.leaf 20911403080080) (.empty)) (.empty))))) (.empty))
  (.node (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf 70028332350981)) (.empty))
  (.empty))) (.empty)) (.empty))))) (.node (.node (.node (.node (.empty) (.node (.empty) (.node
  (.node (.empty) (.node (.node (.leaf 28208397936653) (.empty)) (.empty))) (.empty)))) (.empty))
  (.node (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.leaf
  17077063303298) (.empty)) (.empty))))) (.empty)) (.node (.node (.node (.empty) (.node (.node
  (.node (.empty) (.leaf 119499441034789)) (.empty)) (.empty))) (.empty)) (.empty)))) (.node
  (.node (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.node (.leaf
  74686992706735) (.empty)) (.empty))) (.empty)))) (.node (.node (.node (.empty) (.node (.node
  (.node (.empty) (.leaf 34398093600351)) (.empty)) (.empty))) (.empty)) (.empty))) (.node (.node
  (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.leaf 23138723855757) (.empty))
  (.empty))))) (.empty)) (.empty))))))))

/-- Certificate definition `subTree53Val`. -/
def subTree53Val : NatTree :=
  .node (.node (.node (.node (.node (.node (.node (.node (.node (.empty) (.node (.node (.empty)
  (.node (.node (.node (.empty) (.leaf 420130367907465)) (.empty)) (.empty))) (.empty))) (.empty))
  (.node (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.leaf
  136164344301812) (.empty)) (.empty))))) (.empty)) (.node (.empty) (.node (.node (.empty) (.node
  (.empty) (.node (.node (.leaf 195903111240924) (.empty)) (.empty)))) (.node (.node (.empty)
  (.node (.node (.leaf 66588222043279) (.empty)) (.empty))) (.empty)))))) (.node (.node (.node
  (.empty) (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf 1337330008086458))
  (.empty)) (.empty))) (.empty))) (.empty)) (.node (.node (.empty) (.node (.empty) (.node (.node
  (.empty) (.node (.node (.leaf 142208044916474) (.empty)) (.empty))) (.empty)))) (.node (.empty)
  (.node (.node (.empty) (.node (.empty) (.node (.node (.leaf 51815075519704) (.empty))
  (.empty)))) (.node (.node (.empty) (.node (.node (.leaf 236999633754117) (.empty)) (.empty)))
  (.empty))))))) (.node (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.node
  (.empty) (.leaf 248720051013075)) (.empty)) (.empty))) (.empty))) (.empty)) (.node (.node (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.node (.leaf 39204595572200) (.empty))
  (.empty))))) (.node (.empty) (.node (.node (.empty) (.node (.node (.leaf 41488839252891)
  (.empty)) (.empty))) (.empty)))) (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node
  (.node (.leaf 443787140884680) (.empty)) (.empty)))) (.node (.node (.empty) (.node (.node (.leaf
  576248675876774) (.empty)) (.empty))) (.empty)))))) (.empty))) (.node (.node (.node (.node
  (.node (.empty) (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf 894601908980689))
  (.empty)) (.empty))) (.empty))) (.empty)) (.node (.empty) (.node (.empty) (.node (.node (.empty)
  (.node (.empty) (.node (.node (.leaf 108167228783029) (.empty)) (.empty)))) (.empty))))) (.node
  (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf
  262646597532143)) (.empty)) (.empty))) (.empty))) (.empty)) (.node (.empty) (.node (.empty)
  (.node (.empty) (.node (.node (.empty) (.node (.node (.leaf 90375316613783) (.empty)) (.empty)))
  (.empty))))))) (.node (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.node
  (.empty) (.leaf 190837723807719)) (.empty)) (.empty))) (.empty))) (.empty)) (.node (.empty)
  (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.node (.leaf 133681154473406)
  (.empty)) (.empty))) (.empty)))))) (.node (.node (.empty) (.node (.empty) (.node (.node (.empty)
  (.node (.empty) (.node (.node (.leaf 75741045021377) (.empty)) (.empty)))) (.empty)))) (.node
  (.empty) (.node (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf 173447771734832))
  (.empty)) (.empty))) (.empty)) (.empty))))))) (.node (.node (.node (.node (.node (.node (.empty)
  (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf 4388158500503976)) (.empty))
  (.empty))) (.empty))) (.empty)) (.node (.node (.node (.empty) (.node (.empty) (.node (.empty)
  (.node (.node (.leaf 70268414273219) (.empty)) (.empty))))) (.empty)) (.node (.empty) (.node
  (.node (.empty) (.node (.empty) (.node (.node (.leaf 435307332660061) (.empty)) (.empty))))
  (.node (.node (.empty) (.node (.node (.leaf 53244731086920) (.empty)) (.empty))) (.empty))))))
  (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf
  602062918683095)) (.empty)) (.empty))) (.empty))) (.empty)) (.node (.empty) (.node (.empty)
  (.node (.empty) (.node (.node (.empty) (.node (.node (.leaf 69978989440731) (.empty)) (.empty)))
  (.empty))))))) (.node (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.node
  (.empty) (.leaf 193661238522982)) (.empty)) (.empty))) (.empty))) (.empty)) (.node (.node (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.node (.leaf 35665889752841) (.empty))
  (.empty))))) (.empty)) (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.node
  (.leaf 351506826630847) (.empty)) (.empty))) (.empty)))))) (.node (.empty) (.node (.empty)
  (.node (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf 81708575029939)) (.empty))
  (.empty))) (.empty)) (.empty)))))) (.node (.node (.node (.node (.node (.empty) (.node (.node
  (.empty) (.node (.node (.node (.empty) (.leaf 361998419339112)) (.empty)) (.empty))) (.empty)))
  (.empty)) (.node (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.node (.leaf
  37930270824038) (.empty)) (.empty))) (.empty)))) (.node (.empty) (.node (.node (.empty) (.node
  (.empty) (.node (.node (.leaf 270943187928917) (.empty)) (.empty)))) (.empty))))) (.empty))
  (.node (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf
  187156701385974)) (.empty)) (.empty))) (.empty))) (.empty)) (.node (.node (.empty) (.node
  (.empty) (.node (.node (.empty) (.node (.node (.leaf 73691660256389) (.empty)) (.empty)))
  (.empty)))) (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.node (.leaf
  41952557836524) (.empty)) (.empty)))) (.node (.node (.empty) (.node (.node (.leaf
  559520145162203) (.empty)) (.empty))) (.empty)))))) (.node (.node (.empty) (.node (.empty)
  (.node (.node (.empty) (.node (.empty) (.node (.node (.leaf 58074057541289) (.empty))
  (.empty)))) (.empty)))) (.node (.empty) (.node (.node (.node (.empty) (.node (.node (.node
  (.empty) (.leaf 397115112469461)) (.empty)) (.empty))) (.empty)) (.empty)))))))) (.node (.node
  (.node (.node (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.node (.empty)
  (.leaf 553089427195038)) (.empty)) (.empty))) (.empty))) (.empty)) (.node (.node (.node (.empty)
  (.node (.empty) (.node (.empty) (.node (.node (.leaf 68833596986087) (.empty)) (.empty)))))
  (.empty)) (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.node (.leaf
  348319366208158) (.empty)) (.empty)))) (.node (.node (.empty) (.node (.node (.leaf
  518100355324782) (.empty)) (.empty))) (.empty)))))) (.node (.node (.node (.empty) (.node (.node
  (.empty) (.node (.node (.node (.empty) (.leaf 264126369820850)) (.empty)) (.empty))) (.empty)))
  (.empty)) (.node (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.node (.leaf
  252160402398240) (.empty)) (.empty))) (.empty)))) (.node (.empty) (.node (.node (.empty) (.node
  (.empty) (.node (.node (.leaf 179187537020025) (.empty)) (.empty)))) (.node (.node (.empty)
  (.node (.node (.leaf 123074892700247) (.empty)) (.empty))) (.empty))))))) (.node (.node (.node
  (.node (.empty) (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf 1495374010027453))
  (.empty)) (.empty))) (.empty))) (.empty)) (.node (.node (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.node (.leaf 31367880666079) (.empty)) (.empty))))) (.empty)) (.node (.empty)
  (.node (.empty) (.node (.node (.empty) (.node (.node (.leaf 123958893063473) (.empty))
  (.empty))) (.empty)))))) (.node (.empty) (.node (.empty) (.node (.node (.node (.empty) (.node
  (.node (.node (.empty) (.leaf 235060646125724)) (.empty)) (.empty))) (.empty)) (.empty))))))
  (.node (.node (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.node (.empty)
  (.leaf 400652133790327)) (.empty)) (.empty))) (.empty))) (.empty)) (.node (.node (.empty) (.node
  (.empty) (.node (.node (.empty) (.node (.node (.leaf 52509131055838) (.empty)) (.empty)))
  (.empty)))) (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.node (.leaf
  67964905017002) (.empty)) (.empty)))) (.empty))))) (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.node (.empty) (.node (.node (.leaf 327370132067154) (.empty))
  (.empty))) (.empty))))))) (.node (.node (.node (.node (.empty) (.node (.node (.empty) (.node
  (.node (.node (.empty) (.leaf 163175059471411)) (.empty)) (.empty))) (.empty))) (.empty)) (.node
  (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.node (.leaf 106931433924520)
  (.empty)) (.empty))) (.empty)))) (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node
  (.node (.leaf 80499624721423) (.empty)) (.empty)))) (.node (.node (.empty) (.node (.node (.leaf
  339304498246609) (.empty)) (.empty))) (.empty)))))) (.node (.node (.empty) (.node (.empty)
  (.node (.node (.empty) (.node (.empty) (.node (.node (.leaf 184887094565016) (.empty))
  (.empty)))) (.empty)))) (.node (.empty) (.node (.node (.node (.empty) (.node (.node (.node
  (.empty) (.leaf 155681678527539)) (.empty)) (.empty))) (.empty)) (.empty))))))) (.node (.node
  (.node (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf
  1482337991509957)) (.empty)) (.empty))) (.empty))) (.empty)) (.node (.node (.node (.empty)
  (.node (.empty) (.node (.empty) (.node (.node (.leaf 101546763176620) (.empty)) (.empty)))))
  (.empty)) (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.node (.leaf
  262497771524618) (.empty)) (.empty)))) (.node (.node (.empty) (.node (.node (.leaf
  100850592603875) (.empty)) (.empty))) (.empty)))))) (.node (.node (.node (.empty) (.node (.node
  (.empty) (.node (.node (.node (.empty) (.leaf 174422994987535)) (.empty)) (.empty))) (.empty)))
  (.empty)) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.node
  (.leaf 219748901727584) (.empty)) (.empty))) (.empty))))))) (.node (.node (.node (.node (.empty)
  (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf 354254894255546)) (.empty))
  (.empty))) (.empty))) (.empty)) (.node (.node (.node (.empty) (.node (.empty) (.node (.empty)
  (.node (.node (.leaf 49381260916838) (.empty)) (.empty))))) (.empty)) (.node (.empty) (.node
  (.empty) (.node (.node (.empty) (.node (.node (.leaf 84949322420368) (.empty)) (.empty)))
  (.empty)))))) (.node (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.empty)
  (.node (.node (.leaf 279626995576404) (.empty)) (.empty)))) (.empty)))) (.node (.empty) (.node
  (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf 112745348846088)) (.empty))
  (.empty))) (.empty)) (.empty)))))) (.node (.node (.node (.node (.node (.empty) (.node (.node
  (.empty) (.node (.node (.node (.empty) (.leaf 919630019379088)) (.empty)) (.empty))) (.empty)))
  (.empty)) (.node (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.node (.leaf
  33268441089896) (.empty)) (.empty))) (.empty)))) (.node (.empty) (.node (.node (.empty) (.node
  (.empty) (.node (.node (.leaf 97829422140014) (.empty)) (.empty)))) (.empty))))) (.empty))
  (.node (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf
  242479663652922)) (.empty)) (.empty))) (.empty))) (.empty)) (.node (.node (.empty) (.node
  (.empty) (.node (.node (.empty) (.node (.node (.leaf 72196844606553) (.empty)) (.empty)))
  (.empty)))) (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.node (.leaf
  397776942169180) (.empty)) (.empty)))) (.node (.node (.empty) (.node (.node (.leaf
  426964396935137) (.empty)) (.empty))) (.empty)))))) (.node (.node (.node (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.node (.leaf 242594821900981) (.empty)) (.empty))))) (.empty))
  (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.node (.leaf 101081002437844)
  (.empty)) (.empty)))) (.node (.node (.empty) (.node (.node (.leaf 234872846348938) (.empty))
  (.empty))) (.empty))))) (.node (.empty) (.node (.node (.node (.empty) (.node (.node (.node
  (.empty) (.leaf 312322043814256)) (.empty)) (.empty))) (.empty)) (.empty))))))))) (.node (.node
  (.node (.node (.node (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.node
  (.empty) (.leaf 328594913576293)) (.empty)) (.empty))) (.empty))) (.empty)) (.node (.node (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.node (.leaf 172347154491054) (.empty))
  (.empty))))) (.empty)) (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.node
  (.leaf 109851306222751) (.empty)) (.empty)))) (.node (.node (.empty) (.node (.node (.leaf
  163668694273513) (.empty)) (.empty))) (.empty)))))) (.node (.node (.node (.empty) (.node (.node
  (.empty) (.node (.node (.node (.empty) (.leaf 421117646812787)) (.empty)) (.empty))) (.empty)))
  (.empty)) (.node (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.node (.leaf
  266255665856005) (.empty)) (.empty))) (.empty)))) (.node (.empty) (.node (.node (.empty) (.node
  (.empty) (.node (.node (.leaf 101473751663678) (.empty)) (.empty)))) (.node (.node (.empty)
  (.node (.node (.leaf 301781297502719) (.empty)) (.empty))) (.empty))))))) (.node (.node (.node
  (.node (.empty) (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf 540097977644190))
  (.empty)) (.empty))) (.empty))) (.empty)) (.node (.node (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.node (.leaf 68880774453054) (.empty)) (.empty))))) (.node (.empty) (.node
  (.node (.empty) (.node (.node (.leaf 145383534485285) (.empty)) (.empty))) (.empty)))) (.node
  (.empty) (.node (.empty) (.node (.node (.empty) (.node (.node (.leaf 207422836517226) (.empty))
  (.empty))) (.empty)))))) (.empty))) (.node (.node (.node (.node (.node (.empty) (.node (.node
  (.empty) (.node (.node (.node (.empty) (.leaf 1182690030516991)) (.empty)) (.empty))) (.empty)))
  (.empty)) (.node (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.node (.leaf
  220146835145940) (.empty)) (.empty))) (.empty)))) (.node (.empty) (.node (.node (.empty) (.node
  (.empty) (.node (.node (.leaf 58490440422194) (.empty)) (.empty)))) (.empty))))) (.node (.empty)
  (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.node (.leaf
  120746356666529) (.empty)) (.empty))) (.empty))))))) (.node (.node (.node (.node (.empty) (.node
  (.node (.empty) (.node (.node (.node (.empty) (.leaf 293594317447691)) (.empty)) (.empty)))
  (.empty))) (.empty)) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.empty)
  (.node (.node (.leaf 450132938020737) (.empty)) (.empty))) (.empty)))))) (.node (.node (.empty)
  (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.node (.leaf 91999193934000)
  (.empty)) (.empty)))) (.empty)))) (.node (.empty) (.node (.node (.node (.empty) (.node (.node
  (.node (.empty) (.leaf 89233081724592)) (.empty)) (.empty))) (.empty)) (.empty))))))) (.node
  (.node (.node (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.node (.empty)
  (.leaf 9552521103313222)) (.empty)) (.empty))) (.empty))) (.empty)) (.node (.node (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.node (.leaf 186312777836374) (.empty))
  (.empty))))) (.empty)) (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.node
  (.leaf 119943825224272) (.empty)) (.empty)))) (.node (.node (.empty) (.node (.node (.leaf
  67039509059215) (.empty)) (.empty))) (.empty)))))) (.node (.node (.node (.empty) (.node (.node
  (.empty) (.node (.node (.node (.empty) (.leaf 172115006781148)) (.empty)) (.empty))) (.empty)))
  (.empty)) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.node
  (.leaf 71050830448018) (.empty)) (.empty))) (.empty))))))) (.node (.node (.node (.node (.empty)
  (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf 224237750539376)) (.empty))
  (.empty))) (.empty))) (.empty)) (.node (.node (.node (.empty) (.node (.empty) (.node (.empty)
  (.node (.node (.leaf 76633341475001) (.empty)) (.empty))))) (.empty)) (.node (.empty) (.node
  (.empty) (.node (.node (.empty) (.node (.node (.leaf 94503337745451) (.empty)) (.empty)))
  (.empty)))))) (.node (.empty) (.node (.empty) (.node (.node (.node (.empty) (.node (.node (.node
  (.empty) (.leaf 71716073645881)) (.empty)) (.empty))) (.empty)) (.empty)))))) (.node (.node
  (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf
  812946102147598)) (.empty)) (.empty))) (.empty))) (.empty)) (.node (.node (.empty) (.node
  (.empty) (.node (.node (.empty) (.node (.node (.leaf 62615046730266) (.empty)) (.empty)))
  (.empty)))) (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.node (.leaf
  139918737624559) (.empty)) (.empty)))) (.empty))))) (.empty)) (.node (.node (.node (.node
  (.empty) (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf 326116088663161)) (.empty))
  (.empty))) (.empty))) (.empty)) (.node (.node (.empty) (.node (.empty) (.node (.node (.empty)
  (.node (.node (.leaf 152509217114167) (.empty)) (.empty))) (.empty)))) (.node (.empty) (.node
  (.node (.empty) (.node (.empty) (.node (.node (.leaf 79731893097145) (.empty)) (.empty))))
  (.node (.node (.empty) (.node (.node (.leaf 3553139638258808) (.empty)) (.empty))) (.empty))))))
  (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.leaf
  1970885439245356) (.empty)) (.empty))))) (.empty)) (.node (.empty) (.node (.node (.empty) (.node
  (.empty) (.node (.node (.leaf 50423231365160) (.empty)) (.empty)))) (.empty)))) (.node (.empty)
  (.node (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf 157282041617313)) (.empty))
  (.empty))) (.empty)) (.empty)))))))) (.node (.node (.node (.node (.node (.node (.node (.empty)
  (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf 575927156360917)) (.empty))
  (.empty))) (.empty))) (.empty)) (.node (.node (.node (.empty) (.node (.empty) (.node (.empty)
  (.node (.node (.leaf 146078925578967) (.empty)) (.empty))))) (.empty)) (.node (.empty) (.node
  (.node (.empty) (.node (.empty) (.node (.node (.leaf 2810232837330082) (.empty)) (.empty))))
  (.node (.node (.empty) (.node (.node (.leaf 101803933005034) (.empty)) (.empty))) (.empty))))))
  (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf
  341985875818990)) (.empty)) (.empty))) (.empty))) (.empty)) (.node (.node (.empty) (.node
  (.empty) (.node (.node (.empty) (.node (.node (.leaf 2006921140271686) (.empty)) (.empty)))
  (.empty)))) (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.node (.leaf
  60982199274624) (.empty)) (.empty))) (.empty))))))) (.node (.node (.node (.node (.empty) (.node
  (.node (.empty) (.node (.node (.node (.empty) (.leaf 325398027874720)) (.empty)) (.empty)))
  (.empty))) (.empty)) (.node (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node
  (.leaf 58903556982350) (.empty)) (.empty))))) (.empty)) (.node (.empty) (.node (.empty) (.node
  (.node (.empty) (.node (.node (.leaf 182178794339002) (.empty)) (.empty))) (.empty)))))) (.node
  (.empty) (.node (.empty) (.node (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf
  135346742469040)) (.empty)) (.empty))) (.empty)) (.empty)))))) (.node (.node (.node (.node
  (.node (.empty) (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf 638867248686718))
  (.empty)) (.empty))) (.empty))) (.empty)) (.node (.node (.empty) (.node (.empty) (.node (.node
  (.empty) (.node (.node (.leaf 81171033307958) (.empty)) (.empty))) (.empty)))) (.node (.empty)
  (.node (.node (.empty) (.node (.empty) (.node (.node (.leaf 74402501089747) (.empty))
  (.empty)))) (.empty))))) (.empty)) (.node (.node (.node (.node (.empty) (.node (.node (.empty)
  (.node (.node (.node (.empty) (.leaf 327736679806276)) (.empty)) (.empty))) (.empty))) (.empty))
  (.node (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.node (.leaf
  195360151346411) (.empty)) (.empty))) (.empty)))) (.node (.empty) (.node (.node (.empty) (.node
  (.empty) (.node (.node (.leaf 53076590030944) (.empty)) (.empty)))) (.node (.node (.empty)
  (.node (.node (.leaf 150578038454669) (.empty)) (.empty))) (.empty)))))) (.node (.node (.empty)
  (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.node (.leaf 59163552570347)
  (.empty)) (.empty)))) (.empty)))) (.node (.empty) (.node (.node (.node (.empty) (.node (.node
  (.node (.empty) (.leaf 311705628808417)) (.empty)) (.empty))) (.empty)) (.empty))))))) (.node
  (.node (.node (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.node (.empty)
  (.leaf 1148451865129179)) (.empty)) (.empty))) (.empty))) (.empty)) (.node (.empty) (.node
  (.empty) (.node (.node (.empty) (.node (.empty) (.node (.node (.leaf 348207379862886) (.empty))
  (.empty)))) (.empty))))) (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.node
  (.node (.empty) (.leaf 138191872623168)) (.empty)) (.empty))) (.empty))) (.empty)) (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.node (.leaf
  108702895380849) (.empty)) (.empty))) (.empty))))))) (.node (.node (.node (.node (.empty) (.node
  (.node (.empty) (.node (.node (.node (.empty) (.leaf 592976659544621)) (.empty)) (.empty)))
  (.empty))) (.empty)) (.node (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node
  (.leaf 207042368038257) (.empty)) (.empty))))) (.empty)) (.node (.empty) (.node (.empty) (.node
  (.node (.empty) (.node (.node (.leaf 73263775482601) (.empty)) (.empty))) (.empty)))))) (.node
  (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.node (.leaf
  102636222676412) (.empty)) (.empty)))) (.empty)))) (.node (.empty) (.node (.node (.node (.empty)
  (.node (.node (.node (.empty) (.leaf 470027993340375)) (.empty)) (.empty))) (.empty))
  (.empty)))))) (.node (.node (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.node
  (.node (.empty) (.leaf 475386010786085)) (.empty)) (.empty))) (.empty))) (.empty)) (.node (.node
  (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.leaf 138006373924991) (.empty))
  (.empty))))) (.node (.empty) (.node (.node (.empty) (.node (.node (.leaf 72780311269363)
  (.empty)) (.empty))) (.empty)))) (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node
  (.node (.leaf 159277309636718) (.empty)) (.empty)))) (.empty))))) (.empty)) (.node (.node (.node
  (.node (.empty) (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf 882135726608493))
  (.empty)) (.empty))) (.empty))) (.empty)) (.node (.node (.empty) (.node (.empty) (.node (.node
  (.empty) (.node (.node (.leaf 180722049135338) (.empty)) (.empty))) (.empty)))) (.node (.empty)
  (.node (.node (.empty) (.node (.empty) (.node (.node (.leaf 124936145785724) (.empty))
  (.empty)))) (.node (.node (.empty) (.node (.node (.leaf 135247440925054) (.empty)) (.empty)))
  (.empty)))))) (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node
  (.leaf 256364807633051) (.empty)) (.empty))))) (.empty)) (.node (.empty) (.node (.node (.empty)
  (.node (.empty) (.node (.node (.leaf 251152515515070) (.empty)) (.empty)))) (.node (.node
  (.empty) (.node (.node (.leaf 133165262656589) (.empty)) (.empty))) (.empty))))) (.node (.empty)
  (.node (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf 159607496612729)) (.empty))
  (.empty))) (.empty)) (.empty)))))))))

/-- Certificate definition `subTree54Val`. -/
def subTree54Val : NatTree :=
  .node (.node (.node (.node (.node (.node (.node (.node (.node (.node (.node (.empty) (.node
  (.empty) (.node (.node (.leaf 44807762486943) (.empty)) (.empty)))) (.empty)) (.empty))
  (.empty)) (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf
  89990853182190)) (.empty)) (.empty))) (.empty))) (.empty))) (.node (.node (.empty) (.node
  (.empty) (.node (.node (.empty) (.node (.empty) (.node (.node (.leaf 39163007163685) (.empty))
  (.empty)))) (.empty)))) (.empty))) (.node (.node (.node (.node (.node (.empty) (.node (.empty)
  (.node (.empty) (.node (.node (.leaf 128189186782359) (.empty)) (.empty))))) (.empty)) (.node
  (.empty) (.node (.empty) (.node (.node (.empty) (.node (.node (.leaf 161035920528519) (.empty))
  (.empty))) (.empty))))) (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.node
  (.empty) (.leaf 113505585068534)) (.empty)) (.empty))) (.empty))) (.empty))) (.node (.node
  (.node (.empty) (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf 278318060033831))
  (.empty)) (.empty))) (.empty))) (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node
  (.node (.leaf 25380646595079) (.empty)) (.empty)))) (.empty)))) (.node (.empty) (.node (.empty)
  (.node (.empty) (.node (.node (.empty) (.node (.node (.leaf 29760794966672) (.empty)) (.empty)))
  (.empty)))))))) (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node
  (.node (.empty) (.node (.node (.leaf 295157063767164) (.empty)) (.empty))) (.empty))))) (.node
  (.node (.empty) (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf 492043016277981))
  (.empty)) (.empty))) (.empty))) (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node
  (.node (.leaf 42532609418060) (.empty)) (.empty))) (.empty)))))) (.node (.node (.empty) (.node
  (.empty) (.node (.node (.empty) (.node (.empty) (.node (.node (.leaf 236017187049418) (.empty))
  (.empty)))) (.empty)))) (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.empty)
  (.node (.node (.leaf 135254937870254) (.empty)) (.empty)))) (.empty)))))) (.node (.node (.node
  (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.leaf 222414950783196)
  (.empty)) (.empty))))) (.empty)) (.empty)) (.node (.node (.empty) (.node (.node (.empty) (.node
  (.node (.node (.empty) (.leaf 484523027650942)) (.empty)) (.empty))) (.empty))) (.node (.empty)
  (.node (.node (.empty) (.node (.empty) (.node (.node (.leaf 34451866274132) (.empty))
  (.empty)))) (.empty))))) (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.node
  (.node (.empty) (.leaf 158550045175673)) (.empty)) (.empty))) (.empty))) (.node (.empty) (.node
  (.empty) (.node (.node (.empty) (.node (.node (.leaf 177772920541667) (.empty)) (.empty)))
  (.empty))))) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node
  (.node (.leaf 272978036802646) (.empty)) (.empty))) (.empty))))))))) (.node (.node (.node (.node
  (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.leaf 114063371330504)
  (.empty)) (.empty)))) (.empty)) (.empty)) (.empty)) (.node (.node (.empty) (.node (.node
  (.empty) (.node (.node (.node (.empty) (.leaf 179223174037571)) (.empty)) (.empty))) (.empty)))
  (.empty))) (.node (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node
  (.node (.leaf 98127800096437) (.empty)) (.empty)))) (.empty)))) (.node (.empty) (.node (.empty)
  (.node (.node (.empty) (.node (.empty) (.node (.node (.leaf 55905956573715) (.empty))
  (.empty)))) (.empty)))))) (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.node (.leaf 921586576894157) (.empty)) (.empty))))) (.empty)) (.empty)) (.node
  (.node (.empty) (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf 269250424942556))
  (.empty)) (.empty))) (.empty))) (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node
  (.node (.leaf 39568258009714) (.empty)) (.empty)))) (.empty))))) (.node (.node (.node (.empty)
  (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf 127272041264920)) (.empty))
  (.empty))) (.empty))) (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.node
  (.leaf 43249491467632) (.empty)) (.empty)))) (.empty)))) (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.node (.empty) (.node (.node (.leaf 71032770077544) (.empty)) (.empty)))
  (.empty)))))))) (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node
  (.node (.empty) (.node (.node (.leaf 1208533862141316) (.empty)) (.empty))) (.empty))))) (.node
  (.node (.empty) (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf 228213537763341))
  (.empty)) (.empty))) (.empty))) (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node
  (.node (.leaf 48625304365751) (.empty)) (.empty))) (.empty)))))) (.node (.node (.node (.empty)
  (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf 658295055081212)) (.empty))
  (.empty))) (.empty))) (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.node
  (.leaf 60632741659252) (.empty)) (.empty)))) (.empty)))) (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.node (.empty) (.node (.node (.leaf 51147017281353) (.empty)) (.empty)))
  (.empty))))))) (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node
  (.empty) (.node (.node (.leaf 101069505512479) (.empty)) (.empty)))) (.empty)))) (.node (.node
  (.empty) (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf 293975317075167)) (.empty))
  (.empty))) (.empty))) (.empty))) (.node (.node (.node (.empty) (.node (.node (.empty) (.node
  (.node (.node (.empty) (.leaf 169907283184312)) (.empty)) (.empty))) (.empty))) (.node (.empty)
  (.node (.empty) (.node (.node (.empty) (.node (.node (.leaf 70770532683299) (.empty)) (.empty)))
  (.empty))))) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node
  (.node (.leaf 112095400650523) (.empty)) (.empty))) (.empty)))))))))) (.node (.node (.node
  (.node (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.leaf
  79748863444150) (.empty)) (.empty)))) (.empty)) (.empty)) (.empty)) (.node (.node (.empty)
  (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf 101807121097856)) (.empty))
  (.empty))) (.empty))) (.empty))) (.node (.node (.empty) (.node (.empty) (.node (.node (.empty)
  (.node (.empty) (.node (.node (.leaf 36807965991438) (.empty)) (.empty)))) (.empty))))
  (.empty))) (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node
  (.node (.leaf 61034768773871) (.empty)) (.empty))))) (.empty)) (.empty)) (.node (.node (.empty)
  (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf 178262960910644)) (.empty))
  (.empty))) (.empty))) (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.node
  (.leaf 49562687962510) (.empty)) (.empty)))) (.empty))))) (.node (.node (.node (.empty) (.node
  (.node (.empty) (.node (.node (.node (.empty) (.leaf 230396687684862)) (.empty)) (.empty)))
  (.empty))) (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.node (.leaf
  33225897363927) (.empty)) (.empty)))) (.empty)))) (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.node (.empty) (.node (.node (.leaf 31715261807958) (.empty)) (.empty)))
  (.empty)))))))) (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node
  (.node (.empty) (.node (.node (.leaf 91700710857530) (.empty)) (.empty))) (.empty))))) (.node
  (.node (.empty) (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf 84471216771349))
  (.empty)) (.empty))) (.empty))) (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node
  (.node (.leaf 39615352512738) (.empty)) (.empty))) (.empty)))))) (.node (.node (.node (.empty)
  (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf 453487946498525)) (.empty))
  (.empty))) (.empty))) (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.node
  (.leaf 28839814704750) (.empty)) (.empty)))) (.empty)))) (.node (.empty) (.node (.empty) (.node
  (.node (.empty) (.node (.empty) (.node (.node (.leaf 196991732386435) (.empty)) (.empty))))
  (.empty)))))) (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.empty) (.node (.node
  (.node (.empty) (.leaf 731824661613495)) (.empty)) (.empty))) (.empty))) (.empty))) (.node
  (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf
  532320553947364)) (.empty)) (.empty))) (.empty))) (.node (.empty) (.node (.empty) (.node (.node
  (.empty) (.node (.node (.leaf 82596445942360) (.empty)) (.empty))) (.empty))))) (.node (.empty)
  (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.node (.leaf 37804113400053)
  (.empty)) (.empty))) (.empty))))))))) (.node (.node (.node (.node (.empty) (.node (.node
  (.empty) (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf 79279943374310)) (.empty))
  (.empty))) (.empty))) (.empty))) (.node (.node (.empty) (.node (.empty) (.node (.node (.empty)
  (.node (.empty) (.node (.node (.leaf 32747108887451) (.empty)) (.empty)))) (.empty)))) (.node
  (.empty) (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.node (.leaf
  64313355424095) (.empty)) (.empty)))) (.empty)))))) (.node (.node (.node (.node (.node (.empty)
  (.node (.empty) (.node (.empty) (.node (.node (.leaf 70701032946068) (.empty)) (.empty)))))
  (.empty)) (.empty)) (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.node (.empty)
  (.leaf 3030120948938842)) (.empty)) (.empty))) (.empty))) (.node (.empty) (.node (.node (.empty)
  (.node (.empty) (.node (.node (.leaf 32035622275908) (.empty)) (.empty)))) (.empty))))) (.node
  (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf
  300938251726756)) (.empty)) (.empty))) (.empty))) (.node (.empty) (.node (.empty) (.node (.node
  (.empty) (.node (.node (.leaf 258612474331433) (.empty)) (.empty))) (.empty))))) (.node (.empty)
  (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.node (.leaf 33513660558360)
  (.empty)) (.empty))) (.empty)))))))) (.node (.node (.node (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.node (.empty) (.node (.node (.leaf 77990377968522) (.empty)) (.empty)))
  (.empty))))) (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf
  120605634343697)) (.empty)) (.empty))) (.empty))) (.node (.empty) (.node (.empty) (.node (.node
  (.empty) (.node (.node (.leaf 60484058952428) (.empty)) (.empty))) (.empty)))))) (.node (.node
  (.node (.empty) (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf 461958169378158))
  (.empty)) (.empty))) (.empty))) (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node
  (.node (.leaf 27122365660229) (.empty)) (.empty)))) (.empty)))) (.node (.empty) (.node (.empty)
  (.node (.empty) (.node (.node (.empty) (.node (.node (.leaf 39198955084871) (.empty)) (.empty)))
  (.empty))))))) (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node
  (.empty) (.node (.node (.leaf 70426559201187) (.empty)) (.empty)))) (.empty)))) (.node (.node
  (.empty) (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf 406544829489714)) (.empty))
  (.empty))) (.empty))) (.empty))) (.node (.node (.node (.empty) (.node (.node (.empty) (.node
  (.node (.node (.empty) (.leaf 119870623738640)) (.empty)) (.empty))) (.empty))) (.empty)) (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.node (.leaf
  42320335011953) (.empty)) (.empty))) (.empty))))))))))) (.node (.node (.node (.node (.node
  (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.leaf
  122085645820394) (.empty)) (.empty)))) (.empty)) (.empty)) (.empty)) (.node (.node (.empty)
  (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf 174444358142367)) (.empty))
  (.empty))) (.empty))) (.empty))) (.node (.node (.empty) (.node (.empty) (.node (.node (.empty)
  (.node (.empty) (.node (.node (.leaf 57980969543052) (.empty)) (.empty)))) (.empty))))
  (.empty))) (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node
  (.node (.leaf 92037938161178) (.empty)) (.empty))))) (.empty)) (.empty)) (.node (.node (.empty)
  (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf 262904793547049)) (.empty))
  (.empty))) (.empty))) (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.node
  (.leaf 168254764920239) (.empty)) (.empty)))) (.empty))))) (.node (.node (.node (.empty) (.node
  (.node (.empty) (.node (.node (.node (.empty) (.leaf 381759107836773)) (.empty)) (.empty)))
  (.empty))) (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.node (.leaf
  57166674711688) (.empty)) (.empty)))) (.empty)))) (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.node (.empty) (.node (.node (.leaf 47351997569255) (.empty)) (.empty)))
  (.empty)))))))) (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node
  (.node (.empty) (.node (.node (.leaf 195710925034240) (.empty)) (.empty))) (.empty))))) (.node
  (.node (.empty) (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf 154097634258103))
  (.empty)) (.empty))) (.empty))) (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node
  (.node (.leaf 59766153048108) (.empty)) (.empty))) (.empty)))))) (.node (.node (.node (.empty)
  (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf 673683885188719)) (.empty))
  (.empty))) (.empty))) (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.node
  (.leaf 54278146095273) (.empty)) (.empty)))) (.empty)))) (.node (.empty) (.node (.empty) (.node
  (.node (.empty) (.node (.empty) (.node (.node (.leaf 141478464157631) (.empty)) (.empty))))
  (.empty)))))) (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.empty) (.node (.node
  (.node (.empty) (.leaf 486379202813653)) (.empty)) (.empty))) (.empty))) (.node (.empty) (.node
  (.node (.empty) (.node (.empty) (.node (.node (.leaf 93909511712127) (.empty)) (.empty))))
  (.empty))))) (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.node (.empty)
  (.leaf 181362829193100)) (.empty)) (.empty))) (.empty))) (.node (.empty) (.node (.empty) (.node
  (.node (.empty) (.node (.node (.leaf 263513533117276) (.empty)) (.empty))) (.empty))))) (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.node (.leaf
  81385686946606) (.empty)) (.empty))) (.empty))))))))) (.node (.node (.node (.node (.node (.node
  (.node (.node (.empty) (.node (.empty) (.node (.node (.leaf 495175173292402) (.empty))
  (.empty)))) (.empty)) (.empty)) (.empty)) (.node (.node (.empty) (.node (.node (.empty) (.node
  (.node (.node (.empty) (.leaf 104224842897132)) (.empty)) (.empty))) (.empty))) (.empty)))
  (.node (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.node
  (.leaf 56309390870292) (.empty)) (.empty)))) (.empty)))) (.node (.empty) (.node (.empty) (.node
  (.node (.empty) (.node (.empty) (.node (.node (.leaf 85836966470414) (.empty)) (.empty))))
  (.empty)))))) (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node
  (.node (.leaf 211371711213800) (.empty)) (.empty))))) (.empty)) (.empty)) (.node (.node (.empty)
  (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf 1335206334845929)) (.empty))
  (.empty))) (.empty))) (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.node
  (.leaf 71224690343891) (.empty)) (.empty)))) (.empty))))) (.node (.node (.node (.empty) (.node
  (.node (.empty) (.node (.node (.node (.empty) (.leaf 110880729128323)) (.empty)) (.empty)))
  (.empty))) (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.node (.leaf
  156966503685718) (.empty)) (.empty)))) (.node (.node (.empty) (.node (.node (.leaf
  1163783336000172) (.empty)) (.empty))) (.empty))))) (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.node (.empty) (.node (.node (.leaf 44717615433098) (.empty)) (.empty)))
  (.empty)))))))) (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node
  (.node (.empty) (.node (.node (.leaf 192438976681080) (.empty)) (.empty))) (.empty))))) (.node
  (.node (.empty) (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf 330086957462970))
  (.empty)) (.empty))) (.empty))) (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node
  (.node (.leaf 69306907268685) (.empty)) (.empty))) (.empty)))))) (.node (.node (.node (.empty)
  (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf 2946477332276942)) (.empty))
  (.empty))) (.empty))) (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.node
  (.leaf 73594172061931) (.empty)) (.empty)))) (.empty)))) (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.node (.empty) (.node (.node (.leaf 58123163291351) (.empty)) (.empty)))
  (.empty))))))) (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.empty)
  (.node (.node (.leaf 175417068123012) (.empty)) (.empty))))) (.empty)) (.node (.empty) (.node
  (.node (.empty) (.node (.empty) (.node (.node (.leaf 87948437100441) (.empty)) (.empty))))
  (.empty)))) (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf
  196045743684087)) (.empty)) (.empty))) (.empty))) (.empty))) (.node (.node (.node (.empty)
  (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf 220038203495675)) (.empty))
  (.empty))) (.empty))) (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.node
  (.leaf 147414879385461) (.empty)) (.empty))) (.empty))))) (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.node (.empty) (.node (.node (.leaf 98496999986244) (.empty)) (.empty)))
  (.empty)))))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.node (.empty) (.node
  (.empty) (.node (.node (.leaf 100327642153510) (.empty)) (.empty)))) (.empty)) (.empty)) (.node
  (.empty) (.node (.empty) (.node (.node (.empty) (.node (.node (.leaf 233592929233992) (.empty))
  (.empty))) (.empty))))) (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.node
  (.empty) (.leaf 302968625028634)) (.empty)) (.empty))) (.empty))) (.empty))) (.node (.node
  (.empty) (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.node (.leaf
  85190832213483) (.empty)) (.empty)))) (.empty)))) (.node (.empty) (.node (.empty) (.node (.node
  (.empty) (.node (.empty) (.node (.node (.leaf 118331070453386) (.empty)) (.empty))))
  (.empty)))))) (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node
  (.node (.leaf 150300577344755) (.empty)) (.empty))))) (.empty)) (.empty)) (.node (.node (.empty)
  (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf 308369328424934)) (.empty))
  (.empty))) (.empty))) (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.node
  (.leaf 56996273135254) (.empty)) (.empty)))) (.empty))))) (.node (.node (.node (.empty) (.node
  (.node (.empty) (.node (.node (.node (.empty) (.leaf 103384887108988)) (.empty)) (.empty)))
  (.empty))) (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.node (.leaf
  49377961891870) (.empty)) (.empty)))) (.empty)))) (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.node (.empty) (.node (.node (.leaf 85746166066862) (.empty)) (.empty)))
  (.empty)))))))) (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node
  (.node (.empty) (.node (.node (.leaf 279789281751012) (.empty)) (.empty))) (.empty))))) (.node
  (.node (.empty) (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf 125759346392395))
  (.empty)) (.empty))) (.empty))) (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node
  (.node (.leaf 88137922944530) (.empty)) (.empty))) (.empty)))))) (.node (.node (.node (.empty)
  (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf 212435201927602)) (.empty))
  (.empty))) (.empty))) (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.node
  (.leaf 38257647738059) (.empty)) (.empty)))) (.empty)))) (.node (.empty) (.node (.empty) (.node
  (.node (.empty) (.node (.empty) (.node (.node (.leaf 890659143021837) (.empty)) (.empty))))
  (.node (.node (.empty) (.node (.node (.leaf 186360433897859) (.empty)) (.empty))) (.empty)))))))
  (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node
  (.node (.leaf 441823532331641) (.empty)) (.empty)))) (.empty)))) (.node (.node (.empty) (.node
  (.node (.empty) (.node (.node (.node (.empty) (.leaf 229495508116339)) (.empty)) (.empty)))
  (.empty))) (.empty))) (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.node
  (.empty) (.leaf 737257362936712)) (.empty)) (.empty))) (.empty))) (.node (.empty) (.node
  (.empty) (.node (.node (.empty) (.node (.node (.leaf 107804482908984) (.empty)) (.empty)))
  (.empty))))) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node
  (.node (.leaf 64486902502969) (.empty)) (.empty))) (.empty))))))))) (.node (.node (.node (.node
  (.empty) (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf
  135680940121370)) (.empty)) (.empty))) (.empty))) (.node (.empty) (.node (.empty) (.node (.node
  (.empty) (.node (.node (.leaf 115571726864813) (.empty)) (.empty))) (.empty)))))) (.node (.node
  (.empty) (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.node (.leaf
  70805969529842) (.empty)) (.empty)))) (.empty)))) (.node (.empty) (.node (.empty) (.node (.node
  (.empty) (.node (.empty) (.node (.node (.leaf 200961322320363) (.empty)) (.empty))))
  (.empty)))))) (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node
  (.node (.leaf 147385317889563) (.empty)) (.empty))))) (.empty)) (.empty)) (.node (.node (.empty)
  (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf 697266340827025)) (.empty))
  (.empty))) (.empty))) (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.node
  (.leaf 48858889706436) (.empty)) (.empty)))) (.empty))))) (.node (.node (.node (.empty) (.node
  (.node (.empty) (.node (.node (.node (.empty) (.leaf 155987143275900)) (.empty)) (.empty)))
  (.empty))) (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.node (.leaf
  179886717004326) (.empty)) (.empty))) (.empty))))) (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.node (.empty) (.node (.node (.leaf 63212694524509) (.empty)) (.empty)))
  (.empty)))))))) (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node
  (.node (.empty) (.node (.node (.leaf 116483354597282) (.empty)) (.empty))) (.empty))))) (.node
  (.node (.empty) (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf 215684873697185))
  (.empty)) (.empty))) (.empty))) (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node
  (.node (.leaf 202761320736212) (.empty)) (.empty))) (.empty)))))) (.node (.node (.node (.empty)
  (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf 182765272373129)) (.empty))
  (.empty))) (.empty))) (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.node
  (.leaf 40419515500095) (.empty)) (.empty)))) (.empty)))) (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.node (.empty) (.node (.node (.leaf 67258439206934) (.empty)) (.empty)))
  (.empty))))))) (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node
  (.empty) (.node (.node (.leaf 107403058609565) (.empty)) (.empty)))) (.empty)))) (.node (.node
  (.empty) (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf 577159692218364)) (.empty))
  (.empty))) (.empty))) (.empty))) (.node (.node (.node (.empty) (.node (.node (.empty) (.node
  (.node (.node (.empty) (.leaf 189924795327711)) (.empty)) (.empty))) (.empty))) (.empty)) (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.node (.leaf
  66606605422976) (.empty)) (.empty))) (.empty)))))))))))

end Papers.arxiv_2110_07264
