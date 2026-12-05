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
# Precomputed sparse incoming-weight trees (block 11) for Theorem 1.1
-/

@[expose] public section

namespace Papers.arxiv_2110_07264

/-- Certificate definition `subTree55Val`. -/
def subTree55Val : NatTree :=
  .node (.node (.node (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.node
  (.empty) (.node (.node (.node (.empty) (.leaf 473784415719570)) (.empty)) (.empty))) (.node
  (.node (.empty) (.node (.node (.leaf 192459943039375) (.empty)) (.empty))) (.empty)))))
  (.empty)) (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node
  (.leaf 144397152372195) (.empty)) (.empty))))) (.empty)) (.empty)) (.node (.node (.empty) (.node
  (.node (.empty) (.node (.node (.node (.empty) (.leaf 381162240397710)) (.empty)) (.empty)))
  (.empty))) (.empty)))) (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.empty)
  (.node (.node (.node (.empty) (.leaf 208159475969940)) (.empty)) (.empty))) (.empty))))
  (.empty)) (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node
  (.leaf 200440563548306) (.empty)) (.empty))))) (.empty)) (.empty)) (.node (.node (.empty) (.node
  (.node (.empty) (.node (.node (.node (.empty) (.leaf 583372767313167)) (.empty)) (.empty)))
  (.node (.node (.empty) (.node (.node (.leaf 268219272645103) (.empty)) (.empty))) (.empty))))
  (.empty))))) (.node (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.empty)
  (.node (.node (.leaf 63210157607095) (.empty)) (.empty))))) (.empty)) (.node (.empty) (.node
  (.node (.empty) (.node (.node (.node (.empty) (.leaf 383435949411929)) (.empty)) (.empty)))
  (.empty)))) (.empty)) (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.empty)
  (.node (.node (.leaf 128387575719347) (.empty)) (.empty))))) (.empty)) (.node (.empty) (.node
  (.empty) (.node (.node (.empty) (.node (.node (.leaf 67566340556707) (.empty)) (.empty)))
  (.empty))))) (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf
  323330716336810)) (.empty)) (.empty))) (.node (.node (.empty) (.node (.node (.leaf
  626347193897154) (.empty)) (.empty))) (.empty)))) (.empty)))) (.node (.node (.node (.empty)
  (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.node (.leaf 77601563676806)
  (.empty)) (.empty))) (.empty))))) (.empty)) (.node (.node (.node (.node (.empty) (.node (.empty)
  (.node (.empty) (.node (.node (.leaf 468148974207039) (.empty)) (.empty))))) (.empty)) (.empty))
  (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf
  237310748727969)) (.empty)) (.empty))) (.node (.node (.empty) (.node (.node (.leaf
  155258341766553) (.empty)) (.empty))) (.empty)))) (.node (.empty) (.node (.node (.empty) (.node
  (.empty) (.node (.node (.leaf 56817662388759) (.empty)) (.empty)))) (.empty)))))))) (.node
  (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.node (.node
  (.empty) (.leaf 204624635063074)) (.empty)) (.empty))) (.node (.node (.empty) (.node (.node
  (.leaf 76817076133337) (.empty)) (.empty))) (.empty))))) (.empty)) (.node (.node (.node (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.node (.leaf 141884486906414) (.empty))
  (.empty))))) (.empty)) (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.node
  (.leaf 47221553174367) (.empty)) (.empty))) (.empty))))) (.node (.node (.empty) (.node (.node
  (.empty) (.node (.node (.node (.empty) (.leaf 299763638623009)) (.empty)) (.empty))) (.node
  (.node (.empty) (.node (.node (.leaf 5902724799043253) (.empty)) (.empty))) (.empty))))
  (.empty)))) (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.node
  (.node (.empty) (.leaf 257621829889533)) (.empty)) (.empty))) (.node (.node (.empty) (.node
  (.node (.leaf 47907571427235) (.empty)) (.empty))) (.empty))))) (.empty)) (.node (.node (.node
  (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.leaf 361307186040272) (.empty))
  (.empty))))) (.empty)) (.empty)) (.node (.node (.empty) (.node (.node (.empty) (.node (.node
  (.node (.empty) (.leaf 580497854419116)) (.empty)) (.empty))) (.node (.node (.empty) (.node
  (.node (.leaf 109989320061381) (.empty)) (.empty))) (.empty)))) (.empty))))) (.node (.node
  (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.leaf
  38409918082637) (.empty)) (.empty))))) (.empty)) (.node (.empty) (.node (.node (.empty) (.node
  (.node (.node (.empty) (.leaf 548460589511195)) (.empty)) (.empty))) (.empty)))) (.empty))
  (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.leaf
  85910064288502) (.empty)) (.empty))))) (.empty)) (.empty)) (.node (.node (.empty) (.node (.node
  (.empty) (.node (.node (.node (.empty) (.leaf 256967136967854)) (.empty)) (.empty))) (.node
  (.node (.empty) (.node (.node (.leaf 446376199906786) (.empty)) (.empty))) (.empty))))
  (.empty)))) (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node
  (.node (.leaf 58914758274738) (.empty)) (.empty))))) (.empty)) (.empty)) (.empty)) (.node (.node
  (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.leaf 4428583572641818)
  (.empty)) (.empty))))) (.empty)) (.empty)) (.node (.node (.empty) (.node (.node (.empty) (.node
  (.node (.node (.empty) (.leaf 516315432078402)) (.empty)) (.empty))) (.node (.node (.empty)
  (.node (.node (.leaf 170565923250724) (.empty)) (.empty))) (.empty)))) (.node (.empty) (.node
  (.node (.empty) (.node (.empty) (.node (.node (.leaf 39535393414343) (.empty)) (.empty))))
  (.empty))))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.node (.leaf 74801839013978) (.empty)) (.empty))))) (.empty))
  (.node (.empty) (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf 1090468319277889))
  (.empty)) (.empty))) (.node (.node (.empty) (.node (.node (.leaf 154521275495098) (.empty))
  (.empty))) (.empty))))) (.empty)) (.node (.node (.node (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.node (.leaf 382310978579041) (.empty)) (.empty))))) (.empty)) (.empty)) (.node
  (.node (.empty) (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf 473865232516740))
  (.empty)) (.empty))) (.empty))) (.empty)))) (.node (.node (.node (.empty) (.node (.empty) (.node
  (.node (.empty) (.node (.node (.node (.empty) (.leaf 141031171022757)) (.empty)) (.empty)))
  (.node (.node (.empty) (.node (.node (.leaf 45198675020723) (.empty)) (.empty))) (.empty)))))
  (.empty)) (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node
  (.leaf 178769864609522) (.empty)) (.empty))))) (.empty)) (.empty)) (.node (.node (.empty) (.node
  (.node (.empty) (.node (.node (.node (.empty) (.leaf 651489700776228)) (.empty)) (.empty)))
  (.node (.node (.empty) (.node (.node (.leaf 158934662084646) (.empty)) (.empty))) (.empty))))
  (.empty))))) (.node (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.empty)
  (.node (.node (.leaf 53811903036980) (.empty)) (.empty))))) (.empty)) (.node (.empty) (.node
  (.node (.empty) (.node (.node (.node (.empty) (.leaf 422649490811122)) (.empty)) (.empty)))
  (.empty)))) (.empty)) (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.empty)
  (.node (.node (.leaf 261556185803488) (.empty)) (.empty))))) (.empty)) (.node (.empty) (.node
  (.empty) (.node (.node (.empty) (.node (.node (.leaf 55310482851933) (.empty)) (.empty)))
  (.empty))))) (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf
  168304272086771)) (.empty)) (.empty))) (.node (.node (.empty) (.node (.node (.leaf
  357545590829080) (.empty)) (.empty))) (.empty)))) (.empty)))) (.node (.node (.node (.node (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.node (.leaf 48043526624446) (.empty))
  (.empty))))) (.empty)) (.empty)) (.empty)) (.node (.node (.node (.node (.empty) (.node (.empty)
  (.node (.empty) (.node (.node (.leaf 519269461587233) (.empty)) (.empty))))) (.empty)) (.empty))
  (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf
  1505286457747155)) (.empty)) (.empty))) (.node (.node (.empty) (.node (.node (.leaf
  163578465826220) (.empty)) (.empty))) (.empty)))) (.node (.empty) (.node (.node (.empty) (.node
  (.empty) (.node (.node (.leaf 50752036966254) (.empty)) (.empty)))) (.empty)))))))) (.node
  (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.node (.node
  (.empty) (.leaf 243197332327043)) (.empty)) (.empty))) (.node (.node (.empty) (.node (.node
  (.leaf 61826093403582) (.empty)) (.empty))) (.empty))))) (.empty)) (.node (.node (.node (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.node (.leaf 131409756118063) (.empty))
  (.empty))))) (.empty)) (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.node
  (.leaf 60715838040150) (.empty)) (.empty))) (.empty))))) (.node (.node (.empty) (.node (.node
  (.empty) (.node (.node (.node (.empty) (.leaf 197052027939541)) (.empty)) (.empty))) (.node
  (.node (.empty) (.node (.node (.leaf 658906405687295) (.empty)) (.empty))) (.empty))))
  (.empty)))) (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.node
  (.node (.empty) (.leaf 40006868404188)) (.empty)) (.empty))) (.node (.node (.empty) (.node
  (.node (.leaf 66428226629955) (.empty)) (.empty))) (.empty))))) (.empty)) (.node (.node (.node
  (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.leaf 286655529787792) (.empty))
  (.empty))))) (.empty)) (.empty)) (.node (.node (.empty) (.node (.node (.empty) (.node (.node
  (.node (.empty) (.leaf 306779661934391)) (.empty)) (.empty))) (.node (.node (.empty) (.node
  (.node (.leaf 318509793508293) (.empty)) (.empty))) (.empty)))) (.node (.empty) (.node (.node
  (.empty) (.node (.empty) (.node (.node (.leaf 46747940194284) (.empty)) (.empty))))
  (.empty))))))) (.node (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.node (.leaf 36138594384026) (.empty)) (.empty))))) (.empty)) (.node (.empty)
  (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf 172115065702962)) (.empty))
  (.empty))) (.empty)))) (.empty)) (.node (.node (.node (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.node (.leaf 122427102192169) (.empty)) (.empty))))) (.empty)) (.empty)) (.node
  (.node (.empty) (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf 196780474254501))
  (.empty)) (.empty))) (.node (.node (.empty) (.node (.node (.leaf 239648938074746) (.empty))
  (.empty))) (.empty)))) (.empty)))) (.node (.node (.node (.node (.node (.empty) (.node (.empty)
  (.node (.empty) (.node (.node (.leaf 115893777405281) (.empty)) (.empty))))) (.empty)) (.node
  (.empty) (.node (.empty) (.node (.node (.empty) (.node (.node (.leaf 88855882911121) (.empty))
  (.empty))) (.empty))))) (.empty)) (.node (.empty) (.node (.node (.empty) (.node (.node (.empty)
  (.node (.node (.node (.empty) (.leaf 13799328138464276)) (.empty)) (.empty))) (.node (.node
  (.empty) (.node (.node (.leaf 456281159122386) (.empty)) (.empty))) (.empty)))) (.empty))))))))
  (.node (.node (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.empty)
  (.node (.node (.node (.empty) (.leaf 869252619860551)) (.empty)) (.empty))) (.node (.node
  (.empty) (.node (.node (.leaf 120851344718579) (.empty)) (.empty))) (.empty))))) (.empty))
  (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.leaf
  470981805530635) (.empty)) (.empty))))) (.empty)) (.empty)) (.node (.node (.empty) (.node (.node
  (.empty) (.node (.node (.node (.empty) (.leaf 190889295826356)) (.empty)) (.empty))) (.empty)))
  (.empty)))) (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.node
  (.node (.empty) (.leaf 91242325105898)) (.empty)) (.empty))) (.node (.node (.empty) (.node
  (.node (.leaf 102306230453693) (.empty)) (.empty))) (.empty))))) (.empty)) (.node (.node (.node
  (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.leaf 96317189840509) (.empty))
  (.empty))))) (.empty)) (.empty)) (.node (.node (.empty) (.node (.node (.empty) (.node (.node
  (.node (.empty) (.leaf 1771055538542580)) (.empty)) (.empty))) (.node (.node (.empty) (.node
  (.node (.leaf 726082061196320) (.empty)) (.empty))) (.empty)))) (.empty))))) (.node (.node
  (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.leaf
  56266907615443) (.empty)) (.empty))))) (.empty)) (.node (.empty) (.node (.node (.empty) (.node
  (.node (.node (.empty) (.leaf 303354615496329)) (.empty)) (.empty))) (.empty)))) (.empty))
  (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.leaf
  80157841004577) (.empty)) (.empty))))) (.empty)) (.node (.empty) (.node (.empty) (.node (.node
  (.empty) (.node (.node (.leaf 37937829098230) (.empty)) (.empty))) (.empty))))) (.node (.node
  (.empty) (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf 120939484707682)) (.empty))
  (.empty))) (.node (.node (.empty) (.node (.node (.leaf 213216899089681) (.empty)) (.empty)))
  (.empty)))) (.empty)))) (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.node (.leaf 93066935631165) (.empty)) (.empty))))) (.empty)) (.node (.empty)
  (.node (.empty) (.node (.node (.empty) (.node (.node (.leaf 230119799018873) (.empty))
  (.empty))) (.empty))))) (.empty)) (.node (.node (.node (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.node (.leaf 362252421712281) (.empty)) (.empty))))) (.empty)) (.empty)) (.node
  (.node (.empty) (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf 431303154500859))
  (.empty)) (.empty))) (.node (.node (.empty) (.node (.node (.leaf 82883134272314) (.empty))
  (.empty))) (.empty)))) (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.node
  (.leaf 179850768259329) (.empty)) (.empty)))) (.empty)))))))) (.node (.node (.node (.node (.node
  (.empty) (.node (.empty) (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf
  232038089368903)) (.empty)) (.empty))) (.node (.node (.empty) (.node (.node (.leaf
  79061931987047) (.empty)) (.empty))) (.empty))))) (.empty)) (.node (.node (.node (.node (.empty)
  (.node (.empty) (.node (.empty) (.node (.node (.leaf 76012255214786) (.empty)) (.empty)))))
  (.empty)) (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.node (.leaf
  35975684366209) (.empty)) (.empty))) (.empty))))) (.node (.node (.empty) (.node (.node (.empty)
  (.node (.node (.node (.empty) (.leaf 154227801421716)) (.empty)) (.empty))) (.node (.node
  (.empty) (.node (.node (.leaf 831409387489501) (.empty)) (.empty))) (.empty)))) (.empty))))
  (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.node (.node
  (.empty) (.leaf 224270944269361)) (.empty)) (.empty))) (.node (.node (.empty) (.node (.node
  (.leaf 127729066550473) (.empty)) (.empty))) (.empty))))) (.empty)) (.node (.node (.node (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.node (.leaf 153349905556630) (.empty))
  (.empty))))) (.empty)) (.empty)) (.node (.node (.empty) (.node (.node (.empty) (.node (.node
  (.node (.empty) (.leaf 1142376035481300)) (.empty)) (.empty))) (.node (.node (.empty) (.node
  (.node (.leaf 175056057527082) (.empty)) (.empty))) (.empty)))) (.node (.empty) (.node (.node
  (.empty) (.node (.empty) (.node (.node (.leaf 85822610261985) (.empty)) (.empty))))
  (.empty))))))) (.node (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.node (.leaf 45168640754610) (.empty)) (.empty))))) (.empty)) (.node (.empty)
  (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf 153985796173040)) (.empty))
  (.empty))) (.empty)))) (.empty)) (.node (.node (.node (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.node (.leaf 75270402330565) (.empty)) (.empty))))) (.empty)) (.empty)) (.node
  (.node (.empty) (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf 141526864977868))
  (.empty)) (.empty))) (.node (.node (.empty) (.node (.node (.leaf 473065827893445) (.empty))
  (.empty))) (.empty)))) (.empty)))) (.node (.node (.node (.node (.node (.empty) (.node (.empty)
  (.node (.empty) (.node (.node (.leaf 26635600423848) (.empty)) (.empty))))) (.empty)) (.node
  (.empty) (.node (.empty) (.node (.node (.empty) (.node (.node (.leaf 15876153045065) (.empty))
  (.empty))) (.empty))))) (.empty)) (.node (.empty) (.node (.node (.empty) (.node (.node (.empty)
  (.node (.node (.node (.empty) (.leaf 1979145241423431)) (.empty)) (.empty))) (.node (.node
  (.empty) (.node (.node (.leaf 122208401125539) (.empty)) (.empty))) (.empty)))) (.node (.empty)
  (.node (.node (.empty) (.node (.empty) (.node (.node (.leaf 69052831062853) (.empty))
  (.empty)))) (.empty))))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.empty)
  (.node (.empty) (.node (.empty) (.node (.node (.leaf 13363952202827) (.empty)) (.empty)))))
  (.empty)) (.node (.empty) (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf
  404641900491573)) (.empty)) (.empty))) (.node (.node (.empty) (.node (.node (.leaf
  35040118134814) (.empty)) (.empty))) (.empty))))) (.empty)) (.node (.node (.node (.node (.empty)
  (.node (.empty) (.node (.empty) (.node (.node (.leaf 100285657094520) (.empty)) (.empty)))))
  (.empty)) (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.node (.leaf
  82303849486114) (.empty)) (.empty))) (.empty))))) (.node (.node (.empty) (.node (.node (.empty)
  (.node (.node (.node (.empty) (.leaf 1535082429696623)) (.empty)) (.empty))) (.empty)))
  (.empty)))) (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.node
  (.node (.empty) (.leaf 96474053976136)) (.empty)) (.empty))) (.node (.node (.empty) (.node
  (.node (.leaf 56155964429667) (.empty)) (.empty))) (.empty))))) (.empty)) (.node (.node (.node
  (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.leaf 353462624932606) (.empty))
  (.empty))))) (.empty)) (.empty)) (.node (.node (.empty) (.node (.node (.empty) (.node (.node
  (.node (.empty) (.leaf 389715203192710)) (.empty)) (.empty))) (.node (.node (.empty) (.node
  (.node (.leaf 96732287880709) (.empty)) (.empty))) (.empty)))) (.empty))))) (.node (.node (.node
  (.node (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.leaf
  102844055811099) (.empty)) (.empty))))) (.empty)) (.node (.empty) (.node (.node (.empty) (.node
  (.node (.node (.empty) (.leaf 1134883212756372)) (.empty)) (.empty))) (.empty)))) (.empty))
  (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.leaf
  138306704789946) (.empty)) (.empty))))) (.empty)) (.node (.empty) (.node (.empty) (.node (.node
  (.empty) (.node (.node (.leaf 101000077955211) (.empty)) (.empty))) (.empty))))) (.node (.node
  (.empty) (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf 113845186416061)) (.empty))
  (.empty))) (.node (.node (.empty) (.node (.node (.leaf 194652370922637) (.empty)) (.empty)))
  (.empty)))) (.empty)))) (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.node (.leaf 61678298991033) (.empty)) (.empty))))) (.empty)) (.empty))
  (.empty)) (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node
  (.leaf 620893895129572) (.empty)) (.empty))))) (.empty)) (.empty)) (.node (.node (.empty) (.node
  (.node (.empty) (.node (.node (.node (.empty) (.leaf 1163251776164516)) (.empty)) (.empty)))
  (.node (.node (.empty) (.node (.node (.leaf 93608445772271) (.empty)) (.empty))) (.empty))))
  (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.node (.leaf 30314463359587)
  (.empty)) (.empty)))) (.empty)))))))) (.node (.node (.node (.node (.node (.node (.node (.empty)
  (.node (.empty) (.node (.empty) (.node (.node (.leaf 188993891071850) (.empty)) (.empty)))))
  (.empty)) (.node (.empty) (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf
  784154780384582)) (.empty)) (.empty))) (.node (.node (.empty) (.node (.node (.leaf
  118183857730314) (.empty)) (.empty))) (.empty))))) (.empty)) (.node (.node (.node (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.node (.leaf 66926826571038) (.empty))
  (.empty))))) (.empty)) (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.node
  (.leaf 215483690134884) (.empty)) (.empty))) (.empty))))) (.node (.node (.empty) (.node (.node
  (.empty) (.node (.node (.node (.empty) (.leaf 295493725956120)) (.empty)) (.empty))) (.node
  (.node (.empty) (.node (.node (.leaf 486211629638288) (.empty)) (.empty))) (.empty))))
  (.empty)))) (.node (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.empty)
  (.node (.node (.leaf 69444232374450) (.empty)) (.empty))) (.empty))))) (.empty)) (.node (.node
  (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.leaf 164303805023296)
  (.empty)) (.empty))))) (.empty)) (.empty)) (.node (.node (.empty) (.node (.node (.empty) (.node
  (.node (.node (.empty) (.leaf 270629214377076)) (.empty)) (.empty))) (.node (.node (.empty)
  (.node (.node (.leaf 98625283756316) (.empty)) (.empty))) (.empty)))) (.node (.empty) (.node
  (.node (.empty) (.node (.empty) (.node (.node (.leaf 32088459214576) (.empty)) (.empty))))
  (.empty))))))) (.node (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.node (.leaf 81613526647474) (.empty)) (.empty))))) (.empty)) (.node (.empty)
  (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf 119584863502147)) (.empty))
  (.empty))) (.empty)))) (.empty)) (.node (.node (.node (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.node (.leaf 546017311579546) (.empty)) (.empty))))) (.empty)) (.empty)) (.node
  (.node (.empty) (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf 175432304520678))
  (.empty)) (.empty))) (.node (.node (.empty) (.node (.node (.leaf 125703263224184) (.empty))
  (.empty))) (.empty)))) (.empty)))) (.node (.node (.node (.node (.node (.empty) (.node (.empty)
  (.node (.empty) (.node (.node (.leaf 93133290819189) (.empty)) (.empty))))) (.empty)) (.empty))
  (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf
  86876590884746)) (.empty)) (.empty))) (.empty))) (.empty))) (.node (.empty) (.node (.node
  (.empty) (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf 1588173772482043))
  (.empty)) (.empty))) (.node (.node (.empty) (.node (.node (.leaf 625617807352100) (.empty))
  (.empty))) (.empty)))) (.empty))))))))

/-- Certificate definition `subTree56Val`. -/
def subTree56Val : NatTree :=
  .node (.node (.node (.node (.node (.node (.node (.node (.node (.node (.empty) (.node (.empty)
  (.node (.empty) (.node (.node (.leaf 73736610599510) (.empty)) (.empty))))) (.empty)) (.empty))
  (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf
  116921458481702)) (.empty)) (.empty))) (.empty))))) (.node (.node (.empty) (.node (.empty)
  (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf 203810431295178)) (.empty))
  (.empty))) (.node (.node (.empty) (.node (.node (.leaf 85679104613725) (.empty)) (.empty)))
  (.empty))))) (.empty))) (.node (.node (.node (.node (.node (.node (.empty) (.node (.empty)
  (.node (.node (.leaf 37988035668850) (.empty)) (.empty)))) (.empty)) (.empty)) (.node (.empty)
  (.node (.node (.empty) (.node (.empty) (.node (.node (.leaf 34259946815145) (.empty))
  (.empty)))) (.empty)))) (.empty)) (.node (.node (.node (.node (.node (.empty) (.node (.empty)
  (.node (.node (.leaf 35718208853686) (.empty)) (.empty)))) (.empty)) (.empty)) (.node (.empty)
  (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf 178087163601626)) (.empty))
  (.empty))) (.node (.node (.empty) (.node (.node (.leaf 117238955521770) (.empty)) (.empty)))
  (.empty))))) (.node (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.node (.leaf
  32687236768092) (.empty)) (.empty)))) (.empty))) (.node (.empty) (.node (.node (.empty) (.node
  (.empty) (.node (.node (.leaf 100431557331802) (.empty)) (.empty)))) (.empty))))))) (.node
  (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.node
  (.node (.empty) (.leaf 75758943988947)) (.empty)) (.empty))) (.empty))))) (.node (.node (.node
  (.node (.node (.empty) (.node (.empty) (.node (.node (.leaf 21592706381446) (.empty))
  (.empty)))) (.empty)) (.empty)) (.node (.empty) (.node (.node (.empty) (.node (.node (.node
  (.empty) (.leaf 230626651291288)) (.empty)) (.empty))) (.empty)))) (.node (.node (.empty) (.node
  (.node (.empty) (.node (.empty) (.node (.node (.leaf 44264250315550) (.empty)) (.empty))))
  (.empty))) (.empty)))) (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.empty)
  (.node (.node (.node (.empty) (.leaf 205716497252743)) (.empty)) (.empty))) (.empty))))
  (.empty)) (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.leaf
  47694838219115) (.empty)) (.empty)))) (.empty)) (.empty)) (.node (.empty) (.node (.node (.empty)
  (.node (.node (.node (.empty) (.leaf 125619240371078)) (.empty)) (.empty))) (.empty)))) (.node
  (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.node (.leaf 19690180686950)
  (.empty)) (.empty)))) (.empty))) (.empty)))))) (.node (.node (.node (.node (.node (.node (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.node (.leaf 93289017197993) (.empty))
  (.empty))))) (.empty)) (.empty)) (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node
  (.node (.node (.empty) (.leaf 98580011590391)) (.empty)) (.empty))) (.empty))))) (.node (.node
  (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.leaf 36127030466748) (.empty))
  (.empty)))) (.empty)) (.empty)) (.node (.empty) (.node (.node (.empty) (.node (.node (.node
  (.empty) (.leaf 310475544463061)) (.empty)) (.empty))) (.empty)))) (.empty))) (.node (.node
  (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.leaf 37394563067027)
  (.empty)) (.empty)))) (.empty)) (.empty)) (.empty)) (.empty)) (.node (.node (.node (.node (.node
  (.empty) (.node (.empty) (.node (.node (.leaf 23961185211470) (.empty)) (.empty)))) (.empty))
  (.empty)) (.node (.empty) (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf
  353814029987473)) (.empty)) (.empty))) (.node (.node (.empty) (.node (.node (.leaf
  621029631651004) (.empty)) (.empty))) (.empty))))) (.node (.node (.empty) (.node (.node (.empty)
  (.node (.empty) (.node (.node (.leaf 30850588359576) (.empty)) (.empty)))) (.empty))) (.node
  (.empty) (.node (.node (.empty) (.node (.empty) (.node (.node (.leaf 138299457911804) (.empty))
  (.empty)))) (.empty))))))) (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.node
  (.empty) (.node (.empty) (.node (.node (.leaf 33958974403964) (.empty)) (.empty)))) (.empty))))
  (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf
  160319120746040)) (.empty)) (.empty))) (.empty))))) (.node (.node (.node (.node (.node (.empty)
  (.node (.empty) (.node (.node (.leaf 33874792467516) (.empty)) (.empty)))) (.empty)) (.empty))
  (.node (.empty) (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf 90974182914534))
  (.empty)) (.empty))) (.node (.node (.empty) (.node (.node (.leaf 159114053313012) (.empty))
  (.empty))) (.empty))))) (.node (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node
  (.node (.leaf 22081082856813) (.empty)) (.empty)))) (.empty))) (.node (.empty) (.node (.node
  (.empty) (.node (.empty) (.node (.node (.leaf 549793844391630) (.empty)) (.empty))))
  (.empty)))))) (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.node
  (.node (.empty) (.leaf 216008724743053)) (.empty)) (.empty))) (.node (.node (.empty) (.node
  (.node (.leaf 108877418934533) (.empty)) (.empty))) (.empty))))) (.empty)) (.node (.node
  (.empty) (.node (.empty) (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf
  64439396378784)) (.empty)) (.empty))) (.empty)))) (.node (.node (.empty) (.node (.node (.empty)
  (.node (.empty) (.node (.node (.leaf 32642342778081) (.empty)) (.empty)))) (.empty)))
  (.empty))))))) (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.empty)
  (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf 358608354450923)) (.empty))
  (.empty))) (.empty))))) (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node
  (.node (.leaf 43367478299529) (.empty)) (.empty)))) (.empty)) (.empty)) (.node (.empty) (.node
  (.node (.empty) (.node (.node (.node (.empty) (.leaf 403462800980372)) (.empty)) (.empty)))
  (.node (.node (.empty) (.node (.node (.leaf 147860907712390) (.empty)) (.empty))) (.empty)))))
  (.empty))) (.node (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.node
  (.leaf 45053331899985) (.empty)) (.empty)))) (.empty)) (.empty)) (.empty)) (.empty)) (.node
  (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.leaf 97030676090149)
  (.empty)) (.empty)))) (.empty)) (.empty)) (.node (.empty) (.node (.node (.empty) (.node (.node
  (.node (.empty) (.leaf 63271756454540)) (.empty)) (.empty))) (.node (.node (.empty) (.node
  (.node (.leaf 145826313935658) (.empty)) (.empty))) (.empty))))) (.node (.node (.empty) (.node
  (.node (.empty) (.node (.empty) (.node (.node (.leaf 415307684986991) (.empty)) (.empty))))
  (.empty))) (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.node (.leaf
  89935652032211) (.empty)) (.empty)))) (.empty))))))) (.node (.node (.node (.node (.node (.node
  (.node (.empty) (.node (.empty) (.node (.node (.leaf 86662503297250) (.empty)) (.empty))))
  (.empty)) (.empty)) (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.node (.leaf
  26184536608230) (.empty)) (.empty)))) (.empty)))) (.node (.empty) (.node (.empty) (.node (.node
  (.empty) (.node (.node (.node (.empty) (.leaf 130966152452104)) (.empty)) (.empty)))
  (.empty))))) (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.leaf
  79464246538271) (.empty)) (.empty)))) (.empty)) (.empty)) (.node (.empty) (.node (.node (.empty)
  (.node (.node (.node (.empty) (.leaf 148250866584348)) (.empty)) (.empty))) (.empty)))) (.node
  (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.node (.leaf 25562192084743)
  (.empty)) (.empty)))) (.empty))) (.empty)))) (.node (.node (.node (.empty) (.node (.empty)
  (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf 273918190779384)) (.empty))
  (.empty))) (.node (.node (.empty) (.node (.node (.leaf 370720846278663) (.empty)) (.empty)))
  (.empty))))) (.empty)) (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.node
  (.leaf 58513582914410) (.empty)) (.empty)))) (.empty)) (.empty)) (.node (.empty) (.node (.node
  (.empty) (.node (.node (.node (.empty) (.leaf 74666711623269)) (.empty)) (.empty))) (.empty))))
  (.node (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.node (.leaf
  21540520093002) (.empty)) (.empty)))) (.empty))) (.empty)))))) (.node (.node (.node (.node
  (.node (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.leaf
  315573290900572) (.empty)) (.empty))))) (.empty)) (.empty)) (.node (.empty) (.node (.empty)
  (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf 186994299478178)) (.empty))
  (.empty))) (.empty))))) (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node
  (.node (.leaf 23708723874225) (.empty)) (.empty)))) (.empty)) (.empty)) (.node (.empty) (.node
  (.node (.empty) (.node (.node (.node (.empty) (.leaf 1590182156648637)) (.empty)) (.empty)))
  (.empty)))) (.node (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.node (.leaf
  54432310813456) (.empty)) (.empty)))) (.empty))) (.empty)))) (.node (.node (.node (.node (.node
  (.node (.empty) (.node (.empty) (.node (.node (.leaf 28741707436955) (.empty)) (.empty))))
  (.empty)) (.empty)) (.node (.empty) (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf
  103190040599155)) (.empty)) (.node (.node (.leaf 78177080747554) (.empty)) (.empty))))
  (.empty)))) (.empty)) (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.node
  (.leaf 27691375634150) (.empty)) (.empty)))) (.empty)) (.empty)) (.node (.empty) (.node (.node
  (.empty) (.node (.node (.node (.empty) (.leaf 57682419236116)) (.empty)) (.empty))) (.empty))))
  (.node (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.node (.leaf
  71897515833436) (.empty)) (.empty)))) (.empty))) (.empty))))) (.node (.node (.node (.node
  (.empty) (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.node (.leaf
  40650485981879) (.empty)) (.empty)))) (.empty)))) (.empty)) (.node (.node (.node (.node (.node
  (.empty) (.node (.empty) (.node (.node (.leaf 457205535582370) (.empty)) (.empty)))) (.empty))
  (.empty)) (.node (.empty) (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf
  96253068348976)) (.empty)) (.empty))) (.node (.node (.empty) (.node (.node (.leaf
  103034257120923) (.empty)) (.empty))) (.empty))))) (.node (.node (.empty) (.node (.node (.empty)
  (.node (.empty) (.node (.node (.leaf 89405003164911) (.empty)) (.empty)))) (.empty))) (.node
  (.empty) (.node (.node (.empty) (.node (.empty) (.node (.node (.leaf 127871174152287) (.empty))
  (.empty)))) (.empty)))))) (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.empty)
  (.node (.node (.node (.empty) (.leaf 299398596092118)) (.empty)) (.empty))) (.empty))))
  (.empty)) (.node (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.node (.node
  (.empty) (.leaf 82789772220440)) (.empty)) (.empty))) (.empty)))) (.node (.node (.empty) (.node
  (.node (.empty) (.node (.empty) (.node (.node (.leaf 39184139059677) (.empty)) (.empty))))
  (.empty))) (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.node (.leaf
  127699611688546) (.empty)) (.empty)))) (.empty)))))))))) (.node (.node (.node (.node (.node
  (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.leaf
  36029639518157) (.empty)) (.empty))))) (.empty)) (.empty)) (.node (.empty) (.node (.empty)
  (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf 504523337374106)) (.empty))
  (.empty))) (.empty))))) (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node
  (.node (.leaf 133486782033334) (.empty)) (.empty)))) (.empty)) (.empty)) (.node (.empty) (.node
  (.node (.empty) (.node (.node (.node (.empty) (.leaf 142657381855941)) (.empty)) (.empty)))
  (.node (.node (.empty) (.node (.node (.leaf 48553443302334) (.empty)) (.empty))) (.empty)))))
  (.empty))) (.node (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.node
  (.leaf 25241310253292) (.empty)) (.empty)))) (.empty)) (.empty)) (.node (.empty) (.node (.node
  (.empty) (.node (.empty) (.node (.node (.leaf 64313380818604) (.empty)) (.empty)))) (.empty))))
  (.empty)) (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.leaf
  65576361741240) (.empty)) (.empty)))) (.empty)) (.empty)) (.node (.empty) (.node (.node (.empty)
  (.node (.node (.node (.empty) (.leaf 96123425393406)) (.empty)) (.empty))) (.node (.node
  (.empty) (.node (.node (.leaf 79734415367658) (.empty)) (.empty))) (.empty))))) (.node (.node
  (.empty) (.node (.node (.empty) (.node (.empty) (.node (.node (.leaf 88947558216274) (.empty))
  (.empty)))) (.empty))) (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.node
  (.leaf 44555754842163) (.empty)) (.empty)))) (.empty))))))) (.node (.node (.node (.node (.node
  (.node (.node (.empty) (.node (.empty) (.node (.node (.leaf 61433309190855) (.empty))
  (.empty)))) (.empty)) (.empty)) (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node
  (.node (.leaf 45427994343990) (.empty)) (.empty)))) (.empty)))) (.node (.empty) (.node (.empty)
  (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf 60341743831497)) (.empty))
  (.empty))) (.empty))))) (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node
  (.node (.leaf 46991493805828) (.empty)) (.empty)))) (.empty)) (.empty)) (.node (.empty) (.node
  (.node (.empty) (.node (.node (.node (.empty) (.leaf 262959363197995)) (.empty)) (.empty)))
  (.empty)))) (.node (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.node (.leaf
  78948245934719) (.empty)) (.empty)))) (.empty))) (.empty)))) (.node (.node (.node (.empty)
  (.node (.empty) (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf 930466629080122))
  (.empty)) (.empty))) (.empty)))) (.empty)) (.node (.node (.node (.node (.node (.empty) (.node
  (.empty) (.node (.node (.leaf 43401888447444) (.empty)) (.empty)))) (.empty)) (.empty)) (.node
  (.empty) (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf 230992991347458)) (.empty))
  (.empty))) (.empty)))) (.node (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node
  (.node (.leaf 25080799359654) (.empty)) (.empty)))) (.empty))) (.empty)))))) (.node (.node
  (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.leaf
  69140540625942) (.empty)) (.empty))))) (.empty)) (.empty)) (.node (.empty) (.node (.empty)
  (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf 99801990734787)) (.empty))
  (.empty))) (.empty))))) (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node
  (.node (.leaf 66809385572086) (.empty)) (.empty)))) (.empty)) (.empty)) (.node (.empty) (.node
  (.node (.empty) (.node (.node (.node (.empty) (.leaf 371503992033547)) (.empty)) (.empty)))
  (.empty)))) (.node (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.node (.leaf
  174112042735090) (.empty)) (.empty)))) (.empty))) (.empty)))) (.node (.node (.node (.node (.node
  (.node (.empty) (.node (.empty) (.node (.node (.leaf 22937738129996) (.empty)) (.empty))))
  (.empty)) (.empty)) (.empty)) (.empty)) (.node (.node (.node (.node (.node (.empty) (.node
  (.empty) (.node (.node (.leaf 30807300856215) (.empty)) (.empty)))) (.empty)) (.empty)) (.node
  (.empty) (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf 96089198139154)) (.empty))
  (.empty))) (.empty)))) (.node (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node
  (.node (.leaf 50085404703738) (.empty)) (.empty)))) (.empty))) (.empty))))) (.node (.node (.node
  (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.node (.leaf
  122783721449433) (.empty)) (.empty)))) (.empty)))) (.empty)) (.node (.node (.node (.node (.node
  (.empty) (.node (.empty) (.node (.node (.leaf 85886424408088) (.empty)) (.empty)))) (.empty))
  (.empty)) (.node (.empty) (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf
  177550035130566)) (.empty)) (.empty))) (.node (.node (.empty) (.node (.node (.leaf
  56139644312692) (.empty)) (.empty))) (.empty))))) (.node (.node (.empty) (.node (.node (.empty)
  (.node (.empty) (.node (.node (.leaf 45359342131253) (.empty)) (.empty)))) (.empty))) (.node
  (.empty) (.node (.node (.empty) (.node (.empty) (.node (.node (.leaf 105452720300991) (.empty))
  (.empty)))) (.empty)))))) (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.empty)
  (.node (.node (.node (.empty) (.leaf 373518409002354)) (.empty)) (.empty))) (.node (.node
  (.empty) (.node (.node (.leaf 40960455450115) (.empty)) (.empty))) (.empty))))) (.empty)) (.node
  (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf
  132201900901389)) (.empty)) (.empty))) (.empty)))) (.node (.node (.empty) (.node (.node (.empty)
  (.node (.empty) (.node (.node (.leaf 32837413162800) (.empty)) (.empty)))) (.empty)))
  (.empty))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.empty) (.node (.empty)
  (.node (.empty) (.node (.node (.leaf 34542653224240) (.empty)) (.empty))))) (.empty)) (.empty))
  (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf
  118558312926551)) (.empty)) (.empty))) (.empty))))) (.node (.node (.node (.node (.node (.empty)
  (.node (.empty) (.node (.node (.leaf 36104601230893) (.empty)) (.empty)))) (.empty)) (.empty))
  (.node (.empty) (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf 261723912241519))
  (.empty)) (.empty))) (.empty)))) (.empty))) (.node (.node (.node (.node (.node (.node (.empty)
  (.node (.empty) (.node (.node (.leaf 135875026339907) (.empty)) (.empty)))) (.empty)) (.empty))
  (.empty)) (.empty)) (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.node
  (.leaf 49303781116964) (.empty)) (.empty)))) (.empty)) (.empty)) (.node (.empty) (.node (.node
  (.empty) (.node (.node (.node (.empty) (.leaf 115216729592277)) (.empty)) (.empty))) (.node
  (.node (.empty) (.node (.node (.leaf 121398680758243) (.empty)) (.empty))) (.empty))))) (.node
  (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.node (.leaf 77791595213601)
  (.empty)) (.empty)))) (.empty))) (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node
  (.node (.leaf 48490935191780) (.empty)) (.empty)))) (.empty))))))) (.node (.node (.node (.node
  (.empty) (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.node (.leaf
  20870209712476) (.empty)) (.empty)))) (.empty)))) (.node (.empty) (.node (.empty) (.node (.node
  (.empty) (.node (.node (.node (.empty) (.leaf 226680043997640)) (.empty)) (.empty)))
  (.empty))))) (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.leaf
  55354273303254) (.empty)) (.empty)))) (.empty)) (.empty)) (.node (.empty) (.node (.node (.empty)
  (.node (.node (.node (.empty) (.leaf 212380788260203)) (.empty)) (.empty))) (.empty)))) (.node
  (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.node (.leaf 28444322706621)
  (.empty)) (.empty)))) (.empty))) (.empty)))) (.node (.node (.node (.empty) (.node (.empty)
  (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf 122626572569230)) (.empty))
  (.empty))) (.node (.node (.empty) (.node (.node (.leaf 81777027064911) (.empty)) (.empty)))
  (.empty))))) (.empty)) (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.node
  (.leaf 186489438480533) (.empty)) (.empty)))) (.empty)) (.empty)) (.node (.empty) (.node (.node
  (.empty) (.node (.node (.node (.empty) (.leaf 129181049006131)) (.empty)) (.empty))) (.empty))))
  (.node (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.node (.leaf
  60411805439287) (.empty)) (.empty)))) (.empty))) (.empty)))))) (.node (.node (.node (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.node (.node (.empty)
  (.leaf 66330181643220)) (.empty)) (.empty))) (.empty))))) (.node (.node (.node (.node (.node
  (.empty) (.node (.empty) (.node (.node (.leaf 27477659478056) (.empty)) (.empty)))) (.empty))
  (.empty)) (.node (.empty) (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf
  1236824181662785)) (.empty)) (.empty))) (.empty)))) (.node (.node (.empty) (.node (.node
  (.empty) (.node (.empty) (.node (.node (.leaf 40215962408476) (.empty)) (.empty)))) (.empty)))
  (.empty)))) (.node (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.node
  (.leaf 49716610210942) (.empty)) (.empty)))) (.empty)) (.empty)) (.node (.empty) (.node (.node
  (.empty) (.node (.node (.node (.empty) (.leaf 107244761711901)) (.empty)) (.node (.node (.leaf
  55377123619161) (.empty)) (.empty)))) (.empty)))) (.empty)) (.node (.node (.node (.node (.node
  (.empty) (.node (.empty) (.node (.node (.leaf 85304404590264) (.empty)) (.empty)))) (.empty))
  (.empty)) (.node (.empty) (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf
  73300526103590)) (.empty)) (.empty))) (.empty)))) (.node (.node (.empty) (.node (.node (.empty)
  (.node (.empty) (.node (.node (.leaf 43034806904606) (.empty)) (.empty)))) (.empty)))
  (.empty))))) (.node (.node (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node
  (.node (.leaf 71295419577288) (.empty)) (.empty)))) (.empty)) (.empty)) (.node (.empty) (.node
  (.node (.empty) (.node (.empty) (.node (.node (.leaf 22886299127240) (.empty)) (.empty))))
  (.empty)))) (.empty)) (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.node
  (.leaf 97186386850904) (.empty)) (.empty)))) (.empty)) (.empty)) (.node (.empty) (.node (.node
  (.empty) (.node (.node (.node (.empty) (.leaf 262596959911031)) (.empty)) (.empty))) (.node
  (.node (.empty) (.node (.node (.leaf 51808099192163) (.empty)) (.empty))) (.empty))))) (.node
  (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.node (.leaf 60257817946059)
  (.empty)) (.empty)))) (.empty))) (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node
  (.node (.leaf 68750884272970) (.empty)) (.empty)))) (.empty)))))) (.node (.node (.node (.empty)
  (.node (.empty) (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf 131896808857814))
  (.empty)) (.empty))) (.node (.node (.empty) (.node (.node (.leaf 42475729007851) (.empty))
  (.empty))) (.empty))))) (.empty)) (.node (.node (.empty) (.node (.empty) (.node (.node (.empty)
  (.node (.node (.node (.empty) (.leaf 158467022431568)) (.empty)) (.empty))) (.empty)))) (.node
  (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.node (.leaf 120670945388712)
  (.empty)) (.empty)))) (.empty))) (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node
  (.node (.leaf 41462347970006) (.empty)) (.empty)))) (.empty))))))))))

/-- Certificate definition `subTree57Val`. -/
def subTree57Val : NatTree :=
  .node (.node (.node (.node (.node (.node (.node (.node (.node (.node (.empty) (.node (.empty)
  (.node (.node (.node (.empty) (.leaf 964295141106040)) (.empty)) (.empty)))) (.empty)) (.node
  (.node (.node (.empty) (.node (.empty) (.node (.node (.leaf 400352998718041) (.empty))
  (.empty)))) (.empty)) (.node (.node (.empty) (.node (.empty) (.node (.node (.leaf
  197498231455790) (.empty)) (.empty)))) (.empty)))) (.node (.node (.node (.node (.empty) (.node
  (.empty) (.node (.node (.leaf 65534134286125) (.empty)) (.empty)))) (.empty)) (.empty))
  (.empty))) (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.leaf
  211856956034943) (.empty)) (.empty)))) (.empty)) (.node (.node (.empty) (.node (.empty) (.node
  (.node (.leaf 342493565254636) (.empty)) (.empty)))) (.empty))) (.empty)) (.node (.node (.empty)
  (.node (.node (.empty) (.node (.empty) (.node (.node (.leaf 61583893257389) (.empty))
  (.empty)))) (.empty))) (.node (.empty) (.node (.node (.empty) (.node (.node (.node (.empty)
  (.leaf 103039517242581)) (.empty)) (.empty))) (.empty)))))) (.node (.node (.empty) (.node (.node
  (.node (.node (.empty) (.node (.empty) (.node (.node (.leaf 120745287538830) (.empty))
  (.empty)))) (.empty)) (.node (.node (.empty) (.node (.empty) (.node (.node (.leaf
  116108192374786) (.empty)) (.empty)))) (.empty))) (.node (.empty) (.node (.node (.empty) (.node
  (.node (.node (.empty) (.leaf 299958355189060)) (.empty)) (.empty))) (.empty))))) (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.node (.node (.empty)
  (.leaf 165465635969327)) (.empty)) (.empty))) (.empty))))))) (.node (.node (.node (.node (.node
  (.node (.node (.empty) (.node (.empty) (.node (.node (.leaf 115444705371030) (.empty))
  (.empty)))) (.empty)) (.empty)) (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node
  (.node (.leaf 91499552772811) (.empty)) (.empty)))) (.empty)))) (.node (.node (.node (.node
  (.empty) (.node (.empty) (.node (.node (.leaf 51784135892272) (.empty)) (.empty)))) (.empty))
  (.empty)) (.empty))) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.empty)
  (.node (.node (.node (.empty) (.leaf 88803583153645)) (.empty)) (.empty))) (.empty)))))) (.node
  (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.leaf 99180779827008)
  (.empty)) (.empty)))) (.empty)) (.empty)) (.node (.empty) (.node (.node (.empty) (.node (.empty)
  (.node (.node (.leaf 105179767894526) (.empty)) (.empty)))) (.empty)))) (.node (.node (.empty)
  (.node (.node (.empty) (.node (.empty) (.node (.node (.leaf 48689650447566) (.empty))
  (.empty)))) (.empty))) (.node (.empty) (.node (.node (.empty) (.node (.node (.node (.empty)
  (.leaf 259279736778721)) (.empty)) (.empty))) (.empty))))) (.node (.empty) (.node (.empty)
  (.node (.empty) (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf 8311355961008228))
  (.empty)) (.empty))) (.empty)))))))) (.node (.node (.node (.node (.node (.empty) (.node (.empty)
  (.node (.node (.empty) (.node (.empty) (.node (.node (.leaf 48615154731999) (.empty))
  (.empty)))) (.empty)))) (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.node
  (.leaf 130913944021483) (.empty)) (.empty)))) (.empty)) (.empty)) (.empty))) (.node (.node
  (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.node (.leaf 302528135626885)
  (.empty)) (.empty)))) (.empty))) (.empty)) (.node (.node (.empty) (.node (.node (.empty) (.node
  (.empty) (.node (.node (.leaf 214470643128795) (.empty)) (.empty)))) (.empty))) (.node (.empty)
  (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf 102242853856809)) (.empty))
  (.empty))) (.empty)))))) (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.empty)
  (.node (.empty) (.node (.node (.leaf 70860618513902) (.empty)) (.empty)))) (.empty)))) (.node
  (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.leaf 196511774391673) (.empty))
  (.empty)))) (.empty)) (.node (.node (.empty) (.node (.empty) (.node (.node (.leaf
  58886183675486) (.empty)) (.empty)))) (.empty))) (.node (.empty) (.node (.node (.empty) (.node
  (.node (.node (.empty) (.leaf 139468807340151)) (.empty)) (.empty))) (.empty))))) (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.node (.node (.empty)
  (.leaf 322516427007760)) (.empty)) (.empty))) (.empty))))))) (.node (.node (.node (.node (.node
  (.node (.node (.empty) (.node (.empty) (.node (.node (.leaf 77440272439613) (.empty))
  (.empty)))) (.empty)) (.empty)) (.empty)) (.node (.node (.node (.node (.empty) (.node (.empty)
  (.node (.node (.leaf 62075437854787) (.empty)) (.empty)))) (.empty)) (.node (.node (.empty)
  (.node (.empty) (.node (.node (.leaf 190037685113909) (.empty)) (.empty)))) (.empty)))
  (.empty))) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.node
  (.node (.empty) (.leaf 106371701319943)) (.empty)) (.empty))) (.empty)))))) (.node (.node (.node
  (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.leaf 52952473726965) (.empty))
  (.empty)))) (.empty)) (.empty)) (.empty)) (.node (.node (.empty) (.node (.node (.empty) (.node
  (.empty) (.node (.node (.leaf 124551629722535) (.empty)) (.empty)))) (.empty))) (.node (.empty)
  (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf 557084903612243)) (.empty))
  (.empty))) (.empty))))) (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node
  (.node (.leaf 228216322725084) (.empty)) (.empty)))) (.empty)) (.empty)) (.empty)) (.node (.node
  (.node (.node (.empty) (.node (.empty) (.node (.node (.leaf 372807600577570) (.empty))
  (.empty)))) (.empty)) (.empty)) (.node (.empty) (.node (.node (.empty) (.node (.node (.node
  (.empty) (.leaf 1585104237301190)) (.empty)) (.empty))) (.empty))))))))) (.node (.node (.node
  (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.empty) (.leaf
  745270720204194)) (.empty)) (.empty)))) (.empty)) (.node (.node (.node (.empty) (.node (.empty)
  (.node (.node (.leaf 235878900135727) (.empty)) (.empty)))) (.empty)) (.node (.node (.empty)
  (.node (.empty) (.node (.node (.leaf 62391171403196) (.empty)) (.empty)))) (.empty)))) (.node
  (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.leaf 68382143707359) (.empty))
  (.empty)))) (.empty)) (.empty)) (.empty))) (.node (.node (.node (.empty) (.node (.node (.empty)
  (.node (.empty) (.node (.node (.leaf 457350536123074) (.empty)) (.empty)))) (.empty))) (.empty))
  (.node (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.node (.leaf
  74774940545960) (.empty)) (.empty)))) (.empty))) (.node (.empty) (.node (.node (.empty) (.node
  (.node (.node (.empty) (.leaf 86532608894484)) (.empty)) (.empty))) (.empty)))))) (.node (.node
  (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.node (.leaf
  104403145940062) (.empty)) (.empty)))) (.empty)))) (.node (.node (.node (.node (.empty) (.node
  (.empty) (.node (.node (.leaf 152694399685247) (.empty)) (.empty)))) (.empty)) (.node (.node
  (.empty) (.node (.empty) (.node (.node (.leaf 157388283513617) (.empty)) (.empty)))) (.empty)))
  (.node (.empty) (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf 201571047916108))
  (.empty)) (.empty))) (.empty))))) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node
  (.empty) (.node (.node (.node (.empty) (.leaf 167955913974473)) (.empty)) (.empty)))
  (.empty))))))) (.node (.node (.node (.empty) (.node (.node (.node (.node (.empty) (.node
  (.empty) (.node (.node (.leaf 71455645938902) (.empty)) (.empty)))) (.empty)) (.node (.node
  (.empty) (.node (.empty) (.node (.node (.leaf 1169734939334389) (.empty)) (.empty)))) (.empty)))
  (.empty))) (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.node
  (.leaf 372586044840636) (.empty)) (.empty)))) (.empty))) (.empty)) (.node (.empty) (.node
  (.empty) (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf 602686471232975)) (.empty))
  (.empty))) (.empty)))))) (.node (.node (.node (.node (.node (.node (.empty) (.node (.empty)
  (.node (.node (.leaf 55154745049706) (.empty)) (.empty)))) (.empty)) (.empty)) (.node (.empty)
  (.node (.node (.empty) (.node (.empty) (.node (.node (.leaf 499716924901834) (.empty))
  (.empty)))) (.empty)))) (.node (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node
  (.node (.leaf 36080446419791) (.empty)) (.empty)))) (.empty))) (.node (.empty) (.node (.node
  (.empty) (.node (.node (.node (.empty) (.leaf 125495836875314)) (.empty)) (.empty)))
  (.empty))))) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node
  (.node (.node (.empty) (.leaf 1214651847665508)) (.empty)) (.empty))) (.empty)))))))) (.node
  (.node (.node (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.leaf
  553586148046172) (.empty)) (.empty)))) (.empty)) (.empty)) (.node (.empty) (.node (.node
  (.empty) (.node (.empty) (.node (.node (.leaf 51027865204929) (.empty)) (.empty)))) (.empty))))
  (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.leaf 38389810208128)
  (.empty)) (.empty)))) (.empty)) (.empty)) (.empty))) (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf 174818694379303)) (.empty))
  (.empty))) (.empty)))))) (.node (.node (.empty) (.node (.node (.node (.node (.empty) (.node
  (.empty) (.node (.node (.leaf 1188334427513761) (.empty)) (.empty)))) (.empty)) (.node (.node
  (.empty) (.node (.empty) (.node (.node (.leaf 67571863424616) (.empty)) (.empty)))) (.empty)))
  (.node (.empty) (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf 87992964082337))
  (.empty)) (.empty))) (.empty))))) (.node (.empty) (.node (.node (.node (.node (.empty) (.node
  (.empty) (.node (.node (.leaf 460581216915767) (.empty)) (.empty)))) (.empty)) (.empty)) (.node
  (.empty) (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf 526799090433466)) (.empty))
  (.empty))) (.empty))))))) (.node (.node (.node (.node (.node (.node (.node (.empty) (.node
  (.empty) (.node (.node (.leaf 113715597422291) (.empty)) (.empty)))) (.empty)) (.empty))
  (.empty)) (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.leaf
  164503624736498) (.empty)) (.empty)))) (.empty)) (.node (.node (.empty) (.node (.empty) (.node
  (.node (.leaf 146123525094527) (.empty)) (.empty)))) (.empty))) (.node (.empty) (.node (.node
  (.empty) (.node (.node (.node (.empty) (.leaf 253576587245125)) (.empty)) (.empty)))
  (.empty))))) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node
  (.node (.node (.empty) (.leaf 347757907766941)) (.empty)) (.empty))) (.empty)))))) (.node (.node
  (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.leaf 67246285709903)
  (.empty)) (.empty)))) (.empty)) (.node (.node (.empty) (.node (.empty) (.node (.node (.leaf
  204900238822416) (.empty)) (.empty)))) (.empty))) (.empty)) (.node (.node (.empty) (.node (.node
  (.empty) (.node (.empty) (.node (.node (.leaf 64813886478882) (.empty)) (.empty)))) (.empty)))
  (.node (.empty) (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf 139371644134092))
  (.empty)) (.empty))) (.empty))))) (.node (.node (.node (.node (.node (.empty) (.node (.empty)
  (.node (.node (.leaf 79144460712179) (.empty)) (.empty)))) (.empty)) (.empty)) (.empty)) (.node
  (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.leaf 560688643690904) (.empty))
  (.empty)))) (.empty)) (.empty)) (.node (.empty) (.node (.node (.empty) (.node (.node (.node
  (.empty) (.leaf 718366917556855)) (.empty)) (.empty))) (.empty)))))))))) (.node (.node (.node
  (.node (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.empty)
  (.leaf 1353814193728353)) (.empty)) (.empty)))) (.empty)) (.node (.node (.node (.empty) (.node
  (.empty) (.node (.node (.leaf 149433268803990) (.empty)) (.empty)))) (.empty)) (.node (.node
  (.empty) (.node (.empty) (.node (.node (.leaf 44086248113098) (.empty)) (.empty)))) (.empty))))
  (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.leaf 33343026171753)
  (.empty)) (.empty)))) (.empty)) (.empty)) (.empty))) (.node (.node (.node (.empty) (.node (.node
  (.empty) (.node (.empty) (.node (.node (.leaf 2277305849137216) (.empty)) (.empty)))) (.empty)))
  (.empty)) (.node (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.node (.leaf
  37421049525752) (.empty)) (.empty)))) (.empty))) (.node (.empty) (.node (.node (.empty) (.node
  (.node (.node (.empty) (.leaf 172750259375308)) (.empty)) (.empty))) (.empty)))))) (.node (.node
  (.empty) (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.leaf
  61493943415457) (.empty)) (.empty)))) (.empty)) (.node (.node (.empty) (.node (.empty) (.node
  (.node (.leaf 59963122604988) (.empty)) (.empty)))) (.empty))) (.node (.empty) (.node (.node
  (.empty) (.node (.node (.node (.empty) (.leaf 105873854319330)) (.empty)) (.empty)))
  (.empty))))) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node
  (.node (.node (.empty) (.leaf 306470184109244)) (.empty)) (.empty))) (.empty))))))) (.node
  (.node (.node (.empty) (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.leaf
  204214307813115) (.empty)) (.empty)))) (.empty)) (.empty)) (.empty))) (.node (.node (.node
  (.empty) (.node (.node (.empty) (.node (.empty) (.node (.node (.leaf 57994210185129) (.empty))
  (.empty)))) (.empty))) (.empty)) (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node
  (.node (.node (.empty) (.leaf 145906741379197)) (.empty)) (.empty))) (.empty)))))) (.node (.node
  (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.leaf 31045708413639)
  (.empty)) (.empty)))) (.empty)) (.empty)) (.node (.empty) (.node (.node (.empty) (.node (.empty)
  (.node (.node (.leaf 87850713858925) (.empty)) (.empty)))) (.empty)))) (.node (.node (.empty)
  (.node (.node (.empty) (.node (.empty) (.node (.node (.leaf 30391323517361) (.empty))
  (.empty)))) (.empty))) (.node (.empty) (.node (.node (.empty) (.node (.node (.node (.empty)
  (.leaf 144326065139251)) (.empty)) (.empty))) (.empty))))) (.node (.empty) (.node (.empty)
  (.node (.empty) (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf 1672164817153044))
  (.empty)) (.empty))) (.empty)))))))) (.node (.node (.node (.node (.node (.empty) (.node (.empty)
  (.node (.node (.empty) (.node (.empty) (.node (.node (.leaf 24189582544664) (.empty))
  (.empty)))) (.empty)))) (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.node
  (.leaf 64522861694974) (.empty)) (.empty)))) (.empty)) (.empty)) (.empty))) (.node (.node (.node
  (.empty) (.node (.node (.empty) (.node (.empty) (.node (.node (.leaf 435410881493582) (.empty))
  (.empty)))) (.empty))) (.empty)) (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node
  (.node (.node (.empty) (.leaf 324813002361593)) (.empty)) (.empty))) (.empty)))))) (.node (.node
  (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.node (.leaf
  34252416309390) (.empty)) (.empty)))) (.empty)))) (.node (.node (.node (.node (.empty) (.node
  (.empty) (.node (.node (.leaf 187022421787414) (.empty)) (.empty)))) (.empty)) (.node (.node
  (.empty) (.node (.empty) (.node (.node (.leaf 35913240878019) (.empty)) (.empty)))) (.empty)))
  (.node (.empty) (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf 69140446347990))
  (.empty)) (.empty))) (.empty))))) (.node (.empty) (.node (.node (.node (.node (.empty) (.node
  (.empty) (.node (.node (.leaf 254428792921409) (.empty)) (.empty)))) (.empty)) (.empty)) (.node
  (.empty) (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf 506338172198186)) (.empty))
  (.empty))) (.empty))))))) (.node (.node (.node (.node (.node (.node (.node (.empty) (.node
  (.empty) (.node (.node (.leaf 40554517419126) (.empty)) (.empty)))) (.empty)) (.empty))
  (.empty)) (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.leaf
  119957511721278) (.empty)) (.empty)))) (.empty)) (.node (.node (.empty) (.node (.empty) (.node
  (.node (.leaf 108791494080405) (.empty)) (.empty)))) (.empty))) (.node (.empty) (.node (.node
  (.empty) (.node (.node (.node (.empty) (.leaf 98646850141559)) (.empty)) (.empty))) (.empty)))))
  (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.node (.node
  (.empty) (.leaf 181210611300070)) (.empty)) (.empty))) (.empty)))))) (.node (.node (.node (.node
  (.node (.node (.empty) (.node (.empty) (.node (.node (.leaf 33429920339177) (.empty))
  (.empty)))) (.empty)) (.node (.node (.empty) (.node (.empty) (.node (.node (.leaf
  277609451233126) (.empty)) (.empty)))) (.empty))) (.empty)) (.node (.node (.empty) (.node (.node
  (.empty) (.node (.empty) (.node (.node (.leaf 37819024207328) (.empty)) (.empty)))) (.empty)))
  (.node (.empty) (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf 553001485533391))
  (.empty)) (.empty))) (.empty))))) (.node (.node (.node (.node (.node (.empty) (.node (.empty)
  (.node (.node (.leaf 54998017312909) (.empty)) (.empty)))) (.empty)) (.empty)) (.empty)) (.node
  (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.leaf 171948937188645) (.empty))
  (.empty)))) (.empty)) (.empty)) (.node (.empty) (.node (.node (.empty) (.node (.node (.node
  (.empty) (.leaf 515854559643862)) (.empty)) (.empty))) (.empty))))))))) (.node (.node (.node
  (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.empty) (.leaf
  207787609101088)) (.empty)) (.empty)))) (.empty)) (.node (.node (.node (.empty) (.node (.empty)
  (.node (.node (.leaf 316697506796142) (.empty)) (.empty)))) (.empty)) (.node (.node (.empty)
  (.node (.empty) (.node (.node (.leaf 30787162717710) (.empty)) (.empty)))) (.empty)))) (.node
  (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.leaf 39983432716051) (.empty))
  (.empty)))) (.empty)) (.empty)) (.empty))) (.node (.node (.node (.empty) (.node (.node (.empty)
  (.node (.empty) (.node (.node (.leaf 144068230068369) (.empty)) (.empty)))) (.empty))) (.empty))
  (.node (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.node (.leaf
  51661614173648) (.empty)) (.empty)))) (.empty))) (.node (.empty) (.node (.node (.empty) (.node
  (.node (.node (.empty) (.leaf 168166225589153)) (.empty)) (.empty))) (.empty)))))) (.node (.node
  (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.node (.leaf
  36963073188538) (.empty)) (.empty)))) (.empty)))) (.node (.node (.node (.node (.empty) (.node
  (.empty) (.node (.node (.leaf 113164577035120) (.empty)) (.empty)))) (.empty)) (.node (.node
  (.empty) (.node (.empty) (.node (.node (.leaf 114149413782154) (.empty)) (.empty)))) (.empty)))
  (.node (.empty) (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf 296560429380273))
  (.empty)) (.empty))) (.empty))))) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node
  (.empty) (.node (.node (.node (.empty) (.leaf 438374280791540)) (.empty)) (.empty)))
  (.empty))))))) (.node (.node (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node
  (.node (.leaf 37765098074147) (.empty)) (.empty)))) (.empty)) (.empty)) (.empty)) (.node (.node
  (.node (.node (.empty) (.node (.empty) (.node (.node (.leaf 37933550885979) (.empty))
  (.empty)))) (.empty)) (.node (.node (.empty) (.node (.empty) (.node (.node (.leaf
  180777451346281) (.empty)) (.empty)))) (.empty))) (.empty))) (.node (.node (.node (.empty)
  (.node (.node (.empty) (.node (.empty) (.node (.node (.leaf 204996727591537) (.empty))
  (.empty)))) (.empty))) (.empty)) (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node
  (.node (.node (.empty) (.leaf 209433947992474)) (.empty)) (.empty))) (.empty)))))) (.node (.node
  (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.leaf 26325065137806)
  (.empty)) (.empty)))) (.empty)) (.empty)) (.empty)) (.node (.node (.empty) (.node (.node
  (.empty) (.node (.empty) (.node (.node (.leaf 60639863769698) (.empty)) (.empty)))) (.empty)))
  (.node (.empty) (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf 176272093833299))
  (.empty)) (.empty))) (.empty))))) (.node (.empty) (.node (.node (.node (.node (.empty) (.node
  (.empty) (.node (.node (.leaf 536448442737877) (.empty)) (.empty)))) (.empty)) (.empty)) (.node
  (.empty) (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf 1106080870369611))
  (.empty)) (.empty))) (.empty)))))))) (.node (.node (.node (.node (.node (.node (.node (.node
  (.empty) (.node (.empty) (.node (.node (.leaf 97418566176500) (.empty)) (.empty)))) (.empty))
  (.empty)) (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.node (.leaf
  28568024865366) (.empty)) (.empty)))) (.empty)))) (.node (.node (.node (.node (.empty) (.node
  (.empty) (.node (.node (.leaf 32206412087364) (.empty)) (.empty)))) (.empty)) (.empty))
  (.empty))) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.node
  (.node (.empty) (.leaf 105986502904048)) (.empty)) (.empty))) (.empty)))))) (.node (.node
  (.empty) (.node (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.node (.leaf
  192229279456755) (.empty)) (.empty)))) (.empty))) (.node (.empty) (.node (.node (.empty) (.node
  (.node (.node (.empty) (.leaf 81368169083904)) (.empty)) (.empty))) (.empty))))) (.node (.empty)
  (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.leaf 70185560646721)
  (.empty)) (.empty)))) (.empty)) (.empty)) (.node (.empty) (.node (.node (.empty) (.node (.node
  (.node (.empty) (.leaf 3213492942630575)) (.empty)) (.empty))) (.empty))))))) (.node (.node
  (.node (.empty) (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.leaf
  62695473987217) (.empty)) (.empty)))) (.empty)) (.node (.node (.empty) (.node (.empty) (.node
  (.node (.leaf 58814331451247) (.empty)) (.empty)))) (.empty))) (.node (.empty) (.node (.node
  (.empty) (.node (.node (.node (.empty) (.leaf 1432720235565856)) (.empty)) (.empty)))
  (.empty))))) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node
  (.node (.node (.empty) (.leaf 413541596163045)) (.empty)) (.empty))) (.empty)))))) (.node (.node
  (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.leaf 47695741013088)
  (.empty)) (.empty)))) (.empty)) (.node (.node (.empty) (.node (.empty) (.node (.node (.leaf
  127816731457976) (.empty)) (.empty)))) (.empty))) (.empty)) (.node (.node (.empty) (.node (.node
  (.empty) (.node (.empty) (.node (.node (.leaf 31436694745267) (.empty)) (.empty)))) (.empty)))
  (.node (.empty) (.node (.node (.empty) (.node (.node (.node (.empty) (.leaf 193528028703886))
  (.empty)) (.empty))) (.empty))))) (.node (.node (.node (.node (.node (.empty) (.node (.empty)
  (.node (.node (.leaf 39843066052544) (.empty)) (.empty)))) (.empty)) (.empty)) (.empty)) (.node
  (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.leaf 2751448823018903) (.empty))
  (.empty)))) (.empty)) (.empty)) (.node (.empty) (.node (.node (.empty) (.node (.node (.node
  (.empty) (.leaf 451683179962747)) (.empty)) (.empty))) (.empty))))))))))

/-- Certificate definition `subTree58Val`. -/
def subTree58Val : NatTree :=
  .node (.node (.node (.node (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.node
  (.empty) (.node (.empty) (.node (.node (.leaf 425651367657464) (.empty)) (.empty)))) (.empty)))
  (.empty))) (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.empty)
  (.leaf 11229347527666085)) (.empty)) (.empty)))) (.empty)) (.empty)) (.node (.node (.node (.node
  (.empty) (.node (.empty) (.node (.node (.leaf 532602921930181) (.empty)) (.empty)))) (.empty))
  (.empty)) (.empty)))) (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.node
  (.node (.empty) (.leaf 439127872476134)) (.empty)) (.empty)))) (.node (.node (.empty) (.node
  (.empty) (.node (.node (.leaf 69709869415261) (.empty)) (.empty)))) (.empty))) (.node (.node
  (.node (.empty) (.node (.empty) (.node (.node (.leaf 75573830146849) (.empty)) (.empty))))
  (.empty)) (.empty))) (.empty)) (.node (.node (.node (.node (.empty) (.node (.empty) (.node
  (.node (.node (.empty) (.leaf 349497846780322)) (.empty)) (.empty)))) (.node (.node (.empty)
  (.node (.empty) (.node (.node (.leaf 122991936191200) (.empty)) (.empty)))) (.empty))) (.empty))
  (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.leaf 138737637780178)
  (.empty)) (.empty)))) (.empty)) (.empty)) (.empty))))) (.node (.node (.node (.node (.node (.node
  (.empty) (.node (.empty) (.node (.node (.node (.empty) (.leaf 375083952079732)) (.empty))
  (.empty)))) (.node (.node (.empty) (.node (.empty) (.node (.node (.leaf 50771324701178)
  (.empty)) (.empty)))) (.empty))) (.node (.node (.node (.empty) (.node (.empty) (.node (.node
  (.leaf 244288267898471) (.empty)) (.empty)))) (.empty)) (.empty))) (.node (.node (.empty) (.node
  (.node (.empty) (.node (.empty) (.node (.node (.leaf 588929928539385) (.empty)) (.empty))))
  (.empty))) (.empty))) (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.node
  (.empty) (.leaf 305379787253610)) (.empty)) (.empty)))) (.node (.node (.empty) (.node (.empty)
  (.node (.node (.leaf 106782910962542) (.empty)) (.empty)))) (.empty))) (.empty)) (.node (.node
  (.node (.node (.empty) (.node (.empty) (.node (.node (.leaf 212863824221010) (.empty))
  (.empty)))) (.empty)) (.empty)) (.empty)))) (.node (.node (.node (.node (.node (.empty) (.node
  (.empty) (.node (.node (.node (.empty) (.leaf 422317841581667)) (.empty)) (.empty)))) (.node
  (.node (.empty) (.node (.empty) (.node (.node (.leaf 217204729093557) (.empty)) (.empty))))
  (.empty))) (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.leaf 54532072569909)
  (.empty)) (.empty)))) (.empty)) (.empty))) (.node (.node (.node (.node (.empty) (.node (.empty)
  (.node (.node (.leaf 738677785542089) (.empty)) (.empty)))) (.empty)) (.empty)) (.empty)))
  (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.empty) (.leaf
  227655861222625)) (.empty)) (.empty)))) (.node (.node (.empty) (.node (.empty) (.node (.node
  (.leaf 181312363252578) (.empty)) (.empty)))) (.empty))) (.empty)) (.node (.node (.node (.node
  (.empty) (.node (.empty) (.node (.node (.leaf 126098986803942) (.empty)) (.empty)))) (.empty))
  (.empty)) (.empty)))))) (.node (.node (.node (.node (.node (.node (.node (.empty) (.node
  (.empty) (.node (.node (.node (.empty) (.leaf 892769411826252)) (.empty)) (.empty)))) (.node
  (.node (.empty) (.node (.empty) (.node (.node (.leaf 55448345240463) (.empty)) (.empty))))
  (.empty))) (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.leaf 171124881002479)
  (.empty)) (.empty)))) (.empty)) (.empty))) (.node (.node (.empty) (.node (.node (.empty) (.node
  (.empty) (.node (.node (.leaf 175657699266096) (.empty)) (.empty)))) (.empty))) (.empty)))
  (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.empty) (.leaf
  1194132704002411)) (.empty)) (.empty)))) (.empty)) (.empty)) (.node (.node (.node (.node
  (.empty) (.node (.empty) (.node (.node (.leaf 967201343111732) (.empty)) (.empty)))) (.empty))
  (.empty)) (.empty)))) (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.node
  (.node (.empty) (.leaf 953554013312520)) (.empty)) (.empty)))) (.node (.node (.empty) (.node
  (.empty) (.node (.node (.leaf 374129844785168) (.empty)) (.empty)))) (.empty))) (.empty))
  (.empty)) (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.empty)
  (.leaf 282852131203263)) (.empty)) (.empty)))) (.node (.node (.empty) (.node (.empty) (.node
  (.node (.leaf 80371716985586) (.empty)) (.empty)))) (.empty))) (.empty)) (.node (.node (.node
  (.node (.empty) (.node (.empty) (.node (.node (.leaf 188915361682084) (.empty)) (.empty))))
  (.empty)) (.empty)) (.empty))))) (.node (.node (.node (.node (.node (.node (.empty) (.node
  (.empty) (.node (.node (.node (.empty) (.leaf 382445662794153)) (.empty)) (.empty)))) (.empty))
  (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.leaf 411311773611486) (.empty))
  (.empty)))) (.empty)) (.empty))) (.empty)) (.node (.node (.node (.node (.empty) (.node (.empty)
  (.node (.node (.node (.empty) (.leaf 517588113824054)) (.empty)) (.empty)))) (.node (.node
  (.empty) (.node (.empty) (.node (.node (.leaf 157421334199318) (.empty)) (.empty)))) (.empty)))
  (.empty)) (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.leaf
  92358062229395) (.empty)) (.empty)))) (.empty)) (.empty)) (.empty)))) (.node (.node (.node
  (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.empty) (.leaf 1838883647600328))
  (.empty)) (.empty)))) (.node (.node (.empty) (.node (.empty) (.node (.node (.leaf
  149322902229386) (.empty)) (.empty)))) (.empty))) (.node (.node (.node (.empty) (.node (.empty)
  (.node (.node (.leaf 59192387603815) (.empty)) (.empty)))) (.empty)) (.empty))) (.node (.node
  (.node (.node (.empty) (.node (.empty) (.node (.node (.leaf 213032849872193) (.empty))
  (.empty)))) (.empty)) (.empty)) (.empty))) (.node (.node (.node (.empty) (.node (.node (.empty)
  (.node (.empty) (.node (.node (.leaf 779685823891824) (.empty)) (.empty)))) (.empty))) (.empty))
  (.empty)))))) (.node (.node (.node (.node (.node (.node (.node (.empty) (.node (.node (.empty)
  (.node (.empty) (.node (.node (.leaf 155594751393555) (.empty)) (.empty)))) (.empty))) (.empty))
  (.node (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.node (.leaf
  159141255283229) (.empty)) (.empty)))) (.empty))) (.empty))) (.node (.node (.node (.node
  (.empty) (.node (.empty) (.node (.node (.node (.empty) (.leaf 542358858586237)) (.empty))
  (.empty)))) (.empty)) (.empty)) (.node (.node (.node (.node (.empty) (.node (.empty) (.node
  (.node (.leaf 146478238561504) (.empty)) (.empty)))) (.empty)) (.empty)) (.empty)))) (.node
  (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.empty) (.leaf
  1257548603709528)) (.empty)) (.empty)))) (.node (.node (.empty) (.node (.empty) (.node (.node
  (.leaf 44780503044393) (.empty)) (.empty)))) (.empty))) (.node (.node (.node (.empty) (.node
  (.empty) (.node (.node (.leaf 56925574216563) (.empty)) (.empty)))) (.empty)) (.empty)))
  (.empty)) (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.empty)
  (.leaf 366210862207574)) (.empty)) (.empty)))) (.node (.node (.empty) (.node (.empty) (.node
  (.node (.leaf 95303022889321) (.empty)) (.empty)))) (.empty))) (.empty)) (.node (.node (.node
  (.node (.empty) (.node (.empty) (.node (.node (.leaf 930763696758588) (.empty)) (.empty))))
  (.empty)) (.empty)) (.empty))))) (.node (.node (.node (.node (.node (.node (.empty) (.node
  (.empty) (.node (.node (.node (.empty) (.leaf 746422788304968)) (.empty)) (.empty)))) (.node
  (.node (.empty) (.node (.empty) (.node (.node (.leaf 111498558892437) (.empty)) (.empty))))
  (.empty))) (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.leaf 120022351264406)
  (.empty)) (.empty)))) (.empty)) (.empty))) (.empty)) (.node (.node (.node (.node (.empty) (.node
  (.empty) (.node (.node (.node (.empty) (.leaf 456182142661020)) (.empty)) (.empty)))) (.empty))
  (.empty)) (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.leaf
  104534195471757) (.empty)) (.empty)))) (.empty)) (.empty)) (.empty)))) (.node (.node (.node
  (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.empty) (.leaf 333700618462331))
  (.empty)) (.empty)))) (.node (.node (.empty) (.node (.empty) (.node (.node (.leaf
  84154444616583) (.empty)) (.empty)))) (.empty))) (.node (.node (.node (.empty) (.node (.empty)
  (.node (.node (.leaf 368521924874786) (.empty)) (.empty)))) (.empty)) (.empty))) (.node (.node
  (.node (.node (.empty) (.node (.empty) (.node (.node (.leaf 469956929125468) (.empty))
  (.empty)))) (.empty)) (.empty)) (.empty))) (.node (.node (.node (.node (.empty) (.node (.empty)
  (.node (.node (.node (.empty) (.leaf 145973506151070)) (.empty)) (.empty)))) (.node (.node
  (.empty) (.node (.empty) (.node (.node (.leaf 96189505360525) (.empty)) (.empty)))) (.empty)))
  (.empty)) (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.leaf
  192632088763714) (.empty)) (.empty)))) (.empty)) (.empty)) (.empty)))))) (.node (.node (.node
  (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.empty) (.leaf
  557781277396692)) (.empty)) (.empty)))) (.node (.node (.empty) (.node (.empty) (.node (.node
  (.leaf 341582348385010) (.empty)) (.empty)))) (.empty))) (.node (.node (.node (.empty) (.node
  (.empty) (.node (.node (.leaf 95340702126874) (.empty)) (.empty)))) (.empty)) (.empty))) (.node
  (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.node (.leaf 374043031404560)
  (.empty)) (.empty)))) (.empty))) (.empty))) (.node (.node (.node (.node (.empty) (.node (.empty)
  (.node (.node (.node (.empty) (.leaf 270291611290335)) (.empty)) (.empty)))) (.node (.node
  (.empty) (.node (.empty) (.node (.node (.leaf 165220385673274) (.empty)) (.empty)))) (.empty)))
  (.empty)) (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.leaf
  114957546461494) (.empty)) (.empty)))) (.empty)) (.empty)) (.empty)))) (.node (.node (.node
  (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.empty) (.leaf 812542282369062))
  (.empty)) (.empty)))) (.node (.node (.empty) (.node (.empty) (.node (.node (.leaf
  107049696938626) (.empty)) (.empty)))) (.empty))) (.node (.node (.node (.empty) (.node (.empty)
  (.node (.node (.leaf 120707359018769) (.empty)) (.empty)))) (.empty)) (.empty))) (.empty))
  (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.empty) (.leaf
  506545904517638)) (.empty)) (.empty)))) (.node (.node (.empty) (.node (.empty) (.node (.node
  (.leaf 91389627185280) (.empty)) (.empty)))) (.empty))) (.empty)) (.empty)))) (.node (.node
  (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.empty) (.leaf
  515205625981231)) (.empty)) (.empty)))) (.node (.node (.empty) (.node (.empty) (.node (.node
  (.leaf 52921476922292) (.empty)) (.empty)))) (.empty))) (.node (.node (.node (.empty) (.node
  (.empty) (.node (.node (.leaf 48567942943191) (.empty)) (.empty)))) (.empty)) (.empty)))
  (.empty)) (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.empty)
  (.leaf 1131918705874132)) (.empty)) (.empty)))) (.node (.node (.empty) (.node (.empty) (.node
  (.node (.leaf 752546466094053) (.empty)) (.empty)))) (.empty))) (.empty)) (.node (.node (.node
  (.node (.empty) (.node (.empty) (.node (.node (.leaf 108652475942107) (.empty)) (.empty))))
  (.empty)) (.empty)) (.empty)))) (.node (.node (.node (.node (.node (.empty) (.node (.empty)
  (.node (.node (.node (.empty) (.leaf 608411871425515)) (.empty)) (.empty)))) (.empty)) (.node
  (.node (.node (.empty) (.node (.empty) (.node (.node (.leaf 164618358778540) (.empty))
  (.empty)))) (.empty)) (.empty))) (.node (.node (.node (.node (.empty) (.node (.empty) (.node
  (.node (.leaf 188700718116627) (.empty)) (.empty)))) (.empty)) (.empty)) (.empty))) (.node
  (.node (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.node (.leaf
  120437949344143) (.empty)) (.empty)))) (.empty))) (.empty)) (.empty))))))) (.node (.node (.node
  (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.empty) (.node (.empty)
  (.node (.node (.leaf 358072622682321) (.empty)) (.empty)))) (.empty))) (.empty))) (.node (.node
  (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.empty) (.leaf 1562905844842193))
  (.empty)) (.empty)))) (.empty)) (.empty)) (.node (.node (.node (.node (.empty) (.node (.empty)
  (.node (.node (.leaf 284626728413169) (.empty)) (.empty)))) (.empty)) (.empty)) (.empty))))
  (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.empty) (.leaf
  364772247038160)) (.empty)) (.empty)))) (.empty)) (.node (.node (.node (.empty) (.node (.empty)
  (.node (.node (.leaf 123126771715144) (.empty)) (.empty)))) (.empty)) (.empty))) (.empty))
  (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.empty) (.leaf
  219087950485582)) (.empty)) (.empty)))) (.node (.node (.empty) (.node (.empty) (.node (.node
  (.leaf 157659831844289) (.empty)) (.empty)))) (.empty))) (.empty)) (.node (.node (.node (.node
  (.empty) (.node (.empty) (.node (.node (.leaf 493564109535242) (.empty)) (.empty)))) (.empty))
  (.empty)) (.empty))))) (.node (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node
  (.node (.node (.empty) (.leaf 575880358445517)) (.empty)) (.empty)))) (.node (.node (.empty)
  (.node (.empty) (.node (.node (.leaf 66513573049019) (.empty)) (.empty)))) (.empty))) (.node
  (.node (.node (.empty) (.node (.empty) (.node (.node (.leaf 125011270425981) (.empty))
  (.empty)))) (.empty)) (.empty))) (.node (.node (.empty) (.node (.node (.empty) (.node (.empty)
  (.node (.node (.leaf 3260290306247790) (.empty)) (.empty)))) (.empty))) (.empty))) (.node (.node
  (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.empty) (.leaf 904233032614993))
  (.empty)) (.empty)))) (.node (.node (.empty) (.node (.empty) (.node (.node (.leaf
  48997159942320) (.empty)) (.empty)))) (.empty))) (.empty)) (.node (.node (.node (.node (.empty)
  (.node (.empty) (.node (.node (.leaf 310204812635405) (.empty)) (.empty)))) (.empty)) (.empty))
  (.empty)))) (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.node
  (.empty) (.leaf 399517440457561)) (.empty)) (.empty)))) (.node (.node (.empty) (.node (.empty)
  (.node (.node (.leaf 76650272167443) (.empty)) (.empty)))) (.empty))) (.node (.node (.node
  (.empty) (.node (.empty) (.node (.node (.leaf 96273468876191) (.empty)) (.empty)))) (.empty))
  (.empty))) (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.leaf
  549829320629673) (.empty)) (.empty)))) (.empty)) (.empty)) (.empty))) (.node (.node (.node
  (.node (.empty) (.node (.empty) (.node (.node (.node (.empty) (.leaf 171970824839052)) (.empty))
  (.empty)))) (.node (.node (.empty) (.node (.empty) (.node (.node (.leaf 115333737794049)
  (.empty)) (.empty)))) (.empty))) (.empty)) (.node (.node (.node (.node (.empty) (.node (.empty)
  (.node (.node (.leaf 102464943495442) (.empty)) (.empty)))) (.empty)) (.empty)) (.empty))))))
  (.node (.node (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.node
  (.empty) (.leaf 2704516506949596)) (.empty)) (.empty)))) (.node (.node (.empty) (.node (.empty)
  (.node (.node (.leaf 106274593393782) (.empty)) (.empty)))) (.empty))) (.node (.node (.node
  (.empty) (.node (.empty) (.node (.node (.leaf 79077733367833) (.empty)) (.empty)))) (.empty))
  (.empty))) (.node (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.node (.leaf
  519307534365978) (.empty)) (.empty)))) (.empty))) (.empty))) (.node (.node (.node (.node
  (.empty) (.node (.empty) (.node (.node (.node (.empty) (.leaf 566478210360013)) (.empty))
  (.empty)))) (.empty)) (.empty)) (.node (.node (.node (.node (.empty) (.node (.empty) (.node
  (.node (.leaf 202253542842330) (.empty)) (.empty)))) (.empty)) (.empty)) (.empty)))) (.node
  (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.empty) (.leaf
  586828549025674)) (.empty)) (.empty)))) (.node (.node (.empty) (.node (.empty) (.node (.node
  (.leaf 129339229148624) (.empty)) (.empty)))) (.empty))) (.empty)) (.empty)) (.node (.node
  (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.empty) (.leaf 181223408774771))
  (.empty)) (.empty)))) (.node (.node (.empty) (.node (.empty) (.node (.node (.leaf
  138476519014962) (.empty)) (.empty)))) (.empty))) (.empty)) (.empty)))) (.node (.node (.node
  (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.empty) (.leaf
  239324047413327)) (.empty)) (.empty)))) (.empty)) (.empty)) (.empty)) (.node (.node (.node
  (.node (.empty) (.node (.empty) (.node (.node (.node (.empty) (.leaf 1458439899046962))
  (.empty)) (.empty)))) (.node (.node (.empty) (.node (.empty) (.node (.node (.leaf
  246284868447168) (.empty)) (.empty)))) (.empty))) (.empty)) (.node (.node (.node (.node (.empty)
  (.node (.empty) (.node (.node (.leaf 193012992343103) (.empty)) (.empty)))) (.empty)) (.empty))
  (.empty)))) (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.node
  (.empty) (.leaf 1322920482963820)) (.empty)) (.empty)))) (.empty)) (.node (.node (.node (.empty)
  (.node (.empty) (.node (.node (.leaf 91904224699391) (.empty)) (.empty)))) (.empty)) (.empty)))
  (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.leaf 315195994860891)
  (.empty)) (.empty)))) (.empty)) (.empty)) (.empty))) (.node (.node (.node (.empty) (.node (.node
  (.empty) (.node (.empty) (.node (.node (.leaf 266272365959226) (.empty)) (.empty)))) (.empty)))
  (.empty)) (.empty)))))) (.node (.node (.node (.node (.node (.node (.node (.node (.empty) (.node
  (.empty) (.node (.node (.node (.empty) (.leaf 174367786833675)) (.empty)) (.empty)))) (.node
  (.node (.empty) (.node (.empty) (.node (.node (.leaf 86411248176459) (.empty)) (.empty))))
  (.empty))) (.empty)) (.node (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.node
  (.leaf 269747718121872) (.empty)) (.empty)))) (.empty))) (.empty))) (.node (.node (.node (.node
  (.empty) (.node (.empty) (.node (.node (.node (.empty) (.leaf 904809016250610)) (.empty))
  (.empty)))) (.empty)) (.empty)) (.node (.node (.node (.node (.empty) (.node (.empty) (.node
  (.node (.leaf 332855354654134) (.empty)) (.empty)))) (.empty)) (.empty)) (.empty)))) (.node
  (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.empty) (.leaf
  2786602326626838)) (.empty)) (.empty)))) (.empty)) (.empty)) (.empty)) (.node (.node (.node
  (.node (.empty) (.node (.empty) (.node (.node (.node (.empty) (.leaf 166307764366913)) (.empty))
  (.empty)))) (.node (.node (.empty) (.node (.empty) (.node (.node (.leaf 167424354515097)
  (.empty)) (.empty)))) (.empty))) (.empty)) (.node (.node (.node (.node (.empty) (.node (.empty)
  (.node (.node (.leaf 305681250637522) (.empty)) (.empty)))) (.empty)) (.empty)) (.empty)))))
  (.node (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.empty)
  (.leaf 264112975348481)) (.empty)) (.empty)))) (.empty)) (.node (.node (.node (.empty) (.node
  (.empty) (.node (.node (.leaf 143437898095542) (.empty)) (.empty)))) (.empty)) (.empty)))
  (.empty)) (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.empty)
  (.leaf 408972754788289)) (.empty)) (.empty)))) (.empty)) (.empty)) (.node (.node (.node (.node
  (.empty) (.node (.empty) (.node (.node (.leaf 155880010519576) (.empty)) (.empty)))) (.empty))
  (.empty)) (.empty)))) (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.node
  (.node (.empty) (.leaf 621465320757655)) (.empty)) (.empty)))) (.node (.node (.empty) (.node
  (.empty) (.node (.node (.leaf 69362964998436) (.empty)) (.empty)))) (.empty))) (.node (.node
  (.node (.empty) (.node (.empty) (.node (.node (.leaf 113676842285078) (.empty)) (.empty))))
  (.empty)) (.empty))) (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.leaf
  650082070060660) (.empty)) (.empty)))) (.empty)) (.empty)) (.empty))) (.node (.node (.node
  (.empty) (.node (.node (.empty) (.node (.empty) (.node (.node (.leaf 167584858788870) (.empty))
  (.empty)))) (.empty))) (.empty)) (.empty))))) (.node (.node (.node (.node (.node (.node (.node
  (.empty) (.node (.empty) (.node (.node (.node (.empty) (.leaf 305295014815038)) (.empty))
  (.empty)))) (.node (.node (.empty) (.node (.empty) (.node (.node (.leaf 89000686553254)
  (.empty)) (.empty)))) (.empty))) (.node (.node (.node (.empty) (.node (.empty) (.node (.node
  (.leaf 86907145964949) (.empty)) (.empty)))) (.empty)) (.empty))) (.node (.node (.empty) (.node
  (.node (.empty) (.node (.empty) (.node (.node (.leaf 461806506937526) (.empty)) (.empty))))
  (.empty))) (.empty))) (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.node
  (.empty) (.leaf 319671466040974)) (.empty)) (.empty)))) (.node (.node (.empty) (.node (.empty)
  (.node (.node (.leaf 86434292758332) (.empty)) (.empty)))) (.empty))) (.empty)) (.node (.node
  (.node (.node (.empty) (.node (.empty) (.node (.node (.leaf 137064789534383) (.empty))
  (.empty)))) (.empty)) (.empty)) (.empty)))) (.node (.node (.node (.node (.node (.empty) (.node
  (.empty) (.node (.node (.node (.empty) (.leaf 1514891536019771)) (.empty)) (.empty)))) (.node
  (.node (.empty) (.node (.empty) (.node (.node (.leaf 112003252878776) (.empty)) (.empty))))
  (.empty))) (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.leaf 72016018952597)
  (.empty)) (.empty)))) (.empty)) (.empty))) (.node (.node (.node (.node (.empty) (.node (.empty)
  (.node (.node (.leaf 4068256773903868) (.empty)) (.empty)))) (.empty)) (.empty)) (.empty)))
  (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.empty) (.leaf
  372052390572887)) (.empty)) (.empty)))) (.node (.node (.empty) (.node (.empty) (.node (.node
  (.leaf 273253430828955) (.empty)) (.empty)))) (.empty))) (.empty)) (.node (.node (.node (.node
  (.empty) (.node (.empty) (.node (.node (.leaf 58795240320675) (.empty)) (.empty)))) (.empty))
  (.empty)) (.empty))))) (.node (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node
  (.node (.node (.empty) (.leaf 288568733405096)) (.empty)) (.empty)))) (.node (.node (.empty)
  (.node (.empty) (.node (.node (.leaf 113690132674503) (.empty)) (.empty)))) (.empty))) (.empty))
  (.empty)) (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.empty)
  (.leaf 293779059891999)) (.empty)) (.empty)))) (.node (.node (.empty) (.node (.empty) (.node
  (.node (.leaf 446742254880794) (.empty)) (.empty)))) (.empty))) (.empty)) (.node (.node (.node
  (.node (.empty) (.node (.empty) (.node (.node (.leaf 176086517984305) (.empty)) (.empty))))
  (.empty)) (.empty)) (.empty)))) (.node (.node (.node (.node (.node (.empty) (.node (.empty)
  (.node (.node (.node (.empty) (.leaf 2068917485608783)) (.empty)) (.empty)))) (.empty))
  (.empty)) (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.leaf
  413607330406728) (.empty)) (.empty)))) (.empty)) (.empty)) (.empty))) (.node (.node (.node
  (.empty) (.node (.node (.empty) (.node (.empty) (.node (.node (.leaf 227143610402289) (.empty))
  (.empty)))) (.empty))) (.empty)) (.empty)))))))

/-- Certificate definition `subTree59Val`. -/
def subTree59Val : NatTree :=
  .node (.node (.node (.node (.node (.node (.node (.node (.node (.empty) (.node (.node (.empty)
  (.node (.empty) (.node (.node (.leaf 74179676125689) (.empty)) (.empty)))) (.empty))) (.empty))
  (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.empty) (.leaf
  573865994200699)) (.empty)) (.empty)))) (.empty)) (.node (.node (.node (.empty) (.node (.empty)
  (.node (.node (.leaf 258605465948892) (.empty)) (.empty)))) (.empty)) (.empty)))) (.node (.node
  (.empty) (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.leaf 77867518401791)
  (.empty)) (.empty)))) (.empty)) (.empty))) (.node (.node (.node (.empty) (.node (.empty) (.node
  (.node (.node (.empty) (.leaf 721873254429917)) (.empty)) (.empty)))) (.empty)) (.node (.node
  (.node (.empty) (.node (.empty) (.node (.node (.leaf 249112536480131) (.empty)) (.empty))))
  (.empty)) (.empty))))) (.node (.node (.empty) (.node (.node (.node (.empty) (.node (.empty)
  (.node (.node (.node (.empty) (.leaf 730554309863653)) (.empty)) (.empty)))) (.empty))
  (.empty))) (.node (.node (.empty) (.node (.node (.node (.empty) (.node (.empty) (.node (.node
  (.leaf 503945867305522) (.empty)) (.empty)))) (.empty)) (.empty))) (.node (.node (.node (.empty)
  (.node (.empty) (.node (.node (.node (.empty) (.leaf 23676778179302792)) (.empty)) (.empty))))
  (.empty)) (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.leaf 461873421073601)
  (.empty)) (.empty)))) (.empty)) (.empty)))))) (.node (.node (.node (.empty) (.node (.node (.node
  (.empty) (.node (.empty) (.node (.node (.node (.empty) (.leaf 2729863966119460)) (.empty))
  (.empty)))) (.empty)) (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.leaf
  651869132909321) (.empty)) (.empty)))) (.empty)) (.empty)))) (.node (.node (.empty) (.node
  (.node (.node (.empty) (.node (.empty) (.node (.node (.leaf 3326466902219507) (.empty))
  (.empty)))) (.empty)) (.empty))) (.node (.node (.node (.empty) (.node (.empty) (.node (.node
  (.node (.empty) (.leaf 10708747731511597)) (.empty)) (.empty)))) (.empty)) (.node (.node (.node
  (.empty) (.node (.empty) (.node (.node (.leaf 266276344363694) (.empty)) (.empty)))) (.empty))
  (.empty))))) (.node (.node (.empty) (.node (.node (.node (.empty) (.node (.empty) (.node (.node
  (.node (.empty) (.leaf 799001162158697)) (.empty)) (.empty)))) (.empty)) (.node (.node (.node
  (.empty) (.node (.empty) (.node (.node (.leaf 601120615608043) (.empty)) (.empty)))) (.empty))
  (.empty)))) (.node (.node (.empty) (.node (.node (.node (.empty) (.node (.empty) (.node (.node
  (.leaf 293722951121738) (.empty)) (.empty)))) (.empty)) (.empty))) (.node (.empty) (.node (.node
  (.node (.empty) (.node (.empty) (.node (.node (.leaf 2787296135446663) (.empty)) (.empty))))
  (.empty)) (.empty))))))) (.node (.node (.node (.node (.empty) (.node (.node (.node (.empty)
  (.node (.empty) (.node (.node (.node (.empty) (.leaf 613923061061881)) (.empty)) (.empty))))
  (.empty)) (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.leaf 1267454799194053)
  (.empty)) (.empty)))) (.empty)) (.empty)))) (.node (.node (.empty) (.node (.node (.node (.empty)
  (.node (.empty) (.node (.node (.leaf 124761140185700) (.empty)) (.empty)))) (.empty)) (.empty)))
  (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.empty) (.leaf
  8812452368558397)) (.empty)) (.empty)))) (.empty)) (.node (.node (.node (.empty) (.node (.empty)
  (.node (.node (.leaf 206848168519391) (.empty)) (.empty)))) (.empty)) (.empty))))) (.node (.node
  (.node (.empty) (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.leaf
  63046841087144) (.empty)) (.empty)))) (.empty)) (.empty))) (.node (.node (.node (.empty) (.node
  (.empty) (.node (.node (.node (.empty) (.leaf 940642778571974)) (.empty)) (.empty)))) (.empty))
  (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.leaf 3322494134811213) (.empty))
  (.empty)))) (.empty)) (.empty)))) (.node (.node (.empty) (.node (.node (.node (.empty) (.node
  (.empty) (.node (.node (.leaf 702520863941986) (.empty)) (.empty)))) (.empty)) (.empty))) (.node
  (.empty) (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.leaf 801752352518073)
  (.empty)) (.empty)))) (.empty)) (.empty)))))) (.node (.node (.node (.node (.node (.empty) (.node
  (.node (.empty) (.node (.empty) (.node (.node (.leaf 58985918797040) (.empty)) (.empty))))
  (.empty))) (.empty)) (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.empty)
  (.leaf 1755954871982232)) (.empty)) (.empty)))) (.empty)) (.node (.node (.node (.empty) (.node
  (.empty) (.node (.node (.leaf 3721958893438659) (.empty)) (.empty)))) (.empty)) (.empty))))
  (.node (.node (.empty) (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.leaf
  956333248104011) (.empty)) (.empty)))) (.empty)) (.empty))) (.node (.node (.node (.empty) (.node
  (.empty) (.node (.node (.node (.empty) (.leaf 3165184606674681)) (.empty)) (.empty)))) (.empty))
  (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.leaf 593075302834040) (.empty))
  (.empty)))) (.empty)) (.empty))))) (.node (.node (.empty) (.node (.node (.node (.empty) (.node
  (.empty) (.node (.node (.node (.empty) (.leaf 520235733094662)) (.empty)) (.empty)))) (.empty))
  (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.leaf 1096495627375585) (.empty))
  (.empty)))) (.empty)) (.empty)))) (.node (.node (.node (.node (.empty) (.node (.empty) (.node
  (.node (.node (.empty) (.leaf 386814265135368)) (.empty)) (.empty)))) (.empty)) (.node (.node
  (.node (.empty) (.node (.empty) (.node (.node (.leaf 217390728590208) (.empty)) (.empty))))
  (.empty)) (.empty))) (.node (.empty) (.node (.node (.node (.empty) (.node (.empty) (.node (.node
  (.leaf 119760857838083) (.empty)) (.empty)))) (.empty)) (.empty)))))))) (.node (.node (.node
  (.node (.node (.empty) (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.node
  (.empty) (.leaf 384679403735383)) (.empty)) (.empty)))) (.empty)) (.node (.node (.node (.empty)
  (.node (.empty) (.node (.node (.leaf 794797472145467) (.empty)) (.empty)))) (.empty))
  (.empty)))) (.node (.node (.empty) (.node (.node (.node (.empty) (.node (.empty) (.node (.node
  (.leaf 76243462698281) (.empty)) (.empty)))) (.empty)) (.empty))) (.node (.node (.node (.empty)
  (.node (.empty) (.node (.node (.node (.empty) (.leaf 864383750429788)) (.empty)) (.empty))))
  (.empty)) (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.leaf 346237304788690)
  (.empty)) (.empty)))) (.empty)) (.empty))))) (.node (.node (.node (.node (.empty) (.node (.node
  (.empty) (.node (.empty) (.node (.node (.leaf 51191829020666) (.empty)) (.empty)))) (.empty)))
  (.empty)) (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.empty) (.leaf
  3035722810373944)) (.empty)) (.empty)))) (.empty)) (.node (.node (.node (.empty) (.node (.empty)
  (.node (.node (.leaf 1326353604930555) (.empty)) (.empty)))) (.empty)) (.empty)))) (.node (.node
  (.empty) (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.leaf 545024724137707)
  (.empty)) (.empty)))) (.empty)) (.empty))) (.node (.empty) (.node (.node (.node (.empty) (.node
  (.empty) (.node (.node (.leaf 319655675071343) (.empty)) (.empty)))) (.empty)) (.empty))))))
  (.node (.node (.node (.empty) (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.node
  (.empty) (.leaf 2278188019088948)) (.empty)) (.empty)))) (.empty)) (.node (.node (.node (.empty)
  (.node (.empty) (.node (.node (.leaf 494270322132166) (.empty)) (.empty)))) (.empty))
  (.empty)))) (.node (.node (.empty) (.node (.node (.node (.empty) (.node (.empty) (.node (.node
  (.leaf 570028589563714) (.empty)) (.empty)))) (.empty)) (.empty))) (.node (.node (.node (.empty)
  (.node (.empty) (.node (.node (.node (.empty) (.leaf 1769175332067914)) (.empty)) (.empty))))
  (.empty)) (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.leaf 404154093488246)
  (.empty)) (.empty)))) (.empty)) (.empty))))) (.node (.node (.empty) (.node (.node (.node
  (.empty) (.node (.empty) (.node (.node (.node (.empty) (.leaf 1640200327079971)) (.empty))
  (.empty)))) (.empty)) (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.leaf
  1034873927279350) (.empty)) (.empty)))) (.empty)) (.empty)))) (.node (.node (.node (.node
  (.empty) (.node (.empty) (.node (.node (.node (.empty) (.leaf 166462755516518)) (.empty))
  (.empty)))) (.empty)) (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.leaf
  411504954360987) (.empty)) (.empty)))) (.empty)) (.empty))) (.node (.empty) (.node (.node (.node
  (.empty) (.node (.empty) (.node (.node (.leaf 178947947229259) (.empty)) (.empty)))) (.empty))
  (.empty))))))) (.node (.node (.node (.node (.empty) (.node (.node (.node (.empty) (.node
  (.empty) (.node (.node (.node (.empty) (.leaf 570961861664068)) (.empty)) (.empty)))) (.empty))
  (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.leaf 1192073405019358) (.empty))
  (.empty)))) (.empty)) (.empty)))) (.node (.node (.empty) (.node (.node (.node (.empty) (.node
  (.empty) (.node (.node (.leaf 185068071691524) (.empty)) (.empty)))) (.empty)) (.empty))) (.node
  (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.empty) (.leaf 2310955050959104))
  (.empty)) (.empty)))) (.empty)) (.node (.node (.node (.empty) (.node (.empty) (.node (.node
  (.leaf 386149706664628) (.empty)) (.empty)))) (.empty)) (.empty))))) (.node (.node (.empty)
  (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.empty) (.leaf
  10281263530864202)) (.empty)) (.empty)))) (.empty)) (.node (.node (.node (.empty) (.node
  (.empty) (.node (.node (.leaf 470322168406484) (.empty)) (.empty)))) (.empty)) (.empty))))
  (.node (.node (.empty) (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.leaf
  454813333211625) (.empty)) (.empty)))) (.empty)) (.empty))) (.node (.empty) (.node (.node (.node
  (.empty) (.node (.empty) (.node (.node (.leaf 502029643340540) (.empty)) (.empty)))) (.empty))
  (.empty)))))) (.node (.node (.node (.node (.empty) (.node (.node (.node (.empty) (.node (.empty)
  (.node (.node (.leaf 55455331352111) (.empty)) (.empty)))) (.empty)) (.empty))) (.node (.node
  (.node (.empty) (.node (.empty) (.node (.node (.node (.empty) (.leaf 881868194520135)) (.empty))
  (.empty)))) (.empty)) (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.leaf
  1366706873667353) (.empty)) (.empty)))) (.empty)) (.empty)))) (.node (.node (.empty) (.node
  (.node (.node (.empty) (.node (.empty) (.node (.node (.leaf 354614142695198) (.empty))
  (.empty)))) (.empty)) (.empty))) (.node (.node (.node (.empty) (.node (.empty) (.node (.node
  (.node (.empty) (.leaf 13340635153230660)) (.empty)) (.empty)))) (.empty)) (.node (.node (.node
  (.empty) (.node (.empty) (.node (.node (.leaf 457924668547830) (.empty)) (.empty)))) (.empty))
  (.empty))))) (.node (.node (.empty) (.node (.node (.node (.empty) (.node (.empty) (.node (.node
  (.node (.empty) (.leaf 532331122943950)) (.empty)) (.empty)))) (.empty)) (.node (.node (.node
  (.empty) (.node (.empty) (.node (.node (.leaf 781770934966981) (.empty)) (.empty)))) (.empty))
  (.empty)))) (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.empty)
  (.leaf 310486215391364)) (.empty)) (.empty)))) (.empty)) (.node (.node (.node (.empty) (.node
  (.empty) (.node (.node (.leaf 368268706315506) (.empty)) (.empty)))) (.empty)) (.empty))) (.node
  (.empty) (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.leaf 72644397141837)
  (.empty)) (.empty)))) (.empty)) (.empty))))))))) (.node (.node (.node (.node (.node (.node
  (.node (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.node (.leaf
  192718736500532) (.empty)) (.empty)))) (.empty))) (.empty)) (.node (.node (.node (.empty) (.node
  (.empty) (.node (.node (.node (.empty) (.leaf 233577732490040)) (.empty)) (.empty)))) (.empty))
  (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.leaf 244508389792154) (.empty))
  (.empty)))) (.empty)) (.empty)))) (.node (.node (.empty) (.node (.node (.node (.empty) (.node
  (.empty) (.node (.node (.leaf 133527365429793) (.empty)) (.empty)))) (.empty)) (.empty))) (.node
  (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.empty) (.leaf 823759475544760))
  (.empty)) (.empty)))) (.empty)) (.node (.node (.node (.empty) (.node (.empty) (.node (.node
  (.leaf 190476551421546) (.empty)) (.empty)))) (.empty)) (.empty))))) (.node (.node (.node (.node
  (.empty) (.node (.node (.empty) (.node (.empty) (.node (.node (.leaf 120198685830556) (.empty))
  (.empty)))) (.empty))) (.empty)) (.node (.node (.node (.empty) (.node (.empty) (.node (.node
  (.node (.empty) (.leaf 1442171353533420)) (.empty)) (.empty)))) (.empty)) (.node (.node (.node
  (.empty) (.node (.empty) (.node (.node (.leaf 5750850935383771) (.empty)) (.empty)))) (.empty))
  (.empty)))) (.node (.node (.empty) (.node (.node (.node (.empty) (.node (.empty) (.node (.node
  (.leaf 915322533861886) (.empty)) (.empty)))) (.empty)) (.empty))) (.node (.empty) (.node (.node
  (.node (.empty) (.node (.empty) (.node (.node (.leaf 220073257970210) (.empty)) (.empty))))
  (.empty)) (.empty)))))) (.node (.node (.node (.empty) (.node (.node (.node (.empty) (.node
  (.empty) (.node (.node (.node (.empty) (.leaf 8035460627470932)) (.empty)) (.empty)))) (.empty))
  (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.leaf 532750560612306) (.empty))
  (.empty)))) (.empty)) (.empty)))) (.node (.node (.empty) (.node (.node (.node (.empty) (.node
  (.empty) (.node (.node (.leaf 836880852864866) (.empty)) (.empty)))) (.empty)) (.empty))) (.node
  (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.empty) (.leaf 2594831338685793))
  (.empty)) (.empty)))) (.empty)) (.node (.node (.node (.empty) (.node (.empty) (.node (.node
  (.leaf 198125230199627) (.empty)) (.empty)))) (.empty)) (.empty))))) (.node (.node (.empty)
  (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.empty) (.leaf
  1144791760900198)) (.empty)) (.empty)))) (.empty)) (.node (.node (.node (.empty) (.node (.empty)
  (.node (.node (.leaf 2213411982825516) (.empty)) (.empty)))) (.empty)) (.empty)))) (.node (.node
  (.empty) (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.leaf 432569068229862)
  (.empty)) (.empty)))) (.empty)) (.empty))) (.node (.empty) (.node (.node (.node (.empty) (.node
  (.empty) (.node (.node (.leaf 871237773249157) (.empty)) (.empty)))) (.empty)) (.empty)))))))
  (.node (.node (.node (.node (.empty) (.node (.node (.node (.empty) (.node (.empty) (.node (.node
  (.node (.empty) (.leaf 406902262290207)) (.empty)) (.empty)))) (.empty)) (.node (.node (.node
  (.empty) (.node (.empty) (.node (.node (.leaf 745165987762061) (.empty)) (.empty)))) (.empty))
  (.empty)))) (.node (.node (.empty) (.node (.node (.node (.empty) (.node (.empty) (.node (.node
  (.leaf 194533076748667) (.empty)) (.empty)))) (.empty)) (.empty))) (.node (.node (.node (.empty)
  (.node (.empty) (.node (.node (.node (.empty) (.leaf 4107750465355616)) (.empty)) (.empty))))
  (.empty)) (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.leaf 150491254277648)
  (.empty)) (.empty)))) (.empty)) (.empty))))) (.node (.node (.node (.empty) (.node (.node (.node
  (.empty) (.node (.empty) (.node (.node (.leaf 182106278770769) (.empty)) (.empty)))) (.empty))
  (.empty))) (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.empty) (.leaf
  2622162061756903)) (.empty)) (.empty)))) (.empty)) (.node (.node (.node (.empty) (.node (.empty)
  (.node (.node (.leaf 862350554713026) (.empty)) (.empty)))) (.empty)) (.empty)))) (.node (.node
  (.empty) (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.leaf 2447112567737781)
  (.empty)) (.empty)))) (.empty)) (.empty))) (.node (.empty) (.node (.node (.node (.empty) (.node
  (.empty) (.node (.node (.leaf 507847950602748) (.empty)) (.empty)))) (.empty)) (.empty))))))
  (.node (.node (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.node
  (.leaf 96782633066450) (.empty)) (.empty)))) (.empty))) (.node (.node (.node (.empty) (.node
  (.empty) (.node (.node (.leaf 426507219185449) (.empty)) (.empty)))) (.empty)) (.empty))) (.node
  (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.empty) (.leaf 2930793868293288))
  (.empty)) (.empty)))) (.empty)) (.node (.node (.node (.empty) (.node (.empty) (.node (.node
  (.leaf 3187904165964573) (.empty)) (.empty)))) (.empty)) (.empty)))) (.node (.node (.empty)
  (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.leaf 292848487645801) (.empty))
  (.empty)))) (.empty)) (.empty))) (.node (.node (.node (.empty) (.node (.empty) (.node (.node
  (.node (.empty) (.leaf 11694541926967492)) (.empty)) (.empty)))) (.empty)) (.node (.node (.node
  (.empty) (.node (.empty) (.node (.node (.leaf 235864225746098) (.empty)) (.empty)))) (.empty))
  (.empty))))) (.node (.node (.empty) (.node (.node (.node (.empty) (.node (.empty) (.node (.node
  (.node (.empty) (.leaf 672792542085903)) (.empty)) (.empty)))) (.empty)) (.node (.node (.node
  (.empty) (.node (.empty) (.node (.node (.leaf 2764057321814653) (.empty)) (.empty)))) (.empty))
  (.empty)))) (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.empty)
  (.leaf 190534131139245)) (.empty)) (.empty)))) (.empty)) (.node (.node (.node (.empty) (.node
  (.empty) (.node (.node (.leaf 156134333247240) (.empty)) (.empty)))) (.empty)) (.empty))) (.node
  (.empty) (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.leaf 177610391800841)
  (.empty)) (.empty)))) (.empty)) (.empty)))))))) (.node (.node (.node (.node (.node (.empty)
  (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.empty) (.leaf
  237579540342617)) (.empty)) (.empty)))) (.empty)) (.node (.node (.node (.empty) (.node (.empty)
  (.node (.node (.leaf 3189096670071921) (.empty)) (.empty)))) (.empty)) (.empty)))) (.node (.node
  (.empty) (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.leaf 186213780506396)
  (.empty)) (.empty)))) (.empty)) (.empty))) (.node (.node (.node (.empty) (.node (.empty) (.node
  (.node (.node (.empty) (.leaf 2682164107246853)) (.empty)) (.empty)))) (.empty)) (.node (.node
  (.node (.empty) (.node (.empty) (.node (.node (.leaf 146440824273739) (.empty)) (.empty))))
  (.empty)) (.empty))))) (.node (.node (.node (.node (.empty) (.node (.node (.empty) (.node
  (.empty) (.node (.node (.leaf 393951055050018) (.empty)) (.empty)))) (.empty))) (.node (.node
  (.node (.empty) (.node (.empty) (.node (.node (.leaf 103084879737556) (.empty)) (.empty))))
  (.empty)) (.empty))) (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.empty)
  (.leaf 1920276190991902)) (.empty)) (.empty)))) (.empty)) (.node (.node (.node (.empty) (.node
  (.empty) (.node (.node (.leaf 2865587765403638) (.empty)) (.empty)))) (.empty)) (.empty))))
  (.node (.node (.empty) (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.leaf
  269847243336805) (.empty)) (.empty)))) (.empty)) (.empty))) (.node (.empty) (.node (.node (.node
  (.empty) (.node (.empty) (.node (.node (.leaf 254623454907775) (.empty)) (.empty)))) (.empty))
  (.empty)))))) (.node (.node (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.empty)
  (.node (.node (.leaf 172002199583749) (.empty)) (.empty)))) (.empty))) (.empty)) (.node (.node
  (.node (.empty) (.node (.empty) (.node (.node (.node (.empty) (.leaf 1506100186972111))
  (.empty)) (.empty)))) (.empty)) (.node (.node (.node (.empty) (.node (.empty) (.node (.node
  (.leaf 879862395212538) (.empty)) (.empty)))) (.empty)) (.empty)))) (.node (.node (.empty)
  (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.leaf 609015033722501) (.empty))
  (.empty)))) (.empty)) (.empty))) (.node (.node (.node (.empty) (.node (.empty) (.node (.node
  (.node (.empty) (.leaf 1888645943158320)) (.empty)) (.empty)))) (.empty)) (.node (.node (.node
  (.empty) (.node (.empty) (.node (.node (.leaf 2093231961262727) (.empty)) (.empty)))) (.empty))
  (.empty))))) (.node (.node (.empty) (.node (.node (.node (.empty) (.node (.empty) (.node (.node
  (.node (.empty) (.leaf 1235472366562920)) (.empty)) (.empty)))) (.empty)) (.node (.node (.node
  (.empty) (.node (.empty) (.node (.node (.leaf 685501145218664) (.empty)) (.empty)))) (.empty))
  (.empty)))) (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.empty)
  (.leaf 1274424715979017)) (.empty)) (.empty)))) (.empty)) (.node (.node (.node (.empty) (.node
  (.empty) (.node (.node (.leaf 160538550029618) (.empty)) (.empty)))) (.empty)) (.empty))) (.node
  (.empty) (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.leaf 188149609614237)
  (.empty)) (.empty)))) (.empty)) (.empty))))))) (.node (.node (.node (.node (.empty) (.node
  (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.empty) (.leaf 595260903052748))
  (.empty)) (.empty)))) (.empty)) (.node (.node (.node (.empty) (.node (.empty) (.node (.node
  (.leaf 2520760781041307) (.empty)) (.empty)))) (.empty)) (.empty)))) (.node (.node (.empty)
  (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.leaf 884728984514911) (.empty))
  (.empty)))) (.empty)) (.empty))) (.node (.node (.node (.empty) (.node (.empty) (.node (.node
  (.node (.empty) (.leaf 4320990827223247)) (.empty)) (.empty)))) (.empty)) (.node (.node (.node
  (.empty) (.node (.empty) (.node (.node (.leaf 397791124916802) (.empty)) (.empty)))) (.empty))
  (.empty))))) (.node (.node (.empty) (.node (.node (.node (.empty) (.node (.empty) (.node (.node
  (.node (.empty) (.leaf 1817234178585509)) (.empty)) (.empty)))) (.empty)) (.node (.node (.node
  (.empty) (.node (.empty) (.node (.node (.leaf 506627249031376) (.empty)) (.empty)))) (.empty))
  (.empty)))) (.node (.node (.empty) (.node (.node (.node (.empty) (.node (.empty) (.node (.node
  (.leaf 221237068685668) (.empty)) (.empty)))) (.empty)) (.empty))) (.node (.empty) (.node (.node
  (.node (.empty) (.node (.empty) (.node (.node (.leaf 698149783289043) (.empty)) (.empty))))
  (.empty)) (.empty)))))) (.node (.node (.node (.node (.empty) (.node (.node (.node (.empty)
  (.node (.empty) (.node (.node (.leaf 128825137924191) (.empty)) (.empty)))) (.empty)) (.empty)))
  (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.empty) (.leaf
  978230949270218)) (.empty)) (.empty)))) (.empty)) (.node (.node (.node (.empty) (.node (.empty)
  (.node (.node (.leaf 6232303375383428) (.empty)) (.empty)))) (.empty)) (.empty)))) (.node (.node
  (.empty) (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.leaf 246743508329996)
  (.empty)) (.empty)))) (.empty)) (.empty))) (.node (.node (.node (.empty) (.node (.empty) (.node
  (.node (.node (.empty) (.leaf 5143330361051588)) (.empty)) (.empty)))) (.empty)) (.node (.node
  (.node (.empty) (.node (.empty) (.node (.node (.leaf 769590569083556) (.empty)) (.empty))))
  (.empty)) (.empty))))) (.node (.node (.node (.empty) (.node (.node (.node (.empty) (.node
  (.empty) (.node (.node (.leaf 202178920016619) (.empty)) (.empty)))) (.empty)) (.empty))) (.node
  (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.empty) (.leaf 1356663418034813))
  (.empty)) (.empty)))) (.empty)) (.node (.node (.node (.empty) (.node (.empty) (.node (.node
  (.leaf 235516841418720) (.empty)) (.empty)))) (.empty)) (.empty)))) (.node (.node (.node (.node
  (.empty) (.node (.empty) (.node (.node (.node (.empty) (.leaf 550254537332725)) (.empty))
  (.empty)))) (.empty)) (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.leaf
  200156365591772) (.empty)) (.empty)))) (.empty)) (.empty))) (.node (.empty) (.node (.node (.node
  (.empty) (.node (.empty) (.node (.node (.leaf 128205587021832) (.empty)) (.empty)))) (.empty))
  (.empty)))))))))

end Papers.arxiv_2110_07264
