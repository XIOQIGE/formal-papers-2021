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
# Certificate tree quadrant 11 for Theorem 1.1
-/

@[expose] public section

namespace Papers.arxiv_2110_07264

/-- Certificate definition `vCertSub11_0`. -/
def vCertSub11_0 : NatTree :=
  .node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 5657381) (.leaf 75846))
  (.node (.leaf 373526) (.leaf 0))) (.node (.node (.leaf 233917) (.leaf 0)) (.node (.leaf 145957)
  (.leaf 0)))) (.node (.node (.node (.leaf 130583) (.leaf 375816)) (.node (.leaf 151319) (.leaf
  0))) (.node (.node (.leaf 373750) (.leaf 0)) (.node (.leaf 305064) (.leaf 0))))) (.node (.node
  (.node (.node (.leaf 115267) (.leaf 2499321)) (.node (.leaf 122112) (.leaf 0))) (.node (.node
  (.leaf 504714) (.leaf 0)) (.node (.leaf 362221) (.leaf 0)))) (.node (.node (.node (.leaf 798776)
  (.leaf 1423640)) (.node (.leaf 26114) (.leaf 0))) (.node (.node (.leaf 178467) (.leaf 0)) (.node
  (.leaf 498740) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf 199722) (.leaf 298070))
  (.node (.leaf 1236412) (.leaf 0))) (.node (.node (.leaf 1221709) (.leaf 0)) (.node (.leaf
  262416) (.leaf 0)))) (.node (.node (.node (.leaf 62960) (.leaf 2145496)) (.node (.leaf 74295)
  (.leaf 0))) (.node (.node (.leaf 321907) (.leaf 0)) (.node (.leaf 180184) (.leaf 0))))) (.node
  (.node (.node (.node (.leaf 154502) (.leaf 910094)) (.node (.leaf 116886) (.leaf 0))) (.node
  (.node (.leaf 50277) (.leaf 0)) (.node (.leaf 748422) (.leaf 0)))) (.node (.node (.node (.leaf
  435181) (.leaf 0)) (.node (.leaf 75132) (.leaf 0))) (.node (.node (.leaf 122682) (.leaf 0))
  (.node (.leaf 310065) (.leaf 0))))))) (.node (.node (.node (.node (.node (.node (.leaf 337645)
  (.leaf 47726)) (.node (.leaf 62659) (.leaf 0))) (.node (.node (.leaf 514054) (.leaf 0)) (.node
  (.leaf 98386) (.leaf 0)))) (.node (.node (.node (.leaf 58816) (.leaf 178294)) (.node (.leaf
  225568) (.leaf 0))) (.node (.node (.leaf 1179791) (.leaf 0)) (.node (.leaf 1618493) (.leaf
  0))))) (.node (.node (.node (.node (.leaf 240518) (.leaf 532378)) (.node (.leaf 575165) (.leaf
  0))) (.node (.node (.leaf 347172) (.leaf 0)) (.node (.leaf 161002) (.leaf 0)))) (.node (.node
  (.node (.leaf 46674) (.leaf 0)) (.node (.leaf 86782) (.leaf 0))) (.node (.node (.leaf 81102)
  (.leaf 0)) (.node (.leaf 132776) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf
  220826) (.leaf 273375)) (.node (.leaf 157240) (.leaf 0))) (.node (.node (.leaf 307862) (.leaf
  0)) (.node (.leaf 487427) (.leaf 0)))) (.node (.node (.node (.leaf 47855) (.leaf 1507409))
  (.node (.leaf 2201848) (.leaf 0))) (.node (.node (.leaf 114692) (.leaf 0)) (.node (.leaf 514950)
  (.leaf 0))))) (.node (.node (.node (.node (.leaf 225815) (.leaf 342564)) (.node (.leaf 144098)
  (.leaf 0))) (.node (.node (.leaf 1000737) (.leaf 0)) (.node (.leaf 338862) (.leaf 0)))) (.node
  (.node (.node (.leaf 87447) (.leaf 0)) (.node (.leaf 117760) (.leaf 0))) (.node (.node (.leaf
  261341) (.leaf 0)) (.node (.leaf 61265) (.leaf 0)))))))) (.node (.node (.node (.node (.node
  (.node (.node (.leaf 1496802) (.leaf 557112)) (.node (.leaf 62123) (.leaf 0))) (.node (.node
  (.leaf 223104) (.leaf 0)) (.node (.leaf 102861) (.leaf 0)))) (.node (.node (.node (.leaf
  1005097) (.leaf 242955)) (.node (.leaf 119319) (.leaf 0))) (.node (.node (.leaf 148950) (.leaf
  0)) (.node (.leaf 909717) (.leaf 0))))) (.node (.node (.node (.node (.leaf 122249) (.leaf
  599627)) (.node (.leaf 52476) (.leaf 0))) (.node (.node (.leaf 122801) (.leaf 0)) (.node (.leaf
  3188875) (.leaf 0)))) (.node (.node (.node (.leaf 38484) (.leaf 885053)) (.node (.leaf 94981)
  (.leaf 0))) (.node (.node (.leaf 544187) (.leaf 0)) (.node (.leaf 552707) (.leaf 0)))))) (.node
  (.node (.node (.node (.node (.leaf 1157753) (.leaf 156168)) (.node (.leaf 163100) (.leaf 0)))
  (.node (.node (.leaf 183713) (.leaf 0)) (.node (.leaf 357252) (.leaf 0)))) (.node (.node (.node
  (.leaf 111885) (.leaf 1128647)) (.node (.leaf 153657) (.leaf 0))) (.node (.node (.leaf 1004889)
  (.leaf 0)) (.node (.leaf 267202) (.leaf 0))))) (.node (.node (.node (.node (.leaf 107377) (.leaf
  1464900)) (.node (.leaf 102786) (.leaf 0))) (.node (.node (.leaf 80404) (.leaf 0)) (.node (.leaf
  364930) (.leaf 0)))) (.node (.node (.node (.leaf 151779) (.leaf 0)) (.node (.leaf 94066) (.leaf
  0))) (.node (.node (.leaf 73382) (.leaf 0)) (.node (.leaf 207083) (.leaf 0))))))) (.node (.node
  (.node (.node (.node (.node (.leaf 133608) (.leaf 1056779)) (.node (.leaf 517758) (.leaf 0)))
  (.node (.node (.leaf 505548) (.leaf 0)) (.node (.leaf 125526) (.leaf 0)))) (.node (.node (.node
  (.leaf 239951) (.leaf 120885)) (.node (.leaf 48870) (.leaf 0))) (.node (.node (.leaf 11880311)
  (.leaf 0)) (.node (.leaf 187964) (.leaf 0))))) (.node (.node (.node (.node (.leaf 161091) (.leaf
  286773)) (.node (.leaf 54096) (.leaf 0))) (.node (.node (.leaf 162264) (.leaf 0)) (.node (.leaf
  127804) (.leaf 0)))) (.node (.node (.node (.leaf 72172) (.leaf 0)) (.node (.leaf 831576) (.leaf
  0))) (.node (.node (.leaf 332079) (.leaf 0)) (.node (.leaf 201055) (.leaf 0)))))) (.node (.node
  (.node (.node (.node (.leaf 63801) (.leaf 88868)) (.node (.leaf 50123) (.leaf 0))) (.node (.node
  (.leaf 69706) (.leaf 0)) (.node (.leaf 336857) (.leaf 0)))) (.node (.node (.node (.leaf 221020)
  (.leaf 441665)) (.node (.leaf 172596) (.leaf 0))) (.node (.node (.leaf 10468934) (.leaf 0))
  (.node (.leaf 687206) (.leaf 0))))) (.node (.node (.node (.node (.leaf 312145) (.leaf 525739))
  (.node (.leaf 88537) (.leaf 0))) (.node (.node (.leaf 379250) (.leaf 0)) (.node (.leaf 181166)
  (.leaf 0)))) (.node (.node (.node (.leaf 90603) (.leaf 0)) (.node (.leaf 238498) (.leaf 0)))
  (.node (.node (.leaf 235061) (.leaf 0)) (.node (.leaf 256572) (.leaf 0))))))))) (.node (.node
  (.node (.node (.node (.node (.node (.node (.leaf 836392) (.leaf 44043)) (.node (.leaf 3230512)
  (.leaf 0))) (.node (.node (.leaf 98292) (.leaf 0)) (.node (.leaf 72105) (.leaf 0)))) (.node
  (.node (.node (.leaf 359619) (.leaf 273412)) (.node (.leaf 65871) (.leaf 0))) (.node (.node
  (.leaf 134501) (.leaf 0)) (.node (.leaf 91883) (.leaf 0))))) (.node (.node (.node (.node (.leaf
  105851) (.leaf 1860847)) (.node (.leaf 233072) (.leaf 0))) (.node (.node (.leaf 125769) (.leaf
  0)) (.node (.leaf 634515) (.leaf 0)))) (.node (.node (.node (.leaf 56179) (.leaf 3370677))
  (.node (.leaf 155535) (.leaf 0))) (.node (.node (.leaf 373594) (.leaf 0)) (.node (.leaf 244711)
  (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf 101516) (.leaf 81343)) (.node (.leaf
  1124914) (.leaf 0))) (.node (.node (.leaf 271908) (.leaf 0)) (.node (.leaf 527113) (.leaf 0))))
  (.node (.node (.node (.leaf 35697) (.leaf 1273997)) (.node (.leaf 38797) (.leaf 0))) (.node
  (.node (.leaf 536696) (.leaf 0)) (.node (.leaf 132651) (.leaf 0))))) (.node (.node (.node (.node
  (.leaf 216097) (.leaf 2073555)) (.node (.leaf 103651) (.leaf 0))) (.node (.node (.leaf 74269)
  (.leaf 0)) (.node (.leaf 297891) (.leaf 0)))) (.node (.node (.node (.leaf 169268) (.leaf 0))
  (.node (.leaf 83570) (.leaf 0))) (.node (.node (.leaf 133101) (.leaf 0)) (.node (.leaf 124174)
  (.leaf 0))))))) (.node (.node (.node (.node (.node (.node (.leaf 651637) (.leaf 219481)) (.node
  (.leaf 147198) (.leaf 0))) (.node (.node (.leaf 860489) (.leaf 0)) (.node (.leaf 241406) (.leaf
  0)))) (.node (.node (.node (.leaf 687361) (.leaf 156698)) (.node (.leaf 113404) (.leaf 0)))
  (.node (.node (.leaf 693701) (.leaf 0)) (.node (.leaf 625282) (.leaf 0))))) (.node (.node (.node
  (.node (.leaf 392670) (.leaf 639682)) (.node (.leaf 48406) (.leaf 0))) (.node (.node (.leaf
  65068) (.leaf 0)) (.node (.leaf 184208) (.leaf 0)))) (.node (.node (.node (.leaf 385062) (.leaf
  0)) (.node (.leaf 352138) (.leaf 0))) (.node (.node (.leaf 37505) (.leaf 0)) (.node (.leaf
  360099) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf 86149) (.leaf 96046)) (.node
  (.leaf 53678) (.leaf 0))) (.node (.node (.leaf 411631) (.leaf 0)) (.node (.leaf 5988499) (.leaf
  0)))) (.node (.node (.node (.leaf 160018) (.leaf 974998)) (.node (.leaf 182139) (.leaf 0)))
  (.node (.node (.leaf 317361) (.leaf 0)) (.node (.leaf 1133953) (.leaf 0))))) (.node (.node
  (.node (.node (.leaf 786512) (.leaf 1103137)) (.node (.leaf 74290) (.leaf 0))) (.node (.node
  (.leaf 306606) (.leaf 0)) (.node (.leaf 144589) (.leaf 0)))) (.node (.node (.node (.leaf 77977)
  (.leaf 0)) (.node (.leaf 99264) (.leaf 0))) (.node (.node (.leaf 184899) (.leaf 0)) (.node
  (.leaf 1425168) (.leaf 0)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 507588)
  (.leaf 94171)) (.node (.leaf 77102) (.leaf 0))) (.node (.node (.leaf 362927) (.leaf 0)) (.node
  (.leaf 115019) (.leaf 0)))) (.node (.node (.node (.leaf 355706) (.leaf 1602323)) (.node (.leaf
  96490) (.leaf 0))) (.node (.node (.leaf 1239983) (.leaf 0)) (.node (.leaf 295299) (.leaf 0)))))
  (.node (.node (.node (.node (.leaf 367323) (.leaf 512195)) (.node (.leaf 179937) (.leaf 0)))
  (.node (.node (.leaf 576585) (.leaf 0)) (.node (.leaf 96042) (.leaf 0)))) (.node (.node (.node
  (.leaf 41170) (.leaf 9991840)) (.node (.leaf 47320) (.leaf 0))) (.node (.node (.leaf 87806)
  (.leaf 0)) (.node (.leaf 330375) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf
  1201603) (.leaf 77858)) (.node (.leaf 174199) (.leaf 0))) (.node (.node (.leaf 826105) (.leaf
  0)) (.node (.leaf 267639) (.leaf 0)))) (.node (.node (.node (.leaf 204715) (.leaf 5718628))
  (.node (.leaf 340606) (.leaf 0))) (.node (.node (.leaf 192455) (.leaf 0)) (.node (.leaf 375285)
  (.leaf 0))))) (.node (.node (.node (.node (.leaf 67947) (.leaf 316618)) (.node (.leaf 48514)
  (.leaf 0))) (.node (.node (.leaf 7476364) (.leaf 0)) (.node (.leaf 149752) (.leaf 0)))) (.node
  (.node (.node (.leaf 58627) (.leaf 0)) (.node (.leaf 77605) (.leaf 0))) (.node (.node (.leaf
  74604) (.leaf 0)) (.node (.leaf 148865) (.leaf 0))))))) (.node (.node (.node (.node (.node
  (.node (.leaf 160009) (.leaf 436886)) (.node (.leaf 174422) (.leaf 0))) (.node (.node (.leaf
  203649) (.leaf 0)) (.node (.leaf 435491) (.leaf 0)))) (.node (.node (.node (.leaf 133582) (.leaf
  206848)) (.node (.leaf 427839) (.leaf 0))) (.node (.node (.leaf 545535) (.leaf 0)) (.node (.leaf
  216523) (.leaf 0))))) (.node (.node (.node (.node (.leaf 521813) (.leaf 147523)) (.node (.leaf
  69765) (.leaf 0))) (.node (.node (.leaf 73603) (.leaf 0)) (.node (.leaf 258034) (.leaf 0))))
  (.node (.node (.node (.leaf 93172) (.leaf 0)) (.node (.leaf 520802) (.leaf 0))) (.node (.node
  (.leaf 157580) (.leaf 0)) (.node (.leaf 347010) (.leaf 0)))))) (.node (.node (.node (.node
  (.node (.leaf 443151) (.leaf 603657)) (.node (.leaf 89398) (.leaf 0))) (.node (.node (.leaf
  170983) (.leaf 0)) (.node (.leaf 344065) (.leaf 0)))) (.node (.node (.node (.leaf 134387) (.leaf
  626469)) (.node (.leaf 63577) (.leaf 0))) (.node (.node (.leaf 440818) (.leaf 0)) (.node (.leaf
  6339542) (.leaf 0))))) (.node (.node (.node (.node (.leaf 140056) (.leaf 156151)) (.node (.leaf
  112683) (.leaf 0))) (.node (.node (.leaf 227177) (.leaf 0)) (.node (.leaf 59550) (.leaf 0))))
  (.node (.node (.node (.leaf 92913) (.leaf 0)) (.node (.leaf 880303) (.leaf 0))) (.node (.node
  (.leaf 110655) (.leaf 0)) (.node (.leaf 81524) (.leaf 0)))))))))

/-- Certificate definition `vCertSub11_1`. -/
def vCertSub11_1 : NatTree :=
  .node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 1060271) (.leaf 63868))
  (.node (.leaf 110837) (.leaf 0))) (.node (.node (.leaf 125618) (.leaf 0)) (.node (.leaf 80647)
  (.leaf 0)))) (.node (.node (.node (.leaf 195493) (.leaf 854615)) (.node (.leaf 209466) (.leaf
  0))) (.node (.node (.leaf 506174) (.leaf 0)) (.node (.leaf 50533) (.leaf 0))))) (.node (.node
  (.node (.node (.leaf 121473) (.leaf 690693)) (.node (.leaf 106146) (.leaf 0))) (.node (.node
  (.leaf 310193) (.leaf 0)) (.node (.leaf 271260) (.leaf 0)))) (.node (.node (.node (.leaf 46403)
  (.leaf 10380903)) (.node (.leaf 132977) (.leaf 0))) (.node (.node (.leaf 559914) (.leaf 0))
  (.node (.leaf 441973) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf 159046) (.leaf
  236168)) (.node (.leaf 2735613) (.leaf 0))) (.node (.node (.leaf 136194) (.leaf 0)) (.node
  (.leaf 115349) (.leaf 0)))) (.node (.node (.node (.leaf 95202) (.leaf 1212203)) (.node (.leaf
  151937) (.leaf 0))) (.node (.node (.leaf 1467583) (.leaf 0)) (.node (.leaf 303934) (.leaf 0)))))
  (.node (.node (.node (.node (.leaf 185046) (.leaf 193388)) (.node (.leaf 68940) (.leaf 0)))
  (.node (.node (.leaf 1304920) (.leaf 0)) (.node (.leaf 261165) (.leaf 0)))) (.node (.node (.node
  (.leaf 132295) (.leaf 0)) (.node (.leaf 94714) (.leaf 0))) (.node (.node (.leaf 97568) (.leaf
  0)) (.node (.leaf 198121) (.leaf 0))))))) (.node (.node (.node (.node (.node (.node (.leaf
  221417) (.leaf 93339)) (.node (.leaf 360699) (.leaf 0))) (.node (.node (.leaf 2419120) (.leaf
  0)) (.node (.leaf 458201) (.leaf 0)))) (.node (.node (.node (.leaf 194066) (.leaf 206685))
  (.node (.leaf 129487) (.leaf 0))) (.node (.node (.leaf 384022) (.leaf 0)) (.node (.leaf 416874)
  (.leaf 0))))) (.node (.node (.node (.node (.leaf 81985) (.leaf 418692)) (.node (.leaf 41164)
  (.leaf 0))) (.node (.node (.leaf 45597) (.leaf 0)) (.node (.leaf 5229725) (.leaf 0)))) (.node
  (.node (.node (.leaf 119933) (.leaf 0)) (.node (.leaf 96345) (.leaf 0))) (.node (.node (.leaf
  69535) (.leaf 0)) (.node (.leaf 95906) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf
  361711) (.leaf 198571)) (.node (.leaf 238223) (.leaf 0))) (.node (.node (.leaf 126664) (.leaf
  0)) (.node (.leaf 3267911) (.leaf 0)))) (.node (.node (.node (.leaf 139675) (.leaf 359394))
  (.node (.leaf 43514) (.leaf 0))) (.node (.node (.leaf 137699) (.leaf 0)) (.node (.leaf 438322)
  (.leaf 0))))) (.node (.node (.node (.node (.leaf 132291) (.leaf 1505672)) (.node (.leaf 64606)
  (.leaf 0))) (.node (.node (.leaf 209198) (.leaf 0)) (.node (.leaf 200454) (.leaf 0)))) (.node
  (.node (.node (.leaf 298939) (.leaf 0)) (.node (.leaf 152031) (.leaf 0))) (.node (.node (.leaf
  209976) (.leaf 0)) (.node (.leaf 79547) (.leaf 0)))))))) (.node (.node (.node (.node (.node
  (.node (.node (.leaf 830481) (.leaf 463320)) (.node (.leaf 55688) (.leaf 0))) (.node (.node
  (.leaf 218056) (.leaf 0)) (.node (.leaf 380544) (.leaf 0)))) (.node (.node (.node (.leaf 726264)
  (.leaf 91409)) (.node (.leaf 32488) (.leaf 0))) (.node (.node (.leaf 421571) (.leaf 0)) (.node
  (.leaf 115432) (.leaf 0))))) (.node (.node (.node (.node (.leaf 153756) (.leaf 1524082)) (.node
  (.leaf 62562) (.leaf 0))) (.node (.node (.leaf 120307) (.leaf 0)) (.node (.leaf 134759) (.leaf
  0)))) (.node (.node (.node (.leaf 527288) (.leaf 7153587)) (.node (.leaf 139721) (.leaf 0)))
  (.node (.node (.leaf 219433) (.leaf 0)) (.node (.leaf 607999) (.leaf 0)))))) (.node (.node
  (.node (.node (.node (.leaf 153252) (.leaf 768053)) (.node (.leaf 121254) (.leaf 0))) (.node
  (.node (.leaf 95992) (.leaf 0)) (.node (.leaf 374516) (.leaf 0)))) (.node (.node (.node (.leaf
  443127) (.leaf 1148766)) (.node (.leaf 305120) (.leaf 0))) (.node (.node (.leaf 425240) (.leaf
  0)) (.node (.leaf 177155) (.leaf 0))))) (.node (.node (.node (.node (.leaf 681882) (.leaf
  389088)) (.node (.leaf 55047) (.leaf 0))) (.node (.node (.leaf 136280) (.leaf 0)) (.node (.leaf
  104323) (.leaf 0)))) (.node (.node (.node (.leaf 51908) (.leaf 0)) (.node (.leaf 67492) (.leaf
  0))) (.node (.node (.leaf 109005) (.leaf 0)) (.node (.leaf 9014207) (.leaf 0))))))) (.node
  (.node (.node (.node (.node (.node (.leaf 353112) (.leaf 109113)) (.node (.leaf 178724) (.leaf
  0))) (.node (.node (.leaf 709889) (.leaf 0)) (.node (.leaf 168992) (.leaf 0)))) (.node (.node
  (.node (.leaf 111835) (.leaf 355664)) (.node (.leaf 56567) (.leaf 0))) (.node (.node (.leaf
  10675147) (.leaf 0)) (.node (.leaf 463016) (.leaf 0))))) (.node (.node (.node (.node (.leaf
  333585) (.leaf 213515)) (.node (.leaf 565351) (.leaf 0))) (.node (.node (.leaf 87179) (.leaf 0))
  (.node (.leaf 172764) (.leaf 0)))) (.node (.node (.node (.leaf 27292) (.leaf 0)) (.node (.leaf
  131753) (.leaf 0))) (.node (.node (.leaf 42495) (.leaf 0)) (.node (.leaf 131176) (.leaf 0))))))
  (.node (.node (.node (.node (.node (.leaf 283261) (.leaf 130313)) (.node (.leaf 223808) (.leaf
  0))) (.node (.node (.leaf 767238) (.leaf 0)) (.node (.leaf 340102) (.leaf 0)))) (.node (.node
  (.node (.leaf 79132) (.leaf 1104774)) (.node (.leaf 621844) (.leaf 0))) (.node (.node (.leaf
  212328) (.leaf 0)) (.node (.leaf 359122) (.leaf 0))))) (.node (.node (.node (.node (.leaf
  253233) (.leaf 471731)) (.node (.leaf 435266) (.leaf 0))) (.node (.node (.leaf 678669) (.leaf
  0)) (.node (.leaf 229751) (.leaf 0)))) (.node (.node (.node (.leaf 65692) (.leaf 0)) (.node
  (.leaf 110249) (.leaf 0))) (.node (.node (.leaf 169558) (.leaf 0)) (.node (.leaf 67928) (.leaf
  0))))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 473421) (.leaf
  360145)) (.node (.leaf 95520) (.leaf 0))) (.node (.node (.leaf 127591) (.leaf 0)) (.node (.leaf
  1024369) (.leaf 0)))) (.node (.node (.node (.leaf 347640) (.leaf 118687)) (.node (.leaf 62558)
  (.leaf 0))) (.node (.node (.leaf 183671) (.leaf 0)) (.node (.leaf 112736) (.leaf 0))))) (.node
  (.node (.node (.node (.leaf 178478) (.leaf 1315732)) (.node (.leaf 47226) (.leaf 0))) (.node
  (.node (.leaf 62449) (.leaf 0)) (.node (.leaf 109991) (.leaf 0)))) (.node (.node (.node (.leaf
  49714) (.leaf 619545)) (.node (.leaf 291769) (.leaf 0))) (.node (.node (.leaf 1316751) (.leaf
  0)) (.node (.leaf 642688) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf 92428) (.leaf
  186995)) (.node (.leaf 181184) (.leaf 0))) (.node (.node (.leaf 301912) (.leaf 0)) (.node (.leaf
  397432) (.leaf 0)))) (.node (.node (.node (.leaf 121279) (.leaf 385139)) (.node (.leaf 1673208)
  (.leaf 0))) (.node (.node (.leaf 623705) (.leaf 0)) (.node (.leaf 108284) (.leaf 0))))) (.node
  (.node (.node (.node (.leaf 421998) (.leaf 498534)) (.node (.leaf 84369) (.leaf 0))) (.node
  (.node (.leaf 58931) (.leaf 0)) (.node (.leaf 361494) (.leaf 0)))) (.node (.node (.node (.leaf
  43678) (.leaf 0)) (.node (.leaf 194658) (.leaf 0))) (.node (.node (.leaf 254396) (.leaf 0))
  (.node (.leaf 527453) (.leaf 0))))))) (.node (.node (.node (.node (.node (.node (.leaf 290590)
  (.leaf 341778)) (.node (.leaf 193104) (.leaf 0))) (.node (.node (.leaf 4058082) (.leaf 0))
  (.node (.leaf 211585) (.leaf 0)))) (.node (.node (.node (.leaf 117626) (.leaf 2589083)) (.node
  (.leaf 21968) (.leaf 0))) (.node (.node (.leaf 1005260) (.leaf 0)) (.node (.leaf 191109) (.leaf
  0))))) (.node (.node (.node (.node (.leaf 203958) (.leaf 890445)) (.node (.leaf 87080) (.leaf
  0))) (.node (.node (.leaf 74803) (.leaf 0)) (.node (.leaf 621978) (.leaf 0)))) (.node (.node
  (.node (.leaf 70715) (.leaf 0)) (.node (.leaf 219566) (.leaf 0))) (.node (.node (.leaf 231736)
  (.leaf 0)) (.node (.leaf 243128) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf 91695)
  (.leaf 728427)) (.node (.leaf 128735) (.leaf 0))) (.node (.node (.leaf 457721) (.leaf 0)) (.node
  (.leaf 2538791) (.leaf 0)))) (.node (.node (.node (.leaf 967056) (.leaf 429216)) (.node (.leaf
  96354) (.leaf 0))) (.node (.node (.leaf 183948) (.leaf 0)) (.node (.leaf 235796) (.leaf 0)))))
  (.node (.node (.node (.node (.leaf 152657) (.leaf 3362721)) (.node (.leaf 60161) (.leaf 0)))
  (.node (.node (.leaf 452246) (.leaf 0)) (.node (.leaf 178161) (.leaf 0)))) (.node (.node (.node
  (.leaf 324929) (.leaf 0)) (.node (.leaf 172399) (.leaf 0))) (.node (.node (.leaf 491409) (.leaf
  0)) (.node (.leaf 48246) (.leaf 0)))))))) (.node (.node (.node (.node (.node (.node (.node
  (.leaf 248204) (.leaf 94043)) (.node (.leaf 1778803) (.leaf 0))) (.node (.node (.leaf 233134)
  (.leaf 0)) (.node (.leaf 100943) (.leaf 0)))) (.node (.node (.node (.leaf 81850) (.leaf 126034))
  (.node (.leaf 69825) (.leaf 0))) (.node (.node (.leaf 1138752) (.leaf 0)) (.node (.leaf 731210)
  (.leaf 0))))) (.node (.node (.node (.node (.leaf 77222) (.leaf 590297)) (.node (.leaf 54916)
  (.leaf 0))) (.node (.node (.leaf 546203) (.leaf 0)) (.node (.leaf 105161) (.leaf 0)))) (.node
  (.node (.node (.leaf 93668) (.leaf 0)) (.node (.leaf 193813) (.leaf 0))) (.node (.node (.leaf
  651436) (.leaf 0)) (.node (.leaf 115892) (.leaf 0)))))) (.node (.node (.node (.node (.node
  (.leaf 235576) (.leaf 161094)) (.node (.leaf 138452) (.leaf 0))) (.node (.node (.leaf 178381)
  (.leaf 0)) (.node (.leaf 409160) (.leaf 0)))) (.node (.node (.node (.leaf 201800) (.leaf
  1451803)) (.node (.leaf 176685) (.leaf 0))) (.node (.node (.leaf 289797) (.leaf 0)) (.node
  (.leaf 863073) (.leaf 0))))) (.node (.node (.node (.node (.leaf 72661) (.leaf 1349771)) (.node
  (.leaf 67873) (.leaf 0))) (.node (.node (.leaf 360356) (.leaf 0)) (.node (.leaf 102065) (.leaf
  0)))) (.node (.node (.node (.leaf 188141) (.leaf 0)) (.node (.leaf 141489) (.leaf 0))) (.node
  (.node (.leaf 255968) (.leaf 0)) (.node (.leaf 84018) (.leaf 0))))))) (.node (.node (.node
  (.node (.node (.node (.leaf 8134229) (.leaf 47338)) (.node (.leaf 165228) (.leaf 0))) (.node
  (.node (.leaf 133377) (.leaf 0)) (.node (.leaf 96556) (.leaf 0)))) (.node (.node (.node (.leaf
  59090) (.leaf 504206)) (.node (.leaf 133652) (.leaf 0))) (.node (.node (.leaf 948547) (.leaf 0))
  (.node (.leaf 10353181) (.leaf 0))))) (.node (.node (.node (.node (.leaf 995876) (.leaf 272802))
  (.node (.leaf 155266) (.leaf 0))) (.node (.node (.leaf 276259) (.leaf 0)) (.node (.leaf 359780)
  (.leaf 0)))) (.node (.node (.node (.leaf 102213) (.leaf 0)) (.node (.leaf 111321) (.leaf 0)))
  (.node (.node (.leaf 121150) (.leaf 0)) (.node (.leaf 203980) (.leaf 0)))))) (.node (.node
  (.node (.node (.node (.leaf 589106) (.leaf 422708)) (.node (.leaf 70690) (.leaf 0))) (.node
  (.node (.leaf 1866582) (.leaf 0)) (.node (.leaf 1019078) (.leaf 0)))) (.node (.node (.node
  (.leaf 54646) (.leaf 1633072)) (.node (.leaf 56069) (.leaf 0))) (.node (.node (.leaf 180643)
  (.leaf 0)) (.node (.leaf 5547312) (.leaf 0))))) (.node (.node (.node (.node (.leaf 654429)
  (.leaf 414723)) (.node (.leaf 475989) (.leaf 0))) (.node (.node (.leaf 319430) (.leaf 0)) (.node
  (.leaf 460999) (.leaf 0)))) (.node (.node (.node (.leaf 73843) (.leaf 0)) (.node (.leaf 88807)
  (.leaf 0))) (.node (.node (.leaf 80322) (.leaf 0)) (.node (.leaf 150518) (.leaf 0)))))))))

/-- Certificate definition `vCertSub11_2`. -/
def vCertSub11_2 : NatTree :=
  .node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 1197332) (.leaf 118974))
  (.node (.leaf 107885) (.leaf 0))) (.node (.node (.leaf 58670) (.leaf 0)) (.node (.leaf 678435)
  (.leaf 0)))) (.node (.node (.node (.leaf 147244) (.leaf 683045)) (.node (.leaf 138122) (.leaf
  0))) (.node (.node (.leaf 140686) (.leaf 0)) (.node (.leaf 130979) (.leaf 0))))) (.node (.node
  (.node (.node (.leaf 151994) (.leaf 187425)) (.node (.leaf 265664) (.leaf 0))) (.node (.node
  (.leaf 145817) (.leaf 0)) (.node (.leaf 222117) (.leaf 0)))) (.node (.node (.node (.leaf 117533)
  (.leaf 983898)) (.node (.leaf 281825) (.leaf 0))) (.node (.node (.leaf 383124) (.leaf 0)) (.node
  (.leaf 1068825) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf 279942) (.leaf 123683))
  (.node (.leaf 734452) (.leaf 0))) (.node (.node (.leaf 166793) (.leaf 0)) (.node (.leaf 166661)
  (.leaf 0)))) (.node (.node (.node (.leaf 123288) (.leaf 2379966)) (.node (.leaf 228199) (.leaf
  0))) (.node (.node (.leaf 640759) (.leaf 0)) (.node (.leaf 136424) (.leaf 0))))) (.node (.node
  (.node (.node (.leaf 131575) (.leaf 218287)) (.node (.leaf 50110) (.leaf 0))) (.node (.node
  (.leaf 69806) (.leaf 0)) (.node (.leaf 686757) (.leaf 0)))) (.node (.node (.node (.leaf 38596)
  (.leaf 0)) (.node (.leaf 298780) (.leaf 0))) (.node (.node (.leaf 152569) (.leaf 0)) (.node
  (.leaf 246788) (.leaf 0))))))) (.node (.node (.node (.node (.node (.node (.leaf 254561) (.leaf
  41234)) (.node (.leaf 76195) (.leaf 0))) (.node (.node (.leaf 40393732) (.leaf 0)) (.node (.leaf
  73210) (.leaf 0)))) (.node (.node (.node (.leaf 107778) (.leaf 7084561)) (.node (.leaf 38859)
  (.leaf 0))) (.node (.node (.leaf 534348) (.leaf 0)) (.node (.leaf 594293) (.leaf 0))))) (.node
  (.node (.node (.node (.leaf 194165) (.leaf 476427)) (.node (.leaf 293439) (.leaf 0))) (.node
  (.node (.leaf 579998) (.leaf 0)) (.node (.leaf 800000) (.leaf 0)))) (.node (.node (.node (.leaf
  117347) (.leaf 0)) (.node (.leaf 118963) (.leaf 0))) (.node (.node (.leaf 277757) (.leaf 0))
  (.node (.leaf 143910) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf 368790) (.leaf
  212947)) (.node (.leaf 317198) (.leaf 0))) (.node (.node (.leaf 1248224) (.leaf 0)) (.node
  (.leaf 494149) (.leaf 0)))) (.node (.node (.node (.leaf 87633) (.leaf 4227770)) (.node (.leaf
  63816) (.leaf 0))) (.node (.node (.leaf 77748) (.leaf 0)) (.node (.leaf 660061) (.leaf 0)))))
  (.node (.node (.node (.node (.leaf 54418) (.leaf 5879798)) (.node (.leaf 77555) (.leaf 0)))
  (.node (.node (.leaf 1042297) (.leaf 0)) (.node (.leaf 472224) (.leaf 0)))) (.node (.node (.node
  (.leaf 140405) (.leaf 0)) (.node (.leaf 49858) (.leaf 0))) (.node (.node (.leaf 195878) (.leaf
  0)) (.node (.leaf 237113) (.leaf 0)))))))) (.node (.node (.node (.node (.node (.node (.node
  (.leaf 409277) (.leaf 123627)) (.node (.leaf 946431) (.leaf 0))) (.node (.node (.leaf 188603)
  (.leaf 0)) (.node (.leaf 172752) (.leaf 0)))) (.node (.node (.node (.leaf 361628) (.leaf
  140437)) (.node (.leaf 46286) (.leaf 0))) (.node (.node (.leaf 141314) (.leaf 0)) (.node (.leaf
  68845) (.leaf 0))))) (.node (.node (.node (.node (.leaf 72819) (.leaf 1520336)) (.node (.leaf
  37951) (.leaf 0))) (.node (.node (.leaf 203188) (.leaf 0)) (.node (.leaf 628398) (.leaf 0))))
  (.node (.node (.node (.leaf 96683) (.leaf 5610661)) (.node (.leaf 238569) (.leaf 0))) (.node
  (.node (.leaf 173597) (.leaf 0)) (.node (.leaf 343417) (.leaf 0)))))) (.node (.node (.node
  (.node (.node (.leaf 191861) (.leaf 434946)) (.node (.leaf 384700) (.leaf 0))) (.node (.node
  (.leaf 108958) (.leaf 0)) (.node (.leaf 620212) (.leaf 0)))) (.node (.node (.node (.leaf 39372)
  (.leaf 468491)) (.node (.leaf 156745) (.leaf 0))) (.node (.node (.leaf 673449) (.leaf 0)) (.node
  (.leaf 96528) (.leaf 0))))) (.node (.node (.node (.node (.leaf 144235) (.leaf 843637)) (.node
  (.leaf 157274) (.leaf 0))) (.node (.node (.leaf 302386) (.leaf 0)) (.node (.leaf 63620) (.leaf
  0)))) (.node (.node (.node (.leaf 90608) (.leaf 0)) (.node (.leaf 92583) (.leaf 0))) (.node
  (.node (.leaf 455283) (.leaf 0)) (.node (.leaf 432802) (.leaf 0))))))) (.node (.node (.node
  (.node (.node (.node (.leaf 388980) (.leaf 430511)) (.node (.leaf 355200) (.leaf 0))) (.node
  (.node (.leaf 190316) (.leaf 0)) (.node (.leaf 126146) (.leaf 0)))) (.node (.node (.node (.leaf
  107623) (.leaf 196638)) (.node (.leaf 73808) (.leaf 0))) (.node (.node (.leaf 3277743) (.leaf
  0)) (.node (.leaf 3701002) (.leaf 0))))) (.node (.node (.node (.node (.leaf 853338) (.leaf
  468481)) (.node (.leaf 24490) (.leaf 0))) (.node (.node (.leaf 148449) (.leaf 0)) (.node (.leaf
  159281) (.leaf 0)))) (.node (.node (.node (.leaf 50632) (.leaf 0)) (.node (.leaf 476858) (.leaf
  0))) (.node (.node (.leaf 35861) (.leaf 0)) (.node (.leaf 424334) (.leaf 0)))))) (.node (.node
  (.node (.node (.node (.leaf 481516) (.leaf 91782)) (.node (.leaf 72439) (.leaf 0))) (.node
  (.node (.leaf 146047) (.leaf 0)) (.node (.leaf 392792) (.leaf 0)))) (.node (.node (.node (.leaf
  199081) (.leaf 844449)) (.node (.leaf 429255) (.leaf 0))) (.node (.node (.leaf 277171) (.leaf
  0)) (.node (.leaf 5507820) (.leaf 0))))) (.node (.node (.node (.node (.leaf 2170212) (.leaf
  218619)) (.node (.leaf 98747) (.leaf 0))) (.node (.node (.leaf 328340) (.leaf 0)) (.node (.leaf
  113401) (.leaf 0)))) (.node (.node (.node (.leaf 67517) (.leaf 0)) (.node (.leaf 62980) (.leaf
  0))) (.node (.node (.leaf 217124) (.leaf 0)) (.node (.leaf 389316) (.leaf 0))))))))) (.node
  (.node (.node (.node (.node (.node (.node (.node (.leaf 704592) (.leaf 606954)) (.node (.leaf
  476473) (.leaf 0))) (.node (.node (.leaf 101748) (.leaf 0)) (.node (.leaf 499809) (.leaf 0))))
  (.node (.node (.node (.leaf 425304) (.leaf 243267)) (.node (.leaf 88632) (.leaf 0))) (.node
  (.node (.leaf 206211) (.leaf 0)) (.node (.leaf 397473) (.leaf 0))))) (.node (.node (.node (.node
  (.leaf 72009) (.leaf 26973656)) (.node (.leaf 34564) (.leaf 0))) (.node (.node (.leaf 54977)
  (.leaf 0)) (.node (.leaf 136093) (.leaf 0)))) (.node (.node (.node (.leaf 1674685) (.leaf
  1523543)) (.node (.leaf 49477) (.leaf 0))) (.node (.node (.leaf 515233) (.leaf 0)) (.node (.leaf
  306376) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf 189348) (.leaf 725231)) (.node
  (.leaf 195278) (.leaf 0))) (.node (.node (.leaf 284220) (.leaf 0)) (.node (.leaf 788964) (.leaf
  0)))) (.node (.node (.node (.leaf 352062) (.leaf 791383)) (.node (.leaf 58944) (.leaf 0)))
  (.node (.node (.leaf 763673) (.leaf 0)) (.node (.leaf 73999) (.leaf 0))))) (.node (.node (.node
  (.node (.leaf 475628) (.leaf 1013894)) (.node (.leaf 34931) (.leaf 0))) (.node (.node (.leaf
  210796) (.leaf 0)) (.node (.leaf 265288) (.leaf 0)))) (.node (.node (.node (.leaf 603862) (.leaf
  0)) (.node (.leaf 102915) (.leaf 0))) (.node (.node (.leaf 309847) (.leaf 0)) (.node (.leaf
  547949) (.leaf 0))))))) (.node (.node (.node (.node (.node (.node (.leaf 422616) (.leaf 99717))
  (.node (.leaf 120448) (.leaf 0))) (.node (.node (.leaf 293513) (.leaf 0)) (.node (.leaf 571459)
  (.leaf 0)))) (.node (.node (.node (.leaf 97623) (.leaf 369844)) (.node (.leaf 245114) (.leaf
  0))) (.node (.node (.leaf 2268758) (.leaf 0)) (.node (.leaf 417537) (.leaf 0))))) (.node (.node
  (.node (.node (.leaf 152383) (.leaf 265917)) (.node (.leaf 391557) (.leaf 0))) (.node (.node
  (.leaf 115509) (.leaf 0)) (.node (.leaf 174697) (.leaf 0)))) (.node (.node (.node (.leaf 142567)
  (.leaf 0)) (.node (.leaf 234644) (.leaf 0))) (.node (.node (.leaf 98494) (.leaf 0)) (.node
  (.leaf 102612) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf 116971) (.leaf 111565))
  (.node (.leaf 80411) (.leaf 0))) (.node (.node (.leaf 197616) (.leaf 0)) (.node (.leaf 1610540)
  (.leaf 0)))) (.node (.node (.node (.leaf 422861) (.leaf 791181)) (.node (.leaf 289105) (.leaf
  0))) (.node (.node (.leaf 142521) (.leaf 0)) (.node (.leaf 480554) (.leaf 0))))) (.node (.node
  (.node (.node (.leaf 48883) (.leaf 281921)) (.node (.leaf 234816) (.leaf 0))) (.node (.node
  (.leaf 376255) (.leaf 0)) (.node (.leaf 224113) (.leaf 0)))) (.node (.node (.node (.leaf 101046)
  (.leaf 0)) (.node (.leaf 73703) (.leaf 0))) (.node (.node (.leaf 474886) (.leaf 0)) (.node
  (.leaf 67875) (.leaf 0)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 856543)
  (.leaf 157647)) (.node (.leaf 356309) (.leaf 0))) (.node (.node (.leaf 378019) (.leaf 0)) (.node
  (.leaf 72974) (.leaf 0)))) (.node (.node (.node (.leaf 436505) (.leaf 295817)) (.node (.leaf
  172094) (.leaf 0))) (.node (.node (.leaf 580699) (.leaf 0)) (.node (.leaf 228266) (.leaf 0)))))
  (.node (.node (.node (.node (.leaf 173956) (.leaf 494060)) (.node (.leaf 88603) (.leaf 0)))
  (.node (.node (.leaf 151090) (.leaf 0)) (.node (.leaf 1605826) (.leaf 0)))) (.node (.node (.node
  (.leaf 66837) (.leaf 7035755)) (.node (.leaf 71888) (.leaf 0))) (.node (.node (.leaf 51313)
  (.leaf 0)) (.node (.leaf 107927) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf
  2142788) (.leaf 88795)) (.node (.leaf 237883) (.leaf 0))) (.node (.node (.leaf 461295) (.leaf
  0)) (.node (.leaf 910157) (.leaf 0)))) (.node (.node (.node (.leaf 68149) (.leaf 424107)) (.node
  (.leaf 165894) (.leaf 0))) (.node (.node (.leaf 105964) (.leaf 0)) (.node (.leaf 589086) (.leaf
  0))))) (.node (.node (.node (.node (.leaf 56850) (.leaf 526547)) (.node (.leaf 65143) (.leaf
  0))) (.node (.node (.leaf 725137) (.leaf 0)) (.node (.leaf 609977) (.leaf 0)))) (.node (.node
  (.node (.leaf 119633) (.leaf 0)) (.node (.leaf 212797) (.leaf 0))) (.node (.node (.leaf 44358)
  (.leaf 0)) (.node (.leaf 346603) (.leaf 0))))))) (.node (.node (.node (.node (.node (.node
  (.leaf 342982) (.leaf 101804)) (.node (.leaf 196215) (.leaf 0))) (.node (.node (.leaf 145309)
  (.leaf 0)) (.node (.leaf 134859) (.leaf 0)))) (.node (.node (.node (.leaf 106729) (.leaf
  403119)) (.node (.leaf 298846) (.leaf 0))) (.node (.node (.leaf 7797897) (.leaf 0)) (.node
  (.leaf 286810) (.leaf 0))))) (.node (.node (.node (.node (.leaf 713377) (.leaf 185440)) (.node
  (.leaf 41226) (.leaf 0))) (.node (.node (.leaf 428234) (.leaf 0)) (.node (.leaf 333686) (.leaf
  0)))) (.node (.node (.node (.leaf 39425) (.leaf 0)) (.node (.leaf 121393) (.leaf 0))) (.node
  (.node (.leaf 77870) (.leaf 0)) (.node (.leaf 186758) (.leaf 0)))))) (.node (.node (.node (.node
  (.node (.leaf 224671) (.leaf 145767)) (.node (.leaf 67972) (.leaf 0))) (.node (.node (.leaf
  762141) (.leaf 0)) (.node (.leaf 668708) (.leaf 0)))) (.node (.node (.node (.leaf 94628) (.leaf
  780203)) (.node (.leaf 83243) (.leaf 0))) (.node (.node (.leaf 3317964) (.leaf 0)) (.node (.leaf
  1797584) (.leaf 0))))) (.node (.node (.node (.node (.leaf 557398) (.leaf 298303)) (.node (.leaf
  422200) (.leaf 0))) (.node (.node (.leaf 694247) (.leaf 0)) (.node (.leaf 49903) (.leaf 0))))
  (.node (.node (.node (.leaf 131485) (.leaf 0)) (.node (.leaf 39304) (.leaf 0))) (.node (.node
  (.leaf 101500) (.leaf 0)) (.node (.leaf 136808) (.leaf 0)))))))))

/-- Certificate definition `vCertSub11_3`. -/
def vCertSub11_3 : NatTree :=
  .node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 4725349) (.leaf 57900))
  (.node (.leaf 198212) (.leaf 0))) (.node (.node (.leaf 151445) (.leaf 0)) (.node (.leaf 66113)
  (.leaf 0)))) (.node (.node (.node (.leaf 221941) (.leaf 509042)) (.node (.leaf 128621) (.leaf
  0))) (.node (.node (.leaf 98069) (.leaf 0)) (.node (.leaf 505075) (.leaf 0))))) (.node (.node
  (.node (.node (.leaf 333818) (.leaf 335773)) (.node (.leaf 149034) (.leaf 0))) (.node (.node
  (.leaf 444479) (.leaf 0)) (.node (.leaf 1158079) (.leaf 0)))) (.node (.node (.node (.leaf 59173)
  (.leaf 2315139)) (.node (.leaf 48103) (.leaf 0))) (.node (.node (.leaf 229770) (.leaf 0)) (.node
  (.leaf 259841) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf 2820816) (.leaf 135418))
  (.node (.leaf 471045) (.leaf 0))) (.node (.node (.leaf 179957) (.leaf 0)) (.node (.leaf 226078)
  (.leaf 0)))) (.node (.node (.node (.leaf 42964) (.leaf 1220915)) (.node (.leaf 54211) (.leaf
  0))) (.node (.node (.leaf 258398) (.leaf 0)) (.node (.leaf 1515610) (.leaf 0))))) (.node (.node
  (.node (.node (.leaf 123429) (.leaf 574283)) (.node (.leaf 99256) (.leaf 0))) (.node (.node
  (.leaf 320090) (.leaf 0)) (.node (.leaf 631115) (.leaf 0)))) (.node (.node (.node (.leaf 390976)
  (.leaf 0)) (.node (.leaf 142309) (.leaf 0))) (.node (.node (.leaf 159643) (.leaf 0)) (.node
  (.leaf 201692) (.leaf 0))))))) (.node (.node (.node (.node (.node (.node (.leaf 260807) (.leaf
  320792)) (.node (.leaf 649806) (.leaf 0))) (.node (.node (.leaf 492150) (.leaf 0)) (.node (.leaf
  302563) (.leaf 0)))) (.node (.node (.node (.leaf 160072) (.leaf 184269)) (.node (.leaf 39467)
  (.leaf 0))) (.node (.node (.leaf 423480) (.leaf 0)) (.node (.leaf 262059) (.leaf 0))))) (.node
  (.node (.node (.node (.leaf 123232) (.leaf 802588)) (.node (.leaf 39255) (.leaf 0))) (.node
  (.node (.leaf 60193) (.leaf 0)) (.node (.leaf 330546) (.leaf 0)))) (.node (.node (.node (.leaf
  211596) (.leaf 0)) (.node (.leaf 195448) (.leaf 0))) (.node (.node (.leaf 385250) (.leaf 0))
  (.node (.leaf 73020) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf 153903) (.leaf
  127378)) (.node (.leaf 105326) (.leaf 0))) (.node (.node (.leaf 226507) (.leaf 0)) (.node (.leaf
  1342228) (.leaf 0)))) (.node (.node (.node (.leaf 185365) (.leaf 456820)) (.node (.leaf 61836)
  (.leaf 0))) (.node (.node (.leaf 1645921) (.leaf 0)) (.node (.leaf 202658) (.leaf 0))))) (.node
  (.node (.node (.node (.leaf 42851) (.leaf 3737135)) (.node (.leaf 109802) (.leaf 0))) (.node
  (.node (.leaf 304644) (.leaf 0)) (.node (.leaf 243665) (.leaf 0)))) (.node (.node (.node (.leaf
  240594) (.leaf 0)) (.node (.leaf 146442) (.leaf 0))) (.node (.node (.leaf 435654) (.leaf 0))
  (.node (.leaf 356243) (.leaf 0)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf
  540498) (.leaf 60152)) (.node (.leaf 207201) (.leaf 0))) (.node (.node (.leaf 99534) (.leaf 0))
  (.node (.leaf 392762) (.leaf 0)))) (.node (.node (.node (.leaf 349507) (.leaf 169113)) (.node
  (.leaf 377850) (.leaf 0))) (.node (.node (.leaf 2421745) (.leaf 0)) (.node (.leaf 178132) (.leaf
  0))))) (.node (.node (.node (.node (.leaf 335651) (.leaf 322137)) (.node (.leaf 183907) (.leaf
  0))) (.node (.node (.leaf 75528) (.leaf 0)) (.node (.leaf 361244) (.leaf 0)))) (.node (.node
  (.node (.leaf 83516) (.leaf 4602494)) (.node (.leaf 598549) (.leaf 0))) (.node (.node (.leaf
  137427) (.leaf 0)) (.node (.leaf 1201310) (.leaf 0)))))) (.node (.node (.node (.node (.node
  (.leaf 138615) (.leaf 57315)) (.node (.leaf 77574) (.leaf 0))) (.node (.node (.leaf 68887)
  (.leaf 0)) (.node (.leaf 173644) (.leaf 0)))) (.node (.node (.node (.leaf 75543) (.leaf 854938))
  (.node (.leaf 25513572) (.leaf 0))) (.node (.node (.leaf 225902) (.leaf 0)) (.node (.leaf
  204734) (.leaf 0))))) (.node (.node (.node (.node (.leaf 357482) (.leaf 314281)) (.node (.leaf
  44430) (.leaf 0))) (.node (.node (.leaf 727774) (.leaf 0)) (.node (.leaf 176127) (.leaf 0))))
  (.node (.node (.node (.leaf 57458) (.leaf 0)) (.node (.leaf 62808) (.leaf 0))) (.node (.node
  (.leaf 127658) (.leaf 0)) (.node (.leaf 845359) (.leaf 0))))))) (.node (.node (.node (.node
  (.node (.node (.leaf 224816) (.leaf 292059)) (.node (.leaf 283540) (.leaf 0))) (.node (.node
  (.leaf 2609956) (.leaf 0)) (.node (.leaf 144516) (.leaf 0)))) (.node (.node (.node (.leaf 83179)
  (.leaf 482624)) (.node (.leaf 146536) (.leaf 0))) (.node (.node (.leaf 2553691) (.leaf 0))
  (.node (.leaf 207940) (.leaf 0))))) (.node (.node (.node (.node (.leaf 1539180) (.leaf 721547))
  (.node (.leaf 32073) (.leaf 0))) (.node (.node (.leaf 62727) (.leaf 0)) (.node (.leaf 222979)
  (.leaf 0)))) (.node (.node (.node (.leaf 210789) (.leaf 0)) (.node (.leaf 154211) (.leaf 0)))
  (.node (.node (.leaf 96759) (.leaf 0)) (.node (.leaf 301795) (.leaf 0)))))) (.node (.node (.node
  (.node (.node (.leaf 165213) (.leaf 2256394)) (.node (.leaf 76197) (.leaf 0))) (.node (.node
  (.leaf 515379) (.leaf 0)) (.node (.leaf 548660) (.leaf 0)))) (.node (.node (.node (.leaf 169182)
  (.leaf 656665)) (.node (.leaf 158371) (.leaf 0))) (.node (.node (.leaf 197726) (.leaf 0)) (.node
  (.leaf 1603510) (.leaf 0))))) (.node (.node (.node (.node (.leaf 148845) (.leaf 1056603)) (.node
  (.leaf 130580) (.leaf 0))) (.node (.node (.leaf 560947) (.leaf 0)) (.node (.leaf 137348) (.leaf
  0)))) (.node (.node (.node (.leaf 274587) (.leaf 0)) (.node (.leaf 49315) (.leaf 0))) (.node
  (.node (.leaf 145029) (.leaf 0)) (.node (.leaf 59531) (.leaf 0))))))))) (.node (.node (.node
  (.node (.node (.node (.node (.node (.leaf 363621) (.leaf 131155)) (.node (.leaf 235608) (.leaf
  0))) (.node (.node (.leaf 306934) (.leaf 0)) (.node (.leaf 163807) (.leaf 0)))) (.node (.node
  (.node (.leaf 996758) (.leaf 304098)) (.node (.leaf 114272) (.leaf 0))) (.node (.node (.leaf
  694728) (.leaf 0)) (.node (.leaf 384629) (.leaf 0))))) (.node (.node (.node (.node (.leaf
  199332) (.leaf 611591)) (.node (.leaf 42584) (.leaf 0))) (.node (.node (.leaf 328800) (.leaf 0))
  (.node (.leaf 144497) (.leaf 0)))) (.node (.node (.node (.leaf 54303) (.leaf 4747603)) (.node
  (.leaf 32964) (.leaf 0))) (.node (.node (.leaf 2313011) (.leaf 0)) (.node (.leaf 968428) (.leaf
  0)))))) (.node (.node (.node (.node (.node (.leaf 284517) (.leaf 632300)) (.node (.leaf 237709)
  (.leaf 0))) (.node (.node (.leaf 124236) (.leaf 0)) (.node (.leaf 151147) (.leaf 0)))) (.node
  (.node (.node (.leaf 281609) (.leaf 2746498)) (.node (.leaf 286425) (.leaf 0))) (.node (.node
  (.leaf 624303) (.leaf 0)) (.node (.leaf 210251) (.leaf 0))))) (.node (.node (.node (.node (.leaf
  178439) (.leaf 869236)) (.node (.leaf 76185) (.leaf 0))) (.node (.node (.leaf 1117997) (.leaf
  0)) (.node (.leaf 89555) (.leaf 0)))) (.node (.node (.node (.leaf 64136) (.leaf 0)) (.node
  (.leaf 50635) (.leaf 0))) (.node (.node (.leaf 82963) (.leaf 0)) (.node (.leaf 216440) (.leaf
  0))))))) (.node (.node (.node (.node (.node (.node (.leaf 301252) (.leaf 884931)) (.node (.leaf
  444126) (.leaf 0))) (.node (.node (.leaf 177045) (.leaf 0)) (.node (.leaf 593533) (.leaf 0))))
  (.node (.node (.node (.leaf 359407) (.leaf 208330)) (.node (.leaf 35651) (.leaf 0))) (.node
  (.node (.leaf 598053) (.leaf 0)) (.node (.leaf 119623) (.leaf 0))))) (.node (.node (.node (.node
  (.leaf 154173) (.leaf 405665)) (.node (.leaf 25519) (.leaf 0))) (.node (.node (.leaf 182459)
  (.leaf 0)) (.node (.leaf 698791) (.leaf 0)))) (.node (.node (.node (.leaf 79135) (.leaf 0))
  (.node (.leaf 342447) (.leaf 0))) (.node (.node (.leaf 110423) (.leaf 0)) (.node (.leaf 153068)
  (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf 91790) (.leaf 498323)) (.node (.leaf
  130623) (.leaf 0))) (.node (.node (.leaf 80252) (.leaf 0)) (.node (.leaf 3352706) (.leaf 0))))
  (.node (.node (.node (.leaf 468761) (.leaf 481237)) (.node (.leaf 115537) (.leaf 0))) (.node
  (.node (.leaf 220402) (.leaf 0)) (.node (.leaf 508765) (.leaf 0))))) (.node (.node (.node (.node
  (.leaf 69840) (.leaf 462091)) (.node (.leaf 64882) (.leaf 0))) (.node (.node (.leaf 401603)
  (.leaf 0)) (.node (.leaf 101430) (.leaf 0)))) (.node (.node (.node (.leaf 89608) (.leaf 0))
  (.node (.leaf 1909622) (.leaf 0))) (.node (.node (.leaf 201078) (.leaf 0)) (.node (.leaf 50080)
  (.leaf 0)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 411981) (.leaf 246322))
  (.node (.leaf 82593) (.leaf 0))) (.node (.node (.leaf 201277) (.leaf 0)) (.node (.leaf 84603)
  (.leaf 0)))) (.node (.node (.node (.leaf 359851) (.leaf 167108)) (.node (.leaf 24802) (.leaf
  0))) (.node (.node (.leaf 1998427) (.leaf 0)) (.node (.leaf 2912447) (.leaf 0))))) (.node (.node
  (.node (.node (.leaf 144323) (.leaf 723804)) (.node (.leaf 85802) (.leaf 0))) (.node (.node
  (.leaf 135935) (.leaf 0)) (.node (.leaf 402047) (.leaf 0)))) (.node (.node (.node (.leaf 110672)
  (.leaf 0)) (.node (.leaf 153657) (.leaf 0))) (.node (.node (.leaf 271801) (.leaf 0)) (.node
  (.leaf 510832) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf 149939) (.leaf 105357))
  (.node (.leaf 65231) (.leaf 0))) (.node (.node (.leaf 660850) (.leaf 0)) (.node (.leaf 658856)
  (.leaf 0)))) (.node (.node (.node (.leaf 489684) (.leaf 4333451)) (.node (.leaf 326500) (.leaf
  0))) (.node (.node (.leaf 225052) (.leaf 0)) (.node (.leaf 537875) (.leaf 0))))) (.node (.node
  (.node (.node (.leaf 1112389) (.leaf 561460)) (.node (.leaf 37390) (.leaf 0))) (.node (.node
  (.leaf 348719) (.leaf 0)) (.node (.leaf 112039) (.leaf 0)))) (.node (.node (.node (.leaf 114413)
  (.leaf 0)) (.node (.leaf 106315) (.leaf 0))) (.node (.node (.leaf 61651) (.leaf 0)) (.node
  (.leaf 1127644) (.leaf 0))))))) (.node (.node (.node (.node (.node (.node (.leaf 697972) (.leaf
  55276)) (.node (.leaf 1687185) (.leaf 0))) (.node (.node (.leaf 836190) (.leaf 0)) (.node (.leaf
  254782) (.leaf 0)))) (.node (.node (.node (.leaf 86125) (.leaf 1161194)) (.node (.leaf 95085)
  (.leaf 0))) (.node (.node (.leaf 700912) (.leaf 0)) (.node (.leaf 213611) (.leaf 0))))) (.node
  (.node (.node (.node (.leaf 125603) (.leaf 247831)) (.node (.leaf 1328224) (.leaf 0))) (.node
  (.node (.leaf 52205) (.leaf 0)) (.node (.leaf 301051) (.leaf 0)))) (.node (.node (.node (.leaf
  65506) (.leaf 0)) (.node (.leaf 81355) (.leaf 0))) (.node (.node (.leaf 69783) (.leaf 0)) (.node
  (.leaf 225247) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf 119461) (.leaf 122143))
  (.node (.leaf 328442) (.leaf 0))) (.node (.node (.leaf 1362690) (.leaf 0)) (.node (.leaf 864194)
  (.leaf 0)))) (.node (.node (.node (.leaf 103939) (.leaf 4120473)) (.node (.leaf 41997) (.leaf
  0))) (.node (.node (.leaf 112931) (.leaf 0)) (.node (.leaf 334083) (.leaf 0))))) (.node (.node
  (.node (.node (.leaf 113662) (.leaf 406955)) (.node (.leaf 198139) (.leaf 0))) (.node (.node
  (.leaf 240233) (.leaf 0)) (.node (.leaf 149825) (.leaf 0)))) (.node (.node (.node (.leaf 110089)
  (.leaf 0)) (.node (.leaf 41997) (.leaf 0))) (.node (.node (.leaf 424539) (.leaf 0)) (.node
  (.leaf 195684) (.leaf 0)))))))))

/-- Certificate definition `vCertSub11_4`. -/
def vCertSub11_4 : NatTree :=
  .node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 2303078) (.leaf 254949))
  (.node (.leaf 803073) (.leaf 0))) (.node (.node (.leaf 105331) (.leaf 0)) (.node (.leaf 119891)
  (.leaf 0)))) (.node (.node (.node (.leaf 70637) (.leaf 487556)) (.node (.leaf 167520) (.leaf
  0))) (.node (.node (.leaf 362913) (.leaf 0)) (.node (.leaf 94106) (.leaf 0))))) (.node (.node
  (.node (.node (.leaf 81246) (.leaf 664829)) (.node (.leaf 365046) (.leaf 0))) (.node (.node
  (.leaf 177666) (.leaf 0)) (.node (.leaf 146404) (.leaf 0)))) (.node (.node (.node (.leaf 165093)
  (.leaf 1137313)) (.node (.leaf 43703) (.leaf 0))) (.node (.node (.leaf 704058) (.leaf 0)) (.node
  (.leaf 480096) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf 251839) (.leaf 167598))
  (.node (.leaf 484613) (.leaf 0))) (.node (.node (.leaf 514340) (.leaf 0)) (.node (.leaf 236432)
  (.leaf 0)))) (.node (.node (.node (.leaf 174505) (.leaf 4278317)) (.node (.leaf 195377) (.leaf
  0))) (.node (.node (.leaf 331554) (.leaf 0)) (.node (.leaf 146648) (.leaf 0))))) (.node (.node
  (.node (.node (.leaf 90709) (.leaf 215037)) (.node (.leaf 58227) (.leaf 0))) (.node (.node
  (.leaf 60133) (.leaf 0)) (.node (.leaf 301577) (.leaf 0)))) (.node (.node (.node (.leaf 97091)
  (.leaf 0)) (.node (.leaf 128527) (.leaf 0))) (.node (.node (.leaf 656475) (.leaf 0)) (.node
  (.leaf 130382) (.leaf 0))))))) (.node (.node (.node (.node (.node (.node (.leaf 768477) (.leaf
  37793)) (.node (.leaf 62563) (.leaf 0))) (.node (.node (.leaf 1027426) (.leaf 0)) (.node (.leaf
  113788) (.leaf 0)))) (.node (.node (.node (.leaf 106435) (.leaf 742285)) (.node (.leaf 96154)
  (.leaf 0))) (.node (.node (.leaf 323755) (.leaf 0)) (.node (.leaf 2445397) (.leaf 0))))) (.node
  (.node (.node (.node (.leaf 1141814) (.leaf 629314)) (.node (.leaf 137298) (.leaf 0))) (.node
  (.node (.leaf 151828) (.leaf 0)) (.node (.leaf 276551) (.leaf 0)))) (.node (.node (.node (.leaf
  65605) (.leaf 0)) (.node (.leaf 61647) (.leaf 0))) (.node (.node (.leaf 194790) (.leaf 0))
  (.node (.leaf 255038) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf 928714) (.leaf
  407989)) (.node (.leaf 73762) (.leaf 0))) (.node (.node (.leaf 738325) (.leaf 0)) (.node (.leaf
  733109) (.leaf 0)))) (.node (.node (.node (.leaf 77334) (.leaf 2921205)) (.node (.leaf 99791)
  (.leaf 0))) (.node (.node (.leaf 106425) (.leaf 0)) (.node (.leaf 1321127) (.leaf 0))))) (.node
  (.node (.node (.node (.leaf 85129) (.leaf 413640)) (.node (.leaf 54601) (.leaf 0))) (.node
  (.node (.leaf 440270) (.leaf 0)) (.node (.leaf 4702739) (.leaf 0)))) (.node (.node (.node (.leaf
  62903) (.leaf 0)) (.node (.leaf 65033) (.leaf 0))) (.node (.node (.leaf 169504) (.leaf 0))
  (.node (.leaf 105843) (.leaf 0)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf
  731457) (.leaf 399884)) (.node (.leaf 208164) (.leaf 0))) (.node (.node (.leaf 430150) (.leaf
  0)) (.node (.leaf 66353) (.leaf 0)))) (.node (.node (.node (.leaf 940103) (.leaf 497146)) (.node
  (.leaf 51646) (.leaf 0))) (.node (.node (.leaf 119979) (.leaf 0)) (.node (.leaf 105345) (.leaf
  0))))) (.node (.node (.node (.node (.leaf 63996) (.leaf 3675248)) (.node (.leaf 85648) (.leaf
  0))) (.node (.node (.leaf 250451) (.leaf 0)) (.node (.leaf 430699) (.leaf 0)))) (.node (.node
  (.node (.leaf 71345) (.leaf 2217520)) (.node (.leaf 73455) (.leaf 0))) (.node (.node (.leaf
  232839) (.leaf 0)) (.node (.leaf 391875) (.leaf 0)))))) (.node (.node (.node (.node (.node
  (.leaf 483282) (.leaf 134631)) (.node (.leaf 191237) (.leaf 0))) (.node (.node (.leaf 784460)
  (.leaf 0)) (.node (.leaf 377031) (.leaf 0)))) (.node (.node (.node (.leaf 61983) (.leaf 505451))
  (.node (.leaf 129834) (.leaf 0))) (.node (.node (.leaf 1720364) (.leaf 0)) (.node (.leaf 202426)
  (.leaf 0))))) (.node (.node (.node (.node (.leaf 211579) (.leaf 6981285)) (.node (.leaf 61283)
  (.leaf 0))) (.node (.node (.leaf 185331) (.leaf 0)) (.node (.leaf 126556) (.leaf 0)))) (.node
  (.node (.node (.leaf 478480) (.leaf 0)) (.node (.leaf 48270) (.leaf 0))) (.node (.node (.leaf
  74717) (.leaf 0)) (.node (.leaf 262211) (.leaf 0))))))) (.node (.node (.node (.node (.node
  (.node (.leaf 244542) (.leaf 213643)) (.node (.leaf 496840) (.leaf 0))) (.node (.node (.leaf
  393971) (.leaf 0)) (.node (.leaf 217186) (.leaf 0)))) (.node (.node (.node (.leaf 273095) (.leaf
  176468)) (.node (.leaf 267163) (.leaf 0))) (.node (.node (.leaf 9390566) (.leaf 0)) (.node
  (.leaf 264257) (.leaf 0))))) (.node (.node (.node (.node (.leaf 286005) (.leaf 312638)) (.node
  (.leaf 42631) (.leaf 0))) (.node (.node (.leaf 60666) (.leaf 0)) (.node (.leaf 159244) (.leaf
  0)))) (.node (.node (.node (.leaf 32823) (.leaf 0)) (.node (.leaf 8747635) (.leaf 0))) (.node
  (.node (.leaf 42487) (.leaf 0)) (.node (.leaf 154172) (.leaf 0)))))) (.node (.node (.node (.node
  (.node (.leaf 134382) (.leaf 79446)) (.node (.leaf 45864) (.leaf 0))) (.node (.node (.leaf
  96149) (.leaf 0)) (.node (.leaf 465277) (.leaf 0)))) (.node (.node (.node (.leaf 125189) (.leaf
  247100)) (.node (.leaf 755837) (.leaf 0))) (.node (.node (.leaf 1297174) (.leaf 0)) (.node
  (.leaf 2123670) (.leaf 0))))) (.node (.node (.node (.node (.leaf 272868) (.leaf 356720)) (.node
  (.leaf 171132) (.leaf 0))) (.node (.node (.leaf 430539) (.leaf 0)) (.node (.leaf 77105) (.leaf
  0)))) (.node (.node (.node (.leaf 51046) (.leaf 0)) (.node (.leaf 127115) (.leaf 0))) (.node
  (.node (.leaf 290440) (.leaf 0)) (.node (.leaf 119709) (.leaf 0))))))))) (.node (.node (.node
  (.node (.node (.node (.node (.node (.leaf 1679812) (.leaf 85579)) (.node (.leaf 371205) (.leaf
  0))) (.node (.node (.leaf 139821) (.leaf 0)) (.node (.leaf 717553) (.leaf 0)))) (.node (.node
  (.node (.leaf 527799) (.leaf 147240)) (.node (.leaf 111804) (.leaf 0))) (.node (.node (.leaf
  102363) (.leaf 0)) (.node (.leaf 264903) (.leaf 0))))) (.node (.node (.node (.node (.leaf 66835)
  (.leaf 1975856)) (.node (.leaf 80527) (.leaf 0))) (.node (.node (.leaf 80064) (.leaf 0)) (.node
  (.leaf 988572) (.leaf 0)))) (.node (.node (.node (.leaf 236470) (.leaf 1190870)) (.node (.leaf
  125990) (.leaf 0))) (.node (.node (.leaf 249322) (.leaf 0)) (.node (.leaf 303156) (.leaf 0))))))
  (.node (.node (.node (.node (.node (.leaf 165256) (.leaf 176143)) (.node (.leaf 350619) (.leaf
  0))) (.node (.node (.leaf 113245) (.leaf 0)) (.node (.leaf 5116940) (.leaf 0)))) (.node (.node
  (.node (.leaf 43004) (.leaf 514805)) (.node (.leaf 42376) (.leaf 0))) (.node (.node (.leaf
  321993) (.leaf 0)) (.node (.leaf 81463) (.leaf 0))))) (.node (.node (.node (.node (.leaf 303928)
  (.leaf 1347771)) (.node (.leaf 61194) (.leaf 0))) (.node (.node (.leaf 168244) (.leaf 0)) (.node
  (.leaf 251307) (.leaf 0)))) (.node (.node (.node (.leaf 404266) (.leaf 0)) (.node (.leaf 71505)
  (.leaf 0))) (.node (.node (.leaf 391212) (.leaf 0)) (.node (.leaf 247111) (.leaf 0))))))) (.node
  (.node (.node (.node (.node (.node (.leaf 244543) (.leaf 108195)) (.node (.leaf 214482) (.leaf
  0))) (.node (.node (.leaf 754085) (.leaf 0)) (.node (.leaf 320814) (.leaf 0)))) (.node (.node
  (.node (.leaf 100813) (.leaf 344271)) (.node (.leaf 57931) (.leaf 0))) (.node (.node (.leaf
  3295873) (.leaf 0)) (.node (.leaf 337801) (.leaf 0))))) (.node (.node (.node (.node (.leaf
  189823) (.leaf 572248)) (.node (.leaf 102289) (.leaf 0))) (.node (.node (.leaf 525395) (.leaf
  0)) (.node (.leaf 175287) (.leaf 0)))) (.node (.node (.node (.leaf 241226) (.leaf 0)) (.node
  (.leaf 93837) (.leaf 0))) (.node (.node (.leaf 59925) (.leaf 0)) (.node (.leaf 190096) (.leaf
  0)))))) (.node (.node (.node (.node (.node (.leaf 200464) (.leaf 144823)) (.node (.leaf 45074)
  (.leaf 0))) (.node (.node (.leaf 420768) (.leaf 0)) (.node (.leaf 3098438) (.leaf 0)))) (.node
  (.node (.node (.leaf 223317) (.leaf 4607530)) (.node (.leaf 130664) (.leaf 0))) (.node (.node
  (.leaf 263773) (.leaf 0)) (.node (.leaf 322228) (.leaf 0))))) (.node (.node (.node (.node (.leaf
  168443) (.leaf 465206)) (.node (.leaf 125715) (.leaf 0))) (.node (.node (.leaf 802740) (.leaf
  0)) (.node (.leaf 67130) (.leaf 0)))) (.node (.node (.node (.leaf 67775) (.leaf 0)) (.node
  (.leaf 107909) (.leaf 0))) (.node (.node (.leaf 445104) (.leaf 0)) (.node (.leaf 146918) (.leaf
  0)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 359632) (.leaf 65075)) (.node
  (.leaf 118748) (.leaf 0))) (.node (.node (.leaf 200572) (.leaf 0)) (.node (.leaf 68112) (.leaf
  0)))) (.node (.node (.node (.leaf 282391) (.leaf 371028)) (.node (.leaf 355153) (.leaf 0)))
  (.node (.node (.leaf 510607) (.leaf 0)) (.node (.leaf 701295) (.leaf 0))))) (.node (.node (.node
  (.node (.leaf 87610) (.leaf 262286)) (.node (.leaf 430063) (.leaf 0))) (.node (.node (.leaf
  326753) (.leaf 0)) (.node (.leaf 312355) (.leaf 0)))) (.node (.node (.node (.leaf 65737) (.leaf
  16096946)) (.node (.leaf 57703) (.leaf 0))) (.node (.node (.leaf 78944) (.leaf 0)) (.node (.leaf
  184163) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf 440342) (.leaf 53174)) (.node
  (.leaf 1182505) (.leaf 0))) (.node (.node (.leaf 212452) (.leaf 0)) (.node (.leaf 300046) (.leaf
  0)))) (.node (.node (.node (.leaf 143660) (.leaf 1100800)) (.node (.leaf 678273) (.leaf 0)))
  (.node (.node (.leaf 149817) (.leaf 0)) (.node (.leaf 194876) (.leaf 0))))) (.node (.node (.node
  (.node (.leaf 55075) (.leaf 606547)) (.node (.leaf 138835) (.leaf 0))) (.node (.node (.leaf
  1811280) (.leaf 0)) (.node (.leaf 288780) (.leaf 0)))) (.node (.node (.node (.leaf 34713) (.leaf
  0)) (.node (.leaf 120078) (.leaf 0))) (.node (.node (.leaf 80576) (.leaf 0)) (.node (.leaf
  312086) (.leaf 0))))))) (.node (.node (.node (.node (.node (.node (.leaf 182662) (.leaf
  1734815)) (.node (.leaf 121099) (.leaf 0))) (.node (.node (.leaf 182851) (.leaf 0)) (.node
  (.leaf 135548) (.leaf 0)))) (.node (.node (.node (.leaf 597962) (.leaf 306225)) (.node (.leaf
  130106) (.leaf 0))) (.node (.node (.leaf 1481888) (.leaf 0)) (.node (.leaf 633000) (.leaf 0)))))
  (.node (.node (.node (.node (.leaf 340028) (.leaf 267423)) (.node (.leaf 61199) (.leaf 0)))
  (.node (.node (.leaf 229787) (.leaf 0)) (.node (.leaf 549067) (.leaf 0)))) (.node (.node (.node
  (.leaf 40385) (.leaf 0)) (.node (.leaf 210812) (.leaf 0))) (.node (.node (.leaf 243868) (.leaf
  0)) (.node (.leaf 450868) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf 709675)
  (.leaf 198214)) (.node (.leaf 48849) (.leaf 0))) (.node (.node (.leaf 200356) (.leaf 0)) (.node
  (.leaf 305666) (.leaf 0)))) (.node (.node (.node (.leaf 276252) (.leaf 394831)) (.node (.leaf
  172664) (.leaf 0))) (.node (.node (.leaf 748640) (.leaf 0)) (.node (.leaf 10508524) (.leaf
  0))))) (.node (.node (.node (.node (.leaf 1160181) (.leaf 271442)) (.node (.leaf 232399) (.leaf
  0))) (.node (.node (.leaf 404950) (.leaf 0)) (.node (.leaf 51658) (.leaf 0)))) (.node (.node
  (.node (.leaf 242807) (.leaf 0)) (.node (.leaf 135249) (.leaf 0))) (.node (.node (.leaf 54468)
  (.leaf 0)) (.node (.leaf 308787) (.leaf 0)))))))))

/-- Certificate definition `vCertSub11_5`. -/
def vCertSub11_5 : NatTree :=
  .node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 912593) (.leaf 39403))
  (.node (.leaf 141288) (.leaf 0))) (.node (.node (.leaf 66905) (.leaf 0)) (.node (.leaf 76073)
  (.leaf 0)))) (.node (.node (.node (.leaf 92443) (.leaf 275817)) (.node (.leaf 849934) (.leaf
  0))) (.node (.node (.leaf 185209) (.leaf 0)) (.node (.leaf 119683) (.leaf 0))))) (.node (.node
  (.node (.node (.leaf 157752) (.leaf 635175)) (.node (.leaf 77232) (.leaf 0))) (.node (.node
  (.leaf 311701) (.leaf 0)) (.node (.leaf 976771) (.leaf 0)))) (.node (.node (.node (.leaf 50283)
  (.leaf 5643411)) (.node (.leaf 47185) (.leaf 0))) (.node (.node (.leaf 549054) (.leaf 0)) (.node
  (.leaf 489334) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf 633133) (.leaf 90828))
  (.node (.leaf 1822223) (.leaf 0))) (.node (.node (.leaf 77900) (.leaf 0)) (.node (.leaf 142083)
  (.leaf 0)))) (.node (.node (.node (.leaf 49338) (.leaf 2209011)) (.node (.leaf 270621) (.leaf
  0))) (.node (.node (.leaf 417245) (.leaf 0)) (.node (.leaf 370983) (.leaf 0))))) (.node (.node
  (.node (.node (.leaf 313479) (.leaf 334831)) (.node (.leaf 235851) (.leaf 0))) (.node (.node
  (.leaf 202451) (.leaf 0)) (.node (.leaf 497742) (.leaf 0)))) (.node (.node (.node (.leaf 98054)
  (.leaf 0)) (.node (.leaf 231860) (.leaf 0))) (.node (.node (.leaf 183009) (.leaf 0)) (.node
  (.leaf 105015) (.leaf 0))))))) (.node (.node (.node (.node (.node (.node (.leaf 219683) (.leaf
  1242029)) (.node (.leaf 212804) (.leaf 0))) (.node (.node (.leaf 1198409) (.leaf 0)) (.node
  (.leaf 169244) (.leaf 0)))) (.node (.node (.node (.leaf 400731) (.leaf 426320)) (.node (.leaf
  87562) (.leaf 0))) (.node (.node (.leaf 268281) (.leaf 0)) (.node (.leaf 401268) (.leaf 0)))))
  (.node (.node (.node (.node (.leaf 77155) (.leaf 974947)) (.node (.leaf 33692) (.leaf 0)))
  (.node (.node (.leaf 63979) (.leaf 0)) (.node (.leaf 832673) (.leaf 0)))) (.node (.node (.node
  (.leaf 327675) (.leaf 0)) (.node (.leaf 59141) (.leaf 0))) (.node (.node (.leaf 178014) (.leaf
  0)) (.node (.leaf 133692) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf 227977)
  (.leaf 461551)) (.node (.leaf 59731) (.leaf 0))) (.node (.node (.leaf 188054) (.leaf 0)) (.node
  (.leaf 2483407) (.leaf 0)))) (.node (.node (.node (.leaf 584986) (.leaf 399518)) (.node (.leaf
  52074) (.leaf 0))) (.node (.node (.leaf 206296) (.leaf 0)) (.node (.leaf 379673) (.leaf 0)))))
  (.node (.node (.node (.node (.leaf 79267) (.leaf 8445021)) (.node (.leaf 68345) (.leaf 0)))
  (.node (.node (.leaf 258700) (.leaf 0)) (.node (.leaf 111368) (.leaf 0)))) (.node (.node (.node
  (.leaf 2265265) (.leaf 0)) (.node (.leaf 90549) (.leaf 0))) (.node (.node (.leaf 174355) (.leaf
  0)) (.node (.leaf 111056) (.leaf 0)))))))) (.node (.node (.node (.node (.node (.node (.node
  (.leaf 489505) (.leaf 125638)) (.node (.leaf 104342) (.leaf 0))) (.node (.node (.leaf 124733)
  (.leaf 0)) (.node (.leaf 130887) (.leaf 0)))) (.node (.node (.node (.leaf 301830) (.leaf 99523))
  (.node (.leaf 37214) (.leaf 0))) (.node (.node (.leaf 15155438) (.leaf 0)) (.node (.leaf 83986)
  (.leaf 0))))) (.node (.node (.node (.node (.leaf 82209) (.leaf 638785)) (.node (.leaf 90532)
  (.leaf 0))) (.node (.node (.leaf 119941) (.leaf 0)) (.node (.leaf 299238) (.leaf 0)))) (.node
  (.node (.node (.leaf 113311) (.leaf 6769725)) (.node (.leaf 355944) (.leaf 0))) (.node (.node
  (.leaf 771293) (.leaf 0)) (.node (.leaf 878875) (.leaf 0)))))) (.node (.node (.node (.node
  (.node (.leaf 117911) (.leaf 108213)) (.node (.leaf 74386) (.leaf 0))) (.node (.node (.leaf
  99276) (.leaf 0)) (.node (.leaf 294637) (.leaf 0)))) (.node (.node (.node (.leaf 201566) (.leaf
  2597520)) (.node (.leaf 1539619) (.leaf 0))) (.node (.node (.leaf 716110) (.leaf 0)) (.node
  (.leaf 106869) (.leaf 0))))) (.node (.node (.node (.node (.leaf 206462) (.leaf 394299)) (.node
  (.leaf 47698) (.leaf 0))) (.node (.node (.leaf 273024) (.leaf 0)) (.node (.leaf 80481) (.leaf
  0)))) (.node (.node (.node (.leaf 34197) (.leaf 0)) (.node (.leaf 94287) (.leaf 0))) (.node
  (.node (.leaf 252696) (.leaf 0)) (.node (.leaf 748129) (.leaf 0))))))) (.node (.node (.node
  (.node (.node (.node (.leaf 802567) (.leaf 127219)) (.node (.leaf 519778) (.leaf 0))) (.node
  (.node (.leaf 464361) (.leaf 0)) (.node (.leaf 232453) (.leaf 0)))) (.node (.node (.node (.leaf
  128549) (.leaf 283790)) (.node (.leaf 68231) (.leaf 0))) (.node (.node (.leaf 1887334) (.leaf
  0)) (.node (.leaf 508310) (.leaf 0))))) (.node (.node (.node (.node (.leaf 1136238) (.leaf
  390587)) (.node (.leaf 119421) (.leaf 0))) (.node (.node (.leaf 37390) (.leaf 0)) (.node (.leaf
  488108) (.leaf 0)))) (.node (.node (.node (.leaf 43908) (.leaf 0)) (.node (.leaf 109354) (.leaf
  0))) (.node (.node (.leaf 50192) (.leaf 0)) (.node (.leaf 279997) (.leaf 0)))))) (.node (.node
  (.node (.node (.node (.leaf 132422) (.leaf 308326)) (.node (.leaf 102895) (.leaf 0))) (.node
  (.node (.leaf 411162) (.leaf 0)) (.node (.leaf 2604777) (.leaf 0)))) (.node (.node (.node (.leaf
  150958) (.leaf 303121)) (.node (.leaf 256352) (.leaf 0))) (.node (.node (.leaf 182014) (.leaf
  0)) (.node (.leaf 559339) (.leaf 0))))) (.node (.node (.node (.node (.leaf 191006) (.leaf
  292798)) (.node (.leaf 115080) (.leaf 0))) (.node (.node (.leaf 272929) (.leaf 0)) (.node (.leaf
  1635464) (.leaf 0)))) (.node (.node (.node (.leaf 112538) (.leaf 0)) (.node (.leaf 107749)
  (.leaf 0))) (.node (.node (.leaf 70662) (.leaf 0)) (.node (.leaf 90446) (.leaf 0))))))))) (.node
  (.node (.node (.node (.node (.node (.node (.node (.leaf 734787) (.leaf 109411)) (.node (.leaf
  202600) (.leaf 0))) (.node (.node (.leaf 209234) (.leaf 0)) (.node (.leaf 720267) (.leaf 0))))
  (.node (.node (.node (.leaf 757308) (.leaf 238494)) (.node (.leaf 166518) (.leaf 0))) (.node
  (.node (.leaf 317784) (.leaf 0)) (.node (.leaf 119005) (.leaf 0))))) (.node (.node (.node (.node
  (.leaf 914327) (.leaf 796530)) (.node (.leaf 27309) (.leaf 0))) (.node (.node (.leaf 70598)
  (.leaf 0)) (.node (.leaf 122428) (.leaf 0)))) (.node (.node (.node (.leaf 90812) (.leaf
  1386004)) (.node (.leaf 77618) (.leaf 0))) (.node (.node (.leaf 612080) (.leaf 0)) (.node (.leaf
  4993048) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf 137580) (.leaf 658521)) (.node
  (.leaf 121351) (.leaf 0))) (.node (.node (.leaf 128397) (.leaf 0)) (.node (.leaf 174319) (.leaf
  0)))) (.node (.node (.node (.leaf 397983) (.leaf 581098)) (.node (.leaf 456753) (.leaf 0)))
  (.node (.node (.leaf 1017949) (.leaf 0)) (.node (.leaf 423855) (.leaf 0))))) (.node (.node
  (.node (.node (.leaf 910453) (.leaf 558837)) (.node (.leaf 44842) (.leaf 0))) (.node (.node
  (.leaf 188380) (.leaf 0)) (.node (.leaf 225872) (.leaf 0)))) (.node (.node (.node (.leaf 53349)
  (.leaf 0)) (.node (.leaf 105759) (.leaf 0))) (.node (.node (.leaf 122492) (.leaf 0)) (.node
  (.leaf 1240939) (.leaf 0))))))) (.node (.node (.node (.node (.node (.node (.leaf 165811) (.leaf
  189319)) (.node (.leaf 934139) (.leaf 0))) (.node (.node (.leaf 574591) (.leaf 0)) (.node (.leaf
  364938) (.leaf 0)))) (.node (.node (.node (.leaf 164901) (.leaf 286227)) (.node (.leaf 33669)
  (.leaf 0))) (.node (.node (.leaf 824173) (.leaf 0)) (.node (.leaf 163533) (.leaf 0))))) (.node
  (.node (.node (.node (.leaf 106461) (.leaf 311292)) (.node (.leaf 39532) (.leaf 0))) (.node
  (.node (.leaf 74318) (.leaf 0)) (.node (.leaf 264219) (.leaf 0)))) (.node (.node (.node (.leaf
  145315) (.leaf 0)) (.node (.leaf 143878) (.leaf 0))) (.node (.node (.leaf 340893) (.leaf 0))
  (.node (.leaf 159695) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf 55386) (.leaf
  209476)) (.node (.leaf 577268) (.leaf 0))) (.node (.node (.leaf 95500) (.leaf 0)) (.node (.leaf
  1120287) (.leaf 0)))) (.node (.node (.node (.leaf 272594) (.leaf 273066)) (.node (.leaf 144187)
  (.leaf 0))) (.node (.node (.leaf 382350) (.leaf 0)) (.node (.leaf 350453) (.leaf 0))))) (.node
  (.node (.node (.node (.leaf 131497) (.leaf 1294017)) (.node (.leaf 117921) (.leaf 0))) (.node
  (.node (.leaf 670131) (.leaf 0)) (.node (.leaf 55785) (.leaf 0)))) (.node (.node (.node (.leaf
  139120) (.leaf 0)) (.node (.leaf 282306) (.leaf 0))) (.node (.node (.leaf 455531) (.leaf 0))
  (.node (.leaf 43964) (.leaf 0)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf
  465425) (.leaf 132969)) (.node (.leaf 150035) (.leaf 0))) (.node (.node (.leaf 268716) (.leaf
  0)) (.node (.leaf 386032) (.leaf 0)))) (.node (.node (.node (.leaf 170112) (.leaf 137819))
  (.node (.leaf 42070) (.leaf 0))) (.node (.node (.leaf 480491) (.leaf 0)) (.node (.leaf 1269340)
  (.leaf 0))))) (.node (.node (.node (.node (.leaf 70510) (.leaf 311875)) (.node (.leaf 119662)
  (.leaf 0))) (.node (.node (.leaf 331174) (.leaf 0)) (.node (.leaf 216411) (.leaf 0)))) (.node
  (.node (.node (.leaf 71162) (.leaf 0)) (.node (.leaf 842423) (.leaf 0))) (.node (.node (.leaf
  137109) (.leaf 0)) (.node (.leaf 113654) (.leaf 0)))))) (.node (.node (.node (.node (.node
  (.leaf 307656) (.leaf 345711)) (.node (.leaf 62204) (.leaf 0))) (.node (.node (.leaf 413905)
  (.leaf 0)) (.node (.leaf 639006) (.leaf 0)))) (.node (.node (.node (.leaf 111093) (.leaf
  1008173)) (.node (.leaf 416583) (.leaf 0))) (.node (.node (.leaf 160318) (.leaf 0)) (.node
  (.leaf 763908) (.leaf 0))))) (.node (.node (.node (.node (.leaf 134137) (.leaf 542217)) (.node
  (.leaf 70715) (.leaf 0))) (.node (.node (.leaf 367408) (.leaf 0)) (.node (.leaf 92770) (.leaf
  0)))) (.node (.node (.node (.leaf 49132) (.leaf 0)) (.node (.leaf 253550) (.leaf 0))) (.node
  (.node (.leaf 124429) (.leaf 0)) (.node (.leaf 287060) (.leaf 0))))))) (.node (.node (.node
  (.node (.node (.node (.leaf 1053919) (.leaf 44014)) (.node (.leaf 399694) (.leaf 0))) (.node
  (.node (.leaf 1457625) (.leaf 0)) (.node (.leaf 179486) (.leaf 0)))) (.node (.node (.node (.leaf
  105493) (.leaf 1750991)) (.node (.leaf 61327) (.leaf 0))) (.node (.node (.leaf 2600811) (.leaf
  0)) (.node (.leaf 899523) (.leaf 0))))) (.node (.node (.node (.node (.leaf 315617) (.leaf
  461383)) (.node (.leaf 180566) (.leaf 0))) (.node (.node (.leaf 468120) (.leaf 0)) (.node (.leaf
  368505) (.leaf 0)))) (.node (.node (.node (.leaf 178202) (.leaf 0)) (.node (.leaf 63597) (.leaf
  0))) (.node (.node (.leaf 148520) (.leaf 0)) (.node (.leaf 255205) (.leaf 0)))))) (.node (.node
  (.node (.node (.node (.leaf 209404) (.leaf 202353)) (.node (.leaf 122187) (.leaf 0))) (.node
  (.node (.leaf 20134424) (.leaf 0)) (.node (.leaf 315671) (.leaf 0)))) (.node (.node (.node
  (.leaf 57608) (.leaf 11971195)) (.node (.leaf 28683) (.leaf 0))) (.node (.node (.leaf 119539)
  (.leaf 0)) (.node (.leaf 421568) (.leaf 0))))) (.node (.node (.node (.node (.leaf 271514) (.leaf
  1178852)) (.node (.leaf 419352) (.leaf 0))) (.node (.node (.leaf 235486) (.leaf 0)) (.node
  (.leaf 280606) (.leaf 0)))) (.node (.node (.node (.leaf 71188) (.leaf 0)) (.node (.leaf 72203)
  (.leaf 0))) (.node (.node (.leaf 182077) (.leaf 0)) (.node (.leaf 287603) (.leaf 0)))))))))

/-- Certificate definition `vCertSub11_6`. -/
def vCertSub11_6 : NatTree :=
  .node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 907879) (.leaf 553784))
  (.node (.leaf 107683) (.leaf 0))) (.node (.node (.leaf 116742) (.leaf 0)) (.node (.leaf 163482)
  (.leaf 0)))) (.node (.node (.node (.leaf 434456) (.leaf 1149051)) (.node (.leaf 57731) (.leaf
  0))) (.node (.node (.leaf 265597) (.leaf 0)) (.node (.leaf 81312) (.leaf 0))))) (.node (.node
  (.node (.node (.leaf 190265) (.leaf 462804)) (.node (.leaf 152709) (.leaf 0))) (.node (.node
  (.leaf 157766) (.leaf 0)) (.node (.leaf 399611) (.leaf 0)))) (.node (.node (.node (.leaf 97707)
  (.leaf 1075003)) (.node (.leaf 68320) (.leaf 0))) (.node (.node (.leaf 304035) (.leaf 0)) (.node
  (.leaf 2231231) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf 390905) (.leaf 254074))
  (.node (.leaf 1451750) (.leaf 0))) (.node (.node (.leaf 213544) (.leaf 0)) (.node (.leaf 96216)
  (.leaf 0)))) (.node (.node (.node (.leaf 815794) (.leaf 1770951)) (.node (.leaf 105656) (.leaf
  0))) (.node (.node (.leaf 423529) (.leaf 0)) (.node (.leaf 246212) (.leaf 0))))) (.node (.node
  (.node (.node (.leaf 797366) (.leaf 166096)) (.node (.leaf 74684) (.leaf 0))) (.node (.node
  (.leaf 150941) (.leaf 0)) (.node (.leaf 630093) (.leaf 0)))) (.node (.node (.node (.leaf 63132)
  (.leaf 0)) (.node (.leaf 160904) (.leaf 0))) (.node (.node (.leaf 45525) (.leaf 0)) (.node
  (.leaf 507809) (.leaf 0))))))) (.node (.node (.node (.node (.node (.node (.leaf 343642) (.leaf
  60336)) (.node (.leaf 565276) (.leaf 0))) (.node (.node (.leaf 3123608) (.leaf 0)) (.node (.leaf
  179667) (.leaf 0)))) (.node (.node (.node (.leaf 83890) (.leaf 915321)) (.node (.leaf 101523)
  (.leaf 0))) (.node (.node (.leaf 479912) (.leaf 0)) (.node (.leaf 283460) (.leaf 0))))) (.node
  (.node (.node (.node (.leaf 147517) (.leaf 564224)) (.node (.leaf 428692) (.leaf 0))) (.node
  (.node (.leaf 90066) (.leaf 0)) (.node (.leaf 613316) (.leaf 0)))) (.node (.node (.node (.leaf
  69309) (.leaf 0)) (.node (.leaf 151341) (.leaf 0))) (.node (.node (.leaf 202721) (.leaf 0))
  (.node (.leaf 73318) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf 139227) (.leaf
  83237)) (.node (.leaf 2132780) (.leaf 0))) (.node (.node (.leaf 282623) (.leaf 0)) (.node (.leaf
  922849) (.leaf 0)))) (.node (.node (.node (.leaf 61288) (.leaf 445489)) (.node (.leaf 47017)
  (.leaf 0))) (.node (.node (.leaf 85259) (.leaf 0)) (.node (.leaf 264749) (.leaf 0))))) (.node
  (.node (.node (.node (.leaf 108872) (.leaf 4174329)) (.node (.leaf 54266) (.leaf 0))) (.node
  (.node (.leaf 433935) (.leaf 0)) (.node (.leaf 601086) (.leaf 0)))) (.node (.node (.node (.leaf
  230806) (.leaf 0)) (.node (.leaf 87702) (.leaf 0))) (.node (.node (.leaf 181770) (.leaf 0))
  (.node (.leaf 188849) (.leaf 0)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf
  935018) (.leaf 266992)) (.node (.leaf 181107) (.leaf 0))) (.node (.node (.leaf 109597) (.leaf
  0)) (.node (.leaf 897084) (.leaf 0)))) (.node (.node (.node (.leaf 731477) (.leaf 132610))
  (.node (.leaf 37967) (.leaf 0))) (.node (.node (.leaf 233559) (.leaf 0)) (.node (.leaf 104642)
  (.leaf 0))))) (.node (.node (.node (.node (.leaf 87517) (.leaf 681919)) (.node (.leaf 36097)
  (.leaf 0))) (.node (.node (.leaf 83726) (.leaf 0)) (.node (.leaf 208865) (.leaf 0)))) (.node
  (.node (.node (.leaf 115731) (.leaf 3644195)) (.node (.leaf 548574) (.leaf 0))) (.node (.node
  (.leaf 514114) (.leaf 0)) (.node (.leaf 271902) (.leaf 0)))))) (.node (.node (.node (.node
  (.node (.leaf 190507) (.leaf 190373)) (.node (.leaf 131930) (.leaf 0))) (.node (.node (.leaf
  64402) (.leaf 0)) (.node (.leaf 3129316) (.leaf 0)))) (.node (.node (.node (.leaf 96405) (.leaf
  803489)) (.node (.leaf 551351) (.leaf 0))) (.node (.node (.leaf 219101) (.leaf 0)) (.node (.leaf
  135627) (.leaf 0))))) (.node (.node (.node (.node (.leaf 558253) (.leaf 237137)) (.node (.leaf
  84551) (.leaf 0))) (.node (.node (.leaf 271128) (.leaf 0)) (.node (.leaf 115124) (.leaf 0))))
  (.node (.node (.node (.leaf 111758) (.leaf 0)) (.node (.leaf 190016) (.leaf 0))) (.node (.node
  (.leaf 215612) (.leaf 0)) (.node (.leaf 977996) (.leaf 0))))))) (.node (.node (.node (.node
  (.node (.node (.leaf 229544) (.leaf 129014)) (.node (.leaf 160892) (.leaf 0))) (.node (.node
  (.leaf 259711) (.leaf 0)) (.node (.leaf 91239) (.leaf 0)))) (.node (.node (.node (.leaf 58232)
  (.leaf 689313)) (.node (.leaf 156391) (.leaf 0))) (.node (.node (.leaf 23217140) (.leaf 0))
  (.node (.leaf 826085) (.leaf 0))))) (.node (.node (.node (.node (.leaf 580857) (.leaf 556110))
  (.node (.leaf 84133) (.leaf 0))) (.node (.node (.leaf 336536) (.leaf 0)) (.node (.leaf 85005)
  (.leaf 0)))) (.node (.node (.node (.leaf 46022) (.leaf 0)) (.node (.leaf 267234) (.leaf 0)))
  (.node (.node (.leaf 37014) (.leaf 0)) (.node (.leaf 241966) (.leaf 0)))))) (.node (.node (.node
  (.node (.node (.leaf 153897) (.leaf 113223)) (.node (.leaf 72837) (.leaf 0))) (.node (.node
  (.leaf 3003370) (.leaf 0)) (.node (.leaf 239993) (.leaf 0)))) (.node (.node (.node (.leaf
  115768) (.leaf 5337299)) (.node (.leaf 177457) (.leaf 0))) (.node (.node (.leaf 593355) (.leaf
  0)) (.node (.leaf 984044) (.leaf 0))))) (.node (.node (.node (.node (.leaf 638983) (.leaf
  221915)) (.node (.leaf 173914) (.leaf 0))) (.node (.node (.leaf 755345) (.leaf 0)) (.node (.leaf
  361911) (.leaf 0)))) (.node (.node (.node (.leaf 121753) (.leaf 0)) (.node (.leaf 96052) (.leaf
  0))) (.node (.node (.leaf 353068) (.leaf 0)) (.node (.leaf 207083) (.leaf 0))))))))) (.node
  (.node (.node (.node (.node (.node (.node (.node (.leaf 387199) (.leaf 152757)) (.node (.leaf
  166166) (.leaf 0))) (.node (.node (.leaf 127057) (.leaf 0)) (.node (.leaf 248888) (.leaf 0))))
  (.node (.node (.node (.leaf 405741) (.leaf 167977)) (.node (.leaf 43939) (.leaf 0))) (.node
  (.node (.leaf 362048) (.leaf 0)) (.node (.leaf 277973) (.leaf 0))))) (.node (.node (.node (.node
  (.leaf 131983) (.leaf 3261807)) (.node (.leaf 53390) (.leaf 0))) (.node (.node (.leaf 50117)
  (.leaf 0)) (.node (.leaf 111151) (.leaf 0)))) (.node (.node (.node (.leaf 200282) (.leaf
  1094413)) (.node (.leaf 121736) (.leaf 0))) (.node (.node (.leaf 2034073) (.leaf 0)) (.node
  (.leaf 179394) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf 150079) (.leaf 428719))
  (.node (.leaf 300765) (.leaf 0))) (.node (.node (.leaf 453504) (.leaf 0)) (.node (.leaf 178244)
  (.leaf 0)))) (.node (.node (.node (.leaf 224653) (.leaf 680854)) (.node (.leaf 93508) (.leaf
  0))) (.node (.node (.leaf 1664245) (.leaf 0)) (.node (.leaf 101249) (.leaf 0))))) (.node (.node
  (.node (.node (.leaf 149790) (.leaf 416839)) (.node (.leaf 45798) (.leaf 0))) (.node (.node
  (.leaf 101837) (.leaf 0)) (.node (.leaf 236609) (.leaf 0)))) (.node (.node (.node (.leaf 52333)
  (.leaf 0)) (.node (.leaf 72867) (.leaf 0))) (.node (.node (.leaf 2997033) (.leaf 0)) (.node
  (.leaf 252414) (.leaf 0))))))) (.node (.node (.node (.node (.node (.node (.leaf 738293) (.leaf
  120514)) (.node (.leaf 78534) (.leaf 0))) (.node (.node (.leaf 1085564) (.leaf 0)) (.node (.leaf
  620777) (.leaf 0)))) (.node (.node (.node (.leaf 95741) (.leaf 564091)) (.node (.leaf 36114)
  (.leaf 0))) (.node (.node (.leaf 919192) (.leaf 0)) (.node (.leaf 755730) (.leaf 0))))) (.node
  (.node (.node (.node (.leaf 236797) (.leaf 464722)) (.node (.leaf 70854) (.leaf 0))) (.node
  (.node (.leaf 239336) (.leaf 0)) (.node (.leaf 1345941) (.leaf 0)))) (.node (.node (.node (.leaf
  91959) (.leaf 0)) (.node (.leaf 240386) (.leaf 0))) (.node (.node (.leaf 70321) (.leaf 0))
  (.node (.leaf 262588) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf 438993) (.leaf
  336039)) (.node (.leaf 112589) (.leaf 0))) (.node (.node (.leaf 265049) (.leaf 0)) (.node (.leaf
  1024775) (.leaf 0)))) (.node (.node (.node (.leaf 751941) (.leaf 978250)) (.node (.leaf 270194)
  (.leaf 0))) (.node (.node (.leaf 150575) (.leaf 0)) (.node (.leaf 248526) (.leaf 0))))) (.node
  (.node (.node (.node (.leaf 102220) (.leaf 727033)) (.node (.leaf 102379) (.leaf 0))) (.node
  (.node (.leaf 193001) (.leaf 0)) (.node (.leaf 950108) (.leaf 0)))) (.node (.node (.node (.leaf
  94956) (.leaf 0)) (.node (.leaf 86304) (.leaf 0))) (.node (.node (.leaf 205271) (.leaf 0))
  (.node (.leaf 57811) (.leaf 0)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf
  618280) (.leaf 189158)) (.node (.leaf 243104) (.leaf 0))) (.node (.node (.leaf 968178) (.leaf
  0)) (.node (.leaf 160353) (.leaf 0)))) (.node (.node (.node (.leaf 204012) (.leaf 236575))
  (.node (.leaf 53061) (.leaf 0))) (.node (.node (.leaf 655974) (.leaf 0)) (.node (.leaf 300710)
  (.leaf 0))))) (.node (.node (.node (.node (.leaf 91507) (.leaf 1238577)) (.node (.leaf 34629)
  (.leaf 0))) (.node (.node (.leaf 479314) (.leaf 0)) (.node (.leaf 351115) (.leaf 0)))) (.node
  (.node (.node (.leaf 201465) (.leaf 19160399)) (.node (.leaf 78466) (.leaf 0))) (.node (.node
  (.leaf 77902) (.leaf 0)) (.node (.leaf 91407) (.leaf 0)))))) (.node (.node (.node (.node (.node
  (.leaf 915422) (.leaf 722638)) (.node (.leaf 157518) (.leaf 0))) (.node (.node (.leaf 154464)
  (.leaf 0)) (.node (.leaf 467540) (.leaf 0)))) (.node (.node (.node (.leaf 73116) (.leaf 653537))
  (.node (.leaf 139967) (.leaf 0))) (.node (.node (.leaf 224478) (.leaf 0)) (.node (.leaf 1513905)
  (.leaf 0))))) (.node (.node (.node (.node (.leaf 63761) (.leaf 2560564)) (.node (.leaf 34740)
  (.leaf 0))) (.node (.node (.leaf 468282) (.leaf 0)) (.node (.leaf 103998) (.leaf 0)))) (.node
  (.node (.node (.leaf 865855) (.leaf 0)) (.node (.leaf 83752) (.leaf 0))) (.node (.node (.leaf
  88669) (.leaf 0)) (.node (.leaf 194255) (.leaf 0))))))) (.node (.node (.node (.node (.node
  (.node (.leaf 538195) (.leaf 67189)) (.node (.leaf 229407) (.leaf 0))) (.node (.node (.leaf
  119605) (.leaf 0)) (.node (.leaf 87669) (.leaf 0)))) (.node (.node (.node (.leaf 32519) (.leaf
  260876)) (.node (.leaf 534194) (.leaf 0))) (.node (.node (.leaf 2866949) (.leaf 0)) (.node
  (.leaf 1355807) (.leaf 0))))) (.node (.node (.node (.node (.leaf 353267) (.leaf 140335)) (.node
  (.leaf 85957) (.leaf 0))) (.node (.node (.leaf 128763) (.leaf 0)) (.node (.leaf 456904) (.leaf
  0)))) (.node (.node (.node (.leaf 69816) (.leaf 0)) (.node (.leaf 210549) (.leaf 0))) (.node
  (.node (.leaf 52480) (.leaf 0)) (.node (.leaf 248997) (.leaf 0)))))) (.node (.node (.node (.node
  (.node (.leaf 384943) (.leaf 331570)) (.node (.leaf 121529) (.leaf 0))) (.node (.node (.leaf
  362367) (.leaf 0)) (.node (.leaf 928640) (.leaf 0)))) (.node (.node (.node (.leaf 88925) (.leaf
  1540563)) (.node (.leaf 302103) (.leaf 0))) (.node (.node (.leaf 256118) (.leaf 0)) (.node
  (.leaf 4294108) (.leaf 0))))) (.node (.node (.node (.node (.leaf 232814) (.leaf 186505)) (.node
  (.leaf 4861602) (.leaf 0))) (.node (.node (.leaf 250558) (.leaf 0)) (.node (.leaf 58791) (.leaf
  0)))) (.node (.node (.node (.leaf 86864) (.leaf 0)) (.node (.leaf 69608) (.leaf 0))) (.node
  (.node (.leaf 100673) (.leaf 0)) (.node (.leaf 56565) (.leaf 0)))))))))

/-- Certificate definition `vCertSub11_7`. -/
def vCertSub11_7 : NatTree :=
  .node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 1804791) (.leaf 61154))
  (.node (.leaf 482518) (.leaf 0))) (.node (.node (.leaf 249915) (.leaf 0)) (.node (.leaf 58167)
  (.leaf 0)))) (.node (.node (.node (.leaf 585933) (.leaf 824627)) (.node (.leaf 39296) (.leaf
  0))) (.node (.node (.leaf 177681) (.leaf 0)) (.node (.leaf 232838) (.leaf 0))))) (.node (.node
  (.node (.node (.leaf 109222) (.leaf 744884)) (.node (.leaf 82031) (.leaf 0))) (.node (.node
  (.leaf 1679343) (.leaf 0)) (.node (.leaf 384043) (.leaf 0)))) (.node (.node (.node (.leaf
  114511) (.leaf 7707319)) (.node (.leaf 104303) (.leaf 0))) (.node (.node (.leaf 346949) (.leaf
  0)) (.node (.leaf 162928) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf 353281)
  (.leaf 123183)) (.node (.leaf 826552) (.leaf 0))) (.node (.node (.leaf 647991) (.leaf 0)) (.node
  (.leaf 132431) (.leaf 0)))) (.node (.node (.node (.leaf 37575) (.leaf 3286212)) (.node (.leaf
  46721) (.leaf 0))) (.node (.node (.leaf 476155) (.leaf 0)) (.node (.leaf 200006) (.leaf 0)))))
  (.node (.node (.node (.node (.leaf 111355) (.leaf 14245809)) (.node (.leaf 62617) (.leaf 0)))
  (.node (.node (.leaf 105085) (.leaf 0)) (.node (.leaf 246991) (.leaf 0)))) (.node (.node (.node
  (.leaf 754335) (.leaf 0)) (.node (.leaf 89316) (.leaf 0))) (.node (.node (.leaf 74049) (.leaf
  0)) (.node (.leaf 155412) (.leaf 0))))))) (.node (.node (.node (.node (.node (.node (.leaf
  387297) (.leaf 218043)) (.node (.leaf 524844) (.leaf 0))) (.node (.node (.leaf 797356) (.leaf
  0)) (.node (.leaf 167461) (.leaf 0)))) (.node (.node (.node (.leaf 333120) (.leaf 156804))
  (.node (.leaf 39287) (.leaf 0))) (.node (.node (.leaf 753176) (.leaf 0)) (.node (.leaf 640349)
  (.leaf 0))))) (.node (.node (.node (.node (.leaf 130382) (.leaf 323381)) (.node (.leaf 45910)
  (.leaf 0))) (.node (.node (.leaf 40286) (.leaf 0)) (.node (.leaf 237289) (.leaf 0)))) (.node
  (.node (.node (.leaf 125070) (.leaf 0)) (.node (.leaf 1399596) (.leaf 0))) (.node (.node (.leaf
  89440) (.leaf 0)) (.node (.leaf 135507) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf
  86111) (.leaf 55501)) (.node (.leaf 65549) (.leaf 0))) (.node (.node (.leaf 149508) (.leaf 0))
  (.node (.leaf 5754825) (.leaf 0)))) (.node (.node (.node (.leaf 393965) (.leaf 491354)) (.node
  (.leaf 313712) (.leaf 0))) (.node (.node (.leaf 400108) (.leaf 0)) (.node (.leaf 317433) (.leaf
  0))))) (.node (.node (.node (.node (.leaf 142296) (.leaf 832350)) (.node (.leaf 179970) (.leaf
  0))) (.node (.node (.leaf 158235) (.leaf 0)) (.node (.leaf 278465) (.leaf 0)))) (.node (.node
  (.node (.leaf 153247) (.leaf 0)) (.node (.leaf 349496) (.leaf 0))) (.node (.node (.leaf 364529)
  (.leaf 0)) (.node (.leaf 216452) (.leaf 0)))))))) (.node (.node (.node (.node (.node (.node
  (.node (.leaf 401029) (.leaf 94739)) (.node (.leaf 171000) (.leaf 0))) (.node (.node (.leaf
  174353) (.leaf 0)) (.node (.leaf 165153) (.leaf 0)))) (.node (.node (.node (.leaf 327302) (.leaf
  243245)) (.node (.leaf 226361) (.leaf 0))) (.node (.node (.leaf 1540808) (.leaf 0)) (.node
  (.leaf 1066635) (.leaf 0))))) (.node (.node (.node (.node (.leaf 2739906) (.leaf 397121)) (.node
  (.leaf 64006) (.leaf 0))) (.node (.node (.leaf 157866) (.leaf 0)) (.node (.leaf 181311) (.leaf
  0)))) (.node (.node (.node (.leaf 44605) (.leaf 5053966)) (.node (.leaf 53659) (.leaf 0)))
  (.node (.node (.leaf 63618) (.leaf 0)) (.node (.leaf 7754242) (.leaf 0)))))) (.node (.node
  (.node (.node (.node (.leaf 1825852) (.leaf 80783)) (.node (.leaf 137095) (.leaf 0))) (.node
  (.node (.leaf 130455) (.leaf 0)) (.node (.leaf 167923) (.leaf 0)))) (.node (.node (.node (.leaf
  224779) (.leaf 2473728)) (.node (.leaf 1812149) (.leaf 0))) (.node (.node (.leaf 117111) (.leaf
  0)) (.node (.leaf 636357) (.leaf 0))))) (.node (.node (.node (.node (.leaf 540128) (.leaf
  206459)) (.node (.leaf 67785) (.leaf 0))) (.node (.node (.leaf 673243) (.leaf 0)) (.node (.leaf
  339449) (.leaf 0)))) (.node (.node (.node (.leaf 71725) (.leaf 0)) (.node (.leaf 68559) (.leaf
  0))) (.node (.node (.leaf 57837) (.leaf 0)) (.node (.leaf 295409) (.leaf 0))))))) (.node (.node
  (.node (.node (.node (.node (.leaf 232987) (.leaf 255082)) (.node (.leaf 1340750) (.leaf 0)))
  (.node (.node (.leaf 513324) (.leaf 0)) (.node (.leaf 200148) (.leaf 0)))) (.node (.node (.node
  (.leaf 38866) (.leaf 445171)) (.node (.leaf 239868) (.leaf 0))) (.node (.node (.leaf 877369)
  (.leaf 0)) (.node (.leaf 187011) (.leaf 0))))) (.node (.node (.node (.node (.leaf 822731) (.leaf
  271335)) (.node (.leaf 71613) (.leaf 0))) (.node (.node (.leaf 98363) (.leaf 0)) (.node (.leaf
  108525) (.leaf 0)))) (.node (.node (.node (.leaf 55461) (.leaf 0)) (.node (.leaf 137694) (.leaf
  0))) (.node (.node (.leaf 1122022) (.leaf 0)) (.node (.leaf 149043) (.leaf 0)))))) (.node (.node
  (.node (.node (.node (.leaf 267729) (.leaf 370503)) (.node (.leaf 119728) (.leaf 0))) (.node
  (.node (.leaf 210928) (.leaf 0)) (.node (.leaf 992283) (.leaf 0)))) (.node (.node (.node (.leaf
  110788) (.leaf 720949)) (.node (.leaf 75309) (.leaf 0))) (.node (.node (.leaf 465424) (.leaf 0))
  (.node (.leaf 1136301) (.leaf 0))))) (.node (.node (.node (.node (.leaf 137186) (.leaf 255397))
  (.node (.leaf 92749) (.leaf 0))) (.node (.node (.leaf 503836) (.leaf 0)) (.node (.leaf 70586)
  (.leaf 0)))) (.node (.node (.node (.leaf 156925) (.leaf 0)) (.node (.leaf 181743) (.leaf 0)))
  (.node (.node (.leaf 314941) (.leaf 0)) (.node (.leaf 35294) (.leaf 0))))))))) (.node (.node
  (.node (.node (.node (.node (.node (.node (.leaf 647716) (.leaf 340290)) (.node (.leaf 128934)
  (.leaf 0))) (.node (.node (.leaf 129892) (.leaf 0)) (.node (.leaf 234245) (.leaf 0)))) (.node
  (.node (.node (.leaf 402997) (.leaf 178742)) (.node (.leaf 662023) (.leaf 0))) (.node (.node
  (.leaf 148427) (.leaf 0)) (.node (.leaf 190292) (.leaf 0))))) (.node (.node (.node (.node (.leaf
  159856) (.leaf 650411)) (.node (.leaf 200832) (.leaf 0))) (.node (.node (.leaf 177084) (.leaf
  0)) (.node (.leaf 258273) (.leaf 0)))) (.node (.node (.node (.leaf 44892) (.leaf 2049858))
  (.node (.leaf 56821) (.leaf 0))) (.node (.node (.leaf 955034) (.leaf 0)) (.node (.leaf 243384)
  (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf 232057) (.leaf 394559)) (.node (.leaf
  248784) (.leaf 0))) (.node (.node (.leaf 378513) (.leaf 0)) (.node (.leaf 150857) (.leaf 0))))
  (.node (.node (.node (.leaf 78990) (.leaf 707525)) (.node (.leaf 325230) (.leaf 0))) (.node
  (.node (.leaf 846176) (.leaf 0)) (.node (.leaf 148009) (.leaf 0))))) (.node (.node (.node (.node
  (.leaf 70633) (.leaf 360775)) (.node (.leaf 181728) (.leaf 0))) (.node (.node (.leaf 278231)
  (.leaf 0)) (.node (.leaf 179551) (.leaf 0)))) (.node (.node (.node (.leaf 66446) (.leaf 0))
  (.node (.leaf 96622) (.leaf 0))) (.node (.node (.leaf 68186) (.leaf 0)) (.node (.leaf 230054)
  (.leaf 0))))))) (.node (.node (.node (.node (.node (.node (.leaf 178433) (.leaf 11491137))
  (.node (.leaf 163734) (.leaf 0))) (.node (.node (.leaf 284913) (.leaf 0)) (.node (.leaf 219581)
  (.leaf 0)))) (.node (.node (.node (.leaf 2060818) (.leaf 128143)) (.node (.leaf 24626) (.leaf
  0))) (.node (.node (.leaf 745641) (.leaf 0)) (.node (.leaf 125843) (.leaf 0))))) (.node (.node
  (.node (.node (.leaf 259764) (.leaf 283913)) (.node (.leaf 43736) (.leaf 0))) (.node (.node
  (.leaf 267660) (.leaf 0)) (.node (.leaf 290250) (.leaf 0)))) (.node (.node (.node (.leaf 237516)
  (.leaf 0)) (.node (.leaf 634918) (.leaf 0))) (.node (.node (.leaf 204122) (.leaf 0)) (.node
  (.leaf 146123) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf 98779) (.leaf 874863))
  (.node (.leaf 94440) (.leaf 0))) (.node (.node (.leaf 65111) (.leaf 0)) (.node (.leaf 839519)
  (.leaf 0)))) (.node (.node (.node (.leaf 666542) (.leaf 590336)) (.node (.leaf 76772) (.leaf
  0))) (.node (.node (.leaf 935617) (.leaf 0)) (.node (.leaf 1994499) (.leaf 0))))) (.node (.node
  (.node (.node (.leaf 126420) (.leaf 1230340)) (.node (.leaf 51009) (.leaf 0))) (.node (.node
  (.leaf 496080) (.leaf 0)) (.node (.leaf 222537) (.leaf 0)))) (.node (.node (.node (.leaf 148411)
  (.leaf 0)) (.node (.leaf 264333) (.leaf 0))) (.node (.node (.leaf 244836) (.leaf 0)) (.node
  (.leaf 440910) (.leaf 0)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 199407)
  (.leaf 54136)) (.node (.leaf 70167) (.leaf 0))) (.node (.node (.leaf 251353) (.leaf 0)) (.node
  (.leaf 55481) (.leaf 0)))) (.node (.node (.node (.leaf 120704) (.leaf 320674)) (.node (.leaf
  58493) (.leaf 0))) (.node (.node (.leaf 10249946) (.leaf 0)) (.node (.leaf 737925) (.leaf 0)))))
  (.node (.node (.node (.node (.leaf 176916) (.leaf 892972)) (.node (.leaf 358609) (.leaf 0)))
  (.node (.node (.leaf 111970) (.leaf 0)) (.node (.leaf 344483) (.leaf 0)))) (.node (.node (.node
  (.leaf 85812) (.leaf 0)) (.node (.leaf 219394) (.leaf 0))) (.node (.node (.leaf 86199) (.leaf
  0)) (.node (.leaf 229119) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf 88978) (.leaf
  108018)) (.node (.leaf 75971) (.leaf 0))) (.node (.node (.leaf 1124012) (.leaf 0)) (.node (.leaf
  318645) (.leaf 0)))) (.node (.node (.node (.leaf 72139) (.leaf 5916409)) (.node (.leaf 594129)
  (.leaf 0))) (.node (.node (.leaf 449535) (.leaf 0)) (.node (.leaf 840099) (.leaf 0))))) (.node
  (.node (.node (.node (.leaf 167311) (.leaf 456163)) (.node (.leaf 79794) (.leaf 0))) (.node
  (.node (.leaf 2330608) (.leaf 0)) (.node (.leaf 167497) (.leaf 0)))) (.node (.node (.node (.leaf
  98552) (.leaf 0)) (.node (.leaf 62260) (.leaf 0))) (.node (.node (.leaf 154313) (.leaf 0))
  (.node (.leaf 193796) (.leaf 0))))))) (.node (.node (.node (.node (.node (.node (.leaf 489827)
  (.leaf 64628)) (.node (.leaf 545894) (.leaf 0))) (.node (.node (.leaf 324866) (.leaf 0)) (.node
  (.leaf 1152263) (.leaf 0)))) (.node (.node (.node (.leaf 41409) (.leaf 594585)) (.node (.leaf
  108510) (.leaf 0))) (.node (.node (.leaf 477604) (.leaf 0)) (.node (.leaf 362260) (.leaf 0)))))
  (.node (.node (.node (.node (.leaf 182480) (.leaf 410362)) (.node (.leaf 186967) (.leaf 0)))
  (.node (.node (.leaf 45530) (.leaf 0)) (.node (.leaf 669477) (.leaf 0)))) (.node (.node (.node
  (.leaf 177628) (.leaf 0)) (.node (.leaf 145911) (.leaf 0))) (.node (.node (.leaf 38241) (.leaf
  0)) (.node (.leaf 368702) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf 199082)
  (.leaf 388528)) (.node (.leaf 206996) (.leaf 0))) (.node (.node (.leaf 290836) (.leaf 0)) (.node
  (.leaf 1792153) (.leaf 0)))) (.node (.node (.node (.leaf 134141) (.leaf 1682651)) (.node (.leaf
  40069) (.leaf 0))) (.node (.node (.leaf 154460) (.leaf 0)) (.node (.leaf 423368) (.leaf 0)))))
  (.node (.node (.node (.node (.leaf 142245) (.leaf 707263)) (.node (.leaf 90358) (.leaf 0)))
  (.node (.node (.leaf 248129) (.leaf 0)) (.node (.leaf 460962) (.leaf 0)))) (.node (.node (.node
  (.leaf 79667) (.leaf 0)) (.node (.leaf 66016) (.leaf 0))) (.node (.node (.leaf 163348) (.leaf
  0)) (.node (.leaf 75744) (.leaf 0)))))))))

/-- Certificate definition `vCertTree11`. -/
def vCertTree11 : NatTree :=
  .node
    (.node (.node vCertSub11_0 vCertSub11_1) (.node vCertSub11_2 vCertSub11_3))
    (.node (.node vCertSub11_4 vCertSub11_5) (.node vCertSub11_6 vCertSub11_7))

end Papers.arxiv_2110_07264
