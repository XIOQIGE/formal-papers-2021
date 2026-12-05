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
public import Papers.arxiv_2110_07264.CertTree00
public import Papers.arxiv_2110_07264.CertTree10
public import Papers.arxiv_2110_07264.CertTree01
public import Papers.arxiv_2110_07264.CertTree11

/-!
# Rational grid and state-transition definitions for Theorem 1.1
-/

@[expose] public section

namespace Papers.arxiv_2110_07264

/-- Certificate definition `yLoTree`. -/
def yLoTree : NatTree :=
  .node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 0) (.leaf 268435456))
  (.node (.leaf 48685805) (.leaf 0))) (.node (.node (.leaf 8830084) (.leaf 0)) (.node (.leaf
  132164709) (.leaf 0)))) (.node (.node (.node (.leaf 1601501) (.leaf 0)) (.node (.leaf 84351329)
  (.leaf 0))) (.node (.node (.leaf 23970549) (.leaf 0)) (.node (.leaf 193199318) (.leaf 0)))))
  (.node (.node (.node (.node (.leaf 290462) (.leaf 0)) (.node (.leaf 65071547) (.leaf 0))) (.node
  (.node (.leaf 15298695) (.leaf 0)) (.node (.leaf 160966183) (.leaf 0)))) (.node (.node (.node
  (.leaf 4347508) (.leaf 0)) (.node (.leaf 106669976) (.leaf 0))) (.node (.node (.leaf 35040320)
  (.leaf 0)) (.node (.leaf 228983966) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf
  52680) (.leaf 0)) (.node (.leaf 56526304) (.leaf 0))) (.node (.node (.leaf 11801945) (.leaf 0))
  (.node (.leaf 146144170) (.leaf 0)))) (.node (.node (.node (.leaf 2774705) (.leaf 0)) (.node
  (.leaf 95122053) (.leaf 0))) (.node (.node (.leaf 29194237) (.leaf 0)) (.node (.leaf 210640394)
  (.leaf 0))))) (.node (.node (.node (.node (.leaf 788502) (.leaf 0)) (.node (.leaf 74340439)
  (.leaf 0))) (.node (.node (.leaf 19346601) (.leaf 0)) (.node (.leaf 176646190) (.leaf 0))))
  (.node (.node (.node (.leaf 6355219) (.leaf 0)) (.node (.leaf 119012023) (.leaf 0))) (.node
  (.node (.leaf 41530538) (.leaf 0)) (.node (.leaf 248244311) (.leaf 0))))))) (.node (.node (.node
  (.node (.node (.node (.leaf 9554) (.leaf 0)) (.node (.leaf 52519166) (.leaf 0))) (.node (.node
  (.leaf 10252105) (.leaf 0)) (.node (.leaf 139050099) (.leaf 0)))) (.node (.node (.node (.leaf
  2140504) (.leaf 0)) (.node (.leaf 89640616) (.leaf 0))) (.node (.node (.leaf 26505987) (.leaf
  0)) (.node (.leaf 201807947) (.leaf 0))))) (.node (.node (.node (.node (.leaf 503244) (.leaf 0))
  (.node (.leaf 69614377) (.leaf 0))) (.node (.node (.leaf 17252168) (.leaf 0)) (.node (.leaf
  168697985) (.leaf 0)))) (.node (.node (.node (.leaf 5294922) (.leaf 0)) (.node (.leaf 112740693)
  (.leaf 0))) (.node (.node (.leaf 38203587) (.leaf 0)) (.node (.leaf 238498659) (.leaf 0))))))
  (.node (.node (.node (.node (.node (.leaf 143009) (.leaf 0)) (.node (.leaf 60709637) (.leaf 0)))
  (.node (.node (.leaf 13483033) (.leaf 0)) (.node (.leaf 153448885) (.leaf 0)))) (.node (.node
  (.node (.leaf 3508869) (.leaf 0)) (.node (.leaf 100797797) (.leaf 0))) (.node (.node (.leaf
  32038100) (.leaf 0)) (.node (.leaf 219698470) (.leaf 0))))) (.node (.node (.node (.node (.leaf
  1152638) (.leaf 0)) (.node (.leaf 79252008) (.leaf 0))) (.node (.node (.leaf 21585063) (.leaf
  0)) (.node (.leaf 184812681) (.leaf 0)))) (.node (.node (.node (.leaf 7532342) (.leaf 0)) (.node
  (.leaf 125486019) (.leaf 0))) (.node (.node (.leaf 45023762) (.leaf 0)) (.node (.leaf 258222666)
  (.leaf 0)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 1732) (.leaf 0)) (.node
  (.leaf 50580917) (.leaf 0))) (.node (.node (.leaf 9525336) (.leaf 0)) (.node (.leaf 135581442)
  (.leaf 0)))) (.node (.node (.node (.leaf 1859411) (.leaf 0)) (.node (.leaf 86972089) (.leaf 0)))
  (.node (.node (.leaf 25219344) (.leaf 0)) (.node (.leaf 197475769) (.leaf 0))))) (.node (.node
  (.node (.node (.leaf 388220) (.leaf 0)) (.node (.leaf 67320202) (.leaf 0))) (.node (.node (.leaf
  16258007) (.leaf 0)) (.node (.leaf 164805152) (.leaf 0)))) (.node (.node (.node (.leaf 4807358)
  (.leaf 0)) (.node (.leaf 109680387) (.leaf 0))) (.node (.node (.leaf 36601657) (.leaf 0)) (.node
  (.leaf 233712552) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf 91272) (.leaf 0))
  (.node (.leaf 58595797) (.leaf 0))) (.node (.node (.leaf 12625873) (.leaf 0)) (.node (.leaf
  149770075) (.leaf 0)))) (.node (.node (.node (.leaf 3129004) (.leaf 0)) (.node (.leaf 97935503)
  (.leaf 0))) (.node (.node (.leaf 30596544) (.leaf 0)) (.node (.leaf 215141116) (.leaf 0)))))
  (.node (.node (.node (.node (.leaf 960333) (.leaf 0)) (.node (.leaf 76772894) (.leaf 0))) (.node
  (.node (.leaf 20447639) (.leaf 0)) (.node (.leaf 180702033) (.leaf 0)))) (.node (.node (.node
  (.leaf 6928937) (.leaf 0)) (.node (.leaf 122223560) (.leaf 0))) (.node (.node (.leaf 43256206)
  (.leaf 0)) (.node (.leaf 253204292) (.leaf 0))))))) (.node (.node (.node (.node (.node (.node
  (.leaf 25937) (.leaf 0)) (.node (.leaf 54500861) (.leaf 0))) (.node (.node (.leaf 11010831)
  (.leaf 0)) (.node (.leaf 142570926) (.leaf 0)))) (.node (.node (.node (.leaf 2445401) (.leaf 0))
  (.node (.leaf 92357180) (.leaf 0))) (.node (.node (.leaf 27830834) (.leaf 0)) (.node (.leaf
  206196080) (.leaf 0))))) (.node (.node (.node (.node (.leaf 636399) (.leaf 0)) (.node (.leaf
  71954361) (.leaf 0))) (.node (.node (.leaf 18281571) (.leaf 0)) (.node (.leaf 172644919) (.leaf
  0)))) (.node (.node (.node (.leaf 5810710) (.leaf 0)) (.node (.leaf 115851152) (.leaf 0)))
  (.node (.node (.leaf 39846439) (.leaf 0)) (.node (.leaf 243342506) (.leaf 0)))))) (.node (.node
  (.node (.node (.node (.leaf 209052) (.leaf 0)) (.node (.leaf 62868123) (.leaf 0))) (.node (.node
  (.leaf 14373838) (.leaf 0)) (.node (.leaf 157180841) (.leaf 0)))) (.node (.node (.node (.leaf
  3914856) (.leaf 0)) (.node (.leaf 103709200) (.leaf 0))) (.node (.node (.leaf 33519246) (.leaf
  0)) (.node (.leaf 224312679) (.leaf 0))))) (.node (.node (.node (.node (.leaf 1366131) (.leaf
  0)) (.node (.leaf 81778060) (.leaf 0))) (.node (.node (.leaf 22759243) (.leaf 0)) (.node (.leaf
  188978365) (.leaf 0)))) (.node (.node (.node (.leaf 8165904) (.leaf 0)) (.node (.leaf 128799651)
  (.leaf 0))) (.node (.node (.leaf 46833524) (.leaf 0)) (.node (.leaf 263299649) (.leaf 0)))))))))
  (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 314) (.leaf 0)) (.node (.leaf
  49627988) (.leaf 0))) (.node (.node (.leaf 9173798) (.leaf 0)) (.node (.leaf 133866601) (.leaf
  0)))) (.node (.node (.node (.leaf 1727598) (.leaf 0)) (.node (.leaf 85655755) (.leaf 0))) (.node
  (.node (.leaf 24590238) (.leaf 0)) (.node (.leaf 195330592) (.leaf 0))))) (.node (.node (.node
  (.node (.leaf 337239) (.leaf 0)) (.node (.leaf 66190202) (.leaf 0))) (.node (.node (.leaf
  15774020) (.leaf 0)) (.node (.leaf 162878949) (.leaf 0)))) (.node (.node (.node (.leaf 4574001)
  (.leaf 0)) (.node (.leaf 108168961) (.leaf 0))) (.node (.node (.leaf 35815935) (.leaf 0)) (.node
  (.leaf 231341083) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf 70411) (.leaf 0))
  (.node (.leaf 57555525) (.leaf 0))) (.node (.node (.leaf 12209781) (.leaf 0)) (.node (.leaf
  147950525) (.leaf 0)))) (.node (.node (.node (.leaf 2948694) (.leaf 0)) (.node (.leaf 96522689)
  (.leaf 0))) (.node (.node (.leaf 29890506) (.leaf 0)) (.node (.leaf 212883690) (.leaf 0)))))
  (.node (.node (.node (.node (.leaf 871904) (.leaf 0)) (.node (.leaf 75550851) (.leaf 0))) (.node
  (.node (.leaf 19892595) (.leaf 0)) (.node (.leaf 178667276) (.leaf 0)))) (.node (.node (.node
  (.leaf 6638397) (.leaf 0)) (.node (.leaf 120611442) (.leaf 0))) (.node (.node (.leaf 42388155)
  (.leaf 0)) (.node (.leaf 250717016) (.leaf 0))))))) (.node (.node (.node (.node (.node (.node
  (.leaf 16554) (.leaf 0)) (.node (.leaf 53504564) (.leaf 0))) (.node (.node (.leaf 10627447)
  (.leaf 0)) (.node (.leaf 140803976) (.leaf 0)))) (.node (.node (.node (.leaf 2289939) (.leaf 0))
  (.node (.leaf 90992876) (.leaf 0))) (.node (.node (.leaf 27163612) (.leaf 0)) (.node (.leaf
  203995005) (.leaf 0))))) (.node (.node (.node (.node (.leaf 567503) (.leaf 0)) (.node (.leaf
  70778625) (.leaf 0))) (.node (.node (.leaf 17762440) (.leaf 0)) (.node (.leaf 170664675) (.leaf
  0)))) (.node (.node (.node (.leaf 5549257) (.leaf 0)) (.node (.leaf 114289637) (.leaf 0)))
  (.node (.node (.leaf 39019877) (.leaf 0)) (.node (.leaf 240913351) (.leaf 0)))))) (.node (.node
  (.node (.node (.node (.leaf 174174) (.leaf 0)) (.node (.leaf 61783281) (.leaf 0))) (.node (.node
  (.leaf 13924204) (.leaf 0)) (.node (.leaf 155308204) (.leaf 0)))) (.node (.node (.node (.leaf
  3708563) (.leaf 0)) (.node (.leaf 102247344) (.leaf 0))) (.node (.node (.leaf 32773703) (.leaf
  0)) (.node (.leaf 221998453) (.leaf 0))))) (.node (.node (.node (.node (.leaf 1256692) (.leaf
  0)) (.node (.leaf 80509149) (.leaf 0))) (.node (.node (.leaf 22167535) (.leaf 0)) (.node (.leaf
  186888629) (.leaf 0)))) (.node (.node (.node (.leaf 7845324) (.leaf 0)) (.node (.leaf 127136423)
  (.leaf 0))) (.node (.node (.leaf 45923348) (.leaf 0)) (.node (.leaf 260753818) (.leaf 0))))))))
  (.node (.node (.node (.node (.node (.node (.node (.leaf 4704) (.leaf 0)) (.node (.leaf 51544630)
  (.leaf 0))) (.node (.node (.leaf 9884753) (.leaf 0)) (.node (.leaf 137309264) (.leaf 0))))
  (.node (.node (.node (.leaf 1997020) (.leaf 0)) (.node (.leaf 88300365) (.leaf 0))) (.node
  (.node (.leaf 25857912) (.leaf 0)) (.node (.leaf 199634878) (.leaf 0))))) (.node (.node (.node
  (.node (.leaf 443519) (.leaf 0)) (.node (.leaf 68461581) (.leaf 0))) (.node (.node (.leaf
  16750707) (.leaf 0)) (.node (.leaf 166744821) (.leaf 0)))) (.node (.node (.node (.leaf 5047643)
  (.leaf 0)) (.node (.leaf 111204287) (.leaf 0))) (.node (.node (.leaf 37397527) (.leaf 0)) (.node
  (.leaf 236098402) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf 115422) (.leaf 0))
  (.node (.leaf 59647155) (.leaf 0))) (.node (.node (.leaf 13050273) (.leaf 0)) (.node (.leaf
  151602852) (.leaf 0)))) (.node (.node (.node (.leaf 3315705) (.leaf 0)) (.node (.leaf 99360528)
  (.leaf 0))) (.node (.node (.leaf 31312395) (.leaf 0)) (.node (.leaf 217412700) (.leaf 0)))))
  (.node (.node (.node (.node (.leaf 1053881) (.leaf 0)) (.node (.leaf 78006601) (.leaf 0)))
  (.node (.node (.leaf 21011779) (.leaf 0)) (.node (.leaf 182750492) (.leaf 0)))) (.node (.node
  (.node (.leaf 7226899) (.leaf 0)) (.node (.leaf 123848409) (.leaf 0))) (.node (.node (.leaf
  44134728) (.leaf 0)) (.node (.leaf 255706166) (.leaf 0))))))) (.node (.node (.node (.node (.node
  (.node (.leaf 37915) (.leaf 0)) (.node (.leaf 55508095) (.leaf 0))) (.node (.node (.leaf
  11402313) (.leaf 0)) (.node (.leaf 144350981) (.leaf 0)))) (.node (.node (.node (.leaf 2606965)
  (.leaf 0)) (.node (.leaf 93733561) (.leaf 0))) (.node (.node (.leaf 28507694) (.leaf 0)) (.node
  (.leaf 208411200) (.leaf 0))))) (.node (.node (.node (.node (.leaf 710032) (.leaf 0)) (.node
  (.leaf 73141620) (.leaf 0))) (.node (.node (.leaf 18809609) (.leaf 0)) (.node (.leaf 174638748)
  (.leaf 0)))) (.node (.node (.node (.leaf 6079344) (.leaf 0)) (.node (.leaf 117425270) (.leaf
  0))) (.node (.node (.leaf 40683312) (.leaf 0)) (.node (.leaf 245786150) (.leaf 0)))))) (.node
  (.node (.node (.node (.node (.leaf 247773) (.leaf 0)) (.node (.leaf 63964199) (.leaf 0))) (.node
  (.node (.leaf 14831985) (.leaf 0)) (.node (.leaf 159066823) (.leaf 0)))) (.node (.node (.node
  (.leaf 4127815) (.leaf 0)) (.node (.leaf 105183400) (.leaf 0))) (.node (.node (.leaf 34274771)
  (.leaf 0)) (.node (.leaf 226641173) (.leaf 0))))) (.node (.node (.node (.node (.leaf 1481039)
  (.leaf 0)) (.node (.leaf 83058775) (.leaf 0))) (.node (.node (.leaf 23360233) (.leaf 0)) (.node
  (.leaf 191081919) (.leaf 0)))) (.node (.node (.node (.leaf 8494138) (.leaf 0)) (.node (.leaf
  130475736) (.leaf 0))) (.node (.node (.leaf 47754330) (.leaf 0)) (.node (.leaf 265860186) (.leaf
  0)))))))))

/-- Certificate definition `yHiTree`. -/
def yHiTree : NatTree :=
  .node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 0) (.leaf 268435456))
  (.node (.leaf 48685806) (.leaf 0))) (.node (.node (.leaf 8830085) (.leaf 0)) (.node (.leaf
  132164710) (.leaf 0)))) (.node (.node (.node (.leaf 1601502) (.leaf 0)) (.node (.leaf 84351330)
  (.leaf 0))) (.node (.node (.leaf 23970550) (.leaf 0)) (.node (.leaf 193199319) (.leaf 0)))))
  (.node (.node (.node (.node (.leaf 290463) (.leaf 0)) (.node (.leaf 65071548) (.leaf 0))) (.node
  (.node (.leaf 15298696) (.leaf 0)) (.node (.leaf 160966184) (.leaf 0)))) (.node (.node (.node
  (.leaf 4347509) (.leaf 0)) (.node (.leaf 106669977) (.leaf 0))) (.node (.node (.leaf 35040321)
  (.leaf 0)) (.node (.leaf 228983967) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf
  52681) (.leaf 0)) (.node (.leaf 56526305) (.leaf 0))) (.node (.node (.leaf 11801946) (.leaf 0))
  (.node (.leaf 146144171) (.leaf 0)))) (.node (.node (.node (.leaf 2774706) (.leaf 0)) (.node
  (.leaf 95122054) (.leaf 0))) (.node (.node (.leaf 29194238) (.leaf 0)) (.node (.leaf 210640395)
  (.leaf 0))))) (.node (.node (.node (.node (.leaf 788503) (.leaf 0)) (.node (.leaf 74340440)
  (.leaf 0))) (.node (.node (.leaf 19346602) (.leaf 0)) (.node (.leaf 176646191) (.leaf 0))))
  (.node (.node (.node (.leaf 6355220) (.leaf 0)) (.node (.leaf 119012024) (.leaf 0))) (.node
  (.node (.leaf 41530539) (.leaf 0)) (.node (.leaf 248244312) (.leaf 0))))))) (.node (.node (.node
  (.node (.node (.node (.leaf 9555) (.leaf 0)) (.node (.leaf 52519167) (.leaf 0))) (.node (.node
  (.leaf 10252106) (.leaf 0)) (.node (.leaf 139050100) (.leaf 0)))) (.node (.node (.node (.leaf
  2140505) (.leaf 0)) (.node (.leaf 89640617) (.leaf 0))) (.node (.node (.leaf 26505988) (.leaf
  0)) (.node (.leaf 201807948) (.leaf 0))))) (.node (.node (.node (.node (.leaf 503245) (.leaf 0))
  (.node (.leaf 69614378) (.leaf 0))) (.node (.node (.leaf 17252169) (.leaf 0)) (.node (.leaf
  168697986) (.leaf 0)))) (.node (.node (.node (.leaf 5294923) (.leaf 0)) (.node (.leaf 112740694)
  (.leaf 0))) (.node (.node (.leaf 38203588) (.leaf 0)) (.node (.leaf 238498660) (.leaf 0))))))
  (.node (.node (.node (.node (.node (.leaf 143010) (.leaf 0)) (.node (.leaf 60709638) (.leaf 0)))
  (.node (.node (.leaf 13483034) (.leaf 0)) (.node (.leaf 153448886) (.leaf 0)))) (.node (.node
  (.node (.leaf 3508870) (.leaf 0)) (.node (.leaf 100797798) (.leaf 0))) (.node (.node (.leaf
  32038101) (.leaf 0)) (.node (.leaf 219698471) (.leaf 0))))) (.node (.node (.node (.node (.leaf
  1152639) (.leaf 0)) (.node (.leaf 79252009) (.leaf 0))) (.node (.node (.leaf 21585064) (.leaf
  0)) (.node (.leaf 184812682) (.leaf 0)))) (.node (.node (.node (.leaf 7532343) (.leaf 0)) (.node
  (.leaf 125486020) (.leaf 0))) (.node (.node (.leaf 45023763) (.leaf 0)) (.node (.leaf 258222667)
  (.leaf 0)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 1733) (.leaf 0)) (.node
  (.leaf 50580918) (.leaf 0))) (.node (.node (.leaf 9525337) (.leaf 0)) (.node (.leaf 135581443)
  (.leaf 0)))) (.node (.node (.node (.leaf 1859412) (.leaf 0)) (.node (.leaf 86972090) (.leaf 0)))
  (.node (.node (.leaf 25219345) (.leaf 0)) (.node (.leaf 197475770) (.leaf 0))))) (.node (.node
  (.node (.node (.leaf 388221) (.leaf 0)) (.node (.leaf 67320203) (.leaf 0))) (.node (.node (.leaf
  16258008) (.leaf 0)) (.node (.leaf 164805153) (.leaf 0)))) (.node (.node (.node (.leaf 4807359)
  (.leaf 0)) (.node (.leaf 109680388) (.leaf 0))) (.node (.node (.leaf 36601658) (.leaf 0)) (.node
  (.leaf 233712553) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf 91273) (.leaf 0))
  (.node (.leaf 58595798) (.leaf 0))) (.node (.node (.leaf 12625874) (.leaf 0)) (.node (.leaf
  149770076) (.leaf 0)))) (.node (.node (.node (.leaf 3129005) (.leaf 0)) (.node (.leaf 97935504)
  (.leaf 0))) (.node (.node (.leaf 30596545) (.leaf 0)) (.node (.leaf 215141117) (.leaf 0)))))
  (.node (.node (.node (.node (.leaf 960334) (.leaf 0)) (.node (.leaf 76772895) (.leaf 0))) (.node
  (.node (.leaf 20447640) (.leaf 0)) (.node (.leaf 180702034) (.leaf 0)))) (.node (.node (.node
  (.leaf 6928938) (.leaf 0)) (.node (.leaf 122223561) (.leaf 0))) (.node (.node (.leaf 43256207)
  (.leaf 0)) (.node (.leaf 253204293) (.leaf 0))))))) (.node (.node (.node (.node (.node (.node
  (.leaf 25938) (.leaf 0)) (.node (.leaf 54500862) (.leaf 0))) (.node (.node (.leaf 11010832)
  (.leaf 0)) (.node (.leaf 142570927) (.leaf 0)))) (.node (.node (.node (.leaf 2445402) (.leaf 0))
  (.node (.leaf 92357181) (.leaf 0))) (.node (.node (.leaf 27830835) (.leaf 0)) (.node (.leaf
  206196081) (.leaf 0))))) (.node (.node (.node (.node (.leaf 636400) (.leaf 0)) (.node (.leaf
  71954362) (.leaf 0))) (.node (.node (.leaf 18281572) (.leaf 0)) (.node (.leaf 172644920) (.leaf
  0)))) (.node (.node (.node (.leaf 5810711) (.leaf 0)) (.node (.leaf 115851153) (.leaf 0)))
  (.node (.node (.leaf 39846440) (.leaf 0)) (.node (.leaf 243342507) (.leaf 0)))))) (.node (.node
  (.node (.node (.node (.leaf 209053) (.leaf 0)) (.node (.leaf 62868124) (.leaf 0))) (.node (.node
  (.leaf 14373839) (.leaf 0)) (.node (.leaf 157180842) (.leaf 0)))) (.node (.node (.node (.leaf
  3914857) (.leaf 0)) (.node (.leaf 103709201) (.leaf 0))) (.node (.node (.leaf 33519247) (.leaf
  0)) (.node (.leaf 224312680) (.leaf 0))))) (.node (.node (.node (.node (.leaf 1366132) (.leaf
  0)) (.node (.leaf 81778061) (.leaf 0))) (.node (.node (.leaf 22759244) (.leaf 0)) (.node (.leaf
  188978366) (.leaf 0)))) (.node (.node (.node (.leaf 8165905) (.leaf 0)) (.node (.leaf 128799652)
  (.leaf 0))) (.node (.node (.leaf 46833525) (.leaf 0)) (.node (.leaf 263299650) (.leaf 0)))))))))
  (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 315) (.leaf 0)) (.node (.leaf
  49627989) (.leaf 0))) (.node (.node (.leaf 9173799) (.leaf 0)) (.node (.leaf 133866602) (.leaf
  0)))) (.node (.node (.node (.leaf 1727599) (.leaf 0)) (.node (.leaf 85655756) (.leaf 0))) (.node
  (.node (.leaf 24590239) (.leaf 0)) (.node (.leaf 195330593) (.leaf 0))))) (.node (.node (.node
  (.node (.leaf 337240) (.leaf 0)) (.node (.leaf 66190203) (.leaf 0))) (.node (.node (.leaf
  15774021) (.leaf 0)) (.node (.leaf 162878950) (.leaf 0)))) (.node (.node (.node (.leaf 4574002)
  (.leaf 0)) (.node (.leaf 108168962) (.leaf 0))) (.node (.node (.leaf 35815936) (.leaf 0)) (.node
  (.leaf 231341084) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf 70412) (.leaf 0))
  (.node (.leaf 57555526) (.leaf 0))) (.node (.node (.leaf 12209782) (.leaf 0)) (.node (.leaf
  147950526) (.leaf 0)))) (.node (.node (.node (.leaf 2948695) (.leaf 0)) (.node (.leaf 96522690)
  (.leaf 0))) (.node (.node (.leaf 29890507) (.leaf 0)) (.node (.leaf 212883691) (.leaf 0)))))
  (.node (.node (.node (.node (.leaf 871905) (.leaf 0)) (.node (.leaf 75550852) (.leaf 0))) (.node
  (.node (.leaf 19892596) (.leaf 0)) (.node (.leaf 178667277) (.leaf 0)))) (.node (.node (.node
  (.leaf 6638398) (.leaf 0)) (.node (.leaf 120611443) (.leaf 0))) (.node (.node (.leaf 42388156)
  (.leaf 0)) (.node (.leaf 250717017) (.leaf 0))))))) (.node (.node (.node (.node (.node (.node
  (.leaf 16555) (.leaf 0)) (.node (.leaf 53504565) (.leaf 0))) (.node (.node (.leaf 10627448)
  (.leaf 0)) (.node (.leaf 140803977) (.leaf 0)))) (.node (.node (.node (.leaf 2289940) (.leaf 0))
  (.node (.leaf 90992877) (.leaf 0))) (.node (.node (.leaf 27163613) (.leaf 0)) (.node (.leaf
  203995006) (.leaf 0))))) (.node (.node (.node (.node (.leaf 567504) (.leaf 0)) (.node (.leaf
  70778626) (.leaf 0))) (.node (.node (.leaf 17762441) (.leaf 0)) (.node (.leaf 170664676) (.leaf
  0)))) (.node (.node (.node (.leaf 5549258) (.leaf 0)) (.node (.leaf 114289638) (.leaf 0)))
  (.node (.node (.leaf 39019878) (.leaf 0)) (.node (.leaf 240913352) (.leaf 0)))))) (.node (.node
  (.node (.node (.node (.leaf 174175) (.leaf 0)) (.node (.leaf 61783282) (.leaf 0))) (.node (.node
  (.leaf 13924205) (.leaf 0)) (.node (.leaf 155308205) (.leaf 0)))) (.node (.node (.node (.leaf
  3708564) (.leaf 0)) (.node (.leaf 102247345) (.leaf 0))) (.node (.node (.leaf 32773704) (.leaf
  0)) (.node (.leaf 221998454) (.leaf 0))))) (.node (.node (.node (.node (.leaf 1256693) (.leaf
  0)) (.node (.leaf 80509150) (.leaf 0))) (.node (.node (.leaf 22167536) (.leaf 0)) (.node (.leaf
  186888630) (.leaf 0)))) (.node (.node (.node (.leaf 7845325) (.leaf 0)) (.node (.leaf 127136424)
  (.leaf 0))) (.node (.node (.leaf 45923349) (.leaf 0)) (.node (.leaf 260753819) (.leaf 0))))))))
  (.node (.node (.node (.node (.node (.node (.node (.leaf 4705) (.leaf 0)) (.node (.leaf 51544631)
  (.leaf 0))) (.node (.node (.leaf 9884754) (.leaf 0)) (.node (.leaf 137309265) (.leaf 0))))
  (.node (.node (.node (.leaf 1997021) (.leaf 0)) (.node (.leaf 88300366) (.leaf 0))) (.node
  (.node (.leaf 25857913) (.leaf 0)) (.node (.leaf 199634879) (.leaf 0))))) (.node (.node (.node
  (.node (.leaf 443520) (.leaf 0)) (.node (.leaf 68461582) (.leaf 0))) (.node (.node (.leaf
  16750708) (.leaf 0)) (.node (.leaf 166744822) (.leaf 0)))) (.node (.node (.node (.leaf 5047644)
  (.leaf 0)) (.node (.leaf 111204288) (.leaf 0))) (.node (.node (.leaf 37397528) (.leaf 0)) (.node
  (.leaf 236098403) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf 115423) (.leaf 0))
  (.node (.leaf 59647156) (.leaf 0))) (.node (.node (.leaf 13050274) (.leaf 0)) (.node (.leaf
  151602853) (.leaf 0)))) (.node (.node (.node (.leaf 3315706) (.leaf 0)) (.node (.leaf 99360529)
  (.leaf 0))) (.node (.node (.leaf 31312396) (.leaf 0)) (.node (.leaf 217412701) (.leaf 0)))))
  (.node (.node (.node (.node (.leaf 1053882) (.leaf 0)) (.node (.leaf 78006602) (.leaf 0)))
  (.node (.node (.leaf 21011780) (.leaf 0)) (.node (.leaf 182750493) (.leaf 0)))) (.node (.node
  (.node (.leaf 7226900) (.leaf 0)) (.node (.leaf 123848410) (.leaf 0))) (.node (.node (.leaf
  44134729) (.leaf 0)) (.node (.leaf 255706167) (.leaf 0))))))) (.node (.node (.node (.node (.node
  (.node (.leaf 37916) (.leaf 0)) (.node (.leaf 55508096) (.leaf 0))) (.node (.node (.leaf
  11402314) (.leaf 0)) (.node (.leaf 144350982) (.leaf 0)))) (.node (.node (.node (.leaf 2606966)
  (.leaf 0)) (.node (.leaf 93733562) (.leaf 0))) (.node (.node (.leaf 28507695) (.leaf 0)) (.node
  (.leaf 208411201) (.leaf 0))))) (.node (.node (.node (.node (.leaf 710033) (.leaf 0)) (.node
  (.leaf 73141621) (.leaf 0))) (.node (.node (.leaf 18809610) (.leaf 0)) (.node (.leaf 174638749)
  (.leaf 0)))) (.node (.node (.node (.leaf 6079345) (.leaf 0)) (.node (.leaf 117425271) (.leaf
  0))) (.node (.node (.leaf 40683313) (.leaf 0)) (.node (.leaf 245786151) (.leaf 0)))))) (.node
  (.node (.node (.node (.node (.leaf 247774) (.leaf 0)) (.node (.leaf 63964200) (.leaf 0))) (.node
  (.node (.leaf 14831986) (.leaf 0)) (.node (.leaf 159066824) (.leaf 0)))) (.node (.node (.node
  (.leaf 4127816) (.leaf 0)) (.node (.leaf 105183401) (.leaf 0))) (.node (.node (.leaf 34274772)
  (.leaf 0)) (.node (.leaf 226641174) (.leaf 0))))) (.node (.node (.node (.node (.leaf 1481040)
  (.leaf 0)) (.node (.leaf 83058776) (.leaf 0))) (.node (.node (.leaf 23360234) (.leaf 0)) (.node
  (.leaf 191081920) (.leaf 0)))) (.node (.node (.node (.leaf 8494139) (.leaf 0)) (.node (.leaf
  130475737) (.leaf 0))) (.node (.node (.leaf 47754331) (.leaf 0)) (.node (.leaf 265860187) (.leaf
  0)))))))))

/-- Certificate definition `yLoFn`. -/
def yLoFn (idx : Nat) : Nat := NatTree.get 9 idx yLoTree
/-- Certificate definition `yHiFn`. -/
def yHiFn (idx : Nat) : Nat := NatTree.get 9 idx yHiTree

/-- Certificate definition `vCertTree`. -/
def vCertTree : NatTree :=
  .node (.node vCertTree00 vCertTree01) (.node vCertTree10 vCertTree11)

/-- Certificate definition `vCertFn`. -/
def vCertFn (idx : Nat) : Nat := NatTree.get 14 idx vCertTree

/-- Offset of block $\mathcal{V}_k$ ($1 \le k < 9$) in the 9,840-word enumeration. -/
def blockOffset9 (k : Nat) : Nat :=
  (19683 - natPow 3 (10 - k)) / 2

/-- Decode state `idx < 9840` into its run length `k` ($1 \le k < 9$) and length-10 word. -/
def decodeWord9 (idx : Nat) : Fin 10 → Fin 3 :=
  let k :=
    if idx < 6561 then 1
    else if idx < 8748 then 2
    else if idx < 9477 then 3
    else if idx < 9720 then 4
    else if idx < 9801 then 5
    else if idx < 9828 then 6
    else if idx < 9837 then 7
    else 8
  let rem := 9 - k
  let code := idx - blockOffset9 k
  fun i : Fin 10 ↦
    if i.val < k then 0
    else if i.val = k then 1
    else
      let pos := i.val - (k + 1)
      let digit := (code / natPow 3 (rem - 1 - pos)) % 3
      ⟨digit, Nat.mod_lt _ (by decide)⟩

/-- Base-3 Horner encoding of `rem` tail digits starting at `idx`. -/
def encodeDigits9Aux (u : Fin 10 → Fin 3) : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | rem + 1, idx, acc =>
    let d := if h : idx < 10 then (u ⟨idx, h⟩).val else 0
    encodeDigits9Aux u rem (idx + 1) (acc * 3 + d)

/-- Encode a word `u : Fin 10 → Fin 3` with first change at `1 ≤ k < 9` into `0..9839`. -/
def encodeNormWord9 (u : Fin 10 → Fin 3) (k : Nat) : Nat :=
  blockOffset9 k + encodeDigits9Aux u (9 - k) (k + 1) 0

/-- Find the first index `1 ≤ k ≤ 9` where `u k ≠ u 0` (returning `9` if none `< 9`). -/
def firstDiff9 (u : Fin 10 → Fin 3) : Nat :=
  if u 1 ≠ u 0 then 1
  else if u 2 ≠ u 0 then 2
  else if u 3 ≠ u 0 then 3
  else if u 4 ≠ u 0 then 4
  else if u 5 ≠ u 0 then 5
  else if u 6 ≠ u 0 then 6
  else if u 7 ≠ u 0 then 7
  else if u 8 ≠ u 0 then 8
  else 9

/-- Computable state transition matching `stepWord 9` on state indices `0..9839`. -/
def stepState9 (idx : Nat) (j : Fin 3) : Nat :=
  let w := decodeWord9 idx
  let u : Fin 10 → Fin 3 := fun i ↦ if i.val = 0 then j else w ⟨i.val - 1, by omega⟩
  let k := firstDiff9 u
  if hk : k < 9 then
    let a := u 0
    let b := u ⟨k, by omega⟩
    let perm (x : Fin 3) : Fin 3 :=
      if x = a then 0 else if x = b then 1 else 2
    encodeNormWord9 (fun i ↦ perm (u i)) k
  else 9840

/-- Single-step conservative integer upper bound on $T_i(x)$ scaled by $2^{30}$. -/
def triStepNat (X : Fin 3 → Nat) (i : Fin 3) : Fin 3 → Nat :=
  let M : Nat := 1073741824
  let denom := 2 * M - X i
  fun l ↦
    let num := if l = i then M * M else M * X l
    (num + denom - 1) / denom

/-- 10-step integer upper bound on $(T_w(e_r))_j$ scaled by $2^{30}$. -/
def wordCoordMaxNat (w : Fin 10 → Fin 3) (j : Fin 3) : Nat :=
  let M : Nat := 1073741824
  let evalVertex (r : Fin 3) : Nat :=
    let X0 : Fin 3 → Nat := fun l ↦ if l = r then M else 0
    let X1 := triStepNat X0 (w 9)
    let X2 := triStepNat X1 (w 8)
    let X3 := triStepNat X2 (w 7)
    let X4 := triStepNat X3 (w 6)
    let X5 := triStepNat X4 (w 5)
    let X6 := triStepNat X5 (w 4)
    let X7 := triStepNat X6 (w 3)
    let X8 := triStepNat X7 (w 2)
    let X9 := triStepNat X8 (w 1)
    let X10 := triStepNat X9 (w 0)
    X10 j
  max (evalVertex 0) (max (evalVertex 1) (evalVertex 2))

/-- Integer upper bound on $(2 - x_j)^{-1165/473} \cdot 2^{28}$ via piecewise-linear chord. -/
def wordWeightNat (idx : Nat) (j : Fin 3) : Nat :=
  let M : Nat := 1073741824
  let W_SCALE : Nat := 268435456
  let xmax := wordCoordMaxNat (decodeWord9 idx) j
  if M ≤ xmax then W_SCALE
  else
    let denom := 2 * M - xmax
    let num := M * 256
    let b := num / denom
    let rem := num - b * denom
    let y0 := yHiFn b
    let y1 := yHiFn (b + 1)
    let y0Lo := yLoFn b
    let slope := y1 - y0Lo
    y0 + (slope * rem + denom - 1) / denom

/-- Check grid bounds for all 257 grid points $0 \le k \le 256$. -/
def gridBoundsOk : Bool :=
  let W_SCALE : Nat := 268435456
  let rhsBase : Nat := natPow 256 1165
  allRange 257 fun k ↦
    let lo := yLoFn k
    let hi := yHiFn k
    let lhs := natPow k 1165 * natPow W_SCALE 473
    decide (lo ≤ hi) &&
      decide (natPow lo 473 * rhsBase ≤ lhs) &&
      decide (lhs ≤ natPow hi 473 * rhsBase)

/-- Single-state incoming weight tree for state `s`. -/
def stateContribTree (s : Nat) : NatTree :=
  let vs := vCertFn s
  let t0 := NatTree.addAt 14 (stepState9 s 0) (wordWeightNat s 0 * vs) (NatTree.zeros 14)
  let t1 := NatTree.addAt 14 (stepState9 s 1) (wordWeightNat s 1 * vs) t0
  NatTree.addAt 14 (stepState9 s 2) (wordWeightNat s 2 * vs) t1

/-- Divide-and-conquer accumulation of incoming matrix-vector weights into a `NatTree`. -/
def accumRangeAux : Nat → Nat → Nat → NatTree
  | 0, lo, len =>
    if len == 0 then NatTree.zeros 14 else stateContribTree lo
  | fuel + 1, lo, len =>
    if len == 0 then NatTree.zeros 14
    else if len == 1 then stateContribTree lo
    else
      let mid := len / 2
      NatTree.merge 14 (accumRangeAux fuel lo mid) (accumRangeAux fuel (lo + mid) (len - mid))

/-- Certificate definition `subTree0`. -/
def subTree0 : NatTree := accumRangeAux 16 0 164
/-- Certificate definition `subTree1`. -/
def subTree1 : NatTree := accumRangeAux 16 164 164
/-- Certificate definition `subTree2`. -/
def subTree2 : NatTree := accumRangeAux 16 328 164
/-- Certificate definition `subTree3`. -/
def subTree3 : NatTree := accumRangeAux 16 492 164
/-- Certificate definition `subTree4`. -/
def subTree4 : NatTree := accumRangeAux 16 656 164
/-- Certificate definition `subTree5`. -/
def subTree5 : NatTree := accumRangeAux 16 820 164
/-- Certificate definition `subTree6`. -/
def subTree6 : NatTree := accumRangeAux 16 984 164
/-- Certificate definition `subTree7`. -/
def subTree7 : NatTree := accumRangeAux 16 1148 164
/-- Certificate definition `subTree8`. -/
def subTree8 : NatTree := accumRangeAux 16 1312 164
/-- Certificate definition `subTree9`. -/
def subTree9 : NatTree := accumRangeAux 16 1476 164
/-- Certificate definition `subTree10`. -/
def subTree10 : NatTree := accumRangeAux 16 1640 164
/-- Certificate definition `subTree11`. -/
def subTree11 : NatTree := accumRangeAux 16 1804 164
/-- Certificate definition `subTree12`. -/
def subTree12 : NatTree := accumRangeAux 16 1968 164
/-- Certificate definition `subTree13`. -/
def subTree13 : NatTree := accumRangeAux 16 2132 164
/-- Certificate definition `subTree14`. -/
def subTree14 : NatTree := accumRangeAux 16 2296 164
/-- Certificate definition `subTree15`. -/
def subTree15 : NatTree := accumRangeAux 16 2460 164
/-- Certificate definition `subTree16`. -/
def subTree16 : NatTree := accumRangeAux 16 2624 164
/-- Certificate definition `subTree17`. -/
def subTree17 : NatTree := accumRangeAux 16 2788 164
/-- Certificate definition `subTree18`. -/
def subTree18 : NatTree := accumRangeAux 16 2952 164
/-- Certificate definition `subTree19`. -/
def subTree19 : NatTree := accumRangeAux 16 3116 164
/-- Certificate definition `subTree20`. -/
def subTree20 : NatTree := accumRangeAux 16 3280 164
/-- Certificate definition `subTree21`. -/
def subTree21 : NatTree := accumRangeAux 16 3444 164
/-- Certificate definition `subTree22`. -/
def subTree22 : NatTree := accumRangeAux 16 3608 164
/-- Certificate definition `subTree23`. -/
def subTree23 : NatTree := accumRangeAux 16 3772 164
/-- Certificate definition `subTree24`. -/
def subTree24 : NatTree := accumRangeAux 16 3936 164
/-- Certificate definition `subTree25`. -/
def subTree25 : NatTree := accumRangeAux 16 4100 164
/-- Certificate definition `subTree26`. -/
def subTree26 : NatTree := accumRangeAux 16 4264 164
/-- Certificate definition `subTree27`. -/
def subTree27 : NatTree := accumRangeAux 16 4428 164
/-- Certificate definition `subTree28`. -/
def subTree28 : NatTree := accumRangeAux 16 4592 164
/-- Certificate definition `subTree29`. -/
def subTree29 : NatTree := accumRangeAux 16 4756 164
/-- Certificate definition `subTree30`. -/
def subTree30 : NatTree := accumRangeAux 16 4920 164
/-- Certificate definition `subTree31`. -/
def subTree31 : NatTree := accumRangeAux 16 5084 164
/-- Certificate definition `subTree32`. -/
def subTree32 : NatTree := accumRangeAux 16 5248 164
/-- Certificate definition `subTree33`. -/
def subTree33 : NatTree := accumRangeAux 16 5412 164
/-- Certificate definition `subTree34`. -/
def subTree34 : NatTree := accumRangeAux 16 5576 164
/-- Certificate definition `subTree35`. -/
def subTree35 : NatTree := accumRangeAux 16 5740 164
/-- Certificate definition `subTree36`. -/
def subTree36 : NatTree := accumRangeAux 16 5904 164
/-- Certificate definition `subTree37`. -/
def subTree37 : NatTree := accumRangeAux 16 6068 164
/-- Certificate definition `subTree38`. -/
def subTree38 : NatTree := accumRangeAux 16 6232 164
/-- Certificate definition `subTree39`. -/
def subTree39 : NatTree := accumRangeAux 16 6396 164
/-- Certificate definition `subTree40`. -/
def subTree40 : NatTree := accumRangeAux 16 6560 164
/-- Certificate definition `subTree41`. -/
def subTree41 : NatTree := accumRangeAux 16 6724 164
/-- Certificate definition `subTree42`. -/
def subTree42 : NatTree := accumRangeAux 16 6888 164
/-- Certificate definition `subTree43`. -/
def subTree43 : NatTree := accumRangeAux 16 7052 164
/-- Certificate definition `subTree44`. -/
def subTree44 : NatTree := accumRangeAux 16 7216 164
/-- Certificate definition `subTree45`. -/
def subTree45 : NatTree := accumRangeAux 16 7380 164
/-- Certificate definition `subTree46`. -/
def subTree46 : NatTree := accumRangeAux 16 7544 164
/-- Certificate definition `subTree47`. -/
def subTree47 : NatTree := accumRangeAux 16 7708 164
/-- Certificate definition `subTree48`. -/
def subTree48 : NatTree := accumRangeAux 16 7872 164
/-- Certificate definition `subTree49`. -/
def subTree49 : NatTree := accumRangeAux 16 8036 164
/-- Certificate definition `subTree50`. -/
def subTree50 : NatTree := accumRangeAux 16 8200 164
/-- Certificate definition `subTree51`. -/
def subTree51 : NatTree := accumRangeAux 16 8364 164
/-- Certificate definition `subTree52`. -/
def subTree52 : NatTree := accumRangeAux 16 8528 164
/-- Certificate definition `subTree53`. -/
def subTree53 : NatTree := accumRangeAux 16 8692 164
/-- Certificate definition `subTree54`. -/
def subTree54 : NatTree := accumRangeAux 16 8856 164
/-- Certificate definition `subTree55`. -/
def subTree55 : NatTree := accumRangeAux 16 9020 164
/-- Certificate definition `subTree56`. -/
def subTree56 : NatTree := accumRangeAux 16 9184 164
/-- Certificate definition `subTree57`. -/
def subTree57 : NatTree := accumRangeAux 16 9348 164
/-- Certificate definition `subTree58`. -/
def subTree58 : NatTree := accumRangeAux 16 9512 164
/-- Certificate definition `subTree59`. -/
def subTree59 : NatTree := accumRangeAux 16 9676 164

theorem gridBounds_decide : gridBoundsOk = true := by decide

theorem blockOffset9_def (k : Nat) :
    blockOffset9 k = (19683 - natPow 3 (10 - k)) / 2 := rfl

theorem decodeWord9_def (idx : Nat) :
    decodeWord9 idx =
      let k :=
        if idx < 6561 then 1
        else if idx < 8748 then 2
        else if idx < 9477 then 3
        else if idx < 9720 then 4
        else if idx < 9801 then 5
        else if idx < 9828 then 6
        else if idx < 9837 then 7
        else 8
      let rem := 9 - k
      let code := idx - blockOffset9 k
      fun i : Fin 10 ↦
        if i.val < k then 0
        else if i.val = k then 1
        else
          let pos := i.val - (k + 1)
          let digit := (code / natPow 3 (rem - 1 - pos)) % 3
          ⟨digit, Nat.mod_lt _ (by decide)⟩ := rfl

theorem encodeDigits9Aux_def (u : Fin 10 → Fin 3) :
    (∀ idx acc, encodeDigits9Aux u 0 idx acc = acc) ∧
      (∀ rem idx acc, encodeDigits9Aux u (rem + 1) idx acc =
        let d := if h : idx < 10 then (u ⟨idx, h⟩).val else 0
        encodeDigits9Aux u rem (idx + 1) (acc * 3 + d)) :=
  ⟨fun _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩

theorem encodeNormWord9_def (u : Fin 10 → Fin 3) (k : Nat) :
    encodeNormWord9 u k = blockOffset9 k + encodeDigits9Aux u (9 - k) (k + 1) 0 := rfl

theorem firstDiff9_def (u : Fin 10 → Fin 3) :
    firstDiff9 u =
      if u 1 ≠ u 0 then 1
      else if u 2 ≠ u 0 then 2
      else if u 3 ≠ u 0 then 3
      else if u 4 ≠ u 0 then 4
      else if u 5 ≠ u 0 then 5
      else if u 6 ≠ u 0 then 6
      else if u 7 ≠ u 0 then 7
      else if u 8 ≠ u 0 then 8
      else 9 := rfl

theorem triStepNat_def (X : Fin 3 → Nat) (i : Fin 3) :
    triStepNat X i =
      let M : Nat := 1073741824
      let denom := 2 * M - X i
      fun l ↦
        let num := if l = i then M * M else M * X l
        (num + denom - 1) / denom := rfl

theorem stateContribTree_def (s : Nat) :
    stateContribTree s =
      let vs := vCertFn s
      let t0 := NatTree.addAt 14 (stepState9 s 0) (wordWeightNat s 0 * vs) (NatTree.zeros 14)
      let t1 := NatTree.addAt 14 (stepState9 s 1) (wordWeightNat s 1 * vs) t0
      NatTree.addAt 14 (stepState9 s 2) (wordWeightNat s 2 * vs) t1 := rfl

theorem accumRangeAux_def :
    (∀ lo len, accumRangeAux 0 lo len =
      if len == 0 then NatTree.zeros 14 else stateContribTree lo) ∧
      (∀ fuel lo len, accumRangeAux (fuel + 1) lo len =
        if len == 0 then NatTree.zeros 14
        else if len == 1 then stateContribTree lo
        else
          let mid := len / 2
          NatTree.merge 14 (accumRangeAux fuel lo mid)
            (accumRangeAux fuel (lo + mid) (len - mid))) :=
  ⟨fun _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩

end Papers.arxiv_2110_07264
