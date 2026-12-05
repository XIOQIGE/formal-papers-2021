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

public import Papers.arxiv_2110_07264.QuadTree1A

/-!
# Precomputed 15-slice sum tree 1 (part B)
-/

@[expose] public section

namespace Papers.arxiv_2110_07264

/-- Certificate definition `quadSub1_4`. -/
def quadSub1_4 : NatTree :=
  .node (.node (.node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf
  2893301315308087) (.leaf 23766828281318)) (.empty)) (.node (.empty) (.node (.leaf
  14725906282962) (.empty)))) (.empty)) (.node (.node (.node (.node (.leaf 134525412139604)
  (.empty)) (.empty)) (.empty)) (.node (.empty) (.node (.empty) (.node (.leaf 1147202539483948)
  (.empty)))))) (.node (.node (.node (.node (.node (.leaf 78404926959484) (.empty)) (.empty))
  (.node (.empty) (.node (.leaf 63781059920718) (.empty)))) (.node (.empty) (.node (.empty) (.node
  (.leaf 155339664928140) (.empty))))) (.node (.empty) (.node (.node (.node (.leaf 15049351886696)
  (.empty)) (.node (.leaf 25987192646023) (.empty))) (.node (.empty) (.node (.leaf
  612757591784342) (.empty))))))) (.node (.node (.node (.node (.node (.node (.leaf 60734845646486)
  (.empty)) (.empty)) (.empty)) (.empty)) (.node (.node (.node (.node (.leaf 33700309898687)
  (.empty)) (.node (.leaf 168459340138965) (.empty))) (.empty)) (.node (.empty) (.node (.empty)
  (.node (.leaf 22373722760415) (.empty)))))) (.node (.node (.node (.empty) (.node (.empty) (.node
  (.leaf 262032441041280) (.empty)))) (.node (.empty) (.node (.empty) (.node (.leaf
  113053734799950) (.empty))))) (.node (.empty) (.node (.node (.empty) (.node (.leaf
  21120903425658) (.empty))) (.node (.empty) (.node (.leaf 15577236158548) (.empty)))))))) (.node
  (.node (.node (.node (.node (.node (.node (.leaf 73905602915505) (.empty)) (.empty)) (.empty))
  (.empty)) (.node (.node (.node (.node (.leaf 26634398405366) (.empty)) (.empty)) (.empty))
  (.node (.empty) (.node (.empty) (.node (.leaf 123104966484032) (.empty)))))) (.node (.node
  (.node (.node (.node (.leaf 71450767899731) (.empty)) (.empty)) (.node (.empty) (.node (.leaf
  60312567944680) (.empty)))) (.node (.empty) (.node (.empty) (.node (.leaf 46414855158567)
  (.empty))))) (.node (.empty) (.node (.node (.node (.leaf 20293621992324) (.empty)) (.node (.leaf
  506510977098090) (.empty))) (.node (.empty) (.node (.leaf 103158604887660) (.empty))))))) (.node
  (.node (.node (.node (.node (.node (.leaf 84436951755859) (.empty)) (.empty)) (.node (.empty)
  (.node (.leaf 42136374667741) (.empty)))) (.empty)) (.node (.node (.node (.node (.leaf
  49353455533232) (.empty)) (.node (.leaf 12335139617263) (.empty))) (.empty)) (.node (.node
  (.node (.leaf 23673847273496) (.empty)) (.empty)) (.node (.empty) (.node (.leaf 27656398383609)
  (.empty)))))) (.node (.node (.node (.node (.node (.leaf 74520524870047) (.empty)) (.empty))
  (.empty)) (.node (.empty) (.node (.empty) (.node (.leaf 386560937465884) (.empty))))) (.node
  (.empty) (.node (.node (.empty) (.node (.leaf 47660245828894) (.empty))) (.node (.empty) (.node
  (.leaf 27726537466532) (.empty))))))))) (.node (.node (.node (.node (.node (.node (.node (.node
  (.leaf 152367704086420) (.empty)) (.empty)) (.empty)) (.empty)) (.node (.node (.node (.node
  (.leaf 23151253611660) (.empty)) (.empty)) (.empty)) (.node (.empty) (.node (.empty) (.node
  (.leaf 116890647636878) (.empty)))))) (.node (.node (.node (.node (.node (.leaf 25345979404734)
  (.empty)) (.empty)) (.node (.empty) (.node (.leaf 31187850678404) (.empty)))) (.node (.empty)
  (.node (.empty) (.node (.leaf 33042660600113) (.empty))))) (.node (.empty) (.node (.node (.node
  (.leaf 115274254798391) (.empty)) (.node (.leaf 33729891808099) (.empty))) (.node (.empty)
  (.node (.leaf 75401135147702) (.empty))))))) (.node (.node (.node (.node (.node (.node (.leaf
  497642604092197) (.empty)) (.empty)) (.node (.empty) (.node (.leaf 74006406192600) (.empty))))
  (.empty)) (.node (.node (.node (.node (.leaf 52537412453945) (.empty)) (.node (.leaf
  38873859182164) (.empty))) (.empty)) (.node (.empty) (.node (.empty) (.node (.leaf
  16668116702713) (.empty)))))) (.node (.node (.node (.node (.node (.leaf 27788405433392)
  (.empty)) (.empty)) (.empty)) (.node (.empty) (.node (.empty) (.node (.leaf 97920139246948)
  (.empty))))) (.node (.empty) (.node (.node (.empty) (.node (.leaf 38298718993042) (.empty)))
  (.node (.empty) (.node (.leaf 89328939343176) (.empty)))))))) (.node (.node (.node (.node (.node
  (.node (.node (.leaf 71643198851003) (.empty)) (.empty)) (.node (.empty) (.node (.leaf
  38201859283781) (.empty)))) (.empty)) (.node (.node (.node (.node (.leaf 37360136655674)
  (.empty)) (.node (.leaf 15063893883475) (.empty))) (.empty)) (.node (.empty) (.node (.empty)
  (.node (.leaf 148418183305928) (.empty)))))) (.node (.node (.node (.empty) (.node (.empty)
  (.node (.leaf 105668711648476) (.empty)))) (.node (.empty) (.node (.empty) (.node (.leaf
  32060252612902) (.empty))))) (.node (.empty) (.node (.node (.empty) (.node (.leaf
  30000899460879) (.empty))) (.node (.empty) (.node (.leaf 53757108326048) (.empty))))))) (.node
  (.node (.node (.node (.node (.node (.leaf 88987691173899) (.empty)) (.empty)) (.node (.empty)
  (.node (.leaf 30721326442575) (.empty)))) (.node (.empty) (.node (.empty) (.node (.leaf
  73504491010970) (.empty))))) (.node (.node (.node (.empty) (.node (.leaf 52716493537619)
  (.empty))) (.empty)) (.node (.node (.node (.leaf 14117364765026) (.empty)) (.node (.leaf
  52372323676656) (.empty))) (.node (.empty) (.node (.leaf 50386633858067) (.empty)))))) (.node
  (.node (.node (.node (.node (.leaf 106221683554375) (.empty)) (.empty)) (.empty)) (.node
  (.empty) (.node (.empty) (.node (.leaf 498682737518609) (.empty))))) (.node (.empty) (.node
  (.node (.empty) (.node (.leaf 17242102166792) (.empty))) (.node (.empty) (.node (.leaf
  10311044454320) (.empty)))))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.node
  (.leaf 433721755431216) (.empty)) (.empty)) (.empty)) (.empty)) (.node (.node (.node (.node
  (.leaf 33573024576862) (.empty)) (.empty)) (.empty)) (.node (.empty) (.node (.empty) (.node
  (.leaf 128889131411606) (.empty)))))) (.node (.node (.node (.node (.node (.leaf 85524408874250)
  (.empty)) (.empty)) (.node (.empty) (.node (.leaf 55718208011067) (.empty)))) (.node (.empty)
  (.node (.empty) (.node (.leaf 52418329458678) (.empty))))) (.node (.empty) (.node (.node (.node
  (.leaf 140819490478180) (.empty)) (.node (.leaf 29339326054431) (.empty))) (.node (.empty)
  (.node (.leaf 23379459535797) (.empty))))))) (.node (.node (.node (.node (.node (.node (.leaf
  43063855243274) (.empty)) (.empty)) (.node (.empty) (.node (.leaf 59190140215877) (.empty))))
  (.empty)) (.node (.node (.node (.node (.leaf 58932561268457) (.empty)) (.node (.leaf
  14043381666011) (.empty))) (.empty)) (.node (.empty) (.node (.empty) (.node (.leaf
  46893351594997) (.empty)))))) (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf
  136755964612030) (.empty)))) (.node (.empty) (.node (.empty) (.node (.leaf 369330991708902)
  (.empty))))) (.node (.empty) (.node (.node (.empty) (.node (.leaf 35714994926715) (.empty)))
  (.node (.empty) (.node (.leaf 87795637687769) (.empty)))))))) (.node (.node (.node (.node (.node
  (.node (.node (.leaf 1526514401219961) (.empty)) (.empty)) (.empty)) (.empty)) (.node (.node
  (.node (.node (.leaf 72500807221094) (.empty)) (.empty)) (.empty)) (.node (.empty) (.node
  (.empty) (.node (.leaf 104916720698113) (.empty)))))) (.node (.node (.node (.empty) (.node
  (.empty) (.node (.leaf 158416323248066) (.empty)))) (.node (.empty) (.node (.empty) (.node
  (.leaf 155570377963770) (.empty))))) (.node (.empty) (.node (.node (.empty) (.node (.leaf
  16499111763064) (.empty))) (.node (.empty) (.node (.leaf 453483601392778) (.empty))))))) (.node
  (.node (.node (.node (.node (.node (.leaf 37865775499760) (.empty)) (.empty)) (.node (.empty)
  (.node (.leaf 39778945737952) (.empty)))) (.empty)) (.node (.node (.node (.node (.leaf
  94636122971042) (.empty)) (.node (.leaf 10107124326629) (.empty))) (.empty)) (.node (.node
  (.node (.leaf 27514559816602) (.empty)) (.node (.leaf 116473835325925) (.empty))) (.node
  (.empty) (.node (.leaf 41380098400478) (.empty)))))) (.node (.node (.node (.node (.node (.leaf
  39321640131763) (.empty)) (.empty)) (.empty)) (.node (.empty) (.node (.empty) (.node (.leaf
  99740766564596) (.empty))))) (.node (.empty) (.node (.node (.empty) (.node (.leaf
  27089177592694) (.empty))) (.node (.empty) (.node (.leaf 31045792684284) (.empty))))))))) (.node
  (.node (.node (.node (.node (.node (.node (.node (.leaf 216959217359660) (.empty)) (.empty))
  (.empty)) (.empty)) (.node (.node (.node (.node (.leaf 31041998060369) (.empty)) (.node (.leaf
  198891548989557) (.empty))) (.empty)) (.node (.empty) (.node (.empty) (.node (.leaf
  43599796139550) (.empty)))))) (.node (.node (.node (.node (.node (.leaf 70090464847500)
  (.empty)) (.empty)) (.node (.empty) (.node (.leaf 91503312478712) (.empty)))) (.node (.empty)
  (.node (.empty) (.node (.leaf 22952748094528) (.empty))))) (.node (.empty) (.node (.node (.node
  (.leaf 11079784325857) (.empty)) (.node (.leaf 17370886216323) (.empty))) (.node (.empty) (.node
  (.leaf 44664251217080) (.empty))))))) (.node (.node (.node (.node (.node (.node (.leaf
  36228974240605) (.empty)) (.empty)) (.node (.empty) (.node (.leaf 97175115990957) (.empty))))
  (.empty)) (.node (.node (.node (.node (.leaf 77902738335804) (.empty)) (.node (.leaf
  15641342743317) (.empty))) (.empty)) (.node (.node (.node (.leaf 28438861459812) (.empty))
  (.empty)) (.node (.empty) (.node (.leaf 330939250154117) (.empty)))))) (.node (.node (.node
  (.node (.node (.leaf 29145558028332) (.empty)) (.empty)) (.empty)) (.node (.empty) (.node
  (.empty) (.node (.leaf 78212300658797) (.empty))))) (.node (.empty) (.node (.node (.empty)
  (.node (.leaf 72269021654883) (.empty))) (.node (.empty) (.node (.leaf 109145347898729)
  (.empty)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 85180921082257)
  (.empty)) (.empty)) (.node (.empty) (.node (.leaf 24679367728433) (.empty)))) (.empty)) (.node
  (.node (.node (.node (.leaf 27717057064825) (.empty)) (.node (.leaf 11762902915686) (.empty)))
  (.empty)) (.node (.empty) (.node (.empty) (.node (.leaf 48970992351416) (.empty)))))) (.node
  (.node (.node (.empty) (.node (.empty) (.node (.leaf 60173528455086) (.empty)))) (.node (.empty)
  (.node (.empty) (.node (.leaf 474124238168129) (.empty))))) (.node (.empty) (.node (.node (.node
  (.leaf 16724602224984) (.empty)) (.node (.leaf 25751288433441) (.empty))) (.node (.empty) (.node
  (.leaf 41263069470561) (.empty))))))) (.node (.node (.node (.node (.node (.node (.leaf
  245768955085343) (.empty)) (.empty)) (.node (.empty) (.node (.leaf 127310047237837) (.empty))))
  (.node (.empty) (.node (.empty) (.node (.leaf 121182555272073) (.empty))))) (.node (.node (.node
  (.empty) (.node (.leaf 20022058283386) (.empty))) (.empty)) (.node (.node (.node (.leaf
  22850637152570) (.empty)) (.node (.leaf 46016252911611) (.empty))) (.node (.empty) (.node (.leaf
  36761785120737) (.empty)))))) (.node (.node (.node (.node (.node (.leaf 32976599938316)
  (.empty)) (.empty)) (.empty)) (.node (.empty) (.node (.empty) (.node (.leaf 376818702393901)
  (.empty))))) (.node (.empty) (.node (.node (.empty) (.node (.leaf 76331462879176) (.empty)))
  (.node (.empty) (.node (.leaf 27568480810832) (.empty))))))))))) (.node (.node (.node (.node
  (.node (.node (.node (.node (.node (.node (.leaf 1244919845070902) (.empty)) (.empty)) (.node
  (.empty) (.node (.leaf 38989727983044) (.empty)))) (.empty)) (.node (.node (.node (.node (.leaf
  34573291055720) (.empty)) (.empty)) (.empty)) (.node (.empty) (.node (.empty) (.node (.leaf
  146805048243662) (.empty)))))) (.node (.node (.node (.node (.node (.leaf 77272861530347)
  (.empty)) (.empty)) (.node (.empty) (.node (.leaf 35857034383240) (.empty)))) (.node (.empty)
  (.node (.empty) (.node (.leaf 71163931458956) (.empty))))) (.node (.empty) (.node (.node (.node
  (.leaf 10947488584010) (.empty)) (.node (.leaf 15240379133355) (.empty))) (.node (.empty) (.node
  (.leaf 38377260709070) (.empty))))))) (.node (.node (.node (.node (.node (.node (.leaf
  63639698043610) (.empty)) (.empty)) (.empty)) (.empty)) (.node (.node (.node (.node (.leaf
  84465004631985) (.empty)) (.node (.leaf 21723380441206) (.empty))) (.empty)) (.node (.empty)
  (.node (.empty) (.node (.leaf 59818600225374) (.empty)))))) (.node (.node (.node (.empty) (.node
  (.empty) (.node (.leaf 144620803935034) (.empty)))) (.node (.empty) (.node (.empty) (.node
  (.leaf 213707330738780) (.empty))))) (.node (.empty) (.node (.node (.empty) (.node (.leaf
  29852730881190) (.empty))) (.node (.empty) (.node (.leaf 210758030249442) (.empty)))))))) (.node
  (.node (.node (.node (.node (.node (.node (.leaf 125617555408084) (.empty)) (.empty)) (.empty))
  (.empty)) (.node (.node (.node (.node (.leaf 36120063085112) (.empty)) (.empty)) (.empty))
  (.node (.empty) (.node (.empty) (.node (.leaf 108321727276255) (.empty)))))) (.node (.node
  (.node (.empty) (.node (.empty) (.node (.leaf 74778842419989) (.empty)))) (.node (.empty) (.node
  (.empty) (.node (.leaf 41552130029592) (.empty))))) (.node (.empty) (.node (.node (.empty)
  (.node (.leaf 15269078951510) (.empty))) (.node (.empty) (.node (.leaf 253703939890726)
  (.empty))))))) (.node (.node (.node (.node (.node (.node (.leaf 98552470795026) (.empty))
  (.empty)) (.node (.empty) (.node (.leaf 140075049142799) (.empty)))) (.empty)) (.node (.node
  (.node (.node (.leaf 39351509762432) (.empty)) (.node (.leaf 9705642407581) (.empty))) (.empty))
  (.node (.node (.node (.leaf 39446169795626) (.empty)) (.node (.leaf 231869579916369) (.empty)))
  (.node (.empty) (.node (.leaf 36015291057984) (.empty)))))) (.node (.node (.node (.node (.node
  (.leaf 43938378815793) (.empty)) (.empty)) (.empty)) (.node (.empty) (.node (.empty) (.node
  (.leaf 166569769904507) (.empty))))) (.node (.empty) (.node (.node (.empty) (.node (.leaf
  23449816200714) (.empty))) (.node (.empty) (.node (.leaf 64128183046748) (.empty))))))))) (.node
  (.node (.node (.node (.node (.node (.node (.node (.leaf 305712310543891) (.empty)) (.empty))
  (.empty)) (.empty)) (.node (.node (.node (.node (.leaf 95346260145129) (.empty)) (.node (.leaf
  11331360349601) (.empty))) (.empty)) (.node (.empty) (.node (.empty) (.node (.leaf
  265233105026189) (.empty)))))) (.node (.node (.node (.node (.node (.leaf 170301197718019)
  (.empty)) (.empty)) (.node (.empty) (.node (.leaf 70726882543570) (.empty)))) (.node (.empty)
  (.node (.empty) (.node (.leaf 116623728902056) (.empty))))) (.node (.empty) (.node (.node (.node
  (.leaf 38379703299931) (.empty)) (.node (.leaf 13356028223372) (.empty))) (.node (.empty) (.node
  (.leaf 107205413360176) (.empty))))))) (.node (.node (.node (.node (.node (.node (.leaf
  73331335336831) (.empty)) (.empty)) (.node (.empty) (.node (.leaf 159320287654386) (.empty))))
  (.empty)) (.node (.node (.node (.node (.leaf 23356239966150) (.empty)) (.node (.leaf
  38978914822317) (.empty))) (.empty)) (.node (.node (.node (.leaf 59744506974553) (.empty))
  (.empty)) (.node (.empty) (.node (.leaf 29941146644411) (.empty)))))) (.node (.node (.node
  (.node (.node (.leaf 30093212630272) (.empty)) (.empty)) (.empty)) (.node (.empty) (.node
  (.empty) (.node (.leaf 73269543683685) (.empty))))) (.node (.empty) (.node (.node (.empty)
  (.node (.leaf 39756940278867) (.empty))) (.node (.empty) (.node (.leaf 20020667887568)
  (.empty)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 80091682139835)
  (.empty)) (.empty)) (.node (.empty) (.node (.leaf 22399557546864) (.empty)))) (.empty)) (.node
  (.node (.node (.node (.leaf 40527838101813) (.empty)) (.node (.leaf 12066597481538) (.empty)))
  (.empty)) (.node (.empty) (.node (.empty) (.node (.leaf 91910739846195) (.empty)))))) (.node
  (.node (.node (.empty) (.node (.empty) (.node (.leaf 121756790800984) (.empty)))) (.node
  (.empty) (.node (.empty) (.node (.leaf 95412883137532) (.empty))))) (.node (.empty) (.node
  (.node (.node (.leaf 8592838686084) (.empty)) (.node (.leaf 170270513753764) (.empty))) (.node
  (.empty) (.node (.leaf 69409131344414) (.empty))))))) (.node (.node (.node (.node (.node (.node
  (.leaf 147500386710105) (.empty)) (.empty)) (.node (.empty) (.node (.leaf 29328751682601)
  (.empty)))) (.node (.empty) (.node (.empty) (.node (.leaf 148770078230849) (.empty))))) (.node
  (.node (.node (.empty) (.node (.leaf 32116936198311) (.empty))) (.empty)) (.node (.node (.node
  (.leaf 12795939526584) (.empty)) (.node (.leaf 20956584944698) (.empty))) (.node (.empty) (.node
  (.leaf 40844175006811) (.empty)))))) (.node (.node (.node (.node (.node (.leaf 108116872900611)
  (.empty)) (.empty)) (.empty)) (.node (.empty) (.node (.empty) (.node (.leaf 1438096783810171)
  (.empty))))) (.node (.empty) (.node (.node (.empty) (.node (.leaf 9603814315105) (.empty)))
  (.node (.empty) (.node (.leaf 12080287674514) (.empty)))))))))) (.node (.node (.node (.node
  (.node (.node (.node (.node (.node (.leaf 328567964621349) (.empty)) (.empty)) (.empty))
  (.empty)) (.node (.node (.node (.node (.leaf 24678548316034) (.empty)) (.empty)) (.empty))
  (.node (.empty) (.node (.empty) (.node (.leaf 56985215321252) (.empty)))))) (.node (.node (.node
  (.empty) (.node (.empty) (.node (.leaf 122833341287816) (.empty)))) (.node (.empty) (.node
  (.empty) (.node (.leaf 82814727004491) (.empty))))) (.node (.empty) (.node (.node (.node (.leaf
  44517504606720) (.empty)) (.node (.leaf 219481336788814) (.empty))) (.node (.empty) (.node
  (.leaf 37305301311706) (.empty))))))) (.node (.node (.node (.node (.node (.node (.leaf
  104469260854752) (.empty)) (.empty)) (.node (.empty) (.node (.leaf 40373991913855) (.empty))))
  (.empty)) (.node (.node (.node (.node (.leaf 46786468247659) (.empty)) (.node (.leaf
  21464776901647) (.empty))) (.empty)) (.node (.empty) (.node (.empty) (.node (.leaf
  24929484328728) (.empty)))))) (.node (.node (.node (.node (.node (.leaf 50615244463214)
  (.empty)) (.empty)) (.node (.empty) (.node (.leaf 353407026216713) (.empty)))) (.node (.empty)
  (.node (.empty) (.node (.leaf 215102740173731) (.empty))))) (.node (.empty) (.node (.node
  (.empty) (.node (.leaf 15303771721141) (.empty))) (.node (.empty) (.node (.leaf 25132669785977)
  (.empty)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 176645228892602)
  (.empty)) (.empty)) (.empty)) (.empty)) (.node (.node (.node (.node (.leaf 18676251004200)
  (.empty)) (.empty)) (.empty)) (.node (.empty) (.node (.empty) (.node (.leaf 177106848201893)
  (.empty)))))) (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf 120539806308074)
  (.empty)))) (.node (.empty) (.node (.empty) (.node (.leaf 34522090393606) (.empty))))) (.node
  (.empty) (.node (.node (.empty) (.node (.leaf 11942820068620) (.empty))) (.node (.empty) (.node
  (.leaf 178498460804433) (.empty))))))) (.node (.node (.node (.node (.node (.node (.leaf
  86981070743124) (.empty)) (.empty)) (.node (.empty) (.node (.leaf 41617602527310) (.empty))))
  (.node (.empty) (.node (.empty) (.node (.leaf 84674389471475) (.empty))))) (.node (.node (.node
  (.empty) (.node (.leaf 7197009387215) (.empty))) (.empty)) (.node (.node (.node (.leaf
  13882823446744) (.empty)) (.node (.leaf 57212750980918) (.empty))) (.node (.empty) (.node (.leaf
  1836691730568022) (.empty)))))) (.node (.node (.node (.node (.node (.leaf 51382052658512)
  (.empty)) (.empty)) (.empty)) (.node (.empty) (.node (.empty) (.node (.leaf 1876804631570147)
  (.empty))))) (.node (.empty) (.node (.node (.empty) (.node (.leaf 23717327086208) (.empty)))
  (.node (.empty) (.node (.leaf 93186965406805) (.empty))))))))) (.node (.node (.node (.node
  (.node (.node (.node (.node (.leaf 131265052144736) (.empty)) (.empty)) (.empty)) (.empty))
  (.node (.node (.node (.node (.leaf 46262777367992) (.empty)) (.node (.leaf 7940101060065)
  (.empty))) (.empty)) (.node (.empty) (.node (.empty) (.node (.leaf 87440174082225) (.empty))))))
  (.node (.node (.node (.node (.node (.leaf 30054190566351) (.empty)) (.empty)) (.node (.empty)
  (.node (.leaf 55511371743626) (.empty)))) (.node (.empty) (.node (.empty) (.node (.leaf
  30659472299023) (.empty))))) (.node (.empty) (.node (.node (.node (.leaf 136618146788593)
  (.empty)) (.node (.leaf 16426830066185) (.empty))) (.node (.empty) (.node (.leaf 77440746267710)
  (.empty))))))) (.node (.node (.node (.node (.node (.node (.leaf 55182357277381) (.empty))
  (.empty)) (.node (.empty) (.node (.leaf 32538628574169) (.empty)))) (.empty)) (.node (.node
  (.node (.node (.leaf 77434976676014) (.empty)) (.node (.leaf 8976426837252) (.empty))) (.empty))
  (.node (.node (.node (.leaf 19927185950848) (.empty)) (.empty)) (.node (.empty) (.node (.leaf
  62752813463260) (.empty)))))) (.node (.node (.node (.node (.node (.leaf 56405882760660)
  (.empty)) (.empty)) (.empty)) (.node (.empty) (.node (.empty) (.node (.leaf 128686392248905)
  (.empty))))) (.node (.empty) (.node (.node (.empty) (.node (.leaf 133872417170745) (.empty)))
  (.node (.empty) (.node (.leaf 10796678910760) (.empty)))))))) (.node (.node (.node (.node (.node
  (.node (.node (.leaf 2438948673410532) (.empty)) (.empty)) (.node (.empty) (.node (.leaf
  26390088562478) (.empty)))) (.empty)) (.node (.node (.node (.node (.leaf 27198623014484)
  (.empty)) (.node (.leaf 91052406786669) (.empty))) (.empty)) (.node (.empty) (.node (.empty)
  (.node (.leaf 42303097322067) (.empty)))))) (.node (.node (.node (.empty) (.node (.empty) (.node
  (.leaf 245073546037878) (.empty)))) (.node (.empty) (.node (.empty) (.node (.leaf
  238728194149212) (.empty))))) (.node (.empty) (.node (.node (.empty) (.node (.leaf
  12879625000993) (.empty))) (.node (.empty) (.node (.leaf 26273034490428) (.empty))))))) (.node
  (.node (.node (.node (.node (.node (.leaf 146909656595970) (.empty)) (.empty)) (.node (.empty)
  (.node (.leaf 42811583545591) (.empty)))) (.node (.empty) (.node (.empty) (.node (.leaf
  49405084011129) (.empty))))) (.node (.node (.node (.empty) (.node (.leaf 52932390810323)
  (.empty))) (.empty)) (.node (.node (.node (.leaf 33701500575627) (.empty)) (.node (.leaf
  37023488728461) (.empty))) (.node (.empty) (.node (.leaf 83688532496214) (.empty)))))) (.node
  (.node (.node (.node (.node (.leaf 40493516617022) (.empty)) (.empty)) (.empty)) (.node (.empty)
  (.node (.empty) (.node (.leaf 86778683730051) (.empty))))) (.node (.empty) (.node (.node
  (.empty) (.node (.leaf 34580855026120) (.empty))) (.node (.empty) (.node (.leaf 48755922281898)
  (.empty)))))))))))

/-- Certificate definition `quadSub1_5`. -/
def quadSub1_5 : NatTree :=
  .node (.node (.node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf
  648594119307017) (.leaf 16101288317784)) (.empty)) (.node (.empty) (.node (.leaf 26394810391822)
  (.empty)))) (.empty)) (.node (.node (.node (.node (.leaf 56481438231420) (.empty)) (.empty))
  (.empty)) (.node (.empty) (.node (.empty) (.node (.leaf 429507420154448) (.empty)))))) (.node
  (.node (.node (.node (.node (.leaf 136560541934556) (.empty)) (.empty)) (.node (.empty) (.node
  (.leaf 42734017768120) (.empty)))) (.node (.empty) (.node (.empty) (.node (.leaf 55469606697868)
  (.empty))))) (.node (.empty) (.node (.node (.node (.leaf 12832596631889) (.empty)) (.node (.leaf
  24627611273233) (.empty))) (.node (.empty) (.node (.leaf 53845324490792) (.empty))))))) (.node
  (.node (.node (.node (.node (.node (.leaf 102136230593283) (.empty)) (.empty)) (.empty))
  (.empty)) (.node (.node (.node (.node (.leaf 53597147029286) (.empty)) (.node (.leaf
  85957481000202) (.empty))) (.empty)) (.node (.empty) (.node (.empty) (.node (.leaf
  46563211421155) (.empty)))))) (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf
  686318828495888) (.empty)))) (.node (.empty) (.node (.empty) (.node (.leaf 127300993248569)
  (.empty))))) (.node (.empty) (.node (.node (.empty) (.node (.leaf 63605073243897) (.empty)))
  (.node (.empty) (.node (.leaf 23586156054498) (.empty)))))))) (.node (.node (.node (.node (.node
  (.node (.node (.leaf 76186642023629) (.empty)) (.empty)) (.empty)) (.empty)) (.node (.node
  (.node (.node (.leaf 24304002495130) (.empty)) (.empty)) (.empty)) (.node (.empty) (.node
  (.empty) (.node (.leaf 298671296497220) (.empty)))))) (.node (.node (.node (.empty) (.node
  (.empty) (.node (.leaf 79504069772898) (.empty)))) (.node (.empty) (.node (.empty) (.node (.leaf
  80459835248788) (.empty))))) (.node (.empty) (.node (.node (.node (.leaf 58010547933298)
  (.empty)) (.node (.leaf 62075361517357) (.empty))) (.node (.empty) (.node (.leaf
  388722944940072) (.empty))))))) (.node (.node (.node (.node (.node (.node (.leaf 60256381881007)
  (.empty)) (.empty)) (.node (.empty) (.node (.leaf 40275831159665) (.empty)))) (.empty)) (.node
  (.node (.node (.node (.leaf 54886179695040) (.empty)) (.node (.leaf 46927696664787) (.empty)))
  (.empty)) (.node (.node (.node (.leaf 10563928113079) (.empty)) (.empty)) (.node (.empty) (.node
  (.leaf 29566081278053) (.empty)))))) (.node (.node (.node (.node (.node (.leaf 20247685170175)
  (.empty)) (.empty)) (.empty)) (.node (.empty) (.node (.empty) (.node (.leaf 155465509837528)
  (.empty))))) (.node (.empty) (.node (.node (.empty) (.node (.leaf 29504082919795) (.empty)))
  (.node (.empty) (.node (.leaf 19792320085147) (.empty))))))))) (.node (.node (.node (.node
  (.node (.node (.node (.node (.leaf 326499902798009) (.empty)) (.empty)) (.empty)) (.empty))
  (.node (.node (.node (.node (.leaf 39787256948423) (.empty)) (.empty)) (.empty)) (.node (.empty)
  (.node (.empty) (.node (.leaf 75409965981336) (.empty)))))) (.node (.node (.node (.node (.node
  (.leaf 38304829967250) (.empty)) (.empty)) (.node (.empty) (.node (.leaf 63495116600024)
  (.empty)))) (.node (.empty) (.node (.empty) (.node (.leaf 61798601758873) (.empty))))) (.node
  (.empty) (.node (.node (.node (.leaf 27609075412048) (.empty)) (.node (.leaf 27408701009394)
  (.empty))) (.node (.empty) (.node (.leaf 59918544018393) (.empty))))))) (.node (.node (.node
  (.node (.node (.node (.leaf 105567879688507) (.empty)) (.empty)) (.node (.empty) (.node (.leaf
  110473983164432) (.empty)))) (.empty)) (.node (.node (.node (.node (.leaf 29910919704531)
  (.empty)) (.node (.leaf 14394888662970) (.empty))) (.empty)) (.node (.node (.node (.leaf
  439465200921786) (.empty)) (.empty)) (.node (.empty) (.node (.leaf 18231260052208) (.empty))))))
  (.node (.node (.node (.node (.node (.leaf 17573813657134) (.empty)) (.empty)) (.empty)) (.node
  (.empty) (.node (.empty) (.node (.leaf 91719052941408) (.empty))))) (.node (.empty) (.node
  (.node (.empty) (.node (.leaf 22856070453327) (.empty))) (.node (.empty) (.node (.leaf
  58416495533946) (.empty)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf
  69776053025835) (.empty)) (.empty)) (.node (.empty) (.node (.leaf 47104388974452) (.empty))))
  (.empty)) (.node (.node (.node (.node (.leaf 19471367652589) (.empty)) (.node (.leaf
  14545141578608) (.empty))) (.empty)) (.node (.empty) (.node (.empty) (.node (.leaf
  48147339958690) (.empty)))))) (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf
  60302352809344) (.empty)))) (.node (.empty) (.node (.empty) (.node (.leaf 53729971184259)
  (.empty))))) (.node (.empty) (.node (.node (.node (.leaf 13446135534440) (.empty)) (.node (.leaf
  37020351424399) (.empty))) (.node (.empty) (.node (.leaf 167838048696477) (.empty))))))) (.node
  (.node (.node (.node (.node (.node (.leaf 242736032100282) (.empty)) (.empty)) (.node (.empty)
  (.node (.leaf 53650776777704) (.empty)))) (.node (.empty) (.node (.empty) (.node (.leaf
  169483416904292) (.empty))))) (.node (.node (.node (.empty) (.node (.leaf 17434374480718)
  (.empty))) (.empty)) (.node (.node (.node (.leaf 8271742114338) (.empty)) (.node (.leaf
  30378410870462) (.empty))) (.node (.empty) (.node (.leaf 106287549621757) (.empty)))))) (.node
  (.node (.node (.node (.node (.leaf 757905799534017) (.empty)) (.empty)) (.empty)) (.node
  (.empty) (.node (.empty) (.node (.leaf 3207861963457583) (.empty))))) (.node (.empty) (.node
  (.node (.empty) (.node (.leaf 15950540691455) (.empty))) (.node (.empty) (.node (.leaf
  10537091718280) (.empty)))))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.node
  (.leaf 225921591453681) (.empty)) (.empty)) (.empty)) (.empty)) (.node (.node (.node (.node
  (.leaf 18952111085776) (.empty)) (.empty)) (.empty)) (.node (.empty) (.node (.empty) (.node
  (.leaf 87659363882604) (.empty)))))) (.node (.node (.node (.node (.node (.leaf 34071950916423)
  (.empty)) (.empty)) (.node (.empty) (.node (.leaf 40859605143635) (.empty)))) (.node (.empty)
  (.node (.empty) (.node (.leaf 55094963861656) (.empty))))) (.node (.empty) (.node (.node (.node
  (.leaf 96307567957914) (.empty)) (.node (.leaf 38314217699714) (.empty))) (.node (.empty) (.node
  (.leaf 32694875548206) (.empty))))))) (.node (.node (.node (.node (.node (.node (.leaf
  73803877238612) (.empty)) (.empty)) (.node (.empty) (.node (.leaf 45046894170265) (.empty))))
  (.empty)) (.node (.node (.node (.node (.leaf 109689170068698) (.empty)) (.node (.leaf
  8557261324423) (.empty))) (.empty)) (.node (.empty) (.node (.empty) (.node (.leaf
  94418716465856) (.empty)))))) (.node (.node (.node (.node (.node (.leaf 287740719656702)
  (.empty)) (.empty)) (.node (.empty) (.node (.leaf 177229812339411) (.empty)))) (.node (.empty)
  (.node (.empty) (.node (.leaf 1840747642809746) (.empty))))) (.node (.empty) (.node (.node
  (.empty) (.node (.leaf 28361345342908) (.empty))) (.node (.empty) (.node (.leaf 26742249243840)
  (.empty)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 303560574187585)
  (.empty)) (.empty)) (.empty)) (.empty)) (.node (.node (.node (.node (.leaf 36053821347651)
  (.empty)) (.empty)) (.empty)) (.node (.empty) (.node (.empty) (.node (.leaf 139576998518112)
  (.empty)))))) (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf 68615798380336)
  (.empty)))) (.node (.empty) (.node (.empty) (.node (.leaf 34295630622618) (.empty))))) (.node
  (.empty) (.node (.node (.empty) (.node (.leaf 13712319049485) (.empty))) (.node (.empty) (.node
  (.leaf 313474497636028) (.empty))))))) (.node (.node (.node (.node (.node (.node (.leaf
  52261083197959) (.empty)) (.empty)) (.node (.empty) (.node (.leaf 66443030642102) (.empty))))
  (.node (.empty) (.node (.empty) (.node (.leaf 111313120414480) (.empty))))) (.node (.node (.node
  (.node (.leaf 169592299660124) (.empty)) (.node (.leaf 11090091297228) (.empty))) (.empty))
  (.node (.node (.node (.leaf 8000129073035) (.empty)) (.node (.leaf 169684236283647) (.empty)))
  (.node (.empty) (.node (.leaf 174449301881666) (.empty)))))) (.node (.node (.node (.node (.node
  (.leaf 25678907884861) (.empty)) (.empty)) (.empty)) (.node (.empty) (.node (.empty) (.node
  (.leaf 122694896169836) (.empty))))) (.node (.empty) (.node (.node (.empty) (.node (.leaf
  84223634960903) (.empty))) (.node (.empty) (.node (.leaf 56839092369965) (.empty))))))))) (.node
  (.node (.node (.node (.node (.node (.node (.node (.leaf 413320846768231) (.empty)) (.empty))
  (.empty)) (.empty)) (.node (.node (.node (.node (.leaf 78537386677555) (.empty)) (.node (.leaf
  27352852477893) (.empty))) (.empty)) (.node (.empty) (.node (.empty) (.node (.leaf
  78441838086318) (.empty)))))) (.node (.node (.node (.node (.node (.leaf 32434055741217)
  (.empty)) (.empty)) (.node (.empty) (.node (.leaf 135305354607776) (.empty)))) (.node (.empty)
  (.node (.empty) (.node (.leaf 41573053831280) (.empty))))) (.node (.empty) (.node (.node (.node
  (.leaf 28317291240537) (.empty)) (.node (.leaf 32756961540906) (.empty))) (.node (.empty) (.node
  (.leaf 66933574974065) (.empty))))))) (.node (.node (.node (.node (.node (.node (.leaf
  54661258025985) (.empty)) (.empty)) (.node (.empty) (.node (.leaf 62347969028040) (.empty))))
  (.empty)) (.node (.node (.node (.node (.leaf 44486562071910) (.empty)) (.node (.leaf
  8785244133436) (.empty))) (.empty)) (.node (.node (.node (.leaf 13546621167835) (.empty))
  (.empty)) (.node (.empty) (.node (.leaf 79054787336277) (.empty)))))) (.node (.node (.node
  (.node (.node (.leaf 16371623375743) (.empty)) (.empty)) (.empty)) (.node (.empty) (.node
  (.empty) (.node (.leaf 142739045257670) (.empty))))) (.node (.empty) (.node (.node (.empty)
  (.node (.leaf 42550370237458) (.empty))) (.node (.empty) (.node (.leaf 25597664261358)
  (.empty)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 382048437744480)
  (.empty)) (.empty)) (.node (.empty) (.node (.leaf 31049762820580) (.empty)))) (.empty)) (.node
  (.node (.node (.node (.leaf 38970952948088) (.empty)) (.node (.leaf 136529543334539) (.empty)))
  (.empty)) (.node (.empty) (.node (.empty) (.node (.leaf 25705081892446) (.empty)))))) (.node
  (.node (.node (.empty) (.node (.empty) (.node (.leaf 107322113742121) (.empty)))) (.node
  (.empty) (.node (.empty) (.node (.leaf 302405550779060) (.empty))))) (.node (.empty) (.node
  (.node (.empty) (.node (.leaf 13886259171659) (.empty))) (.node (.empty) (.node (.leaf
  19266019076734) (.empty))))))) (.node (.node (.node (.node (.node (.node (.leaf 264297191741542)
  (.empty)) (.empty)) (.node (.empty) (.node (.leaf 73139369595909) (.empty)))) (.node (.empty)
  (.node (.empty) (.node (.leaf 108598590295049) (.empty))))) (.node (.node (.node (.empty) (.node
  (.leaf 31370618948244) (.empty))) (.empty)) (.node (.node (.node (.leaf 125434237138187)
  (.empty)) (.node (.leaf 29922877162190) (.empty))) (.node (.empty) (.node (.leaf 84248144819169)
  (.empty)))))) (.node (.node (.node (.node (.node (.leaf 28073691508472) (.empty)) (.empty))
  (.empty)) (.node (.empty) (.node (.empty) (.node (.leaf 141176139051348) (.empty))))) (.node
  (.empty) (.node (.node (.empty) (.node (.leaf 20210074826973) (.empty))) (.node (.empty) (.node
  (.leaf 356779327950492) (.empty))))))))))) (.node (.node (.node (.node (.node (.node (.node
  (.node (.node (.node (.leaf 1623426736297254) (.empty)) (.empty)) (.empty)) (.empty)) (.node
  (.node (.node (.node (.leaf 58710553274490) (.empty)) (.empty)) (.empty)) (.node (.empty) (.node
  (.empty) (.node (.leaf 397091272731618) (.empty)))))) (.node (.node (.node (.node (.node (.leaf
  204164137591278) (.empty)) (.empty)) (.node (.empty) (.node (.leaf 35713689508131) (.empty))))
  (.node (.empty) (.node (.empty) (.node (.leaf 51597871942378) (.empty))))) (.node (.empty)
  (.node (.node (.node (.leaf 13356356642292) (.empty)) (.node (.leaf 16166685237074) (.empty)))
  (.node (.empty) (.node (.leaf 24763359958659) (.empty))))))) (.node (.node (.node (.node (.node
  (.node (.leaf 51477070478087) (.empty)) (.empty)) (.node (.empty) (.node (.leaf 24420630793822)
  (.empty)))) (.empty)) (.node (.node (.node (.node (.leaf 34464716049500) (.empty)) (.node (.leaf
  29206905723437) (.empty))) (.empty)) (.node (.empty) (.node (.empty) (.node (.leaf
  33784704868489) (.empty)))))) (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf
  168823911978335) (.empty)))) (.node (.empty) (.node (.empty) (.node (.leaf 89461017742600)
  (.empty))))) (.node (.empty) (.node (.node (.empty) (.node (.leaf 22985365116020) (.empty)))
  (.node (.empty) (.node (.leaf 43243299896466) (.empty)))))))) (.node (.node (.node (.node (.node
  (.node (.node (.leaf 160907062871140) (.empty)) (.empty)) (.empty)) (.empty)) (.node (.node
  (.node (.node (.leaf 25937354092598) (.empty)) (.empty)) (.empty)) (.node (.empty) (.node
  (.empty) (.node (.leaf 181139562893549) (.empty)))))) (.node (.node (.node (.empty) (.node
  (.empty) (.node (.leaf 125568685038365) (.empty)))) (.node (.empty) (.node (.empty) (.node
  (.leaf 70875687791522) (.empty))))) (.node (.empty) (.node (.node (.empty) (.node (.leaf
  28464660698098) (.empty))) (.node (.empty) (.node (.leaf 122090204773076) (.empty))))))) (.node
  (.node (.node (.node (.node (.node (.leaf 71026100668777) (.empty)) (.empty)) (.node (.empty)
  (.node (.leaf 61000660277888) (.empty)))) (.empty)) (.node (.node (.node (.node (.leaf
  47384124831586) (.empty)) (.node (.leaf 6015970947692) (.empty))) (.empty)) (.node (.node (.node
  (.leaf 186315233983009) (.empty)) (.node (.leaf 67571136100132) (.empty))) (.node (.empty)
  (.node (.leaf 72800845722977) (.empty)))))) (.node (.node (.node (.node (.node (.leaf
  45241277816658) (.empty)) (.empty)) (.empty)) (.node (.empty) (.node (.empty) (.node (.leaf
  135903037368126) (.empty))))) (.node (.empty) (.node (.node (.empty) (.node (.leaf
  50005651376375) (.empty))) (.node (.empty) (.node (.leaf 93893797223190) (.empty))))))))) (.node
  (.node (.node (.node (.node (.node (.node (.node (.leaf 191269853331129) (.empty)) (.empty))
  (.empty)) (.empty)) (.node (.node (.node (.node (.leaf 52829910358112) (.empty)) (.node (.leaf
  43437719003646) (.empty))) (.empty)) (.node (.empty) (.node (.empty) (.node (.leaf
  70828439965138) (.empty)))))) (.node (.node (.node (.node (.node (.leaf 44740349926809)
  (.empty)) (.empty)) (.node (.empty) (.node (.leaf 37823745013424) (.empty)))) (.node (.empty)
  (.node (.empty) (.node (.leaf 43011069812295) (.empty))))) (.node (.empty) (.node (.node (.node
  (.leaf 17623963031679) (.empty)) (.node (.leaf 14675925842950) (.empty))) (.node (.empty) (.node
  (.leaf 102700654096154) (.empty))))))) (.node (.node (.node (.node (.node (.node (.leaf
  40033708143880) (.empty)) (.empty)) (.node (.empty) (.node (.leaf 1235493474968453) (.empty))))
  (.empty)) (.node (.node (.node (.node (.leaf 41232227746039) (.empty)) (.node (.leaf
  22926866512764) (.empty))) (.empty)) (.node (.node (.node (.leaf 50755572896012) (.empty))
  (.empty)) (.node (.empty) (.node (.leaf 44244875200593) (.empty)))))) (.node (.node (.node
  (.node (.node (.leaf 36940419037885) (.empty)) (.empty)) (.empty)) (.node (.empty) (.node
  (.empty) (.node (.leaf 50112025009663) (.empty))))) (.node (.empty) (.node (.node (.empty)
  (.node (.leaf 110510524944262) (.empty))) (.node (.empty) (.node (.leaf 50835347226249)
  (.empty)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 193512019203509)
  (.empty)) (.empty)) (.node (.empty) (.node (.leaf 14992203941855) (.empty)))) (.empty)) (.node
  (.node (.node (.node (.leaf 74039913994425) (.empty)) (.node (.leaf 9840993151561) (.empty)))
  (.empty)) (.node (.empty) (.node (.empty) (.node (.leaf 152731793880373) (.empty)))))) (.node
  (.node (.node (.empty) (.node (.empty) (.node (.leaf 74108430115356) (.empty)))) (.node (.empty)
  (.node (.empty) (.node (.leaf 3065069880060744) (.empty))))) (.node (.empty) (.node (.node
  (.node (.leaf 14832318901729) (.empty)) (.node (.leaf 34692858894844) (.empty))) (.node (.empty)
  (.node (.leaf 250151632226826) (.empty))))))) (.node (.node (.node (.node (.node (.node (.leaf
  84402504880446) (.empty)) (.empty)) (.node (.empty) (.node (.leaf 50858576231523) (.empty))))
  (.node (.empty) (.node (.empty) (.node (.leaf 59707476659920) (.empty))))) (.node (.node (.node
  (.empty) (.node (.leaf 15473395888976) (.empty))) (.empty)) (.node (.node (.node (.leaf
  28040585812838) (.empty)) (.node (.leaf 39816693392445) (.empty))) (.node (.empty) (.node (.leaf
  34911741997775) (.empty)))))) (.node (.node (.node (.node (.node (.leaf 65181733878405)
  (.empty)) (.empty)) (.empty)) (.node (.empty) (.node (.empty) (.node (.leaf 281350034320060)
  (.empty))))) (.node (.empty) (.node (.node (.empty) (.node (.leaf 15792106191445) (.empty)))
  (.node (.empty) (.node (.leaf 14399564912003) (.empty)))))))))) (.node (.node (.node (.node
  (.node (.node (.node (.node (.node (.leaf 236004149466155) (.empty)) (.empty)) (.empty))
  (.empty)) (.node (.node (.node (.node (.leaf 43764872953893) (.empty)) (.empty)) (.empty))
  (.node (.empty) (.node (.empty) (.node (.leaf 58324954909895) (.empty)))))) (.node (.node (.node
  (.empty) (.node (.empty) (.node (.leaf 53657206161710) (.empty)))) (.node (.empty) (.node
  (.empty) (.node (.leaf 85509805129215) (.empty))))) (.node (.empty) (.node (.node (.node (.leaf
  188202820756281) (.empty)) (.node (.leaf 45888954826905) (.empty))) (.node (.empty) (.node
  (.leaf 141257206960008) (.empty))))))) (.node (.node (.node (.node (.node (.node (.leaf
  115027145785945) (.empty)) (.empty)) (.node (.empty) (.node (.leaf 30995913804378) (.empty))))
  (.empty)) (.node (.node (.node (.node (.leaf 27173337239665) (.empty)) (.node (.leaf
  95387710817880) (.empty))) (.empty)) (.node (.empty) (.node (.empty) (.node (.leaf
  23261721453915) (.empty)))))) (.node (.node (.node (.node (.node (.leaf 61161794805432)
  (.empty)) (.empty)) (.node (.empty) (.node (.leaf 809051972968766) (.empty)))) (.node (.empty)
  (.node (.empty) (.node (.leaf 59525932426138) (.empty))))) (.node (.empty) (.node (.node
  (.empty) (.node (.leaf 21662565259308) (.empty))) (.node (.empty) (.node (.leaf 62789970123072)
  (.empty)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 174749833646362)
  (.empty)) (.empty)) (.node (.empty) (.node (.leaf 194241915138032) (.empty)))) (.empty)) (.node
  (.node (.node (.node (.leaf 36486395481589) (.empty)) (.node (.leaf 34649778357608) (.empty)))
  (.empty)) (.node (.empty) (.node (.empty) (.node (.leaf 300907376197415) (.empty)))))) (.node
  (.node (.node (.empty) (.node (.empty) (.node (.leaf 241628227416548) (.empty)))) (.node
  (.empty) (.node (.empty) (.node (.leaf 27325839230856) (.empty))))) (.node (.empty) (.node
  (.node (.empty) (.node (.leaf 22671654332342) (.empty))) (.node (.empty) (.node (.leaf
  71846802143311) (.empty))))))) (.node (.node (.node (.node (.node (.node (.leaf 50319317679055)
  (.empty)) (.empty)) (.node (.empty) (.node (.leaf 23052398174293) (.empty)))) (.node (.empty)
  (.node (.empty) (.node (.leaf 97186250606896) (.empty))))) (.node (.node (.node (.empty) (.node
  (.leaf 15730897572911) (.empty))) (.empty)) (.node (.node (.node (.leaf 17478556332182)
  (.empty)) (.node (.leaf 32463274866902) (.empty))) (.node (.empty) (.node (.leaf
  230905486038120) (.empty)))))) (.node (.node (.node (.node (.node (.leaf 96919194471136)
  (.empty)) (.empty)) (.empty)) (.node (.empty) (.node (.empty) (.node (.leaf 1417914005314119)
  (.empty))))) (.node (.empty) (.node (.node (.empty) (.node (.leaf 11167269893181) (.empty)))
  (.node (.empty) (.node (.leaf 12182955746728) (.empty))))))))) (.node (.node (.node (.node
  (.node (.node (.node (.node (.leaf 115205597137752) (.empty)) (.empty)) (.empty)) (.empty))
  (.node (.node (.node (.node (.leaf 29836728003775) (.empty)) (.node (.leaf 13371432304439)
  (.empty))) (.empty)) (.node (.empty) (.node (.empty) (.node (.leaf 53338679215928) (.empty))))))
  (.node (.node (.node (.node (.node (.leaf 49921897610931) (.empty)) (.empty)) (.node (.empty)
  (.node (.leaf 78844013189659) (.empty)))) (.node (.empty) (.node (.empty) (.node (.leaf
  23286815682568) (.empty))))) (.node (.empty) (.node (.node (.node (.leaf 56936328782271)
  (.empty)) (.node (.leaf 68731949859896) (.empty))) (.node (.empty) (.node (.leaf 51117295403369)
  (.empty))))))) (.node (.node (.node (.node (.node (.node (.leaf 182858747085687) (.empty))
  (.empty)) (.node (.empty) (.node (.leaf 28479150855944) (.empty)))) (.empty)) (.node (.node
  (.node (.node (.leaf 190127769358787) (.empty)) (.node (.leaf 20819779993784) (.empty)))
  (.empty)) (.node (.node (.node (.leaf 22688626543561) (.empty)) (.empty)) (.node (.empty) (.node
  (.leaf 51485201450842) (.empty)))))) (.node (.node (.node (.node (.node (.leaf 364224796375408)
  (.empty)) (.empty)) (.empty)) (.node (.empty) (.node (.empty) (.node (.leaf 615459768910443)
  (.empty))))) (.node (.empty) (.node (.node (.empty) (.node (.leaf 79257451147643) (.empty)))
  (.node (.empty) (.node (.leaf 17263633993809) (.empty)))))))) (.node (.node (.node (.node (.node
  (.node (.node (.leaf 242164661239194) (.empty)) (.empty)) (.node (.empty) (.node (.leaf
  16044446061377) (.empty)))) (.empty)) (.node (.node (.node (.node (.leaf 31664953991185)
  (.empty)) (.node (.leaf 37778773898900) (.empty))) (.empty)) (.node (.empty) (.node (.empty)
  (.node (.leaf 31648279553736) (.empty)))))) (.node (.node (.node (.empty) (.node (.empty) (.node
  (.leaf 127262703517102) (.empty)))) (.node (.empty) (.node (.empty) (.node (.leaf
  97947336689630) (.empty))))) (.node (.empty) (.node (.node (.empty) (.node (.leaf
  20589812022523) (.empty))) (.node (.empty) (.node (.leaf 23669015701003) (.empty))))))) (.node
  (.node (.node (.node (.node (.node (.leaf 115255963394341) (.empty)) (.empty)) (.node (.empty)
  (.node (.leaf 113786495940755) (.empty)))) (.node (.empty) (.node (.empty) (.node (.leaf
  87386027076249) (.empty))))) (.node (.empty) (.node (.node (.node (.leaf 15822466903558)
  (.empty)) (.node (.leaf 76813390630715) (.empty))) (.node (.empty) (.node (.leaf
  136443797933583) (.empty)))))) (.node (.node (.node (.node (.node (.leaf 37351293135228)
  (.empty)) (.empty)) (.empty)) (.node (.empty) (.node (.empty) (.node (.leaf 230614308112890)
  (.empty))))) (.node (.empty) (.node (.node (.empty) (.node (.leaf 14811793337830) (.empty)))
  (.node (.empty) (.node (.leaf 77505646312116) (.empty)))))))))))

/-- Certificate definition `quadSub1_6`. -/
def quadSub1_6 : NatTree :=
  .node (.node (.node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf
  1518641556996812) (.leaf 20359541136500)) (.empty)) (.node (.empty) (.node (.leaf
  39179877136066) (.empty)))) (.empty)) (.node (.node (.node (.node (.leaf 30941632138192)
  (.empty)) (.empty)) (.empty)) (.node (.empty) (.node (.empty) (.node (.leaf 133879240223920)
  (.empty)))))) (.node (.node (.node (.node (.node (.leaf 53612388993428) (.empty)) (.empty))
  (.node (.empty) (.node (.leaf 70441558625422) (.empty)))) (.node (.empty) (.node (.empty) (.node
  (.leaf 48367512227136) (.empty))))) (.node (.empty) (.node (.node (.node (.leaf 116817865092791)
  (.empty)) (.node (.leaf 20167849798283) (.empty))) (.node (.empty) (.node (.leaf 83232426367871)
  (.empty))))))) (.node (.node (.node (.node (.node (.node (.leaf 90635738479918) (.empty))
  (.empty)) (.empty)) (.empty)) (.node (.node (.node (.node (.leaf 64563376342727) (.empty))
  (.node (.leaf 154394559673799) (.empty))) (.empty)) (.node (.empty) (.node (.empty) (.node
  (.leaf 35641743781699) (.empty)))))) (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf
  130842512112460) (.empty)))) (.node (.empty) (.node (.empty) (.node (.leaf 138230664246300)
  (.empty))))) (.node (.empty) (.node (.node (.empty) (.node (.leaf 31610723609818) (.empty)))
  (.node (.empty) (.node (.leaf 16445663971694) (.empty)))))))) (.node (.node (.node (.node (.node
  (.node (.node (.leaf 401794604201040) (.empty)) (.empty)) (.empty)) (.empty)) (.node (.node
  (.node (.node (.leaf 32815854485998) (.empty)) (.empty)) (.empty)) (.node (.empty) (.node
  (.empty) (.node (.leaf 148366010840784) (.empty)))))) (.node (.node (.node (.node (.node (.leaf
  310781897412660) (.empty)) (.empty)) (.node (.empty) (.node (.leaf 95898975647134) (.empty))))
  (.node (.empty) (.node (.empty) (.node (.leaf 71726339652539) (.empty))))) (.node (.empty)
  (.node (.node (.node (.leaf 40742787508217) (.empty)) (.node (.leaf 25250531766183) (.empty)))
  (.node (.empty) (.node (.leaf 55588254629474) (.empty))))))) (.node (.node (.node (.node (.node
  (.node (.leaf 35864875166480) (.empty)) (.empty)) (.node (.empty) (.node (.leaf 33695585931475)
  (.empty)))) (.empty)) (.node (.node (.node (.node (.leaf 43242369238308) (.empty)) (.node (.leaf
  14521241950643) (.empty))) (.empty)) (.node (.node (.node (.leaf 19373282265989) (.empty))
  (.empty)) (.node (.empty) (.node (.leaf 53970280999683) (.empty)))))) (.node (.node (.node
  (.node (.node (.leaf 17126351324899) (.empty)) (.empty)) (.empty)) (.node (.empty) (.node
  (.empty) (.node (.leaf 184470296734402) (.empty))))) (.node (.empty) (.node (.node (.empty)
  (.node (.leaf 64021315932488) (.empty))) (.node (.empty) (.node (.leaf 68872923269933)
  (.empty))))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 224517044492202)
  (.empty)) (.empty)) (.empty)) (.empty)) (.node (.node (.node (.node (.leaf 28414009526233)
  (.empty)) (.empty)) (.empty)) (.node (.empty) (.node (.empty) (.node (.leaf 65688872829688)
  (.empty)))))) (.node (.node (.node (.node (.node (.leaf 27250287524108) (.empty)) (.empty))
  (.node (.empty) (.node (.leaf 141495797527718) (.empty)))) (.node (.empty) (.node (.empty)
  (.node (.leaf 35608218719125) (.empty))))) (.node (.empty) (.node (.node (.node (.leaf
  45437283823636) (.empty)) (.node (.leaf 22432919940059) (.empty))) (.node (.empty) (.node (.leaf
  33332661220616) (.empty))))))) (.node (.node (.node (.node (.node (.node (.leaf 174922223976549)
  (.empty)) (.empty)) (.node (.empty) (.node (.leaf 64801661285773) (.empty)))) (.empty)) (.node
  (.node (.node (.node (.leaf 105406487818240) (.empty)) (.node (.leaf 12993670015231) (.empty)))
  (.empty)) (.node (.empty) (.node (.empty) (.node (.leaf 96663188941590) (.empty)))))) (.node
  (.node (.node (.node (.node (.leaf 23125283728872) (.empty)) (.empty)) (.empty)) (.node (.empty)
  (.node (.empty) (.node (.leaf 304393148233161) (.empty))))) (.node (.empty) (.node (.node
  (.empty) (.node (.leaf 26645761278192) (.empty))) (.node (.empty) (.node (.leaf 382565384445996)
  (.empty)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 136254513178431)
  (.empty)) (.empty)) (.node (.empty) (.node (.leaf 30875172224846) (.empty)))) (.empty)) (.node
  (.node (.node (.node (.leaf 98602376919104) (.empty)) (.node (.leaf 48301353228631) (.empty)))
  (.empty)) (.node (.empty) (.node (.empty) (.node (.leaf 88684308049078) (.empty)))))) (.node
  (.node (.node (.empty) (.node (.empty) (.node (.leaf 71843542896225) (.empty)))) (.node (.empty)
  (.node (.empty) (.node (.leaf 100739771812585) (.empty))))) (.node (.empty) (.node (.node (.node
  (.leaf 15737338763302) (.empty)) (.node (.leaf 20831684915075) (.empty))) (.node (.empty) (.node
  (.leaf 39960545038599) (.empty))))))) (.node (.node (.node (.node (.node (.node (.leaf
  42952020345841) (.empty)) (.empty)) (.node (.empty) (.node (.leaf 116900994462708) (.empty))))
  (.node (.empty) (.node (.empty) (.node (.leaf 58122284364179) (.empty))))) (.node (.node (.node
  (.empty) (.node (.leaf 18727382556795) (.empty))) (.empty)) (.node (.node (.node (.leaf
  25010407718117) (.empty)) (.node (.leaf 139801470655527) (.empty))) (.node (.empty) (.node
  (.leaf 93149744865056) (.empty)))))) (.node (.node (.node (.node (.node (.leaf 118957272289741)
  (.empty)) (.empty)) (.empty)) (.node (.empty) (.node (.empty) (.node (.leaf 1701757660587932)
  (.empty))))) (.node (.empty) (.node (.node (.empty) (.node (.leaf 236304465794591) (.empty)))
  (.node (.empty) (.node (.leaf 21883803710740) (.empty)))))))))) (.node (.node (.node (.node
  (.node (.node (.node (.node (.node (.leaf 284614259601438) (.empty)) (.empty)) (.empty))
  (.empty)) (.node (.node (.node (.node (.leaf 32607451379388) (.empty)) (.empty)) (.empty))
  (.node (.empty) (.node (.empty) (.node (.leaf 118641050168617) (.empty)))))) (.node (.node
  (.node (.node (.node (.leaf 42693354086358) (.empty)) (.empty)) (.node (.empty) (.node (.leaf
  30963729694020) (.empty)))) (.node (.empty) (.node (.empty) (.node (.leaf 81586632443035)
  (.empty))))) (.node (.empty) (.node (.node (.node (.leaf 35512514953611) (.empty)) (.node (.leaf
  25424377824655) (.empty))) (.node (.empty) (.node (.leaf 53182653368576) (.empty))))))) (.node
  (.node (.node (.node (.node (.node (.leaf 59435926240166) (.empty)) (.empty)) (.node (.empty)
  (.node (.leaf 122997196555725) (.empty)))) (.empty)) (.node (.node (.node (.node (.leaf
  22007465972359) (.empty)) (.node (.leaf 11049618500975) (.empty))) (.empty)) (.node (.empty)
  (.node (.empty) (.node (.leaf 25744487312379) (.empty)))))) (.node (.node (.node (.empty) (.node
  (.empty) (.node (.leaf 877222955179572) (.empty)))) (.node (.empty) (.node (.empty) (.node
  (.leaf 117661142440069) (.empty))))) (.node (.empty) (.node (.node (.empty) (.node (.leaf
  40810256893495) (.empty))) (.node (.empty) (.node (.leaf 21353101813266) (.empty)))))))) (.node
  (.node (.node (.node (.node (.node (.node (.leaf 222930407190500) (.empty)) (.empty)) (.empty))
  (.empty)) (.node (.node (.node (.node (.leaf 41273384246809) (.empty)) (.empty)) (.empty))
  (.node (.empty) (.node (.empty) (.node (.leaf 163208447916048) (.empty)))))) (.node (.node
  (.node (.empty) (.node (.empty) (.node (.leaf 100533303188652) (.empty)))) (.node (.empty)
  (.node (.empty) (.node (.leaf 47554614009711) (.empty))))) (.node (.empty) (.node (.node
  (.empty) (.node (.leaf 18116977544192) (.empty))) (.node (.empty) (.node (.leaf
  2419732763252818) (.empty))))))) (.node (.node (.node (.node (.node (.node (.leaf
  94787743174231) (.empty)) (.empty)) (.node (.empty) (.node (.leaf 45363193841075) (.empty))))
  (.empty)) (.node (.node (.node (.node (.leaf 89545913163451) (.empty)) (.node (.leaf
  151760000999204) (.empty))) (.empty)) (.node (.node (.node (.leaf 7325899113408) (.empty))
  (.node (.leaf 35367110674370) (.empty))) (.node (.empty) (.node (.leaf 35212245280879)
  (.empty)))))) (.node (.node (.node (.node (.node (.leaf 76037211140189) (.empty)) (.empty))
  (.empty)) (.node (.empty) (.node (.empty) (.node (.leaf 96400867927710) (.empty))))) (.node
  (.empty) (.node (.node (.empty) (.node (.leaf 29594622442630) (.empty))) (.node (.empty) (.node
  (.leaf 18234078932914) (.empty))))))))) (.node (.node (.node (.node (.node (.node (.node (.node
  (.leaf 127082767014599) (.empty)) (.empty)) (.empty)) (.empty)) (.node (.node (.node (.node
  (.leaf 47909636769585) (.empty)) (.node (.leaf 12676880270078) (.empty))) (.empty)) (.node
  (.empty) (.node (.empty) (.node (.leaf 172520180591820) (.empty)))))) (.node (.node (.node
  (.node (.node (.leaf 24810818056260) (.empty)) (.empty)) (.node (.empty) (.node (.leaf
  106684787381651) (.empty)))) (.node (.empty) (.node (.empty) (.node (.leaf 29067107490572)
  (.empty))))) (.node (.empty) (.node (.node (.node (.leaf 11724591598367) (.empty)) (.node (.leaf
  52253078602655) (.empty))) (.node (.empty) (.node (.leaf 141587019892744) (.empty))))))) (.node
  (.node (.node (.node (.node (.node (.leaf 78004395744514) (.empty)) (.empty)) (.node (.empty)
  (.node (.leaf 56796895240764) (.empty)))) (.empty)) (.node (.node (.node (.node (.leaf
  54749520907733) (.empty)) (.node (.leaf 23375141845619) (.empty))) (.empty)) (.node (.node
  (.node (.leaf 18982404427255) (.empty)) (.empty)) (.node (.empty) (.node (.leaf 65264037247779)
  (.empty)))))) (.node (.node (.node (.node (.node (.leaf 24614037365992) (.empty)) (.empty))
  (.empty)) (.node (.empty) (.node (.empty) (.node (.leaf 63295847347334) (.empty))))) (.node
  (.empty) (.node (.node (.empty) (.node (.leaf 46277788780860) (.empty))) (.node (.empty) (.node
  (.leaf 12950741615483) (.empty)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf
  66626654606106) (.empty)) (.empty)) (.node (.empty) (.node (.leaf 27096449090114) (.empty))))
  (.empty)) (.node (.node (.node (.node (.leaf 20728899851286) (.empty)) (.node (.leaf
  14741215496181) (.empty))) (.empty)) (.node (.empty) (.node (.empty) (.node (.leaf
  31109439672224) (.empty)))))) (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf
  109833002775092) (.empty)))) (.node (.empty) (.node (.empty) (.node (.leaf 231679386401738)
  (.empty))))) (.node (.empty) (.node (.node (.node (.leaf 50503698515862) (.empty)) (.node (.leaf
  37980604750033) (.empty))) (.node (.empty) (.node (.leaf 22553305256527) (.empty))))))) (.node
  (.node (.node (.node (.node (.node (.leaf 2183515420279407) (.empty)) (.empty)) (.node (.empty)
  (.node (.leaf 25918994714806) (.empty)))) (.node (.empty) (.node (.empty) (.node (.leaf
  2779160824315270) (.empty))))) (.node (.node (.node (.empty) (.node (.leaf 41678634163672)
  (.empty))) (.empty)) (.node (.node (.node (.leaf 27437491680029) (.empty)) (.node (.leaf
  29882295438325) (.empty))) (.node (.empty) (.node (.leaf 54755351268869) (.empty)))))) (.node
  (.node (.node (.node (.node (.leaf 158136678225678) (.empty)) (.empty)) (.empty)) (.node
  (.empty) (.node (.empty) (.node (.leaf 1489095032416912) (.empty))))) (.node (.empty) (.node
  (.node (.empty) (.node (.leaf 23838900618094) (.empty))) (.node (.empty) (.node (.leaf
  40404333328104) (.empty))))))))))) (.node (.node (.node (.node (.node (.node (.node (.node
  (.node (.node (.leaf 321406321427923) (.empty)) (.empty)) (.node (.empty) (.node (.leaf
  182115741310895) (.empty)))) (.empty)) (.node (.node (.node (.node (.leaf 40800315131159)
  (.empty)) (.empty)) (.empty)) (.node (.empty) (.node (.empty) (.node (.leaf 286910475623411)
  (.empty)))))) (.node (.node (.node (.node (.node (.leaf 75146229333166) (.empty)) (.empty))
  (.node (.empty) (.node (.leaf 44737665344484) (.empty)))) (.node (.empty) (.node (.empty) (.node
  (.leaf 36620800402722) (.empty))))) (.node (.empty) (.node (.node (.node (.leaf 10360476540344)
  (.empty)) (.node (.leaf 80203056878056) (.empty))) (.node (.empty) (.node (.leaf 66246403459464)
  (.empty))))))) (.node (.node (.node (.node (.node (.node (.leaf 68333176955344) (.empty))
  (.empty)) (.node (.empty) (.node (.leaf 19652152904154) (.empty)))) (.empty)) (.node (.node
  (.node (.node (.leaf 52120505180290) (.empty)) (.node (.leaf 78769167711373) (.empty)))
  (.empty)) (.node (.empty) (.node (.empty) (.node (.leaf 38630297836000) (.empty)))))) (.node
  (.node (.node (.empty) (.node (.empty) (.node (.leaf 132646922488203) (.empty)))) (.node
  (.empty) (.node (.empty) (.node (.leaf 177183541648860) (.empty))))) (.node (.empty) (.node
  (.node (.empty) (.node (.leaf 13383423985064) (.empty))) (.node (.empty) (.node (.leaf
  63649508696880) (.empty)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf
  109864360111310) (.empty)) (.empty)) (.empty)) (.empty)) (.node (.node (.node (.node (.leaf
  19546981582508) (.empty)) (.empty)) (.empty)) (.node (.empty) (.node (.empty) (.node (.leaf
  92185183533451) (.empty)))))) (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf
  166486814837952) (.empty)))) (.node (.empty) (.node (.empty) (.node (.leaf 25911417572145)
  (.empty))))) (.node (.empty) (.node (.node (.empty) (.node (.leaf 24852317522347) (.empty)))
  (.node (.empty) (.node (.leaf 116179381059418) (.empty))))))) (.node (.node (.node (.node (.node
  (.node (.leaf 104415977504172) (.empty)) (.empty)) (.node (.empty) (.node (.leaf 33861949883639)
  (.empty)))) (.empty)) (.node (.node (.node (.node (.leaf 229066137130202) (.empty)) (.node
  (.leaf 6573811740823) (.empty))) (.empty)) (.node (.node (.node (.leaf 13591230579121) (.empty))
  (.node (.leaf 128005365106962) (.empty))) (.node (.empty) (.node (.leaf 113906204049698)
  (.empty)))))) (.node (.node (.node (.node (.node (.leaf 129255752976047) (.empty)) (.empty))
  (.empty)) (.node (.empty) (.node (.empty) (.node (.leaf 1478494159499430) (.empty))))) (.node
  (.empty) (.node (.node (.empty) (.node (.leaf 16905900144702) (.empty))) (.node (.empty) (.node
  (.leaf 104506014652137) (.empty))))))))) (.node (.node (.node (.node (.node (.node (.node (.node
  (.leaf 189137388316695) (.empty)) (.empty)) (.empty)) (.empty)) (.node (.node (.node (.node
  (.leaf 19329501475540) (.empty)) (.empty)) (.empty)) (.node (.empty) (.node (.empty) (.node
  (.leaf 82242163776628) (.empty)))))) (.node (.node (.node (.node (.node (.leaf 50827512414168)
  (.empty)) (.empty)) (.node (.empty) (.node (.leaf 211785674297692) (.empty)))) (.node (.empty)
  (.node (.empty) (.node (.leaf 19863867326742) (.empty))))) (.node (.empty) (.node (.node (.node
  (.leaf 162097965461779) (.empty)) (.node (.leaf 27625891407799) (.empty))) (.node (.empty)
  (.node (.leaf 147088810942490) (.empty))))))) (.node (.node (.node (.node (.node (.node (.leaf
  113444969963630) (.empty)) (.empty)) (.node (.empty) (.node (.leaf 153399647654605) (.empty))))
  (.empty)) (.node (.node (.node (.node (.leaf 40904944249206) (.empty)) (.node (.leaf
  105107752475436) (.empty))) (.empty)) (.node (.node (.node (.leaf 38269845026186) (.empty))
  (.empty)) (.node (.empty) (.node (.leaf 27544531839360) (.empty)))))) (.node (.node (.node
  (.node (.node (.leaf 31399094504602) (.empty)) (.empty)) (.empty)) (.node (.empty) (.node
  (.empty) (.node (.leaf 128997571794844) (.empty))))) (.node (.empty) (.node (.node (.empty)
  (.node (.leaf 19784423850340) (.empty))) (.node (.empty) (.node (.leaf 18219960691987)
  (.empty)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 229926399257876)
  (.empty)) (.empty)) (.node (.empty) (.node (.leaf 19588671813701) (.empty)))) (.empty)) (.node
  (.node (.node (.node (.leaf 46695693419440) (.empty)) (.node (.leaf 23784137567598) (.empty)))
  (.empty)) (.node (.empty) (.node (.empty) (.node (.leaf 28971342370918) (.empty)))))) (.node
  (.node (.node (.empty) (.node (.empty) (.node (.leaf 244318391412170) (.empty)))) (.node
  (.empty) (.node (.empty) (.node (.leaf 158131488563842) (.empty))))) (.node (.empty) (.node
  (.node (.node (.leaf 32113514950163) (.empty)) (.node (.leaf 57122059764315) (.empty))) (.node
  (.empty) (.node (.leaf 93040342203587) (.empty))))))) (.node (.node (.node (.node (.node (.node
  (.leaf 92068368037579) (.empty)) (.empty)) (.node (.empty) (.node (.leaf 36200896502767)
  (.empty)))) (.node (.empty) (.node (.empty) (.node (.leaf 76989741170323) (.empty))))) (.node
  (.node (.node (.empty) (.node (.leaf 11066299178215) (.empty))) (.empty)) (.node (.node (.node
  (.leaf 10582866408238) (.empty)) (.node (.leaf 32586121773000) (.empty))) (.node (.empty) (.node
  (.leaf 50132247264126) (.empty)))))) (.node (.node (.node (.node (.node (.leaf 60309438709236)
  (.empty)) (.empty)) (.empty)) (.node (.empty) (.node (.empty) (.node (.leaf 482535058239906)
  (.empty))))) (.node (.empty) (.node (.node (.empty) (.node (.leaf 10550400401244) (.empty)))
  (.node (.empty) (.node (.leaf 36724109168957) (.empty)))))))))) (.node (.node (.node (.node
  (.node (.node (.node (.node (.node (.leaf 1268451065652454) (.empty)) (.empty)) (.empty))
  (.empty)) (.node (.node (.node (.node (.leaf 89608338106426) (.empty)) (.empty)) (.empty))
  (.node (.empty) (.node (.empty) (.node (.leaf 69750362552508) (.empty)))))) (.node (.node (.node
  (.empty) (.node (.empty) (.node (.leaf 60687320905078) (.empty)))) (.node (.empty) (.node
  (.empty) (.node (.leaf 406843449031400) (.empty))))) (.node (.empty) (.node (.node (.node (.leaf
  104951584975559) (.empty)) (.node (.leaf 38200726246817) (.empty))) (.node (.empty) (.node
  (.leaf 54141166217801) (.empty))))))) (.node (.node (.node (.node (.node (.node (.leaf
  70009660399490) (.empty)) (.empty)) (.node (.empty) (.node (.leaf 81218412344574) (.empty))))
  (.empty)) (.node (.node (.node (.node (.leaf 33079808867709) (.empty)) (.node (.leaf
  10537203609869) (.empty))) (.empty)) (.node (.empty) (.node (.empty) (.node (.leaf
  19601117547336) (.empty)))))) (.node (.node (.node (.node (.node (.leaf 41312849163870)
  (.empty)) (.empty)) (.node (.empty) (.node (.leaf 360301577520469) (.empty)))) (.node (.empty)
  (.node (.empty) (.node (.leaf 54400345781502) (.empty))))) (.node (.empty) (.node (.node
  (.empty) (.node (.leaf 39310164265283) (.empty))) (.node (.empty) (.node (.leaf 95628105864389)
  (.empty)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 145088683949591)
  (.empty)) (.empty)) (.empty)) (.empty)) (.node (.node (.node (.node (.leaf 90100532288233)
  (.empty)) (.node (.leaf 49367014708888) (.empty))) (.empty)) (.node (.empty) (.node (.empty)
  (.node (.leaf 322473943989508) (.empty)))))) (.node (.node (.node (.empty) (.node (.empty)
  (.node (.leaf 46612036362125) (.empty)))) (.node (.empty) (.node (.empty) (.node (.leaf
  54957612968493) (.empty))))) (.node (.empty) (.node (.node (.empty) (.node (.leaf
  16859733199711) (.empty))) (.node (.empty) (.node (.leaf 226924143666026) (.empty))))))) (.node
  (.node (.node (.node (.node (.node (.leaf 60348526399074) (.empty)) (.empty)) (.node (.empty)
  (.node (.leaf 38793035056826) (.empty)))) (.node (.empty) (.node (.empty) (.node (.leaf
  55818342395593) (.empty))))) (.node (.node (.node (.empty) (.node (.leaf 8609509459801)
  (.empty))) (.empty)) (.node (.node (.node (.leaf 56583209062328) (.empty)) (.node (.leaf
  41395672863269) (.empty))) (.node (.empty) (.node (.leaf 81012307010813) (.empty)))))) (.node
  (.node (.node (.node (.node (.leaf 44348867894631) (.empty)) (.empty)) (.empty)) (.node (.empty)
  (.node (.empty) (.node (.leaf 430438742244430) (.empty))))) (.node (.empty) (.node (.node
  (.empty) (.node (.leaf 13237848635278) (.empty))) (.node (.empty) (.node (.leaf 15980064279783)
  (.empty))))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 97608536731846)
  (.empty)) (.empty)) (.empty)) (.empty)) (.node (.node (.node (.node (.leaf 53507727239275)
  (.empty)) (.node (.leaf 11430866060939) (.empty))) (.empty)) (.node (.empty) (.node (.empty)
  (.node (.leaf 259960261393266) (.empty)))))) (.node (.node (.node (.node (.node (.leaf
  76374328982094) (.empty)) (.empty)) (.node (.empty) (.node (.leaf 40573053442271) (.empty))))
  (.node (.empty) (.node (.empty) (.node (.leaf 56438789260929) (.empty))))) (.node (.empty)
  (.node (.node (.node (.leaf 17216364159241) (.empty)) (.node (.leaf 13592160145961) (.empty)))
  (.node (.empty) (.node (.leaf 58100066301810) (.empty))))))) (.node (.node (.node (.node (.node
  (.node (.leaf 80866511323206) (.empty)) (.empty)) (.node (.empty) (.node (.leaf 159325253317218)
  (.empty)))) (.empty)) (.node (.node (.node (.node (.leaf 41385479757636) (.empty)) (.node (.leaf
  6849994626548) (.empty))) (.empty)) (.node (.node (.node (.leaf 21242428865834) (.empty))
  (.empty)) (.node (.empty) (.node (.leaf 41088639896128) (.empty)))))) (.node (.node (.node
  (.node (.node (.leaf 24639621882516) (.empty)) (.empty)) (.empty)) (.node (.empty) (.node
  (.empty) (.node (.leaf 136570414595652) (.empty))))) (.node (.empty) (.node (.node (.empty)
  (.node (.leaf 512610226856902) (.empty))) (.node (.empty) (.node (.leaf 13443072370721)
  (.empty)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 110590216543056)
  (.empty)) (.empty)) (.node (.empty) (.node (.leaf 22710239564336) (.empty)))) (.empty)) (.node
  (.node (.node (.node (.leaf 38741154591974) (.empty)) (.node (.leaf 23032051743926) (.empty)))
  (.empty)) (.node (.empty) (.node (.empty) (.node (.leaf 137125205810981) (.empty)))))) (.node
  (.node (.node (.empty) (.node (.empty) (.node (.leaf 176860184721448) (.empty)))) (.node
  (.empty) (.node (.empty) (.node (.leaf 144384629862020) (.empty))))) (.node (.empty) (.node
  (.node (.empty) (.node (.leaf 28538684829701) (.empty))) (.node (.empty) (.node (.leaf
  302699518932386) (.empty))))))) (.node (.node (.node (.node (.node (.node (.leaf
  187360217820880) (.empty)) (.empty)) (.node (.empty) (.node (.leaf 68392416698548) (.empty))))
  (.node (.empty) (.node (.empty) (.node (.leaf 57340631693043) (.empty))))) (.node (.node (.node
  (.empty) (.node (.leaf 356542205668758) (.empty))) (.empty)) (.node (.node (.node (.leaf
  17583932061214) (.empty)) (.node (.leaf 21838415141186) (.empty))) (.node (.empty) (.node (.leaf
  60464152166204) (.empty)))))) (.node (.node (.node (.node (.node (.leaf 32067337377740)
  (.empty)) (.empty)) (.empty)) (.node (.empty) (.node (.empty) (.node (.leaf 89679621812031)
  (.empty))))) (.node (.empty) (.node (.node (.empty) (.node (.leaf 11273223027239) (.empty)))
  (.node (.empty) (.node (.leaf 52528473288921) (.empty)))))))))))

/-- Certificate definition `quadSub1_7`. -/
def quadSub1_7 : NatTree :=
  .node (.node (.node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf
  618227684120421) (.leaf 68437329757574)) (.empty)) (.node (.empty) (.node (.leaf 32182893160774)
  (.empty)))) (.empty)) (.node (.node (.node (.node (.leaf 21809301240057) (.empty)) (.empty))
  (.empty)) (.node (.empty) (.node (.empty) (.node (.leaf 128874572357717) (.empty)))))) (.node
  (.node (.node (.node (.node (.leaf 67602458143025) (.empty)) (.empty)) (.node (.empty) (.node
  (.leaf 63466599088393) (.empty)))) (.node (.empty) (.node (.empty) (.node (.leaf 39365390462078)
  (.empty))))) (.node (.empty) (.node (.node (.node (.leaf 26062459720780) (.empty)) (.node (.leaf
  34501018043843) (.empty))) (.node (.empty) (.node (.leaf 34999051007305) (.empty))))))) (.node
  (.node (.node (.node (.node (.node (.leaf 206286275052072) (.empty)) (.empty)) (.empty))
  (.empty)) (.node (.node (.node (.node (.leaf 306503164044859) (.empty)) (.node (.leaf
  36855452565568) (.empty))) (.empty)) (.node (.empty) (.node (.empty) (.node (.leaf
  68461083015844) (.empty)))))) (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf
  196792215758172) (.empty)))) (.node (.empty) (.node (.empty) (.node (.leaf 354637176928384)
  (.empty))))) (.node (.empty) (.node (.node (.empty) (.node (.leaf 17457017241200) (.empty)))
  (.node (.empty) (.node (.leaf 28411752444900) (.empty)))))))) (.node (.node (.node (.node (.node
  (.node (.node (.leaf 196348836814694) (.empty)) (.empty)) (.empty)) (.empty)) (.node (.node
  (.node (.node (.leaf 17178640224284) (.empty)) (.empty)) (.empty)) (.node (.empty) (.node
  (.empty) (.node (.leaf 105192901700808) (.empty)))))) (.node (.node (.node (.empty) (.node
  (.empty) (.node (.leaf 101208261635464) (.empty)))) (.node (.empty) (.node (.empty) (.node
  (.leaf 54338258155817) (.empty))))) (.node (.empty) (.node (.node (.empty) (.node (.leaf
  12957146122864) (.empty))) (.node (.empty) (.node (.leaf 70386696282220) (.empty))))))) (.node
  (.node (.node (.node (.node (.node (.leaf 65643662274035) (.empty)) (.empty)) (.node (.empty)
  (.node (.leaf 58300381199473) (.empty)))) (.empty)) (.node (.node (.node (.node (.leaf
  76773760020325) (.empty)) (.node (.leaf 11443407378862) (.empty))) (.empty)) (.node (.node
  (.node (.leaf 8810821342534) (.empty)) (.empty)) (.node (.empty) (.node (.leaf 41385214095156)
  (.empty)))))) (.node (.node (.node (.node (.node (.leaf 36072752537095) (.empty)) (.empty))
  (.empty)) (.node (.empty) (.node (.empty) (.node (.leaf 570068079171198) (.empty))))) (.node
  (.empty) (.node (.node (.empty) (.node (.leaf 34122079302990) (.empty))) (.node (.empty) (.node
  (.leaf 32134091854181) (.empty))))))))) (.node (.node (.node (.node (.node (.node (.node (.node
  (.leaf 450920924714754) (.empty)) (.empty)) (.empty)) (.empty)) (.node (.node (.node (.node
  (.leaf 17940694562569) (.empty)) (.empty)) (.empty)) (.node (.empty) (.node (.empty) (.node
  (.leaf 81377739442633) (.empty)))))) (.node (.node (.node (.node (.node (.leaf 44360471143884)
  (.empty)) (.empty)) (.node (.empty) (.node (.leaf 1373568069048912) (.empty)))) (.node (.empty)
  (.node (.empty) (.node (.leaf 21867431381101) (.empty))))) (.node (.empty) (.node (.node (.node
  (.leaf 108519123047499) (.empty)) (.node (.leaf 19194326303432) (.empty))) (.node (.empty)
  (.node (.leaf 66333297195297) (.empty))))))) (.node (.node (.node (.node (.node (.node (.leaf
  65643798124951) (.empty)) (.empty)) (.node (.empty) (.node (.leaf 86117789585948) (.empty))))
  (.empty)) (.node (.node (.node (.node (.leaf 50954975499509) (.empty)) (.node (.leaf
  27457852369371) (.empty))) (.empty)) (.node (.node (.node (.leaf 64753602079642) (.empty))
  (.empty)) (.node (.empty) (.node (.leaf 51028274938752) (.empty)))))) (.node (.node (.node
  (.node (.node (.leaf 53811509202544) (.empty)) (.empty)) (.empty)) (.node (.empty) (.node
  (.empty) (.node (.leaf 86497235833098) (.empty))))) (.node (.empty) (.node (.node (.empty)
  (.node (.leaf 28966411556238) (.empty))) (.node (.empty) (.node (.leaf 39437771872660)
  (.empty)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 96537770699455)
  (.empty)) (.empty)) (.node (.empty) (.node (.leaf 18283491375357) (.empty)))) (.empty)) (.node
  (.node (.node (.node (.leaf 23517465456789) (.empty)) (.node (.leaf 115444062181200) (.empty)))
  (.empty)) (.node (.empty) (.node (.empty) (.node (.leaf 49435706995361) (.empty)))))) (.node
  (.node (.node (.empty) (.node (.empty) (.node (.leaf 80542766852295) (.empty)))) (.node (.empty)
  (.node (.empty) (.node (.leaf 52311394685045) (.empty))))) (.node (.empty) (.node (.node (.node
  (.leaf 9317978737818) (.empty)) (.node (.leaf 32233012701723) (.empty))) (.node (.empty) (.node
  (.leaf 83774733722628) (.empty))))))) (.node (.node (.node (.node (.node (.node (.leaf
  49032744762217) (.empty)) (.empty)) (.node (.empty) (.node (.leaf 36385699824932) (.empty))))
  (.node (.empty) (.node (.empty) (.node (.leaf 169919395132104) (.empty))))) (.node (.node (.node
  (.empty) (.node (.leaf 16427766092403) (.empty))) (.empty)) (.node (.node (.node (.leaf
  10840577342121) (.empty)) (.node (.leaf 56589396665996) (.empty))) (.node (.empty) (.node (.leaf
  121028743120522) (.empty)))))) (.node (.node (.node (.node (.node (.leaf 190501841310573)
  (.empty)) (.empty)) (.empty)) (.node (.empty) (.node (.empty) (.node (.leaf 2820860382463537)
  (.empty))))) (.node (.empty) (.node (.node (.empty) (.node (.leaf 36305393121480) (.empty)))
  (.node (.empty) (.node (.leaf 82889322121591) (.empty)))))))))) (.node (.node (.node (.node
  (.node (.node (.node (.node (.node (.leaf 244972180416942) (.empty)) (.empty)) (.empty))
  (.empty)) (.node (.node (.node (.node (.leaf 42346161731716) (.empty)) (.empty)) (.empty))
  (.node (.empty) (.node (.empty) (.node (.leaf 131354584909644) (.empty)))))) (.node (.node
  (.node (.empty) (.node (.empty) (.node (.leaf 38139992640794) (.empty)))) (.node (.empty) (.node
  (.empty) (.node (.leaf 99584730735263) (.empty))))) (.node (.empty) (.node (.node (.node (.leaf
  26321020233618) (.empty)) (.node (.leaf 62239288373904) (.empty))) (.node (.empty) (.node (.leaf
  28189632767209) (.empty))))))) (.node (.node (.node (.node (.node (.node (.leaf 58970511341472)
  (.empty)) (.empty)) (.node (.empty) (.node (.leaf 45430870131317) (.empty)))) (.empty)) (.node
  (.node (.node (.node (.leaf 20710897235472) (.empty)) (.node (.leaf 9044041485533) (.empty)))
  (.empty)) (.node (.empty) (.node (.empty) (.node (.leaf 35887612917857) (.empty)))))) (.node
  (.node (.node (.node (.node (.leaf 61197034629785) (.empty)) (.empty)) (.node (.empty) (.node
  (.leaf 666634471048008) (.empty)))) (.node (.empty) (.node (.empty) (.node (.leaf
  101917540613962) (.empty))))) (.node (.empty) (.node (.node (.empty) (.node (.leaf
  24306371161444) (.empty))) (.node (.empty) (.node (.leaf 29811111815683) (.empty)))))))) (.node
  (.node (.node (.node (.node (.node (.node (.leaf 131400454235223) (.empty)) (.empty)) (.empty))
  (.empty)) (.node (.node (.node (.node (.leaf 22067562450698) (.empty)) (.empty)) (.empty))
  (.node (.empty) (.node (.empty) (.node (.leaf 235921158223257) (.empty)))))) (.node (.node
  (.node (.empty) (.node (.empty) (.node (.leaf 79090874899194) (.empty)))) (.node (.empty) (.node
  (.empty) (.node (.leaf 28687269201321) (.empty))))) (.node (.empty) (.node (.node (.empty)
  (.node (.leaf 25309856979071) (.empty))) (.node (.empty) (.node (.leaf 200824226540518)
  (.empty))))))) (.node (.node (.node (.node (.node (.node (.leaf 215437179516256) (.empty))
  (.empty)) (.node (.empty) (.node (.leaf 62398535877518) (.empty)))) (.node (.empty) (.node
  (.empty) (.node (.leaf 136448180260281) (.empty))))) (.node (.node (.node (.node (.leaf
  305006534981364) (.empty)) (.node (.leaf 32056759660776) (.empty))) (.empty)) (.node (.node
  (.node (.leaf 11786323205582) (.empty)) (.node (.leaf 29354366823387) (.empty))) (.node (.empty)
  (.node (.leaf 75161047413333) (.empty)))))) (.node (.node (.node (.node (.node (.leaf
  35546493987132) (.empty)) (.empty)) (.empty)) (.node (.empty) (.node (.empty) (.node (.leaf
  150146178558421) (.empty))))) (.node (.empty) (.node (.node (.empty) (.node (.leaf
  28923567482346) (.empty))) (.node (.empty) (.node (.leaf 24278749892396) (.empty))))))))) (.node
  (.node (.node (.node (.node (.node (.node (.node (.leaf 197242875469830) (.empty)) (.empty))
  (.empty)) (.empty)) (.node (.node (.node (.node (.leaf 245437675836321) (.empty)) (.node (.leaf
  7330558206329) (.empty))) (.empty)) (.node (.empty) (.node (.empty) (.node (.leaf
  1340310962051516) (.empty)))))) (.node (.node (.node (.node (.node (.leaf 36931256204048)
  (.empty)) (.empty)) (.node (.empty) (.node (.leaf 46793182349994) (.empty)))) (.node (.empty)
  (.node (.empty) (.node (.leaf 113777460928365) (.empty))))) (.node (.empty) (.node (.node (.node
  (.leaf 14320632174490) (.empty)) (.node (.leaf 28389263071253) (.empty))) (.node (.empty) (.node
  (.leaf 333112014449086) (.empty))))))) (.node (.node (.node (.node (.node (.node (.leaf
  44509388091674) (.empty)) (.empty)) (.node (.empty) (.node (.leaf 97962169080932) (.empty))))
  (.empty)) (.node (.node (.node (.node (.leaf 28577805579631) (.empty)) (.node (.leaf
  10611754419645) (.empty))) (.empty)) (.node (.node (.node (.leaf 39007487927126) (.empty))
  (.empty)) (.node (.empty) (.node (.leaf 42867566637306) (.empty)))))) (.node (.node (.node
  (.node (.node (.leaf 14867546489152) (.empty)) (.empty)) (.empty)) (.node (.empty) (.node
  (.empty) (.node (.leaf 94073837306014) (.empty))))) (.node (.empty) (.node (.node (.empty)
  (.node (.leaf 75780798148426) (.empty))) (.node (.empty) (.node (.leaf 11801244557986)
  (.empty)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 124936509652386)
  (.empty)) (.empty)) (.node (.empty) (.node (.leaf 103624567049559) (.empty)))) (.empty)) (.node
  (.node (.node (.node (.leaf 18927276067897) (.empty)) (.node (.leaf 32121488987808) (.empty)))
  (.empty)) (.node (.empty) (.node (.empty) (.node (.leaf 30508690130126) (.empty)))))) (.node
  (.node (.node (.empty) (.node (.empty) (.node (.leaf 171531663830473) (.empty)))) (.node
  (.empty) (.node (.empty) (.node (.leaf 205059889355108) (.empty))))) (.node (.empty) (.node
  (.node (.node (.leaf 13188691208940) (.empty)) (.node (.leaf 68061580527247) (.empty))) (.node
  (.empty) (.node (.leaf 77056814519564) (.empty))))))) (.node (.node (.node (.node (.node (.node
  (.leaf 282909060470170) (.empty)) (.empty)) (.node (.empty) (.node (.leaf 48180228432382)
  (.empty)))) (.node (.empty) (.node (.empty) (.node (.leaf 241463650157224) (.empty))))) (.node
  (.node (.node (.empty) (.node (.leaf 48470310223956) (.empty))) (.empty)) (.node (.node (.node
  (.leaf 47835545530258) (.empty)) (.node (.leaf 17071594110495) (.empty))) (.node (.empty) (.node
  (.leaf 68505947137248) (.empty)))))) (.node (.node (.node (.node (.node (.leaf 56211368810181)
  (.empty)) (.empty)) (.empty)) (.node (.empty) (.node (.empty) (.node (.leaf 113163752448481)
  (.empty))))) (.node (.empty) (.node (.node (.empty) (.node (.leaf 19381721652069) (.empty)))
  (.node (.empty) (.node (.leaf 77202618019060) (.empty))))))))))) (.node (.node (.node (.node
  (.node (.node (.node (.node (.node (.node (.leaf 243706908617195) (.empty)) (.empty)) (.empty))
  (.empty)) (.node (.node (.node (.node (.leaf 51073705572181) (.empty)) (.empty)) (.empty))
  (.node (.empty) (.node (.empty) (.node (.leaf 598941405257299) (.empty)))))) (.node (.node
  (.node (.node (.node (.leaf 104932661035122) (.empty)) (.empty)) (.node (.empty) (.node (.leaf
  25827671995210) (.empty)))) (.node (.empty) (.node (.empty) (.node (.leaf 66091956288552)
  (.empty))))) (.node (.empty) (.node (.node (.node (.leaf 16946745173367) (.empty)) (.node (.leaf
  43192098754235) (.empty))) (.node (.empty) (.node (.leaf 136313913033422) (.empty))))))) (.node
  (.node (.node (.node (.node (.node (.leaf 92245601205939) (.empty)) (.empty)) (.node (.empty)
  (.node (.leaf 48228773558340) (.empty)))) (.empty)) (.node (.node (.node (.node (.leaf
  39598672092228) (.empty)) (.node (.leaf 115076075022323) (.empty))) (.empty)) (.node (.empty)
  (.node (.empty) (.node (.leaf 19681088584941) (.empty)))))) (.node (.node (.node (.empty) (.node
  (.empty) (.node (.leaf 247725236354614) (.empty)))) (.node (.empty) (.node (.empty) (.node
  (.leaf 71067771129661) (.empty))))) (.node (.empty) (.node (.node (.empty) (.node (.leaf
  23542099720054) (.empty))) (.node (.empty) (.node (.leaf 50693539446147) (.empty)))))))) (.node
  (.node (.node (.node (.node (.node (.node (.leaf 250991730820725) (.empty)) (.empty)) (.empty))
  (.empty)) (.node (.node (.node (.node (.leaf 23492431588451) (.empty)) (.empty)) (.empty))
  (.node (.empty) (.node (.empty) (.node (.leaf 72988086037500) (.empty)))))) (.node (.node (.node
  (.empty) (.node (.empty) (.node (.leaf 840019257905731) (.empty)))) (.node (.empty) (.node
  (.empty) (.node (.leaf 36406850426277) (.empty))))) (.node (.empty) (.node (.node (.empty)
  (.node (.leaf 51006888344580) (.empty))) (.node (.empty) (.node (.leaf 262528552906322)
  (.empty))))))) (.node (.node (.node (.node (.node (.node (.leaf 61617719395442) (.empty))
  (.empty)) (.node (.empty) (.node (.leaf 24491590237372) (.empty)))) (.empty)) (.node (.node
  (.node (.node (.leaf 155922588235273) (.empty)) (.node (.leaf 22584072506324) (.empty)))
  (.empty)) (.node (.node (.node (.leaf 12353812056514) (.empty)) (.node (.leaf 71734972515339)
  (.empty))) (.node (.empty) (.node (.leaf 64952121768500) (.empty)))))) (.node (.node (.node
  (.node (.node (.leaf 41311361893168) (.empty)) (.empty)) (.empty)) (.node (.empty) (.node
  (.empty) (.node (.leaf 264152167283897) (.empty))))) (.node (.empty) (.node (.node (.empty)
  (.node (.leaf 25783648741061) (.empty))) (.node (.empty) (.node (.leaf 55588207483606)
  (.empty))))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 103937892507427)
  (.empty)) (.empty)) (.empty)) (.empty)) (.node (.node (.node (.node (.leaf 35428799179021)
  (.empty)) (.node (.leaf 14331595869340) (.empty))) (.empty)) (.node (.empty) (.node (.empty)
  (.node (.leaf 48155642843945) (.empty)))))) (.node (.node (.node (.node (.node (.leaf
  40286354873984) (.empty)) (.empty)) (.node (.empty) (.node (.leaf 47847002787981) (.empty))))
  (.node (.empty) (.node (.empty) (.node (.leaf 27178746969156) (.empty))))) (.node (.empty)
  (.node (.node (.node (.leaf 14047975356966) (.empty)) (.node (.leaf 19559987958494) (.empty)))
  (.node (.empty) (.node (.leaf 67756640187397) (.empty))))))) (.node (.node (.node (.node (.node
  (.node (.leaf 198183899224687) (.empty)) (.empty)) (.node (.empty) (.node (.leaf
  166638428109530) (.empty)))) (.empty)) (.node (.node (.node (.node (.leaf 63564656636997)
  (.empty)) (.node (.leaf 19019720866635) (.empty))) (.empty)) (.node (.node (.node (.leaf
  24684836285398) (.empty)) (.empty)) (.node (.empty) (.node (.leaf 70487920211989) (.empty))))))
  (.node (.node (.node (.node (.node (.leaf 117841234583558) (.empty)) (.empty)) (.empty)) (.node
  (.empty) (.node (.empty) (.node (.leaf 66713140819226) (.empty))))) (.node (.empty) (.node
  (.node (.empty) (.node (.leaf 23166940902278) (.empty))) (.node (.empty) (.node (.leaf
  15518324544780) (.empty)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf
  165968208832927) (.empty)) (.empty)) (.node (.empty) (.node (.leaf 43044192735082) (.empty))))
  (.empty)) (.node (.node (.node (.node (.leaf 24563701054394) (.empty)) (.node (.leaf
  9295413309467) (.empty))) (.empty)) (.node (.empty) (.node (.empty) (.node (.leaf
  24536829934594) (.empty)))))) (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf
  125504113926778) (.empty)))) (.node (.empty) (.node (.empty) (.node (.leaf 406385527361751)
  (.empty))))) (.node (.empty) (.node (.node (.node (.leaf 232426171224054) (.empty)) (.node
  (.leaf 22481761168890) (.empty))) (.node (.empty) (.node (.leaf 52144765429358) (.empty)))))))
  (.node (.node (.node (.node (.node (.node (.leaf 144470481391828) (.empty)) (.empty)) (.node
  (.empty) (.node (.leaf 23533393452843) (.empty)))) (.node (.empty) (.node (.empty) (.node (.leaf
  363946618312486) (.empty))))) (.node (.node (.node (.empty) (.node (.leaf 23073892720744)
  (.empty))) (.empty)) (.node (.node (.node (.leaf 18740841210537) (.empty)) (.node (.leaf
  56518608811808) (.empty))) (.node (.empty) (.node (.leaf 66839590866501) (.empty)))))) (.node
  (.node (.node (.node (.node (.leaf 103332097084650) (.empty)) (.empty)) (.empty)) (.node
  (.empty) (.node (.empty) (.node (.leaf 1152690686222506) (.empty))))) (.node (.empty) (.node
  (.node (.empty) (.node (.leaf 18685050189339) (.empty))) (.node (.empty) (.node (.leaf
  15183966064892) (.empty)))))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.node
  (.leaf 484469824593462) (.empty)) (.empty)) (.empty)) (.empty)) (.node (.node (.node (.node
  (.leaf 29318921184070) (.empty)) (.empty)) (.empty)) (.node (.empty) (.node (.empty) (.node
  (.leaf 43735573369446) (.empty)))))) (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf
  35549091653364) (.empty)))) (.node (.empty) (.node (.empty) (.node (.leaf 53688654777651)
  (.empty))))) (.node (.empty) (.node (.node (.node (.leaf 202490211585884) (.empty)) (.node
  (.leaf 23975559573252) (.empty))) (.node (.empty) (.node (.leaf 41717861520300) (.empty)))))))
  (.node (.node (.node (.node (.node (.node (.leaf 103963987490433) (.empty)) (.empty)) (.node
  (.empty) (.node (.leaf 44952360817748) (.empty)))) (.empty)) (.node (.node (.node (.node (.leaf
  34999055409575) (.empty)) (.node (.leaf 12323702995050) (.empty))) (.empty)) (.node (.empty)
  (.node (.empty) (.node (.leaf 36374682352010) (.empty)))))) (.node (.node (.node (.node (.node
  (.leaf 23115034890586) (.empty)) (.empty)) (.node (.empty) (.node (.leaf 1544798969645093)
  (.empty)))) (.node (.empty) (.node (.empty) (.node (.leaf 85210169238770) (.empty))))) (.node
  (.empty) (.node (.node (.empty) (.node (.leaf 93816967505490) (.empty))) (.node (.empty) (.node
  (.leaf 58103199038062) (.empty)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf
  107650203160506) (.empty)) (.empty)) (.node (.empty) (.node (.leaf 44332828587631) (.empty))))
  (.empty)) (.node (.node (.node (.node (.leaf 735487652617964) (.empty)) (.node (.leaf
  17181447230955) (.empty))) (.empty)) (.node (.empty) (.node (.empty) (.node (.leaf
  2081513241513378) (.empty)))))) (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf
  45076486776802) (.empty)))) (.node (.empty) (.node (.empty) (.node (.leaf 170820524038077)
  (.empty))))) (.node (.empty) (.node (.node (.empty) (.node (.leaf 18403615981062) (.empty)))
  (.node (.empty) (.node (.leaf 79298010483582) (.empty))))))) (.node (.node (.node (.node (.node
  (.node (.leaf 62541813674186) (.empty)) (.empty)) (.node (.empty) (.node (.leaf 53726644944669)
  (.empty)))) (.node (.empty) (.node (.empty) (.node (.leaf 50200279004501) (.empty))))) (.node
  (.node (.node (.empty) (.node (.leaf 19223453439055) (.empty))) (.empty)) (.node (.node (.node
  (.leaf 14887583494585) (.empty)) (.node (.leaf 36961881941934) (.empty))) (.node (.empty) (.node
  (.leaf 40008340477484) (.empty)))))) (.node (.node (.node (.node (.node (.leaf 71867919384272)
  (.empty)) (.empty)) (.empty)) (.node (.empty) (.node (.empty) (.node (.leaf 305023307139504)
  (.empty))))) (.node (.empty) (.node (.node (.empty) (.node (.leaf 48786077557261) (.empty)))
  (.node (.empty) (.node (.leaf 9474154581661) (.empty))))))))) (.node (.node (.node (.node (.node
  (.node (.node (.node (.leaf 173869736420822) (.empty)) (.empty)) (.empty)) (.empty)) (.node
  (.node (.node (.node (.leaf 42910961864922) (.empty)) (.empty)) (.empty)) (.node (.empty) (.node
  (.empty) (.node (.leaf 65332633805451) (.empty)))))) (.node (.node (.node (.node (.node (.leaf
  62292142190066) (.empty)) (.empty)) (.node (.empty) (.node (.leaf 40495339368908) (.empty))))
  (.node (.empty) (.node (.empty) (.node (.leaf 39730670231718) (.empty))))) (.node (.empty)
  (.node (.node (.node (.leaf 17836194875133) (.empty)) (.node (.leaf 25936700552349) (.empty)))
  (.node (.empty) (.node (.leaf 61754446936418) (.empty))))))) (.node (.node (.node (.node (.node
  (.node (.leaf 47897620086890) (.empty)) (.empty)) (.node (.empty) (.node (.leaf 58943234815499)
  (.empty)))) (.empty)) (.node (.node (.node (.node (.leaf 69729768974953) (.empty)) (.node (.leaf
  11740098131026) (.empty))) (.empty)) (.node (.node (.node (.leaf 63757577891264) (.empty))
  (.empty)) (.node (.empty) (.node (.leaf 39224520112098) (.empty)))))) (.node (.node (.node
  (.node (.node (.leaf 26515518082390) (.empty)) (.empty)) (.empty)) (.node (.empty) (.node
  (.empty) (.node (.leaf 535394163288529) (.empty))))) (.node (.empty) (.node (.node (.empty)
  (.node (.leaf 70956223094457) (.empty))) (.node (.empty) (.node (.leaf 118355820352444)
  (.empty)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 53527749128644)
  (.empty)) (.empty)) (.node (.empty) (.node (.leaf 14892872947564) (.empty)))) (.empty)) (.node
  (.node (.node (.node (.leaf 47490395340794) (.empty)) (.node (.leaf 96263284853094) (.empty)))
  (.empty)) (.node (.empty) (.node (.empty) (.node (.leaf 61503623937056) (.empty)))))) (.node
  (.node (.node (.empty) (.node (.empty) (.node (.leaf 85535398053285) (.empty)))) (.node (.empty)
  (.node (.empty) (.node (.leaf 225512104288799) (.empty))))) (.node (.empty) (.node (.node
  (.empty) (.node (.leaf 16712619801332) (.empty))) (.node (.empty) (.node (.leaf 52021516053196)
  (.empty))))))) (.node (.node (.node (.node (.node (.node (.leaf 131486764324116) (.empty))
  (.empty)) (.node (.empty) (.node (.leaf 309308043565453) (.empty)))) (.node (.empty) (.node
  (.empty) (.node (.leaf 97243383606129) (.empty))))) (.node (.empty) (.node (.node (.node (.leaf
  47681401366446) (.empty)) (.node (.leaf 39167501122145) (.empty))) (.node (.empty) (.node (.leaf
  98972482440031) (.empty)))))) (.node (.node (.node (.node (.node (.leaf 53440570523344)
  (.empty)) (.empty)) (.empty)) (.node (.empty) (.node (.empty) (.node (.leaf 113646716179070)
  (.empty))))) (.node (.empty) (.node (.node (.empty) (.node (.leaf 17720991228992) (.empty)))
  (.node (.empty) (.node (.leaf 20332200133824) (.empty)))))))))))

/-- Certificate definition `quadTree1Val`. -/
def quadTree1Val : NatTree :=
  .node
    (.node (.node quadSub1_0 quadSub1_1) (.node quadSub1_2 quadSub1_3))
    (.node (.node quadSub1_4 quadSub1_5) (.node quadSub1_6 quadSub1_7))

theorem quadTree1Val_def :
    quadTree1Val =
      .node
        (.node (.node quadSub1_0 quadSub1_1) (.node quadSub1_2 quadSub1_3))
        (.node (.node quadSub1_4 quadSub1_5) (.node quadSub1_6 quadSub1_7)) := rfl

end Papers.arxiv_2110_07264
