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
# Precomputed 15-slice sum tree 1 (part A)
-/

@[expose] public section

namespace Papers.arxiv_2110_07264

/-- Certificate definition `quadSub1_0`. -/
def quadSub1_0 : NatTree :=
  .node (.node (.node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf
  30720406704463822) (.leaf 14120147362216)) (.empty)) (.node (.empty) (.node (.leaf
  9670380886251) (.empty)))) (.empty)) (.node (.node (.node (.node (.leaf 239241972302188)
  (.empty)) (.empty)) (.empty)) (.node (.empty) (.node (.empty) (.node (.leaf 228737987184082)
  (.empty)))))) (.node (.node (.node (.node (.node (.leaf 366338159221556) (.empty)) (.empty))
  (.node (.empty) (.node (.leaf 67932363065933) (.empty)))) (.node (.empty) (.node (.empty) (.node
  (.leaf 264609764731905) (.empty))))) (.node (.empty) (.node (.node (.node (.leaf 27593045437474)
  (.empty)) (.node (.leaf 60122351318674) (.empty))) (.node (.empty) (.node (.leaf
  134345674593876) (.empty))))))) (.node (.node (.node (.node (.node (.node (.leaf 62756735426416)
  (.empty)) (.empty)) (.node (.empty) (.node (.leaf 33015026007967) (.empty)))) (.empty)) (.node
  (.node (.node (.node (.leaf 20944719669153) (.empty)) (.node (.leaf 45509201890908) (.empty)))
  (.empty)) (.node (.empty) (.node (.empty) (.node (.leaf 19991696620870) (.empty)))))) (.node
  (.node (.node (.empty) (.node (.empty) (.node (.leaf 78098873972841) (.empty)))) (.node (.empty)
  (.node (.empty) (.node (.leaf 75612561212466) (.empty))))) (.node (.empty) (.node (.node
  (.empty) (.node (.leaf 32139430274091) (.empty))) (.node (.empty) (.node (.leaf 35548741147085)
  (.empty)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 96372621697130)
  (.empty)) (.empty)) (.empty)) (.empty)) (.node (.node (.node (.node (.leaf 47398432602172)
  (.empty)) (.empty)) (.empty)) (.node (.empty) (.node (.empty) (.node (.leaf 223341136115946)
  (.empty)))))) (.node (.node (.node (.node (.node (.leaf 42076701816962) (.empty)) (.empty))
  (.node (.empty) (.node (.leaf 32712277765746) (.empty)))) (.node (.empty) (.node (.empty) (.node
  (.leaf 66847545049357) (.empty))))) (.node (.empty) (.node (.node (.node (.leaf 26958844517842)
  (.empty)) (.node (.leaf 82806514232577) (.empty))) (.node (.empty) (.node (.leaf
  204286417357348) (.empty))))))) (.node (.node (.node (.node (.node (.node (.leaf 46740585642638)
  (.empty)) (.empty)) (.node (.empty) (.node (.leaf 148600150728862) (.empty)))) (.empty)) (.node
  (.node (.node (.node (.leaf 112126584656480) (.empty)) (.node (.leaf 5949789526200) (.empty)))
  (.empty)) (.node (.node (.node (.leaf 74564088015035) (.empty)) (.empty)) (.node (.empty) (.node
  (.leaf 20943474162435) (.empty)))))) (.node (.node (.node (.node (.node (.leaf 50835821198071)
  (.empty)) (.empty)) (.empty)) (.node (.empty) (.node (.empty) (.node (.leaf 363934799018335)
  (.empty))))) (.node (.empty) (.node (.node (.empty) (.node (.leaf 26777476760825) (.empty)))
  (.node (.empty) (.node (.leaf 41472231034475) (.empty))))))))) (.node (.node (.node (.node
  (.node (.node (.node (.node (.leaf 141642277085784) (.empty)) (.empty)) (.empty)) (.empty))
  (.node (.node (.node (.node (.leaf 44671940856712) (.empty)) (.empty)) (.empty)) (.node (.empty)
  (.node (.empty) (.node (.leaf 73580353889346) (.empty)))))) (.node (.node (.node (.node (.node
  (.leaf 56282274644733) (.empty)) (.empty)) (.node (.empty) (.node (.leaf 36686816361308)
  (.empty)))) (.node (.empty) (.node (.empty) (.node (.leaf 75458580346244) (.empty))))) (.node
  (.empty) (.node (.node (.node (.leaf 54822167144910) (.empty)) (.node (.leaf 14879745124431)
  (.empty))) (.node (.empty) (.node (.leaf 39695214250027) (.empty))))))) (.node (.node (.node
  (.node (.node (.node (.leaf 110186985664725) (.empty)) (.empty)) (.node (.empty) (.node (.leaf
  207040846113193) (.empty)))) (.empty)) (.node (.node (.node (.node (.leaf 80123177578206)
  (.empty)) (.node (.leaf 22494309349947) (.empty))) (.empty)) (.node (.empty) (.node (.empty)
  (.node (.leaf 20877261564403) (.empty)))))) (.node (.node (.node (.node (.node (.leaf
  15136493344517) (.empty)) (.empty)) (.node (.empty) (.node (.leaf 16199320199200196) (.empty))))
  (.node (.empty) (.node (.empty) (.node (.leaf 82561104030870) (.empty))))) (.node (.empty)
  (.node (.node (.empty) (.node (.leaf 173081983216228) (.empty))) (.node (.empty) (.node (.leaf
  41124989291526) (.empty)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf
  58091950601947) (.empty)) (.empty)) (.node (.empty) (.node (.leaf 25896564370613) (.empty))))
  (.empty)) (.node (.node (.node (.node (.leaf 119431482808293) (.empty)) (.node (.leaf
  22753685738200) (.empty))) (.empty)) (.node (.empty) (.node (.empty) (.node (.leaf
  980013795429400) (.empty)))))) (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf
  58360508681127) (.empty)))) (.node (.empty) (.node (.empty) (.node (.leaf 59856477001803)
  (.empty))))) (.node (.empty) (.node (.node (.empty) (.node (.leaf 32769129199517) (.empty)))
  (.node (.empty) (.node (.leaf 211972988802196) (.empty))))))) (.node (.node (.node (.node (.node
  (.node (.leaf 218120008058779) (.empty)) (.empty)) (.node (.empty) (.node (.leaf 29758330463132)
  (.empty)))) (.node (.empty) (.node (.empty) (.node (.leaf 33146831904005) (.empty))))) (.node
  (.node (.node (.empty) (.node (.leaf 60570960484565) (.empty))) (.empty)) (.node (.node (.node
  (.leaf 7171666103376) (.empty)) (.node (.leaf 84951223791179) (.empty))) (.node (.empty) (.node
  (.leaf 46676120426316) (.empty)))))) (.node (.node (.node (.node (.node (.leaf 40250437992728)
  (.empty)) (.empty)) (.empty)) (.node (.empty) (.node (.empty) (.node (.leaf 279605473134449)
  (.empty))))) (.node (.empty) (.node (.node (.empty) (.node (.leaf 33233469053650) (.empty)))
  (.node (.empty) (.node (.leaf 15629157945908) (.empty)))))))))) (.node (.node (.node (.node
  (.node (.node (.node (.node (.node (.leaf 264885953565009) (.empty)) (.empty)) (.empty))
  (.empty)) (.node (.node (.node (.node (.leaf 21255762674285) (.empty)) (.empty)) (.empty))
  (.node (.empty) (.node (.empty) (.node (.leaf 121103320178375) (.empty)))))) (.node (.node
  (.node (.node (.node (.leaf 65031356569276) (.empty)) (.empty)) (.node (.empty) (.node (.leaf
  41919949109960) (.empty)))) (.node (.empty) (.node (.empty) (.node (.leaf 30888324173406)
  (.empty))))) (.node (.empty) (.node (.node (.node (.leaf 58697360309615) (.empty)) (.node (.leaf
  91804107920465) (.empty))) (.node (.empty) (.node (.leaf 38765342776851) (.empty))))))) (.node
  (.node (.node (.node (.node (.node (.leaf 69962072103531) (.empty)) (.empty)) (.node (.empty)
  (.node (.leaf 37309890397330) (.empty)))) (.empty)) (.node (.node (.node (.node (.leaf
  122956055516369) (.empty)) (.node (.leaf 48789173636393) (.empty))) (.empty)) (.node (.empty)
  (.node (.empty) (.node (.leaf 16795748908819) (.empty)))))) (.node (.node (.node (.empty) (.node
  (.empty) (.node (.leaf 149217297024465) (.empty)))) (.node (.empty) (.node (.empty) (.node
  (.leaf 133614919756107) (.empty))))) (.node (.empty) (.node (.node (.empty) (.node (.leaf
  14884792723711) (.empty))) (.node (.empty) (.node (.leaf 26445374621748) (.empty)))))))) (.node
  (.node (.node (.node (.node (.node (.node (.leaf 1369190499420633) (.empty)) (.empty)) (.empty))
  (.empty)) (.node (.node (.node (.node (.leaf 19767409596211) (.empty)) (.empty)) (.empty))
  (.node (.empty) (.node (.empty) (.node (.leaf 60888232929767) (.empty)))))) (.node (.node (.node
  (.empty) (.node (.empty) (.node (.leaf 885118284010701) (.empty)))) (.node (.empty) (.node
  (.empty) (.node (.leaf 48706661953972) (.empty))))) (.node (.empty) (.node (.node (.empty)
  (.node (.leaf 13857076888027) (.empty))) (.node (.empty) (.node (.leaf 398250103073901)
  (.empty))))))) (.node (.node (.node (.node (.node (.node (.leaf 28857664033333) (.empty))
  (.empty)) (.node (.empty) (.node (.leaf 18607017748951) (.empty)))) (.empty)) (.node (.node
  (.node (.node (.leaf 263694629220288) (.empty)) (.node (.leaf 16143192732841) (.empty)))
  (.empty)) (.node (.node (.node (.leaf 19694008890037) (.empty)) (.node (.leaf 201317875828563)
  (.empty))) (.node (.empty) (.node (.leaf 129749363684241) (.empty)))))) (.node (.node (.node
  (.node (.node (.leaf 20566529869864) (.empty)) (.empty)) (.empty)) (.node (.empty) (.node
  (.empty) (.node (.leaf 257569279025525) (.empty))))) (.node (.empty) (.node (.node (.empty)
  (.node (.leaf 13499703998278) (.empty))) (.node (.empty) (.node (.leaf 73818410144564)
  (.empty))))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 84231679954801)
  (.empty)) (.empty)) (.empty)) (.empty)) (.node (.node (.node (.node (.leaf 73550806796658)
  (.empty)) (.node (.leaf 43165856098732) (.empty))) (.empty)) (.node (.empty) (.node (.empty)
  (.node (.leaf 53238121601663) (.empty)))))) (.node (.node (.node (.node (.node (.leaf
  23709596636814) (.empty)) (.empty)) (.node (.empty) (.node (.leaf 172234316963796) (.empty))))
  (.node (.empty) (.node (.empty) (.node (.leaf 48514533774984) (.empty))))) (.node (.empty)
  (.node (.node (.node (.leaf 25171232243988) (.empty)) (.node (.leaf 11241882019300) (.empty)))
  (.node (.empty) (.node (.leaf 34608800713085) (.empty))))))) (.node (.node (.node (.node (.node
  (.node (.leaf 56393962492052) (.empty)) (.empty)) (.node (.empty) (.node (.leaf 209496296384780)
  (.empty)))) (.empty)) (.node (.node (.node (.node (.leaf 334731066239736) (.empty)) (.node
  (.leaf 8134373689254) (.empty))) (.empty)) (.node (.node (.node (.leaf 13991790517604) (.empty))
  (.empty)) (.node (.empty) (.node (.leaf 404665356933501) (.empty)))))) (.node (.node (.node
  (.node (.node (.leaf 87646556362108) (.empty)) (.empty)) (.empty)) (.node (.empty) (.node
  (.empty) (.node (.leaf 253062067224656) (.empty))))) (.node (.empty) (.node (.node (.empty)
  (.node (.leaf 36077600132680) (.empty))) (.node (.empty) (.node (.leaf 34696429467527)
  (.empty)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 311491441843922)
  (.empty)) (.empty)) (.node (.empty) (.node (.leaf 14471932811676) (.empty)))) (.empty)) (.node
  (.node (.node (.node (.leaf 15932959388758) (.empty)) (.node (.leaf 21101562507302) (.empty)))
  (.empty)) (.node (.empty) (.node (.empty) (.node (.leaf 29027371436094) (.empty)))))) (.node
  (.node (.node (.empty) (.node (.empty) (.node (.leaf 48549006997972) (.empty)))) (.node (.empty)
  (.node (.empty) (.node (.leaf 345051850717978) (.empty))))) (.node (.empty) (.node (.node (.node
  (.leaf 50281803167312) (.empty)) (.node (.leaf 53847179970044) (.empty))) (.node (.empty) (.node
  (.leaf 37262767319457) (.empty))))))) (.node (.node (.node (.node (.node (.node (.leaf
  304558398076501) (.empty)) (.empty)) (.node (.empty) (.node (.leaf 36446358659887) (.empty))))
  (.node (.empty) (.node (.empty) (.node (.leaf 272977363277846) (.empty))))) (.node (.node (.node
  (.empty) (.node (.leaf 11394797204907) (.empty))) (.empty)) (.node (.node (.node (.leaf
  9769255756366) (.empty)) (.node (.leaf 241917521759832) (.empty))) (.node (.empty) (.node (.leaf
  56140577757230) (.empty)))))) (.node (.node (.node (.node (.node (.leaf 51648261572153)
  (.empty)) (.empty)) (.empty)) (.node (.empty) (.node (.empty) (.node (.leaf 544202469782434)
  (.empty))))) (.node (.empty) (.node (.node (.empty) (.node (.leaf 56148760755684) (.empty)))
  (.node (.empty) (.node (.leaf 41219181367657) (.empty))))))))))) (.node (.node (.node (.node
  (.node (.node (.node (.node (.node (.node (.leaf 1512864947290863) (.leaf 20152742350523))
  (.empty)) (.node (.empty) (.node (.leaf 22344119202922) (.empty)))) (.empty)) (.node (.node
  (.node (.node (.leaf 16495668019373) (.empty)) (.empty)) (.empty)) (.node (.empty) (.node
  (.empty) (.node (.leaf 189655753859156) (.empty)))))) (.node (.node (.node (.node (.node (.leaf
  38172309454014) (.empty)) (.empty)) (.node (.empty) (.node (.leaf 63351016178189) (.empty))))
  (.node (.empty) (.node (.empty) (.node (.leaf 26259749690461) (.empty))))) (.node (.empty)
  (.node (.node (.node (.leaf 29152193074930) (.empty)) (.node (.leaf 19116549614668) (.empty)))
  (.node (.empty) (.node (.leaf 72122660295545) (.empty))))))) (.node (.node (.node (.node (.node
  (.node (.leaf 54221516598415) (.empty)) (.empty)) (.empty)) (.empty)) (.node (.node (.node
  (.node (.leaf 506740995214758) (.empty)) (.node (.leaf 19179980502749) (.empty))) (.empty))
  (.node (.empty) (.node (.empty) (.node (.leaf 316534257637529) (.empty)))))) (.node (.node
  (.node (.empty) (.node (.empty) (.node (.leaf 312587943765369) (.empty)))) (.node (.empty)
  (.node (.empty) (.node (.leaf 654768190908479) (.empty))))) (.node (.empty) (.node (.node
  (.empty) (.node (.leaf 16398074600716) (.empty))) (.node (.empty) (.node (.leaf 88468417342870)
  (.empty)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 387481558319129)
  (.empty)) (.empty)) (.empty)) (.empty)) (.node (.node (.node (.node (.leaf 27370009196401)
  (.empty)) (.empty)) (.empty)) (.node (.empty) (.node (.empty) (.node (.leaf 62204624489298)
  (.empty)))))) (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf 47279389937171)
  (.empty)))) (.node (.empty) (.node (.empty) (.node (.leaf 80514682272008) (.empty))))) (.node
  (.empty) (.node (.node (.empty) (.node (.leaf 15360950999390) (.empty))) (.node (.empty) (.node
  (.leaf 127722962677134) (.empty))))))) (.node (.node (.node (.node (.node (.node (.leaf
  39837953491811) (.empty)) (.empty)) (.node (.empty) (.node (.leaf 268255359633355) (.empty))))
  (.empty)) (.node (.node (.node (.node (.leaf 44733523202958) (.empty)) (.node (.leaf
  9637895152740) (.empty))) (.empty)) (.node (.node (.node (.leaf 17409229647740) (.empty)) (.node
  (.leaf 1980370097764711) (.empty))) (.node (.empty) (.node (.leaf 24060781257835) (.empty))))))
  (.node (.node (.node (.node (.node (.leaf 31014965283997) (.empty)) (.empty)) (.empty)) (.node
  (.empty) (.node (.empty) (.node (.leaf 337034174264923) (.empty))))) (.node (.empty) (.node
  (.node (.empty) (.node (.leaf 98142886224344) (.empty))) (.node (.empty) (.node (.leaf
  86821684888783) (.empty))))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.leaf
  1809370514756040) (.empty)) (.empty)) (.empty)) (.empty)) (.node (.node (.node (.node (.leaf
  27923665298335) (.empty)) (.node (.leaf 38409884609415) (.empty))) (.empty)) (.node (.empty)
  (.node (.empty) (.node (.leaf 64135726036638) (.empty)))))) (.node (.node (.node (.node (.node
  (.leaf 129454206503468) (.empty)) (.empty)) (.node (.empty) (.node (.leaf 243724460029358)
  (.empty)))) (.node (.empty) (.node (.empty) (.node (.leaf 38847760771372) (.empty))))) (.node
  (.empty) (.node (.node (.node (.leaf 54161681187476) (.empty)) (.node (.leaf 10515092042508)
  (.empty))) (.node (.empty) (.node (.leaf 43810892255926) (.empty))))))) (.node (.node (.node
  (.node (.node (.node (.leaf 151461338954927) (.empty)) (.empty)) (.node (.empty) (.node (.leaf
  53964357539330) (.empty)))) (.empty)) (.node (.node (.node (.node (.leaf 19048363635428)
  (.empty)) (.node (.leaf 30880835686531) (.empty))) (.empty)) (.node (.node (.node (.leaf
  44191054281773) (.empty)) (.empty)) (.node (.empty) (.node (.leaf 85437648706904) (.empty))))))
  (.node (.node (.node (.node (.node (.leaf 17545524366169) (.empty)) (.empty)) (.empty)) (.node
  (.empty) (.node (.empty) (.node (.leaf 40115238151615) (.empty))))) (.node (.empty) (.node
  (.node (.empty) (.node (.leaf 104577312408663) (.empty))) (.node (.empty) (.node (.leaf
  57976124285754) (.empty)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf
  53677541679285) (.empty)) (.empty)) (.node (.empty) (.node (.leaf 12209388608626) (.empty))))
  (.empty)) (.node (.node (.node (.node (.leaf 77900222446040) (.empty)) (.node (.leaf
  23409901478312) (.empty))) (.empty)) (.node (.empty) (.node (.empty) (.node (.leaf
  130922555684813) (.empty)))))) (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf
  178456578758662) (.empty)))) (.node (.empty) (.node (.empty) (.node (.leaf 128534477563806)
  (.empty))))) (.node (.empty) (.node (.node (.node (.leaf 10635981658536) (.empty)) (.node (.leaf
  36676548135572) (.empty))) (.node (.empty) (.node (.leaf 37301173418329) (.empty))))))) (.node
  (.node (.node (.node (.node (.node (.leaf 75028378007168) (.empty)) (.empty)) (.node (.empty)
  (.node (.leaf 56254838454048) (.empty)))) (.node (.empty) (.node (.empty) (.node (.leaf
  101522449928318) (.empty))))) (.node (.node (.node (.empty) (.node (.leaf 10213393455207)
  (.empty))) (.empty)) (.node (.node (.node (.leaf 39876082122822) (.empty)) (.node (.leaf
  18251027535539) (.empty))) (.node (.empty) (.node (.leaf 35299407905545) (.empty)))))) (.node
  (.node (.node (.node (.node (.leaf 232078109350669) (.empty)) (.empty)) (.empty)) (.node
  (.empty) (.node (.empty) (.node (.leaf 696141190687936) (.empty))))) (.node (.empty) (.node
  (.node (.empty) (.node (.leaf 20851003126414) (.empty))) (.node (.empty) (.node (.leaf
  25627283210453) (.empty)))))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.node
  (.leaf 511061397621063) (.empty)) (.empty)) (.empty)) (.empty)) (.node (.node (.node (.node
  (.leaf 23218761075740) (.empty)) (.empty)) (.empty)) (.node (.empty) (.node (.empty) (.node
  (.leaf 103129203015141) (.empty)))))) (.node (.node (.node (.empty) (.node (.empty) (.node
  (.leaf 32335434758977) (.empty)))) (.node (.empty) (.node (.empty) (.node (.leaf 65124761494685)
  (.empty))))) (.node (.empty) (.node (.node (.node (.leaf 23247745663239) (.empty)) (.node (.leaf
  375587450790198) (.empty))) (.node (.empty) (.node (.leaf 57988527713636) (.empty))))))) (.node
  (.node (.node (.node (.node (.node (.leaf 103919151056267) (.empty)) (.empty)) (.node (.empty)
  (.node (.leaf 22501250637440) (.empty)))) (.empty)) (.node (.node (.node (.node (.leaf
  25994476987556) (.empty)) (.node (.leaf 24094064537151) (.empty))) (.empty)) (.node (.empty)
  (.node (.empty) (.node (.leaf 51318883661584) (.empty)))))) (.node (.node (.node (.node (.node
  (.leaf 35186279205474) (.empty)) (.empty)) (.node (.empty) (.node (.leaf 898309861919582)
  (.empty)))) (.node (.empty) (.node (.empty) (.node (.leaf 159773270517426) (.empty))))) (.node
  (.empty) (.node (.node (.empty) (.node (.leaf 11556690667836) (.empty))) (.node (.empty) (.node
  (.leaf 17832099676910) (.empty)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf
  83697676474489) (.empty)) (.empty)) (.empty)) (.empty)) (.node (.node (.node (.node (.leaf
  22117469525272) (.empty)) (.empty)) (.empty)) (.node (.empty) (.node (.empty) (.node (.leaf
  102870322982778) (.empty)))))) (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf
  246997615713582) (.empty)))) (.node (.empty) (.node (.empty) (.node (.leaf 59490544492814)
  (.empty))))) (.node (.empty) (.node (.node (.empty) (.node (.leaf 19063983156556) (.empty)))
  (.node (.empty) (.node (.leaf 81559969381434) (.empty))))))) (.node (.node (.node (.node (.node
  (.node (.leaf 396695202095048) (.empty)) (.empty)) (.node (.empty) (.node (.leaf 25380457857514)
  (.empty)))) (.node (.empty) (.node (.empty) (.node (.leaf 429800615122524) (.empty))))) (.node
  (.node (.node (.node (.leaf 2539839685814930) (.empty)) (.node (.leaf 14254321364301) (.empty)))
  (.empty)) (.node (.node (.node (.leaf 11707508142538) (.empty)) (.node (.leaf 33265737784746)
  (.empty))) (.node (.empty) (.node (.leaf 237103526960574) (.empty)))))) (.node (.node (.node
  (.node (.node (.leaf 148224315674344) (.empty)) (.empty)) (.empty)) (.node (.empty) (.node
  (.empty) (.node (.leaf 489191327822297) (.empty))))) (.node (.empty) (.node (.node (.empty)
  (.node (.leaf 20300519981362) (.empty))) (.node (.empty) (.node (.leaf 33114173828530)
  (.empty))))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 283525425596770)
  (.empty)) (.empty)) (.empty)) (.empty)) (.node (.node (.node (.node (.leaf 52965489787478)
  (.empty)) (.node (.leaf 9070432550117) (.empty))) (.empty)) (.node (.empty) (.node (.empty)
  (.node (.leaf 271076347985696) (.empty)))))) (.node (.node (.node (.node (.node (.leaf
  20075767888878) (.empty)) (.empty)) (.node (.empty) (.node (.leaf 31047398778524) (.empty))))
  (.node (.empty) (.node (.empty) (.node (.leaf 36829382651118) (.empty))))) (.node (.empty)
  (.node (.node (.node (.leaf 27787489254703) (.empty)) (.node (.leaf 54467119380088) (.empty)))
  (.node (.empty) (.node (.leaf 300791290092400) (.empty))))))) (.node (.node (.node (.node (.node
  (.node (.leaf 85709884708764) (.empty)) (.empty)) (.node (.empty) (.node (.leaf 49645130718180)
  (.empty)))) (.empty)) (.node (.node (.node (.node (.leaf 24956858031636) (.empty)) (.node (.leaf
  33019451527077) (.empty))) (.empty)) (.node (.node (.node (.leaf 12424559797568) (.empty))
  (.empty)) (.node (.empty) (.node (.leaf 27102274766942) (.empty)))))) (.node (.node (.node
  (.node (.node (.leaf 32192790470558) (.empty)) (.empty)) (.empty)) (.node (.empty) (.node
  (.empty) (.node (.leaf 53135158759780) (.empty))))) (.node (.empty) (.node (.node (.empty)
  (.node (.leaf 165568021943060) (.empty))) (.node (.empty) (.node (.leaf 17410097544848)
  (.empty)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 437978927250741)
  (.empty)) (.empty)) (.node (.empty) (.node (.leaf 77408864574504) (.empty)))) (.empty)) (.node
  (.node (.node (.node (.leaf 14874925593797) (.empty)) (.node (.leaf 45534236465334) (.empty)))
  (.empty)) (.node (.empty) (.node (.empty) (.node (.leaf 61956428479135) (.empty)))))) (.node
  (.node (.node (.empty) (.node (.empty) (.node (.leaf 993057015689816) (.empty)))) (.node
  (.empty) (.node (.empty) (.node (.leaf 105437048746428) (.empty))))) (.node (.empty) (.node
  (.node (.node (.leaf 44601435681241) (.empty)) (.node (.leaf 19967368314240) (.empty))) (.node
  (.empty) (.node (.leaf 50205517919669) (.empty))))))) (.node (.node (.node (.node (.node (.node
  (.leaf 94151226534250) (.empty)) (.empty)) (.node (.empty) (.node (.leaf 100547455180353)
  (.empty)))) (.node (.empty) (.node (.empty) (.node (.leaf 100146775273752) (.empty))))) (.node
  (.node (.node (.empty) (.node (.leaf 35832956919037) (.empty))) (.empty)) (.node (.node (.node
  (.leaf 37649770951759) (.empty)) (.node (.leaf 13873069832989) (.empty))) (.node (.empty) (.node
  (.leaf 121308603948543) (.empty)))))) (.node (.node (.node (.node (.node (.leaf 145291092519163)
  (.empty)) (.empty)) (.empty)) (.node (.empty) (.node (.empty) (.node (.leaf 203707439844840)
  (.empty))))) (.node (.empty) (.node (.node (.empty) (.node (.leaf 11280967571911) (.empty)))
  (.node (.empty) (.node (.leaf 35281913154046) (.empty)))))))))))

/-- Certificate definition `quadSub1_1`. -/
def quadSub1_1 : NatTree :=
  .node (.node (.node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf
  1803292587889884) (.leaf 13025891927031)) (.empty)) (.node (.empty) (.node (.leaf
  14439618527793) (.empty)))) (.empty)) (.node (.node (.node (.node (.leaf 32338313205256)
  (.empty)) (.empty)) (.empty)) (.node (.empty) (.node (.empty) (.node (.leaf 253925522983449)
  (.empty)))))) (.node (.node (.node (.node (.node (.leaf 84171719668844) (.empty)) (.empty))
  (.node (.empty) (.node (.leaf 26918669891617) (.empty)))) (.node (.empty) (.node (.empty) (.node
  (.leaf 32417886231165) (.empty))))) (.node (.empty) (.node (.node (.node (.leaf 24802574353983)
  (.empty)) (.node (.leaf 48130614684600) (.empty))) (.node (.empty) (.node (.leaf
  102638509874828) (.empty))))))) (.node (.node (.node (.node (.node (.node (.leaf 80134458226989)
  (.empty)) (.empty)) (.empty)) (.empty)) (.node (.node (.node (.node (.leaf 43798630796567)
  (.empty)) (.node (.leaf 44012497149186) (.empty))) (.empty)) (.node (.empty) (.node (.empty)
  (.node (.leaf 69331218235560) (.empty)))))) (.node (.node (.node (.empty) (.node (.empty) (.node
  (.leaf 198550604747013) (.empty)))) (.node (.empty) (.node (.empty) (.node (.leaf
  77915804586413) (.empty))))) (.node (.empty) (.node (.node (.empty) (.node (.leaf
  156159408011989) (.empty))) (.node (.empty) (.node (.leaf 43747473487105) (.empty)))))))) (.node
  (.node (.node (.node (.node (.node (.node (.leaf 127671407036885) (.empty)) (.empty)) (.empty))
  (.empty)) (.node (.node (.node (.node (.leaf 105268390243953) (.empty)) (.empty)) (.empty))
  (.node (.empty) (.node (.empty) (.node (.leaf 456539622526677) (.empty)))))) (.node (.node
  (.node (.empty) (.node (.empty) (.node (.leaf 40794549412156) (.empty)))) (.node (.empty) (.node
  (.empty) (.node (.leaf 377475720133800) (.empty))))) (.node (.empty) (.node (.node (.node (.leaf
  43092753645624) (.empty)) (.node (.leaf 46366006523322) (.empty))) (.node (.empty) (.node (.leaf
  89317909925077) (.empty))))))) (.node (.node (.node (.node (.node (.node (.leaf 27489522932040)
  (.empty)) (.empty)) (.node (.empty) (.node (.leaf 63560009752654) (.empty)))) (.empty)) (.node
  (.node (.node (.node (.leaf 100139153400436) (.empty)) (.node (.leaf 10902315466782) (.empty)))
  (.empty)) (.node (.node (.node (.leaf 34630436230595) (.empty)) (.empty)) (.node (.empty) (.node
  (.leaf 19797489743570) (.empty)))))) (.node (.node (.node (.node (.node (.leaf 21706637578836)
  (.empty)) (.empty)) (.empty)) (.node (.empty) (.node (.empty) (.node (.leaf 224957914235857)
  (.empty))))) (.node (.empty) (.node (.node (.empty) (.node (.leaf 56458779314842) (.empty)))
  (.node (.empty) (.node (.leaf 20402589007828) (.empty))))))))) (.node (.node (.node (.node
  (.node (.node (.node (.node (.leaf 509744050570970) (.empty)) (.empty)) (.empty)) (.empty))
  (.node (.node (.node (.node (.leaf 97186067950725) (.empty)) (.empty)) (.empty)) (.node (.empty)
  (.node (.empty) (.node (.leaf 35388288991986) (.empty)))))) (.node (.node (.node (.node (.node
  (.leaf 74167744142012) (.empty)) (.empty)) (.node (.empty) (.node (.leaf 107669159905579)
  (.empty)))) (.node (.empty) (.node (.empty) (.node (.leaf 100242854904138) (.empty))))) (.node
  (.empty) (.node (.node (.node (.leaf 24331859718858) (.empty)) (.node (.leaf 12473033172031)
  (.empty))) (.node (.empty) (.node (.leaf 26506540383007) (.empty))))))) (.node (.node (.node
  (.node (.node (.node (.leaf 228516992226304) (.empty)) (.empty)) (.node (.empty) (.node (.leaf
  124866856539873) (.empty)))) (.empty)) (.node (.node (.node (.node (.leaf 33512113136409)
  (.empty)) (.node (.leaf 19838054828683) (.empty))) (.empty)) (.node (.empty) (.node (.empty)
  (.node (.leaf 32103344632030) (.empty)))))) (.node (.node (.node (.node (.node (.leaf
  13787218761074) (.empty)) (.empty)) (.empty)) (.node (.empty) (.node (.empty) (.node (.leaf
  73706116628777) (.empty))))) (.node (.empty) (.node (.node (.empty) (.node (.leaf
  42433929598556) (.empty))) (.node (.empty) (.node (.leaf 275212182446348) (.empty)))))))) (.node
  (.node (.node (.node (.node (.node (.node (.leaf 48716062431097) (.empty)) (.empty)) (.node
  (.empty) (.node (.leaf 17320077302641) (.empty)))) (.empty)) (.node (.node (.node (.node (.leaf
  37967228959249) (.empty)) (.node (.leaf 27855702755264) (.empty))) (.empty)) (.node (.empty)
  (.node (.empty) (.node (.leaf 118444736786013) (.empty)))))) (.node (.node (.node (.empty)
  (.node (.empty) (.node (.leaf 138755166667989) (.empty)))) (.node (.empty) (.node (.empty)
  (.node (.leaf 142267566468058) (.empty))))) (.node (.empty) (.node (.node (.node (.leaf
  13469298861534) (.empty)) (.node (.leaf 13576357864628) (.empty))) (.node (.empty) (.node (.leaf
  67748921861115) (.empty))))))) (.node (.node (.node (.node (.node (.node (.leaf 66207325896003)
  (.empty)) (.empty)) (.node (.empty) (.node (.leaf 256321172713325) (.empty)))) (.node (.empty)
  (.node (.empty) (.node (.leaf 50522604128559) (.empty))))) (.node (.node (.node (.empty) (.node
  (.leaf 10257409768875) (.empty))) (.empty)) (.node (.node (.node (.leaf 14160293953796)
  (.empty)) (.node (.leaf 41401452378595) (.empty))) (.node (.empty) (.node (.leaf 66663883135807)
  (.empty)))))) (.node (.node (.node (.node (.node (.leaf 126381068734609) (.empty)) (.empty))
  (.empty)) (.node (.empty) (.node (.empty) (.node (.leaf 730479194066740) (.empty))))) (.node
  (.empty) (.node (.node (.empty) (.node (.leaf 41143955651312) (.empty))) (.node (.empty) (.node
  (.leaf 13697992503209) (.empty)))))))))) (.node (.node (.node (.node (.node (.node (.node (.node
  (.node (.leaf 479753943061075) (.empty)) (.empty)) (.empty)) (.empty)) (.node (.node (.node
  (.node (.leaf 14526721359348) (.empty)) (.empty)) (.empty)) (.node (.empty) (.node (.empty)
  (.node (.leaf 48892218705912) (.empty)))))) (.node (.node (.node (.node (.node (.leaf
  42814885444135) (.empty)) (.empty)) (.node (.empty) (.node (.leaf 18463626236963) (.empty))))
  (.node (.empty) (.node (.empty) (.node (.leaf 34870891951794) (.empty))))) (.node (.empty)
  (.node (.node (.node (.leaf 47555264941224) (.empty)) (.node (.leaf 53583078179058) (.empty)))
  (.node (.empty) (.node (.leaf 101921719656947) (.empty))))))) (.node (.node (.node (.node (.node
  (.node (.leaf 244805817658584) (.empty)) (.empty)) (.node (.empty) (.node (.leaf 33645206646823)
  (.empty)))) (.empty)) (.node (.node (.node (.node (.leaf 36511030042148) (.empty)) (.node (.leaf
  19503901399990) (.empty))) (.empty)) (.node (.empty) (.node (.empty) (.node (.leaf
  30547090793991) (.empty)))))) (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf
  342279138783659) (.empty)))) (.node (.empty) (.node (.empty) (.node (.leaf 381610192107306)
  (.empty))))) (.node (.empty) (.node (.node (.empty) (.node (.leaf 15790601605504) (.empty)))
  (.node (.empty) (.node (.leaf 16862172710494) (.empty)))))))) (.node (.node (.node (.node (.node
  (.node (.node (.leaf 210257981371411) (.empty)) (.empty)) (.empty)) (.empty)) (.node (.node
  (.node (.node (.leaf 29783606588009) (.empty)) (.empty)) (.empty)) (.node (.empty) (.node
  (.empty) (.node (.leaf 75525970633816) (.empty)))))) (.node (.node (.node (.empty) (.node
  (.empty) (.node (.leaf 144740840320866) (.empty)))) (.node (.empty) (.node (.empty) (.node
  (.leaf 68934693247040) (.empty))))) (.node (.empty) (.node (.node (.empty) (.node (.leaf
  8276184437368) (.empty))) (.node (.empty) (.node (.leaf 287716478087121) (.empty))))))) (.node
  (.node (.node (.node (.node (.node (.leaf 53296803932975) (.empty)) (.empty)) (.node (.empty)
  (.node (.leaf 26070436433900) (.empty)))) (.empty)) (.node (.node (.node (.node (.leaf
  214237222028218) (.empty)) (.node (.leaf 32250761154231) (.empty))) (.empty)) (.node (.node
  (.node (.leaf 9123889202518) (.empty)) (.node (.leaf 63163061002510) (.empty))) (.node (.empty)
  (.node (.leaf 70505699089429) (.empty)))))) (.node (.node (.node (.node (.node (.leaf
  42118321815536) (.empty)) (.empty)) (.empty)) (.node (.empty) (.node (.empty) (.node (.leaf
  225378161762985) (.empty))))) (.node (.empty) (.node (.node (.empty) (.node (.leaf
  21556050045820) (.empty))) (.node (.empty) (.node (.leaf 18121978205888) (.empty))))))))) (.node
  (.node (.node (.node (.node (.node (.node (.node (.leaf 135409764316789) (.empty)) (.empty))
  (.empty)) (.empty)) (.node (.node (.node (.node (.leaf 107294729373327) (.empty)) (.node (.leaf
  19773563241232) (.empty))) (.empty)) (.node (.empty) (.node (.empty) (.node (.leaf
  126244087952863) (.empty)))))) (.node (.node (.node (.node (.node (.leaf 18822560816890)
  (.empty)) (.empty)) (.node (.empty) (.node (.leaf 309139846702222) (.empty)))) (.node (.empty)
  (.node (.empty) (.node (.leaf 59069237593113) (.empty))))) (.node (.empty) (.node (.node (.node
  (.leaf 31242665936362) (.empty)) (.node (.leaf 93856209978751) (.empty))) (.node (.empty) (.node
  (.leaf 81280659180673) (.empty))))))) (.node (.node (.node (.node (.node (.node (.leaf
  187459268791688) (.empty)) (.empty)) (.node (.empty) (.node (.leaf 132194131507916) (.empty))))
  (.empty)) (.node (.node (.node (.node (.leaf 84016355759042) (.empty)) (.node (.leaf
  16149114259592) (.empty))) (.empty)) (.node (.node (.node (.leaf 11436658897968) (.empty))
  (.empty)) (.node (.empty) (.node (.leaf 52055017720891) (.empty)))))) (.node (.node (.node
  (.node (.node (.leaf 46272882120000) (.empty)) (.empty)) (.empty)) (.node (.empty) (.node
  (.empty) (.node (.leaf 113542600500800) (.empty))))) (.node (.empty) (.node (.node (.empty)
  (.node (.leaf 100364157538141) (.empty))) (.node (.empty) (.node (.leaf 16393090378498)
  (.empty)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 122951673965393)
  (.empty)) (.empty)) (.node (.empty) (.node (.leaf 17030636698970) (.empty)))) (.empty)) (.node
  (.node (.node (.node (.leaf 13912238107836) (.empty)) (.node (.leaf 49962935449223) (.empty)))
  (.empty)) (.node (.empty) (.node (.empty) (.node (.leaf 53792662016526) (.empty)))))) (.node
  (.node (.node (.empty) (.node (.empty) (.node (.leaf 152903154021540) (.empty)))) (.node
  (.empty) (.node (.empty) (.node (.leaf 137863786339556) (.empty))))) (.node (.empty) (.node
  (.node (.empty) (.node (.leaf 19778555910307) (.empty))) (.node (.empty) (.node (.leaf
  25436633616596) (.empty))))))) (.node (.node (.node (.node (.node (.node (.leaf 349029466093653)
  (.empty)) (.empty)) (.node (.empty) (.node (.leaf 37833750200250) (.empty)))) (.node (.empty)
  (.node (.empty) (.node (.leaf 339296976594782) (.empty))))) (.node (.node (.node (.empty) (.node
  (.leaf 17254873282749) (.empty))) (.empty)) (.node (.node (.node (.leaf 24217114144405)
  (.empty)) (.node (.leaf 43498540439106) (.empty))) (.node (.empty) (.node (.leaf
  268097876528898) (.empty)))))) (.node (.node (.node (.node (.node (.leaf 42512249011344)
  (.empty)) (.empty)) (.empty)) (.node (.empty) (.node (.empty) (.node (.leaf 475720300742290)
  (.empty))))) (.node (.empty) (.node (.node (.empty) (.node (.leaf 12628977304085) (.empty)))
  (.node (.empty) (.node (.leaf 185135132666480) (.empty))))))))))) (.node (.node (.node (.node
  (.node (.node (.node (.node (.node (.node (.leaf 638531019363839) (.empty)) (.empty)) (.empty))
  (.empty)) (.node (.node (.node (.node (.leaf 22612917279358) (.empty)) (.empty)) (.empty))
  (.node (.empty) (.node (.empty) (.node (.leaf 295478288609826) (.empty)))))) (.node (.node
  (.node (.node (.node (.leaf 56534274029580) (.empty)) (.empty)) (.node (.empty) (.node (.leaf
  147666809190803) (.empty)))) (.node (.empty) (.node (.empty) (.node (.leaf 27447907996025)
  (.empty))))) (.node (.empty) (.node (.node (.node (.leaf 23614260182266) (.empty)) (.node (.leaf
  26704829858510) (.empty))) (.node (.empty) (.node (.leaf 35896368382828) (.empty))))))) (.node
  (.node (.node (.node (.node (.node (.leaf 30780706182364) (.empty)) (.empty)) (.node (.empty)
  (.node (.leaf 24754942411514) (.empty)))) (.empty)) (.node (.node (.node (.node (.leaf
  72945913198394) (.empty)) (.node (.leaf 38860909338618) (.empty))) (.empty)) (.node (.empty)
  (.node (.empty) (.node (.leaf 55616985261039) (.empty)))))) (.node (.node (.node (.empty) (.node
  (.empty) (.node (.leaf 291659873732608) (.empty)))) (.node (.empty) (.node (.empty) (.node
  (.leaf 319245197143392) (.empty))))) (.node (.empty) (.node (.node (.empty) (.node (.leaf
  10237833453213) (.empty))) (.node (.empty) (.node (.leaf 28507898105324) (.empty)))))))) (.node
  (.node (.node (.node (.node (.node (.node (.leaf 233331915159752) (.empty)) (.empty)) (.empty))
  (.empty)) (.node (.node (.node (.node (.leaf 11839921071009) (.empty)) (.empty)) (.empty))
  (.node (.empty) (.node (.empty) (.node (.leaf 59976629900629) (.empty)))))) (.node (.node (.node
  (.empty) (.node (.empty) (.node (.leaf 115066984544538) (.empty)))) (.node (.empty) (.node
  (.empty) (.node (.leaf 23153681003290) (.empty))))) (.node (.empty) (.node (.node (.empty)
  (.node (.leaf 20639214168331) (.empty))) (.node (.empty) (.node (.leaf 221748973737350)
  (.empty))))))) (.node (.node (.node (.node (.node (.node (.leaf 40814267819412) (.empty))
  (.empty)) (.node (.empty) (.node (.leaf 34390838055437) (.empty)))) (.empty)) (.node (.node
  (.node (.node (.leaf 85024764673931) (.empty)) (.node (.leaf 7499886346908) (.empty))) (.empty))
  (.node (.node (.node (.leaf 39662176201986) (.empty)) (.node (.leaf 161078871674772) (.empty)))
  (.node (.empty) (.node (.leaf 199715262544873) (.empty)))))) (.node (.node (.node (.node (.node
  (.leaf 32979755836124) (.empty)) (.empty)) (.empty)) (.node (.empty) (.node (.empty) (.node
  (.leaf 276585366111655) (.empty))))) (.node (.empty) (.node (.node (.empty) (.node (.leaf
  27688469377829) (.empty))) (.node (.empty) (.node (.leaf 633962686878131) (.empty)))))))))
  (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 267380311773762) (.empty))
  (.empty)) (.empty)) (.empty)) (.node (.node (.node (.node (.leaf 27572425884857) (.empty))
  (.empty)) (.empty)) (.node (.empty) (.node (.empty) (.node (.leaf 68050898845780) (.empty))))))
  (.node (.node (.node (.node (.node (.leaf 28112672256706) (.empty)) (.empty)) (.node (.empty)
  (.node (.leaf 70546166929129) (.empty)))) (.node (.empty) (.node (.empty) (.node (.leaf
  24816740970622) (.empty))))) (.node (.empty) (.node (.node (.node (.leaf 59859708332998)
  (.empty)) (.node (.leaf 9843077539300) (.empty))) (.node (.empty) (.node (.leaf 50215699967466)
  (.empty))))))) (.node (.node (.node (.node (.node (.node (.leaf 58806089397150) (.empty))
  (.empty)) (.node (.empty) (.node (.leaf 196511608667424) (.empty)))) (.empty)) (.node (.node
  (.node (.node (.leaf 59962498768774) (.empty)) (.node (.leaf 20213029062650) (.empty)))
  (.empty)) (.node (.node (.node (.leaf 21104637333187) (.empty)) (.empty)) (.node (.empty) (.node
  (.leaf 62284132890566) (.empty)))))) (.node (.node (.node (.node (.node (.leaf 19592551197450)
  (.empty)) (.empty)) (.empty)) (.node (.empty) (.node (.empty) (.node (.leaf 84312376708791)
  (.empty))))) (.node (.empty) (.node (.node (.empty) (.node (.leaf 29857813908917) (.empty)))
  (.node (.empty) (.node (.leaf 40633932442684) (.empty)))))))) (.node (.node (.node (.node (.node
  (.node (.node (.leaf 559245676434457) (.empty)) (.empty)) (.node (.empty) (.node (.leaf
  11418102523380) (.empty)))) (.empty)) (.node (.node (.node (.node (.leaf 133516395267951)
  (.empty)) (.node (.leaf 26236933544448) (.empty))) (.empty)) (.node (.empty) (.node (.empty)
  (.node (.leaf 53997924933132) (.empty)))))) (.node (.node (.node (.empty) (.node (.empty) (.node
  (.leaf 79278850858281) (.empty)))) (.node (.empty) (.node (.empty) (.node (.leaf
  1010189484989831) (.empty))))) (.node (.empty) (.node (.node (.node (.leaf 23196062473638)
  (.empty)) (.node (.leaf 78664359553217) (.empty))) (.node (.empty) (.node (.leaf 58948996463455)
  (.empty))))))) (.node (.node (.node (.node (.node (.node (.leaf 192769500296217) (.empty))
  (.empty)) (.node (.empty) (.node (.leaf 125177858219980) (.empty)))) (.node (.empty) (.node
  (.empty) (.node (.leaf 69432698305227) (.empty))))) (.node (.node (.node (.empty) (.node (.leaf
  9336062010762) (.empty))) (.empty)) (.node (.node (.node (.leaf 19434111814107) (.empty)) (.node
  (.leaf 61201715611112) (.empty))) (.node (.empty) (.node (.leaf 22627092040204) (.empty))))))
  (.node (.node (.node (.node (.node (.leaf 140192067996471) (.empty)) (.empty)) (.empty)) (.node
  (.empty) (.node (.empty) (.node (.leaf 258280156714161) (.empty))))) (.node (.empty) (.node
  (.node (.empty) (.node (.leaf 29726273332362) (.empty))) (.node (.empty) (.node (.leaf
  33741888997090) (.empty)))))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.node
  (.leaf 368223269687399) (.empty)) (.empty)) (.empty)) (.empty)) (.node (.node (.node (.node
  (.leaf 214930751876551) (.empty)) (.empty)) (.empty)) (.node (.empty) (.node (.empty) (.node
  (.leaf 222266247655362) (.empty)))))) (.node (.node (.node (.empty) (.node (.empty) (.node
  (.leaf 47179302549864) (.empty)))) (.node (.empty) (.node (.empty) (.node (.leaf
  490518174586647) (.empty))))) (.node (.empty) (.node (.node (.node (.leaf 53324399302372)
  (.empty)) (.node (.leaf 31182241172611) (.empty))) (.node (.empty) (.node (.leaf
  249826057891413) (.empty))))))) (.node (.node (.node (.node (.node (.node (.leaf 44098990407207)
  (.empty)) (.empty)) (.node (.empty) (.node (.leaf 49001799207180) (.empty)))) (.empty)) (.node
  (.node (.node (.node (.leaf 64226750460294) (.empty)) (.node (.leaf 20341655645928) (.empty)))
  (.empty)) (.node (.empty) (.node (.empty) (.node (.leaf 41940319257168) (.empty)))))) (.node
  (.node (.node (.node (.node (.leaf 22609115096219) (.empty)) (.empty)) (.node (.empty) (.node
  (.leaf 965576618958623) (.empty)))) (.node (.empty) (.node (.empty) (.node (.leaf
  65751350017092) (.empty))))) (.node (.empty) (.node (.node (.empty) (.node (.leaf
  22502265824239) (.empty))) (.node (.empty) (.node (.leaf 31124312299948) (.empty)))))))) (.node
  (.node (.node (.node (.node (.node (.node (.leaf 73186180007142) (.empty)) (.empty)) (.empty))
  (.empty)) (.node (.node (.node (.node (.leaf 67340890736316) (.empty)) (.node (.leaf
  36467818407510) (.empty))) (.empty)) (.node (.empty) (.node (.empty) (.node (.leaf
  233082562490386) (.empty)))))) (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf
  77420830110503) (.empty)))) (.node (.empty) (.node (.empty) (.node (.leaf 32568005879586)
  (.empty))))) (.node (.empty) (.node (.node (.empty) (.node (.leaf 72759496309697) (.empty)))
  (.node (.empty) (.node (.leaf 145788042382604) (.empty))))))) (.node (.node (.node (.node (.node
  (.node (.leaf 95464637487799) (.empty)) (.empty)) (.node (.empty) (.node (.leaf 17623959866260)
  (.empty)))) (.node (.empty) (.node (.empty) (.node (.leaf 84065196003876) (.empty))))) (.node
  (.node (.node (.empty) (.node (.leaf 28133726787382) (.empty))) (.empty)) (.node (.node (.node
  (.leaf 13153954980529) (.empty)) (.node (.leaf 76023016342948) (.empty))) (.node (.empty) (.node
  (.leaf 173389734431437) (.empty)))))) (.node (.node (.node (.node (.node (.leaf 84750406597286)
  (.empty)) (.empty)) (.empty)) (.node (.empty) (.node (.empty) (.node (.leaf 681911751999467)
  (.empty))))) (.node (.empty) (.node (.node (.empty) (.node (.leaf 14160253311766) (.empty)))
  (.node (.empty) (.node (.leaf 18896722892334) (.empty))))))))) (.node (.node (.node (.node
  (.node (.node (.node (.node (.leaf 219527105238581) (.empty)) (.empty)) (.empty)) (.empty))
  (.node (.node (.node (.node (.leaf 19549267941642) (.empty)) (.node (.leaf 11469396099454)
  (.empty))) (.empty)) (.node (.empty) (.node (.empty) (.node (.leaf 103079283466378)
  (.empty)))))) (.node (.node (.node (.node (.node (.leaf 28157832039398) (.empty)) (.empty))
  (.node (.empty) (.node (.leaf 28093942329202) (.empty)))) (.node (.empty) (.node (.empty) (.node
  (.leaf 20034538784503) (.empty))))) (.node (.empty) (.node (.node (.node (.leaf 32849551655861)
  (.empty)) (.node (.leaf 26486646455781) (.empty))) (.node (.empty) (.node (.leaf 99438261894248)
  (.empty))))))) (.node (.node (.node (.node (.node (.node (.leaf 381407686799262) (.empty))
  (.empty)) (.node (.empty) (.node (.leaf 43609528281141) (.empty)))) (.empty)) (.node (.node
  (.node (.node (.leaf 56457747486195) (.empty)) (.node (.leaf 11728524968376) (.empty)))
  (.empty)) (.node (.node (.node (.leaf 12476734016850) (.empty)) (.empty)) (.node (.empty) (.node
  (.leaf 23857082338830) (.empty)))))) (.node (.node (.node (.node (.node (.leaf 63726057401772)
  (.empty)) (.empty)) (.empty)) (.node (.empty) (.node (.empty) (.node (.leaf 128329886279986)
  (.empty))))) (.node (.empty) (.node (.node (.empty) (.node (.leaf 84831730327363) (.empty)))
  (.node (.empty) (.node (.leaf 20505693120353) (.empty)))))))) (.node (.node (.node (.node (.node
  (.node (.node (.leaf 185311561715047) (.empty)) (.empty)) (.node (.empty) (.node (.leaf
  43807037732655) (.empty)))) (.empty)) (.node (.node (.node (.node (.leaf 17619961162556)
  (.empty)) (.node (.leaf 20284594899020) (.empty))) (.empty)) (.node (.empty) (.node (.empty)
  (.node (.leaf 42661544800123) (.empty)))))) (.node (.node (.node (.empty) (.node (.empty) (.node
  (.leaf 276270147656763) (.empty)))) (.node (.empty) (.node (.empty) (.node (.leaf
  82527521341223) (.empty))))) (.node (.empty) (.node (.node (.empty) (.node (.leaf
  70912527828794) (.empty))) (.node (.empty) (.node (.leaf 56162533815232) (.empty))))))) (.node
  (.node (.node (.node (.node (.node (.leaf 221806400878234) (.empty)) (.empty)) (.node (.empty)
  (.node (.leaf 151157592687062) (.empty)))) (.node (.empty) (.node (.empty) (.node (.leaf
  176390245379894) (.empty))))) (.node (.empty) (.node (.node (.node (.leaf 24118742412793)
  (.empty)) (.node (.leaf 24385981648043) (.empty))) (.node (.empty) (.node (.leaf 44438397448501)
  (.empty)))))) (.node (.node (.node (.node (.node (.leaf 59693975383963) (.empty)) (.empty))
  (.empty)) (.node (.empty) (.node (.empty) (.node (.leaf 231869956862641) (.empty))))) (.node
  (.empty) (.node (.node (.empty) (.node (.leaf 8828937841866) (.empty))) (.node (.empty) (.node
  (.leaf 25561420236751) (.empty)))))))))))

/-- Certificate definition `quadSub1_2`. -/
def quadSub1_2 : NatTree :=
  .node (.node (.node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf
  2547238084178279) (.leaf 70195782020382)) (.empty)) (.node (.empty) (.node (.leaf
  27166088683949) (.empty)))) (.empty)) (.node (.node (.node (.node (.leaf 40564682930431)
  (.empty)) (.empty)) (.empty)) (.node (.empty) (.node (.empty) (.node (.leaf 327420127890320)
  (.empty)))))) (.node (.node (.node (.node (.node (.leaf 46154808375536) (.empty)) (.empty))
  (.node (.empty) (.node (.leaf 46605786653247) (.empty)))) (.node (.empty) (.node (.empty) (.node
  (.leaf 42416962025957) (.empty))))) (.node (.empty) (.node (.node (.node (.leaf 34831990122641)
  (.empty)) (.node (.leaf 39248131794553) (.empty))) (.node (.empty) (.node (.leaf
  441687777833187) (.empty))))))) (.node (.node (.node (.node (.node (.node (.leaf
  180787446642284) (.empty)) (.empty)) (.empty)) (.empty)) (.node (.node (.node (.node (.leaf
  22712938365919) (.empty)) (.node (.leaf 1284100226239712) (.empty))) (.empty)) (.node (.empty)
  (.node (.empty) (.node (.leaf 17307752233279) (.empty)))))) (.node (.node (.node (.empty) (.node
  (.empty) (.node (.leaf 154796088309060) (.empty)))) (.node (.empty) (.node (.empty) (.node
  (.leaf 66525348581646) (.empty))))) (.node (.empty) (.node (.node (.empty) (.node (.leaf
  49208714893997) (.empty))) (.node (.empty) (.node (.leaf 20114689506537) (.empty)))))))) (.node
  (.node (.node (.node (.node (.node (.node (.leaf 119932237451179) (.empty)) (.empty)) (.empty))
  (.empty)) (.node (.node (.node (.node (.leaf 15382762189242) (.empty)) (.empty)) (.empty))
  (.node (.empty) (.node (.empty) (.node (.leaf 96974430542984) (.empty)))))) (.node (.node (.node
  (.node (.node (.leaf 63250559322468) (.empty)) (.empty)) (.node (.empty) (.node (.leaf
  294609036036979) (.empty)))) (.node (.empty) (.node (.empty) (.node (.leaf 28364025638183)
  (.empty))))) (.node (.empty) (.node (.node (.node (.leaf 62047491741765) (.empty)) (.node (.leaf
  77391903799086) (.empty))) (.node (.empty) (.node (.leaf 63424080738067) (.empty))))))) (.node
  (.node (.node (.node (.node (.node (.leaf 30060715673994) (.empty)) (.empty)) (.node (.empty)
  (.node (.leaf 78937102810099) (.empty)))) (.empty)) (.node (.node (.node (.node (.leaf
  79988472228196) (.empty)) (.node (.leaf 7728532856022) (.empty))) (.empty)) (.node (.node (.node
  (.leaf 16205025830223) (.empty)) (.empty)) (.node (.empty) (.node (.leaf 43865577508784)
  (.empty)))))) (.node (.node (.node (.node (.node (.leaf 34349088985176) (.empty)) (.empty))
  (.empty)) (.node (.empty) (.node (.empty) (.node (.leaf 601908955650025) (.empty))))) (.node
  (.empty) (.node (.node (.empty) (.node (.leaf 26058570403377) (.empty))) (.node (.empty) (.node
  (.leaf 35964741267521) (.empty))))))))) (.node (.node (.node (.node (.node (.node (.node (.node
  (.leaf 115485878687098) (.empty)) (.empty)) (.empty)) (.empty)) (.node (.node (.node (.node
  (.leaf 54957055231935) (.empty)) (.empty)) (.empty)) (.node (.empty) (.node (.empty) (.node
  (.leaf 39705341651980) (.empty)))))) (.node (.node (.node (.node (.node (.leaf 31046163855400)
  (.empty)) (.empty)) (.node (.empty) (.node (.leaf 64687211355870) (.empty)))) (.node (.empty)
  (.node (.empty) (.node (.leaf 68435978373151) (.empty))))) (.node (.empty) (.node (.node (.node
  (.leaf 146709463069564) (.empty)) (.node (.leaf 40208580502678) (.empty))) (.node (.empty)
  (.node (.leaf 28159918164009) (.empty))))))) (.node (.node (.node (.node (.node (.node (.leaf
  1128903618251913) (.empty)) (.empty)) (.node (.empty) (.node (.leaf 34035934382686) (.empty))))
  (.empty)) (.node (.node (.node (.node (.leaf 262074186634466) (.empty)) (.node (.leaf
  28635627015985) (.empty))) (.empty)) (.node (.empty) (.node (.empty) (.node (.leaf
  26960437775133) (.empty)))))) (.node (.node (.node (.node (.node (.leaf 85726770660039)
  (.empty)) (.empty)) (.empty)) (.node (.empty) (.node (.empty) (.node (.leaf 281613887698564)
  (.empty))))) (.node (.empty) (.node (.node (.empty) (.node (.leaf 61822325502747) (.empty)))
  (.node (.empty) (.node (.leaf 65892326021379) (.empty)))))))) (.node (.node (.node (.node (.node
  (.node (.node (.leaf 109114089171455) (.empty)) (.empty)) (.node (.empty) (.node (.leaf
  16380672197300) (.empty)))) (.empty)) (.node (.node (.node (.node (.leaf 72885580262985)
  (.empty)) (.node (.leaf 32125611533312) (.empty))) (.empty)) (.node (.empty) (.node (.empty)
  (.node (.leaf 158698614074732) (.empty)))))) (.node (.node (.node (.empty) (.node (.empty)
  (.node (.leaf 234809083308550) (.empty)))) (.node (.empty) (.node (.empty) (.node (.leaf
  52049366858608) (.empty))))) (.node (.empty) (.node (.node (.node (.leaf 46576286398445)
  (.empty)) (.node (.leaf 12839768315911) (.empty))) (.node (.empty) (.node (.leaf 35341059892607)
  (.empty))))))) (.node (.node (.node (.node (.node (.node (.leaf 50991504601628) (.empty))
  (.empty)) (.node (.empty) (.node (.leaf 36525669099528) (.empty)))) (.node (.empty) (.node
  (.empty) (.node (.leaf 40592952997974) (.empty))))) (.node (.node (.node (.empty) (.node (.leaf
  13683336641728) (.empty))) (.empty)) (.node (.node (.node (.leaf 8224225138106) (.empty)) (.node
  (.leaf 230353575985440) (.empty))) (.node (.empty) (.node (.leaf 180192541846489) (.empty))))))
  (.node (.node (.node (.node (.node (.leaf 77871463325658) (.empty)) (.empty)) (.empty)) (.node
  (.empty) (.node (.empty) (.node (.leaf 2036793990150518) (.empty))))) (.node (.empty) (.node
  (.node (.empty) (.node (.leaf 49463446493867) (.empty))) (.node (.empty) (.node (.leaf
  28696460703387) (.empty)))))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.node
  (.leaf 1018161638386065) (.empty)) (.empty)) (.empty)) (.empty)) (.node (.node (.node (.node
  (.leaf 49196663809538) (.empty)) (.empty)) (.empty)) (.node (.empty) (.node (.empty) (.node
  (.leaf 80491706278863) (.empty)))))) (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf
  20039515620985) (.empty)))) (.node (.empty) (.node (.empty) (.node (.leaf 91271461241823)
  (.empty))))) (.node (.empty) (.node (.node (.node (.leaf 52563828788895) (.empty)) (.node (.leaf
  60640625398702) (.empty))) (.node (.empty) (.node (.leaf 30318973193733) (.empty))))))) (.node
  (.node (.node (.node (.node (.node (.leaf 32387595843149) (.empty)) (.empty)) (.node (.empty)
  (.node (.leaf 187234686343258) (.empty)))) (.empty)) (.node (.node (.node (.node (.leaf
  30976247079932) (.empty)) (.node (.leaf 15659225883035) (.empty))) (.empty)) (.node (.empty)
  (.node (.empty) (.node (.leaf 25392279742286) (.empty)))))) (.node (.node (.node (.empty) (.node
  (.empty) (.node (.leaf 207138997262097) (.empty)))) (.node (.empty) (.node (.empty) (.node
  (.leaf 255347742826998) (.empty))))) (.node (.empty) (.node (.node (.empty) (.node (.leaf
  179526001374271) (.empty))) (.node (.empty) (.node (.leaf 38333282122660) (.empty)))))))) (.node
  (.node (.node (.node (.node (.node (.node (.leaf 314859532007991) (.empty)) (.empty)) (.empty))
  (.empty)) (.node (.node (.node (.node (.leaf 116919999426194) (.empty)) (.empty)) (.empty))
  (.node (.empty) (.node (.empty) (.node (.leaf 476730731028851) (.empty)))))) (.node (.node
  (.node (.empty) (.node (.empty) (.node (.leaf 218246526896983) (.empty)))) (.node (.empty)
  (.node (.empty) (.node (.leaf 198877534781204) (.empty))))) (.node (.empty) (.node (.node
  (.empty) (.node (.leaf 10573026415296) (.empty))) (.node (.empty) (.node (.leaf
  3310766507947784) (.empty))))))) (.node (.node (.node (.node (.node (.node (.leaf
  32313448374104) (.empty)) (.empty)) (.node (.empty) (.node (.leaf 68237946541567) (.empty))))
  (.empty)) (.node (.node (.node (.node (.leaf 204529981212232) (.empty)) (.node (.leaf
  25921222582223) (.empty))) (.empty)) (.node (.node (.node (.leaf 16002613681554) (.empty))
  (.node (.leaf 57224012532584) (.empty))) (.node (.empty) (.node (.leaf 40753386212148)
  (.empty)))))) (.node (.node (.node (.node (.node (.leaf 24156612730808) (.empty)) (.empty))
  (.empty)) (.node (.empty) (.node (.empty) (.node (.leaf 135531782870804) (.empty))))) (.node
  (.empty) (.node (.node (.empty) (.node (.leaf 16050588026536) (.empty))) (.node (.empty) (.node
  (.leaf 15451345067516) (.empty))))))))) (.node (.node (.node (.node (.node (.node (.node (.node
  (.leaf 114264752267572) (.empty)) (.empty)) (.empty)) (.empty)) (.node (.node (.node (.node
  (.leaf 66231727479600) (.empty)) (.node (.leaf 32329505485880) (.empty))) (.empty)) (.node
  (.empty) (.node (.empty) (.node (.leaf 93949529344099) (.empty)))))) (.node (.node (.node (.node
  (.node (.leaf 42485214549975) (.empty)) (.empty)) (.node (.empty) (.node (.leaf 65821475212770)
  (.empty)))) (.node (.empty) (.node (.empty) (.node (.leaf 45942555669834) (.empty))))) (.node
  (.empty) (.node (.node (.node (.leaf 16564344560326) (.empty)) (.node (.leaf 14539250138268)
  (.empty))) (.node (.empty) (.node (.leaf 42013171418110) (.empty))))))) (.node (.node (.node
  (.node (.node (.node (.leaf 44154369877963) (.empty)) (.empty)) (.node (.empty) (.node (.leaf
  128710081748420) (.empty)))) (.empty)) (.node (.node (.node (.node (.leaf 29265890174900)
  (.empty)) (.node (.leaf 8592102530709) (.empty))) (.empty)) (.node (.node (.node (.leaf
  81034971274825) (.empty)) (.empty)) (.node (.empty) (.node (.leaf 75014072884911) (.empty))))))
  (.node (.node (.node (.node (.node (.leaf 24166238243944) (.empty)) (.empty)) (.empty)) (.node
  (.empty) (.node (.empty) (.node (.leaf 41041748254740) (.empty))))) (.node (.empty) (.node
  (.node (.empty) (.node (.leaf 133730046561046) (.empty))) (.node (.empty) (.node (.leaf
  23777734050496) (.empty)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf
  79172933264461) (.empty)) (.empty)) (.node (.empty) (.node (.leaf 12808876845147) (.empty))))
  (.empty)) (.node (.node (.node (.node (.leaf 12711796237381) (.empty)) (.node (.leaf
  16464739583070) (.empty))) (.empty)) (.node (.empty) (.node (.empty) (.node (.leaf
  103420361364404) (.empty)))))) (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf
  46924060881684) (.empty)))) (.node (.empty) (.node (.empty) (.node (.leaf 155581790672473)
  (.empty))))) (.node (.empty) (.node (.node (.node (.leaf 34206852933526) (.empty)) (.node (.leaf
  79803587531508) (.empty))) (.node (.empty) (.node (.leaf 71227107045296) (.empty))))))) (.node
  (.node (.node (.node (.node (.node (.leaf 1702216242874535) (.empty)) (.empty)) (.node (.empty)
  (.node (.leaf 43803371465738) (.empty)))) (.node (.empty) (.node (.empty) (.node (.leaf
  447239731405827) (.empty))))) (.node (.node (.node (.empty) (.node (.leaf 38387458115484)
  (.empty))) (.empty)) (.node (.node (.node (.leaf 15764822257665) (.empty)) (.node (.leaf
  19452333981920) (.empty))) (.node (.empty) (.node (.leaf 29019639542138) (.empty)))))) (.node
  (.node (.node (.node (.node (.leaf 57801037652537) (.empty)) (.empty)) (.empty)) (.node (.empty)
  (.node (.empty) (.node (.leaf 581864979465433) (.empty))))) (.node (.empty) (.node (.node
  (.empty) (.node (.leaf 17781689053647) (.empty))) (.node (.empty) (.node (.leaf 35752762861625)
  (.empty))))))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf
  595753951440902) (.empty)) (.empty)) (.node (.empty) (.node (.leaf 34546684256437) (.empty))))
  (.empty)) (.node (.node (.node (.node (.leaf 62036437086750) (.empty)) (.empty)) (.empty))
  (.node (.empty) (.node (.empty) (.node (.leaf 450874885010533) (.empty)))))) (.node (.node
  (.node (.node (.node (.leaf 43852506314191) (.empty)) (.empty)) (.node (.empty) (.node (.leaf
  21745438723349) (.empty)))) (.node (.empty) (.node (.empty) (.node (.leaf 58340266247453)
  (.empty))))) (.node (.empty) (.node (.node (.node (.leaf 15697310525898) (.empty)) (.node (.leaf
  23840836325276) (.empty))) (.node (.empty) (.node (.leaf 110615139412860) (.empty))))))) (.node
  (.node (.node (.node (.node (.node (.leaf 40668959595986) (.empty)) (.empty)) (.node (.empty)
  (.node (.leaf 37476363450789) (.empty)))) (.empty)) (.node (.node (.node (.node (.leaf
  116533292892022) (.empty)) (.node (.leaf 23415090690733) (.empty))) (.empty)) (.node (.empty)
  (.node (.empty) (.node (.leaf 23892545576714) (.empty)))))) (.node (.node (.node (.empty) (.node
  (.empty) (.node (.leaf 244505342341673) (.empty)))) (.node (.empty) (.node (.empty) (.node
  (.leaf 131889865557211) (.empty))))) (.node (.empty) (.node (.node (.empty) (.node (.leaf
  10966583851207) (.empty))) (.node (.empty) (.node (.leaf 42638785522467) (.empty)))))))) (.node
  (.node (.node (.node (.node (.node (.node (.leaf 246323611340569) (.empty)) (.empty)) (.empty))
  (.empty)) (.node (.node (.node (.node (.leaf 12924147393388) (.empty)) (.empty)) (.empty))
  (.node (.empty) (.node (.empty) (.node (.leaf 52397255051534) (.empty)))))) (.node (.node (.node
  (.empty) (.node (.empty) (.node (.leaf 53956926074176) (.empty)))) (.node (.empty) (.node
  (.empty) (.node (.leaf 20110994883493) (.empty))))) (.node (.empty) (.node (.node (.empty)
  (.node (.leaf 48302512802528) (.empty))) (.node (.empty) (.node (.leaf 280432885819514)
  (.empty))))))) (.node (.node (.node (.node (.node (.node (.leaf 483959622856816) (.empty))
  (.empty)) (.node (.empty) (.node (.leaf 42734746402876) (.empty)))) (.empty)) (.node (.node
  (.node (.node (.leaf 59427835276929) (.empty)) (.node (.leaf 18357325658163) (.empty)))
  (.empty)) (.node (.node (.node (.leaf 26807210389676) (.empty)) (.node (.leaf 270553689844505)
  (.empty))) (.node (.empty) (.node (.leaf 31341401942051) (.empty)))))) (.node (.node (.node
  (.node (.node (.leaf 138046571806356) (.empty)) (.empty)) (.empty)) (.node (.empty) (.node
  (.empty) (.node (.leaf 431155780727811) (.empty))))) (.node (.empty) (.node (.node (.empty)
  (.node (.leaf 14173711534142) (.empty))) (.node (.empty) (.node (.leaf 32043862765784)
  (.empty))))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 131081931675792)
  (.empty)) (.empty)) (.empty)) (.empty)) (.node (.node (.node (.node (.leaf 32235653304620)
  (.empty)) (.empty)) (.empty)) (.node (.empty) (.node (.empty) (.node (.leaf 239911426760896)
  (.empty)))))) (.node (.node (.node (.node (.node (.leaf 39647280986269) (.empty)) (.empty))
  (.node (.empty) (.node (.leaf 153762694843122) (.empty)))) (.node (.empty) (.node (.empty)
  (.node (.leaf 32228638142261) (.empty))))) (.node (.empty) (.node (.node (.node (.leaf
  60185278268366) (.empty)) (.node (.leaf 21020572981040) (.empty))) (.node (.empty) (.node (.leaf
  640147703363048) (.empty))))))) (.node (.node (.node (.node (.node (.node (.leaf
  218574100522212) (.empty)) (.empty)) (.node (.empty) (.node (.leaf 119492012342538) (.empty))))
  (.empty)) (.node (.node (.node (.node (.leaf 17981737939659) (.empty)) (.node (.leaf
  166254391623987) (.empty))) (.empty)) (.node (.node (.node (.leaf 22043256618166) (.empty))
  (.empty)) (.node (.empty) (.node (.leaf 57941857525369) (.empty)))))) (.node (.node (.node
  (.node (.node (.leaf 15220063635535) (.empty)) (.empty)) (.empty)) (.node (.empty) (.node
  (.empty) (.node (.leaf 44539199853801) (.empty))))) (.node (.empty) (.node (.node (.empty)
  (.node (.leaf 22864246955142) (.empty))) (.node (.empty) (.node (.leaf 29091470076180)
  (.empty)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 67394907417590)
  (.empty)) (.empty)) (.node (.empty) (.node (.leaf 71583097331372) (.empty)))) (.empty)) (.node
  (.node (.node (.node (.leaf 32011764098288) (.empty)) (.node (.leaf 15665652638776) (.empty)))
  (.empty)) (.node (.empty) (.node (.empty) (.node (.leaf 47220986051902) (.empty)))))) (.node
  (.node (.node (.empty) (.node (.empty) (.node (.leaf 621552793191206) (.empty)))) (.node
  (.empty) (.node (.empty) (.node (.leaf 169017524608984) (.empty))))) (.node (.empty) (.node
  (.node (.node (.leaf 18914864730617) (.empty)) (.node (.leaf 358465343882762) (.empty))) (.node
  (.empty) (.node (.leaf 42284589340694) (.empty))))))) (.node (.node (.node (.node (.node (.node
  (.leaf 266910935264208) (.empty)) (.empty)) (.node (.empty) (.node (.leaf 69134302433438)
  (.empty)))) (.node (.empty) (.node (.empty) (.node (.leaf 285924912262732) (.empty))))) (.node
  (.node (.node (.empty) (.node (.leaf 18001341893353) (.empty))) (.empty)) (.node (.node (.node
  (.leaf 6991876396651) (.empty)) (.node (.leaf 15787061012551) (.empty))) (.node (.empty) (.node
  (.leaf 28022637786655) (.empty)))))) (.node (.node (.node (.node (.node (.leaf 139338891670832)
  (.empty)) (.empty)) (.empty)) (.node (.empty) (.node (.empty) (.node (.leaf 1699857803329256)
  (.empty))))) (.node (.empty) (.node (.node (.empty) (.node (.leaf 12006898198936) (.empty)))
  (.node (.empty) (.node (.leaf 20711413836162) (.empty)))))))))) (.node (.node (.node (.node
  (.node (.node (.node (.node (.node (.leaf 1300380594271677) (.empty)) (.empty)) (.empty))
  (.empty)) (.node (.node (.node (.node (.leaf 28301685636387) (.empty)) (.empty)) (.empty))
  (.node (.empty) (.node (.empty) (.node (.leaf 36706204842555) (.empty)))))) (.node (.node (.node
  (.empty) (.node (.empty) (.node (.leaf 170173827778308) (.empty)))) (.node (.empty) (.node
  (.empty) (.node (.leaf 93314735392241) (.empty))))) (.node (.empty) (.node (.node (.node (.leaf
  132242002783152) (.empty)) (.node (.leaf 46266851885757) (.empty))) (.node (.empty) (.node
  (.leaf 74248771461846) (.empty))))))) (.node (.node (.node (.node (.node (.node (.leaf
  43014639005284) (.empty)) (.empty)) (.node (.empty) (.node (.leaf 26229002728773) (.empty))))
  (.empty)) (.node (.node (.node (.node (.leaf 111855130378550) (.empty)) (.node (.leaf
  13907609434958) (.empty))) (.empty)) (.node (.empty) (.node (.empty) (.node (.leaf
  39176237641040) (.empty)))))) (.node (.node (.node (.node (.node (.leaf 21505996013792)
  (.empty)) (.empty)) (.node (.empty) (.node (.leaf 756400739808013) (.empty)))) (.node (.empty)
  (.node (.empty) (.node (.leaf 118298726086684) (.empty))))) (.node (.empty) (.node (.node
  (.empty) (.node (.leaf 13120153651416) (.empty))) (.node (.empty) (.node (.leaf 47469849264106)
  (.empty)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 261811945349239)
  (.empty)) (.empty)) (.empty)) (.empty)) (.node (.node (.node (.node (.leaf 37258309736784)
  (.empty)) (.node (.leaf 212125960786686) (.empty))) (.empty)) (.node (.empty) (.node (.empty)
  (.node (.leaf 111750125910458) (.empty)))))) (.node (.node (.node (.empty) (.node (.empty)
  (.node (.leaf 64446513014035) (.empty)))) (.node (.empty) (.node (.empty) (.node (.leaf
  113580464606772) (.empty))))) (.node (.empty) (.node (.node (.empty) (.node (.leaf
  9246098527446) (.empty))) (.node (.empty) (.node (.leaf 84277008787509) (.empty))))))) (.node
  (.node (.node (.node (.node (.node (.leaf 135875272452111) (.empty)) (.empty)) (.node (.empty)
  (.node (.leaf 61538337410572) (.empty)))) (.node (.empty) (.node (.empty) (.node (.leaf
  44449948940970) (.empty))))) (.node (.node (.node (.empty) (.node (.leaf 9121070315280)
  (.empty))) (.empty)) (.node (.node (.node (.leaf 41443337015163) (.empty)) (.node (.leaf
  150985182615802) (.empty))) (.node (.empty) (.node (.leaf 286895002337594) (.empty)))))) (.node
  (.node (.node (.node (.node (.leaf 25807105493738) (.empty)) (.empty)) (.empty)) (.node (.empty)
  (.node (.empty) (.node (.leaf 733848930145824) (.empty))))) (.node (.empty) (.node (.node
  (.empty) (.node (.leaf 42605068124820) (.empty))) (.node (.empty) (.node (.leaf 58891968136266)
  (.empty))))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 197576100417545)
  (.empty)) (.empty)) (.empty)) (.empty)) (.node (.node (.node (.node (.leaf 35981162923354)
  (.empty)) (.node (.leaf 21862835321376) (.empty))) (.empty)) (.node (.empty) (.node (.empty)
  (.node (.leaf 179829119277103) (.empty)))))) (.node (.node (.node (.node (.node (.leaf
  54346633491005) (.empty)) (.empty)) (.node (.empty) (.node (.leaf 25596526837204) (.empty))))
  (.node (.empty) (.node (.empty) (.node (.leaf 30607455794845) (.empty))))) (.node (.empty)
  (.node (.node (.node (.leaf 41243932393306) (.empty)) (.node (.leaf 16165568640169) (.empty)))
  (.node (.empty) (.node (.leaf 111519996574346) (.empty))))))) (.node (.node (.node (.node (.node
  (.node (.leaf 124343584018868) (.empty)) (.empty)) (.node (.empty) (.node (.leaf 56422963069902)
  (.empty)))) (.empty)) (.node (.node (.node (.node (.leaf 44701898241990) (.empty)) (.node (.leaf
  5332462307409) (.empty))) (.empty)) (.node (.node (.node (.leaf 10584774580708) (.empty))
  (.empty)) (.node (.empty) (.node (.leaf 71855100946394) (.empty)))))) (.node (.node (.node
  (.node (.node (.leaf 40077559428087) (.empty)) (.empty)) (.empty)) (.node (.empty) (.node
  (.empty) (.node (.leaf 86336450934141) (.empty))))) (.node (.empty) (.node (.node (.empty)
  (.node (.leaf 1051589801155558) (.empty))) (.node (.empty) (.node (.leaf 23557745841500)
  (.empty)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 324802000796834)
  (.empty)) (.empty)) (.node (.empty) (.node (.leaf 22885052814059) (.empty)))) (.empty)) (.node
  (.node (.node (.node (.leaf 122590842090482) (.empty)) (.node (.leaf 25550768892823) (.empty)))
  (.empty)) (.node (.empty) (.node (.empty) (.node (.leaf 176973184000944) (.empty)))))) (.node
  (.node (.node (.empty) (.node (.empty) (.node (.leaf 86278296421023) (.empty)))) (.node (.empty)
  (.node (.empty) (.node (.leaf 688211378147463) (.empty))))) (.node (.empty) (.node (.node
  (.empty) (.node (.leaf 15903023066721) (.empty))) (.node (.empty) (.node (.leaf 71178143736769)
  (.empty))))))) (.node (.node (.node (.node (.node (.node (.leaf 84288647887157) (.empty))
  (.empty)) (.node (.empty) (.node (.leaf 93093596023974) (.empty)))) (.node (.empty) (.node
  (.empty) (.node (.leaf 56837869651958) (.empty))))) (.node (.node (.node (.empty) (.node (.leaf
  58504924489183) (.empty))) (.empty)) (.node (.node (.node (.leaf 51661244245978) (.empty))
  (.node (.leaf 20110717088458) (.empty))) (.node (.empty) (.node (.leaf 39052347405866)
  (.empty)))))) (.node (.node (.node (.node (.node (.leaf 75127376531996) (.empty)) (.empty))
  (.empty)) (.node (.empty) (.node (.empty) (.node (.leaf 124863015757927) (.empty))))) (.node
  (.empty) (.node (.node (.empty) (.node (.leaf 19271927286086) (.empty))) (.node (.empty) (.node
  (.leaf 22599717560998) (.empty)))))))))))

/-- Certificate definition `quadSub1_3`. -/
def quadSub1_3 : NatTree :=
  .node (.node (.node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf
  1287941139051400) (.leaf 28677061801253)) (.empty)) (.node (.empty) (.node (.leaf
  13706831876924) (.empty)))) (.empty)) (.node (.node (.node (.node (.leaf 18781170286011)
  (.empty)) (.empty)) (.empty)) (.node (.empty) (.node (.empty) (.node (.leaf 275250577239740)
  (.empty)))))) (.node (.node (.node (.node (.node (.leaf 44343928814999) (.empty)) (.empty))
  (.node (.empty) (.node (.leaf 26196651339849) (.empty)))) (.node (.empty) (.node (.empty) (.node
  (.leaf 24598776803223) (.empty))))) (.node (.empty) (.node (.node (.node (.leaf 16916970792378)
  (.empty)) (.node (.leaf 83715297075113) (.empty))) (.node (.empty) (.node (.leaf 78151703435660)
  (.empty))))))) (.node (.node (.node (.node (.node (.node (.leaf 285023556326540) (.empty))
  (.empty)) (.empty)) (.empty)) (.node (.node (.node (.node (.leaf 64881480347496) (.empty))
  (.node (.leaf 108268107203932) (.empty))) (.empty)) (.node (.empty) (.node (.empty) (.node
  (.leaf 25331949118494) (.empty)))))) (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf
  800910481617496) (.empty)))) (.node (.empty) (.node (.empty) (.node (.leaf 99578153132804)
  (.empty))))) (.node (.empty) (.node (.node (.empty) (.node (.leaf 20022758455134) (.empty)))
  (.node (.empty) (.node (.leaf 25532136324741) (.empty)))))))) (.node (.node (.node (.node (.node
  (.node (.node (.leaf 105667270423093) (.empty)) (.empty)) (.empty)) (.empty)) (.node (.node
  (.node (.node (.leaf 13304609756451) (.empty)) (.empty)) (.empty)) (.node (.empty) (.node
  (.empty) (.node (.leaf 80962747709916) (.empty)))))) (.node (.node (.node (.empty) (.node
  (.empty) (.node (.leaf 143624164607304) (.empty)))) (.node (.empty) (.node (.empty) (.node
  (.leaf 29795230808986) (.empty))))) (.node (.empty) (.node (.node (.node (.leaf 249024345849048)
  (.empty)) (.node (.leaf 25923570262234) (.empty))) (.node (.empty) (.node (.leaf
  142893411483876) (.empty))))))) (.node (.node (.node (.node (.node (.node (.leaf 96916151288209)
  (.empty)) (.empty)) (.node (.empty) (.node (.leaf 92171622835302) (.empty)))) (.empty)) (.node
  (.node (.node (.node (.leaf 198452808917740) (.empty)) (.node (.leaf 34211984562048) (.empty)))
  (.empty)) (.node (.node (.node (.leaf 11159140407526) (.empty)) (.empty)) (.node (.empty) (.node
  (.leaf 18460665848981) (.empty)))))) (.node (.node (.node (.node (.node (.leaf 64912756164350)
  (.empty)) (.empty)) (.empty)) (.node (.empty) (.node (.empty) (.node (.leaf 317621826947160)
  (.empty))))) (.node (.empty) (.node (.node (.empty) (.node (.leaf 17091442557374) (.empty)))
  (.node (.empty) (.node (.leaf 16692359097890) (.empty))))))))) (.node (.node (.node (.node
  (.node (.node (.node (.node (.leaf 155678528585688) (.empty)) (.empty)) (.empty)) (.empty))
  (.node (.node (.node (.node (.leaf 22205677054293) (.empty)) (.empty)) (.empty)) (.node (.empty)
  (.node (.empty) (.node (.leaf 46397010113586) (.empty)))))) (.node (.node (.node (.node (.node
  (.leaf 38622703244699) (.empty)) (.empty)) (.node (.empty) (.node (.leaf 186885635992283)
  (.empty)))) (.node (.empty) (.node (.empty) (.node (.leaf 32839776891127) (.empty))))) (.node
  (.empty) (.node (.node (.node (.leaf 30569190969694) (.empty)) (.node (.leaf 86533967193948)
  (.empty))) (.node (.empty) (.node (.leaf 93067714316946) (.empty))))))) (.node (.node (.node
  (.node (.node (.node (.leaf 143879291925976) (.empty)) (.empty)) (.node (.empty) (.node (.leaf
  48933772819477) (.empty)))) (.empty)) (.node (.node (.node (.node (.leaf 27663454003715)
  (.empty)) (.node (.leaf 42112512615129) (.empty))) (.empty)) (.node (.node (.node (.leaf
  72128747028711) (.empty)) (.empty)) (.node (.empty) (.node (.leaf 27111859424598) (.empty))))))
  (.node (.node (.node (.node (.node (.leaf 30004488399976) (.empty)) (.empty)) (.empty)) (.node
  (.empty) (.node (.empty) (.node (.leaf 53320551013652) (.empty))))) (.node (.empty) (.node
  (.node (.empty) (.node (.leaf 54159870064197) (.empty))) (.node (.empty) (.node (.leaf
  46797210572159) (.empty)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf
  44469255617680) (.empty)) (.empty)) (.node (.empty) (.node (.leaf 33165463434234) (.empty))))
  (.empty)) (.node (.node (.node (.node (.leaf 23126045230923) (.empty)) (.node (.leaf
  34935520678484) (.empty))) (.empty)) (.node (.empty) (.node (.empty) (.node (.leaf
  96846362933270) (.empty)))))) (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf
  120872703224008) (.empty)))) (.node (.empty) (.node (.empty) (.node (.leaf 104250437698732)
  (.empty))))) (.node (.empty) (.node (.node (.node (.leaf 25698312784314) (.empty)) (.node (.leaf
  24894529805088) (.empty))) (.node (.empty) (.node (.leaf 47014855680442) (.empty))))))) (.node
  (.node (.node (.node (.node (.node (.leaf 85587293765927) (.empty)) (.empty)) (.node (.empty)
  (.node (.leaf 83351123178126) (.empty)))) (.node (.empty) (.node (.empty) (.node (.leaf
  474284746958767) (.empty))))) (.node (.node (.node (.empty) (.node (.leaf 8692789637299)
  (.empty))) (.empty)) (.node (.node (.node (.leaf 6430396785428) (.empty)) (.node (.leaf
  32719475140394) (.empty))) (.node (.empty) (.node (.leaf 297760187206772) (.empty)))))) (.node
  (.node (.node (.node (.node (.leaf 1486410062187818) (.empty)) (.empty)) (.empty)) (.node
  (.empty) (.node (.empty) (.node (.leaf 32306683826546214) (.empty))))) (.node (.empty) (.node
  (.node (.empty) (.node (.leaf 25820553730802) (.empty))) (.node (.empty) (.node (.leaf
  19299445143822) (.empty)))))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.node
  (.leaf 419624949184676) (.empty)) (.empty)) (.empty)) (.empty)) (.node (.node (.node (.node
  (.leaf 15560870950850) (.empty)) (.empty)) (.empty)) (.node (.empty) (.node (.empty) (.node
  (.leaf 50200976024058) (.empty)))))) (.node (.node (.node (.node (.node (.leaf 64419483647309)
  (.empty)) (.empty)) (.node (.empty) (.node (.leaf 24279622142952) (.empty)))) (.node (.empty)
  (.node (.empty) (.node (.leaf 36763361735849) (.empty))))) (.node (.empty) (.node (.node (.node
  (.leaf 28480306631630) (.empty)) (.node (.leaf 86697470831554) (.empty))) (.node (.empty) (.node
  (.leaf 58814891179106) (.empty))))))) (.node (.node (.node (.node (.node (.node (.leaf
  35925303995794) (.empty)) (.empty)) (.node (.empty) (.node (.leaf 25943348220964) (.empty))))
  (.empty)) (.node (.node (.node (.node (.leaf 32496053985100) (.empty)) (.node (.leaf
  12996232036734) (.empty))) (.empty)) (.node (.empty) (.node (.empty) (.node (.leaf
  162448431382820) (.empty)))))) (.node (.node (.node (.node (.node (.leaf 54455009776925)
  (.empty)) (.empty)) (.node (.empty) (.node (.leaf 318554079929680) (.empty)))) (.node (.empty)
  (.node (.empty) (.node (.leaf 270526726007177) (.empty))))) (.node (.empty) (.node (.node
  (.empty) (.node (.leaf 43152185498377) (.empty))) (.node (.empty) (.node (.leaf 90539747234599)
  (.empty)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 96703767269845)
  (.empty)) (.empty)) (.empty)) (.empty)) (.node (.node (.node (.node (.leaf 70068518586319)
  (.empty)) (.empty)) (.empty)) (.node (.empty) (.node (.empty) (.node (.leaf 262774604614024)
  (.empty)))))) (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf 157608462118261)
  (.empty)))) (.node (.empty) (.node (.empty) (.node (.leaf 56157125255121) (.empty))))) (.node
  (.empty) (.node (.node (.empty) (.node (.leaf 9042769912703) (.empty))) (.node (.empty) (.node
  (.leaf 159815074117618) (.empty))))))) (.node (.node (.node (.node (.node (.node (.leaf
  66049840747717) (.empty)) (.empty)) (.node (.empty) (.node (.leaf 305999187377080) (.empty))))
  (.node (.empty) (.node (.empty) (.node (.leaf 55655624047291) (.empty))))) (.node (.node (.node
  (.node (.leaf 351967758386207) (.empty)) (.node (.leaf 21784934700978) (.empty))) (.empty))
  (.node (.node (.node (.leaf 22319096043045) (.empty)) (.node (.leaf 44119731679464) (.empty)))
  (.node (.empty) (.node (.leaf 135002424819103) (.empty)))))) (.node (.node (.node (.node (.node
  (.leaf 21475197035215) (.empty)) (.empty)) (.empty)) (.node (.empty) (.node (.empty) (.node
  (.leaf 160534442104074) (.empty))))) (.node (.empty) (.node (.node (.empty) (.node (.leaf
  91012964126445) (.empty))) (.node (.empty) (.node (.leaf 29055512623595) (.empty))))))))) (.node
  (.node (.node (.node (.node (.node (.node (.node (.leaf 993710879692398) (.empty)) (.empty))
  (.empty)) (.empty)) (.node (.node (.node (.node (.leaf 487172752852700) (.empty)) (.node (.leaf
  16155707138742) (.empty))) (.empty)) (.node (.empty) (.node (.empty) (.node (.leaf
  208583282735803) (.empty)))))) (.node (.node (.node (.node (.node (.leaf 118523136475977)
  (.empty)) (.empty)) (.node (.empty) (.node (.leaf 39214186629933) (.empty)))) (.node (.empty)
  (.node (.empty) (.node (.leaf 185304449849472) (.empty))))) (.node (.empty) (.node (.node (.node
  (.leaf 18626895526231) (.empty)) (.node (.leaf 22419958630029) (.empty))) (.node (.empty) (.node
  (.leaf 101516480197501) (.empty))))))) (.node (.node (.node (.node (.node (.node (.leaf
  103316608508554) (.empty)) (.empty)) (.node (.empty) (.node (.leaf 182516162893165) (.empty))))
  (.empty)) (.node (.node (.node (.node (.leaf 21571278198082) (.empty)) (.node (.leaf
  5803142547723) (.empty))) (.empty)) (.node (.node (.node (.leaf 21995573246860) (.empty))
  (.empty)) (.node (.empty) (.node (.leaf 28828578341146) (.empty)))))) (.node (.node (.node
  (.node (.node (.leaf 18592453177220) (.empty)) (.empty)) (.empty)) (.node (.empty) (.node
  (.empty) (.node (.leaf 54587736855224) (.empty))))) (.node (.empty) (.node (.node (.empty)
  (.node (.leaf 97640460476906) (.empty))) (.node (.empty) (.node (.leaf 32967934676700)
  (.empty)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 277420979071298)
  (.empty)) (.empty)) (.node (.empty) (.node (.leaf 24048835331815) (.empty)))) (.empty)) (.node
  (.node (.node (.node (.leaf 29789280328836) (.empty)) (.node (.leaf 50652191285949) (.empty)))
  (.empty)) (.node (.empty) (.node (.empty) (.node (.leaf 50014105819269) (.empty)))))) (.node
  (.node (.node (.empty) (.node (.empty) (.node (.leaf 73707968180346) (.empty)))) (.node (.empty)
  (.node (.empty) (.node (.leaf 385526252805983) (.empty))))) (.node (.empty) (.node (.node
  (.empty) (.node (.leaf 23071661179160) (.empty))) (.node (.empty) (.node (.leaf 39197195113639)
  (.empty))))))) (.node (.node (.node (.node (.node (.node (.leaf 212578426722988) (.empty))
  (.empty)) (.node (.empty) (.node (.leaf 145415014906180) (.empty)))) (.node (.empty) (.node
  (.empty) (.node (.leaf 189035386706570) (.empty))))) (.node (.node (.node (.empty) (.node (.leaf
  17960752011465) (.empty))) (.empty)) (.node (.node (.node (.leaf 203959670231114) (.empty))
  (.node (.leaf 13122784371963) (.empty))) (.node (.empty) (.node (.leaf 35549104721193)
  (.empty)))))) (.node (.node (.node (.node (.node (.leaf 32443329702401) (.empty)) (.empty))
  (.empty)) (.node (.empty) (.node (.empty) (.node (.leaf 150903596901584) (.empty))))) (.node
  (.empty) (.node (.node (.empty) (.node (.leaf 9789826185144) (.empty))) (.node (.empty) (.node
  (.leaf 57764963032479) (.empty))))))))))) (.node (.node (.node (.node (.node (.node (.node
  (.node (.node (.node (.leaf 373522001972609) (.empty)) (.empty)) (.empty)) (.empty)) (.node
  (.node (.node (.node (.leaf 257986988091937) (.empty)) (.empty)) (.empty)) (.node (.empty)
  (.node (.empty) (.node (.leaf 1609815138973832) (.empty)))))) (.node (.node (.node (.node (.node
  (.leaf 331071555305498) (.empty)) (.empty)) (.node (.empty) (.node (.leaf 19515293054905)
  (.empty)))) (.node (.empty) (.node (.empty) (.node (.leaf 221357200408225) (.empty))))) (.node
  (.empty) (.node (.node (.node (.leaf 18885241791785) (.empty)) (.node (.leaf 22674984585533)
  (.empty))) (.node (.empty) (.node (.leaf 43423966925705) (.empty))))))) (.node (.node (.node
  (.node (.node (.node (.leaf 33314266927024) (.empty)) (.empty)) (.empty)) (.empty)) (.node
  (.node (.node (.node (.leaf 81341885866798) (.empty)) (.node (.leaf 42946737083337) (.empty)))
  (.empty)) (.node (.empty) (.node (.empty) (.node (.leaf 15400643628156) (.empty)))))) (.node
  (.node (.node (.empty) (.node (.empty) (.node (.leaf 614427492964721) (.empty)))) (.node
  (.empty) (.node (.empty) (.node (.leaf 87767233571878) (.empty))))) (.node (.empty) (.node
  (.node (.empty) (.node (.leaf 34576072730536) (.empty))) (.node (.empty) (.node (.leaf
  21936610413532) (.empty)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf
  339905217437993) (.empty)) (.empty)) (.empty)) (.empty)) (.node (.node (.node (.node (.leaf
  15111708736167) (.empty)) (.empty)) (.empty)) (.node (.empty) (.node (.empty) (.node (.leaf
  115805348102290) (.empty)))))) (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf
  172504106887297) (.empty)))) (.node (.empty) (.node (.empty) (.node (.leaf 39657027602810)
  (.empty))))) (.node (.empty) (.node (.node (.empty) (.node (.leaf 80717552833726) (.empty)))
  (.node (.empty) (.node (.leaf 338072281342635) (.empty))))))) (.node (.node (.node (.node (.node
  (.node (.leaf 106498718003425) (.empty)) (.empty)) (.node (.empty) (.node (.leaf 20815154254084)
  (.empty)))) (.empty)) (.node (.node (.node (.node (.leaf 76818034031510) (.empty)) (.node (.leaf
  13132924487443) (.empty))) (.empty)) (.node (.node (.node (.leaf 31688552756127) (.empty))
  (.node (.leaf 156653066712178) (.empty))) (.node (.empty) (.node (.leaf 53473409844862)
  (.empty)))))) (.node (.node (.node (.node (.node (.leaf 24517900788755) (.empty)) (.empty))
  (.empty)) (.node (.empty) (.node (.empty) (.node (.leaf 178946077929468) (.empty))))) (.node
  (.empty) (.node (.node (.empty) (.node (.leaf 15868229690624) (.empty))) (.node (.empty) (.node
  (.leaf 30691518568157) (.empty))))))))) (.node (.node (.node (.node (.node (.node (.node (.node
  (.leaf 81588294213918) (.empty)) (.empty)) (.empty)) (.empty)) (.node (.node (.node (.node
  (.leaf 109153688882004) (.empty)) (.node (.leaf 29405605710376) (.empty))) (.empty)) (.node
  (.empty) (.node (.empty) (.node (.leaf 136427956880469) (.empty)))))) (.node (.node (.node
  (.node (.node (.leaf 21063636359554) (.empty)) (.empty)) (.node (.empty) (.node (.leaf
  45039927798533) (.empty)))) (.node (.empty) (.node (.empty) (.node (.leaf 87306220758159)
  (.empty))))) (.node (.empty) (.node (.node (.node (.leaf 19670938971850) (.empty)) (.node (.leaf
  8982973018017) (.empty))) (.node (.empty) (.node (.leaf 155461867593598) (.empty))))))) (.node
  (.node (.node (.node (.node (.node (.leaf 68168714417092) (.empty)) (.empty)) (.node (.empty)
  (.node (.leaf 1181360360207962) (.empty)))) (.empty)) (.node (.node (.node (.node (.leaf
  26766930989205) (.empty)) (.node (.leaf 13138363080187) (.empty))) (.empty)) (.node (.node
  (.node (.leaf 47318758852086) (.empty)) (.empty)) (.node (.empty) (.node (.leaf 85782079598223)
  (.empty)))))) (.node (.node (.node (.node (.node (.leaf 27545562688507) (.empty)) (.empty))
  (.empty)) (.node (.empty) (.node (.empty) (.node (.leaf 37939747088284) (.empty))))) (.node
  (.empty) (.node (.node (.empty) (.node (.leaf 40361184762321) (.empty))) (.node (.empty) (.node
  (.leaf 28414321560737) (.empty)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf
  116897294312940) (.empty)) (.empty)) (.node (.empty) (.node (.leaf 25696886505098) (.empty))))
  (.empty)) (.node (.node (.node (.node (.leaf 20603966198083) (.empty)) (.node (.leaf
  13886069640247) (.empty))) (.empty)) (.node (.empty) (.node (.empty) (.node (.leaf
  39019717129238) (.empty)))))) (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf
  66511222011512) (.empty)))) (.node (.empty) (.node (.empty) (.node (.leaf 546246392533318)
  (.empty))))) (.node (.empty) (.node (.node (.node (.leaf 37876191873577) (.empty)) (.node (.leaf
  47831955988477) (.empty))) (.node (.empty) (.node (.leaf 175246563367429) (.empty))))))) (.node
  (.node (.node (.node (.node (.node (.leaf 192302316017359) (.empty)) (.empty)) (.node (.empty)
  (.node (.leaf 28657255268980) (.empty)))) (.node (.empty) (.node (.empty) (.node (.leaf
  108989257663324) (.empty))))) (.node (.node (.node (.empty) (.node (.leaf 65815931703622)
  (.empty))) (.empty)) (.node (.node (.node (.leaf 10314139368488) (.empty)) (.node (.leaf
  21292221064900) (.empty))) (.node (.empty) (.node (.leaf 24409021269252) (.empty)))))) (.node
  (.node (.node (.node (.node (.leaf 186399238294406) (.empty)) (.empty)) (.empty)) (.node
  (.empty) (.node (.empty) (.node (.leaf 323980156634996) (.empty))))) (.node (.empty) (.node
  (.node (.empty) (.node (.leaf 15562259191338) (.empty))) (.node (.empty) (.node (.leaf
  23277016629730) (.empty)))))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.node
  (.leaf 287144231434716) (.empty)) (.empty)) (.empty)) (.empty)) (.node (.node (.node (.node
  (.leaf 67610626111901) (.empty)) (.empty)) (.empty)) (.node (.empty) (.node (.empty) (.node
  (.leaf 33570757182030) (.empty)))))) (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf
  106540405563601) (.empty)))) (.node (.empty) (.node (.empty) (.node (.leaf 102110570119643)
  (.empty))))) (.node (.empty) (.node (.node (.node (.leaf 1558330444543833) (.empty)) (.node
  (.leaf 16138474415288) (.empty))) (.node (.empty) (.node (.leaf 46864565199800) (.empty)))))))
  (.node (.node (.node (.node (.node (.node (.leaf 75850638290591) (.empty)) (.empty)) (.node
  (.empty) (.node (.leaf 26617118950895) (.empty)))) (.empty)) (.node (.node (.node (.node (.leaf
  52998839085502) (.empty)) (.node (.leaf 28407516858705) (.empty))) (.empty)) (.node (.empty)
  (.node (.empty) (.node (.leaf 75044056210538) (.empty)))))) (.node (.node (.node (.node (.node
  (.leaf 42667514339199) (.empty)) (.empty)) (.node (.empty) (.node (.leaf 1464655365659107)
  (.empty)))) (.node (.empty) (.node (.empty) (.node (.leaf 166275628497539) (.empty))))) (.node
  (.empty) (.node (.node (.empty) (.node (.leaf 28244452402412) (.empty))) (.node (.empty) (.node
  (.leaf 27268817563379) (.empty)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf
  534133872711855) (.empty)) (.empty)) (.node (.empty) (.node (.leaf 39091139009785) (.empty))))
  (.empty)) (.node (.node (.node (.node (.leaf 112423245409694) (.empty)) (.node (.leaf
  52701192373459) (.empty))) (.empty)) (.node (.empty) (.node (.empty) (.node (.leaf
  369399637469488) (.empty)))))) (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf
  72392157877019) (.empty)))) (.node (.empty) (.node (.empty) (.node (.leaf 43737258592176)
  (.empty))))) (.node (.empty) (.node (.node (.empty) (.node (.leaf 10668087898710) (.empty)))
  (.node (.empty) (.node (.leaf 43226465961637) (.empty))))))) (.node (.node (.node (.node (.node
  (.node (.leaf 116092916472367) (.empty)) (.empty)) (.node (.empty) (.node (.leaf 19209038419950)
  (.empty)))) (.node (.empty) (.node (.empty) (.node (.leaf 35671803308495) (.empty))))) (.node
  (.node (.node (.empty) (.node (.leaf 13216995722457) (.empty))) (.empty)) (.node (.node (.node
  (.leaf 9327656501233) (.empty)) (.node (.leaf 59815863542914) (.empty))) (.node (.empty) (.node
  (.leaf 74734786463703) (.empty)))))) (.node (.node (.node (.node (.node (.leaf 39294303569132)
  (.empty)) (.empty)) (.empty)) (.node (.empty) (.node (.empty) (.node (.leaf 368090704674681)
  (.empty))))) (.node (.empty) (.node (.node (.empty) (.node (.leaf 22337121980258) (.empty)))
  (.node (.empty) (.node (.leaf 20839375556056) (.empty))))))))) (.node (.node (.node (.node
  (.node (.node (.node (.node (.leaf 370407068870287) (.empty)) (.empty)) (.empty)) (.empty))
  (.node (.node (.node (.node (.leaf 18434456909001) (.empty)) (.node (.leaf 39540024217182)
  (.empty))) (.empty)) (.node (.empty) (.node (.empty) (.node (.leaf 66271603126947) (.empty))))))
  (.node (.node (.node (.node (.node (.leaf 26675668850702) (.empty)) (.empty)) (.node (.empty)
  (.node (.leaf 62106087219539) (.empty)))) (.node (.empty) (.node (.empty) (.node (.leaf
  18251059883530) (.empty))))) (.node (.empty) (.node (.node (.node (.leaf 38151417025456)
  (.empty)) (.node (.leaf 50696625329817) (.empty))) (.node (.empty) (.node (.leaf
  100716081765133) (.empty))))))) (.node (.node (.node (.node (.node (.node (.leaf 57286735104318)
  (.empty)) (.empty)) (.node (.empty) (.node (.leaf 33678195549799) (.empty)))) (.empty)) (.node
  (.node (.node (.node (.leaf 304898793533886) (.empty)) (.node (.leaf 6831478333742) (.empty)))
  (.empty)) (.node (.node (.node (.leaf 16611720897921) (.empty)) (.empty)) (.node (.empty) (.node
  (.leaf 170478487805210) (.empty)))))) (.node (.node (.node (.node (.node (.leaf 75853933372350)
  (.empty)) (.empty)) (.empty)) (.node (.empty) (.node (.empty) (.node (.leaf 2161344383797530)
  (.empty))))) (.node (.empty) (.node (.node (.empty) (.node (.leaf 52148167085960) (.empty)))
  (.node (.empty) (.node (.leaf 61189300686169) (.empty)))))))) (.node (.node (.node (.node (.node
  (.node (.node (.leaf 111494392485235) (.empty)) (.empty)) (.node (.empty) (.node (.leaf
  18307938489330) (.empty)))) (.empty)) (.node (.node (.node (.node (.leaf 56687449753258)
  (.empty)) (.node (.leaf 122722976793437) (.empty))) (.empty)) (.node (.empty) (.node (.empty)
  (.node (.leaf 34592155096252) (.empty)))))) (.node (.node (.node (.empty) (.node (.empty) (.node
  (.leaf 64538266361642) (.empty)))) (.node (.empty) (.node (.empty) (.node (.leaf
  152313155701847) (.empty))))) (.node (.empty) (.node (.node (.empty) (.node (.leaf
  40053979946762) (.empty))) (.node (.empty) (.node (.leaf 36056353555334) (.empty))))))) (.node
  (.node (.node (.node (.node (.node (.leaf 59570748996562) (.empty)) (.empty)) (.node (.empty)
  (.node (.leaf 742401187299438) (.empty)))) (.node (.empty) (.node (.empty) (.node (.leaf
  73270672446425) (.empty))))) (.node (.empty) (.node (.node (.node (.leaf 34747182317355)
  (.empty)) (.node (.leaf 197125734996208) (.empty))) (.node (.empty) (.node (.leaf
  91946326389136) (.empty)))))) (.node (.node (.node (.node (.node (.leaf 85632265127809)
  (.empty)) (.empty)) (.empty)) (.node (.empty) (.node (.empty) (.node (.leaf 152700608066036)
  (.empty))))) (.node (.empty) (.node (.node (.empty) (.node (.leaf 54772425618164) (.empty)))
  (.node (.empty) (.node (.leaf 38918007913859) (.empty)))))))))))

end Papers.arxiv_2110_07264
